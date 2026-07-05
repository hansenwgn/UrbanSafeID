# -*- coding: utf-8 -*-
"""
UrbanSafeID v1.6
Street-Level Urban Road Safety Diagnostic and Intervention Prioritization Tool

QGIS Processing script
Author: Hansen Wiguna

Purpose
-------
This tool builds a proactive urban road-safety risk proxy from:
1. boundary polygon,
2. OSM road network with road category,
3. building footprints with occupancy and height,
4. POI with name and category,
5. Mapillary point-detection layer from SHP/GPKG/GeoJSON already loaded in QGIS,
6. Mapillary traffic-sign layer from SHP/GPKG/GeoJSON already loaded in QGIS.

Core outputs
------------
- road_safety_segments.gpkg layer
- urban_safety_blocks.gpkg layer, optional
- safety_gap_points.gpkg layer
- intersection_risk_points.gpkg layer
- CSV summaries
- PNG maps and charts with safe rendering mode
- HTML report

Notes
-----
This is a planning-support / prioritization model, not a crash prediction model.
The risk score is a spatial proxy derived from exposure, vulnerable activity,
built-form pressure, intersections, roadside friction, and observed safety assets.
"""

from qgis.PyQt.QtCore import QCoreApplication, QVariant
from qgis.core import (
    QgsProcessing,
    QgsProcessingAlgorithm,
    QgsProcessingException,
    QgsProcessingParameterFeatureSource,
    QgsProcessingParameterField,
    QgsProcessingParameterFile,
    QgsProcessingParameterNumber,
    QgsProcessingParameterBoolean,
    QgsProcessingParameterEnum,
    QgsProcessingParameterFolderDestination,
    QgsProcessingParameterDefinition,
    QgsFeature,
    QgsFields,
    QgsField,
    QgsGeometry,
    QgsWkbTypes,
    QgsVectorLayer,
    QgsCoordinateReferenceSystem,
    QgsCoordinateTransform,
    QgsProject,
    QgsSpatialIndex,
    QgsPointXY,
    QgsVectorFileWriter,
    QgsRectangle,
    QgsProcessingUtils,
)

import os
import re
import csv
import json
import math
import tempfile
import traceback
from collections import Counter, defaultdict

try:
    import processing
except Exception:  # pragma: no cover - QGIS runtime only
    processing = None


# -----------------------------------------------------------------------------
# General utilities
# -----------------------------------------------------------------------------

def tr(text):
    return QCoreApplication.translate("UrbanSafeID", text)


def safe_str(value):
    if value is None:
        return ""
    try:
        if value == NULL:  # noqa: F821 - available in QGIS runtime
            return ""
    except Exception:
        pass
    return str(value).strip()


def safe_float(value, default=0.0):
    try:
        s = safe_str(value).replace(",", ".")
        if s == "":
            return default
        return float(s)
    except Exception:
        return default


def clamp(value, lo=0.0, hi=100.0):
    try:
        return max(lo, min(hi, float(value)))
    except Exception:
        return lo


def norm(value, max_value):
    if max_value is None or max_value <= 0:
        return 0.0
    return clamp((float(value) / float(max_value)) * 100.0)


def ensure_dir(path):
    # QGIS can pass the literal text TEMPORARY_OUTPUT for folder destinations.
    # Convert it to a real temporary folder so output writing is predictable.
    if not path or str(path).strip().upper() == "TEMPORARY_OUTPUT":
        path = tempfile.mkdtemp(prefix="UrbanSafeID_")
    os.makedirs(path, exist_ok=True)
    return path


def slug(text, max_len=60):
    text = safe_str(text).lower()
    text = re.sub(r"[^a-z0-9_\-]+", "_", text)
    text = re.sub(r"_+", "_", text).strip("_")
    return text[:max_len] if text else "item"


def risk_class(score):
    score = safe_float(score)
    if score >= 80:
        return "Critical"
    if score >= 60:
        return "High"
    if score >= 40:
        return "Moderate"
    if score >= 20:
        return "Low"
    return "Very Low"


def priority_from_class(cls):
    return {
        "Critical": 1,
        "High": 2,
        "Moderate": 3,
        "Low": 4,
        "Very Low": 5,
    }.get(cls, 5)


def get_field_value(feature, field_name, default=""):
    if not field_name:
        return default
    try:
        return feature[field_name]
    except Exception:
        return default


def point_from_geometry(geom):
    if geom is None or geom.isEmpty():
        return None
    try:
        if QgsWkbTypes.geometryType(geom.wkbType()) == QgsWkbTypes.PointGeometry:
            if geom.isMultipart():
                pts = geom.asMultiPoint()
                return pts[0] if pts else None
            return geom.asPoint()
        c = geom.centroid()
        if c and not c.isEmpty():
            return c.asPoint()
    except Exception:
        return None
    return None


def geometry_length(geom):
    try:
        return float(geom.length())
    except Exception:
        return 0.0


def iter_line_parts(geom):
    """Return line parts as lists of QgsPointXY-like objects."""
    if geom is None or geom.isEmpty():
        return []
    try:
        if geom.isMultipart():
            parts = geom.asMultiPolyline()
            return [p for p in parts if p and len(p) >= 2]
        p = geom.asPolyline()
        return [p] if p and len(p) >= 2 else []
    except Exception:
        # Last-resort vertex stream.
        pts = []
        try:
            for v in geom.vertices():
                pts.append(QgsPointXY(v))
            return [pts] if len(pts) >= 2 else []
        except Exception:
            return []


def first_last_points_of_line(geom):
    result = []
    for part in iter_line_parts(geom):
        if len(part) >= 2:
            result.append((QgsPointXY(part[0]), QgsPointXY(part[-1])))
    return result


def geom_midpoint(geom):
    if geom is None or geom.isEmpty():
        return None
    try:
        length = geom.length()
        if length <= 0:
            return point_from_geometry(geom)
        p = geom.interpolate(length / 2.0)
        if p and not p.isEmpty():
            return p.asPoint()
    except Exception:
        return point_from_geometry(geom)
    return None


def make_memory_layer(geom_type, crs, name, fields):
    crs_authid = crs.authid() if crs and crs.isValid() else "EPSG:4326"
    vl = QgsVectorLayer(f"{geom_type}?crs={crs_authid}", name, "memory")
    provider = vl.dataProvider()
    provider.addAttributes(fields)
    vl.updateFields()
    return vl


def build_spatial_index(features, store_geometries=True):
    """Build QgsSpatialIndex robustly for QGIS versions that reject Python lists."""
    if store_geometries:
        idx = QgsSpatialIndex(flags=QgsSpatialIndex.FlagStoreFeatureGeometries)
    else:
        idx = QgsSpatialIndex()
    for feat in features:
        try:
            idx.addFeature(feat)
        except Exception:
            pass
    return idx


def add_feature(layer, geom, attrs):
    f = QgsFeature(layer.fields())
    f.setGeometry(geom)
    f.setAttributes(attrs)
    layer.dataProvider().addFeature(f)


def write_layer_to_gpkg(layer, gpkg_path, layer_name, overwrite_file=False):
    options = QgsVectorFileWriter.SaveVectorOptions()
    options.driverName = "GPKG"
    options.layerName = layer_name
    if os.path.exists(gpkg_path) and not overwrite_file:
        options.actionOnExistingFile = QgsVectorFileWriter.CreateOrOverwriteLayer
    else:
        options.actionOnExistingFile = QgsVectorFileWriter.CreateOrOverwriteFile
    err, msg, new_file, new_layer = QgsVectorFileWriter.writeAsVectorFormatV3(
        layer,
        gpkg_path,
        QgsProject.instance().transformContext(),
        options,
    )
    if err != QgsVectorFileWriter.NoError:
        raise QgsProcessingException(f"Failed to write {layer_name}: {msg}")
    return gpkg_path


def add_to_project_if_requested(path, layer_name, add_to_project):
    if not add_to_project:
        return
    try:
        vl = QgsVectorLayer(f"{path}|layername={layer_name}", layer_name, "ogr")
        if vl.isValid():
            QgsProject.instance().addMapLayer(vl)
    except Exception:
        pass


# -----------------------------------------------------------------------------
# Classification dictionaries
# -----------------------------------------------------------------------------

ROAD_WEIGHTS = {
    "motorway": 1.00,
    "motorway_link": 0.95,
    "trunk": 0.95,
    "trunk_link": 0.90,
    "primary": 0.85,
    "primary_link": 0.80,
    "secondary": 0.70,
    "secondary_link": 0.65,
    "tertiary": 0.55,
    "tertiary_link": 0.50,
    "unclassified": 0.45,
    "road": 0.45,
    "residential": 0.35,
    "living_street": 0.22,
    "service": 0.25,
    "pedestrian": 0.18,
    "footway": 0.12,
    "path": 0.12,
    "cycleway": 0.10,
    "track": 0.20,
}


def road_exposure_weight(road_class):
    rc = safe_str(road_class).lower().strip()
    if rc in ROAD_WEIGHTS:
        return ROAD_WEIGHTS[rc]
    for key, weight in ROAD_WEIGHTS.items():
        if key in rc:
            return weight
    return 0.40


def classify_poi(name, category):
    text = f"{safe_str(name)} {safe_str(category)}".lower()
    out = {
        "poi_total": 1,
        "poi_vuln": 0,
        "school_poi_n": 0,
        "health_poi_n": 0,
        "transit_poi_n": 0,
        "religion_poi_n": 0,
        "commercial_poi_n": 0,
        "public_poi_n": 0,
        "poi_weight": 0.20,
    }
    if any(k in text for k in ["school", "education", "kindergarten", "university", "college", "campus", "kampus", "sekolah", "sd", "smp", "sma", "paud", "tk"]):
        out["poi_vuln"] = 1
        out["school_poi_n"] = 1
        out["poi_weight"] = 1.00
    elif any(k in text for k in ["hospital", "clinic", "health", "puskesmas", "rs", "rumah sakit", "dokter", "medical"]):
        out["poi_vuln"] = 1
        out["health_poi_n"] = 1
        out["poi_weight"] = 0.85
    elif any(k in text for k in ["bus", "halte", "station", "terminal", "transit", "railway", "train", "transport", "stasiun"]):
        out["poi_vuln"] = 1
        out["transit_poi_n"] = 1
        out["poi_weight"] = 0.85
    elif any(k in text for k in ["mosque", "masjid", "church", "gereja", "temple", "vihara", "pura", "religion", "worship"]):
        out["poi_vuln"] = 1
        out["religion_poi_n"] = 1
        out["poi_weight"] = 0.55
    elif any(k in text for k in ["market", "mall", "shop", "retail", "restaurant", "cafe", "food", "supermarket", "commercial", "pasar", "warung", "toko", "minimarket"]):
        out["poi_vuln"] = 1
        out["commercial_poi_n"] = 1
        out["poi_weight"] = 0.65
    elif any(k in text for k in ["government", "office", "public", "civic", "library", "community"]):
        out["public_poi_n"] = 1
        out["poi_weight"] = 0.40
    return out


def classify_building(occupancy):
    text = safe_str(occupancy).lower()
    out = {
        "res_bld_n": 0,
        "com_bld_n": 0,
        "edu_bld_n": 0,
        "health_bld_n": 0,
        "public_bld_n": 0,
        "industrial_bld_n": 0,
        "bld_weight": 0.25,
    }
    if any(k in text for k in ["res", "residential", "house", "apart", "rumah", "hunian"]):
        out["res_bld_n"] = 1
        out["bld_weight"] = 0.45
    elif any(k in text for k in ["com", "commercial", "retail", "shop", "office", "hotel", "mall", "toko", "kantor"]):
        out["com_bld_n"] = 1
        out["bld_weight"] = 0.75
    elif any(k in text for k in ["school", "education", "university", "sekolah", "kampus"]):
        out["edu_bld_n"] = 1
        out["bld_weight"] = 0.95
    elif any(k in text for k in ["health", "hospital", "clinic", "puskesmas", "rumah sakit"]):
        out["health_bld_n"] = 1
        out["bld_weight"] = 0.85
    elif any(k in text for k in ["public", "government", "civic", "worship", "religion"]):
        out["public_bld_n"] = 1
        out["bld_weight"] = 0.55
    elif any(k in text for k in ["ind", "industrial", "warehouse", "factory", "pabrik", "gudang"]):
        out["industrial_bld_n"] = 1
        out["bld_weight"] = 0.50
    return out


def classify_mapillary_value(value, is_traffic_sign=False):
    v = safe_str(value).lower()
    out = defaultdict(int)
    out["mapillary_total"] = 1

    # Physical / marking detections from Mapillary point layer.
    if "crosswalk" in v:
        out["crosswalk_n"] += 1
    if "stop-line" in v:
        out["stopline_n"] += 1
    if "traffic-light--pedestrians" in v:
        out["ped_signal_n"] += 1
        out["trafficlight_n"] += 1
    elif "traffic-light" in v:
        out["trafficlight_n"] += 1
    if "street-light" in v:
        out["streetlight_n"] += 1
    if "bicycle" in v or "bicycles" in v or "bike" in v:
        out["bike_mark_n"] += 1
    if v.startswith("marking"):
        out["road_mark_n"] += 1

    # Roadside friction and visual clutter.
    if any(k in v for k in ["advertisement", "sign--store", "store"]):
        out["visual_clutter_n"] += 1
        out["friction_n"] += 1
    if any(k in v for k in ["support--pole", "utility-pole", "manhole", "catch-basin", "junction-box", "trash-can", "bench"]):
        out["obstruction_n"] += 1
        out["friction_n"] += 1
    if "construction" in v or "roadworks" in v:
        out["roadworks_n"] += 1
        out["friction_n"] += 1

    # Traffic sign layer.
    if is_traffic_sign:
        out["sign_total"] += 1
        if "maximum-speed-limit-30" in v or "speed-limit-zone" in v:
            out["speed30_n"] += 1
            out["speed_limit_n"] += 1
        elif "speed-limit" in v or "maximum-speed-limit" in v:
            out["speed_limit_n"] += 1
        if "pedestrians-crossing" in v or "pedestrian-crossing" in v:
            out["ped_sign_n"] += 1
        if "children" in v or "school" in v:
            out["school_sign_n"] += 1
        if "no-entry" in v:
            out["no_entry_n"] += 1
        if "no-stopping" in v:
            out["no_stop_n"] += 1
        if "no-parking" in v:
            out["no_park_n"] += 1
        if "parking" in v:
            out["parking_sign_n"] += 1
        if "roadworks" in v:
            out["roadworks_n"] += 1
            out["warning_sign_n"] += 1
        if "warning" in v:
            out["warning_sign_n"] += 1
        if "one-way" in v:
            out["oneway_n"] += 1
        if "yield" in v:
            out["yield_n"] += 1
        if "turn" in v:
            out["turn_restrict_n"] += 1
        if "pedestrians-only" in v or "shared-path" in v:
            out["ped_priority_n"] += 1
        if "bicycles" in v or "bicycle" in v:
            out["bike_sign_n"] += 1
            out["bike_mark_n"] += 1
    return dict(out)


# -----------------------------------------------------------------------------
# Processing algorithm
# -----------------------------------------------------------------------------

class UrbanSafeIDRoadSafetyDiagnostic(QgsProcessingAlgorithm):
    BOUNDARY = "BOUNDARY"
    ROADS = "ROADS"
    ROAD_CLASS_FIELD = "ROAD_CLASS_FIELD"
    BUILDINGS = "BUILDINGS"
    BUILDING_OCC_FIELD = "BUILDING_OCCUPANCY_FIELD"
    BUILDING_HEIGHT_FIELD = "BUILDING_HEIGHT_FIELD"
    POI = "POI"
    POI_NAME_FIELD = "POI_NAME_FIELD"
    POI_CATEGORY_FIELD = "POI_CATEGORY_FIELD"
    MAPILLARY_POINTS = "MAPILLARY_POINTS"
    MAPILLARY_POINTS_FIELD = "MAPILLARY_POINTS_VALUE_FIELD"
    MAPILLARY_SIGNS = "MAPILLARY_SIGNS"
    MAPILLARY_SIGNS_FIELD = "MAPILLARY_SIGNS_VALUE_FIELD"
    SEGMENT_LENGTH = "SEGMENT_LENGTH"
    SNAP_DISTANCE = "SNAP_DISTANCE"
    POI_BUFFER = "POI_BUFFER"
    BUILDING_BUFFER = "BUILDING_BUFFER"
    INTERSECTION_BUFFER = "INTERSECTION_BUFFER"
    BLOCK_MODE = "BLOCK_MODE"
    EXISTING_BLOCKS = "EXISTING_BLOCKS"
    BLOCK_GRID_SIZE = "BLOCK_GRID_SIZE"
    ROAD_BUFFER_BLOCK_DISTANCE = "ROAD_BUFFER_BLOCK_DISTANCE"
    MAKE_PNG = "MAKE_PNG"
    PNG_MODE = "PNG_MODE"
    MAKE_HTML = "MAKE_HTML"
    ADD_TO_PROJECT = "ADD_TO_PROJECT"
    OUTPUT_FOLDER = "OUTPUT_FOLDER"

    def tr(self, text):
        return QCoreApplication.translate("UrbanSafeID", text)

    def createInstance(self):
        return UrbanSafeIDRoadSafetyDiagnostic()

    def name(self):
        return "urbansafeid_road_safety_diagnostic"

    def displayName(self):
        return "UrbanSafeID: Urban Road Safety Diagnostic"

    def shortHelpString(self):
        return (
            "UrbanSafeID builds a proactive road-safety risk proxy from boundary, "
            "OSM road category, building occupancy and height, POI activity, and "
            "Mapillary street-level detection layers. It creates segment-level risk, "
            "optional existing/auto-generated urban safety blocks, crossing gaps, lighting gaps, PNG maps, "
            "CSV summaries, and an HTML report. The score is intended for planning "
            "prioritization, not for direct crash prediction.\n\n"
            "Authors: Hansen Wiguna."
        )

    def initAlgorithm(self, config=None):
        self.addParameter(QgsProcessingParameterFeatureSource(
            self.BOUNDARY,
            self.tr("Boundary polygon"),
            [QgsProcessing.TypeVectorPolygon],
        ))
        self.addParameter(QgsProcessingParameterFeatureSource(
            self.ROADS,
            self.tr("Road network line layer"),
            [QgsProcessing.TypeVectorLine],
        ))
        self.addParameter(QgsProcessingParameterField(
            self.ROAD_CLASS_FIELD,
            self.tr("OSM road category field"),
            parentLayerParameterName=self.ROADS,
            type=QgsProcessingParameterField.Any,
            optional=True,
        ))

        self.addParameter(QgsProcessingParameterFeatureSource(
            self.BUILDINGS,
            self.tr("Building layer with occupancy and height (optional)"),
            [QgsProcessing.TypeVectorPolygon],
            optional=True,
        ))
        self.addParameter(QgsProcessingParameterField(
            self.BUILDING_OCC_FIELD,
            self.tr("Building occupancy field (optional)"),
            parentLayerParameterName=self.BUILDINGS,
            type=QgsProcessingParameterField.Any,
            optional=True,
        ))
        self.addParameter(QgsProcessingParameterField(
            self.BUILDING_HEIGHT_FIELD,
            self.tr("Building height field (optional)"),
            parentLayerParameterName=self.BUILDINGS,
            type=QgsProcessingParameterField.Numeric,
            optional=True,
        ))

        self.addParameter(QgsProcessingParameterFeatureSource(
            self.POI,
            self.tr("POI point layer with name and category (optional)"),
            [QgsProcessing.TypeVectorPoint],
            optional=True,
        ))
        self.addParameter(QgsProcessingParameterField(
            self.POI_NAME_FIELD,
            self.tr("POI name field (optional)"),
            parentLayerParameterName=self.POI,
            type=QgsProcessingParameterField.Any,
            optional=True,
        ))
        self.addParameter(QgsProcessingParameterField(
            self.POI_CATEGORY_FIELD,
            self.tr("POI category field (optional)"),
            parentLayerParameterName=self.POI,
            type=QgsProcessingParameterField.Any,
            optional=True,
        ))

        self.addParameter(QgsProcessingParameterFeatureSource(
            self.MAPILLARY_POINTS,
            self.tr("Mapillary point detections layer already loaded in QGIS (optional)"),
            [QgsProcessing.TypeVectorPoint],
            optional=True,
        ))
        self.addParameter(QgsProcessingParameterField(
            self.MAPILLARY_POINTS_FIELD,
            self.tr("Mapillary point object/value field (usually 'value')"),
            parentLayerParameterName=self.MAPILLARY_POINTS,
            type=QgsProcessingParameterField.Any,
            optional=True,
        ))

        self.addParameter(QgsProcessingParameterFeatureSource(
            self.MAPILLARY_SIGNS,
            self.tr("Mapillary traffic-sign detections layer already loaded in QGIS (optional)"),
            [QgsProcessing.TypeVectorPoint],
            optional=True,
        ))
        self.addParameter(QgsProcessingParameterField(
            self.MAPILLARY_SIGNS_FIELD,
            self.tr("Mapillary traffic-sign value field (usually 'value')"),
            parentLayerParameterName=self.MAPILLARY_SIGNS,
            type=QgsProcessingParameterField.Any,
            optional=True,
        ))

        self.addParameter(QgsProcessingParameterNumber(
            self.SEGMENT_LENGTH,
            self.tr("Road segment length in meters"),
            QgsProcessingParameterNumber.Double,
            defaultValue=100.0,
            minValue=20.0,
            maxValue=1000.0,
        ))
        self.addParameter(QgsProcessingParameterNumber(
            self.SNAP_DISTANCE,
            self.tr("Mapillary snap distance to road in meters"),
            QgsProcessingParameterNumber.Double,
            defaultValue=15.0,
            minValue=1.0,
            maxValue=100.0,
        ))
        self.addParameter(QgsProcessingParameterNumber(
            self.POI_BUFFER,
            self.tr("POI influence distance to road segment in meters"),
            QgsProcessingParameterNumber.Double,
            defaultValue=100.0,
            minValue=5.0,
            maxValue=1000.0,
        ))
        self.addParameter(QgsProcessingParameterNumber(
            self.BUILDING_BUFFER,
            self.tr("Building influence distance to road segment in meters"),
            QgsProcessingParameterNumber.Double,
            defaultValue=50.0,
            minValue=1.0,
            maxValue=500.0,
        ))
        self.addParameter(QgsProcessingParameterNumber(
            self.INTERSECTION_BUFFER,
            self.tr("Intersection influence distance to road segment in meters"),
            QgsProcessingParameterNumber.Double,
            defaultValue=30.0,
            minValue=1.0,
            maxValue=200.0,
        ))

        self.addParameter(QgsProcessingParameterEnum(
            self.BLOCK_MODE,
            self.tr("Block mode"),
            options=[
                "No block",
                "Use existing block layer",
                "Road-defined urban block",
                "Road-buffer safety catchment block",
                "Regular grid block",
            ],
            defaultValue=1,
        ))
        self.addParameter(QgsProcessingParameterFeatureSource(
            self.EXISTING_BLOCKS,
            self.tr("Existing block polygon layer (used when Block mode = Use existing block layer)"),
            [QgsProcessing.TypeVectorPolygon],
            optional=True,
        ))
        self.addParameter(QgsProcessingParameterNumber(
            self.BLOCK_GRID_SIZE,
            self.tr("Grid block size in meters"),
            QgsProcessingParameterNumber.Double,
            defaultValue=250.0,
            minValue=50.0,
            maxValue=2000.0,
        ))
        self.addParameter(QgsProcessingParameterNumber(
            self.ROAD_BUFFER_BLOCK_DISTANCE,
            self.tr("Road-buffer block distance in meters"),
            QgsProcessingParameterNumber.Double,
            defaultValue=75.0,
            minValue=10.0,
            maxValue=500.0,
        ))

        self.addParameter(QgsProcessingParameterBoolean(
            self.MAKE_PNG,
            self.tr("Create PNG maps and charts"),
            defaultValue=True,
        ))
        self.addParameter(QgsProcessingParameterEnum(
            self.PNG_MODE,
            self.tr("PNG output mode"),
            options=[
                self.tr("Charts only - safest, no map rendering"),
                self.tr("Safe maps + charts - recommended"),
                self.tr("Full maps + charts - heavier"),
            ],
            defaultValue=1,
        ))
        self.addParameter(QgsProcessingParameterBoolean(
            self.MAKE_HTML,
            self.tr("Create HTML report"),
            defaultValue=True,
        ))
        self.addParameter(QgsProcessingParameterBoolean(
            self.ADD_TO_PROJECT,
            self.tr("Add output layers to current QGIS project"),
            defaultValue=True,
        ))
        self.addParameter(QgsProcessingParameterFolderDestination(
            self.OUTPUT_FOLDER,
            self.tr("Output folder"),
        ))

    # ------------------------------------------------------------------
    # Main process
    # ------------------------------------------------------------------
    def processAlgorithm(self, parameters, context, feedback):
        if processing is None:
            raise QgsProcessingException("The QGIS processing module is not available.")

        output_folder = ensure_dir(self.parameterAsString(parameters, self.OUTPUT_FOLDER, context))
        make_png = self.parameterAsBoolean(parameters, self.MAKE_PNG, context)
        png_mode = self.parameterAsEnum(parameters, self.PNG_MODE, context)
        make_html = self.parameterAsBoolean(parameters, self.MAKE_HTML, context)
        add_to_project = self.parameterAsBoolean(parameters, self.ADD_TO_PROJECT, context)

        segment_length = self.parameterAsDouble(parameters, self.SEGMENT_LENGTH, context)
        snap_distance = self.parameterAsDouble(parameters, self.SNAP_DISTANCE, context)
        poi_buffer = self.parameterAsDouble(parameters, self.POI_BUFFER, context)
        bld_buffer = self.parameterAsDouble(parameters, self.BUILDING_BUFFER, context)
        intersection_buffer = self.parameterAsDouble(parameters, self.INTERSECTION_BUFFER, context)
        block_mode = self.parameterAsEnum(parameters, self.BLOCK_MODE, context)
        block_grid_size = self.parameterAsDouble(parameters, self.BLOCK_GRID_SIZE, context)
        road_buffer_block_distance = self.parameterAsDouble(parameters, self.ROAD_BUFFER_BLOCK_DISTANCE, context)

        road_class_field = self.parameterAsString(parameters, self.ROAD_CLASS_FIELD, context)
        bld_occ_field = self.parameterAsString(parameters, self.BUILDING_OCC_FIELD, context)
        bld_height_field = self.parameterAsString(parameters, self.BUILDING_HEIGHT_FIELD, context)
        poi_name_field = self.parameterAsString(parameters, self.POI_NAME_FIELD, context)
        poi_cat_field = self.parameterAsString(parameters, self.POI_CATEGORY_FIELD, context)

        mapillary_points_value_field = self.parameterAsString(parameters, self.MAPILLARY_POINTS_FIELD, context)
        mapillary_signs_value_field = self.parameterAsString(parameters, self.MAPILLARY_SIGNS_FIELD, context)

        feedback.pushInfo("UrbanSafeID: preparing and harmonizing input layers...")
        boundary_layer = self.parameterAsVectorLayer(parameters, self.BOUNDARY, context)
        roads_layer = self.parameterAsVectorLayer(parameters, self.ROADS, context)
        buildings_layer = self.parameterAsVectorLayer(parameters, self.BUILDINGS, context)
        poi_layer = self.parameterAsVectorLayer(parameters, self.POI, context)
        mapillary_points_layer = self.parameterAsVectorLayer(parameters, self.MAPILLARY_POINTS, context)
        mapillary_signs_layer = self.parameterAsVectorLayer(parameters, self.MAPILLARY_SIGNS, context)
        existing_blocks_layer = self.parameterAsVectorLayer(parameters, self.EXISTING_BLOCKS, context)

        if boundary_layer is None or not boundary_layer.isValid():
            raise QgsProcessingException("Boundary layer is invalid.")
        if roads_layer is None or not roads_layer.isValid():
            raise QgsProcessingException("Road layer is invalid.")

        target_crs = self._metric_crs(boundary_layer, feedback)
        feedback.pushInfo(f"UrbanSafeID: metric analysis CRS = {target_crs.authid()}")

        boundary_m = self._fix_reproject(boundary_layer, target_crs, context, feedback, "boundary_metric")
        roads_m = self._fix_reproject_clip(roads_layer, boundary_m, target_crs, context, feedback, "roads_metric")
        buildings_m = self._fix_reproject_clip(buildings_layer, boundary_m, target_crs, context, feedback, "buildings_metric") if buildings_layer else None
        poi_m = self._fix_reproject_clip(poi_layer, boundary_m, target_crs, context, feedback, "poi_metric") if poi_layer else None

        map_points_m = self._fix_reproject_clip(mapillary_points_layer, boundary_m, target_crs, context, feedback, "mapillary_points_metric") if mapillary_points_layer else None
        map_signs_m = self._fix_reproject_clip(mapillary_signs_layer, boundary_m, target_crs, context, feedback, "mapillary_signs_metric") if mapillary_signs_layer else None
        existing_blocks_m = self._fix_reproject_clip(existing_blocks_layer, boundary_m, target_crs, context, feedback, "existing_blocks_metric") if existing_blocks_layer else None

        feedback.pushInfo("UrbanSafeID: segmenting road network...")
        segmented_roads = self._split_roads(roads_m, segment_length, context, feedback)
        road_segments, seg_stats = self._create_segment_base_layer(segmented_roads, road_class_field, target_crs, feedback)

        if road_segments.featureCount() == 0:
            raise QgsProcessingException("No road segment was created. Check the road layer and boundary.")

        feedback.pushInfo(f"UrbanSafeID: created {road_segments.featureCount()} road segments.")

        segment_geoms = {}
        segment_features = list(road_segments.getFeatures())
        segment_index = build_spatial_index(segment_features, store_geometries=True)
        for f in segment_features:
            segment_geoms[f.id()] = QgsGeometry(f.geometry())

        # Update segment stats with feature id mapping.
        fid_to_seg_id = {}
        for f in segment_features:
            fid_to_seg_id[f.id()] = safe_str(f["seg_id"])

        feedback.pushInfo("UrbanSafeID: detecting intersection risk points...")
        intersection_layer = self._create_intersection_points(roads_m, target_crs, feedback)
        self._aggregate_intersections_to_segments(intersection_layer, segment_index, segment_geoms, fid_to_seg_id, seg_stats, intersection_buffer)

        if poi_m:
            feedback.pushInfo("UrbanSafeID: aggregating POI activity to road segments...")
            self._aggregate_poi_to_segments(poi_m, poi_name_field, poi_cat_field, segment_index, segment_geoms, fid_to_seg_id, seg_stats, poi_buffer, feedback)

        if buildings_m:
            feedback.pushInfo("UrbanSafeID: aggregating building pressure to road segments...")
            self._aggregate_buildings_to_segments(buildings_m, bld_occ_field, bld_height_field, segment_index, segment_geoms, fid_to_seg_id, seg_stats, bld_buffer, feedback)

        if map_points_m:
            feedback.pushInfo("UrbanSafeID: snapping Mapillary point detections to road segments...")
            self._aggregate_mapillary_to_segments(map_points_m, mapillary_points_value_field, False, segment_index, segment_geoms, fid_to_seg_id, seg_stats, snap_distance, feedback)

        if map_signs_m:
            feedback.pushInfo("UrbanSafeID: snapping Mapillary traffic signs to road segments...")
            self._aggregate_mapillary_to_segments(map_signs_m, mapillary_signs_value_field, True, segment_index, segment_geoms, fid_to_seg_id, seg_stats, snap_distance, feedback)

        feedback.pushInfo("UrbanSafeID: computing road safety index and recommendations...")
        road_result = self._build_scored_segment_layer(road_segments, seg_stats, target_crs, feedback)

        feedback.pushInfo("UrbanSafeID: creating safety gap points...")
        gap_layer = self._create_safety_gap_points(road_result, target_crs, feedback)

        feedback.pushInfo("UrbanSafeID: enriching intersection risk points...")
        intersection_risk_layer = self._score_intersection_points(intersection_layer, road_result, target_crs, intersection_buffer, feedback)

        block_layer = None
        if block_mode > 0:
            feedback.pushInfo("UrbanSafeID: creating and scoring urban safety blocks...")
            block_layer = self._create_and_score_blocks(
                block_mode,
                existing_blocks_m,
                boundary_m,
                roads_m,
                road_result,
                target_crs,
                block_grid_size,
                road_buffer_block_distance,
                context,
                feedback,
            )

        # Write outputs.
        gpkg = os.path.join(output_folder, "UrbanSafeID_outputs.gpkg")
        if os.path.exists(gpkg):
            try:
                os.remove(gpkg)
            except Exception:
                pass

        write_layer_to_gpkg(road_result, gpkg, "road_safety_segments", overwrite_file=True)
        add_to_project_if_requested(gpkg, "road_safety_segments", add_to_project)

        write_layer_to_gpkg(gap_layer, gpkg, "safety_gap_points")
        add_to_project_if_requested(gpkg, "safety_gap_points", add_to_project)

        write_layer_to_gpkg(intersection_risk_layer, gpkg, "intersection_risk_points")
        add_to_project_if_requested(gpkg, "intersection_risk_points", add_to_project)

        if block_layer and block_layer.featureCount() > 0:
            write_layer_to_gpkg(block_layer, gpkg, "urban_safety_blocks")
            add_to_project_if_requested(gpkg, "urban_safety_blocks", add_to_project)

        feedback.pushInfo("UrbanSafeID: writing CSV summaries...")
        csv_paths = self._write_csv_outputs(road_result, block_layer, gap_layer, output_folder)

        png_paths = []
        if make_png:
            feedback.pushInfo("UrbanSafeID: creating PNG maps and charts...")
            png_paths = self._create_png_outputs(
                road_result,
                block_layer,
                gap_layer,
                intersection_risk_layer,
                output_folder,
                feedback,
                make_block_outputs=(block_layer is not None and block_layer.featureCount() > 0),
                png_mode=png_mode,
            )

        html_path = ""
        if make_html:
            feedback.pushInfo("UrbanSafeID: creating HTML report...")
            html_path = self._create_html_report(road_result, block_layer, gap_layer, png_paths, csv_paths, output_folder)

        feedback.pushInfo("UrbanSafeID completed successfully.")
        return {
            "OUTPUT_FOLDER": output_folder,
            "OUTPUT_GPKG": gpkg,
            "HTML_REPORT": html_path,
        }

    # ------------------------------------------------------------------
    # Layer preparation
    # ------------------------------------------------------------------
    def _metric_crs(self, boundary_layer, feedback):
        try:
            extent = boundary_layer.extent()
            center = QgsPointXY((extent.xMinimum() + extent.xMaximum()) / 2.0, (extent.yMinimum() + extent.yMaximum()) / 2.0)
            src_crs = boundary_layer.crs()
            wgs84 = QgsCoordinateReferenceSystem("EPSG:4326")
            if src_crs and src_crs.isValid() and src_crs != wgs84:
                trf = QgsCoordinateTransform(src_crs, wgs84, QgsProject.instance())
                center = trf.transform(center)
            lon, lat = center.x(), center.y()
            if lon < -180 or lon > 180 or lat < -90 or lat > 90:
                return QgsCoordinateReferenceSystem("EPSG:3857")
            zone = int(math.floor((lon + 180.0) / 6.0) + 1)
            zone = max(1, min(60, zone))
            epsg = 32600 + zone if lat >= 0 else 32700 + zone
            crs = QgsCoordinateReferenceSystem(f"EPSG:{epsg}")
            return crs if crs.isValid() else QgsCoordinateReferenceSystem("EPSG:3857")
        except Exception as exc:
            feedback.pushWarning(f"Failed to infer UTM CRS, using EPSG:3857. Detail: {exc}")
            return QgsCoordinateReferenceSystem("EPSG:3857")

    def _as_vector_layer(self, obj, context, name):
        """Normalize QGIS processing outputs to a QgsVectorLayer object.

        In QGIS 3.40 on Windows, child algorithms with OUTPUT='memory:' can
        return either a QgsVectorLayer object or a string layer id/source. The
        previous version assumed it was always an object, which caused:
        'str' object has no attribute 'crs'.
        """
        if obj is None:
            return None
        if isinstance(obj, QgsVectorLayer):
            return obj if obj.isValid() else None
        # Some QGIS objects behave like a vector layer without being exactly QgsVectorLayer.
        try:
            if hasattr(obj, "isValid") and hasattr(obj, "getFeatures") and obj.isValid():
                return obj
        except Exception:
            pass
        if isinstance(obj, str):
            # First try QGIS processing context/project lookup for memory layer ids.
            try:
                lyr = QgsProcessingUtils.mapLayerFromString(obj, context)
                if lyr and lyr.isValid():
                    return lyr
            except Exception:
                pass
            try:
                lyr = QgsProject.instance().mapLayer(obj)
                if lyr and lyr.isValid():
                    return lyr
            except Exception:
                pass
            # If it is a file path/source string, OGR can open it.
            try:
                lyr = QgsVectorLayer(obj, name, "ogr")
                if lyr and lyr.isValid():
                    return lyr
            except Exception:
                pass
        return None

    def _processing_output_layer(self, res, key, context, name):
        out = res.get(key) if isinstance(res, dict) else None
        lyr = self._as_vector_layer(out, context, name)
        if lyr is None or not lyr.isValid():
            raise QgsProcessingException(f"Processing output for {name} could not be resolved as a valid vector layer.")
        return lyr

    def _fix_reproject(self, layer, target_crs, context, feedback, name):
        if layer is None:
            return None
        current = self._as_vector_layer(layer, context, name)
        if current is None or not current.isValid():
            raise QgsProcessingException(f"Input layer for {name} is invalid or cannot be resolved.")

        try:
            res = processing.run("native:fixgeometries", {
                "INPUT": current,
                "OUTPUT": "memory:",
            }, context=context, feedback=feedback, is_child_algorithm=True)
            current = self._processing_output_layer(res, "OUTPUT", context, f"{name}_fixed")
        except Exception as exc:
            feedback.pushWarning(f"Fix geometries skipped/failed for {name}; continuing with original layer. Detail: {exc}")

        try:
            cur_crs = current.crs()
            if (not cur_crs.isValid()) or cur_crs != target_crs:
                res = processing.run("native:reprojectlayer", {
                    "INPUT": current,
                    "TARGET_CRS": target_crs,
                    "OUTPUT": "memory:",
                }, context=context, feedback=feedback, is_child_algorithm=True)
                current = self._processing_output_layer(res, "OUTPUT", context, f"{name}_reprojected")
        except Exception as exc:
            raise QgsProcessingException(f"Failed to reproject {name}: {exc}")
        return current

    def _fix_reproject_clip(self, layer, boundary_m, target_crs, context, feedback, name):
        if layer is None:
            return None
        current = self._fix_reproject(layer, target_crs, context, feedback, name)
        boundary_m = self._as_vector_layer(boundary_m, context, "boundary_metric")
        try:
            res = processing.run("native:clip", {
                "INPUT": current,
                "OVERLAY": boundary_m,
                "OUTPUT": "memory:",
            }, context=context, feedback=feedback, is_child_algorithm=True)
            current = self._processing_output_layer(res, "OUTPUT", context, f"{name}_clipped")
        except Exception as exc:
            feedback.pushWarning(f"Clip failed for {name}; using reprojected layer. Detail: {exc}")
        return current

    def _load_mapillary_file(self, file_path, boundary_m, target_crs, context, feedback, name):
        if not file_path or not os.path.exists(file_path):
            feedback.pushWarning(f"{name}: file not found or empty path. Skipped.")
            return None
        layer = QgsVectorLayer(file_path, name, "ogr")
        if not layer.isValid():
            feedback.pushWarning(f"{name}: OGR could not read file. Trying manual GeoJSON parser.")
            layer = self._manual_geojson_point_layer(file_path, name)
        if not layer or not layer.isValid() or layer.featureCount() == 0:
            feedback.pushWarning(f"{name}: no valid point feature. Skipped.")
            return None
        return self._fix_reproject_clip(layer, boundary_m, target_crs, context, feedback, name)

    def _manual_geojson_point_layer(self, file_path, name):
        try:
            with open(file_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            crs = QgsCoordinateReferenceSystem("EPSG:4326")
            fields = QgsFields()
            fields.append(QgsField("id", QVariant.String))
            fields.append(QgsField("value", QVariant.String))
            fields.append(QgsField("first_seen", QVariant.String))
            fields.append(QgsField("last_seen", QVariant.String))
            vl = make_memory_layer("Point", crs, name, fields)
            feats = data.get("features", []) if isinstance(data, dict) else []
            for item in feats:
                geom = item.get("geometry") or {}
                props = item.get("properties") or {}
                if geom.get("type") != "Point":
                    continue
                coords = geom.get("coordinates") or []
                if len(coords) < 2:
                    continue
                pt = QgsPointXY(float(coords[0]), float(coords[1]))
                add_feature(vl, QgsGeometry.fromPointXY(pt), [
                    safe_str(props.get("id", "")),
                    safe_str(props.get("value", "")),
                    safe_str(props.get("first_seen_at", "")),
                    safe_str(props.get("last_seen_at", "")),
                ])
            vl.updateExtents()
            return vl
        except Exception:
            return None

    def _split_roads(self, roads_m, segment_length, context, feedback):
        try:
            res = processing.run("native:splitlinesbylength", {
                "INPUT": roads_m,
                "LENGTH": segment_length,
                "OUTPUT": "memory:",
            }, context=context, feedback=feedback, is_child_algorithm=True)
            out = self._processing_output_layer(res, "OUTPUT", context, "segmented_roads")
            if out and out.isValid() and out.featureCount() > 0:
                return out
        except Exception as exc:
            feedback.pushWarning(f"native:splitlinesbylength failed; using fallback segmentation. Detail: {exc}")
        return self._fallback_segment_roads(roads_m, segment_length, feedback)

    def _fallback_segment_roads(self, roads_m, segment_length, feedback):
        # Straight chord approximation using interpolated points.
        vl = QgsVectorLayer(f"LineString?crs={roads_m.crs().authid()}", "segmented_roads_fallback", "memory")
        pr = vl.dataProvider()
        pr.addAttributes(roads_m.fields())
        vl.updateFields()
        new_features = []
        for f in roads_m.getFeatures():
            geom = f.geometry()
            length = geometry_length(geom)
            if length <= 0:
                continue
            n = max(1, int(math.ceil(length / max(1.0, segment_length))))
            for i in range(n):
                d1 = min(length, i * segment_length)
                d2 = min(length, (i + 1) * segment_length)
                if d2 <= d1:
                    continue
                p1g = geom.interpolate(d1)
                p2g = geom.interpolate(d2)
                if p1g.isEmpty() or p2g.isEmpty():
                    continue
                p1 = p1g.asPoint()
                p2 = p2g.asPoint()
                nf = QgsFeature(vl.fields())
                nf.setGeometry(QgsGeometry.fromPolylineXY([QgsPointXY(p1), QgsPointXY(p2)]))
                nf.setAttributes(f.attributes())
                new_features.append(nf)
        pr.addFeatures(new_features)
        vl.updateExtents()
        feedback.pushWarning("Fallback segmentation approximates curved roads as short straight chords.")
        return vl

    # ------------------------------------------------------------------
    # Segment base and aggregations
    # ------------------------------------------------------------------
    def _segment_fields(self):
        fields = QgsFields()
        specs = [
            ("seg_id", QVariant.String),
            ("road_class", QVariant.String),
            ("seg_len_m", QVariant.Double),
            ("road_w", QVariant.Double),
            ("poi_total", QVariant.Int),
            ("poi_vuln", QVariant.Int),
            ("school_poi", QVariant.Int),
            ("health_poi", QVariant.Int),
            ("transit_poi", QVariant.Int),
            ("religion_poi", QVariant.Int),
            ("commercial_poi", QVariant.Int),
            ("public_poi", QVariant.Int),
            ("building_n", QVariant.Int),
            ("res_bld_n", QVariant.Int),
            ("com_bld_n", QVariant.Int),
            ("edu_bld_n", QVariant.Int),
            ("health_bld_n", QVariant.Int),
            ("public_bld_n", QVariant.Int),
            ("industrial_bld_n", QVariant.Int),
            ("mean_height", QVariant.Double),
            ("max_height", QVariant.Double),
            ("intersection_n", QVariant.Int),
            ("mapillary_n", QVariant.Int),
            ("sign_total", QVariant.Int),
            ("crosswalk_n", QVariant.Int),
            ("stopline_n", QVariant.Int),
            ("trafficlight_n", QVariant.Int),
            ("ped_signal_n", QVariant.Int),
            ("streetlight_n", QVariant.Int),
            ("bike_mark_n", QVariant.Int),
            ("speed30_n", QVariant.Int),
            ("speed_limit_n", QVariant.Int),
            ("ped_sign_n", QVariant.Int),
            ("school_sign_n", QVariant.Int),
            ("warning_sign_n", QVariant.Int),
            ("no_entry_n", QVariant.Int),
            ("no_stop_n", QVariant.Int),
            ("no_park_n", QVariant.Int),
            ("roadworks_n", QVariant.Int),
            ("oneway_n", QVariant.Int),
            ("yield_n", QVariant.Int),
            ("turn_restrict_n", QVariant.Int),
            ("ped_priority_n", QVariant.Int),
            ("friction_n", QVariant.Int),
            ("visual_clutter", QVariant.Int),
            ("obstruction_n", QVariant.Int),
            ("asset_n", QVariant.Int),
            ("exposure_s", QVariant.Double),
            ("attractor_s", QVariant.Double),
            ("built_s", QVariant.Double),
            ("conflict_s", QVariant.Double),
            ("friction_s", QVariant.Double),
            ("protect_s", QVariant.Double),
            ("risk_raw", QVariant.Double),
            ("risk_index", QVariant.Double),
            ("risk_class", QVariant.String),
            ("priority", QVariant.Int),
            ("recommend", QVariant.String),
        ]
        for name, typ in specs:
            fields.append(QgsField(name, typ))
        return fields

    def _empty_stats(self):
        return {
            "poi_total": 0,
            "poi_vuln": 0,
            "poi_weight_sum": 0.0,
            "school_poi_n": 0,
            "health_poi_n": 0,
            "transit_poi_n": 0,
            "religion_poi_n": 0,
            "commercial_poi_n": 0,
            "public_poi_n": 0,
            "building_n": 0,
            "bld_weight_sum": 0.0,
            "res_bld_n": 0,
            "com_bld_n": 0,
            "edu_bld_n": 0,
            "health_bld_n": 0,
            "public_bld_n": 0,
            "industrial_bld_n": 0,
            "height_sum": 0.0,
            "height_count": 0,
            "max_height": 0.0,
            "intersection_n": 0,
            "mapillary_total": 0,
            "sign_total": 0,
            "crosswalk_n": 0,
            "stopline_n": 0,
            "trafficlight_n": 0,
            "ped_signal_n": 0,
            "streetlight_n": 0,
            "bike_mark_n": 0,
            "speed30_n": 0,
            "speed_limit_n": 0,
            "ped_sign_n": 0,
            "school_sign_n": 0,
            "warning_sign_n": 0,
            "no_entry_n": 0,
            "no_stop_n": 0,
            "no_park_n": 0,
            "roadworks_n": 0,
            "oneway_n": 0,
            "yield_n": 0,
            "turn_restrict_n": 0,
            "ped_priority_n": 0,
            "friction_n": 0,
            "visual_clutter_n": 0,
            "obstruction_n": 0,
            "asset_n": 0,
        }

    def _create_segment_base_layer(self, segmented_roads, road_class_field, target_crs, feedback):
        fields = self._segment_fields()
        out = make_memory_layer("LineString", target_crs, "road_safety_segments_base", fields)
        stats = {}
        features = []
        i = 1
        for f in segmented_roads.getFeatures():
            geom = f.geometry()
            if geom is None or geom.isEmpty() or geometry_length(geom) <= 0:
                continue
            rc = safe_str(get_field_value(f, road_class_field, "unknown")) if road_class_field else "unknown"
            rw = road_exposure_weight(rc)
            seg_id = f"S{i:06d}"
            st = self._empty_stats()
            st["seg_id"] = seg_id
            st["road_class"] = rc
            st["seg_len_m"] = geometry_length(geom)
            st["road_w"] = rw
            stats[seg_id] = st
            attrs = self._attrs_from_stats(st, scored=False)
            nf = QgsFeature(out.fields())
            nf.setGeometry(QgsGeometry(geom))
            nf.setAttributes(attrs)
            features.append(nf)
            i += 1
        out.dataProvider().addFeatures(features)
        out.updateExtents()
        return out, stats

    def _attrs_from_stats(self, st, scored=True):
        mean_height = st["height_sum"] / st["height_count"] if st.get("height_count", 0) else 0.0
        values = [
            st.get("seg_id", ""),
            st.get("road_class", ""),
            round(st.get("seg_len_m", 0.0), 2),
            round(st.get("road_w", 0.0), 3),
            int(st.get("poi_total", 0)),
            int(st.get("poi_vuln", 0)),
            int(st.get("school_poi_n", 0)),
            int(st.get("health_poi_n", 0)),
            int(st.get("transit_poi_n", 0)),
            int(st.get("religion_poi_n", 0)),
            int(st.get("commercial_poi_n", 0)),
            int(st.get("public_poi_n", 0)),
            int(st.get("building_n", 0)),
            int(st.get("res_bld_n", 0)),
            int(st.get("com_bld_n", 0)),
            int(st.get("edu_bld_n", 0)),
            int(st.get("health_bld_n", 0)),
            int(st.get("public_bld_n", 0)),
            int(st.get("industrial_bld_n", 0)),
            round(mean_height, 2),
            round(st.get("max_height", 0.0), 2),
            int(st.get("intersection_n", 0)),
            int(st.get("mapillary_total", 0)),
            int(st.get("sign_total", 0)),
            int(st.get("crosswalk_n", 0)),
            int(st.get("stopline_n", 0)),
            int(st.get("trafficlight_n", 0)),
            int(st.get("ped_signal_n", 0)),
            int(st.get("streetlight_n", 0)),
            int(st.get("bike_mark_n", 0)),
            int(st.get("speed30_n", 0)),
            int(st.get("speed_limit_n", 0)),
            int(st.get("ped_sign_n", 0)),
            int(st.get("school_sign_n", 0)),
            int(st.get("warning_sign_n", 0)),
            int(st.get("no_entry_n", 0)),
            int(st.get("no_stop_n", 0)),
            int(st.get("no_park_n", 0)),
            int(st.get("roadworks_n", 0)),
            int(st.get("oneway_n", 0)),
            int(st.get("yield_n", 0)),
            int(st.get("turn_restrict_n", 0)),
            int(st.get("ped_priority_n", 0)),
            int(st.get("friction_n", 0)),
            int(st.get("visual_clutter_n", 0)),
            int(st.get("obstruction_n", 0)),
            int(st.get("asset_n", 0)),
            round(st.get("exposure_s", 0.0), 2),
            round(st.get("attractor_s", 0.0), 2),
            round(st.get("built_s", 0.0), 2),
            round(st.get("conflict_s", 0.0), 2),
            round(st.get("friction_s", 0.0), 2),
            round(st.get("protect_s", 0.0), 2),
            round(st.get("risk_raw", 0.0), 2),
            round(st.get("risk_index", 0.0), 2),
            st.get("risk_class", "Very Low"),
            int(st.get("priority", 5)),
            st.get("recommend", ""),
        ]
        return values

    def _create_intersection_points(self, roads_m, target_crs, feedback):
        fields = QgsFields()
        fields.append(QgsField("int_id", QVariant.String))
        fields.append(QgsField("degree", QVariant.Int))
        fields.append(QgsField("risk_mean", QVariant.Double))
        fields.append(QgsField("risk_max", QVariant.Double))
        fields.append(QgsField("risk_class", QVariant.String))
        layer = make_memory_layer("Point", target_crs, "intersection_risk_points_base", fields)

        tol = 3.0  # meters
        clusters = defaultdict(lambda: {"x": 0.0, "y": 0.0, "n": 0})
        for f in roads_m.getFeatures():
            for p1, p2 in first_last_points_of_line(f.geometry()):
                for p in [p1, p2]:
                    key = (round(p.x() / tol), round(p.y() / tol))
                    clusters[key]["x"] += p.x()
                    clusters[key]["y"] += p.y()
                    clusters[key]["n"] += 1
        feats = []
        i = 1
        for key, c in clusters.items():
            degree = int(c["n"])
            if degree < 3:
                continue
            x = c["x"] / degree
            y = c["y"] / degree
            nf = QgsFeature(layer.fields())
            nf.setGeometry(QgsGeometry.fromPointXY(QgsPointXY(x, y)))
            nf.setAttributes([f"I{i:06d}", degree, 0.0, 0.0, "Very Low"])
            feats.append(nf)
            i += 1
        layer.dataProvider().addFeatures(feats)
        layer.updateExtents()
        return layer

    def _aggregate_intersections_to_segments(self, intersection_layer, segment_index, segment_geoms, fid_to_seg_id, seg_stats, intersection_buffer):
        if intersection_layer is None or intersection_layer.featureCount() == 0:
            return
        for p in intersection_layer.getFeatures():
            geom = p.geometry()
            if geom is None or geom.isEmpty():
                continue
            box = geom.buffer(intersection_buffer, 5).boundingBox()
            for fid in segment_index.intersects(box):
                sg = segment_geoms.get(fid)
                if sg and sg.distance(geom) <= intersection_buffer:
                    sid = fid_to_seg_id.get(fid)
                    if sid in seg_stats:
                        seg_stats[sid]["intersection_n"] += 1

    def _aggregate_poi_to_segments(self, poi_m, name_field, cat_field, segment_index, segment_geoms, fid_to_seg_id, seg_stats, poi_buffer, feedback):
        processed = 0
        for p in poi_m.getFeatures():
            geom = p.geometry()
            pt = point_from_geometry(geom)
            if pt is None:
                continue
            pg = QgsGeometry.fromPointXY(QgsPointXY(pt))
            cls = classify_poi(get_field_value(p, name_field, ""), get_field_value(p, cat_field, ""))
            box = pg.buffer(poi_buffer, 5).boundingBox()
            touched = 0
            for fid in segment_index.intersects(box):
                sg = segment_geoms.get(fid)
                if sg and sg.distance(pg) <= poi_buffer:
                    sid = fid_to_seg_id.get(fid)
                    if sid not in seg_stats:
                        continue
                    st = seg_stats[sid]
                    st["poi_total"] += cls["poi_total"]
                    st["poi_vuln"] += cls["poi_vuln"]
                    st["poi_weight_sum"] += cls["poi_weight"]
                    st["school_poi_n"] += cls["school_poi_n"]
                    st["health_poi_n"] += cls["health_poi_n"]
                    st["transit_poi_n"] += cls["transit_poi_n"]
                    st["religion_poi_n"] += cls["religion_poi_n"]
                    st["commercial_poi_n"] += cls["commercial_poi_n"]
                    st["public_poi_n"] += cls["public_poi_n"]
                    touched += 1
            processed += 1
            if processed % 5000 == 0:
                feedback.pushInfo(f"  processed POI: {processed}")

    def _aggregate_buildings_to_segments(self, buildings_m, occ_field, height_field, segment_index, segment_geoms, fid_to_seg_id, seg_stats, bld_buffer, feedback):
        processed = 0
        for b in buildings_m.getFeatures():
            geom = b.geometry()
            if geom is None or geom.isEmpty():
                continue
            cg = geom.centroid()
            if cg is None or cg.isEmpty():
                continue
            cls = classify_building(get_field_value(b, occ_field, ""))
            height = safe_float(get_field_value(b, height_field, 0.0), 0.0) if height_field else 0.0
            box = cg.buffer(bld_buffer, 5).boundingBox()
            for fid in segment_index.intersects(box):
                sg = segment_geoms.get(fid)
                if sg and sg.distance(cg) <= bld_buffer:
                    sid = fid_to_seg_id.get(fid)
                    if sid not in seg_stats:
                        continue
                    st = seg_stats[sid]
                    st["building_n"] += 1
                    st["bld_weight_sum"] += cls["bld_weight"]
                    st["res_bld_n"] += cls["res_bld_n"]
                    st["com_bld_n"] += cls["com_bld_n"]
                    st["edu_bld_n"] += cls["edu_bld_n"]
                    st["health_bld_n"] += cls["health_bld_n"]
                    st["public_bld_n"] += cls["public_bld_n"]
                    st["industrial_bld_n"] += cls["industrial_bld_n"]
                    if height > 0:
                        st["height_sum"] += height
                        st["height_count"] += 1
                        st["max_height"] = max(st["max_height"], height)
            processed += 1
            if processed % 5000 == 0:
                feedback.pushInfo(f"  processed buildings: {processed}")

    def _aggregate_mapillary_to_segments(self, point_layer, value_field, is_sign, segment_index, segment_geoms, fid_to_seg_id, seg_stats, snap_distance, feedback):
        value_field = safe_str(value_field) or "value"
        if point_layer.fields().indexFromName(value_field) < 0:
            # Try common alternatives, including names often produced by SHP export.
            for cand in ["value", "class", "type", "object", "object_val", "obj_value", "traffic", "sign", "label", "category", "object_value"]:
                if point_layer.fields().indexFromName(cand) >= 0:
                    value_field = cand
                    break
        if point_layer.fields().indexFromName(value_field) < 0:
            feedback.pushInfo(f"  Mapillary value field '{value_field}' was not found; objects/signs will be classified as unknown.")
        processed = 0
        for p in point_layer.getFeatures():
            geom = p.geometry()
            pt = point_from_geometry(geom)
            if pt is None:
                continue
            pg = QgsGeometry.fromPointXY(QgsPointXY(pt))
            nearest = segment_index.nearestNeighbor(pt, 8)
            best_fid = None
            best_dist = None
            for fid in nearest:
                sg = segment_geoms.get(fid)
                if not sg:
                    continue
                d = sg.distance(pg)
                if best_dist is None or d < best_dist:
                    best_dist = d
                    best_fid = fid
            if best_fid is not None and best_dist is not None and best_dist <= snap_distance:
                sid = fid_to_seg_id.get(best_fid)
                if sid in seg_stats:
                    cls = classify_mapillary_value(get_field_value(p, value_field, ""), is_traffic_sign=is_sign)
                    for k, v in cls.items():
                        if k in seg_stats[sid]:
                            seg_stats[sid][k] += int(v)
                    # Safety asset composite count.
                    seg_stats[sid]["asset_n"] += (
                        cls.get("crosswalk_n", 0) + cls.get("trafficlight_n", 0) + cls.get("ped_signal_n", 0) +
                        cls.get("streetlight_n", 0) + cls.get("bike_mark_n", 0) + cls.get("speed30_n", 0) +
                        cls.get("ped_sign_n", 0) + cls.get("school_sign_n", 0) + cls.get("ped_priority_n", 0)
                    )
            processed += 1
            if processed % 10000 == 0:
                feedback.pushInfo(f"  snapped Mapillary points/signs: {processed}")

    def _build_scored_segment_layer(self, base_layer, seg_stats, target_crs, feedback):
        # Composite raw components used for normalization.
        raw = {}
        for sid, st in seg_stats.items():
            mean_height = st["height_sum"] / st["height_count"] if st.get("height_count", 0) else 0.0
            raw_attractor = st.get("poi_weight_sum", 0.0) + 1.5 * st.get("school_poi_n", 0) + 1.2 * st.get("health_poi_n", 0) + 1.2 * st.get("transit_poi_n", 0)
            raw_built = st.get("bld_weight_sum", 0.0) + 0.12 * st.get("building_n", 0) + 0.20 * st.get("com_bld_n", 0) + 0.02 * mean_height
            raw_conflict = (
                2.0 * st.get("intersection_n", 0)
                + 1.8 * st.get("roadworks_n", 0)
                + 1.2 * st.get("no_entry_n", 0)
                + 0.8 * st.get("oneway_n", 0)
                + 0.8 * st.get("turn_restrict_n", 0)
                + 0.5 * st.get("yield_n", 0)
                + 0.7 * st.get("stopline_n", 0)
            )
            raw_friction = (
                1.0 * st.get("friction_n", 0)
                + 0.7 * st.get("visual_clutter_n", 0)
                + 0.7 * st.get("obstruction_n", 0)
                + 0.8 * st.get("no_stop_n", 0)
                + 0.5 * st.get("no_park_n", 0)
            )
            raw_protect = (
                2.2 * st.get("crosswalk_n", 0)
                + 2.3 * st.get("ped_signal_n", 0)
                + 1.4 * st.get("trafficlight_n", 0)
                + 0.8 * st.get("streetlight_n", 0)
                + 1.6 * st.get("speed30_n", 0)
                + 1.2 * st.get("ped_sign_n", 0)
                + 1.1 * st.get("school_sign_n", 0)
                + 1.2 * st.get("bike_mark_n", 0)
                + 1.2 * st.get("ped_priority_n", 0)
            )
            raw[sid] = {
                "attractor": raw_attractor,
                "built": raw_built,
                "conflict": raw_conflict,
                "friction": raw_friction,
                "protect": raw_protect,
            }

        max_attractor = max([v["attractor"] for v in raw.values()] or [1.0])
        max_built = max([v["built"] for v in raw.values()] or [1.0])
        max_conflict = max([v["conflict"] for v in raw.values()] or [1.0])
        max_friction = max([v["friction"] for v in raw.values()] or [1.0])
        max_protect = max([v["protect"] for v in raw.values()] or [1.0])

        for sid, st in seg_stats.items():
            st["exposure_s"] = clamp(st.get("road_w", 0.4) * 100.0)
            st["attractor_s"] = norm(raw[sid]["attractor"], max_attractor)
            st["built_s"] = norm(raw[sid]["built"], max_built)
            st["conflict_s"] = norm(raw[sid]["conflict"], max_conflict)
            st["friction_s"] = norm(raw[sid]["friction"], max_friction)
            st["protect_s"] = norm(raw[sid]["protect"], max_protect)

            hazard = (
                0.30 * st["exposure_s"]
                + 0.25 * st["attractor_s"]
                + 0.20 * st["conflict_s"]
                + 0.15 * st["built_s"]
                + 0.10 * st["friction_s"]
            )
            residual = hazard - (0.25 * st["protect_s"])
            st["risk_raw"] = hazard
            st["risk_index"] = clamp(residual)
            st["risk_class"] = risk_class(st["risk_index"])
            st["priority"] = priority_from_class(st["risk_class"])
            st["recommend"] = self._recommend_for_segment(st)

        out = make_memory_layer("LineString", target_crs, "road_safety_segments", self._segment_fields())
        feats = []
        for f in base_layer.getFeatures():
            sid = safe_str(f["seg_id"])
            st = seg_stats.get(sid)
            if not st:
                continue
            nf = QgsFeature(out.fields())
            nf.setGeometry(QgsGeometry(f.geometry()))
            nf.setAttributes(self._attrs_from_stats(st, scored=True))
            feats.append(nf)
        out.dataProvider().addFeatures(feats)
        out.updateExtents()
        return out

    def _recommend_for_segment(self, st):
        rec = []
        risk = st.get("risk_index", 0.0)
        if st.get("poi_vuln", 0) > 0 and st.get("crosswalk_n", 0) == 0:
            rec.append("add safe crossing / raised crossing")
        if (st.get("school_poi_n", 0) + st.get("edu_bld_n", 0)) > 0 and st.get("speed30_n", 0) == 0:
            rec.append("school zone and speed calming")
        if st.get("poi_vuln", 0) > 0 and st.get("streetlight_n", 0) == 0:
            rec.append("night lighting audit")
        if st.get("intersection_n", 0) > 0 and st.get("ped_signal_n", 0) == 0 and st.get("poi_vuln", 0) > 0:
            rec.append("evaluate pedestrian signal at intersection")
        if st.get("transit_poi_n", 0) > 0 and st.get("crosswalk_n", 0) == 0:
            rec.append("transit access crossing improvement")
        if st.get("visual_clutter_n", 0) >= 3 or st.get("obstruction_n", 0) >= 3:
            rec.append("manage roadside clutter and obstruction")
        if (st.get("school_poi_n", 0) + st.get("transit_poi_n", 0) + st.get("commercial_poi_n", 0)) > 0 and st.get("bike_mark_n", 0) == 0:
            rec.append("consider bicycle / micromobility facility")
        if st.get("no_stop_n", 0) + st.get("no_park_n", 0) >= 2 and st.get("commercial_poi_n", 0) > 0:
            rec.append("curb management and loading zone audit")
        if not rec and risk >= 60:
            rec.append("field safety audit and tactical urbanism package")
        if not rec:
            rec.append("monitor")
        return "; ".join(rec[:4])

    # ------------------------------------------------------------------
    # Gap and intersection layers
    # ------------------------------------------------------------------
    def _create_safety_gap_points(self, road_result, target_crs, feedback):
        fields = QgsFields()
        for name, typ in [
            ("gap_id", QVariant.String),
            ("seg_id", QVariant.String),
            ("gap_type", QVariant.String),
            ("risk_index", QVariant.Double),
            ("priority", QVariant.Int),
            ("recommend", QVariant.String),
        ]:
            fields.append(QgsField(name, typ))
        out = make_memory_layer("Point", target_crs, "safety_gap_points", fields)
        feats = []
        i = 1
        for f in road_result.getFeatures():
            risk = safe_float(f["risk_index"])
            if risk < 40:
                continue
            pt = geom_midpoint(f.geometry())
            if pt is None:
                continue
            gaps = []
            if int(f["poi_vuln"] or 0) > 0 and int(f["crosswalk_n"] or 0) == 0:
                gaps.append(("crossing_gap", "Add safe crossing / raised crossing"))
            if int(f["poi_vuln"] or 0) > 0 and int(f["streetlight_n"] or 0) == 0:
                gaps.append(("lighting_gap", "Add or audit street lighting"))
            if int(f["intersection_n"] or 0) > 0 and int(f["ped_signal_n"] or 0) == 0 and int(f["poi_vuln"] or 0) > 0:
                gaps.append(("pedestrian_signal_gap", "Evaluate pedestrian signal"))
            if (int(f["school_poi"] or 0) + int(f["edu_bld_n"] or 0)) > 0 and int(f["speed30_n"] or 0) == 0:
                gaps.append(("school_speed_gap", "Add school zone / speed management"))
            if (int(f["transit_poi"] or 0) + int(f["commercial_poi"] or 0)) > 0 and int(f["bike_mark_n"] or 0) == 0:
                gaps.append(("bike_safety_gap", "Consider bike / micromobility facility"))
            for gap_type, rec in gaps[:3]:
                nf = QgsFeature(out.fields())
                nf.setGeometry(QgsGeometry.fromPointXY(QgsPointXY(pt)))
                nf.setAttributes([f"G{i:06d}", safe_str(f["seg_id"]), gap_type, risk, int(f["priority"] or 5), rec])
                feats.append(nf)
                i += 1
        out.dataProvider().addFeatures(feats)
        out.updateExtents()
        return out

    def _score_intersection_points(self, intersection_layer, road_result, target_crs, intersection_buffer, feedback):
        if intersection_layer is None:
            return make_memory_layer("Point", target_crs, "intersection_risk_points", QgsFields())
        fields = intersection_layer.fields()
        out = make_memory_layer("Point", target_crs, "intersection_risk_points", fields)
        road_features_for_index = list(road_result.getFeatures())
        road_index = build_spatial_index(road_features_for_index, store_geometries=True)
        road_attrs = {f.id(): f for f in road_features_for_index}
        feats = []
        for p in intersection_layer.getFeatures():
            geom = p.geometry()
            scores = []
            box = geom.buffer(intersection_buffer, 5).boundingBox()
            for fid in road_index.intersects(box):
                rf = road_attrs.get(fid)
                if rf and rf.geometry().distance(geom) <= intersection_buffer:
                    scores.append(safe_float(rf["risk_index"]))
            mean_score = sum(scores) / len(scores) if scores else 0.0
            max_score = max(scores) if scores else 0.0
            nf = QgsFeature(out.fields())
            nf.setGeometry(QgsGeometry(geom))
            nf.setAttributes([safe_str(p["int_id"]), int(p["degree"] or 0), round(mean_score, 2), round(max_score, 2), risk_class(max_score)])
            feats.append(nf)
        out.dataProvider().addFeatures(feats)
        out.updateExtents()
        return out

    # ------------------------------------------------------------------
    # Blocks
    # ------------------------------------------------------------------
    def _block_fields(self):
        fields = QgsFields()
        specs = [
            ("block_id", QVariant.String),
            ("block_mode", QVariant.String),
            ("area_ha", QVariant.Double),
            ("road_len_m", QVariant.Double),
            ("road_density", QVariant.Double),
            ("segment_n", QVariant.Int),
            ("poi_total", QVariant.Int),
            ("poi_vuln", QVariant.Int),
            ("building_n", QVariant.Int),
            ("crosswalk_n", QVariant.Int),
            ("trafficlight_n", QVariant.Int),
            ("ped_signal_n", QVariant.Int),
            ("streetlight_n", QVariant.Int),
            ("speed30_n", QVariant.Int),
            ("bike_mark_n", QVariant.Int),
            ("friction_n", QVariant.Int),
            ("visual_clutter", QVariant.Int),
            ("asset_n", QVariant.Int),
            ("crossing_gap", QVariant.Int),
            ("lighting_gap", QVariant.Int),
            ("risk_mean", QVariant.Double),
            ("risk_max", QVariant.Double),
            ("risk_class", QVariant.String),
            ("priority", QVariant.Int),
            ("recommend", QVariant.String),
        ]
        for name, typ in specs:
            fields.append(QgsField(name, typ))
        return fields

    def _create_and_score_blocks(self, block_mode, existing_blocks_m, boundary_m, roads_m, road_result, target_crs, grid_size, road_buf_dist, context, feedback):
        if block_mode == 1:
            if existing_blocks_m is None or not existing_blocks_m.isValid() or existing_blocks_m.featureCount() == 0:
                raise QgsProcessingException("Block mode is 'Use existing block layer', but no valid existing block polygon layer was provided.")
            blocks = existing_blocks_m
            mode_name = "existing_block"
        elif block_mode == 2:
            blocks = self._road_defined_blocks(boundary_m, roads_m, target_crs, context, feedback)
            mode_name = "road_defined"
            if blocks is None or blocks.featureCount() == 0:
                feedback.pushWarning("Road-defined block creation returned no polygon. Falling back to regular grid block.")
                blocks = self._grid_blocks(boundary_m, target_crs, grid_size, feedback)
                mode_name = "grid_fallback"
        elif block_mode == 3:
            blocks = self._road_buffer_blocks(road_result, boundary_m, target_crs, road_buf_dist, context, feedback)
            mode_name = "road_buffer"
        else:
            blocks = self._grid_blocks(boundary_m, target_crs, grid_size, feedback)
            mode_name = "grid"
        return self._score_blocks(blocks, mode_name, road_result, target_crs, feedback)

    def _road_defined_blocks(self, boundary_m, roads_m, target_crs, context, feedback):
        try:
            # Polygonize roads together with boundary lines so edge blocks can close.
            try:
                bline_res = processing.run("native:polygonstolines", {
                    "INPUT": boundary_m,
                    "OUTPUT": "memory:",
                }, context=context, feedback=feedback, is_child_algorithm=True)
                bline = self._processing_output_layer(bline_res, "OUTPUT", context, "boundary_lines")
                merged_res = processing.run("native:mergevectorlayers", {
                    "LAYERS": [roads_m, bline],
                    "CRS": target_crs,
                    "OUTPUT": "memory:",
                }, context=context, feedback=feedback, is_child_algorithm=True)
                merged = self._processing_output_layer(merged_res, "OUTPUT", context, "roads_boundary_merged")
            except Exception:
                merged = roads_m

            res = processing.run("native:polygonize", {
                "INPUT": merged,
                "KEEP_FIELDS": False,
                "OUTPUT": "memory:",
            }, context=context, feedback=feedback, is_child_algorithm=True)
            poly = self._processing_output_layer(res, "OUTPUT", context, "road_defined_blocks_raw")
            if not poly or poly.featureCount() == 0:
                return None
            res2 = processing.run("native:clip", {
                "INPUT": poly,
                "OVERLAY": boundary_m,
                "OUTPUT": "memory:",
            }, context=context, feedback=feedback, is_child_algorithm=True)
            return self._processing_output_layer(res2, "OUTPUT", context, "road_defined_blocks_clipped")
        except Exception as exc:
            feedback.pushWarning(f"Road-defined block polygonize failed. Detail: {exc}")
            return None

    def _road_buffer_blocks(self, road_result, boundary_m, target_crs, road_buf_dist, context, feedback):
        # Build one safety catchment polygon per road segment. It is not a cadastral block,
        # but a robust road-influence polygon for messy road topologies.
        fields = QgsFields()
        fields.append(QgsField("source_seg", QVariant.String))
        vl = make_memory_layer("Polygon", target_crs, "road_buffer_blocks_base", fields)
        # Boundary union for clipping buffer polygons.
        boundary_geom = None
        for bf in boundary_m.getFeatures():
            if boundary_geom is None:
                boundary_geom = QgsGeometry(bf.geometry())
            else:
                try:
                    boundary_geom = boundary_geom.combine(bf.geometry())
                except Exception:
                    pass
        feats = []
        for f in road_result.getFeatures():
            geom = f.geometry()
            if geom is None or geom.isEmpty():
                continue
            bg = geom.buffer(road_buf_dist, 8)
            if boundary_geom and not boundary_geom.isEmpty():
                try:
                    bg = bg.intersection(boundary_geom)
                except Exception:
                    pass
            if bg is None or bg.isEmpty() or bg.area() <= 1.0:
                continue
            nf = QgsFeature(vl.fields())
            nf.setGeometry(bg)
            nf.setAttributes([safe_str(f["seg_id"])] )
            feats.append(nf)
        vl.dataProvider().addFeatures(feats)
        vl.updateExtents()
        return vl

    def _grid_blocks(self, boundary_m, target_crs, grid_size, feedback):
        fields = QgsFields()
        fields.append(QgsField("grid_id", QVariant.String))
        vl = make_memory_layer("Polygon", target_crs, "grid_blocks_base", fields)
        # Union boundary geometry.
        boundary_geom = None
        for bf in boundary_m.getFeatures():
            if boundary_geom is None:
                boundary_geom = QgsGeometry(bf.geometry())
            else:
                try:
                    boundary_geom = boundary_geom.combine(bf.geometry())
                except Exception:
                    pass
        if boundary_geom is None or boundary_geom.isEmpty():
            return vl
        extent = boundary_geom.boundingBox()
        x = extent.xMinimum()
        feats = []
        i = 1
        while x < extent.xMaximum():
            y = extent.yMinimum()
            while y < extent.yMaximum():
                rect = QgsRectangle(x, y, min(x + grid_size, extent.xMaximum()), min(y + grid_size, extent.yMaximum()))
                geom = QgsGeometry.fromRect(rect)
                try:
                    inter = geom.intersection(boundary_geom)
                except Exception:
                    inter = geom if geom.intersects(boundary_geom) else None
                if inter and not inter.isEmpty() and inter.area() > 1.0:
                    nf = QgsFeature(vl.fields())
                    nf.setGeometry(inter)
                    nf.setAttributes([f"B{i:06d}"])
                    feats.append(nf)
                    i += 1
                y += grid_size
            x += grid_size
        vl.dataProvider().addFeatures(feats)
        vl.updateExtents()
        return vl

    def _score_blocks(self, blocks, mode_name, road_result, target_crs, feedback):
        out = make_memory_layer("Polygon", target_crs, "urban_safety_blocks", self._block_fields())
        if blocks is None or blocks.featureCount() == 0:
            return out
        road_features_for_index = list(road_result.getFeatures())
        road_index = build_spatial_index(road_features_for_index, store_geometries=True)
        road_features = {f.id(): f for f in road_features_for_index}
        feats = []
        i = 1
        for b in blocks.getFeatures():
            geom = b.geometry()
            if geom is None or geom.isEmpty() or geom.area() <= 1.0:
                continue
            # Road-defined blocks use adjacent roads along boundary; buffer block polygon slightly.
            search_geom = geom.buffer(20.0, 5) if mode_name.startswith("road_defined") or mode_name == "grid_fallback" else geom
            road_ids = road_index.intersects(search_geom.boundingBox())
            selected = []
            for fid in road_ids:
                rf = road_features.get(fid)
                if not rf:
                    continue
                rg = rf.geometry()
                if rg and (search_geom.intersects(rg) or search_geom.distance(rg) <= 20.0):
                    selected.append(rf)
            if not selected and mode_name.startswith("road_defined"):
                continue
            area_ha = geom.area() / 10000.0
            road_len = sum([geometry_length(rf.geometry()) for rf in selected])
            risk_scores = [safe_float(rf["risk_index"]) for rf in selected]
            risk_mean = sum(risk_scores) / len(risk_scores) if risk_scores else 0.0
            risk_max = max(risk_scores) if risk_scores else 0.0
            sums = Counter()
            for rf in selected:
                for field in [
                    "poi_total", "poi_vuln", "building_n", "crosswalk_n", "trafficlight_n", "ped_signal_n",
                    "streetlight_n", "speed30_n", "bike_mark_n", "friction_n", "visual_clutter", "asset_n"
                ]:
                    try:
                        sums[field] += int(rf[field] or 0)
                    except Exception:
                        pass
            crossing_gap = 1 if sums["poi_vuln"] > 0 and sums["crosswalk_n"] == 0 and risk_mean >= 40 else 0
            lighting_gap = 1 if sums["poi_vuln"] > 0 and sums["streetlight_n"] == 0 and risk_mean >= 40 else 0
            cls = risk_class(max(risk_mean, 0.70 * risk_max))
            rec = self._recommend_for_block(sums, risk_mean, risk_max)
            nf = QgsFeature(out.fields())
            nf.setGeometry(QgsGeometry(geom))
            nf.setAttributes([
                f"B{i:06d}", mode_name, round(area_ha, 3), round(road_len, 2),
                round(road_len / area_ha, 2) if area_ha > 0 else 0.0,
                len(selected),
                sums["poi_total"], sums["poi_vuln"], sums["building_n"], sums["crosswalk_n"],
                sums["trafficlight_n"], sums["ped_signal_n"], sums["streetlight_n"], sums["speed30_n"],
                sums["bike_mark_n"], sums["friction_n"], sums["visual_clutter"], sums["asset_n"],
                crossing_gap, lighting_gap, round(risk_mean, 2), round(risk_max, 2), cls, priority_from_class(cls), rec,
            ])
            feats.append(nf)
            i += 1
        out.dataProvider().addFeatures(feats)
        out.updateExtents()
        return out

    def _recommend_for_block(self, sums, risk_mean, risk_max):
        rec = []
        if sums["poi_vuln"] > 0 and sums["crosswalk_n"] == 0:
            rec.append("block-level crossing package")
        if sums["poi_vuln"] > 0 and sums["streetlight_n"] == 0:
            rec.append("block lighting improvement")
        if sums["trafficlight_n"] > 0 and sums["ped_signal_n"] == 0 and sums["poi_vuln"] > 0:
            rec.append("pedestrian signal audit")
        if sums["friction_n"] + sums["visual_clutter"] >= 5:
            rec.append("roadside clutter management")
        if sums["bike_mark_n"] == 0 and sums["poi_vuln"] > 3:
            rec.append("bike / micromobility safety corridor")
        if not rec and max(risk_mean, risk_max) >= 60:
            rec.append("integrated block safety audit")
        if not rec:
            rec.append("monitor")
        return "; ".join(rec[:4])

    # ------------------------------------------------------------------
    # CSV outputs
    # ------------------------------------------------------------------
    def _write_csv_outputs(self, road_result, block_layer, gap_layer, output_folder):
        paths = []
        road_csv = os.path.join(output_folder, "road_safety_segments_summary.csv")
        self._layer_to_csv(road_result, road_csv)
        paths.append(road_csv)

        critical_csv = os.path.join(output_folder, "critical_segments_top50.csv")
        rows = []
        for f in road_result.getFeatures():
            rows.append({name: f[name] for name in road_result.fields().names()})
        rows.sort(key=lambda r: safe_float(r.get("risk_index", 0)), reverse=True)
        self._dicts_to_csv(rows[:50], critical_csv)
        paths.append(critical_csv)

        gap_csv = os.path.join(output_folder, "safety_gap_points_summary.csv")
        self._layer_to_csv(gap_layer, gap_csv)
        paths.append(gap_csv)

        if block_layer and block_layer.featureCount() > 0:
            block_csv = os.path.join(output_folder, "urban_safety_blocks_summary.csv")
            self._layer_to_csv(block_layer, block_csv)
            paths.append(block_csv)
        return paths

    def _layer_to_csv(self, layer, path):
        names = layer.fields().names()
        with open(path, "w", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            writer.writerow(names)
            for feat in layer.getFeatures():
                writer.writerow([feat[n] for n in names])

    def _dicts_to_csv(self, rows, path):
        if not rows:
            with open(path, "w", newline="", encoding="utf-8") as f:
                f.write("empty\n")
            return
        names = list(rows[0].keys())
        with open(path, "w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=names)
            writer.writeheader()
            writer.writerows(rows)

    # ------------------------------------------------------------------
    # PNG and HTML outputs
    # ------------------------------------------------------------------
    def _create_png_outputs(self, road_result, block_layer, gap_layer, intersection_layer, output_folder, feedback, make_block_outputs=True, png_mode=1):
        paths = []
        try:
            import matplotlib
            matplotlib.use("Agg", force=True)
            import matplotlib.pyplot as plt
            from matplotlib.collections import LineCollection, PatchCollection
            from matplotlib.patches import Polygon as MplPolygon
            import numpy as np
            try:
                plt.close("all")
            except Exception:
                pass
        except Exception as exc:
            feedback.pushWarning(f"Matplotlib is not available. PNG outputs skipped. Detail: {exc}")
            return paths

        png_dir = os.path.join(output_folder, "png")
        os.makedirs(png_dir, exist_ok=True)

        try:
            png_mode = int(png_mode)
        except Exception:
            png_mode = 1
        # 0 = charts only, 1 = safe maps + charts, 2 = full maps + charts.
        dpi = 90 if png_mode == 0 else (110 if png_mode == 1 else 150)
        max_lines = 2500 if png_mode == 1 else None
        max_polygons = 1200 if png_mode == 1 else None
        max_points = 2500 if png_mode == 1 else None
        simplify_tol = 2.0 if png_mode == 1 else 0.0

        if png_mode == 0:
            try:
                feedback.pushInfo("UrbanSafeID: PNG mode = Charts only; map PNG rendering is skipped to avoid QGIS/matplotlib crash.")
            except Exception:
                pass
        elif png_mode == 1:
            try:
                feedback.pushInfo("UrbanSafeID: PNG mode = Safe maps + charts; map geometries are simplified and capped.")
            except Exception:
                pass

        if not make_block_outputs:
            try:
                feedback.pushInfo("UrbanSafeID: block mode is No block; block PNG and block charts will be skipped.")
            except Exception:
                pass

        def placeholder(filename, title, subtitle="No data available"):
            path = os.path.join(png_dir, filename)
            fig, ax = plt.subplots(figsize=(10, 7), dpi=dpi)
            ax.axis("off")
            ax.text(0.5, 0.55, title, ha="center", va="center", fontsize=16, fontweight="bold")
            ax.text(0.5, 0.45, subtitle, ha="center", va="center", fontsize=11)
            fig.tight_layout()
            fig.savefig(path, bbox_inches="tight")
            plt.close(fig)
            paths.append(path)
            return path

        def line_coords(layer, metric_field=None, filter_func=None, limit=None):
            lines, values = [], []
            if not layer:
                return lines, values
            for f in layer.getFeatures():
                if limit is not None and len(lines) >= limit:
                    break
                if filter_func and not filter_func(f):
                    continue
                geom = f.geometry()
                if geom is None or geom.isEmpty():
                    continue
                try:
                    if simplify_tol > 0:
                        geom = geom.simplify(simplify_tol)
                except Exception:
                    pass
                for part in iter_line_parts(geom):
                    if limit is not None and len(lines) >= limit:
                        break
                    coords = [(p.x(), p.y()) for p in part]
                    if len(coords) >= 2:
                        if png_mode == 1 and len(coords) > 120:
                            step = max(1, len(coords) // 120)
                            coords = coords[::step]
                            if len(coords) < 2:
                                continue
                        lines.append(coords)
                        if metric_field:
                            values.append(safe_float(f[metric_field]))
                        else:
                            values.append(1.0)
            return lines, values

        def polygon_patches(layer, metric_field=None, filter_func=None, limit=None):
            patches, values = [], []
            if not layer:
                return patches, values
            for f in layer.getFeatures():
                if limit is not None and len(patches) >= limit:
                    break
                if filter_func and not filter_func(f):
                    continue
                geom = f.geometry()
                if geom is None or geom.isEmpty():
                    continue
                try:
                    if simplify_tol > 0:
                        geom = geom.simplify(simplify_tol)
                except Exception:
                    pass
                polys = []
                try:
                    if geom.isMultipart():
                        polys = geom.asMultiPolygon()
                    else:
                        p = geom.asPolygon()
                        polys = [p] if p else []
                except Exception:
                    polys = []
                for poly in polys:
                    if limit is not None and len(patches) >= limit:
                        break
                    if not poly:
                        continue
                    ring = poly[0]
                    if len(ring) < 3:
                        continue
                    coords = [(p.x(), p.y()) for p in ring]
                    if png_mode == 1 and len(coords) > 180:
                        step = max(1, len(coords) // 180)
                        coords = coords[::step]
                        if coords and coords[0] != coords[-1]:
                            coords.append(coords[0])
                    if len(coords) < 3:
                        continue
                    patches.append(MplPolygon(coords, closed=True))
                    values.append(safe_float(f[metric_field]) if metric_field else 1.0)
            return patches, values

        def base_extent(ax, layers):
            boxes = []
            for lyr in layers:
                if lyr and lyr.featureCount() > 0:
                    try:
                        e = lyr.extent()
                        boxes.append(e)
                    except Exception:
                        pass
            if not boxes:
                return
            xmin = min(e.xMinimum() for e in boxes)
            xmax = max(e.xMaximum() for e in boxes)
            ymin = min(e.yMinimum() for e in boxes)
            ymax = max(e.yMaximum() for e in boxes)
            dx = (xmax - xmin) * 0.05
            dy = (ymax - ymin) * 0.05
            ax.set_xlim(xmin - dx, xmax + dx)
            ax.set_ylim(ymin - dy, ymax + dy)
            ax.set_aspect("equal", adjustable="box")

        def plot_line_metric(filename, title, metric_field, cmap="RdYlGn_r", filter_func=None, subtitle=""):
            if png_mode == 0:
                return None
            lines, values = line_coords(road_result, metric_field, filter_func, limit=max_lines)
            if not lines:
                return placeholder(filename, title)
            path = os.path.join(png_dir, filename)
            fig, ax = plt.subplots(figsize=(11.5, 8), dpi=dpi)
            lc = LineCollection(lines, array=np.array(values), cmap=cmap, linewidths=2.5)
            ax.add_collection(lc)
            base_extent(ax, [road_result])
            cb = fig.colorbar(lc, ax=ax, shrink=0.72)
            cb.set_label(metric_field)
            ax.set_title(title, fontsize=16, fontweight="bold", pad=16)
            if subtitle:
                ax.text(0.01, 0.01, subtitle, transform=ax.transAxes, fontsize=8, va="bottom")
            ax.axis("off")
            fig.tight_layout()
            fig.savefig(path, bbox_inches="tight")
            plt.close(fig)
            paths.append(path)
            return path

        def plot_block_metric(filename, title, metric_field, cmap="RdYlGn_r", filter_func=None):
            if png_mode == 0:
                return None
            if not block_layer or block_layer.featureCount() == 0:
                return placeholder(filename, title, "Block layer was not generated")
            patches, values = polygon_patches(block_layer, metric_field, filter_func, limit=max_polygons)
            if not patches:
                return placeholder(filename, title)
            path = os.path.join(png_dir, filename)
            fig, ax = plt.subplots(figsize=(11.5, 8), dpi=dpi)
            pc = PatchCollection(patches, array=np.array(values), cmap=cmap, linewidths=0.25, edgecolor="#333333", alpha=0.92)
            ax.add_collection(pc)
            # Overlay roads subtly.
            lines, _ = line_coords(road_result, None, limit=max_lines)
            if lines:
                lc = LineCollection(lines, colors="#555555", linewidths=0.35, alpha=0.35)
                ax.add_collection(lc)
            base_extent(ax, [block_layer, road_result])
            cb = fig.colorbar(pc, ax=ax, shrink=0.72)
            cb.set_label(metric_field)
            ax.set_title(title, fontsize=16, fontweight="bold", pad=16)
            ax.axis("off")
            fig.tight_layout()
            fig.savefig(path, bbox_inches="tight")
            plt.close(fig)
            paths.append(path)
            return path

        def plot_gap_points(filename, title, gap_types):
            if png_mode == 0:
                return None
            pts = []
            for f in gap_layer.getFeatures():
                if safe_str(f["gap_type"]) in gap_types:
                    p = point_from_geometry(f.geometry())
                    if p:
                        pts.append((p.x(), p.y(), safe_float(f["risk_index"])))
                        if max_points is not None and len(pts) >= max_points:
                            break
            if not pts:
                return placeholder(filename, title)
            path = os.path.join(png_dir, filename)
            fig, ax = plt.subplots(figsize=(11.5, 8), dpi=dpi)
            lines, values = line_coords(road_result, "risk_index", limit=max_lines)
            if lines:
                lc = LineCollection(lines, array=np.array(values), cmap="Greys", linewidths=1.0, alpha=0.50)
                ax.add_collection(lc)
            xs, ys, vs = zip(*pts)
            sc = ax.scatter(xs, ys, c=vs, cmap="Reds", s=36, edgecolors="black", linewidths=0.2)
            fig.colorbar(sc, ax=ax, shrink=0.72).set_label("risk_index")
            base_extent(ax, [road_result, gap_layer])
            ax.set_title(title, fontsize=16, fontweight="bold", pad=16)
            ax.axis("off")
            fig.tight_layout()
            fig.savefig(path, bbox_inches="tight")
            plt.close(fig)
            paths.append(path)
            return path

        def plot_intersections(filename, title):
            if png_mode == 0:
                return None
            pts = []
            for f in intersection_layer.getFeatures():
                p = point_from_geometry(f.geometry())
                if p:
                    pts.append((p.x(), p.y(), safe_float(f["risk_max"]), int(f["degree"] or 0)))
                    if max_points is not None and len(pts) >= max_points:
                        break
            if not pts:
                return placeholder(filename, title)
            path = os.path.join(png_dir, filename)
            fig, ax = plt.subplots(figsize=(11.5, 8), dpi=dpi)
            lines, values = line_coords(road_result, "risk_index", limit=max_lines)
            if lines:
                ax.add_collection(LineCollection(lines, array=np.array(values), cmap="Greys", linewidths=1.0, alpha=0.45))
            xs, ys, vs, deg = zip(*pts)
            sizes = [max(20, d * 16) for d in deg]
            sc = ax.scatter(xs, ys, c=vs, s=sizes, cmap="Reds", edgecolors="black", linewidths=0.25)
            fig.colorbar(sc, ax=ax, shrink=0.72).set_label("intersection risk max")
            base_extent(ax, [road_result, intersection_layer])
            ax.set_title(title, fontsize=16, fontweight="bold", pad=16)
            ax.axis("off")
            fig.tight_layout()
            fig.savefig(path, bbox_inches="tight")
            plt.close(fig)
            paths.append(path)
            return path

        def safe_map_call(func, *args, **kwargs):
            try:
                return func(*args, **kwargs)
            except Exception as exc:
                try:
                    feedback.pushWarning(f"UrbanSafeID PNG warning: {args[0] if args else 'map'} skipped. Detail: {exc}")
                except Exception:
                    pass
                try:
                    plt.close("all")
                except Exception:
                    pass
                return None

        # 18 map PNGs. In Charts-only mode these functions immediately return None.
        safe_map_call(plot_line_metric, "01_road_safety_risk_map.png", "Urban Road Safety Risk Map", "risk_index")
        safe_map_call(plot_line_metric, "02_critical_corridor_map.png", "Critical Corridor Priority Map", "risk_index", filter_func=lambda f: safe_float(f["risk_index"]) >= 60)
        safe_map_call(plot_line_metric, "03_road_class_exposure_map.png", "Road Class Exposure Map", "exposure_s", cmap="Oranges")
        safe_map_call(plot_intersections, "04_intersection_risk_map.png", "Intersection Risk Map")
        safe_map_call(plot_line_metric, "05_residual_risk_map.png", "Residual Risk after Safety Assets", "risk_index")
        safe_map_call(plot_gap_points, "06_pedestrian_crossing_gap_map.png", "Pedestrian Crossing Gap Map", {"crossing_gap"})
        safe_map_call(plot_gap_points, "07_pedestrian_signal_gap_map.png", "Pedestrian Signal Gap Map", {"pedestrian_signal_gap"})
        safe_map_call(plot_line_metric, "08_school_safety_zone_map.png", "School Safety Zone Risk Map", "risk_index", filter_func=lambda f: int(f["school_poi"] or 0) + int(f["edu_bld_n"] or 0) > 0)
        safe_map_call(plot_line_metric, "09_healthcare_access_safety_map.png", "Healthcare Access Safety Map", "risk_index", filter_func=lambda f: int(f["health_poi"] or 0) + int(f["health_bld_n"] or 0) > 0)
        safe_map_call(plot_line_metric, "10_transit_pedestrian_safety_map.png", "Transit Pedestrian Safety Map", "risk_index", filter_func=lambda f: int(f["transit_poi"] or 0) > 0)
        safe_map_call(plot_line_metric, "11_safety_asset_density_map.png", "Safety Asset Density Map", "protect_s", cmap="Greens")
        safe_map_call(plot_gap_points, "12_street_lighting_gap_map.png", "Street Lighting Gap Map", {"lighting_gap"})
        safe_map_call(plot_gap_points, "13_speed_management_map.png", "Speed Management Gap Map", {"school_speed_gap"})
        safe_map_call(plot_line_metric, "14_bicycle_safety_infrastructure_map.png", "Bicycle Safety Infrastructure Map", "bike_mark_n", cmap="Blues")
        safe_map_call(plot_line_metric, "15_visual_friction_clutter_map.png", "Visual Friction and Roadside Clutter Map", "friction_s", cmap="Reds")
        if make_block_outputs:
            safe_map_call(plot_block_metric, "16_urban_safety_block_risk_map.png", "Urban Safety Block Risk Map", "risk_mean")
            safe_map_call(plot_block_metric, "17_block_crossing_gap_priority_map.png", "Block Crossing Gap Priority Map", "crossing_gap", cmap="Reds")
            safe_map_call(plot_block_metric, "18_block_intervention_priority_map.png", "Block Intervention Priority Map", "priority", cmap="Reds_r")

        # Chart data extraction.
        road_rows = [{n: f[n] for n in road_result.fields().names()} for f in road_result.getFeatures()]
        block_rows = [{n: f[n] for n in block_layer.fields().names()} for f in block_layer.getFeatures()] if make_block_outputs and block_layer and block_layer.featureCount() > 0 else []

        def save_chart(path, fig):
            fig.tight_layout()
            fig.savefig(path, bbox_inches="tight")
            plt.close(fig)
            paths.append(path)

        # 19 Risk class distribution.
        try:
            c = Counter([safe_str(r["risk_class"]) for r in road_rows])
            path = os.path.join(png_dir, "19_risk_class_distribution_chart.png")
            fig, ax = plt.subplots(figsize=(9, 6), dpi=dpi)
            labels = ["Very Low", "Low", "Moderate", "High", "Critical"]
            vals = [c.get(l, 0) for l in labels]
            ax.bar(labels, vals)
            ax.set_title("Risk Class Distribution", fontsize=15, fontweight="bold")
            ax.set_ylabel("Number of road segments")
            ax.tick_params(axis="x", rotation=25)
            save_chart(path, fig)
        except Exception:
            placeholder("19_risk_class_distribution_chart.png", "Risk Class Distribution")

        # 20 Top 20 critical segments.
        try:
            top = sorted(road_rows, key=lambda r: safe_float(r["risk_index"]), reverse=True)[:20]
            path = os.path.join(png_dir, "20_top20_critical_segments_chart.png")
            fig, ax = plt.subplots(figsize=(10, 7), dpi=dpi)
            labels = [safe_str(r["seg_id"]) for r in top][::-1]
            vals = [safe_float(r["risk_index"]) for r in top][::-1]
            ax.barh(labels, vals)
            ax.set_title("Top 20 Critical Road Segments", fontsize=15, fontweight="bold")
            ax.set_xlabel("Risk index")
            save_chart(path, fig)
        except Exception:
            placeholder("20_top20_critical_segments_chart.png", "Top 20 Critical Road Segments")

        # 21 Top 20 critical blocks.
        if make_block_outputs:
            try:
                if not block_rows:
                    raise ValueError("No block rows")
                top = sorted(block_rows, key=lambda r: safe_float(r["risk_max"]), reverse=True)[:20]
                path = os.path.join(png_dir, "21_top20_critical_blocks_chart.png")
                fig, ax = plt.subplots(figsize=(10, 7), dpi=dpi)
                labels = [safe_str(r["block_id"]) for r in top][::-1]
                vals = [safe_float(r["risk_max"]) for r in top][::-1]
                ax.barh(labels, vals)
                ax.set_title("Top 20 Critical Urban Safety Blocks", fontsize=15, fontweight="bold")
                ax.set_xlabel("Maximum segment risk inside block")
                save_chart(path, fig)
            except Exception:
                placeholder("21_top20_critical_blocks_chart.png", "Top 20 Critical Urban Safety Blocks")

        # 22 Safety asset vs risk quadrant.
        try:
            x = [safe_float(r["protect_s"]) for r in road_rows]
            y = [safe_float(r["risk_index"]) for r in road_rows]
            path = os.path.join(png_dir, "22_safety_asset_vs_risk_quadrant.png")
            fig, ax = plt.subplots(figsize=(8.5, 7), dpi=dpi)
            ax.scatter(x, y, s=12, alpha=0.6)
            ax.axhline(60, linestyle="--", linewidth=1)
            ax.axvline(50, linestyle="--", linewidth=1)
            ax.text(5, 92, "High Risk - Low Asset\nPriority intervention", fontsize=9)
            ax.text(58, 92, "High Risk - High Asset\nComplex redesign", fontsize=9)
            ax.text(5, 12, "Low Risk - Low Asset\nMonitor", fontsize=9)
            ax.text(58, 12, "Low Risk - High Asset\nProtected", fontsize=9)
            ax.set_xlabel("Safety asset protection score")
            ax.set_ylabel("Residual risk index")
            ax.set_title("Safety Asset vs Residual Risk Quadrant", fontsize=15, fontweight="bold")
            ax.set_xlim(0, 100)
            ax.set_ylim(0, 100)
            save_chart(path, fig)
        except Exception:
            placeholder("22_safety_asset_vs_risk_quadrant.png", "Safety Asset vs Residual Risk Quadrant")

        # 23 Road class risk boxplot.
        try:
            grouped = defaultdict(list)
            for r in road_rows:
                grouped[safe_str(r["road_class"]) or "unknown"].append(safe_float(r["risk_index"]))
            items = sorted(grouped.items(), key=lambda kv: len(kv[1]), reverse=True)[:12]
            path = os.path.join(png_dir, "23_road_class_risk_boxplot.png")
            fig, ax = plt.subplots(figsize=(11, 7), dpi=dpi)
            ax.boxplot([vals for _, vals in items], labels=[k[:18] for k, _ in items], showfliers=False)
            ax.set_title("Risk Distribution by Road Class", fontsize=15, fontweight="bold")
            ax.set_ylabel("Risk index")
            ax.tick_params(axis="x", rotation=35)
            save_chart(path, fig)
        except Exception:
            placeholder("23_road_class_risk_boxplot.png", "Risk Distribution by Road Class")

        # 24 POI category exposure chart.
        try:
            totals = {
                "school": sum(int(r["school_poi"] or 0) for r in road_rows),
                "health": sum(int(r["health_poi"] or 0) for r in road_rows),
                "transit": sum(int(r["transit_poi"] or 0) for r in road_rows),
                "religion": sum(int(r["religion_poi"] or 0) for r in road_rows),
                "commercial": sum(int(r["commercial_poi"] or 0) for r in road_rows),
                "public": sum(int(r["public_poi"] or 0) for r in road_rows),
            }
            path = os.path.join(png_dir, "24_poi_category_exposure_chart.png")
            fig, ax = plt.subplots(figsize=(9, 6), dpi=dpi)
            ax.bar(list(totals.keys()), list(totals.values()))
            ax.set_title("POI Category Exposure", fontsize=15, fontweight="bold")
            ax.set_ylabel("Count assigned to road segments")
            ax.tick_params(axis="x", rotation=25)
            save_chart(path, fig)
        except Exception:
            placeholder("24_poi_category_exposure_chart.png", "POI Category Exposure")

        # 25 Intervention recommendation summary.
        try:
            rec_counter = Counter()
            for r in road_rows:
                for item in safe_str(r["recommend"]).split(";"):
                    item = item.strip()
                    if item:
                        rec_counter[item] += 1
            top = rec_counter.most_common(12)
            path = os.path.join(png_dir, "25_intervention_recommendation_summary.png")
            fig, ax = plt.subplots(figsize=(11, 7), dpi=dpi)
            labels = [k for k, _ in top][::-1]
            vals = [v for _, v in top][::-1]
            ax.barh(labels, vals)
            ax.set_title("Intervention Recommendation Summary", fontsize=15, fontweight="bold")
            ax.set_xlabel("Number of road segments")
            save_chart(path, fig)
        except Exception:
            placeholder("25_intervention_recommendation_summary.png", "Intervention Recommendation Summary")

        # 26 Mapillary asset composition chart.
        try:
            totals = {
                "crosswalk": sum(int(r["crosswalk_n"] or 0) for r in road_rows),
                "traffic light": sum(int(r["trafficlight_n"] or 0) for r in road_rows),
                "ped signal": sum(int(r["ped_signal_n"] or 0) for r in road_rows),
                "streetlight": sum(int(r["streetlight_n"] or 0) for r in road_rows),
                "speed 30": sum(int(r["speed30_n"] or 0) for r in road_rows),
                "bike mark/sign": sum(int(r["bike_mark_n"] or 0) for r in road_rows),
                "ped crossing sign": sum(int(r["ped_sign_n"] or 0) for r in road_rows),
            }
            path = os.path.join(png_dir, "26_mapillary_asset_composition_chart.png")
            fig, ax = plt.subplots(figsize=(10, 6), dpi=dpi)
            ax.bar(list(totals.keys()), list(totals.values()))
            ax.set_title("Mapillary Safety Asset Composition", fontsize=15, fontweight="bold")
            ax.set_ylabel("Detected and snapped object count")
            ax.tick_params(axis="x", rotation=30)
            save_chart(path, fig)
        except Exception:
            placeholder("26_mapillary_asset_composition_chart.png", "Mapillary Safety Asset Composition")

        try:
            plt.close("all")
        except Exception:
            pass
        return paths

    def _create_html_report(self, road_result, block_layer, gap_layer, png_paths, csv_paths, output_folder):
        html_path = os.path.join(output_folder, "UrbanSafeID_report.html")
        rows = [{n: f[n] for n in road_result.fields().names()} for f in road_result.getFeatures()]
        total_seg = len(rows)
        total_len = sum(safe_float(r["seg_len_m"]) for r in rows)
        risk_avg = sum(safe_float(r["risk_index"]) for r in rows) / total_seg if total_seg else 0.0
        risk_classes = Counter(safe_str(r["risk_class"]) for r in rows)
        critical = sum(1 for r in rows if safe_float(r["risk_index"]) >= 80)
        high = sum(1 for r in rows if 60 <= safe_float(r["risk_index"]) < 80)
        gaps = gap_layer.featureCount() if gap_layer else 0
        block_count = block_layer.featureCount() if block_layer else 0
        top = sorted(rows, key=lambda r: safe_float(r["risk_index"]), reverse=True)[:15]

        def rel(path):
            try:
                return os.path.relpath(path, output_folder).replace("\\", "/")
            except Exception:
                return path

        html = []
        html.append("<!doctype html><html><head><meta charset='utf-8'>")
        html.append("<title>UrbanSafeID Road Safety Report</title>")
        html.append("""
        <style>
        body{font-family:Arial,Helvetica,sans-serif;margin:0;background:#f5f7fb;color:#18202a;}
        header{background:#111827;color:white;padding:28px 38px;}
        h1{margin:0;font-size:30px;} h2{margin-top:34px;border-bottom:2px solid #e5e7eb;padding-bottom:8px;}
        .sub{color:#cbd5e1;margin-top:6px;}
        main{padding:28px 38px;}
        .cards{display:grid;grid-template-columns:repeat(4,minmax(160px,1fr));gap:14px;margin:20px 0;}
        .card{background:white;border-radius:14px;padding:18px;box-shadow:0 8px 22px rgba(15,23,42,.08);}
        .card .num{font-size:28px;font-weight:700;color:#111827;}
        .card .label{font-size:12px;text-transform:uppercase;color:#64748b;letter-spacing:.06em;}
        table{width:100%;border-collapse:collapse;background:white;border-radius:12px;overflow:hidden;box-shadow:0 8px 22px rgba(15,23,42,.06);}
        th,td{padding:10px 12px;border-bottom:1px solid #e5e7eb;text-align:left;font-size:13px;vertical-align:top;}
        th{background:#f1f5f9;color:#334155;}
        .grid{display:grid;grid-template-columns:repeat(2,minmax(320px,1fr));gap:18px;}
        figure{background:white;margin:0;padding:12px;border-radius:14px;box-shadow:0 8px 22px rgba(15,23,42,.06);}
        figure img{max-width:100%;height:auto;display:block;border-radius:8px;}
        figcaption{font-size:12px;color:#64748b;margin-top:8px;}
        .note{background:#fff7ed;border-left:5px solid #f97316;padding:14px 16px;border-radius:8px;margin:20px 0;}
        a{color:#0f766e;text-decoration:none;}
        </style>
        """)
        html.append("</head><body><header>")
        html.append("<h1>UrbanSafeID Road Safety Diagnostic Report</h1>")
        html.append("<div class='sub'>Street-level urban road safety proxy, vulnerable-user exposure, safety asset audit, and intervention prioritization.</div>")
        html.append("</header><main>")
        html.append("<div class='note'><b>Interpretation note.</b> The index is a proactive planning proxy, not a direct crash prediction model. Field verification is recommended for high-priority locations.</div>")
        html.append("<section class='cards'>")
        cards = [
            (total_seg, "road segments"),
            (f"{total_len/1000:.2f} km", "analyzed road length"),
            (f"{risk_avg:.1f}", "mean residual risk"),
            (critical + high, "high and critical segments"),
            (gaps, "safety gap points"),
            (block_count, "urban safety blocks"),
            (risk_classes.get("Critical", 0), "critical segments"),
            (risk_classes.get("High", 0), "high-risk segments"),
        ]
        for num, label in cards:
            html.append(f"<div class='card'><div class='num'>{num}</div><div class='label'>{label}</div></div>")
        html.append("</section>")

        html.append("<h2>Top Critical Road Segments</h2><table><tr><th>Rank</th><th>Segment</th><th>Road class</th><th>Risk</th><th>Class</th><th>Recommendation</th></tr>")
        for idx, r in enumerate(top, 1):
            html.append(f"<tr><td>{idx}</td><td>{r.get('seg_id','')}</td><td>{r.get('road_class','')}</td><td>{safe_float(r.get('risk_index',0)):.1f}</td><td>{r.get('risk_class','')}</td><td>{r.get('recommend','')}</td></tr>")
        html.append("</table>")

        html.append("<h2>PNG Outputs</h2><div class='grid'>")
        for p in png_paths:
            html.append(f"<figure><img src='{rel(p)}'><figcaption>{os.path.basename(p)}</figcaption></figure>")
        html.append("</div>")

        html.append("<h2>CSV Outputs</h2><ul>")
        for p in csv_paths:
            html.append(f"<li><a href='{rel(p)}'>{os.path.basename(p)}</a></li>")
        html.append("</ul>")
        html.append("<p style='margin-top:32px;color:#64748b;font-size:12px'>UrbanSafeID v1.6 — Authors: Firman Afrianto, Maya Safira.</p>")
        html.append("</main></body></html>")
        with open(html_path, "w", encoding="utf-8") as f:
            f.write("\n".join(html))
        return html_path
