#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Ohm & Octet — Gestion de Parc Informatique
===========================================
Contact : contact@octohm.net · https://www.octohm.net

Copyright (C) 2026 Ohm & Octet

This program is free software: you can redistribute it and/or modify
it under the terms of the GNU General Public License as published by
the Free Software Foundation, either version 3 of the License, or
(at your option) any later version.

This program is distributed in the hope that it will be useful,
but WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
GNU General Public License for more details.

You should have received a copy of the GNU General Public License
along with this program.  If not, see <https://www.gnu.org/licenses/>.

Logiciel de gestion de parc informatique pour un usage pro/client.
Base de données locale SQLite, interface Tkinter, mono-utilisateur.

Fonctionnalités :
- Clients, machines, interventions, contrats de maintenance
- Recherche / filtrage, alertes de garantie et d'échéance de contrat
- Maintenance : actions de dépannage locales (exécutées en arrière-plan) + outils portables
- Infos PC : détection des caractéristiques de l'ordinateur local
- Exports CSV (séparateur « ; » pour Excel FR) et fiche PDF client
- Sauvegardes : automatique (quotidienne + avant migration / suppression) et manuelle (base + photos)
- Mise à jour sans toucher aux données : on remplace uniquement ce fichier .py
  (parc.db, config.json, photos/ et outils_portables/ restent à côté)
"""

import os
import sys
import sqlite3
import shutil
import csv
import json
import base64
import io
import hashlib
import secrets
import subprocess
import platform
import re
import time
import locale
import hmac
import queue
import signal
import ctypes
import zipfile
import tempfile
import threading
import functools
from collections import Counter
from xml.sax.saxutils import escape as xml_escape
from datetime import datetime, date
import tkinter as tk
from tkinter import ttk, messagebox, filedialog, simpledialog
import tkinter.font as tkfont

try:
    from PIL import Image, ImageTk
    PIL_AVAILABLE = True
except ImportError:
    PIL_AVAILABLE = False

try:
    from reportlab.lib.pagesizes import A4
    from reportlab.lib import colors
    from reportlab.lib.units import mm
    from reportlab.platypus import (SimpleDocTemplate, Table, TableStyle, Paragraph, Spacer, Image as RLImage)
    from reportlab.lib.styles import getSampleStyleSheet, ParagraphStyle
    REPORTLAB_AVAILABLE = True
except ImportError:
    REPORTLAB_AVAILABLE = False

try:
    import psutil
    PSUTIL_AVAILABLE = True
except ImportError:
    PSUTIL_AVAILABLE = False

# ---------------------------------------------------------------------------
# Langues de l'interface — le français est la langue source des textes ;
# les traductions (EN, ES, DE, IT) sont dans la table TRANSLATIONS, en fin de fichier.
# Les données de la base (statuts, types...) restent toujours stockées en français :
# seul l'affichage est traduit, quelle que soit la langue choisie.
# ---------------------------------------------------------------------------

LANGUAGES = {"fr": "Français", "en": "English", "es": "Español", "de": "Deutsch", "it": "Italiano"}
DEFAULT_LANGUAGE = "fr"
CURRENT_LANG = DEFAULT_LANGUAGE
_LANG_COL = {"en": 0, "es": 1, "de": 2, "it": 3}
_TR = {}                  # texte français -> (anglais, espagnol, allemand, italien)
_ENUM_REVERSE = {}        # texte affiché -> valeur française stockée en base
ENUM_VALUES = []          # rempli plus bas (listes de valeurs stockées en base)
_COLLECT_MISSING = False  # outil de test : mémorise les textes sans traduction
_MISSING = set()
DATE_FORMATS = {"fr": "%d/%m/%Y", "en": "%d/%m/%Y", "es": "%d/%m/%Y", "de": "%d.%m.%Y", "it": "%d/%m/%Y"}


def register_translations(rows):
    for row in rows:
        _TR[row[0]] = tuple(row[1:5])


def tr(text, **kw):
    """Traduit un texte français dans la langue courante ; **kw remplit les {champs} du modèle."""
    if not isinstance(text, str):
        return text
    out = text
    if CURRENT_LANG != DEFAULT_LANGUAGE:
        entry = _TR.get(text)
        if entry is not None:
            out = entry[_LANG_COL[CURRENT_LANG]] or text
        elif _COLLECT_MISSING and re.search(r"[A-Za-zÀ-ÿ]{3}", text):
            _MISSING.add(text)
    if kw:
        try:
            out = out.format(**kw)
        except (KeyError, IndexError, ValueError):
            pass
    return out


def tr_list(values):
    return [tr(v) for v in values]


def canon(text):
    """Texte affiché (éventuellement traduit) -> valeur française telle que stockée en base."""
    return _ENUM_REVERSE.get(text, text)


def set_language(code):
    global CURRENT_LANG
    CURRENT_LANG = code if code in LANGUAGES else DEFAULT_LANGUAGE
    _ENUM_REVERSE.clear()
    if CURRENT_LANG != DEFAULT_LANGUAGE:
        for value in ENUM_VALUES:
            _ENUM_REVERSE.setdefault(tr(value), value)   # « Tous » / « Toutes » donnent le même mot : le premier l'emporte


_OUTPUT_PREFIXES = ("Mises à jour en attente :", "Échec :")


def tr_output(text):
    """Traduit les quelques lignes fixes que nos scripts PowerShell affichent (le reste de la sortie des
    commandes Windows est laissé tel quel)."""
    if CURRENT_LANG == DEFAULT_LANGUAGE or not text:
        return text
    lines = []
    for line in text.split("\n"):
        stripped = line.strip()
        if stripped in _TR:
            lines.append(tr(stripped))
            continue
        for prefix in _OUTPUT_PREFIXES:
            if stripped.startswith(prefix):
                lines.append(tr(prefix) + stripped[len(prefix):])
                break
        else:
            lines.append(line)
    return "\n".join(lines)


# --- Traduction automatique des textes fixes des widgets Tkinter (boutons, étiquettes, onglets, menus,
#     titres de colonnes, boîtes de dialogue). Les textes dynamiques passent explicitement par tr(). ---

def _tr_options(options):
    for key in ("text", "label"):
        value = options.get(key)
        if isinstance(value, str):
            options[key] = tr(value)


def _install_translation_hooks():
    if getattr(tk, "_i18n_hooks_installed", False):
        return
    tk._i18n_hooks_installed = True

    original_init = tk.Widget.__init__

    def widget_init(self, master, widgetName, cnf={}, kw={}, extra=()):
        if cnf:
            cnf = dict(cnf)
            _tr_options(cnf)
        if kw:
            kw = dict(kw)
            _tr_options(kw)
        original_init(self, master, widgetName, cnf, kw, extra)
    tk.Widget.__init__ = widget_init

    original_configure = tk.Misc._configure

    def configure(self, cmd, cnf, kw):
        if cmd == "configure":
            if kw:
                kw = dict(kw)
                _tr_options(kw)
            if isinstance(cnf, dict) and cnf:
                cnf = dict(cnf)
                _tr_options(cnf)
        return original_configure(self, cmd, cnf, kw)
    tk.Misc._configure = configure

    original_menu_add = tk.Menu.add

    def menu_add(self, itemType, cnf={}, **kw):
        if cnf and isinstance(cnf, dict):
            cnf = dict(cnf)
            _tr_options(cnf)
        if kw:
            _tr_options(kw)
        return original_menu_add(self, itemType, cnf, **kw)
    tk.Menu.add = menu_add

    original_heading = ttk.Treeview.heading

    def heading(self, column, option=None, **kw):
        _tr_options(kw)
        return original_heading(self, column, option, **kw)
    ttk.Treeview.heading = heading

    original_notebook_add = ttk.Notebook.add

    def notebook_add(self, child, **kw):
        _tr_options(kw)
        return original_notebook_add(self, child, **kw)
    ttk.Notebook.add = notebook_add

    def wrap_messagebox(function):
        def wrapper(title=None, message=None, **options):
            return function(tr(title), tr(message), **options)
        return wrapper
    for name in ("showinfo", "showwarning", "showerror", "askyesno", "askokcancel",
                 "askretrycancel", "askyesnocancel", "askquestion"):
        if hasattr(messagebox, name):
            setattr(messagebox, name, wrap_messagebox(getattr(messagebox, name)))

    original_askstring = simpledialog.askstring

    def askstring(title, prompt, **kw):
        return original_askstring(tr(title), tr(prompt), **kw)
    simpledialog.askstring = askstring

    def wrap_filedialog(function):
        def wrapper(**options):
            if isinstance(options.get("title"), str):
                options["title"] = tr(options["title"])
            if options.get("filetypes"):
                options["filetypes"] = [(tr(label), pattern) for label, pattern in options["filetypes"]]
            return function(**options)
        return wrapper
    for name in ("asksaveasfilename", "askopenfilename"):
        setattr(filedialog, name, wrap_filedialog(getattr(filedialog, name)))


_install_translation_hooks()


# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------

APP_NAME = "Ohm & Octet"                      # marque (titres des fenêtres et des messages)
PRODUCT_NAME = "Gestion de Parc Informatique"  # nom du logiciel
APP_VERSION = "1.1.0 alpha"
BRAND_SHORT = "O&O"                            # marque courte (bandeau d'en-tête)
BRAND_EMAIL = "contact@octohm.net"
BRAND_URL = "https://www.octohm.net"

# Logos Ohm & Octet intégrés (PNG en base64) — aucun fichier séparé à gérer
# · ICON : icône carrée (fenêtre, barre des tâches)
# · HEADER : bandeau d'en-tête sur fond vert de la charte (sans le sous-titre, illisible en petit)
# · BANNER_LIGHT : bandeau complet sur fond blanc (fiches PDF)
LOGO_ICON_BASE64 = (
    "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"
    "AAAASUVORK5CYII="
)
LOGO_HEADER_BASE64 = (
    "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"
    "fQOEYYQRSZvAvMcbmbCcOW8zobLLUl66GwVpHn9wmfFrsdfqlBwdstFdC9/RXGZE1PRukl+ILGmXrZBZzemuUtzu+cQmMZ/K5JCO"
    "+VZ36Z4PmdT+zDbZsNud3mbCCQccyiue/0JIEqy1qZ6ByOznVARjLAokzs1CxddQ3bGTs484njf+zqvRWkJggrT5N/svCELAkFQa"
    "HLluf170rOdg8ASSajHEoqg1BGJIahX2LQzymstfzKc+/FFe9dwXsmpgKUmlTpgJRomkKvW614ch+WfVva/ZDdoldOKRp2nTF/4k"
    "mu/Pm61O0hy/lUzTg9S5rynfyyZIxpaIHfuzmIznvsc153nXOVnd2c++jKsETfU9dqfLF8wPrKRTP11lPo4sWfDXOOcoBCHFUj/3"
    "b9vEvQ/cxU+vv5aHt25hx/AOtm/bRrncx/Lly1g6sIQTDz2K4448irXLV1KUgMpo2jPiuqj0ZF57aBaektDnyvr6BAw+2iJ52SXz"
    "RJzQdrhNJ01+rzLo7mj+TZl3c8C+VhOjLGR0O95ZnN53niwQWEjnWSZg7Zlot+R/rtN4v3mwkzp2ymvL9dXerCnatdZ0PrOUC7VO"
    "jUGbTV52xW9x8LL1xLURjJgcfGWWS9L5tBI+y0ZTAUpRkbjW5Lcvu5Kb7r6L//7mVykNlnCSvqfHIEFIPFzl+c+8nENX7U9cHcGK"
    "aVOqtzVtRPBJQpLErO1bxptf+QYuu/hpfPoLV/HF732Tbb5OqVRKWY52sdvQC47hZ716u/ZAi9RBZZc0z0oXJktNS48lhRt502tj"
    "9BLD0xmpxuukvztR863MM0PEdDgXO/VP8jooc1k7ZgIti3Yfwpw4v6UDijVOq4QWM7ZO0CIwAbRVmTnEXXKhg/hZ7RSd9WPvgier"
    "n/KjRfewAERbnPo5bPpEFanOYGMhv4lOc/NMwYaaYSU9UBzo4/7tm/nq/3yaH19/Ddf+5mZqmtBspn0YQRik2avE0fQJxajIgWvW"
    "8uTjT+WSM87l5KOOxVqDqzewYmYZNEyOsV+E4DwOIpxs4Xmlo7/G6DjC13HFrgV//C0DKX52HWkdBrat+7sgInTTNZQtbv3WXM4d"
    "ttIyhC5rJ+5WcWb30pq2U4x+Tm4h88XDP4/DWsvo6CinHn40l5x+Hr5RJ7IBiXdz2h0eJSxFqAguTgDFOz+r5I0j7d1758t/nwcf"
    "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"
    "yKVdmUNdVlpytBu5DiXZaxvnokuNzw6H09R7Bjp+rRg/L2XA4Xjc+jdQbT9ia9+oz+uXrkXr0V4dZjhLvr5tpBN6bvQnqac6XeeK"
    "HdexjzYAsRoiCZ2IsdCGJSfQ7rPqlu4FjMHGEZWkirVRrm7lcM7laks5nlrBqgQH9REk+PXIV7vd0kMH9/IDl76Cn/+xn2Kh2UDj"
    "GC+C8YL1sslYIEHu3tYq3HLPTj5+xadIqlNgWZW852BRufuMDMYaTH54klzJR6wNPI38ZxDTd7LvjUoZEEjQPOm0+aFMco8KI4bM"
    "Z/zdv1zGQrtFhOmtGaNOtN57kkqFW+7cyc4H7qZSqeKdy9W6Bvf/pWvA4JradzIPsrrGWMi/W5COtRhMr7q+GtCmAqkNybZ4JTaW"
    "tiiX33gNrhoVVgkZsAEYVnKcay7SzjIisblSkRkSF5AxJqDjB7wRwdCVhQ3+a92OQ7dTMWx80dSUz9/2NQ6aZlDvktxEVH1+aVjg"
    "dagj0vOlkwGp8l5RMDJoZFAb7j3G5l4Z0lvPwmXyS0Yntr1kWnDqUa/s0xafv+kakmoSOldjJB2LRQ01wtz8PJHTwwLTdteVbmJm"
    "hrw8bH5m911nkLEKFkcG4mxWZnQs90G6ZizaPfqjEyPeNm5htCJ4PPV6DbXS1XpaMggkb8979bQ7nUFJ2mH3124rD12GJFSYiAqR"
    "MWyZnQVfdEfSTYxFl2McX78O9WTviWzErTtv59Of/xxxJUZc2LxWy6PpJgjdzc/o+IkmQ070qzIy84pJIvakC7zjw++jKdqr5ox/"
    "lH2Y4vCMnpyzoKs4IB85FV5vKBxMCjDDiZKQZbxHRtevRlQAj2TBZa3/vpZk58gUULpSvNYrWLjmjh3885Wfo1abIe200cxNMEIG"
    "PWOCQk7/6CRSJHwK1tj8EKQYVSxSuIaMvtfThyhfI4wISZxgmx3e8FO/yHe97OUsLjQgivCbshUSCmwGcInhvZ/4CA/M78bHBsVP"
    "VMU1fqjokHdERAJUrnjJEncW6fk3FT4RuuTvChXw7lpsDDNTW7j8q1/ic9d+hahezQ9mfbTHKL5OksTs3b+PD/3bJ2gYj8l8Tiyf"
    "dM4V/UFk4CruE5GH2AvRkLroxMpq3U66eiqVCtft3MFXb7sJpioBijuBQcqBxXke2bcbEdvzVTnsCSAF/J4MfpDuSlo8MKfeUZ2u"
    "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"
    "91sAAAAASUVORK5CYII="
)
LOGO_BANNER_LIGHT_BASE64 = (
    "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"
    "/uBb/PDqKxh1tdY6GoSWwRVlxJjWGuXp6D5nLfVSqdT6gCIW7xwjtXFuHLmXmzbdw/9e9xPkv97H+ec/mZc/54U89+THsmFoDd4n"
    "aQwk/fbuqeNM7z2BCbj6jhv5x/e9A4oRifGIKuLSaW5bCCEM2irV0p3gm0x/pTMeA+l/naxh++huNu/b1kzRMV1KYYI1AZfdcjXB"
    "QJn3//VbWoOSs533bM7Xp3ecQZOYMIgYqY1yzZ238aVLvsXFP/0JI7WJdK0VMDagUCpSHChmIwuZmqtvlipNixXSpOtCytoZT8a4"
    "d+c+7tl+Lxff8hOCL3+UpzzxAl75zBfxjLPPY93QSpLM+3K6pX2qMQ0rwmhS5x/f9zZufeBOAmuaJOzWHGxQjCiI7Rlh64xp7JTP"
    "Q3NcJQhTXnA9rnL9PTejfeJYxRAIJNU62z67n8edcy6nrtmI782Rlm6H0LNv315UUpGCwAYsG1qBd6BBZyDTv0PVTO4m0WB0No0I"
    "ncaXMO/4sQDKqOjMQUwQWNauXcuuXdvxSZ0gEPbu20O5NIg1haa2U94cnDQa3jZib4+168LkVHSRNHqbI3yZTYTSR51zFsm8SLPo"
    "IwtsgE6lgDv9K6pR6toAIA4s7/rMf/Clb/0Pe0b34wuGSrGECQNUPd7H1OOEHvG6Nvc267QEhRBnhAS44b47+f2//0te/Ozn8g+v"
    "ez0bK6uou4SCtWl1ehaVy1byY4Rdw3sZi2uUKgME5bTr1XlR25RIM02d1CACvhgyIo6HxvfwRBHuH93JOz/2fi763jeIi5ZiqUgp"
    "LGTWIh6f+G7STcdC4BytObIgClrzMt/+4cXccsst/M3vvIY/fvavkqTGI+3XMYAtkAhEtsj3f3EVH/rkx/jpDdcRDJbxlZDQhFgv"
    "eHUQd4v29FZpfZZLhOVCen6d8O2rf8yPr7+a1/7W7/FPv/k6Ionw0pxYWzoMBRHJ5j3hyPXrCW1AokpfEpHQJVPYq1bf7BA67ymV"
    "Slz/i5vZum83R65Yg/o4C6j734fOexKB7/z4B9QbdYKohOr8+ezGQJw4hioDDBbKS47GO1fWTNewUpPvq7OQo+xXaPeaWXj5zIJk"
    "cpdi1mNumRy+Mnva/5QrcacojercnjPppLOmzAoJIgxw0VWX8Plv/TdXXXsNNeOJVg5Qn3AMlsoYyURL1NE9XyHtNTE7776z25JR"
    "Zo0x2FI6S5eOQxguu+anXHnlFTzx2FN44TN+md/59d9miIC6TzCiBGLnNEa4c2Qn3iiFwRKIS0cBnKbq1qqtwcHZTDpIpyJ0trf7"
    "jtHgIAwJorBbPb5ZDNU0ISzbFewc3kutUadcLOFnoQcgnTR1TemMgQkgiPjmdZfxqf/9Ij+97lqqcZ1gxRA6EKY6BiZtKCTqWqwW"
    "zWbM22t6O3E3It37eijYrPjnERIPP/zJpVx22Y95zJln86oX/yqveNavMIhJKZZNW5tZKKq2BnVcwkNbN1FcVoHEgbVZ4Saleqr6"
    "7nijR5W5m6IvU8fJqmCEQqXU5w2Z9HxJSi8ea9R4YPtmTl2z8ZDbroL5Tiw575moV1FJq1jl8hCDg8uoVqtEQTRjQtLZKez8ltlU"
    "Mzor+ZJTRheeEM7lFRVcApXKELValf17dhKEASMjo4wtG2H54JrD0IJ48bS5NOXnLSpTQBZJxqdzrFdl4a+rLKZ9zPSf1mZD+4mA"
    "HawAwns++2H+4wufwJQjCssqhNYQuxhfq3dIkfsplG8UxGS/2WG9TTe7ANRaPvuDb7B5bC//9ffv4qjiIIk6rNhZX1qVtEJZDCKs"
    "SZMj9S4NxLXfLOUMRRZJZ8F8JPhygZv3PcifvOlvuP3eu4mWVbBGieM6jYb20KS06/NOfl2Haru4NzhQYcveXbz+3W9hx+at/O3v"
    "vRZJHN4ajBi8eBqqWCI+/L2v8u5Pf4Dh8XHClRUa+NQXPXNabhYdtHsD6BuMWqdZ8CGYoSITKrzr0x9hYu9+3vinbyBSS0F9ppDb"
    "adVzaK8ONkvUjt2wkYB0Vkunfd+TVQRTA+tUkATvKZQibr7rdh7euZ0Ny1f3jTmkQyW8VKxw9QO38vObb8AEwYKfXIMhiWMGB4Yo"
    "VQZmva8fVsu9zH137R5j0inX0fmcSdHF+2xzfS3NOipiUjsjMSGbq/t5xyc+xFcv+Sax99ihAgUBUUc5DCGj4E7iukrWauyS4+3T"
    "H9L2fGLLNU6VUhigxvLzB+/guk/ezk9uvZ7Xv/r/4wnHntlSnw5mQ7PM1s8kjvHeEUUBcZxka3grJ53E3pE52jyIdrPrWsGD+jY/"
    "SNudUnUOxOONm5JePiWcx6snCCI2D+/k/335E3z+e//DOI7lKyoUawG1Rj2dezOpy95kydXem7YnVu8MMjqSeMnabsuGhqgmCT+5"
    "/Qauvv0WvvujS/mnP/4zzjvmtIyW7TNRlukfBuko2pSKJepuPBVE89piE3Vrm+g0Kv2zf/LUuz68LZ9JyQguU56NJJx2BGBJJISS"
    "bSAOz/YdO2jUGyieMAhZvmIlSZxQjIpzWKRkCThtLO3vnzSL2bfJYKanO7aMzjPFMVV87Fg+uIzRkf3EroF3sGffPpYPrkVUeEQu"
    "LYeys0v2d6Z2pl5JtTZ6ql7i5zQ1KDqLpUpmsb7pQnu6mbSF2kU8b7PT7JSMau5VSUR4eN9OvvPDS/jEVz5HsKxMLJ5x18A4bVNo"
    "Wi4dMmuKZzN58UYZWDXE5VdfyR/+w5/xyTe9h2NWriHOZgLnprypk70Au55BmeHZTEfYmzHRcG2cz3zjK+zZtI2bH7iHyuAAceLS"
    "2bDAIJ0y35NUnX0HJcb0/V2JjylEASYMePsXP8Lo+Cj/9rq/SQ3NA4i9J7RFPvK9L/MvH/t3JownHChQj12q0KrNBGZycDUlyzm7"
    "N5uJkBdBrFBaMcinv3kRE0mDt/3pPxBKmJKTpVMN6dDOHVxGozrvjHPZsHo99+5+GALTrlFMiiJNj/p079ya0nAJsVW+ePFFPPmU"
    "s1I59CYdt8ca2meB5Q+vuZyt+3dRXrmSeJJf8FyjBEtSH+Pkk09hxbLlqOswTjus9wXps0f7ebyEZBIoC1MdM9otd3/A9uQZY2Yl"
    "8QnGBMQifOOnF/P/PvEh7tr6EGaghAkjfJwVw5ym6s5TKXB30SR1zqqwuLSgwmAJr8rF11zBLXf8gt9/+at49Yt+kyNKQyRJNZ17"
    "bs1nZ76snXtTth/YIARVnItba6kx2mMdLVPbps0Yj82GRdPmRjjn8N5PM1bVn+atmXW6DUKuuv16/vzDb+cXD91DwQaUg4h6o4ER"
    "IQqCdF5Rer0t/BTetqY7l9f+z4XPlocqHh8IK5ctw8eO//vZZVx/2028+8//kV955nOJJMgEnGTK89TrcRsEFumos6rqFAnl/Nao"
    "/jOo3XGLprLcrbl/d4i2TcxcHygrlnq9xr59u1vGoIODA63h0dkOsT5SHZqecCyl2uhsvdK0tbjKItmmyAKqdyrNTsPBvbmMSQea"
    "jTEMDA60TM7HxseYqI2kN33uSzhdYXHRKkOLucd33dN6cAyHhfb8mi7QKFhE8CL83dvewoe+8ilqkVDHpwUMKzgDiYHYKE5SWo/K"
    "7I+m/2OgILFjsDLA9TfdyJ+85Q3sGt6fzYTorDvti1O5166kNTIBl19xBfc+/ADFwUqaCHYK7Szw/gh8Jg8PFCoVPvGtr/L+r38G"
    "E4Y0fEzBFvn61T/g3Z/8IOO4VO694VrGvE0l2rmc9+a5F5/+/tCnw/nGeVhW5pNf/wr/+MG3pVLr6tEkYak0k1wWoFSCAk89/ynU"
    "snlInQObXAW8ae4lmtpBVQp8+9Ifcs+m+7EmzM5hj2yETwhskdt33sdXvvM/+CjEeT+nB7HfXqiSUkZPOPpYCpmnZcuQ+rDNA+WQ"
    "a0d3+ddJbwfyAO81Pc2XSCyjrsGbPvU+/uCf/5p7d28nKBYxnnR9aL63Oa7Jc11DmvesZt2wcKDIcNzg3Z/6CH/wz3/OfZseILAF"
    "GnG9Nfs2YytYOr4USafmdOmYaqqm9ggTxvD/vvxxXvn613Dv9ocpDFYQa0nUp/Yapq070df+uoN12e+YzkxXO3IMQ9qttNYwsGKQ"
    "/UmDN7zrzbzuX/6WzaN7MBIQd9qc6XTiOIeGR7Z2KapzuBjTp2Hs6Ogo1WotmyeLKFcqWGMwB3mo3/QMqmvWq1fvcC7BqcepwWPS"
    "RUEVNEC8yR7YJt8/69pktBufmVknPg0mVTPp9FkQwryAWIPgUB+nA9TO45zivaDaHmzFa8fwbXc3wniXzgWJ4omz95BaAqTcco8X"
    "38HnP8h7YDZUXClXUq8ggbgRMzoxiufwMiM+tCMRWepSfc2ddGEpUXYqEk0Yro0TDFWo+rjr2XAmO2Se1fKODc86IHGUlg3w81tu"
    "4qNf+zzGmEdgetZ00e2TWp2BchkThbgkwSyy328zT3FGicIQKgXe8/n/5NLbrqZoS9yy+37+5T/eSdUnmNBinSfUlNIrurAqRvPn"
    "gywxFA+JKIUVQ3zl29/gv6/4PjaIUlrQEipIqXoChGc84fxUlVOYFy1Pm8JORsAII0mNf/3Ye/GqOJe0+sIeUo87CRhLarzt/e9h"
    "y+5d2HJE4qfwk+3zhno7UADeColzrFu1muOPOa5NF/UsOlX+0OwOLlY4ph0W6ouQGOrB3ylS79c0hnJieM8nP8QHPvcJimtXYCsF"
    "TOaPGnownlbR6GDA+nQNVxRTCAgHK1x+3c/563e+ie3j+wiiAglJh0i4TlHK9I/wPS09ccAcYoLsoY1VqYvhnZ/7MG/5yPsYjyCM"
    "IiR2eO9StWgjOGl38hzpPto6zBSHzO77+i01qTRPen0akeF/Lv0+f/Wef2Z7UgUT4sW1s0ntmDnvd51UHzmqdW/x7hCO2sxM6Z/P"
    "3FbSS5OenYlaFSeKaySUSmWKxWK7AqypCmjz0FZCpTgcPlPOklQSrfV18+g+eb5HQEa6Xjulz6RqgCiIi7E4SgEMDhYpVUpElTLO"
    "GtSkilXGFTAaYvCpT1lTSUiD1ETSekwk6fdaAZMg1iPWg7ruVndPBUQBZy3GOkpBg4gxBsuGwYGQUqlMEBRwzqTzSHWX0RB8JhXe"
    "fh3rPWXjCY2jYRKCsEEQQGBLDISlVIWsYFDi1BesmzzXdUyqlPVSsZT0XGTHbBXHsstHoVigVCyRxI5CsUCt1kiHjOe1/+vcKTaH"
    "7GOVJv4tep7XtmqkIfPZMWnl3GvrMM1rokwK5hVFje9ZpaTn2kubkNFvb+jdPyZZuc5ViSaLzLtm3ab62s9wfXuDoBkCoux3q3ic"
    "eLzxiAEJBOcalAthz71usN5gm2tHc/2Y8ug8TR4xmdls9rsSo1RNgl9Z5D+/+UWufeAOQgE3jSBH637IAgwlLQqJpEWW5uB882g+"
    "a+lh+hx0PL2GYjHCqUONEkqqfuaNz55/QaV7feh8/eY926SLao+5uArp/Wc8op7ENTAGRhs13vmZ/+LnD97JX73339g6sR8TGkLv"
    "UaMk2fnq8m+aqorsdcoj3Y0cTtJz70UxcYwEhlop4P0XfYqt4yNIIcqUWvvcb73V6T6rz2zu1MVbKTzNSdWT1x/FyRuOYXx0DPGZ"
    "qiId3ZOmaEPXAaoZ9Zh0nAMRrBg0snzzliv52s9+QGgLxD7Go9RVib2nJvCvn3ovP7n1WqQcpSw4q304gNL9rHckgdJ1tgxqDPV6"
    "neNXr+eJp52J89lc55zW/4N5BRZTVbrfetX5vPVTaTaTj6ZAV3ONwnatpX6aw2V3jSAE2Rpiml2rRbATabfYOt77FKej4RMaLhU0"
    "eutF/8V/fPXTVJYP4Go1kmo1VRrN/nhxHQbeTWq0TLlOpEfPWq3te7J1dK4trYWnY89SqMcxiUsor1nOxffcwh+//R/Y1hhO9+hm"
    "FCzg0tUnLca3it6KSLpvd++DnV+2r1D3ej5ZFbz3/bffa/PZ0+77Sm0HjdZ0iINJn7nd7udL8dTV4UzAJy75Kh+/6PMMrFmOCS1J"
    "PcaihEGqjtncYdJ9qZci4LvHWESzg9RrofMwpAqlxvYcJv13q3gL3mSCSNnvttZQXrOMb//8Mv7uQ2+n6hqol6xR41txsPZEHdI0"
    "jm/Rs7RnLZss2tY3x+i5x/rFw15m2SUUDtmWSTCX4M+IUk/qjI+PE2aDv+VyiSCw+FgPcitUUEmDM+sdFRQjNcY338XDm+9CfZ3A"
    "BDRshVXHnka4eiPOVAglREnaAY8avAgNk4ZDJRcT1Pcyuv0hRGsk6vAEOCmzcv0JOFvJ3M76VEwFAt8gkirWD1PdfBf3btpENXZE"
    "xQGGlq2mMrSeysZTSGIPRNQlfTS7r4qh6mO0PkFF64xvuStNriniPNRFWHbscRAWiTGtxfNg1x00E0UolUqMBmN4p+zfv5fVq9ZQ"
    "KUQ4yB0JDywZaMl/gg5i/4IUtzoH8P0U8yeisxIom5zz9r6IZsp92dfeGva5Kv/xqY/xsbe8i6IEj+i4VCe9tUvwsK/OikwW9JIe"
    "5diu15Yumq73nmKxwE3338pL/vmPaIzVMIWQuNGYPCvYeZ1k4Z+vaYei3hOWS9z14P18/rv/zet//Q8wXglElsR0sRiD9wknrDmK"
    "C5/2bG7/yscJrCFegEm8qmKsYVzhbZ/7MOeddQ7HDqxL/SWDEC+Wd33xA3zqoi8i5SKJT4OuuTzA/brsTZXMJ579WI5ZsYaJiSrl"
    "sMjhbU+rM3qGHlzy/+QxAD1IzSrNbmzxEDrFhgU+8H9f5n2f+CiFgQphGNKIa/0tVJq2EdpHVOUgoB7HFJYPcPFVl/PW976bd7/h"
    "zVRsgThJiGzUk1D3U8BeSl1pxfmEyBT44hX/xzvf/+9IFOLxJHEDEwapQKr0GLHPb5ef1/reLSymOIHS0CBf/963OHrVGv7pt/+E"
    "yKc3SWf62zVlmu1RzbEmRXmk1MaWwgh1MDdZesNEbZTqRJWoGBEEhkKhkAkpHOxGqCKqeJNQMjHJ/m1c972v4oa34mp7CBujhIGQ"
    "2BIPXreCjY99Fsc/9pkEocvomxaVADWkFWdJGNA6xcY4913xXbbeczWRqdHwjoYG1MM1PP3X/hS7bBDvbVZd8F0bsCQxA4U61S13"
    "c81l3yLZu4lGdZSJ8QkKhZBCeYCgsIp1xz+Wk85/AU5N2hnNNuKmsarzHhFLwdW446ffZs9dN1C0CljEeRql1Zw3+OuEa08kxpLp"
    "Lj0StzgiQiEqUigWaDQSatUajUadgQLkHvUze/fl4BFTIZRF+HmrKbU8LBS48rYbufyGa3jh459G7BKMDXg0FCdE0sJQY3QcYyxu"
    "mhm+AxHgqYDxDqOGr3zzf3jR057Laes3oj6Z0m7hUEsK06DH8PILX8I3f/h/bN6/O/Uwk/knhYl3RIUC92zfzLs+81E++GdvIQoK"
    "7HMN3vapf+ezF32JsFQklnQuXOdwfXqDdZWUDYSHclTkRc99Hqqaqqim0rKHj81sPxEQNYc8oVUPUq+0WaSxYciVd9zE+z/7CTTz"
    "G200GrPe/g76HJ4I6hyr1q7hf3/wPTasXM8b//gvsRmT5/DhO6eq1lYibn74Ht707n9jIm4QRpY4blAplan5ODO+PzSQZGKGVoVC"
    "ucIH/+s/OfO4E3nFU16A+qQ1y3noPIWm45lImXpNb9lDOfwzc6v+KONjo4RRgIhirSGwIUnsUvpbRumci8qoWchC6h0DRhjfcQdX"
    "/u97Gdl6LXFjP95UCNYeD5V1CBBO7GL3Dd9j8xVfhfo2jNRRn+AVnBG8iSlQpZQMs/m6i9l6y5WU3BhBPMKg289QfSeVxl5Cm1Ko"
    "tEv+zRLYAOc9lYJlz303cs13v8jE9vtpjA1TKJRZte4oioMr0bhOye/noZsu5ZZLvgDVrVjr2gll1uUzXhkwAfffeDlbb/shNLZQ"
    "27OVaGIEndiGaezJhpdD8EFG9eIgU2QUwRI3FBuEqTG2dwShZWx8PO0O5nlPH8qQLCAy6kfT0R46yCO1iPdQR3poJPMOsibRqTjk"
    "6GJGPWEYsGN4Hz++4WqSrFDyyPcI2veDkp4/VdMjtNBzf0qn0p3M/vW9x1jbqsT2Ow7E/aZG0lzDeySw3PHw/dz04G1tTy9d+BN7"
    "cIS6LN7FnL3uOF76zOcR12OMGAo2zHyzmhQxk87ANw+dRsBC0uKiiUK++oNv88mLL+KObQ/xl+/4O77y3a9jKgVcaDKxiPmZlTtj"
    "cMakBLRYoaGcdcoZnHPy6SBQKETtty6zXZ0eiSuwSJUJbV+n+a9X0lMqWNjMrSxQvG7u9kUpNbCRJHzqa1/mwZ3bKJSiVGV4UoFj"
    "Onrw5BGYxb03dJItgqLUiaEc8s1Lv8892x4isiG+o1vfJPI2VcObox/WG4zvp119AO5n7XxoO9dq2/Pbpb9gtqT7wH9+9TOMuTpS"
    "CmmQEIQBLq5nvhnaUtGceQ1fzNhDJ1FlVXzGyFHUKmawyHv/62Psr4/hTNMyyWNUW6NgM+6uk+KKxZjZ7bzO3V9rR1FBDw9Rmaa5"
    "qO/jHTWVhNCBWXc9UAiUZM+d3PC9z1OIRzDWMnDkiZz2gt/ijOf/ASf+8u9yzNNeTrhyI4HGPHjL5dx13Y8JygYbCN6kVFFPwnLr"
    "2Xrz5dz2029hZISaDznqtAuoOwNJg1AUY1P1NyNts1Ex4NUhxjA2vI87f/wt/N6HwCes2HgqpzzrNznrZa/n1Of/JSc/5ZXUibB2"
    "jK33/4R7b/oOoo10itGkjgQT9TqVguWBK/6Xzdd+nwJKNHQER592DhrY1GcsClFTxFMAtUhrYPbgnP/+D4C2+OUi/nBWD1jkBa93"
    "iOrguv0dukXMqYbMDi2iWGLTmUAbJxTKBS752U+4d/c2AmMzT6JZrmdN3Y0plPFme66m+7lZvabO9fxrNldJJj4wj/ff0TiffdLQ"
    "VlluvrdEE4KBEhd979vEpCyLxMW9Rrc9nKJDQnou/cIYEjyvefnvcuIxx1Nv1Ikb8bxV8oyHyEPg0nmGt3/qo/zGm/+U71z5Iyas"
    "p2GhoT410Z5HwuAzkQgvafIZGItFeO2vv5oVpph5fkkrGXSH+64gHdr6C1qvFBaB2qa9YpByELa1zCPPGMMPbvgp37nsEgYGyjjn"
    "UNGu57VzvTpg76137dKZxPKUBg6pRGzfv4tPffGzOJfaHExVxm2LKaaxkFHpspfopMDO53PO5ed6Ezfpc08lSQ1BuPrmn/OdS79P"
    "Egp110CM0meAafp9+SA90Z3nwHmPqRS4d8dmvvLNrxEQUk/q3bXxjn0snQWdnqIwkzLtQmT+pOf5k0O4U2LmM5vQ9PFoD5jKAU8I"
    "u55pTYVgAhez5cYf4ffcT1KtsfLoMzn3wpez7szzCY48k/IJT2bDY1/Icee/iHENKYYJ99x6FXu33IuTBCeeQBKWBTGbrvsRt175"
    "HSoDwpgqR1/wPNae/WwSO0g9SQ2VPYJXyYZ92zK5jVqNkom565pLSEa2YhFWbTydc176atae/Uzqq06jctwFHHneCzn1ghdCELB6"
    "yPLQXT9jePeDFKzD+IRiocTqwYiHrr+Eh6//OiUzRpUKRz72Qo4656nE1lJz0PAWrwGKzUbPNRvuP/gJoaqmi6WYjkLB4SAMc7Ci"
    "wYOdwOfnp6mQ2DzmCy+pyiWi4BJKpQL3bHqAa+//xby6o9N/WjOrn5wkCaJ0WeX0C1QWfv51wVdLF9QGSQ+nnmiwxHW3/4IH925D"
    "RAhs1JRnOORRkBAX11k/uJI3/Mmfpd6OIl19lLly7QIP1is2sGyvDnP3ts34UkgCuCyBn2/aoaTy/c1u5MjIML/ynOfxy+degPeu"
    "S3Xcw+FtO9EaIVmsJ0AXL5A+mOfC+7Q4njT4yEWfpx4olTBKk78+52exVvap1/NZ/AbRHgq80tCYJIRv/vj73PzgnYikpuPSJSCU"
    "2iM0agkFWyC0IYENMUGEhCFiLb5fkiDz2wkjG1AIQiIbEAUdhw0Ibfo3zhPHMa4z6eigSiiKzRhtH/70JxhuVHFWsFGUCpzNeL/M"
    "7/5eSF239Z46aiQOJY4Mn//u/3LvjocJTJAJYHa/TwXiiRoGIYxKhEExOwoEQZBem4wur32e4Ln6EYq1GGsJwwJhGBKGIUEYEkQh"
    "YXbttBY3Xb0PuYjPzI2D7qlWq2lypB5rLUFgM/XNjgCoSxVpEdbbZqUzUyVNGgmRRPjxmN133c6KSEnwnPj458KKoxnzjonEU3WG"
    "cV9k7YlPZNmGEzCSUG7sZMc911OILMZAoT7Krlsu5+6rLkKSYXY3LMc+6fkc/aTnsWPMEccQSoB3mTKQuKySknGxXTq8b0fuxm+7"
    "Cms947KKY866kKB0BGPVmIJvENZ2oUnCylOeQHnFcdRGHKVqg9EtdxKacYSE0bH9PHjdxWz5+ZcZCPYyoY5TnvYijnnCcxjzIYE1"
    "RM6kXmCSoDYB4zDSVCnUSceBsvtoHmlH0BBFUbaYehqNOk23GmG+VJnDOXowPcpjncfUKmRzof0Ylmq+2ZlELVx1sF/Vz/RpfM2l"
    "IqjGZ2qvHpPJbzeCjCkWGW6++3biLLCY/Blm8z5N6+iinWgvt6/jXPV8xvTeaaukmc5NOaMboqYnkEpTJ6N+UhGu/ez71tGrStoW"
    "uLOtQ6Rtg9B59L7XLpW2WV6LriKhgLEWp46Rxjjf/tElWcHOTX3r9yxQj8jq03U5fUZPS3jRORfwG895MY16AsamHpqW1n3HJJW8"
    "/oqgnnb3uWQDClGQ6oGqac3tzrnQn9GsAm8I6w4be+JanROPO54/+5VXM5i4tp1MHwmsqZ+EJbr+t0wj/RzXq15qnOu5ptql4Dqb"
    "3VT6aDzrgU4MO6l9Pr3aP7vlOn7xwB0UykXUJakdmKTKwJ373UFdz6WfQncfBd0sgfLFgE3JCF/4yf/hNUG8Zi5fmtLvgZOPOZkT"
    "jzqWnQ9uYe/mHezetpOd23ewZ+s29o+MYMMIwaZU/Wb1ZT40dhEaozV2PryVXVt3smvbjuzYya7tO9mzYzc7t+6kaCyPe9zjiKIC"
    "KctVwfum4SnOJxgTcvmt1/PTTXdgB0uYJu2+WXyadK9Mdz9nyqLa2Rlt71+SWQ6Z7O/m1/NpLnY+DapKUC5y464H+N7VV2CNxfus"
    "+mm0xUiwtsAvPfEpVHcPs3PHbnbt2MWu7TvZtXMXw8OjuHqSKvBimyIes+8QNi3rsmvrHezesYtd23ewY+dOdu7cw86de9i1aw97"
    "d+1iz87d7Nuyk3OPPplTNh6DU48Rs1RVRrsFASWT0G+3qHWqXW6BUzJZsuNThTsRQxhAIMrYnm34+ji1ep2B9ccytPpEqvVBfOBI"
    "AgUT4GOhWFnPqqNO48H7f05UhD3bHqI6vp9o4Ahc1XHLjTdSMDUaYZkTHvcSTnnSi6iPCKEWiIIA08jyeZ9ktId0cW7KfUdRxNi2"
    "3fiJvSSNcVasO53BdSdQ9UXqNpWNDkmYwFC0liNOOJvbH76dgaJh76b7OP5xNcQOEkjIPffeRRh7Yl3Oxsf9Esec+0xGXYGGDXCi"
    "mKxT2ZLQlZSmoV2L62Ke/5k7hOl9YDCS2izUG/Xs3/M+17RSU30l4PSAK88tDRuvDuqVLux+Nh2iAKpAKKn/ZyZH3bok84qY0mvo"
    "xaRFstBy5923k2hMKLaPslJ/dbrWJtTH5Hvmjl5bobVJHvem/VpWDAHSEgkQEbw2g7fF6dlpJjHYK3bcFB8xJtsrXLqOO5t1qHxb"
    "Gt4wn6G/dnFOjWKMoZo0uOmu2+h8OdOnUyWH2D2fLgeCU88yU+IvfuuPufK6q9k0shtbitLRAF2ABmZmU7GYoh1RqUi1VqNMyJt+"
    "/88598jjqDeqFIJSXzMbOdwZDa1shD6LisxCurVfV0vmrOvYmQSqdKv9HkjmvWbUyv+77BLGxseJyoXUz9l4vDRtJaRTK35Od0c7"
    "7jSZ7gIQpPYD/dfzud592vIGSNQhxYArr7uaxu86SkHUthfPNDXOO+pEvvqej3DTTTfjwxCHJ9HUSuzH917LpVdensaumSefzKcz"
    "JgKNhOc8/gKe+/hnUpU6pSCzemsVDIXEO444Yj3nn3MeQabCb0TwRjE+65hlC8DPbruObSN7GFy+jNi7VrHZS/OzzXJfEG3TIbNL"
    "2xLhyX6XlbYtznzpy1N9f7VR56Z7bmMiqVOyUWuGHRSHUrCG9/7jW3jB05/FvtGxNHFUxYhlb3WMz37ts+wa3Y8UA3yfgHXa/Vey"
    "woFPDVPWDK7gX//oLxg0ZWKXYLMkszkKYhUCrzzt8U/mmGVrceoOOfpoMJ8EoJ0INAdUO7JEb3ru+oVvBypKbDObCDEEBqzU2Ldn"
    "Ex6PLZRZvuZovK8g9YDAO5JQSXyMoYixIUMr11GsrKSR7COujTG6bxfLy2spVJbx1AtfyvUX7+e4DadyyhNeyHCtzGAUMhCGqZyt"
    "CMZY8OmiQ2DSZLBZqYhCdoyOMj4xRiUyrF23FglC6t7ijMUqxGppaACRZWjdMYTlQdSNE4/sxY+NM2YLUIh4wtOfy40/HGP56qM4"
    "+fyXMBJHaDECY/G27VXGJAlknaLpe2C34/bcYBr0OXV4zY3pp31+OoN+5aBer0Mx/2vNSPWT9VaZ8/mRzD3KIIQYauNV6o16Knpi"
    "hSROsMUCpUoZTZIFCGTTIaqS0HAea4Vbb72Ver1BqVhBSXped4qEcBHeQ2eIpZjU20lgYqKKVBspXUVT38NioUAQhThMRzHJ9HRn"
    "52oDNPmnDEJoDPXxKnGtTmRDnMK4SYhKJcqFIs65dNXy83HP1k4Z7GajjYd2bGZY6wxIMMm2WQ/xp8saQ5WYk9du5O//8E/463//"
    "t9TexCm+qen/SCpqNrd7I1QTR21kgr973ev5rac8H+fqRFFpSmsKeTQw3bs+6HzXc100+5mD+/ETdtdHueOBu/GaeoaqTTuDadIg"
    "89rvVLP1XCy1sRr1RoMwDEnwJElCVC4QlYppN0yV7v70HBJO1VZyo5quk5t3bOamh+7kycc/BpfUsCZMC/EKJI6zjj6Js44+adJr"
    "bbx9Iz+94qpUsdOYeV1TzR62QIXfeN5LeNmTnzuLn8n8S8WSZDRQY9NkMLAhu2rDXHv7zVgjPUMGMos7T/vykTQr+lkxNCZqNOoN"
    "wiw5rCUOE4YUKyWcLMCuo6d4rt5TKJa46Y5fsHXfHk5csyGznBJcxo9RHKvCMr/xjBdOern9OH56w1Vsue5nmGLQ6sPP7eKk8Xgc"
    "x5xz2un8+fNeNasfrTZqFMIoY2no0ksIU/N3bVFGRYQwTHnHxhg06dybO0+rW7jfYGYGnUhKmUqSBmId+3Y/mGboEpFIAVuqECSO"
    "KFAGRKipYKyhPjFMWAQKijYc9bFhImIMnolEKa08gae97B9wNmRULBrEII5GbTxNAHsCnTSA1TTcMQGuETO8exc+ScVlvEsIoiKB"
    "FQaLihvZRxSUGTMRKhbKQyQSUBLBT+xneO8uiiecxFgtxg6t50kv/B2MHaKeDKAiRBKQqBAQ4JGMDkoPOcRM2rQX5/zPlBDaTAVP"
    "aDQaiFXU+UcF+XP+AUOzMyjdBnEzblqdHD4zewqlHML5prS3sMmk1/ZzxiQT6P6Bqoi01C5DhGTfGGedfBJHH3k061auI4wituza"
    "xu2b7+Xe+x9AjCEohDSnX+c7bZYaQKeFoiRx3PfQfTzulHNIEoe1FqOSdc902hkYXVAFP3VjEk3fS1Jz1KpVzjnjTE5YvYGjVq2n"
    "kcTsGd7N7bffwaZtW5GhIjGeKIzSrmHzjOvCkw6jQuSFkT37OP2kUzjlmOM5euU6GknCltF93LH5XrZs2kypVERRakkdCRamSKqA"
    "DSz7xkZ4ePd2zlpzDC6bc2514Q7VrCSbuTNAiEV9wiuf+StcdfMNfOW736S8fIiGq0/pgzsT13ZB1eiOPSVJ0ip8YCzV4XF+/fzn"
    "8qcvfhXee4yJMmER6Vql5jQ+sGRrYtKnKOvn8RIyt/W958eb59v4boXRA50gOu+wtsBNt1zPvds3UywWiFESk6pfmhaN3nTRpGd8"
    "XefSLkycECQh5558ChuP2MgR648gjh13PXg328b2cv9DD2KtRaxJaY/SVG7XGecPO+1TpKM+6dVTjWMuvfbnPOn4x2Tiy6YdE4YB"
    "SdYoaJ5epw4rlrDusWJa1N2UKmm6KazMPKduVLBqSapVkiQhSaoENuioctnWRxSxGGMw2Iw9lu5oDotomiQ+tGM7P7v+WsJCgcS7"
    "vqJV3WuFmdGnV7wQmoCxPcMcv/FozjjuNDasXE0lKvLwri08tGMLt9x5O8XBAbyQKrnKQtRzU92MgXKRW+65gxs33cUJazbgFKxk"
    "+QpKkCWrziVoxp9xaTWLkfooagPqVig2qcc9djqzeYthGFKr1ygUIiZcQqSKy7qhkvkiS8aeU0jnTKMCCRB0KtYutQ6h9FTgVbXV"
    "QdMDPLbvTVv9SETB1BGppa1yCWlgcb6K1Sr3XvsjRnZtwUSrOOGsp1FeexRVCtS1jNd9GJ9gtY4Q4ygzhiWIPE7AixD6JKU1GY/i"
    "MyEd3xbUmWIQRbMHg4y7XUjGePjaq9lx140MDa5m7ZlPY9UJpzFsLWILiFoCX8WQ4LAk6gijIXxhAOcN3inWJ4SxEDWUMIaa1xbd"
    "7VBQXWxefzFpIA7pvEDOFp25srQgdyg5TARompRzXaQxHk2lqev1OkNDy/iLP/lDXvr057Fx1YbWIHcMPLh/G1/9/jf42Oc+Qa3h"
    "oBDgFpgENdcH7xwPP/QQjzvlnJTelHkkyQH35Uxp7NYI1BqsKQzyZ695PS9++oUcNbCKQvZdEygPPHgP7/3sf/Kt639CsVyiNlEl"
    "DMJ0y5zLvSVTxPEiiFdsLeHPXvmH/MFLX8lJazd2DdPfvvMhPvWNL/P5r/83lKKMCrbgFjw2CBitjrNtxw7OWnMMqj4NmpaQsonN"
    "9P4E5R9/7//j1ttv4+aH7qU4WOqY2X+kHlnBWsPE8CjPPPkc3vuGt7CsOJRW5zMqnbQk9Q5f+8HJSdwh5lUnHXPnchCEmrPXvvb2"
    "m9i+bw+V5YN4YhKT0uXm8rubtVL1inMOMZbIhrzh91/Ly5/zKxy7/IhWmjIOPLh7E1+7+Jt8/MufZcJ7TMHitB2tzr/IJ4zHDX52"
    "2w3UgLBDhck1y+3GEBjTWtuMTxlliRUaljQhlvmd++a8nRdwItggIDEB1gTtfFJsxwNmugZIbcbectkcIsCN99zCaL1KeWCIxjSe"
    "sbOvYxlKUURtZJzX/ebv8OoLX8GJG45r7TceeGh8F1+9+Bt85qtfZPfoCLYcpEmTTJ4Fn8NSjzUGKRb4xk8u5vmPfQYFY7qYNppR"
    "jG0gNDVUA1WMGMoNS+C1dY51oYRxzaz4sg+dxsYmVdbFpLoaqq2OakcNcOlSRh+Z0p1BNQCxqeyB0N4uNcKr4kTx1FG/ny33XUOy"
    "8wFiP0Q5qnDymvUoEQlFjIbtqpEGoBZnIbapsXGYCNaD2nTOxct8fDksWKE2sZu7fv59imNbGR4HDcqsPuooXBzjxeJRTLOWIFAu"
    "lsF7anED0ToWJfCKdQniPOIkmwNJg95DKKZPN55U2aYlL54nhTMFEEuMD3RgOLTZbimLoofVnF1YM7SMd//dm/n1s54JQM1VaWRL"
    "vqhw0vIjeONvvI6j1qzj79/7NhJNGYsLvSzGGBou5oGtm9vMigMus9gOuZ0B4zyDEvL+f3obzzv3qSQ4TBJTbwpWeM8Zx57Me//h"
    "rRT/89185QffIiyEnTogc9oJm1o30sP4lEbC3/7hn/IXL311St5Jai1BBidw+tpjeNcf/z2lqMgHv/AptBJ2Mj/nfw1Cy57REXbs"
    "3EnXIKEsrSXCGEPdJxy7fD3/9Lq/4vf+6S9IEocEMm8rioUkgc6ndgLFMGBseITzTjqND7/pHaxduZrY1QhtIWXzYLDyaJuElkXW"
    "+NNFE9nRg1A/TIPhgJH6GLffezfeGFq6ojLPcCXzywvDiLINePtfv5Hff9KLUDwTyUTWlTNYG3D66o288Tf/lCeddS5/+sa/YU+9"
    "DiWTJRvTTw3LTIRIYxlNqlSJKUnY6jyaDisVncJMPbbZmjyPcoFod8LgTbqNJEKabE33sTqE/03WozAieJQbbv8FYbmQCm6pzps5"
    "kM6ip2bxum+Cv/nD1/D6l782LWa5mDiVHCPBs6Gygr956R9x6hHH8Y/v+Rd2NsaRgm01loy2u5mzD20cYCgPlbj9rjuJk4RyENKc"
    "pPe0Z+rTe1G6njIDhG5hSuPd95B0ELm0j7ZKhysNfSwkOcRVRlNLg7YamWa7ddOzWLMhdfVZld8IaqRVKVfVOZtyippJR+q1VwAN"
    "O2gxIY4iSkjTCNbYEmJKNGIBDVCfzvakXiQegwcjeGtRG6Fawqqh6GOKiSVKLIG3GA1ATXYDyZyul++w4fDqkEBpuCoTSR0JQ4gK"
    "CA5jFG+EamiIrSDq0biBjYWiRoSSLjgqAc5kSavJxnJbalk9w+d9zXAX3xS1SxVQOh9PxWUzSjIvHfrDy7JC2iS+dpQrWZ0qUyxT"
    "FSzto1P1sVMJsEmSaBqMzxQs+OlMcQ7Zkn1vENTvM/aqbpoOumi6SY3sH+H3n/dyfv2sZ9JIGiQaE9mIoi1QtAUKQYTTBOcdr3zW"
    "y3jSk55Eo95IB++9LMBUOlXpTMSxvT6WBUqu5/TbTNHMdnXYU/m0NCtVda2j+5P7SSIMLUXS7L6wxjC6ez+/99JX8KJzn4p3MXVf"
    "wwSW0FgCYyiGBeKkwbKozF++7Hc5qrgsNbDJhoHTuWDbJRrWPNTYjiNd8yVT/QpQoiQ1ia+NjPPsJzyNP/6VVyHqSVyNMAixYYSN"
    "AsIwoO7Totefvvx3Oeu0k4nFY22wMFPvbKh9PKkzWq92sbT7Kvvrobn6aPa8ByZgNKnxgnOfwutf9WrG9u7De493Sc8+26FaOaM0"
    "az+FUqY1bg6jKBXG8I7GyDjnHnU8//Wmd3P8hmNIXB1rw9Zdauazyi9p5x0/i/XKTFE8NpOPrkW6kz6qs15BO6mQctAIJYLzSrVR"
    "x2f+mYEKkTPZe5n7+bEmYGx0glc96yX83pNeROJinE8oBRGlqEAhCgks1LVOw9V47lkX8I+/91oYHk0TEw9OBafSva769tH5p/tc"
    "GjypgE1cjRmpjrSfL5FsRh1CaHUH8W0WrNF0PfcqrWMyDVumjr7VpGb3Kq29wwIhBsWikh39Hh3pPK1CkO01MY6d+/cQSxoLG5My"
    "7qTnBulcWyavM9lr2giDpToyxvMe/1Te8PLXgGvgfUJgLaENsDYgshHGO8Zrw/zKk57Na3/1t9Bqgo89LvEdS1fP7/K9hwd1mVyM"
    "Q/E0khgURoeHoSmO0+O+KBkt0wK24//FIiRBuocZSXfmtrXd5M8uvudQj2iCeN8W2sVke2iQdQVTNf6u/dpK65g+Dlu4yvoBsZ1o"
    "BbXNtPAgm0S3f53Pfr+gpD58SB0jNaxR1AbAAGc87jlsfOxzOfUZL2PjWU/GE2DwhL6BaFrBVGwqO6FpGzeVzE0P0ezzzkWLvuPN"
    "eqPglOLAGk592os48rzncfazX8HqE8+lmqR0AqMeUUesQqJZLU1jRFPKZZrECmpMS7DBm+zcT9pB5ZARTGkdeR9wWqqnqjyqe6ja"
    "84UsUEfBaDrAntQbnHrSKbzswhfifExgIBBDb5hlJa1Hhgq//ZJXptQRWRzTWO89+8fH04/nss3tQLDJpLtbLCK4esyJxxzDb7zw"
    "ZaDpRh+ZMJ1jUMWKwWAIAkviahy/fiMX/tIvs3//fmxgF9zsNSIUwwJFE/D7v/qbVCRC1RPZYtcVSJOdkLqLWV9ZwYuf+QJcI5lj"
    "+a3/fWWMwTvHWHW8q0G4lLiLndOzRWNxSZ3/71d/j1/+pV8i8TFBGBy0LqFXZaJeo1wqo7WY804/k8++48OctuE4Yl/PRgXaoZjM"
    "w7z5MFOSOWQYV6IHl8g6EdcZHx8nCAN8VhxOqRdzf99WDHGtxsa16/j1F/1a1nVRAhNkEalp/R2KITRC4hu88vm/xi895WmMjoxi"
    "A4v0IaA0/006umz9Ojpoplw8McH4+DhkCVir+9Z5P2uf+3wBpvTCZNZFl9H9FPX2qesqgneeXbt2ZR1/N29zedXU7zBRR6VU4c/+"
    "6HXgHN7FhMZOUkUIjWWwUMFpzCte+mucdvxJ+DhuFTjn/jaaqqke5z2NOGE8mehghEy2PZM+3WAvi1fInvT7OoupzT8ih7QbmJl9"
    "Dcy1zqqZ5Id1gBc2UZAYcC1CvBKk9g+mgWGCUBoYsahU2HDaBRz/lF/lyMf9Mnbl0XgirHdYV82CvgjRAEhoaQIv5O0Zk3ptAd5l"
    "1QtjqZpBBo59Isee/3KOP/9XKG84BWNK4B2WBCsQmAgjYcfinWSfVefcncyxVGB4tBNq5QC8nlHQhuOMo47jpFXHEPs4VQeeogot"
    "WRf+9KOO48SNx+JcuvkvdKZWVRkbG5+tZsLi3VXGkDQaPOOJF3DU6vUkro6oTzvPgBibWeX4lpCPtQHPeuYvs2bNWuJGo01xnfdF"
    "ECbGJ3jq457AGcecgCPpCcbaCaEgBJIKAD3rKU/n5KOPp1GrLzgpFxFwnomJiW7lgyWK0AR4n7CsUOGVv/Ybqd8WclAkyzULiH3i"
    "GNm1lyee8Rg++m/v5bj1R9JIqgQmOOQHTg6K8uoCY4iltt5OhVq9xtjoGEEQdLs4zPE9NFkyvhFzwRmP5bwjT8ZrgjW2Twc1XbUs"
    "BtWYYqHMLz/tWdhsBtAYkx22/bV0HMZkTLiOfbnjeooItVqN6tjYnAQye9+lLtJYwIKupiq1ei3T/5h/IaN5rpJGwtlnn8Opx5yK"
    "GIiiYs8nNT0zrYY1pdU875efg3GKzWwZvEmP+dnSebzGjI2OpP8Su9aSbw4RaUOZQnJqSRnTp32r9E/zv5sqSZOVcTIDZLUHgKaY"
    "6iQJCUZTQXmvlnXrjkQ8WHW46jAmqaNBxLgWGJZBhpMiE4lBjGVs3w4kGadYCBgaWkYxKuO1joifhngxiwdFPUEUsWz1GsQIDR+T"
    "xHVcowYS0GCQMVnFiCtR9+B9nWR0H0l1DHWeocoqVq8+AucyI3npTAinOhe+g0KSfa2m57wvLk10fp2LaWhaeQsxKxtOdd3M1HSv"
    "pZDuqZmd2bSRtj9SZ4Dbj0o1RdDVTAbxUDIR5510NgWF0BRgUm9w8jleXRrgqNXrmajWF35bZlT68Yk0IQzCMEsyp5+TFFLhBTPN"
    "MZWIS9uQWWhM1Dh5/YkskxLqwRIQOklV57oCHsFKiAInnXAyq1atpV6LERV0jmVTUTDepD9rhdGRcc468RQ2VlZlisOmw6hcm8MH"
    "6fkxBu9jHrP2eDYsX03cWHhCqCgEAfW4ngV0ZnL5/BD3nmimzR5H3ceEUYVrN/2Cj3/m0+koBabt7djZ5phTYjI1SdaIwauSJAma"
    "JLjhCV514Uv59Fs/wAkD61DviYJiVoc3M7c6Oycb5kJ+Wkr7Red6vqAksfOc6rwpZKI9iYkeYDsloFqrsX//foIgSDtwGR3PqEH8"
    "5GPK9URT6nnJWE7esDEVVsnmwHxzdCJL4lKqn23Fn6rKkas2sKwyRNLwqSm8m8w+9F7wPhsEbIoBdl239HcYCWjUG4w1WR9eu+5J"
    "05emmb07kQ7KoszyZu9oJ2ozU2rHo81Rrn5/ZgrKvPfs278fY9PnO/09M8SKHfuvaY5xIVgb0mgknHPWOdn63jHK0uc8gm3NC558"
    "7PE0xqoUwwJiBGfTcbNuRuD0xYLWnoikrJzh4YyV47LhTmnZfM2UfLUigpn238m7Nm1F9M5r6Lto3tITD8ucWgMHL54PFpc2YRa8"
    "ek/dePSZUpNPh1mdsn71kWx2EQZhbPduXGOMpFRitFYjCEICgpSaiaE2sh9t1PASMDgwRKE0yIQmICHiA1STnvhAO4xQpcNos2dI"
    "VNKq/IrBCuVyiaQeMzK2h/roboqlMpgyXpXQ1QhVKFBneGQnBavEsRIREASlzItLUUmQzEul1xVG+iWHfeWRUlrtI1aC0BmGnR+N"
    "5EjpR+gQHu2ZcfMpk146/Wyjl477X3xCwVpOP+74TKVuqiFKbfGGVD0riwNsWLOOOIkXtevSZcA7zaUWFq5yJtmmWCxVGBostYJ6"
    "aeqjK2iXbXWmlOccpbBCoVjsoiDOld7U3DDFGIyBQVtKf5PzqNGuqrJ2sR8U8YKxMBgWe6r0Mi8usWacrvEsgDOZwEVT7XWRzB8P"
    "cEKYTsnECtZEfO3aS/iX972L+/duY/nqVcRxA5e4/hrwiyA45fGUSmVq9RqBh3/9y7/jz1/yuxSM4H2CGEs8XUAzjVKHzLRfLFXb"
    "CemQK5RDIz/tyqkPwnYjCN7K5FtwDtloK3lVJTIBJx11DAiZCN8UN5pqpuyYFkmGllWoRCVq4yNpQU6lw1JIkK7oXFqtTJ2GfTH7"
    "YEcXTzCub9ygC6L1O+dSHQOdJQNNJj+QqVCQx6tn4zHHEIig3qXFt5m61ALrB9dQKZfwzqe6I2RWarMQz9c+W7p6peHi9D+joGUN"
    "Igtc56daSqd+j0u727HICaE/gEGutnzYBMU7gykOEFaWw/g41ZFh9j58B6vOWE4jEiwNjI8JxWKSBtV92xFR6olhzcAapLIMF2ch"
    "ozqSLIjwPklzfjWZbHFzMZXUHF4NifOph7JP/a2ciykPrcNU1qdqfiP7cKO7qKxZC7FSU4PRhILESLKXbQ/eAtQorlzB+hPPoh4b"
    "opLNhmLTINWpEGfVeoMhUSVRbT1wqmmFS136Pj0ea8lUo9oG1Tnl9FCZL9FDPwo9pJyQdc7fq9n6UA4jDJCox8ywQSXOEQQh61at"
    "yTa0xQimDU7bJuneHoTaXqrRzkCxxNDAQK9P0JSnLXEJg7bAQKHUtXzrfHkcXjHWMlgamPKW0G5NttaM34riQOZWxgILJmkboFqt"
    "ph9J5JBSZWZW+nkep5BIwCe/9yXe/tH3URNPZdkgjbhOvV7HWjuDrAgL8pAc27OXYzZs5F/e8A+8+IynE/oYrxCYkDhTkDRzYIzo"
    "3Lg3S0w9zB+SwaDKwX1H6cCMb90bOo/1vJm8elWKNuC4o45uibxMKc6TDds1tSYq5RIDxTL7xkawpEKIhraqpRjbjpPUIxJknn+d"
    "Q4YmNZRXaQmeTJ0NLOKe3mUaqZPbS/O5oq3Go7btmWb9fnUKcpyC8xy77Egyw7GZ54ez/XXlshUctf4I7t29DTtQxM+hjqJTlJfq"
    "caOZvR/wKEQWQzvv8EwIO2hszclQ1TmNKXYylIxOnWhKFmEJSiyeyvIhNjzmdO6+ehOajHPnVd/hiWvXM7DmGEITpBUhX2fzNT9i"
    "54O/oGCKUNrI+tOfTEIRjyUSh5gGhWIpm4/0FGyAUKQysCxNAjP11HK5QnlgGeONMQRDZALq1QmMcwTLjmf1ic9i+3Vfx4zt5eHr"
    "L+XUVSsprj6GxBui4jqktonNV1/MjoduolRK2KueU094IhqtInJK3SlelUqpRBJAXUt4H1EMlPFQqMYNClZAHaVSRFAoEpnUv8ub"
    "BuMTYzjnCcOoZ2xmcbfgzmvk+/37vJUsD5dQwc9iiXGtr/0saaAyh8l0w9Te1YtLDZU+VCfpeBd+jsz5mcbjJxv7qqQFESTd6Mul"
    "Ukfld3bLealYgQWKqnQLcaRT1z5bFv0cCB+d6+F0+anoZNqWiFCMSu0+U48vU+c5FEk/chEYooCZK6esgxLXGcSJDYiK5WbLsMVW"
    "0ElTtNq1cKxZuSKdEVqU5K1zHlRndRs8UqtPd6KkeE3wpDZL//6lD/Ifn/gI5aEBAjHEcQMVmSIZnL3h9VSfuNVZTzy//IQL+JfX"
    "voFzjjyZuqvhM4qqx/cSkFtdRTq0RjvZnq6HZCXTNVhkKRbCdAolUHPQc1NPlxVd69k8kHFo83UbKC67rbRDGzuNR5o+bJ1rnenD"
    "blIaRrLPYihUBrLXCqZV1DYmtegUDCZIYyDj0/tNPdggoNFIaMQx1hqwqSJk3IhBXJosepctW0Kj4RArUEs49ZSzOeaIY0jUpfmG"
    "+A4/4SlSFWkyI3wHBXw6PmRnEtisypmpi8s6y729k4mqypSSf2rav3uStFX/Txk5KDuZc4oViSUKIqwIkRdimexkbrSbZaOdQu3N"
    "2VHtePJUO7wHO+IOmduy4mXmiQIv86hZ93lRP+2+c/B3pGCx1RPR6XJsmXtGLm0JXhFFJTWzxCtxUGDNmU/nvvvuxoxsIh69g6u/"
    "8V5Oe9KFFKISE8N7qe3ZygO3X09Ba0y4kPUnPIbBNUdT82AkVWoraJU7r/wmjfFdFIshNGI8lmR4GEMdCQyRjHDL9z9FUB7AS4LI"
    "IJTXceQp5+JLQ4gpsPHkx7HzF5dikh3s33oDt/1gD0c+5hnY0iq2TAxT3X43226/knKhSFUtx53+NAZWrKOmAj7BGqVYH+aBKy5n"
    "YnQrPgpoSEDg6uju+xk0Y6g4XGMft/7oK4SltRgX4FQxy9dwzJmPJyitIMFgs5lLJWxV5A92SiQ5Y3TyIi6H6wDl/BavqS0ZtWNj"
    "lGnWE215NAmK+g7evs5G1vlA3f/a2qiMLJwSOvuh8A5FaEkDntSHTKfsHiiTjaPnSpXRliizoCKtpHaqDoXp5mMtviJiMwDqs/od"
    "CuOD2ufrZlCjWMbF8b4vfIT3f/5jRCsHkUJEMjHRVqw9QJ+gaWLunOcZT38mZx15MrVkgiAI+5Kvp53j7FJg9KmRtNjJLGCZ+mmU"
    "JbXOd6xX2k96Ug6acU9nEqjSU2TSA3wWjLRHVjozf53Net5eS7xIxgTVWdu4GmNwPubktcdw8oZjuO/uu5ByGVVNO1giFI2haAMq"
    "xQEqlTLOKeVyhcHKAGVgsFyhMjAAKlQGKlTKFZ7z5F/miFXrcJpgxcwgja3T0CV1Hkav3YN1MhWFY6qMv6cj2Kl+OffFVlt5Y0sN"
    "tivqM7MS8eq8R5szozOJykjPGIYo3f4H0mGPt0jP2twpo3OX2eDwpYz2W/QWmBB2GF90VZkEGg0YXHkKJz35xdx86ecx8WZ0/z08"
    "+NN9+IZB4gbiYkomZMRHrD/1cZzyhGcwNt7AhXWkEGT08Zjtt13G6LY7CSNLoIqLPWFYpFAo4UUJknF23PET1McY4zAsp1o5kfXH"
    "nsrA2qMZGR5hqLKM057yfG667CKKMsz4nju54/sPYovLUCaoje/D2pAaA6w54TxOPvcF6TnxDdSEFI0QNkbZevOPGN99N7ao1A04"
    "VSpYBmyUdit1nD33XoeLFaOeRiKw4jhOPO10CFYTJyk1IPCeRA4Re4E8IeRw4JgfCGN69b7PWdEpVmTtu6wqhxZlq5dAf7BYIlNN"
    "Tc4UQDap6LIwomb7OsxAvZVp6ERLwSTgQNGRYoW6gXd+9oN84HOfIBiIqItnvDpOYE2W2B/gTyDgRfncf3+JC854LGcdcTzeu0zh"
    "cfbCPq17SRUrNn3d2EHWaTws94tJl+aRG4hUeWT15KQfUVznGh+aHve42bFjKibi/X/7Nv7wN34z7agDlXKFMCoS2ZCKKUMgGGux"
    "mnbcg8AwIJbQWkxgsCbVZ9ZMg7ShnkBsx4gCPb6wfT6TLmb8oPOXkpXFKrZ03+AiKU2YSUnhzAyaXtscM6/tu71bqdeuK5PjACaE"
    "QlOpbmb6UC+RZPGql5nXUbMdHAQ0TMCRp51PpCH33XAJE3vvZu+e7ZRdqqLXMCXMyqPYeOYFHP/YZzKeFHEaYoMoNapH8BpRXn0U"
    "NgRrhYIRXCMhMFFaWdLU2HnVUBEviopDxw3FwdUYG9Co14nCkMRFlE98GqcNLGfLjf9HddNtJLURfKOKK4bUNCSM1nL8mU/lpCc/"
    "n4YO4OoeDbKb2RoIQ1auPYqoZJGCJzaeBEGkTFLzFFyVgvE4MZlpfUjgLYMrjmzVSsSYrDsij1ivyByWflMsQMi3w0x93jSiZoXV"
    "TJFmmJk3gwMWn7R6TfMQAJE+BitmCsqKn4HCaruN7ZeqQMU8TExUQWx/O4KpA/D0BIVBkJrpLiCKtM08UEDEtdbsma0s2sbLh5TX"
    "0kEInB1kIafHqQUT8L6vfpBPfPnzRAMlTCmg3kjS7/ezs8/oovTLzM+s6VHDdKqExQJ3PnAfb/6Pd/C5t3+E5RJlNNBedUsz5TnW"
    "pn20KNt2bgMHRx9xFACJi7HWtjqSh/bVmutVNfOIfxZHQVo6ClHGdyuM6iO4/qXqlJnCcAdN1HT48nR1MZvrWlNxtKN7PVMRLKU1"
    "Jxy1bCVHnfXUBakVK4rzKRk6Mk0dT5mklmt7+YQmXZBTA/N0pllVZ7c99qrTNhf35r/3Y77IDI/QIl789Dqk2hY2sC3tirYHtZta"
    "Kkub3BltdSld9m/az3tR5uaNqF1ykAezOKwHxTh+CXUIH4GFVyBupPMWq49/PKuPOImdW++hUd1LJCn1pioFyquOZPXG45hwAeM+"
    "ohiGGEnSGUNVfFjh7F/6LXxjGPEJVj0u8VhTIDEhdTxRaCjUE1QSnBVCijS0RLhsBc7XMKpgA7BFjjjxSaxfcwy7H7idpD6BtxbC"
    "kERChpavZcXao4mJQAN8U5JdHeM1hw2Xc9wFL6GqCdiU6uXwiAnBC6EPCMWR+DoYS90GJFgGogLh8nWMO4+RTIkV21LcO5gRcYvd"
    "kGeDh5HD1IGhNklL9KOZ0eRXdKEefJ3Jn8zGoqGnrdBkQvUVhOms6qpONlLPAqDWe5hDUUpEHnXcgWY93XuPNSFfvPgiPvSp/8IU"
    "CiRxHRMIAYL1aWDs7MEJ7J13RANlLrnycv7jMx/iX/7gDSRxgyAsdAV8U44FKJlJgGXryF5e+5a/ZWxigguf/Vx+5yW/wcbBFenn"
    "9wkiqY+vLlXmhLBobnOL/b46E6mZ5PwPJbHW2TbXupLBSVoUcQ9h3EzTX+q3HqUnLjSTC5Z+FlFV2w7o4G7TMov9oXnMZ1y7eX1s"
    "tl6XwgIiQmjDGQs4NntzpUIJY6QtgugX5xzl/KtHa0KomemzU2I8MZaociTrzjqJ2tgIEgo+sJSwOOcZSyZIGg2CsJL6nTSrVQix"
    "BNjlx2I0neMTpxjvMVJAJRVbkACCegORmIZA3VkCE5AkMUKczTeCGKU67iiUNrLmnBOIG3V8GCCBpV6rY0zI7vERSqHJij5p1dUY"
    "pVgsM1ETzJqTsUGYeoUpROrAauafU0kVs7SGiCcyIRahURtnzAUtjrkiqAQ9VhkHZ1Xy0r+IlSNHjoMZEOjcn/qWWMLCpOdlPlMS"
    "8mhbMdKKcsMnFE2BK269lje+69+IC4ZKIaIQCLW4TmgsRmVxZyxn6jKpYoKAVUcewWcu+ionHXksv3vhrxMndUxg2myUabdowWH4"
    "8Fc/zaU3X0NpcJDrP/tRvv7ji/mdF/4qv3XhS1ldqqDeEScxNghahiRLj10ii8TxXPzEUlkaieAiSS13fOhetoQsBtNy1mKRByoP"
    "1BlukRkT1Tmttf1bsk4VNMYElqvvv4Ujl68l9nWMaa/86Vvsbol6r4Qm4Or7b2bf6AhhFOH94hWCF3vdmEtn3XfIBzFll/TQTlyD"
    "2WzsbWaua7XRdZIJtZ9iVsbMieIyqe2qkylk2lQOajHC0t9R93XqY/U0CWqAJjGqghXBGJMZ6TbSREw7quNeiOsJoMQtPVML6lCp"
    "YgV8Q6lpmmj5bMbCuRgxghCm5yQrjZoowHkPExPpvydJJncM3iREhSj9lAoqHozgVdC4lpp0ikWcawtRCJA0aRRVXNJWkhMXp6pt"
    "NkCzO7eLeXIAgqxOaoeq4n16YCR1+xKZWUhr2sdkKdGEZqI5+SlOgG0pjXZTtvyUsuHaEliSGS1Nm2ImB7ah2FlybiqO+l6ZjB7t"
    "u9lswTKN/paZxc8aZqXkIQdurNuItJg60lQxl+Yq2e6upcp22jJxxncbGM+GhNKaVcxU5Lxq12ylZqqP3c+XtkhR6dtxqCaoT2ny"
    "Ktqi9vTuCf3ULFOz9ObnbCeETTpk77XTlmpu51riusU55uw/mL1jTbmrbR/G2UVOB3710R5fWY/3CeqVB4e381fvfxtjBShUioy7"
    "WroLBQGedLZQWqqtk4UNpqSJTqKfNWmifkqVb806CapKA0ejAO/8zMc4+4yzOXfjqdR8I01SpyCKghL7hEAsN2+5i/+++FtU1q4C"
    "YwhEuXPng/zzR97N/132ff7oFb/Dc85/OkMmwicNvFGsCTvuM78E6KO+j6H8bN5zR/uoKxmUSaYN81G0N9rjc/qISOjOfz3voot2"
    "mIb3F05pipmYabYYnSMtWaZcL5pquV0dSKVHUEW6O56Svs/W8zvF6m6m7GAKvQy5fndil7WL77zXpLU/qPcZdVemUSeW/mrS2S/w"
    "6rHlAm/+4Lt5i393ypLrXUGnWH9UgNCiCKZL3MZPbZWiMyiUiOm4wzqlVfszbZsWJOn50JZgl+lQj/XTFVMk1U/2YnDNDb51xXqG"
    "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"
    "+d39MneHmPbnqIr3gZ3bijC5b4zRZJDLL3k4L3nOCzl32/EYIPPw5295Xd5znycEdG5nRzqerwBZWkecY/fePbz8TX/JB/7yHzl6"
    "eEOB+n+15B8NNipTS2tcetoDec8//DN/8U9/x/s++zHKG9cSlUtoLtrtvGvrL5McnqtdbKH02JtdLZSGgEyMCWQv6knimGyyCrWU"
    "q654Eq/67ZdxbDxK5rIQBC2zPTXG4LMaW9ds4d2veTNveO/b+cf/fQ+TxjM0MkytVstZ+LVrT3HDP+yuLdhqpu/0a6TQttn4XWss"
    "mfc4VRIb4WsZ6d4JHvPwR/KqF72MB2w6CuczrDVLmoemnrQxqCjHrdvKW/7iDfzun/8h3/7hdxkYHCQeKJNmGVjBOR+qj8Y29Q6X"
    "U0pIZjHVmSjTvsoJm47j39/yr/zN/3sj//vlz6DlmEq5QjWrB2E9CUGM8ctpfzp+LrZJNCVWSD1Mj41zzsmn8bZXvI6T12+j5uqU"
    "TLQo3UDfzf8RYSQq8RcveCmlUol/es87SPGUhwdJczSTkZyBVP2M5JaZ43uKSkFKaGWPaC4FL22jcdcAU8QH0IS3IQg0kBnF+FwE"
    "1ynOT5BYz+3f/Cy//N7XqbkJklIWAkKfEqUGcbM7Wb4p2Bv+7oxgjCFTRZ1n+0lnc+x5V1DadBIqJdIch25weI3oVPML/xaqgcbD"
    "WcecxDFHbOP26d1EURz0j9B2B8QoRix333sP09VpRodKodRchIAWWZSiBEPEXXfdjU8Vk9hcjLW7KRswEWefcjrrB0fJJuqUjG3u"
    "4vZAuQHbzYAEFYsVgDrp/Tdz+w8+w+03/pQszbBWcGk9d7ZNMwg0+T3LbMKIOJwYVAZINcHGw5z8gAdz5AWXggyS2HVUnZCJouIC"
    "hKjTh5ce7BGdvkG/qjhj/cRJCeccx1TW8bY//htO3X4SH/jkR7j1njswkRCVIlSD7lVjrepCjW7zcQf8SGOPiQaiG0FwLsOrY3py"
    "glO2Hs0zr3oCv/esF1IiYsrXqdgkPD6/8MKbKSRdjY2Ibdh7UVDvniUAyCEU2r6gmrpd0iWO62Th6XV/2o2NzxfWsOQMpr3cUSnA"
    "xlqaSJpPkuYo2p6xrg+QSz+foGsGZMX0JOVp780oHmENCQ5p9geGS2YPwnr9vACDKJIENQAx3endG3PpOwj8pTCfc6xtbX9Hj+SI"
    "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"
    "EwwxYqawvo53YGlIRDQWtJ+DSj7feE5Qorw3Ke8Ps566gouG0fJakNAj5DQP6hu4QZ0PGXM/IFwSqCGHe5koYjpLMcB6G7P+qFO5"
    "8KhT4eLHoniqWZ1p56ilGfV6jSk/TWJLVGzCYBRRjhPiOMYUHX2nZK4eXK0oxhmhnmWUItulFboL2YDMZJyVeapzp86xZWQ9R41u"
    "WNIsubwS2l6VmsfvaXC6rQgnbNq2LLxugZzAtGXftU3SxiBiybIMYyKOXbt1eQ487wMjpE3mkMhpzJlibYCZDZqEU444esn3kNVr"
    "mMhijGWu3rUmgNCEezVpxkk9n8FsLFXtoESvGZnL8s/3M9bwym1D6zJjjeQggncpfrrGcKXE8OajOWnz0cCFTKFU80pRljrSzFFz"
    "Ve7ddQ9pljIyOsJQZYg4TijFMUM2YjAuU7KlmUgRlwX4kzGIjVEb5yTpfpZJa9G0u6xOZAzHrN289FnO8XEuc5jIHlSBlv1TLTNE"
    "NiYjw6UpKAzFCececxrnHnM6ANOuRk2gltappylZmpF4ITXKQFSiHCdEcYS3niFaz9O7OplKgEKKYOMYcmmPLkDCg0qm1khO1bJp"
    "YonZZEts2nocbD2u+boaKdUso56m1NJqiJh8sB1xkmCNQazBWkM5KlPKedkFpZZWmcRRjkohod5BTiTaqc2gXXCJy281Gt/dGNOE"
    "eqt6UlcnthGbzWCD+YVNpeFe3dfhW6rP2xqkI4G2AE+7s6chvz9rI7xCmlWxEnHKxmNg43Y4/Vz8w2FfVsO50B86ndYDhNS5MM82"
    "+MaxjbGRwRhYGw9gC/Ob1mtkOcNq5usMlIdWygZtQzRVfS0naQSjEYPWMlwabb5m89DaWU8752tEeZJr/rU/XXkBYcghdVcYb6HO"
    "BVWDwzFy1HEcfcYDufZrNxENWmq1aSLSVtUrZ+NbqKiJYIlMjDExe6cyNp90HtvPOp+p2nioUFqDims2XBen0Ut7X6AQMvprBgb5"
    "zWc+h+99/3tkzmNii2oIoiTPVEblhDvuu4ev/+gaztl+1owkqVclTkrcvPsOrvnpT4gGKqQ+a9+yKkTGUh2b4llPfBoPPuOB1Ku1"
    "nHVR2gn3epKO0BRdnapOcuzpZ7HzlvPY+/MvsC4JTm1iWpkFp+AlahPh7kU+H56va/WF2pjMOSarGSdccB5rjz2Nusaom8KbEHaK"
    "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"
    "PrAvX3fLTbzlrf9IPFBm3NVCX7u2wx2bzmMOL/TeUYlLvPHPX8tQqVIIS8L7Rsbyg5//mHf9538EZIUYarUal1x4Mc9/xrPxBWSD"
    "94q1hg986H/5wle+gKry+Ec/nidf+SRc5vLqSCHYB97/4f/hc1/6IlE5IfNKeDshE2aQrxmEyAniPJWkxBv+5vWUOxACkqMN0waX"
    "u3N86yc/5BOf/j/uvW8naVonc3UiJ1RKCRs3bODRj34UFz/oYoyJ8eowYrse+GLgl9f/kre8/a0hvWMgiyIy71vVUhOQJts2bGTj"
    "2vWc9YAH8JALLiIWk2f0ZgZM1TTl5X/2x1TTGlEcs3fPXh5+6cN4xtOvIiGmVAjyIhvxqc9/mo9/4uNESUy1NsW2Ldt42f/3B4xU"
    "hmaFdzfa2b/0ra/zzne/m9E1I1gjVCenOPH4E/jDP/hDYhOh6mdCVYHMeWJr+MgnPsb7P/S/jK5bS4oLiAZRUpflyBuT2ygFr1hr"
    "W/clYD0M+IgXPPdXOf/c86jnVbXUexJj+OgXPs3//M8HGRgZCrYF8BKqsJlofq4JkQolb4gwTE1NcdYZZ/Ky3/v93J8OwaIWocOq"
    "RHll84bbbuKjH/0Y199wPdP1OsQWk1hq9Tojo6M8/GEP52EPeShbB9fmCWOZUfZpoEs+/cXP88EPfZBSpcTa4bX87ot+h6O3HdkG"
    "TzU5cuLenffy+je/gTTL8M5z5aOv5AmPv4J6mhI3kTZh7SZJhbf+y9u45sc/pFwq49STxoKT1toJwTVYNRhPOL/GJ3nqU57KEy9/"
    "NHXnkELFsh9iHJCA0MysFYpgoiQnEXGsG14LxxzDXXffRZYFx2DXrl14gbVr1uK8b+vtCRugcUD2H8SB4Wuax6sLOyqKIgyGnTt3"
    "snfv3qbljLAce9RxrB1aj6OOoiQ2XlpV8LBJ8YTFnmWOvfv2Mu2rZDZGjBAj1NM0ODRGWr0AApkY8J4hkzBZn2YwKbUdjiLSzII6"
    "47ljai+Zr2NTR93VC/PqF/WMFNhdn+auqT0kWcxU5ojjCE0zYiIsBkTwpkFCJNRrKeOTE0ypR3pS/UkT4vmjm6/j9f/8Fu7bvZtB"
    "m2AkHErTk9N478gqA3zzmqv5zne/w/Oe+Swe9bBHtjBM2gBFGogibt17L8OMIPUMNKzralbDxBHeOUpxgqvXQ6BH6FX0InjCc9CJ"
    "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"
    "0/xMtGO5ad6oJ2Nk+E0T5yBqRtADUomuHFkqv4Dbfrzu5DLLaePmxH3YltK9F5kTqCBM43xr22vcCC8FpKRCat0uaLiMdPYOSAjp"
    "qikYZ9P6RWedL6dyXYvazeUxLE5e5e2k+8ynKvz2fn9bNrqtC+VSQRmA2LWPDOVksilmXda3Cul9kYJqs8G5y1exYcVaYi2SxKhV"
    "mXPJfIEgaja5aNMFqVjCaQgf04peX0+ZrZu3UNCht5lorbVE4VIk3ZpcmGOgpzdN+qaPgijlu9FIH5Dpt4vqk0jCLyVBKxq1up9T"
    "yefoLxWoCotzMFDoYeHAQj72ox/jynO2YWyMlGImxUv4eRRrbdqJcXOS4LvluoWUSNmmdgohMIlMulYhsYmJo4hmFBG5KJ022rrx"
    "fJYuWsKhw4cYrkzw1MvPc/W2y1KXZ9mln/fW7Q0uUTJ0zvkgch6i5c550R5rLUFOvSnPxnzr0NYaCsUCF2262M/fCT+v3b6e0s91"
    "RjErBhaicvq0zg9a521bdryyEyEFfQP9iTemZHxigkPHj7Bp2cq3QeQl3pApV5k8e9sv3Mp37vghjUOHeOGFFzk0dISlq8pJh83T"
    "a+ebpArnyAcB5569iUW9AwRWpe7NXiwPnBTUmjUWLVxAMcidsDQkWsmQMSeg97VFjIT06sc28QJ1bhYLDsEMf2GpvMqJtZZcPkfP"
    "QJkgDJBxjNKKFatW8GMf+ihb11+IMzFCnaST5RxEPgZZ2DPAxedv5a5774LYcu76sxnsW+StFBKlcykUUshE9Vx2WFC0k+KJRpUX"
    "Xn7JP//Kcfmll3s2lA7SX+q919/InffcRRwZmkry9IvPcv3l1xJHETrQryOhE28yj1owf+sGrw0hpUzOmJM99zbVy9FKUSzk/Z9H"
    "tiP56zhnUgmnude5t4RwKb1XzOvyCKxz5HTAVdsuJmhpXyTBrqcb+xxBxYbF5QGKhWKqk5HhNCaEkpNRhqZXlE+mnCZm7UqdKAmU"
    "cwyUz7lI55Sifie+33W02VthXSvM6mjudzxI7csv3khiHZkg8EkSCi+bSaPe5MpLr+KzH/oxHDHiJI9l3CHwIU547d00t6NpqmFO"
    "nvJZJIQkjiIGFg7w81/8MjlOkU/XWoPOV4vzYQETW18ttw7T8rJzZ/i8qfMJbr1R4/y153Dxuk0oHDtf3c3TO1/G5CSNiSm+8unP"
    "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"
    "lb3pnRpjYkr5HjatPZuHnnyM8oJBdu3dw3N7XuLaLZdh4rilt4AxhrwOODh0iN/+b/+VUrnMWWtWc/OHb+aSi7afsoG2ex0kajft"
    "uWmJPvlqc0x/vpcfuem9/M4ffZUFA4O8snsn9z90Px97781+tkN2zytFxpBTAeeuP4fbH7gXKRWHjxzlwKsHWLN0BbGJENJTQI0x"
    "6EBzZOQYu/fuISzkiKsR560/l2K+SBw3vUjPjG9sWmS4NOZUVoKzbL3wQlYsXc6rh4/w4s5XOHBoP1JpoJZ2JhAzNwvXoVLsPdRs"
    "6g2IaM+4OGeSbpvBteZLxMxKr5SSZtxgxYLFLFm8hH2HDqCVZt/efVTrFYr5ItXaFLlcmK5roQQv73jZS6aHIUuWLGHdmrUz/Bj9"
    "+lCsXr6aOIoJ+3NMTE1RrVSRTtGM6wQ6SOZZfJf2yJEjmCjCBQKlJIuXLKZtdyJOup8a074ONn2WZz7XrU6h6FCyPx1bsui8px3z"
    "5eoMOiCstZ3ETqx1Xd/XYX3319pEIh8fzMr5/xauY5ZOI9i6dRt/+73v0KhFvPTiS9g8lPrK1CcqJ1WoTGeuWgq4r+XIFe0Jfwss"
    "XrSEDeecw55X91AoFHnxhReY+JEJyrkSkYkQUvpnQyissNx97z0oralUKixesJDzN26GlrhMEtrPmso5UK6bmrhx2Srec931/PX3"
    "vg1Ks/PVfdz1+P2875IbiF2EFmp2bYNO/+iO+S9nLMuWLksti0SnyFZC7xRC+O566xlpMQWE4PmXX+TQ4cP09/Zj6lN8/uYf44I1"
    "m2a9jIcnjrHzuecZGhsh0AEv7XyFZqNGGBZ8gjmPB8+9QdT41ny2c1490zrbpVzqmQkWa53330uu14w9U4CxTQZ7+lmxbCVHjx0l"
    "1Hle3rWTI8eOsG7xKs9WkDYRQ3IopXllzw7GxsdReU1/bz8bN2xGAaZDXai1MpYtWkqgvfhbtVJjfGIitSeSIugo1AmGhob82tN+"
    "RfX19iaqsRYnZ3aR3SxMBSNMh5flbOMmDiXU25bmS0YZfftSUt9t78/wFq3D5IwMHGAMuUIerTRhWESpHEoFXa9AKcLk5RKPNdzM"
    "pC59sG0rUXHkCgWUUoRBAaXC9udr1fXy3nizL5ZUyFyQ2L0Ieku9KKXQYYAK/PcMVUiocoQq5/9O644EqDMoSChoDq687HJWLl9J"
    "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"
)


def get_base_dir():
    """Retourne le dossier de l'exécutable / du script (pour trouver la BDD à côté)."""
    if getattr(sys, "frozen", False):
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))


_LOGOS = {"icon": LOGO_ICON_BASE64, "header": LOGO_HEADER_BASE64, "banner_light": LOGO_BANNER_LIGHT_BASE64}


def get_logo_bytes(kind="icon"):
    """Retourne les octets bruts (PNG) d'un logo intégré : 'icon', 'header' ou 'banner_light'."""
    return base64.b64decode(_LOGOS[kind])


def get_logo_pil_image(kind="icon", max_size=None):
    """Retourne une image PIL d'un logo (nécessite Pillow), réduite à `max_size` (largeur, hauteur) si demandé."""
    if not PIL_AVAILABLE:
        return None
    img = Image.open(io.BytesIO(get_logo_bytes(kind))).convert("RGBA")
    if max_size:
        img = img.copy()
        img.thumbnail(max_size, Image.LANCZOS)
    return img

DB_PATH = os.path.join(get_base_dir(), "parc.db")
PHOTOS_DIR = os.path.join(get_base_dir(), "photos")
BACKUP_DIR = os.path.join(get_base_dir(), "sauvegardes")
os.makedirs(PHOTOS_DIR, exist_ok=True)
CONFIG_PATH = os.path.join(get_base_dir(), "config.json")

# ---------------------------------------------------------------------------
# Gestion du mot de passe de démarrage
# ---------------------------------------------------------------------------

PBKDF2_ITERATIONS = 600_000          # valeur actuelle (recommandation OWASP pour PBKDF2-SHA256)
LEGACY_PBKDF2_ITERATIONS = 100_000   # valeur des versions 1.0 (config.json sans clé "iterations")


def _hash_password(password, salt, iterations=PBKDF2_ITERATIONS):
    return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, iterations).hex()

def config_is_corrupt():
    """True si config.json existe mais est illisible (évite de laisser recréer un mot de passe par erreur)."""
    if not os.path.exists(CONFIG_PATH):
        return False
    try:
        with open(CONFIG_PATH, "r", encoding="utf-8") as f:
            return not isinstance(json.load(f), dict)
    except (json.JSONDecodeError, OSError, UnicodeDecodeError):
        return True

def load_config():
    if os.path.exists(CONFIG_PATH):
        try:
            with open(CONFIG_PATH, "r", encoding="utf-8") as f:
                data = json.load(f)
                return data if isinstance(data, dict) else {}
        except (json.JSONDecodeError, OSError, UnicodeDecodeError):
            return {}
    return {}

def save_config(config):
    """Écriture atomique : un plantage en cours d'écriture ne corrompt pas config.json."""
    tmp_path = CONFIG_PATH + ".tmp"
    with open(tmp_path, "w", encoding="utf-8") as f:
        json.dump(config, f)
    os.replace(tmp_path, CONFIG_PATH)

def set_password(password):
    salt = secrets.token_bytes(16)
    config = load_config()
    config["salt"] = salt.hex()
    config["iterations"] = PBKDF2_ITERATIONS
    config["password_hash"] = _hash_password(password, salt, PBKDF2_ITERATIONS)
    save_config(config)

def verify_password(password):
    config = load_config()
    if "salt" not in config or "password_hash" not in config:
        return False
    try:
        salt = bytes.fromhex(config["salt"])
        iterations = int(config.get("iterations", LEGACY_PBKDF2_ITERATIONS))
    except (ValueError, TypeError):
        return False
    candidate = _hash_password(password, salt, iterations)
    # Lecture seule : la connexion ne modifie JAMAIS config.json. Ainsi un mot de passe créé avec la v1.0
    # reste valable dans les deux versions (retour arrière possible). Seuls un mot de passe créé ou changé
    # avec la v1.1 utilise le hash renforcé (600 000 itérations), que la v1.0 ne sait pas lire.
    return hmac.compare_digest(candidate, str(config["password_hash"]))

def has_password_configured():
    config = load_config()
    return "salt" in config and "password_hash" in config


STATUTS_MACHINE = ["En service", "En panne", "En réparation", "Hors service"]
TYPES_MACHINE = ["PC fixe", "PC portable", "Serveur", "Imprimante", "Écran", "Réseau", "Autre"]
TYPES_INTERVENTION = ["Panne", "Maintenance", "Installation", "Mise à jour", "Autre"]
STATUTS_INTERVENTION = ["En cours", "Résolu", "En attente de pièce"]
TYPES_CONTRAT = ["Maintenance préventive", "Support illimité", "Support à la carte", "Contrat de service", "Autre"]
# Maintenance préventive : fréquence d'une tâche planifiée -> (semaines, mois) à ajouter pour la prochaine échéance
FREQUENCES_TACHE = ["Toutes les semaines", "Tous les mois", "Tous les 3 mois", "Tous les 6 mois", "Tous les ans"]
_FREQUENCE_PAS = {"Toutes les semaines": (1, 0), "Tous les mois": (0, 1), "Tous les 3 mois": (0, 3),
                  "Tous les 6 mois": (0, 6), "Tous les ans": (0, 12)}
# Valeurs stockées en base : toujours en français ; seul leur affichage est traduit (voir canon() / tr()).
ENUM_VALUES.extend(dict.fromkeys(STATUTS_MACHINE + TYPES_MACHINE + TYPES_INTERVENTION +
                                 STATUTS_INTERVENTION + TYPES_CONTRAT + FREQUENCES_TACHE +
                                 ["Tous", "Toutes", "Aucune", "Toutes les machines du client"]))


def _choice_label(value):
    """Texte affiché pour une valeur de liste : les valeurs fixes (types, statuts) et les messages entre
    parenthèses sont traduits ; les noms saisis par l'utilisateur (clients, machines) ne le sont jamais."""
    return tr(value) if (value in ENUM_VALUES or value.startswith("(")) else value

# ---------------------------------------------------------------------------
# Palette de couleurs / thème visuel
# ---------------------------------------------------------------------------

COLORS = {
    "bg": "#f4f7f4",
    "bg_dark": "#114f31",       # vert exact du logo : le bandeau d'en-tête se fond avec l'image
    "primary": "#1f7a4d",
    "primary_dark": "#0d3f27",
    "accent": "#c8873f",        # orange du « 0101 » du logo
    "success": "#16a34a",
    "warning": "#d97706",
    "danger": "#dc2626",
    "text": "#1f2937",
    "text_muted": "#6b7280",
    "border": "#d1d5db",
    "card_bg": "#ffffff",
    "row_alt": "#edf3ee",
}

# ---------------------------------------------------------------------------
# Utilitaires (dates, noms de fichiers, droits administrateur)
# ---------------------------------------------------------------------------

IS_WINDOWS = platform.system() == "Windows"


def normalize_date(text):
    """Valide une date saisie. Retourne (ok, valeur). Vide = ok.
    Accepte AAAA-MM-JJ, JJ/MM/AAAA, JJ-MM-AAAA, JJ.MM.AAAA ; la valeur retournée est au format ISO AAAA-MM-JJ."""
    value = (text or "").strip()
    if not value:
        return True, ""
    for fmt in ("%Y-%m-%d", "%d/%m/%Y", "%d-%m-%Y", "%d.%m.%Y"):
        try:
            return True, datetime.strptime(value, fmt).date().isoformat()
        except ValueError:
            continue
    return False, value


def local_date(iso_text):
    """AAAA-MM-JJ -> date au format de la langue courante (pour les PDF). Valeur inchangée si non convertible."""
    try:
        return datetime.strptime(iso_text, "%Y-%m-%d").strftime(DATE_FORMATS.get(CURRENT_LANG, "%d/%m/%Y"))
    except (ValueError, TypeError):
        return iso_text or "-"


def display_date(iso_text):
    """Comme local_date, mais une date absente reste vide (tableaux et formulaires).
    La base garde toujours le format ISO AAAA-MM-JJ ; seul l'affichage change."""
    return local_date(iso_text) if iso_text else ""


def normalize_time(text):
    """Valide une heure saisie. Retourne (ok, valeur) ; vide = ok.
    Accepte 9:15, 09:15, 9h15, 9h, 9.15 ; la valeur retournée est au format HH:MM."""
    value = (text or "").strip().lower().replace(" ", "")
    if not value:
        return True, ""
    m = re.fullmatch(r"(\d{1,2})(?:[:h.](\d{2})?)?", value)
    if not m:
        return False, text.strip()
    hours, minutes = int(m.group(1)), int(m.group(2) or 0)
    if hours > 23 or minutes > 59:
        return False, text.strip()
    return True, f"{hours:02d}:{minutes:02d}"


def minutes_between(start, end):
    """Durée en minutes entre deux heures HH:MM ; None si l'une manque ou si la fin précède le début."""
    try:
        h1, m1 = map(int, start.split(":"))
        h2, m2 = map(int, end.split(":"))
    except (AttributeError, ValueError):
        return None
    total = (h2 * 60 + m2) - (h1 * 60 + m1)
    return total if total >= 0 else None


def format_duration(minutes):
    """90 -> « 1 h 30 » ; None -> « »."""
    if minutes is None:
        return ""
    return f"{minutes // 60} h {minutes % 60:02d}"


def intervention_duration(row):
    """Durée affichable d'une intervention (ligne de la base), ou « » sans horaires complets."""
    keys = row.keys() if hasattr(row, "keys") else row
    if "heure_debut" not in keys:
        return ""
    return format_duration(minutes_between(row["heure_debut"] or "", row["heure_fin"] or ""))


def add_months(day, months):
    """Ajoute des mois à une date ; le 31 janvier + 1 mois donne le 28 (ou 29) février."""
    month_index = day.month - 1 + months
    year, month = day.year + month_index // 12, month_index % 12 + 1
    for last_day in (31, 30, 29, 28):
        try:
            return date(year, month, min(day.day, last_day))
        except ValueError:
            continue


def next_due_date(done_iso, frequence):
    """Prochaine échéance d'une tâche faite le `done_iso` (AAAA-MM-JJ), selon sa fréquence."""
    done = datetime.strptime(done_iso, "%Y-%m-%d").date()
    weeks, months = _FREQUENCE_PAS.get(frequence, (0, 1))
    if weeks:
        return date.fromordinal(done.toordinal() + 7 * weeks).isoformat()
    return add_months(done, months).isoformat()


def bon_number(intervention):
    """Numéro du bon d'intervention : année de l'intervention + numéro (ex. 2026-0042)."""
    year = (intervention["date_intervention"] or "")[:4]
    return f"{year if year.isdigit() else date.today().year}-{intervention['id']:04d}"


def days_until(iso_text, today=None):
    """Nombre de jours entre aujourd'hui et la date ISO (négatif si elle est passée) ; None si illisible."""
    try:
        return (datetime.strptime(iso_text, "%Y-%m-%d").date() - (today or date.today())).days
    except (TypeError, ValueError):
        return None


def detect_system_language():
    """Langue de Windows (ou du système) parmi les langues proposées ; « en » si elle n'est pas proposée."""
    code = ""
    try:
        if platform.system() == "Windows":
            primary = ctypes.windll.kernel32.GetUserDefaultUILanguage() & 0x3FF
            code = {0x0C: "fr", 0x09: "en", 0x0A: "es", 0x07: "de", 0x10: "it"}.get(primary, "other")
        else:
            code = ""
            for var in ("LC_ALL", "LC_MESSAGES", "LANG", "LANGUAGE"):   # « C » / « POSIX » = pas de langue définie
                value = os.environ.get(var, "").strip().lower()
                if value and not value.startswith(("c.", "posix")) and value not in ("c", "posix"):
                    code = value[:2]
                    break
            if not code:
                lang = (locale.getlocale()[0] or "").lower()
                code = "" if lang in ("", "c", "posix") else lang[:2]
    except Exception:
        code = ""
    if code in LANGUAGES:
        return code
    return "en" if code else DEFAULT_LANGUAGE


def saved_language():
    code = load_config().get("language")
    return code if code in LANGUAGES else None


def save_language(code):
    """Mémorise la langue dans config.json (en conservant le mot de passe). Sans effet si le fichier est abîmé."""
    if code not in LANGUAGES or config_is_corrupt():
        return
    try:
        config = load_config()
        config["language"] = code
        save_config(config)
    except OSError:
        pass


def safe_filename(name):
    """Retire les caractères interdits dans un nom de fichier Windows."""
    cleaned = re.sub(r'[\\/:*?"<>|\r\n\t]+', "_", name or "").strip(" .")
    return cleaned.replace(" ", "_") or "fichier"


def is_admin():
    """True si le logiciel tourne avec les droits administrateur (Windows) / root (Linux, macOS)."""
    if IS_WINDOWS:
        try:
            return bool(ctypes.windll.shell32.IsUserAnAdmin())
        except Exception:
            return False
    return hasattr(os, "geteuid") and os.geteuid() == 0


def relaunch_as_admin():
    """Relance le logiciel avec élévation UAC (Windows). Retourne True si la demande a été acceptée."""
    if not IS_WINDOWS:
        return False
    try:
        if getattr(sys, "frozen", False):
            exe, args = sys.executable, sys.argv[1:]
        else:
            exe, args = sys.executable, [os.path.abspath(sys.argv[0])] + sys.argv[1:]
        params = " ".join(f'"{a}"' for a in args)
        result = ctypes.windll.shell32.ShellExecuteW(None, "runas", exe, params, None, 1)
        return result > 32
    except Exception:
        return False


# ---------------------------------------------------------------------------
# Affichage net sur les écrans « zoomés » (125 %, 150 %...)
# ---------------------------------------------------------------------------

UI_SCALE = 1.0   # 1.0 = 100 % ; fixé au démarrage de la fenêtre principale (voir App.__init__)


def enable_hidpi():
    """Demande à Windows de ne PAS agrandir la fenêtre « en image » (c'est ce qui la rend floue) :
    le logiciel dessine lui-même à la bonne taille. À appeler AVANT de créer la fenêtre."""
    if not IS_WINDOWS:
        return
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)      # Windows 8.1 et plus
    except Exception:
        try:
            ctypes.windll.user32.SetProcessDPIAware()       # Windows plus ancien
        except Exception:
            pass


def detect_system_dpi():
    """DPI du système : 96 = 100 %, 120 = 125 %, 144 = 150 %, 192 = 200 %..."""
    if not IS_WINDOWS:
        return 96
    try:
        return int(ctypes.windll.user32.GetDpiForSystem()) or 96
    except Exception:
        try:
            hdc = ctypes.windll.user32.GetDC(0)
            dpi = ctypes.windll.gdi32.GetDeviceCaps(hdc, 88)   # 88 = LOGPIXELSX
            ctypes.windll.user32.ReleaseDC(0, hdc)
            return int(dpi) or 96
        except Exception:
            return 96


def px(value):
    """Convertit une taille exprimée « à 100 % » en pixels réels selon le zoom de l'écran."""
    return int(round(value * UI_SCALE))


# ---------------------------------------------------------------------------
# Sauvegardes de la base (copie cohérente via l'API de sauvegarde SQLite)
# ---------------------------------------------------------------------------

def backup_db_file(src_path, dest_path):
    """Copie cohérente d'une base SQLite, même si le logiciel l'utilise."""
    src = sqlite3.connect(src_path)
    try:
        dst = sqlite3.connect(dest_path)
        try:
            src.backup(dst)
        finally:
            dst.close()
    finally:
        src.close()


def rotate_backups(prefix, keep=10):
    """Ne garde que les `keep` sauvegardes les plus récentes dont le nom commence par `prefix`."""
    try:
        files = sorted(f for f in os.listdir(BACKUP_DIR) if f.startswith(prefix) and f.endswith(".db"))
        for old in files[:-keep] if keep > 0 else files:
            try:
                os.remove(os.path.join(BACKUP_DIR, old))
            except OSError:
                pass
    except OSError:
        pass


# ---------------------------------------------------------------------------
# Couche d'accès aux données
# ---------------------------------------------------------------------------

# 1 = base de la v1.0 · 2 = v1.1 (table meta + numéro de version suivi). À incrémenter à chaque
# changement de structure ; _migrate_schema() ne fait que AJOUTER (jamais supprimer/renommer).
DB_SCHEMA_VERSION = 3

class Database:
    def __init__(self, path):
        self.path = path
        self._backup_before_migration_if_needed()
        self.conn = sqlite3.connect(self.path)
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA foreign_keys = ON")
        self._create_schema()

    # --- Sauvegardes ---
    def _backup_before_migration_if_needed(self):
        """Avant de modifier la structure d'une base existante, en garde une copie dans sauvegardes/."""
        try:
            if not os.path.exists(self.path) or os.path.getsize(self.path) == 0:
                return
            probe = sqlite3.connect(self.path)
            try:
                old_version = probe.execute("PRAGMA user_version").fetchone()[0]
                has_tables = probe.execute(
                    "SELECT COUNT(*) FROM sqlite_master WHERE type='table'").fetchone()[0] > 0
            finally:
                probe.close()
            if has_tables and old_version < DB_SCHEMA_VERSION:
                self.backup_to_dir(f"avant_migration_v{old_version}_vers_v{DB_SCHEMA_VERSION}")
        except Exception:
            pass  # une sauvegarde qui échoue ne doit jamais empêcher le logiciel de démarrer

    def backup_to_dir(self, tag, keep=10):
        """Sauvegarde horodatée dans sauvegardes/ (rotation : on garde les `keep` plus récentes par tag)."""
        os.makedirs(BACKUP_DIR, exist_ok=True)
        stamp = datetime.now().strftime('%Y%m%d_%H%M%S')
        dest = os.path.join(BACKUP_DIR, f"parc_{tag}_{stamp}.db")
        suffix = 2
        while os.path.exists(dest):   # deux sauvegardes dans la même seconde : on n'écrase pas la première
            dest = os.path.join(BACKUP_DIR, f"parc_{tag}_{stamp}_{suffix}.db")
            suffix += 1
        backup_db_file(self.path, dest)
        rotate_backups(f"parc_{tag}_", keep)
        return dest

    def auto_backup_daily(self):
        """Une sauvegarde automatique par jour au plus (au premier lancement de la journée)."""
        os.makedirs(BACKUP_DIR, exist_ok=True)
        prefix = f"parc_auto_{date.today().strftime('%Y%m%d')}"
        if any(f.startswith(prefix) for f in os.listdir(BACKUP_DIR)):
            return None
        return self.backup_to_dir("auto")

    def _create_schema(self):
        cur = self.conn.cursor()
        cur.executescript("""
        CREATE TABLE IF NOT EXISTS clients (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            nom TEXT NOT NULL,
            contact_nom TEXT,
            telephone TEXT,
            email TEXT,
            adresse TEXT,
            notes TEXT
        );

        CREATE TABLE IF NOT EXISTS machines (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            client_id INTEGER NOT NULL,
            type TEXT,
            marque TEXT,
            modele TEXT,
            numero_serie TEXT,
            date_achat TEXT,
            fin_garantie TEXT,
            statut TEXT DEFAULT 'En service',
            caracteristiques TEXT,
            notes TEXT,
            FOREIGN KEY (client_id) REFERENCES clients(id) ON DELETE CASCADE
        );

        CREATE TABLE IF NOT EXISTS interventions (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            machine_id INTEGER NOT NULL,
            date_intervention TEXT,
            type TEXT,
            description TEXT,
            statut TEXT DEFAULT 'En cours',
            technicien TEXT,
            FOREIGN KEY (machine_id) REFERENCES machines(id) ON DELETE CASCADE
        );

        CREATE TABLE IF NOT EXISTS contrats (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            client_id INTEGER NOT NULL,
            reference TEXT,
            type_contrat TEXT,
            date_debut TEXT,
            date_fin TEXT,
            notes TEXT,
            FOREIGN KEY (client_id) REFERENCES clients(id) ON DELETE CASCADE
        );

        CREATE TABLE IF NOT EXISTS taches_maintenance (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            client_id INTEGER NOT NULL,
            machine_id INTEGER,
            libelle TEXT NOT NULL,
            frequence TEXT,
            prochaine TEXT,
            derniere TEXT,
            notes TEXT,
            FOREIGN KEY (client_id) REFERENCES clients(id) ON DELETE CASCADE,
            FOREIGN KEY (machine_id) REFERENCES machines(id) ON DELETE CASCADE
        );
        """)
        self.conn.commit()
        self._migrate_schema()

    def _migrate_schema(self):
        """Ajoute les colonnes manquantes aux bases existantes (créées avec une version antérieure)."""
        cur = self.conn.cursor()
        existing_cols = {row["name"] for row in cur.execute("PRAGMA table_info(interventions)").fetchall()}
        if "technicien" not in existing_cols:
            cur.execute("ALTER TABLE interventions ADD COLUMN technicien TEXT")
            self.conn.commit()

        # v1.1 : bon d'intervention (horaires, travaux réalisés, pièces utilisées)
        for col in ("heure_debut", "heure_fin", "travaux", "pieces"):
            if col not in existing_cols:
                cur.execute(f"ALTER TABLE interventions ADD COLUMN {col} TEXT")
        self.conn.commit()

        machine_cols = {row["name"] for row in cur.execute("PRAGMA table_info(machines)").fetchall()}
        if "photo_path" not in machine_cols:
            cur.execute("ALTER TABLE machines ADD COLUMN photo_path TEXT")
            self.conn.commit()

        # v1.1 : suivi de version (la structure ne fait que s'enrichir, les données existantes sont conservées)
        cur.execute("CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT)")
        cur.execute("INSERT OR REPLACE INTO meta (key, value) VALUES ('app_version', ?)", (APP_VERSION,))
        self.conn.commit()
        cur.execute(f"PRAGMA user_version = {int(DB_SCHEMA_VERSION)}")
        self.conn.commit()

    # --- Clients ---
    def add_client(self, data):
        cur = self.conn.execute(
            "INSERT INTO clients (nom, contact_nom, telephone, email, adresse, notes) "
            "VALUES (?, ?, ?, ?, ?, ?)",
            (data["nom"], data["contact_nom"], data["telephone"], data["email"],
             data["adresse"], data["notes"])
        )
        self.conn.commit()
        return cur.lastrowid

    def update_client(self, client_id, data):
        self.conn.execute(
            "UPDATE clients SET nom=?, contact_nom=?, telephone=?, email=?, adresse=?, notes=? "
            "WHERE id=?",
            (data["nom"], data["contact_nom"], data["telephone"], data["email"],
             data["adresse"], data["notes"], client_id)
        )
        self.conn.commit()

    def delete_client(self, client_id):
        self.conn.execute("DELETE FROM clients WHERE id=?", (client_id,))
        self.conn.commit()

    def get_clients(self, search=""):
        if search:
            like = f"%{search}%"
            return self.conn.execute(
                "SELECT * FROM clients WHERE nom LIKE ? OR contact_nom LIKE ? OR email LIKE ? "
                "ORDER BY nom", (like, like, like)
            ).fetchall()
        return self.conn.execute("SELECT * FROM clients ORDER BY nom").fetchall()

    def get_client(self, client_id):
        return self.conn.execute("SELECT * FROM clients WHERE id=?", (client_id,)).fetchone()

    # --- Machines ---
    def add_machine(self, data):
        cur = self.conn.execute(
            "INSERT INTO machines (client_id, type, marque, modele, numero_serie, "
            "date_achat, fin_garantie, statut, caracteristiques, notes, photo_path) "
            "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (data["client_id"], data["type"], data["marque"], data["modele"],
             data["numero_serie"], data["date_achat"], data["fin_garantie"],
             data["statut"], data["caracteristiques"], data["notes"], data.get("photo_path", ""))
        )
        self.conn.commit()
        return cur.lastrowid

    def update_machine(self, machine_id, data):
        self.conn.execute(
            "UPDATE machines SET client_id=?, type=?, marque=?, modele=?, numero_serie=?, "
            "date_achat=?, fin_garantie=?, statut=?, caracteristiques=?, notes=?, photo_path=? WHERE id=?",
            (data["client_id"], data["type"], data["marque"], data["modele"],
             data["numero_serie"], data["date_achat"], data["fin_garantie"],
             data["statut"], data["caracteristiques"], data["notes"], data.get("photo_path", ""), machine_id)
        )
        self.conn.commit()

    def delete_machine(self, machine_id):
        self.conn.execute("DELETE FROM machines WHERE id=?", (machine_id,))
        self.conn.commit()

    def get_machines(self, search="", client_id=None, statut=None):
        query = """
            SELECT machines.*, clients.nom AS client_nom
            FROM machines
            JOIN clients ON machines.client_id = clients.id
            WHERE 1=1
        """
        params = []
        if search:
            query += " AND (machines.marque LIKE ? OR machines.modele LIKE ? OR machines.numero_serie LIKE ? OR clients.nom LIKE ?)"
            like = f"%{search}%"
            params += [like, like, like, like]
        if client_id:
            query += " AND machines.client_id = ?"
            params.append(client_id)
        if statut and statut != "Tous":
            query += " AND machines.statut = ?"
            params.append(statut)
        query += " ORDER BY clients.nom, machines.type"
        return self.conn.execute(query, params).fetchall()

    def get_machine(self, machine_id):
        return self.conn.execute(
            "SELECT machines.*, clients.nom AS client_nom FROM machines "
            "JOIN clients ON machines.client_id = clients.id WHERE machines.id=?",
            (machine_id,)
        ).fetchone()

    def get_machine_photo_paths(self, client_id):
        rows = self.conn.execute(
            "SELECT photo_path FROM machines WHERE client_id=? AND photo_path IS NOT NULL AND photo_path != ''",
            (client_id,)).fetchall()
        return [r["photo_path"] for r in rows]

    def count_machines_with_photo(self, photo_path):
        return self.conn.execute(
            "SELECT COUNT(*) FROM machines WHERE photo_path=?", (photo_path,)).fetchone()[0]

    def machine_exists_for_client(self, client_id, numero_serie):
        if not numero_serie:
            return False
        return self.conn.execute(
            "SELECT 1 FROM machines WHERE client_id=? AND numero_serie=? LIMIT 1",
            (client_id, numero_serie)).fetchone() is not None

    def get_machines_garantie_proche(self, jours=30):
        today = date.today()
        result = []
        for m in self.conn.execute(
            "SELECT machines.*, clients.nom AS client_nom FROM machines "
            "JOIN clients ON machines.client_id = clients.id "
            "WHERE fin_garantie IS NOT NULL AND fin_garantie != ''"
        ).fetchall():
            try:
                fin = datetime.strptime(m["fin_garantie"], "%Y-%m-%d").date()
                delta = (fin - today).days
                if 0 <= delta <= jours:
                    result.append((m, delta))
            except ValueError:
                continue
        return result

    # --- Interventions ---
    def add_intervention(self, data):
        cur = self.conn.execute(
            "INSERT INTO interventions (machine_id, date_intervention, type, description, statut, technicien, "
            "heure_debut, heure_fin, travaux, pieces) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (data["machine_id"], data["date_intervention"], data["type"],
             data["description"], data["statut"], data.get("technicien", ""),
             data.get("heure_debut", ""), data.get("heure_fin", ""), data.get("travaux", ""), data.get("pieces", ""))
        )
        self.conn.commit()
        return cur.lastrowid

    def update_intervention(self, intervention_id, data):
        self.conn.execute(
            "UPDATE interventions SET machine_id=?, date_intervention=?, type=?, description=?, statut=?, technicien=?, "
            "heure_debut=?, heure_fin=?, travaux=?, pieces=? WHERE id=?",
            (data["machine_id"], data["date_intervention"], data["type"],
             data["description"], data["statut"], data.get("technicien", ""),
             data.get("heure_debut", ""), data.get("heure_fin", ""), data.get("travaux", ""), data.get("pieces", ""),
             intervention_id)
        )
        self.conn.commit()

    def get_intervention_full(self, intervention_id):
        """Intervention avec sa machine et son client (pour le bon d'intervention)."""
        return self.conn.execute(
            "SELECT interventions.*, machines.type AS machine_type, machines.marque, machines.modele, "
            "machines.numero_serie, machines.fin_garantie, clients.nom AS client_nom, clients.contact_nom, "
            "clients.telephone, clients.email, clients.adresse "
            "FROM interventions JOIN machines ON interventions.machine_id = machines.id "
            "JOIN clients ON machines.client_id = clients.id WHERE interventions.id=?",
            (intervention_id,)).fetchone()

    # --- Maintenance préventive (tâches planifiées) ---
    def add_tache(self, data):
        cur = self.conn.execute(
            "INSERT INTO taches_maintenance (client_id, machine_id, libelle, frequence, prochaine, derniere, notes) "
            "VALUES (?, ?, ?, ?, ?, ?, ?)",
            (data["client_id"], data.get("machine_id"), data["libelle"], data["frequence"],
             data["prochaine"], data.get("derniere", ""), data.get("notes", "")))
        self.conn.commit()
        return cur.lastrowid

    def update_tache(self, tache_id, data):
        self.conn.execute(
            "UPDATE taches_maintenance SET client_id=?, machine_id=?, libelle=?, frequence=?, prochaine=?, notes=? "
            "WHERE id=?",
            (data["client_id"], data.get("machine_id"), data["libelle"], data["frequence"],
             data["prochaine"], data.get("notes", ""), tache_id))
        self.conn.commit()

    def delete_tache(self, tache_id):
        self.conn.execute("DELETE FROM taches_maintenance WHERE id=?", (tache_id,))
        self.conn.commit()

    def get_taches(self, client_id=None):
        query = (
            "SELECT taches_maintenance.*, clients.nom AS client_nom, machines.marque, machines.modele "
            "FROM taches_maintenance JOIN clients ON taches_maintenance.client_id = clients.id "
            "LEFT JOIN machines ON taches_maintenance.machine_id = machines.id")
        params = []
        if client_id:
            query += " WHERE taches_maintenance.client_id = ?"
            params.append(client_id)
        query += " ORDER BY taches_maintenance.prochaine, clients.nom"
        return self.conn.execute(query, params).fetchall()

    def get_tache(self, tache_id):
        rows = [t for t in self.get_taches() if t["id"] == tache_id]
        return rows[0] if rows else None

    def mark_tache_done(self, tache_id, done_iso):
        """Enregistre la tâche comme faite le `done_iso` et la reporte à la période suivante. Retourne la
        nouvelle échéance (ISO)."""
        tache = self.get_tache(tache_id)
        prochaine = next_due_date(done_iso, tache["frequence"])
        self.conn.execute("UPDATE taches_maintenance SET derniere=?, prochaine=? WHERE id=?",
                          (done_iso, prochaine, tache_id))
        self.conn.commit()
        return prochaine

    # --- Contrats ---
    def add_contrat(self, data):
        cur = self.conn.execute(
            "INSERT INTO contrats (client_id, reference, type_contrat, date_debut, date_fin, notes) "
            "VALUES (?, ?, ?, ?, ?, ?)",
            (data["client_id"], data["reference"], data["type_contrat"],
             data["date_debut"], data["date_fin"], data["notes"])
        )
        self.conn.commit()
        return cur.lastrowid

    def update_contrat(self, contrat_id, data):
        self.conn.execute(
            "UPDATE contrats SET client_id=?, reference=?, type_contrat=?, date_debut=?, date_fin=?, notes=? "
            "WHERE id=?",
            (data["client_id"], data["reference"], data["type_contrat"],
             data["date_debut"], data["date_fin"], data["notes"], contrat_id)
        )
        self.conn.commit()

    def delete_contrat(self, contrat_id):
        self.conn.execute("DELETE FROM contrats WHERE id=?", (contrat_id,))
        self.conn.commit()

    def get_contrats(self, client_id=None):
        query = """
            SELECT contrats.*, clients.nom AS client_nom
            FROM contrats JOIN clients ON contrats.client_id = clients.id
            WHERE 1=1
        """
        params = []
        if client_id:
            query += " AND contrats.client_id = ?"
            params.append(client_id)
        query += " ORDER BY contrats.date_fin"
        return self.conn.execute(query, params).fetchall()

    def get_contrats_expiration_proche(self, jours=30):
        today = date.today()
        result = []
        for c in self.get_contrats():
            if not c["date_fin"]:
                continue
            try:
                fin = datetime.strptime(c["date_fin"], "%Y-%m-%d").date()
                delta = (fin - today).days
                if 0 <= delta <= jours:
                    result.append((c, delta))
            except ValueError:
                continue
        return result

    def delete_intervention(self, intervention_id):
        self.conn.execute("DELETE FROM interventions WHERE id=?", (intervention_id,))
        self.conn.commit()

    def get_interventions(self, machine_id=None, search=""):
        query = """
            SELECT interventions.*, machines.marque, machines.modele, machines.numero_serie,
                   clients.nom AS client_nom
            FROM interventions
            JOIN machines ON interventions.machine_id = machines.id
            JOIN clients ON machines.client_id = clients.id
            WHERE 1=1
        """
        params = []
        if machine_id:
            query += " AND interventions.machine_id = ?"
            params.append(machine_id)
        if search:
            like = f"%{search}%"
            query += " AND (interventions.description LIKE ? OR clients.nom LIKE ? OR machines.marque LIKE ?)"
            params += [like, like, like]
        query += " ORDER BY interventions.date_intervention DESC"
        return self.conn.execute(query, params).fetchall()

    def close(self):
        self.conn.close()


# ---------------------------------------------------------------------------
# Widgets utilitaires
# ---------------------------------------------------------------------------

class FormDialog(tk.Toplevel):
    """Boîte de dialogue générique de saisie/édition à partir d'une liste de champs."""

    def __init__(self, parent, title, fields, initial=None):
        """
        fields: liste de tuples (clé, label, type)
            type peut être "text", "textarea", "textarea_small", "date", une liste (combobox)
            ou ("timerange", clé_de_fin) : heure de début -> heure de fin, avec la durée calculée
        initial: dict avec valeurs initiales (édition) ou None (création)
        """
        super().__init__(parent)
        self.title(tr(title))
        self.resizable(False, False)
        self.transient(parent)
        self.grab_set()
        self.result = None
        self.fields = fields
        self.vars = {}
        self.widgets = {}
        self._list_maps = {}   # champ liste : texte affiché -> valeur française stockée

        initial = initial or {}
        frame = ttk.Frame(self, padding=15)
        frame.pack(fill="both", expand=True)

        self._image_new_source = {}  # key -> chemin absolu du nouveau fichier choisi (ou None)

        for i, (key, label, ftype) in enumerate(fields):
            value = initial.get(key, "")
            if ftype == "check":   # case à cocher : le libellé est à côté de la case
                var = tk.BooleanVar(value=bool(value))
                ttk.Checkbutton(frame, text=tr(label), variable=var).grid(row=i, column=1, sticky="w", pady=4)
                self.vars[key] = var
                continue
            ttk.Label(frame, text=tr(label) + (" :" if CURRENT_LANG == "fr" else ":")).grid(
                row=i, column=0, sticky="ne", pady=4, padx=(0, 8))
            if ftype == "image":
                self._image_new_source[key] = None
                img_frame = ttk.Frame(frame)
                img_frame.grid(row=i, column=1, sticky="w", pady=4)
                display_name = os.path.basename(value) if value else tr("(aucune photo)")
                img_var = tk.StringVar(value=display_name)
                ttk.Label(img_frame, textvariable=img_var, width=22).pack(side="left")
                ttk.Button(img_frame, text="Parcourir...",
                           command=lambda k=key, v=img_var: self._choose_image(k, v)).pack(side="left", padx=3)
                ttk.Button(img_frame, text="Retirer",
                           command=lambda k=key, v=img_var: self._clear_image(k, v)).pack(side="left")
                self.vars[key] = tk.StringVar(value=value or "")  # conserve le chemin relatif d'origine
            elif isinstance(ftype, list):
                self._list_maps[key] = {_choice_label(v): v for v in ftype}
                var = tk.StringVar(value=_choice_label(value) if value else _choice_label(ftype[0]))
                widget = ttk.Combobox(frame, textvariable=var, values=[_choice_label(v) for v in ftype], state="readonly", width=30)
                widget.grid(row=i, column=1, sticky="w", pady=4)
                self.vars[key] = var
            elif ftype in ("textarea", "textarea_small"):
                widget = tk.Text(frame, width=32, height=4 if ftype == "textarea" else 2, wrap="word")
                widget.insert("1.0", value or "")
                widget.grid(row=i, column=1, sticky="w", pady=4)
                self.widgets[key] = widget
            elif isinstance(ftype, tuple) and ftype[0] == "timerange":
                self._build_timerange(frame, i, key, ftype[1], value, initial.get(ftype[1], ""))
            else:
                if ftype == "date":
                    value = display_date(value)   # ISO en base, format de la langue à l'écran
                var = tk.StringVar(value=value or "")
                widget = ttk.Entry(frame, textvariable=var, width=33)
                widget.grid(row=i, column=1, sticky="w", pady=4)
                if ftype == "date":
                    ttk.Label(frame, text="(JJ/MM/AAAA)", foreground="gray").grid(row=i, column=2, sticky="w")
                self.vars[key] = var

        btn_frame = ttk.Frame(frame)
        btn_frame.grid(row=len(fields), column=0, columnspan=3, pady=(15, 0))
        ttk.Button(btn_frame, text="Valider", command=self._on_validate).pack(side="left", padx=5)
        ttk.Button(btn_frame, text="Annuler", command=self.destroy).pack(side="left", padx=5)

        self.bind("<Return>", self._on_return)
        self.bind("<Escape>", lambda e: self.destroy())

    def _build_timerange(self, frame, row, key_start, key_end, start, end):
        """Deux heures (arrivée -> départ) sur une ligne, et la durée recalculée à chaque frappe."""
        line = ttk.Frame(frame)
        line.grid(row=row, column=1, columnspan=2, sticky="w", pady=4)
        var_start = tk.StringVar(value=start or "")
        var_end = tk.StringVar(value=end or "")
        ttk.Entry(line, textvariable=var_start, width=7).pack(side="left")
        ttk.Label(line, text="→").pack(side="left", padx=px(5))
        ttk.Entry(line, textvariable=var_end, width=7).pack(side="left")
        info = ttk.Label(line, foreground="gray")
        info.pack(side="left", padx=(px(8), 0))

        def update(*_):
            ok1, t1 = normalize_time(var_start.get())
            ok2, t2 = normalize_time(var_end.get())
            minutes = minutes_between(t1, t2) if ok1 and ok2 else None
            info.configure(text=tr("durée : {d}", d=format_duration(minutes)) if minutes is not None
                           else tr("(HH:MM)"))
        var_start.trace_add("write", update)
        var_end.trace_add("write", update)
        update()
        self.vars[key_start] = var_start
        self.vars[key_end] = var_end

    def _on_return(self, event):
        """Entrée valide le formulaire, sauf dans une zone multi-lignes (où elle ajoute un retour à la ligne)."""
        widget = event.widget
        if isinstance(widget, tk.Text):
            return None
        if isinstance(widget, ttk.Button):
            widget.invoke()
            return "break"
        self._on_validate()
        return "break"

    def _choose_image(self, key, display_var):
        path = filedialog.askopenfilename(
            title="Choisir une photo",
            filetypes=[("Images", "*.png *.jpg *.jpeg *.gif *.bmp *.webp")]
        )
        if path:
            self._image_new_source[key] = path
            display_var.set(os.path.basename(path))

    def _clear_image(self, key, display_var):
        self._image_new_source[key] = "__REMOVE__"
        display_var.set(tr("(aucune photo)"))

    def _on_validate(self):
        data = {}
        for key, label, ftype in self.fields:
            if ftype == "check":
                data[key] = bool(self.vars[key].get())
            elif ftype in ("textarea", "textarea_small"):
                data[key] = self.widgets[key].get("1.0", "end").strip()
            elif isinstance(ftype, tuple) and ftype[0] == "timerange":
                values = []
                for k in (key, ftype[1]):
                    ok, value = normalize_time(self.vars[k].get())
                    if not ok:
                        messagebox.showwarning(
                            APP_NAME, tr("Heure invalide pour « {label} » : {value}\n\n"
                                         "Format attendu : HH:MM (par exemple 09:15).", label=tr(label), value=value),
                            parent=self)
                        return
                    values.append(value)
                if values[0] and values[1] and minutes_between(values[0], values[1]) is None:
                    messagebox.showwarning(APP_NAME, tr("L'heure de départ doit être après l'heure d'arrivée."),
                                           parent=self)
                    return
                data[key], data[ftype[1]] = values
            elif ftype == "image":
                new_source = self._image_new_source.get(key)
                if new_source == "__REMOVE__":
                    data[key] = ""
                elif new_source:
                    data[key] = new_source  # chemin absolu à importer par l'appelant
                else:
                    data[key] = self.vars[key].get()  # inchangé
            elif ftype == "date":
                ok, value = normalize_date(self.vars[key].get())
                if not ok:
                    messagebox.showwarning(
                        APP_NAME,
                        tr("Date invalide pour « {label} » : {value}\n\n"
                           "Format attendu : JJ/MM/AAAA (ou AAAA-MM-JJ).", label=tr(label), value=value),
                        parent=self)
                    return
                data[key] = value
            elif key in self._list_maps:
                shown = self.vars[key].get().strip()
                data[key] = self._list_maps[key].get(shown, shown)
            else:
                data[key] = self.vars[key].get().strip()
        # Validation basique des champs obligatoires (nom / rattachements)
        self.result = data
        self.destroy()


def ask_form(parent, title, fields, initial=None):
    dialog = FormDialog(parent, title, fields, initial)
    parent.wait_window(dialog)
    return dialog.result


# ---------------------------------------------------------------------------
# Application principale
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# Actions de maintenance informatique (exécutées sur la machine locale)
# ---------------------------------------------------------------------------

# --- Exécution de commandes -------------------------------------------------
# Conçue pour tourner dans un thread de travail (aucun accès à l'interface ici) :
# la fenêtre reste utilisable pendant les actions longues (SFC, DISM, défragmentation...).

_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0) if IS_WINDOWS else 0
_proc_lock = threading.Lock()
_current_proc = None
_cancel_event = threading.Event()
_console_encoding_cache = None


def _console_encoding():
    """Encodage de la console Windows (OEM, ex. cp850) : celui dans lequel ipconfig, netstat... écrivent."""
    global _console_encoding_cache
    if _console_encoding_cache is None:
        encoding = "utf-8"
        if IS_WINDOWS:
            try:
                encoding = f"cp{ctypes.windll.kernel32.GetOEMCP()}"
            except Exception:
                encoding = "cp850"
        _console_encoding_cache = encoding
    return _console_encoding_cache


def _decode_output(raw, encoding=None):
    try:
        text = raw.decode(encoding or _console_encoding(), errors="replace")
    except LookupError:
        text = raw.decode("utf-8", errors="replace")
    # Quand sa sortie est redirigée, PowerShell peut ajouter du XML de progression : on le retire.
    if "#< CLIXML" in text:
        text = text.split("#< CLIXML")[0]
    return text.strip()


def _kill_process_tree(proc):
    try:
        if IS_WINDOWS:
            subprocess.run(["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                           capture_output=True, creationflags=_NO_WINDOW, timeout=15)
        else:
            try:
                os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                proc.kill()
    except Exception:
        pass


def cancel_current_command():
    """Interrompt la commande de maintenance en cours (bouton « Annuler l'action »)."""
    _cancel_event.set()
    with _proc_lock:
        proc = _current_proc
    if proc is not None:
        _kill_process_tree(proc)


def _execute(cmd, shell, timeout, encoding=None, track=True):
    """Exécute une commande ; retourne (succès, sortie texte). `track` : annulable via cancel_current_command()."""
    global _current_proc
    if track:
        _cancel_event.clear()
    spawn_options = {"creationflags": _NO_WINDOW} if IS_WINDOWS else {"start_new_session": True}
    try:
        proc = subprocess.Popen(cmd, shell=shell, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, **spawn_options)
    except Exception as e:
        return False, tr("Erreur lors de l'exécution : {err}", err=e)
    if track:
        with _proc_lock:
            _current_proc = proc
    try:
        try:
            raw, _ = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            _kill_process_tree(proc)
            raw, _ = proc.communicate()
            minutes = max(1, int(timeout // 60))
            return False, (_decode_output(raw, encoding) +
                           "\n" + tr("⏱ Délai dépassé ({minutes} min) : commande interrompue.",
                                    minutes=minutes)).strip()
    finally:
        if track:
            with _proc_lock:
                _current_proc = None
    output = _decode_output(raw, encoding)
    if track:
        output = tr_output(output)
    if track and _cancel_event.is_set():
        return False, (output + "\n" + tr("⛔ Action annulée.")).strip()
    return proc.returncode == 0, output or tr("(aucune sortie)")


def _run_cmd(cmd_windows, cmd_other=None, timeout=120):
    """Commande via le shell (cmd.exe sous Windows). Retourne (succès, sortie texte)."""
    cmd = cmd_windows if IS_WINDOWS else (cmd_other or cmd_windows)
    return _execute(cmd, True, timeout)


def _ps_args(script):
    # Les scripts n'utilisent que des guillemets simples : aucun souci d'échappement, pas de shell intermédiaire.
    return ["powershell", "-NoProfile", "-NonInteractive", "-Command",
            "$ProgressPreference = 'SilentlyContinue'; " + script]


def _run_ps(script, cmd_other=None, timeout=120):
    """Script PowerShell (Windows). Sur les autres systèmes : `cmd_other` ou un message « non applicable »."""
    if IS_WINDOWS:
        return _execute(_ps_args(script), False, timeout)
    return _execute(cmd_other or "echo Non applicable hors Windows", True, timeout)


def _needs_admin(func):
    """Refuse proprement l'action (au lieu d'un « Accès refusé » obscur) si les droits admin manquent."""
    @functools.wraps(func)
    def wrapper():
        if IS_WINDOWS and not is_admin():
            return False, tr("⛔ Cette action nécessite les droits administrateur.\n"
                             "Utilisez le bouton « Relancer en administrateur » de l'onglet Maintenance.")
        return func()
    return wrapper


# --- Réseau ---

@_needs_admin
def action_vider_cache_dns():
    return _run_cmd("ipconfig /flushdns", "resolvectl flush-caches 2>/dev/null || echo Non disponible", timeout=60)

@_needs_admin
def action_reset_ip():
    return _run_cmd("ipconfig /release & ipconfig /renew", "echo Non applicable hors Windows", timeout=180)

def action_infos_reseau():
    return _run_cmd("ipconfig /all", "ip addr", timeout=60)

@_needs_admin
def action_reset_winsock():
    return _run_cmd("netsh winsock reset", "echo Non applicable hors Windows", timeout=60)

@_needs_admin
def action_reset_tcpip():
    return _run_cmd("netsh int ip reset", "echo Non applicable hors Windows", timeout=60)

def action_test_connectivite():
    return _run_cmd("ping -n 4 8.8.8.8", "ping -c 4 8.8.8.8", timeout=60)

def action_connexions_actives():
    return _run_cmd("netstat -ano", "netstat -tunap 2>/dev/null || ss -tunap", timeout=60)

def action_reseaux_wifi_enregistres():
    return _run_cmd("netsh wlan show profiles", "nmcli connection show 2>/dev/null || echo Non disponible", timeout=60)

# --- Système ---

def action_vider_temp():
    # Guillemets : le chemin du profil peut contenir des espaces (« C:\Users\Jean Dupont\... »).
    return _run_cmd('del /q /f /s "%TEMP%\\*"', "echo Non applicable hors Windows")

def action_vider_corbeille():
    return _run_ps("Clear-RecycleBin -Force -ErrorAction SilentlyContinue; Write-Output 'Corbeille vidée.'")

def action_redemarrer_explorer():
    return _run_cmd("taskkill /f /im explorer.exe & start explorer.exe", "echo Non applicable hors Windows", timeout=60)

@_needs_admin
def action_sfc_scan():
    return _run_cmd("sfc /scannow", "echo Non applicable hors Windows", timeout=3600)

@_needs_admin
def action_dism_restore():
    return _run_cmd("DISM /Online /Cleanup-Image /RestoreHealth", "echo Non applicable hors Windows", timeout=3600)

@_needs_admin
def action_point_restauration():
    return _run_ps(
        "try { Checkpoint-Computer -Description 'GestionParc' -RestorePointType MODIFY_SETTINGS -ErrorAction Stop; "
        "Write-Output 'Point de restauration créé.' } "
        "catch { Write-Output ('Échec : ' + $_.Exception.Message); exit 1 }",
        timeout=300)

def action_liste_services():
    return _run_cmd("sc query state= all", "systemctl list-units --type=service --state=running 2>/dev/null", timeout=60)

@_needs_admin
def action_redemarrer_spouleur():
    return _run_cmd("net stop spooler & net start spooler", "echo Non applicable hors Windows", timeout=90)

@_needs_admin
def action_vider_cache_windows_update():
    # « & » (et non « && ») : les services sont toujours relancés, même si la suppression échoue en cours de route.
    return _run_cmd(
        'net stop wuauserv & net stop bits & rd /s /q "%SystemRoot%\\SoftwareDistribution" '
        '& net start bits & net start wuauserv',
        "echo Non applicable hors Windows", timeout=300)

# --- Performances / Maintenance ---

_CLEANMGR_SCRIPT = (
    "$base = 'HKLM:\\SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\Explorer\\VolumeCaches'; "
    "$items = 'Temporary Files','Recycle Bin','Thumbnail Cache','Update Cleanup','Downloaded Program Files',"
    "'Internet Cache Files','Temporary Setup Files','Old ChkDsk Files','Windows Error Reporting Files'; "
    "foreach ($i in $items) { $p = Join-Path $base $i; "
    "if (Test-Path -LiteralPath $p) { New-ItemProperty -LiteralPath $p -Name 'StateFlags0001' -Value 2 "
    "-PropertyType DWord -Force | Out-Null } }; "
    "Start-Process -FilePath 'cleanmgr.exe' -ArgumentList '/sagerun:1' -Wait; "
    "Write-Output 'Nettoyage de disque terminé.'"
)

@_needs_admin
def action_nettoyage_disque():
    # cleanmgr /sagerun:1 ne fait rien tant que le profil 1 n'a pas été configuré : on le prépare d'abord.
    return _run_ps(_CLEANMGR_SCRIPT, timeout=1800)

@_needs_admin
def action_defrag():
    return _run_cmd("defrag %SystemDrive% /O", "echo Non applicable hors Windows", timeout=3600)

def action_programmes_demarrage():
    return _run_ps("Get-CimInstance Win32_StartupCommand | Select-Object Name,Command,Location,User "
                   "| Format-List | Out-String -Width 200")

def action_top_processus():
    if PSUTIL_AVAILABLE:
        try:
            ncpu = psutil.cpu_count(logical=True) or 1
            procs = []
            for p in psutil.process_iter(["pid", "name"]):
                try:
                    p.cpu_percent(None)   # amorce la mesure (la 1re valeur est toujours 0)
                    procs.append(p)
                except (psutil.NoSuchProcess, psutil.AccessDenied):
                    continue
            time.sleep(0.7)
            rows = []
            for p in procs:
                try:
                    rows.append((p.cpu_percent(None) / ncpu, p.memory_percent(),
                                 p.info.get("pid"), (p.info.get("name") or "?")))
                except (psutil.NoSuchProcess, psutil.AccessDenied):
                    continue

            def fmt(r):
                return f"{r[2]:>6}  {r[3][:30]:<30}  CPU {r[0]:>5.1f}%  RAM {r[1]:>5.1f}%"

            top_ram = sorted(rows, key=lambda r: r[1], reverse=True)[:12]
            top_cpu = sorted(rows, key=lambda r: r[0], reverse=True)[:12]
            return True, (tr("— Les plus gourmands en mémoire —") + "\n" + "\n".join(fmt(r) for r in top_ram) +
                          "\n\n" + tr("— Les plus gourmands en processeur (% de l'ensemble du CPU) —") + "\n" +
                          "\n".join(fmt(r) for r in top_cpu))
        except Exception as e:
            return False, tr("Erreur : {err}", err=e)
    return _run_cmd("tasklist", "ps aux --sort=-%mem | head -15")

def action_vider_cache_miniatures():
    return _run_cmd('del /f /s /q "%LocalAppData%\\Microsoft\\Windows\\Explorer\\thumbcache_*.db"',
                    "echo Non applicable hors Windows")

# --- Sécurité ---

def action_defender_scan():
    return _run_ps("Start-MpScan -ScanType QuickScan -ErrorAction Stop; Write-Output 'Analyse rapide terminée.'",
                   timeout=1800)

_WU_SCRIPT = (
    "$s = New-Object -ComObject Microsoft.Update.Session; "
    "$r = $s.CreateUpdateSearcher().Search('IsInstalled=0 and Type=''Software'''); "
    "if ($r.Updates.Count -eq 0) { Write-Output 'Aucune mise à jour en attente.' } "
    "else { Write-Output ('Mises à jour en attente : ' + $r.Updates.Count); "
    "foreach ($u in $r.Updates) { Write-Output (' - ' + $u.Title) } }"
)

def action_windows_update_check():
    # (Get-WindowsUpdate n'existe pas en natif : il faut passer par l'API COM de Windows Update.)
    return _run_ps(_WU_SCRIPT, timeout=600)

def action_etat_parefeu():
    return _run_cmd("netsh advfirewall show allprofiles", "sudo -n ufw status 2>/dev/null || echo Non disponible", timeout=60)

def action_comptes_utilisateurs():
    return _run_cmd("net user", "cat /etc/passwd | grep -E '/bin/(bash|sh)$'", timeout=60)

def action_programmes_admin_demarrage():
    # PowerShell plutôt que « schtasks | findstr » : les intitulés de schtasks sont traduits selon la langue de Windows.
    return _run_ps(
        "Get-ScheduledTask | Where-Object { $_.State -ne 'Disabled' -and "
        "($_.Triggers | Where-Object { $_.CimClass.CimClassName -match 'Logon|Boot' }) } "
        "| Select-Object TaskPath,TaskName,State | Format-Table -AutoSize | Out-String -Width 200")

# --- Diagnostic avancé ---

def action_journal_evenements_erreurs():
    return _run_cmd(
        'wevtutil qe System /q:"*[System[(Level=1 or Level=2)]]" /c:15 /rd:true /f:text',
        "journalctl -p err -n 30 --no-pager 2>/dev/null || echo Non disponible", timeout=90)

def action_sante_disque_smart():
    return _run_ps(
        "Write-Output 'État des disques :'; "
        "Get-PhysicalDisk | Select-Object FriendlyName,MediaType,HealthStatus,OperationalStatus,"
        "@{n='Taille_Go';e={[math]::Round($_.Size/1GB)}} | Format-Table -AutoSize | Out-String -Width 200; "
        "Write-Output 'Compteurs de fiabilité (selon le matériel) :'; "
        "Get-PhysicalDisk | Get-StorageReliabilityCounter -ErrorAction SilentlyContinue "
        "| Select-Object DeviceId,Temperature,Wear,ReadErrorsTotal,WriteErrorsTotal,PowerOnHours "
        "| Format-Table -AutoSize | Out-String -Width 200",
        "sudo -n smartctl -H /dev/sda 2>/dev/null || echo Non disponible")

def action_rapport_fiabilite():
    return _run_ps(
        "$r = Get-CimInstance Win32_ReliabilityRecords -ErrorAction SilentlyContinue "
        "| Sort-Object TimeGenerated -Descending | Select-Object -First 20 TimeGenerated,SourceName,EventIdentifier,Message; "
        "if ($r) { Write-Output 'Historique de fiabilité (20 derniers événements) :'; $r | Format-List | Out-String -Width 200 } "
        "else { Write-Output 'Historique de fiabilité indisponible — derniers événements système :'; "
        "Get-WinEvent -LogName System -MaxEvents 20 | Select-Object TimeCreated,LevelDisplayName,ProviderName,Message "
        "| Format-List | Out-String -Width 200 }",
        timeout=180)

# --- Applications ---

def action_reparer_windows_store():
    return _run_cmd("wsreset.exe", "echo Non applicable hors Windows", timeout=180)

def action_vider_cache_navigateurs():
    return _run_cmd(
        'del /q /f /s "%LocalAppData%\\Google\\Chrome\\User Data\\Default\\Cache\\*" '
        '"%LocalAppData%\\Microsoft\\Edge\\User Data\\Default\\Cache\\*"',
        "echo Non applicable hors Windows", timeout=300)

# --- Informations système ---

def action_specs_systeme():
    return _run_cmd("systeminfo", "uname -a && lscpu", timeout=180)

def action_espace_disque():
    return _run_ps(
        "Get-CimInstance Win32_LogicalDisk -Filter 'DriveType=3' | Select-Object DeviceID,"
        "@{n='Taille_Go';e={[math]::Round($_.Size/1GB,1)}},@{n='Libre_Go';e={[math]::Round($_.FreeSpace/1GB,1)}} "
        "| Format-Table -AutoSize | Out-String -Width 200",
        "df -h")


# ---------------------------------------------------------------------------
# Outils portables tiers (arborescence + détection + lancement)
# ---------------------------------------------------------------------------

PORTABLE_TOOLS_DIR = os.path.join(get_base_dir(), "outils_portables")

# (nom_dossier, titre affiché, outils suggérés à y déposer)
PORTABLE_TOOLS_CATEGORIES = [
    ("01_Diagnostic_Informations_Systeme", "Diagnostic & Informations système",
     ["Sysinternals Suite (Process Explorer, Autoruns, TCPView...)", "CPU-Z", "HWiNFO", "CrystalDiskInfo"]),
    ("02_Nettoyage_Performances", "Nettoyage & Performances",
     ["WizTree", "BleachBit portable", "Autoruns (Sysinternals)"]),
    ("03_Recuperation_Donnees", "Récupération de données",
     ["TestDisk / PhotoRec", "Recuva portable", "HDDRawCopy"]),
    ("04_Reseau", "Réseau",
     ["Wireshark portable", "Advanced IP Scanner", "TCPView (Sysinternals)"]),
    ("05_Antivirus_Securite", "Antivirus & Sécurité",
     ["Malwarebytes portable", "ESET Online Scanner", "AdwCleaner"]),
    ("06_Utilitaires_Systeme", "Utilitaires système",
     ["Rufus", "7-Zip portable", "NirSoft ProduKey / WirelessKeyView"]),
]

EXECUTABLE_EXTENSIONS = (".exe", ".bat", ".cmd", ".com")


def ensure_portable_tools_structure():
    """Crée l'arborescence de dossiers pour les outils portables (une seule fois),
    avec un README expliquant quoi déposer dans chaque catégorie."""
    os.makedirs(PORTABLE_TOOLS_DIR, exist_ok=True)
    for folder_name, title, suggestions in PORTABLE_TOOLS_CATEGORIES:
        folder_path = os.path.join(PORTABLE_TOOLS_DIR, folder_name)
        os.makedirs(folder_path, exist_ok=True)
        readme_path = os.path.join(folder_path, "LISEZMOI.txt")
        if not os.path.exists(readme_path):
            content = (
                f"{tr(title)}\n" + "=" * len(tr(title)) + "\n\n"
                + tr("Déposez ici les exécutables (.exe) des outils portables suivants (téléchargés séparément) :")
                + "\n\n" + "\n".join(f"  - {s}" for s in suggestions) + "\n\n"
                + tr("Chaque .exe placé dans ce dossier apparaîtra automatiquement comme un bouton dans "
                     "l'onglet Maintenance > Outils portables du logiciel.") + "\n"
            )
            try:
                with open(readme_path, "w", encoding="utf-8") as f:
                    f.write(content)
            except OSError:
                pass


def scan_portable_tools():
    """Retourne {categorie_titre: [(nom_fichier, chemin_complet), ...]} pour les
    exécutables trouvés dans l'arborescence outils_portables."""
    result = {}
    for folder_name, title, _ in PORTABLE_TOOLS_CATEGORIES:
        folder_path = os.path.join(PORTABLE_TOOLS_DIR, folder_name)
        found = []
        if os.path.isdir(folder_path):
            for entry in sorted(os.listdir(folder_path)):
                full_path = os.path.join(folder_path, entry)
                if os.path.isfile(full_path) and entry.lower().endswith(EXECUTABLE_EXTENSIONS):
                    found.append((entry, full_path))
        result[title] = found
    return result


def launch_portable_tool(path):
    """Lance un exécutable portable (non bloquant). Retourne (succès, message)."""
    try:
        if platform.system() == "Windows":
            os.startfile(path)
        else:
            subprocess.Popen([path], cwd=os.path.dirname(path))
        return True, tr("Lancé : {name}", name=os.path.basename(path))
    except Exception as e:
        return False, tr("Erreur au lancement de {name} : {err}", name=os.path.basename(path), err=e)



# Une seule invocation PowerShell (au lieu d'une dizaine) renvoie toutes les infos matériel en JSON.
_PC_INFO_PS = (
    "[Console]::OutputEncoding = [System.Text.Encoding]::UTF8; "
    "$os = Get-CimInstance Win32_OperatingSystem; $cs = Get-CimInstance Win32_ComputerSystem; "
    "$bios = Get-CimInstance Win32_BIOS; $bb = Get-CimInstance Win32_BaseBoard; "
    "$cpu = Get-CimInstance Win32_Processor | Select-Object -First 1; "
    "$gpu = (Get-CimInstance Win32_VideoController | ForEach-Object { $_.Name }) -join ' / '; "
    "$route = Get-NetRoute -DestinationPrefix '0.0.0.0/0' -ErrorAction SilentlyContinue "
    "| Sort-Object RouteMetric | Select-Object -First 1; "
    "$dns = ''; if ($route) { $dns = (Get-DnsClientServerAddress -InterfaceIndex $route.InterfaceIndex "
    "-AddressFamily IPv4 -ErrorAction SilentlyContinue).ServerAddresses -join ', ' }; "
    "[PSCustomObject]@{ caption = $os.Caption; build = $os.BuildNumber; serial = $bios.SerialNumber; "
    "manufacturer = $cs.Manufacturer; model = $cs.Model; board = $bb.Product; bios = $bios.SMBIOSBIOSVersion; "
    "cpu = $cpu.Name; gpu = $gpu; gateway = $route.NextHop; iface = $route.InterfaceAlias; dns = $dns } "
    "| ConvertTo-Json -Compress"
)

# Numéros de série « bidon » laissés par certains constructeurs / cartes mères d'assemblage
_JUNK_SERIALS = {"", "0", "none", "n/a", "na", "default string", "system serial number", "not specified",
                 "to be filled by o.e.m.", "to be filled by oem", "123456789", "serial number", "oem"}


def _clean_serial(value):
    value = (value or "").strip()
    return "" if value.lower() in _JUNK_SERIALS else value


def _detect_windows_info():
    """Infos matériel Windows via UN seul appel PowerShell. Retourne un dict (vide en cas d'échec)."""
    ok, out = _execute(_ps_args(_PC_INFO_PS), False, 90, encoding="utf-8", track=False)
    start, end = out.find("{"), out.rfind("}")
    if start == -1 or end == -1:
        return {}
    try:
        data = json.loads(out[start:end + 1])
        return data if isinstance(data, dict) else {}
    except ValueError:
        return {}


def get_local_pc_info():
    """Détecte les caractéristiques de l'ordinateur local. Retourne un dict.
    (Peut prendre quelques secondes sous Windows : à appeler depuis un thread.)"""
    info = {
        # Système
        "hostname": platform.node() or "",
        "os": f"{platform.system()} {platform.release()}".strip(),
        "os_version": platform.version() or "",
        "windows_edition": "",
        "windows_build": "",
        "utilisateur": "",
        "uptime": "",
        # Matériel
        "processeur": platform.processor() or "",
        "architecture": platform.machine() or "",
        "coeurs_physiques": "",
        "coeurs_logiques": "",
        "ram_go": "",
        "carte_mere": "",
        "fabricant": "",
        "modele_pc": "",
        "bios_version": "",
        "gpu": "",
        "numero_serie": "",
        # Réseau
        "adresse_ip": "",
        "adresse_ipv6": "",
        "adresse_mac": "",
        "carte_reseau": "",
        "type_connexion": "",
        "masque_sous_reseau": "",
        "passerelle": "",
        "serveurs_dns": "",
        "vitesse_liaison": "",
        "ssid_wifi": "",
        "toutes_interfaces": "",
        # Stockage (résumé + détail par disque)
        "disque_total_go": "",
        "disque_libre_go": "",
        "disques_detail": "",
    }

    try:
        import getpass
        info["utilisateur"] = getpass.getuser()
    except Exception:
        pass

    # --- Windows : matériel, OS, passerelle, DNS (un seul appel PowerShell) ---
    win = _detect_windows_info() if IS_WINDOWS else {}
    if win:
        caption = (win.get("caption") or "").strip()
        if caption:
            info["windows_edition"] = caption
            info["os"] = caption.replace("Microsoft ", "").strip()   # ex. « Windows 11 Professionnel »
        info["windows_build"] = str(win.get("build") or "")
        info["fabricant"] = (win.get("manufacturer") or "").strip()
        info["modele_pc"] = (win.get("model") or "").strip()
        info["carte_mere"] = (win.get("board") or "").strip()
        info["bios_version"] = (win.get("bios") or "").strip()
        info["gpu"] = (win.get("gpu") or "").strip()
        info["numero_serie"] = _clean_serial(win.get("serial"))
        info["passerelle"] = (win.get("gateway") or "").strip()
        info["serveurs_dns"] = (win.get("dns") or "").strip()
        cpu_name = re.sub(r"\s+", " ", (win.get("cpu") or "").strip())
        if cpu_name:
            info["processeur"] = cpu_name   # nom commercial (et non « Intel64 Family 6 Model... »)
    if IS_WINDOWS and not info["windows_build"]:
        info["windows_build"] = platform.version().split(".")[-1] if platform.version() else ""
    if IS_WINDOWS and info["windows_build"].isdigit() and int(info["windows_build"]) >= 22000 \
            and info["os"].strip().endswith(" 10"):
        info["os"] = info["os"].strip()[:-2] + "11"   # platform.release() renvoie parfois « 10 » sur Windows 11

    if PSUTIL_AVAILABLE:
        try:
            info["ram_go"] = round(psutil.virtual_memory().total / (1024 ** 3), 1)
        except Exception:
            pass
        try:
            info["coeurs_physiques"] = psutil.cpu_count(logical=False) or ""
            info["coeurs_logiques"] = psutil.cpu_count(logical=True) or ""
        except Exception:
            pass
        try:
            disk = psutil.disk_usage(os.path.abspath(os.sep))
            info["disque_total_go"] = round(disk.total / (1024 ** 3), 1)
            info["disque_libre_go"] = round(disk.free / (1024 ** 3), 1)
        except Exception:
            pass
        try:
            lignes = []
            for part in psutil.disk_partitions(all=False):
                try:
                    u = psutil.disk_usage(part.mountpoint)
                    lignes.append(tr("{device} ({mount}) : {total} Go total, {free} Go libres",
                                     device=part.device, mount=part.mountpoint,
                                     total=round(u.total / (1024 ** 3), 1), free=round(u.free / (1024 ** 3), 1)))
                except (PermissionError, OSError):
                    continue
            info["disques_detail"] = "\n".join(lignes)
        except Exception:
            pass
        try:
            uptime_s = datetime.now().timestamp() - psutil.boot_time()
            h = int(uptime_s // 3600)
            m = int((uptime_s % 3600) // 60)
            info["uptime"] = f"{h} h {m} min"
        except Exception:
            pass

        # --- Réseau : toutes les interfaces ; l'interface « principale » est celle de la route par défaut ---
        try:
            addrs = psutil.net_if_addrs()
            stats = psutil.net_if_stats()
            interfaces_lignes = []
            candidates = []
            for iface, addr_list in addrs.items():
                v4 = [a for a in addr_list if a.family.name == "AF_INET" and not a.address.startswith("127.")]
                ip = v4[0].address if v4 else None
                mask = v4[0].netmask if v4 else None
                v6 = [a.address.split("%")[0] for a in addr_list
                      if a.family.name == "AF_INET6" and not a.address.startswith("::1")]
                ipv6 = next((x for x in v6 if not x.lower().startswith("fe80")), v6[0] if v6 else None)
                mac = next((a.address for a in addr_list if a.family.name in ("AF_LINK", "AF_PACKET")
                            and a.address not in ("", "00:00:00:00:00:00")), None)
                st = stats.get(iface)
                is_up = st.isup if st else False
                speed = f"{st.speed} Mbps" if st and st.speed else ""
                if ip or ipv6:
                    statut = tr("actif") if is_up else tr("inactif")
                    interfaces_lignes.append(
                        f"{iface} ({statut}){' — ' + speed if speed else ''} : "
                        f"IPv4 {ip or '—'}{' / IPv6 ' + ipv6 if ipv6 else ''}{' / MAC ' + mac if mac else ''}")
                if ip:
                    candidates.append({"iface": iface, "ip": ip, "ipv6": ipv6, "mask": mask,
                                       "mac": mac, "speed": speed, "up": is_up})
            main = None
            default_iface = (win.get("iface") or "").strip()
            if default_iface:
                main = next((c for c in candidates if c["iface"] == default_iface), None)
            if main is None:   # repli : première interface active avec une vraie adresse (pas 169.254.x.x)
                main = next((c for c in candidates if c["up"] and not c["ip"].startswith("169.254.")), None) \
                    or next((c for c in candidates if not c["ip"].startswith("169.254.")), None) \
                    or (candidates[0] if candidates else None)
            if main:
                low = main["iface"].lower()
                info["adresse_ip"] = main["ip"]
                info["adresse_ipv6"] = main["ipv6"] or ""
                info["carte_reseau"] = main["iface"]
                info["masque_sous_reseau"] = main["mask"] or ""
                info["adresse_mac"] = main["mac"] or ""
                info["vitesse_liaison"] = main["speed"]
                if "wi-fi" in low or "wifi" in low or "wlan" in low or low.startswith("wl"):
                    info["type_connexion"] = "Wi-Fi"
                elif "eth" in low or low.startswith("en"):
                    info["type_connexion"] = "Ethernet"
                else:
                    info["type_connexion"] = main["iface"]
            info["toutes_interfaces"] = "\n".join(interfaces_lignes)
        except Exception:
            pass

    # --- SSID Wi-Fi actuel (si connecté en Wi-Fi) ---
    if IS_WINDOWS:
        ok, wifi_output = _execute("netsh wlan show interfaces", True, 15, track=False)
        if ok:
            for line in wifi_output.splitlines():
                if line.strip().startswith("SSID") and "BSSID" not in line:
                    info["ssid_wifi"] = line.split(":", 1)[-1].strip()
                    break

    return info


# --- Logiciels installés (lus dans le registre : instantané, contrairement à « wmic product ») ---

def _read_windows_installed_software():
    import winreg
    uninstall = r"SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall"
    sources = [
        (winreg.HKEY_LOCAL_MACHINE, winreg.KEY_WOW64_64KEY),
        (winreg.HKEY_LOCAL_MACHINE, winreg.KEY_WOW64_32KEY),
        (winreg.HKEY_CURRENT_USER, 0),
    ]
    found = {}
    for root, flag in sources:
        try:
            key = winreg.OpenKey(root, uninstall, 0, winreg.KEY_READ | flag)
        except OSError:
            continue
        with key:
            for i in range(winreg.QueryInfoKey(key)[0]):
                try:
                    sub_name = winreg.EnumKey(key, i)
                    with winreg.OpenKey(key, sub_name) as sub:
                        def val(name):
                            try:
                                return winreg.QueryValueEx(sub, name)[0]
                            except OSError:
                                return None
                        name = val("DisplayName")
                        if not name or val("SystemComponent") == 1 or val("ParentKeyName"):
                            continue
                        name = str(name).strip()
                        version = str(val("DisplayVersion") or "").strip()
                        publisher = str(val("Publisher") or "").strip()
                        found[(name.lower(), version)] = (name, version, publisher)
                except OSError:
                    continue
    return sorted(found.values(), key=lambda x: x[0].lower())


def action_liste_logiciels():
    if IS_WINDOWS:
        try:
            items = _read_windows_installed_software()
        except Exception as e:
            return False, tr("Erreur de lecture du registre : {err}", err=e)
        if not items:
            return True, tr("(aucun logiciel trouvé)")
        lignes = [tr("{n} logiciel(s) installé(s) :", n=len(items)), ""]
        for name, version, publisher in items:
            lignes.append(f"{name}" + (f"  —  {version}" if version else "") + (f"  ({publisher})" if publisher else ""))
        return True, "\n".join(lignes)
    return _run_cmd("dpkg -l 2>/dev/null | tail -n +6 | awk '{print $2, $3}' || rpm -qa", timeout=60)


MAINTENANCE_ACTIONS = [
    ("Réseau", [
        ("Vider le cache DNS", action_vider_cache_dns, False),
        ("Réinitialiser la configuration IP", action_reset_ip, True),
        ("Afficher les infos réseau", action_infos_reseau, False),
        ("Réinitialiser Winsock", action_reset_winsock, True),
        ("Réinitialiser la pile TCP/IP", action_reset_tcpip, True),
        ("Tester la connectivité Internet", action_test_connectivite, False),
        ("Afficher les connexions actives", action_connexions_actives, False),
        ("Lister les réseaux Wi-Fi enregistrés", action_reseaux_wifi_enregistres, False),
    ]),
    ("Système", [
        ("Vider les fichiers temporaires", action_vider_temp, True),
        ("Vider la corbeille", action_vider_corbeille, True),
        ("Redémarrer l'explorateur Windows", action_redemarrer_explorer, True),
        ("Vérifier l'intégrité système (SFC)", action_sfc_scan, True),
        ("Réparer l'image Windows (DISM)", action_dism_restore, True),
        ("Créer un point de restauration", action_point_restauration, True),
        ("Lister les services (état)", action_liste_services, False),
        ("Redémarrer le spouleur d'impression", action_redemarrer_spouleur, True),
        ("Vider le cache Windows Update", action_vider_cache_windows_update, True),
    ]),
    ("Performances / Maintenance", [
        ("Nettoyage disque", action_nettoyage_disque, True),
        ("Défragmenter / optimiser le disque", action_defrag, True),
        ("Lister les programmes au démarrage", action_programmes_demarrage, False),
        ("Top processus (CPU/RAM)", action_top_processus, False),
        ("Vider le cache des miniatures", action_vider_cache_miniatures, True),
    ]),
    ("Sécurité", [
        ("Analyse Windows Defender rapide", action_defender_scan, False),
        ("Vérifier les mises à jour Windows", action_windows_update_check, False),
        ("État du pare-feu", action_etat_parefeu, False),
        ("Lister les comptes utilisateurs", action_comptes_utilisateurs, False),
        ("Tâches planifiées au démarrage", action_programmes_admin_demarrage, False),
    ]),
    ("Diagnostic avancé", [
        ("Journal des événements (erreurs)", action_journal_evenements_erreurs, False),
        ("Santé des disques (S.M.A.R.T.)", action_sante_disque_smart, False),
        ("Rapport de fiabilité système", action_rapport_fiabilite, False),
    ]),
    ("Applications", [
        ("Réparer le Windows Store", action_reparer_windows_store, True),
        ("Vider le cache des navigateurs", action_vider_cache_navigateurs, True),
    ]),
    ("Informations système", [
        ("Afficher les spécifications système", action_specs_systeme, False),
        ("Espace disque restant", action_espace_disque, False),
    ]),
]


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        set_language(saved_language() or detect_system_language())   # avant toute construction d'écran
        global UI_SCALE
        dpi = detect_system_dpi()
        UI_SCALE = min(max(dpi / 96.0, 1.0), 3.0)
        if dpi != 96:
            self.tk.call("tk", "scaling", dpi / 72.0)   # les polices (en points) suivent le zoom de l'écran
        self._set_window_title()
        self.geometry(f"{px(440)}x{px(300)}")
        self.minsize(px(400), px(280))
        self.resizable(False, False)
        self.configure(bg=COLORS["bg"])
        self._apply_style()
        self._load_logo_images()

        self._login_attempts = 0
        self._abort = False
        self._action_running = False
        self._action_buttons = []
        self._pc_info_loading = False
        self._pc_info_loaded = False
        self._current_pc_info = None
        self._console_dirty = False
        self._software_listed = False
        self._screen = "login"

        if config_is_corrupt():
            # Ne jamais laisser « recréer » un mot de passe par erreur si le fichier est simplement abîmé.
            messagebox.showerror(
                APP_NAME,
                "Le fichier config.json (mot de passe) est illisible ou endommagé.\n\n"
                "Pour repartir sur un nouveau mot de passe, supprimez ou renommez ce fichier puis relancez "
                "le logiciel (vos données dans parc.db ne sont pas affectées).")
            self._abort = True
            self.destroy()
            return
        if has_password_configured():
            self._show_login_screen()
        else:
            self._show_create_password_screen()

    def _set_window_title(self):
        self.title(f"{APP_NAME} — {tr(PRODUCT_NAME)} v{APP_VERSION}")

    def report_callback_exception(self, exc_type, exc_value, exc_traceback):
        """Intercepte toute erreur survenant dans un gestionnaire d'événement (bouton, etc.)
        et l'affiche visiblement, au lieu de la laisser disparaître silencieusement
        (important en double-clic, où il n'y a pas de console pour voir l'erreur)."""
        import traceback
        tb_text = "".join(traceback.format_exception(exc_type, exc_value, exc_traceback))

        # Journalise dans un fichier à côté du script, pour pouvoir le renvoyer en cas de bug
        try:
            log_path = os.path.join(get_base_dir(), "erreurs.log")
            with open(log_path, "a", encoding="utf-8") as f:
                f.write(f"\n--- {datetime.now().strftime('%Y-%m-%d %H:%M:%S')} ---\n{tb_text}")
        except OSError:
            pass

        try:
            messagebox.showerror(
                APP_NAME,
                tr("Une erreur inattendue s'est produite :\n\n{type} : {err}\n\n"
                   "Détails enregistrés dans le fichier erreurs.log (à côté du logiciel).\n"
                   "Vous pouvez copier ce message ou envoyer erreurs.log pour obtenir de l'aide.",
                   type=exc_type.__name__, err=exc_value)
            )
        except Exception:
            pass

    def _load_logo_images(self):
        """Charge le logo pour l'icône de fenêtre et les bandeaux titre (garde une référence sur self)."""
        self._logo_icon_img = None
        self._logo_small_img = None
        if not PIL_AVAILABLE:
            return
        try:
            icon_img = get_logo_pil_image("icon", max_size=(px(64), px(64)))
            self._logo_icon_img = ImageTk.PhotoImage(icon_img)
            self.iconphoto(True, self._logo_icon_img)
        except Exception:
            pass
        try:   # petite icône du bandeau d'en-tête
            self._logo_small_img = ImageTk.PhotoImage(get_logo_pil_image("icon", max_size=(px(28), px(28))))
        except Exception:
            pass

    def _brand_font(self, size):
        """Police étroite et grasse proche de celle du logo (Bahnschrift, livrée avec Windows 10/11)."""
        families = set(tkfont.families(self))
        if "Bahnschrift SemiBold Condensed" in families:
            return ("Bahnschrift SemiBold Condensed", size)
        if "Bahnschrift" in families:
            return ("Bahnschrift", size, "bold")
        return ("Segoe UI", size, "bold")

    def _make_header(self, parent, anchor="w"):
        """Bandeau titre discret : petite icône + « O&O » + nom du logiciel (fond vert de la charte)."""
        bg = COLORS["bg_dark"]
        header = tk.Frame(parent, bg=bg)
        header.pack(fill="x", side="top")
        centered = anchor == "center"
        inner = tk.Frame(header, bg=bg)
        inner.pack(anchor="center" if centered else "w", padx=px(14), pady=px(8 if centered else 6))
        brand = tk.Frame(inner, bg=bg)
        brand.pack(side="top" if centered else "left")
        if self._logo_small_img:
            tk.Label(brand, image=self._logo_small_img, bg=bg).pack(side="left", padx=(0, px(8)))
        tk.Label(brand, text=BRAND_SHORT, bg=bg, fg="#f4f7f4", font=self._brand_font(16)).pack(side="left")
        if centered:
            tk.Label(inner, text=tr(PRODUCT_NAME), bg=bg, fg="#bfe3cf", font=("Segoe UI", 9)).pack(
                side="top", pady=(px(4), 0))
        else:
            tk.Frame(inner, bg="#4d7d66", width=1, height=px(22)).pack(side="left", padx=px(12))
            tk.Label(inner, text=tr(PRODUCT_NAME), bg=bg, fg="#bfe3cf", font=("Segoe UI", 10)).pack(side="left")
        return header

    def _apply_style(self):
        style = ttk.Style(self)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass

        style.configure(".", background=COLORS["bg"], foreground=COLORS["text"],
                         font=("Segoe UI", 10))
        style.configure("TFrame", background=COLORS["bg"])
        style.configure("TLabel", background=COLORS["bg"], foreground=COLORS["text"])
        style.configure("TLabelframe", background=COLORS["bg"], foreground=COLORS["text"])
        style.configure("TLabelframe.Label", background=COLORS["bg"], foreground=COLORS["text"],
                         font=("Segoe UI", 10, "bold"))

        style.configure("TButton", padding=(px(10), px(6)), background=COLORS["primary"],
                         foreground="white", borderwidth=0, font=("Segoe UI", 9, "bold"))
        style.map("TButton",
                  background=[("active", COLORS["primary_dark"]), ("disabled", COLORS["border"])],
                  foreground=[("disabled", COLORS["text_muted"])])

        style.configure("Secondary.TButton", background=COLORS["card_bg"], foreground=COLORS["text"],
                         bordercolor=COLORS["border"], borderwidth=1)
        style.map("Secondary.TButton", background=[("active", COLORS["row_alt"])])

        style.configure("Danger.TButton", background=COLORS["danger"], foreground="white")
        style.map("Danger.TButton", background=[("active", "#b91c1c")])
        style.configure("Success.TButton", background=COLORS["success"], foreground="white")
        style.map("Success.TButton", background=[("active", "#15803d")])

        style.configure("TEntry", fieldbackground="white", padding=px(5))
        style.configure("TCombobox", fieldbackground="white", padding=px(4))

        style.configure("TNotebook", background=COLORS["bg"], borderwidth=0, tabmargins=(px(2), px(5), px(2), 0))
        style.configure("TNotebook.Tab", padding=(px(16), px(8)), font=("Segoe UI", 10, "bold"),
                         background=COLORS["row_alt"], foreground=COLORS["text_muted"])
        style.map("TNotebook.Tab",
                  background=[("selected", COLORS["card_bg"])],
                  foreground=[("selected", COLORS["primary"])])

        style.configure("Treeview", background="white", fieldbackground="white",
                         foreground=COLORS["text"], rowheight=px(26), borderwidth=0)
        style.configure("Treeview.Heading", background=COLORS["bg_dark"], foreground="white",
                         font=("Segoe UI", 9, "bold"), padding=(px(6), px(6)))
        style.map("Treeview.Heading", background=[("active", COLORS["primary_dark"])])
        style.map("Treeview", background=[("selected", COLORS["primary"])],
                  foreground=[("selected", "white")])

        style.configure("Header.TLabel", background=COLORS["bg_dark"], foreground="white",
                         font=("Segoe UI", 14, "bold"), padding=(px(15), px(12)))
        style.configure("StatusBar.TLabel", background=COLORS["bg_dark"], foreground="white",
                         padding=(px(8), px(4)))
        style.configure("CardTitle.TLabel", font=("Segoe UI", 10, "bold"), foreground=COLORS["primary"])
        for scrollbar_style in ("Vertical.TScrollbar", "Horizontal.TScrollbar"):
            style.configure(scrollbar_style, arrowsize=px(14))   # barres de défilement à la bonne épaisseur

    # --- Écrans d'authentification (intégrés à la fenêtre principale) ---

    def _clear_window(self):
        for widget in self.winfo_children():
            widget.destroy()

    def _fit_window_to_content(self, min_w=None, min_h=None):
        """Adapte la fenêtre de démarrage à son contenu : le bouton et les messages d'erreur ne sont jamais coupés
        (quel que soit le zoom de Windows ou la police)."""
        self.update_idletasks()
        width = max(min_w or px(440), self.winfo_reqwidth())
        height = max(min_h or px(300), self.winfo_reqheight())
        self.minsize(width, height)
        self.geometry(f"{width}x{height}")

    def _make_language_selector(self, parent):
        """Liste déroulante des langues (écrans de connexion et de création du mot de passe)."""
        row = ttk.Frame(parent)
        ttk.Label(row, text="🌐").pack(side="left", padx=(0, 6))
        var = tk.StringVar(value=LANGUAGES[CURRENT_LANG])
        combo = ttk.Combobox(row, textvariable=var, values=list(LANGUAGES.values()), state="readonly", width=12)
        combo.pack(side="left")

        def changed(event=None):
            code = next((c for c, name in LANGUAGES.items() if name == var.get()), None)
            if code:
                self._change_language(code)
        combo.bind("<<ComboboxSelected>>", changed)
        return row

    def _show_login_screen(self):
        self._screen = "login"
        self._clear_window()
        self._make_header(self, anchor="center")
        frame = ttk.Frame(self, padding=25)
        frame.pack(fill="both", expand=True)

        ttk.Label(frame, text="🔒 Veuillez saisir votre mot de passe",
                  foreground=COLORS["text_muted"]).pack(pady=(10, 15))

        self.pwd_var = tk.StringVar()
        entry = ttk.Entry(frame, textvariable=self.pwd_var, show="*", width=28, justify="center")
        entry.pack(pady=5, ipady=3)
        entry.focus_set()

        self.login_error_label = ttk.Label(frame, text="", foreground=COLORS["danger"])
        self.login_error_label.pack(pady=5)

        ttk.Button(frame, text="Se connecter", command=self._try_login).pack(pady=10)
        self._make_language_selector(frame).pack(pady=(6, 0))

        entry.bind("<Return>", lambda e: self._try_login())
        self.bind("<Return>", lambda e: self._try_login())
        self._fit_window_to_content()

    def _try_login(self):
        if verify_password(self.pwd_var.get()):
            self._start_app()
        else:
            self._login_attempts += 1
            restant = 3 - self._login_attempts
            if restant <= 0:
                self.login_error_label.configure(text="Trop de tentatives. Fermeture du logiciel.")
                self.after(1500, self.destroy)
            else:
                self.login_error_label.configure(
                    text=tr("Mot de passe incorrect ({restant} essai(s) restant(s))", restant=restant))
                self.pwd_var.set("")

    def _show_create_password_screen(self):
        self._screen = "create"
        self._clear_window()
        self._make_header(self, anchor="center")
        frame = ttk.Frame(self, padding=25)
        frame.pack(fill="both", expand=True)

        ttk.Label(frame, text="✨ Première utilisation", font=("Segoe UI", 12, "bold")).pack(pady=(10, 2))
        ttk.Label(frame, text="Définissez un mot de passe de démarrage",
                  foreground=COLORS["text_muted"]).pack(pady=(0, 15))

        ttk.Label(frame, text="Nouveau mot de passe :").pack()
        self.new_pwd_var = tk.StringVar()
        entry1 = ttk.Entry(frame, textvariable=self.new_pwd_var, show="*", width=28, justify="center")
        entry1.pack(pady=4)
        entry1.focus_set()

        ttk.Label(frame, text="Confirmation :").pack()
        self.new_pwd_confirm_var = tk.StringVar()
        entry2 = ttk.Entry(frame, textvariable=self.new_pwd_confirm_var, show="*", width=28, justify="center")
        entry2.pack(pady=4)

        self.create_error_label = ttk.Label(frame, text="", foreground="red")
        self.create_error_label.pack(pady=5)

        ttk.Button(frame, text="Valider", command=self._try_create_password).pack(pady=10)
        self._make_language_selector(frame).pack(pady=(6, 0))

        # Entrée dans le 1er champ : on passe à la confirmation (au lieu d'afficher une erreur inutile)
        entry1.bind("<Return>", lambda e: (entry2.focus_set(), "break")[1])
        entry2.bind("<Return>", lambda e: self._try_create_password())
        self.bind("<Return>", lambda e: self._try_create_password())
        self._fit_window_to_content()

    def _try_create_password(self):
        pwd = self.new_pwd_var.get()
        confirm = self.new_pwd_confirm_var.get()
        if not pwd:
            self.create_error_label.configure(text="Le mot de passe ne peut pas être vide.")
            return
        if pwd != confirm:
            self.create_error_label.configure(text="Les mots de passe ne correspondent pas.")
            return
        set_password(pwd)
        save_language(CURRENT_LANG)   # mémorise aussi la langue détectée ou choisie au premier lancement
        self._start_app()

    def _start_app(self):
        """Authentification réussie : construit l'application principale."""
        self.unbind("<Return>")
        self._screen = "app"
        self._clear_window()
        self.resizable(True, True)
        # Taille « à 100 % » convertie au zoom de l'écran, sans jamais dépasser l'écran
        self.geometry(f"{min(px(1100), self.winfo_screenwidth() - 40)}x{min(px(650), self.winfo_screenheight() - 90)}")
        self.minsize(min(px(900), self.winfo_screenwidth() - 40), min(px(550), self.winfo_screenheight() - 90))

        self.db = Database(DB_PATH)
        try:
            self.db.auto_backup_daily()   # une copie automatique par jour dans sauvegardes/ (10 conservées)
        except Exception:
            pass
        ensure_portable_tools_structure()

        self._build_menu()
        self._build_ui()
        self._refresh_all()   # l'onglet Accueil (affiché en premier) résume garanties et échéances

    # --- Construction de l'interface ---

    def _build_menu(self):
        menubar = tk.Menu(self)

        fichier_menu = tk.Menu(menubar, tearoff=0)
        fichier_menu.add_command(label="Sauvegarder (base + photos)...", command=self._backup_db)
        fichier_menu.add_command(label="Ouvrir le dossier des sauvegardes automatiques", command=self._open_backup_folder)
        fichier_menu.add_command(label="Changer le mot de passe...", command=self._change_password)
        fichier_menu.add_separator()
        fichier_menu.add_command(label="Quitter", command=self.destroy)
        menubar.add_cascade(label="Fichier", menu=fichier_menu)

        export_menu = tk.Menu(menubar, tearoff=0)
        export_menu.add_command(label="Exporter les clients (CSV)", command=lambda: self._export_csv("clients"))
        export_menu.add_command(label="Exporter les machines (CSV)", command=lambda: self._export_csv("machines"))
        export_menu.add_command(label="Exporter les interventions (CSV)", command=lambda: self._export_csv("interventions"))
        export_menu.add_command(label="Exporter les contrats (CSV)", command=lambda: self._export_csv("contrats"))
        export_menu.add_command(label="Exporter le planning (CSV)", command=lambda: self._export_csv("taches"))
        menubar.add_cascade(label="Export", menu=export_menu)

        self._lang_var = tk.StringVar(value=CURRENT_LANG)
        langue_menu = tk.Menu(menubar, tearoff=0)
        for code, name in LANGUAGES.items():
            langue_menu.add_radiobutton(label=name, value=code, variable=self._lang_var,
                                        command=lambda c=code: self._change_language(c))
        menubar.add_cascade(label="🌐 Langue", menu=langue_menu)

        aide_menu = tk.Menu(menubar, tearoff=0)
        aide_menu.add_command(label="À propos", command=self._show_about)
        menubar.add_cascade(label="Aide", menu=aide_menu)

        self.config(menu=menubar)

    def _build_ui(self):
        self._make_header(self, anchor="w")

        # Barre de statut : placée avant les onglets pour rester visible même dans une petite fenêtre
        self.status_var = tk.StringVar(value=tr("Prêt."))
        status_bar = ttk.Label(self, textvariable=self.status_var, style="StatusBar.TLabel", anchor="w")
        status_bar.pack(fill="x", side="bottom")

        self.notebook = ttk.Notebook(self)
        self.notebook.pack(fill="both", expand=True, padx=10, pady=10)
        self.notebook.bind("<<NotebookTabChanged>>", self._on_tab_changed)

        self.tab_accueil = ttk.Frame(self.notebook)
        self.tab_clients = ttk.Frame(self.notebook)
        self.tab_machines = ttk.Frame(self.notebook)
        self.tab_interventions = ttk.Frame(self.notebook)
        self.tab_planning = ttk.Frame(self.notebook)
        self.tab_contrats = ttk.Frame(self.notebook)
        self.tab_maintenance = ttk.Frame(self.notebook)
        self.tab_infos_pc = ttk.Frame(self.notebook)

        self.notebook.add(self.tab_accueil, text="🏠 Accueil")
        self.notebook.add(self.tab_clients, text="👥 Clients")
        self.notebook.add(self.tab_machines, text="🖥️ Machines")
        self.notebook.add(self.tab_interventions, text="🛠️ Interventions")
        self.notebook.add(self.tab_planning, text="📅 Planning")
        self.notebook.add(self.tab_contrats, text="📄 Contrats")
        self.notebook.add(self.tab_maintenance, text="🧰 Maintenance")
        self.notebook.add(self.tab_infos_pc, text="💻 Infos PC")

        self._build_tab_clients()
        self._build_tab_machines()
        self._build_tab_interventions()
        self._build_tab_planning()
        self._build_tab_contrats()
        self._build_tab_maintenance()
        self._build_tab_infos_pc()
        self._build_tab_accueil()   # en dernier : ses tuiles mènent vers les autres onglets

    def _change_language(self, code):
        """Change la langue sans redémarrer : mémorise le choix, puis reconstruit l'écran courant."""
        if code == CURRENT_LANG or code not in LANGUAGES:
            return
        if self._screen == "app" and (self._action_running or self._pc_info_loading):
            self._lang_var.set(CURRENT_LANG)
            messagebox.showinfo(APP_NAME, "Une opération est en cours : changez de langue une fois qu'elle est terminée.")
            return
        set_language(code)
        save_language(code)
        self._set_window_title()
        if self._screen == "login":
            self._show_login_screen()
        elif self._screen == "create":
            self._show_create_password_screen()
        else:
            self._rebuild_ui()

    def _rebuild_ui(self):
        """Reconstruit l'application dans la nouvelle langue en conservant l'onglet, la console et la liste des logiciels."""
        try:
            tab_index = self.notebook.index(self.notebook.select())
        except tk.TclError:
            tab_index = 0
        console_text = self.maintenance_console.get("1.0", "end-1c") if self._console_dirty else None
        software_text = self.pc_software_text.get("1.0", "end-1c") if self._software_listed else None

        self.config(menu="")
        self._action_buttons = []
        self._clear_window()
        self._build_menu()
        self._build_ui()
        self._refresh_all()
        if console_text is not None:
            self._set_readonly_text(self.maintenance_console, console_text)
            self.maintenance_console.see("end")
        if software_text is not None:
            self._set_readonly_text(self.pc_software_text, software_text)
        if self._current_pc_info:
            self._pc_info_loaded = True
            self._apply_pc_info(self._current_pc_info)
        self.notebook.select(tab_index)

    def _status(self, text, **kw):
        self.status_var.set(tr(text, **kw))

    def _on_tab_changed(self, event=None):
        """Les infos PC (plusieurs secondes sous Windows) ne sont détectées qu'à la première ouverture de l'onglet."""
        try:
            if self.notebook.select() == str(self.tab_infos_pc) and not self._pc_info_loaded:
                self._refresh_pc_info()
        except tk.TclError:
            pass

    # --- Onglet Clients ---

    def _build_tab_clients(self):
        top = ttk.Frame(self.tab_clients)
        top.pack(fill="x", padx=8, pady=8)

        ttk.Label(top, text="Recherche :").pack(side="left")
        self.client_search_var = tk.StringVar()
        entry = ttk.Entry(top, textvariable=self.client_search_var, width=30)
        entry.pack(side="left", padx=5)
        entry.bind("<KeyRelease>", lambda e: self._refresh_clients())

        ttk.Button(top, text="Nouveau client", command=self._add_client).pack(side="left", padx=10)
        ttk.Button(top, text="Modifier", command=self._edit_client).pack(side="left", padx=5)
        ttk.Button(top, text="Supprimer", command=self._delete_client).pack(side="left", padx=5)
        ttk.Button(top, text="Fiche PDF", command=self._export_client_pdf).pack(side="left", padx=5)

        columns = ("nom", "contact", "telephone", "email", "adresse")
        self.tree_clients = ttk.Treeview(self.tab_clients, columns=columns, show="headings", selectmode="browse")
        headers = {"nom": "Nom / Raison sociale", "contact": "Contact", "telephone": "Téléphone",
                   "email": "Email", "adresse": "Adresse"}
        widths = {"nom": 220, "contact": 150, "telephone": 120, "email": 180, "adresse": 250}
        for col in columns:
            self.tree_clients.heading(col, text=headers[col])
            self.tree_clients.column(col, width=px(widths[col]))
        self.tree_clients.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        self.tree_clients.bind("<Double-1>", lambda e: self._edit_client())

    def _refresh_clients(self):
        for row in self.tree_clients.get_children():
            self.tree_clients.delete(row)
        clients = self.db.get_clients(self.client_search_var.get())
        for c in clients:
            self.tree_clients.insert("", "end", iid=c["id"], values=(
                c["nom"], c["contact_nom"] or "", c["telephone"] or "", c["email"] or "", c["adresse"] or ""
            ))
        self._refresh_client_filter_combo()

    def _client_fields(self):
        return [
            ("nom", "Nom / Raison sociale", "text"),
            ("contact_nom", "Nom du contact", "text"),
            ("telephone", "Téléphone", "text"),
            ("email", "Email", "text"),
            ("adresse", "Adresse", "textarea"),
            ("notes", "Notes", "textarea"),
        ]

    def _add_client(self):
        data = ask_form(self, "Nouveau client", self._client_fields())
        if data is None:
            return
        if not data["nom"]:
            messagebox.showwarning(APP_NAME, "Le nom du client est obligatoire.")
            return
        self.db.add_client(data)
        self._refresh_clients()
        self._status("Client '{nom}' ajouté.", nom=data["nom"])

    def _edit_client(self):
        sel = self.tree_clients.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Sélectionnez un client à modifier.")
            return
        client_id = int(sel[0])
        client = self.db.get_client(client_id)
        data = ask_form(self, "Modifier le client", self._client_fields(), dict(client))
        if data is None:
            return
        if not data["nom"]:
            messagebox.showwarning(APP_NAME, "Le nom du client est obligatoire.")
            return
        self.db.update_client(client_id, data)
        self._refresh_clients()
        self._refresh_machines()
        self._status("Client '{nom}' modifié.", nom=data["nom"])

    def _delete_client(self):
        sel = self.tree_clients.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Sélectionnez un client à supprimer.")
            return
        client_id = int(sel[0])
        client = self.db.get_client(client_id)
        nb_machines = len(self.db.get_machines(client_id=client_id))
        nb_contrats = len(self.db.get_contrats(client_id=client_id))
        if messagebox.askyesno(
                APP_NAME,
                tr("Supprimer le client « {nom} » ?\n\n"
                   "Seront aussi supprimés définitivement :\n"
                   "  • {nb_machines} machine(s) et toutes leurs interventions\n"
                   "  • {nb_contrats} contrat(s)\n\n"
                   "Une sauvegarde automatique de la base est faite juste avant.",
                   nom=client["nom"], nb_machines=nb_machines, nb_contrats=nb_contrats)):
            if not self._safety_backup():
                return
            photos = self.db.get_machine_photo_paths(client_id)
            self.db.delete_client(client_id)
            for photo in photos:
                self._delete_photo_file(photo)
            self._refresh_all()
            self._status("Client supprimé.")

    # --- Onglet Machines ---

    def _build_tab_machines(self):
        top = ttk.Frame(self.tab_machines)
        top.pack(fill="x", padx=8, pady=8)

        ttk.Label(top, text="Recherche :").pack(side="left")
        self.machine_search_var = tk.StringVar()
        entry = ttk.Entry(top, textvariable=self.machine_search_var, width=25)
        entry.pack(side="left", padx=5)
        entry.bind("<KeyRelease>", lambda e: self._refresh_machines())

        ttk.Label(top, text="Client :").pack(side="left", padx=(10, 0))
        self.machine_client_filter_var = tk.StringVar(value=tr("Tous"))
        self.combo_client_filter = ttk.Combobox(top, textvariable=self.machine_client_filter_var,
                                                 state="readonly", width=25)
        self.combo_client_filter.pack(side="left", padx=5)
        self.combo_client_filter.bind("<<ComboboxSelected>>", lambda e: self._refresh_machines())

        ttk.Label(top, text="Statut :").pack(side="left", padx=(10, 0))
        self.machine_statut_filter_var = tk.StringVar(value=tr("Tous"))
        combo_statut = ttk.Combobox(top, textvariable=self.machine_statut_filter_var,
                                     values=[tr("Tous")] + tr_list(STATUTS_MACHINE), state="readonly", width=15)
        combo_statut.pack(side="left", padx=5)
        combo_statut.bind("<<ComboboxSelected>>", lambda e: self._refresh_machines())

        ttk.Button(top, text="Nouvelle machine", command=self._add_machine).pack(side="left", padx=10)
        ttk.Button(top, text="Modifier", command=self._edit_machine).pack(side="left", padx=5)
        ttk.Button(top, text="Supprimer", command=self._delete_machine).pack(side="left", padx=5)

        # Zone principale : tableau à gauche, aperçu photo à droite (créés directement
        # dans leur conteneur final, sans passer par pack(in_=...) qui peut mal s'afficher
        # sur certaines configurations Windows)
        body = ttk.Frame(self.tab_machines)
        body.pack(fill="both", expand=True, padx=8, pady=(0, 8))

        columns = ("client", "type", "marque_modele", "num_serie", "fin_garantie", "statut")
        self.tree_machines = ttk.Treeview(body, columns=columns, show="headings", selectmode="browse")
        headers = {"client": "Client", "type": "Type", "marque_modele": "Marque / Modèle",
                   "num_serie": "N° de série", "fin_garantie": "Fin garantie", "statut": "Statut"}
        widths = {"client": 180, "type": 100, "marque_modele": 200, "num_serie": 150,
                  "fin_garantie": 110, "statut": 120}
        for col in columns:
            self.tree_machines.heading(col, text=headers[col])
            self.tree_machines.column(col, width=px(widths[col]))

        self.tree_machines.pack(side="left", fill="both", expand=True)
        self.tree_machines.bind("<Double-1>", lambda e: self._edit_machine())
        self.tree_machines.bind("<<TreeviewSelect>>", lambda e: self._update_photo_preview())

        preview_frame = ttk.LabelFrame(body, text="Photo", width=px(200))
        preview_frame.pack(side="left", fill="y", padx=(8, 0))
        preview_frame.pack_propagate(False)
        self.photo_preview_label = ttk.Label(preview_frame, text="(aucune sélection)",
                                              anchor="center", justify="center")
        self.photo_preview_label.pack(fill="both", expand=True, padx=5, pady=5)
        self._photo_image_ref = None  # garde une référence pour éviter le garbage collection

        self.tree_machines.tag_configure("panne", background="#ffe0e0")
        self.tree_machines.tag_configure("reparation", background="#fff4d6")

    def _update_photo_preview(self):
        sel = self.tree_machines.selection()
        if not sel:
            self.photo_preview_label.configure(image="", text="(aucune sélection)")
            self._photo_image_ref = None
            return
        machine_id = int(sel[0])
        machine = self.db.get_machine(machine_id)
        photo_path = machine["photo_path"] if "photo_path" in machine.keys() else ""
        if not photo_path:
            self.photo_preview_label.configure(image="", text="(aucune photo)")
            self._photo_image_ref = None
            return
        full_path = os.path.join(get_base_dir(), photo_path)
        if not PIL_AVAILABLE:
            self.photo_preview_label.configure(image="", text="(Pillow requis\npour l'aperçu)")
            self._photo_image_ref = None
            return
        if not os.path.exists(full_path):
            self.photo_preview_label.configure(image="", text="(fichier introuvable)")
            self._photo_image_ref = None
            return
        try:
            img = Image.open(full_path)
            img.thumbnail((px(180), px(180)))
            tk_img = ImageTk.PhotoImage(img)
            self.photo_preview_label.configure(image=tk_img, text="")
            self._photo_image_ref = tk_img  # empêche le garbage collector de libérer l'image
        except Exception:
            self.photo_preview_label.configure(image="", text="(erreur d'affichage)")
            self._photo_image_ref = None

    def _client_label_maps(self):
        """Retourne (id_par_étiquette, étiquette_par_id, liste_étiquettes). Deux clients de même nom sont
        distingués par leur numéro (« Dupont (#3) ») pour ne jamais rattacher des données au mauvais client."""
        clients = self.db.get_clients()
        counts = Counter(c["nom"] for c in clients)
        id_by_label, label_by_id, labels = {}, {}, []
        for c in clients:
            label = c["nom"] if counts[c["nom"]] == 1 else f"{c['nom']} (#{c['id']})"
            id_by_label[label] = c["id"]
            label_by_id[c["id"]] = label
            labels.append(label)
        return id_by_label, label_by_id, labels

    def _refresh_client_filter_combo(self):
        names = [tr("Tous")] + self._client_label_maps()[2]
        self.combo_client_filter["values"] = names
        if self.machine_client_filter_var.get() not in names:
            self.machine_client_filter_var.set(tr("Tous"))

    def _client_id_by_name(self, label):
        return self._client_label_maps()[0].get(label)

    def _refresh_machines(self):
        for row in self.tree_machines.get_children():
            self.tree_machines.delete(row)
        client_id = None
        if self.machine_client_filter_var.get() != tr("Tous"):
            client_id = self._client_id_by_name(self.machine_client_filter_var.get())
        machines = self.db.get_machines(
            search=self.machine_search_var.get(),
            client_id=client_id,
            statut=None if self.machine_statut_filter_var.get() == tr("Tous") else canon(self.machine_statut_filter_var.get())
        )
        for m in machines:
            tag = ""
            if m["statut"] == "En panne":
                tag = "panne"
            elif m["statut"] == "En réparation":
                tag = "reparation"
            self.tree_machines.insert("", "end", iid=m["id"], tags=(tag,), values=(
                m["client_nom"], tr(m["type"] or ""), f"{m['marque'] or ''} {m['modele'] or ''}".strip(),
                m["numero_serie"] or "", display_date(m["fin_garantie"]), tr(m["statut"] or "")
            ))
        self._refresh_machine_filter_for_interventions()

    def _machine_fields(self):
        client_names = self._client_label_maps()[2]
        return [
            ("client_id", "Client", client_names if client_names else ["(aucun client - créez-en un d'abord)"]),
            ("type", "Type", TYPES_MACHINE),
            ("marque", "Marque", "text"),
            ("modele", "Modèle", "text"),
            ("numero_serie", "N° de série", "text"),
            ("date_achat", "Date d'achat", "date"),
            ("fin_garantie", "Fin de garantie", "date"),
            ("statut", "Statut", STATUTS_MACHINE),
            ("caracteristiques", "Caractéristiques (CPU/RAM/OS...)", "textarea"),
            ("notes", "Notes", "textarea"),
            ("photo_path", "Photo", "image"),
        ]

    def _import_photo_if_needed(self, photo_value):
        """Si photo_value est un chemin absolu vers un nouveau fichier, le copie dans PHOTOS_DIR
        et retourne le chemin relatif. Sinon retourne la valeur telle quelle (inchangée ou vide)."""
        if photo_value and os.path.isabs(photo_value) and os.path.exists(photo_value):
            ext = os.path.splitext(photo_value)[1].lower() or ".jpg"
            new_name = f"machine_{datetime.now().strftime('%Y%m%d%H%M%S%f')}{ext}"
            dest = os.path.join(PHOTOS_DIR, new_name)
            shutil.copy(photo_value, dest)
            return os.path.join("photos", new_name)
        return photo_value

    def _delete_photo_file(self, rel_path):
        """Supprime une photo devenue inutile (machine supprimée ou photo remplacée), si plus aucune machine
        ne l'utilise et uniquement à l'intérieur du dossier photos/."""
        if not rel_path:
            return
        try:
            full = os.path.realpath(os.path.join(get_base_dir(), rel_path))
            root = os.path.realpath(PHOTOS_DIR)
            if os.path.commonpath([full, root]) != root:
                return
            if self.db.count_machines_with_photo(rel_path) > 0:
                return
            if os.path.isfile(full):
                os.remove(full)
        except (OSError, ValueError):
            pass

    def _safety_backup(self):
        """Sauvegarde automatique avant une suppression. Retourne False si l'utilisateur renonce."""
        try:
            self.db.backup_to_dir("avant_suppression")
            return True
        except Exception as e:
            return messagebox.askyesno(
                APP_NAME, tr("La sauvegarde automatique a échoué :\n{err}\n\nSupprimer quand même ?", err=e))

    def _add_machine(self):
        clients = self.db.get_clients()
        if not clients:
            messagebox.showwarning(APP_NAME, "Créez d'abord un client avant d'ajouter une machine.")
            return
        data = ask_form(self, "Nouvelle machine", self._machine_fields())
        if data is None:
            return
        client_id = self._client_id_by_name(data["client_id"])
        if not client_id:
            messagebox.showwarning(APP_NAME, "Client invalide.")
            return
        data["client_id"] = client_id
        data["photo_path"] = self._import_photo_if_needed(data.get("photo_path", ""))
        self.db.add_machine(data)
        self._refresh_machines()
        self._status("Machine ajoutée.")

    def _edit_machine(self):
        sel = self.tree_machines.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Sélectionnez une machine à modifier.")
            return
        machine_id = int(sel[0])
        machine = self.db.get_machine(machine_id)
        initial = dict(machine)
        old_photo = machine["photo_path"] or ""
        initial["client_id"] = self._client_label_maps()[1].get(machine["client_id"], machine["client_nom"])
        data = ask_form(self, "Modifier la machine", self._machine_fields(), initial)
        if data is None:
            return
        client_id = self._client_id_by_name(data["client_id"])
        if not client_id:
            messagebox.showwarning(APP_NAME, "Client invalide.")
            return
        data["client_id"] = client_id
        data["photo_path"] = self._import_photo_if_needed(data.get("photo_path", ""))
        self.db.update_machine(machine_id, data)
        if old_photo and old_photo != data["photo_path"]:
            self._delete_photo_file(old_photo)   # ancienne photo remplacée ou retirée
        self._refresh_machines()
        self._refresh_interventions()
        self._status("Machine modifiée.")

    def _delete_machine(self):
        sel = self.tree_machines.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Sélectionnez une machine à supprimer.")
            return
        machine_id = int(sel[0])
        if messagebox.askyesno(APP_NAME, "Supprimer cette machine et ses interventions associées ?\n\n"
                                         "Une sauvegarde automatique de la base est faite juste avant."):
            if not self._safety_backup():
                return
            machine = self.db.get_machine(machine_id)
            photo = (machine["photo_path"] if machine else "") or ""
            self.db.delete_machine(machine_id)
            self._delete_photo_file(photo)
            self._refresh_machines()
            self._refresh_interventions()
            self._status("Machine supprimée.")

    # --- Onglet Interventions ---

    def _build_tab_interventions(self):
        top = ttk.Frame(self.tab_interventions)
        top.pack(fill="x", padx=8, pady=8)

        ttk.Label(top, text="Recherche :").pack(side="left")
        self.intervention_search_var = tk.StringVar()
        entry = ttk.Entry(top, textvariable=self.intervention_search_var, width=25)
        entry.pack(side="left", padx=5)
        entry.bind("<KeyRelease>", lambda e: self._refresh_interventions())

        ttk.Label(top, text="Machine :").pack(side="left", padx=(10, 0))
        self.intervention_machine_filter_var = tk.StringVar(value=tr("Toutes"))
        self.combo_machine_filter = ttk.Combobox(top, textvariable=self.intervention_machine_filter_var,
                                                  state="readonly", width=35)
        self.combo_machine_filter.pack(side="left", padx=5)
        self.combo_machine_filter.bind("<<ComboboxSelected>>", lambda e: self._refresh_interventions())

        ttk.Button(top, text="Nouvelle intervention", command=self._add_intervention).pack(side="left", padx=10)
        ttk.Button(top, text="Modifier", command=self._edit_intervention).pack(side="left", padx=5)
        ttk.Button(top, text="Supprimer", command=self._delete_intervention).pack(side="left", padx=5)
        ttk.Button(top, text="📄 Bon PDF", command=self._export_bon_pdf).pack(side="left", padx=5)

        columns = ("date", "client", "machine", "type", "technicien", "duree", "description", "statut")
        self.tree_interventions = ttk.Treeview(self.tab_interventions, columns=columns, show="headings",
                                                selectmode="browse")
        headers = {"date": "Date", "client": "Client", "machine": "Machine", "type": "Type",
                   "technicien": "Technicien", "duree": "Durée", "description": "Description", "statut": "Statut"}
        widths = {"date": 90, "client": 150, "machine": 170, "type": 100, "technicien": 100, "duree": 70,
                  "description": 220, "statut": 130}
        for col in columns:
            self.tree_interventions.heading(col, text=headers[col])
            self.tree_interventions.column(col, width=px(widths[col]))
        self.tree_interventions.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        self.tree_interventions.bind("<Double-1>", lambda e: self._edit_intervention())

    def _machine_label(self, m):
        return f"{m['client_nom']} — {m['marque'] or ''} {m['modele'] or ''} ({m['numero_serie'] or 's/n ?'})".strip()

    def _machine_label_maps(self):
        """(id_par_étiquette, étiquette_par_id, liste_étiquettes). Deux machines au libellé identique
        (même client, même modèle, sans n° de série) sont distinguées par leur numéro (« ... #12 »)."""
        machines = self.db.get_machines()
        base = {m["id"]: self._machine_label(m) for m in machines}
        counts = Counter(base.values())
        id_by_label, label_by_id, labels = {}, {}, []
        for m in machines:
            label = base[m["id"]]
            if counts[label] > 1:
                label = f"{label} #{m['id']}"
            id_by_label[label] = m["id"]
            label_by_id[m["id"]] = label
            labels.append(label)
        return id_by_label, label_by_id, labels

    def _refresh_machine_filter_for_interventions(self):
        id_by_label, _, labels = self._machine_label_maps()
        self._machine_map = id_by_label
        values = [tr("Toutes")] + labels
        self.combo_machine_filter["values"] = values
        if self.intervention_machine_filter_var.get() not in values:
            self.intervention_machine_filter_var.set(tr("Toutes"))

    def _refresh_interventions(self):
        for row in self.tree_interventions.get_children():
            self.tree_interventions.delete(row)
        machine_id = None
        if self.intervention_machine_filter_var.get() != tr("Toutes"):
            machine_id = self._machine_map.get(self.intervention_machine_filter_var.get())
        interventions = self.db.get_interventions(machine_id=machine_id, search=self.intervention_search_var.get())
        for i in interventions:
            self.tree_interventions.insert("", "end", iid=i["id"], values=(
                display_date(i["date_intervention"]), i["client_nom"],
                f"{i['marque'] or ''} {i['modele'] or ''}".strip(), tr(i["type"] or ""),
                i["technicien"] or "", intervention_duration(i), (i["description"] or "")[:70],
                tr(i["statut"] or "")
            ))

    def _intervention_fields(self):
        labels = self._machine_label_maps()[2]
        return [
            ("machine_id", "Machine", labels if labels else ["(aucune machine - créez-en une d'abord)"]),
            ("date_intervention", "Date", "date"),
            ("heure_debut", "Arrivée / départ", ("timerange", "heure_fin")),
            ("type", "Type", TYPES_INTERVENTION),
            ("technicien", "Technicien", "text"),
            ("description", "Description", "textarea"),
            ("travaux", "Travaux réalisés", "textarea"),
            ("pieces", "Pièces utilisées", "textarea_small"),
            ("statut", "Statut", STATUTS_INTERVENTION),
        ]

    def _add_intervention(self):
        machines = self.db.get_machines()
        if not machines:
            messagebox.showwarning(APP_NAME, "Créez d'abord une machine avant d'ajouter une intervention.")
            return
        fields = self._intervention_fields()
        initial = {"date_intervention": date.today().isoformat()}
        data = ask_form(self, "Nouvelle intervention", fields, initial)
        if data is None:
            return
        machine_id = self._machine_map.get(data["machine_id"]) if hasattr(self, "_machine_map") else None
        if machine_id is None:
            # reconstruire la map au cas où
            self._refresh_machine_filter_for_interventions()
            machine_id = self._machine_map.get(data["machine_id"])
        if not machine_id:
            messagebox.showwarning(APP_NAME, "Machine invalide.")
            return
        data["machine_id"] = machine_id
        self.db.add_intervention(data)
        self._refresh_interventions()
        self._status("Intervention ajoutée.")

    def _edit_intervention(self):
        sel = self.tree_interventions.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Sélectionnez une intervention à modifier.")
            return
        intervention_id = int(sel[0])
        interventions = self.db.get_interventions()
        current = next((i for i in interventions if i["id"] == intervention_id), None)
        if not current:
            return
        self._refresh_machine_filter_for_interventions()
        initial = dict(current)
        machine = self.db.get_machine(current["machine_id"])
        initial["machine_id"] = self._machine_label_maps()[1].get(current["machine_id"], self._machine_label(machine))
        data = ask_form(self, "Modifier l'intervention", self._intervention_fields(), initial)
        if data is None:
            return
        machine_id = self._machine_map.get(data["machine_id"])
        if not machine_id:
            messagebox.showwarning(APP_NAME, "Machine invalide.")
            return
        data["machine_id"] = machine_id
        self.db.update_intervention(intervention_id, data)
        self._refresh_interventions()
        self._status("Intervention modifiée.")

    def _delete_intervention(self):
        sel = self.tree_interventions.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Sélectionnez une intervention à supprimer.")
            return
        intervention_id = int(sel[0])
        if messagebox.askyesno(APP_NAME, "Supprimer cette intervention ?"):
            self.db.delete_intervention(intervention_id)
            self._refresh_interventions()
            self._status("Intervention supprimée.")

    # --- Onglet Accueil (tableau de bord) ---

    def _build_tab_accueil(self):
        page = tk.Frame(self.tab_accueil, bg=COLORS["bg"])
        page.pack(fill="both", expand=True, padx=px(10), pady=px(8))

        head = tk.Frame(page, bg=COLORS["bg"])
        head.pack(fill="x", pady=(0, px(10)))
        self.accueil_title = tk.Label(head, bg=COLORS["bg"], fg=COLORS["text"], font=("Segoe UI", 12, "bold"))
        self.accueil_title.pack(side="left")
        ttk.Button(head, text="🔄 Actualiser", style="Secondary.TButton",
                   command=self._refresh_accueil).pack(side="right")

        tiles = tk.Frame(page, bg=COLORS["bg"])
        tiles.pack(fill="x", pady=(0, px(10)))
        self.accueil_tiles = {}
        tile_defs = [
            ("interventions", "interventions en cours", COLORS["warning"], self.tab_interventions),
            ("pannes", "machines en panne ou en réparation", COLORS["danger"], self.tab_machines),
            ("echeances", "échéances dans les 30 jours", COLORS["warning"], self.tab_planning),
            ("retards", "maintenance(s) en retard", COLORS["danger"], self.tab_planning),
        ]
        for col, (key, text, color, target) in enumerate(tile_defs):
            tiles.columnconfigure(col, weight=1, uniform="tuiles")
            outer = tk.Frame(tiles, bg=color, cursor="hand2")
            outer.grid(row=0, column=col, sticky="nsew", padx=(0 if col == 0 else px(5), 0 if col == 3 else px(5)))
            card = tk.Frame(outer, bg=COLORS["card_bg"], highlightthickness=1, highlightbackground=COLORS["border"],
                            cursor="hand2")
            card.pack(fill="both", expand=True, padx=(px(5), 0))
            number = tk.Label(card, text="0", bg=COLORS["card_bg"], fg=color, font=("Segoe UI", 22, "bold"),
                              cursor="hand2")
            number.pack(anchor="w", padx=px(12), pady=(px(6), 0))
            caption = tk.Label(card, text=tr(text), bg=COLORS["card_bg"], fg=COLORS["text_muted"],
                               font=("Segoe UI", 9), cursor="hand2", anchor="w", justify="left")
            caption.pack(anchor="w", fill="x", padx=px(12), pady=(0, px(8)))
            caption.bind("<Configure>", lambda e, w=caption: w.configure(wraplength=max(e.width - 4, 60)))
            for widget in (outer, card, number, caption):
                widget.bind("<Button-1>", lambda e, t=target: self.notebook.select(t))
            self.accueil_tiles[key] = (number, color)

        columns = tk.Frame(page, bg=COLORS["bg"])
        columns.pack(fill="both", expand=True)
        columns.columnconfigure(0, weight=1, uniform="listes")
        columns.columnconfigure(1, weight=1, uniform="listes")
        columns.rowconfigure(0, weight=1)
        self.accueil_todo = self._make_dashboard_list(columns, 0, "À traiter", "voir les interventions →",
                                                      self.tab_interventions)
        self.accueil_due = self._make_dashboard_list(columns, 1, "Échéances", "voir le planning →", self.tab_planning)

    def _make_dashboard_list(self, parent, column, title, link_text, link_tab):
        frame = tk.Frame(parent, bg=COLORS["card_bg"], highlightthickness=1, highlightbackground=COLORS["border"])
        frame.grid(row=0, column=column, sticky="nsew", padx=(0, px(5)) if column == 0 else (px(5), 0))
        bar = tk.Frame(frame, bg=COLORS["card_bg"])
        bar.pack(fill="x", padx=px(10), pady=(px(6), px(4)))
        tk.Label(bar, text=tr(title), bg=COLORS["card_bg"], fg=COLORS["primary"],
                 font=("Segoe UI", 10, "bold")).pack(side="left")
        link = tk.Label(bar, text=tr(link_text), bg=COLORS["card_bg"], fg=COLORS["primary"],
                        font=("Segoe UI", 9, "underline"), cursor="hand2")
        link.pack(side="right")
        link.bind("<Button-1>", lambda e: self.notebook.select(link_tab))
        tk.Frame(frame, bg=COLORS["border"], height=1).pack(fill="x")
        body = tk.Frame(frame, bg=COLORS["card_bg"])
        body.pack(fill="both", expand=True, pady=(px(3), 0))
        return body

    _PILL_COLORS = {"rouge": ("#fde2e2", "#b91c1c"), "ambre": ("#fff1d6", "#a15c07"),
                    "gris": ("#eef0f2", "#4b5563"), "vert": ("#dcf3e5", "#166534")}
    _DASHBOARD_MAX_ROWS = 9

    def _fill_dashboard_list(self, body, items, empty_text):
        """items : liste de (couleur_pastille, texte_pastille, texte, quand, action au clic)."""
        for child in body.winfo_children():
            child.destroy()
        if not items:
            tk.Label(body, text=tr(empty_text), bg=COLORS["card_bg"], fg=COLORS["text_muted"],
                     font=("Segoe UI", 9, "italic")).pack(anchor="w", padx=px(10), pady=px(8))
            return
        for pill_color, pill_text, text, when, action in items[:self._DASHBOARD_MAX_ROWS]:
            row = tk.Frame(body, bg=COLORS["card_bg"], cursor="hand2")
            row.pack(fill="x", padx=px(6), pady=px(1))
            bg, fg = self._PILL_COLORS[pill_color]
            pill = tk.Label(row, text=pill_text, bg=bg, fg=fg, font=("Segoe UI", 8, "bold"), padx=px(6))
            pill.pack(side="left", padx=(px(4), px(8)), pady=px(3))
            info = tk.Label(row, text=when, bg=COLORS["card_bg"], fg=COLORS["text_muted"], font=("Segoe UI", 9))
            info.pack(side="right", padx=(px(6), px(4)))
            label = tk.Label(row, text=text, bg=COLORS["card_bg"], fg=COLORS["text"], font=("Segoe UI", 9),
                             anchor="w", cursor="hand2")
            label.pack(side="left", fill="x", expand=True)
            for widget in (row, pill, label, info):
                widget.bind("<Button-1>", lambda e, a=action: a())
                widget.bind("<Enter>", lambda e, r=row: self._hover_row(r, COLORS["row_alt"]))
                widget.bind("<Leave>", lambda e, r=row: self._hover_row(r, COLORS["card_bg"]))
        hidden = len(items) - self._DASHBOARD_MAX_ROWS
        if hidden > 0:
            tk.Label(body, text=tr("… et {n} autre(s)", n=hidden), bg=COLORS["card_bg"], fg=COLORS["text_muted"],
                     font=("Segoe UI", 9, "italic")).pack(anchor="w", padx=px(10), pady=px(2))

    @staticmethod
    def _hover_row(row, color):
        try:
            row.configure(bg=color)
            for child in row.winfo_children():
                if child.cget("bg") in (COLORS["card_bg"], COLORS["row_alt"]):
                    child.configure(bg=color)
        except tk.TclError:   # ligne détruite entre-temps (actualisation)
            pass

    def _dashboard_data(self, today=None):
        """Chiffres et listes du tableau de bord (séparé de l'affichage pour pouvoir être testé).
        Chaque ligne : (couleur, pastille, texte, quand, (type, id), clé de tri)."""
        today = today or date.today()
        todo, due = [], []
        en_cours = 0
        for i in self.db.get_interventions():
            if i["statut"] == "Résolu":
                continue
            en_cours += 1
            since = days_until(i["date_intervention"], today)
            if since is None or since > 0:
                when = display_date(i["date_intervention"])
            else:
                when = tr("aujourd'hui") if since == 0 else tr("depuis {n} j", n=-since)
            todo.append(("gris" if i["statut"] == "En attente de pièce" else "ambre", tr(i["statut"]),
                         f"{i['client_nom']} — {i['marque'] or ''} {i['modele'] or ''}".strip(), when,
                         ("intervention", i["id"]), i["date_intervention"] or ""))
        todo.sort(key=lambda t: t[5])
        pannes = 0
        for m in self.db.get_machines():
            if m["statut"] not in ("En panne", "En réparation"):
                continue
            pannes += 1
            todo.append(("rouge" if m["statut"] == "En panne" else "ambre", tr(m["statut"]),
                         f"{m['client_nom']} — {m['marque'] or ''} {m['modele'] or ''}".strip(), tr("machine"),
                         ("machine", m["id"]), ""))

        def when_text(delta):
            if delta < 0:
                return tr("il y a {n} j", n=-delta)
            return tr("aujourd'hui") if delta == 0 else tr("dans {n} j", n=delta)

        retards = 0
        for t in self.db.get_taches():
            delta = days_until(t["prochaine"], today)
            if delta is None or delta > 30:
                continue
            if delta < 0:
                retards += 1
            due.append(("rouge" if delta < 0 else "ambre", tr("En retard") if delta < 0 else tr("Maintenance"),
                        f"{t['libelle']} — {t['client_nom']}", when_text(delta), ("tache", t["id"]), delta))
        for m, delta in self.db.get_machines_garantie_proche(30):
            due.append(("ambre", tr("Garantie"), f"{m['marque'] or ''} {m['modele'] or ''} — {m['client_nom']}".strip(),
                        when_text(delta), ("machine", m["id"]), delta))
        for c, delta in self.db.get_contrats_expiration_proche(30):
            due.append(("ambre", tr("Contrat"), f"{c['reference'] or tr(c['type_contrat'])} — {c['client_nom']}",
                        when_text(delta), ("contrat", c["id"]), delta))
        due.sort(key=lambda d: d[5])
        return {"interventions": en_cours, "pannes": pannes, "echeances": len(due) - retards,
                "retards": retards, "todo": todo, "due": due}

    def _refresh_accueil(self):
        if not hasattr(self, "accueil_title"):
            return
        self.accueil_title.configure(text=tr("Bonjour ! Voici l'état de votre parc au {date}.",
                                             date=display_date(date.today().isoformat())))
        data = self._dashboard_data()
        for key, (label, color) in self.accueil_tiles.items():
            value = data[key]
            label.configure(text=str(value), fg=color if value else COLORS["success"])

        def to_items(rows):
            return [(c, p, text, when, lambda target=target: self._go_to(*target))
                    for c, p, text, when, target, _ in rows]
        self._fill_dashboard_list(self.accueil_todo, to_items(data["todo"]), "Rien à traiter : tout est en ordre.")
        self._fill_dashboard_list(self.accueil_due, to_items(data["due"]), "Aucune échéance dans les 30 jours.")

    def _go_to(self, kind, item_id):
        """Ouvre l'onglet concerné et sélectionne la ligne (filtres remis à zéro pour qu'elle soit visible)."""
        if kind == "intervention":
            self.intervention_search_var.set("")
            self.intervention_machine_filter_var.set(tr("Toutes"))
            self._refresh_interventions()
            tab, tree = self.tab_interventions, self.tree_interventions
        elif kind == "machine":
            self.machine_search_var.set("")
            self.machine_client_filter_var.set(tr("Tous"))
            self.machine_statut_filter_var.set(tr("Tous"))
            self._refresh_machines()
            tab, tree = self.tab_machines, self.tree_machines
        elif kind == "contrat":
            self.contrat_client_filter_var.set(tr("Tous"))
            self._refresh_contrats()
            tab, tree = self.tab_contrats, self.tree_contrats
        else:
            self.planning_client_var.set(tr("Tous"))
            self.planning_show_var.set(tr("Toutes les tâches"))
            self._refresh_planning()
            tab, tree = self.tab_planning, self.tree_planning
        self.notebook.select(tab)
        if tree.exists(str(item_id)):
            tree.selection_set(str(item_id))
            tree.focus(str(item_id))
            tree.see(str(item_id))

    # --- Onglet Planning (maintenance préventive) ---

    _PLANNING_SHOW = ["Toutes les tâches", "En retard", "Dans les 30 jours"]

    def _build_tab_planning(self):
        top = ttk.Frame(self.tab_planning)
        top.pack(fill="x", padx=8, pady=8)

        ttk.Label(top, text="Client :").pack(side="left")
        self.planning_client_var = tk.StringVar(value=tr("Tous"))
        self.combo_planning_client = ttk.Combobox(top, textvariable=self.planning_client_var, state="readonly",
                                                  width=22)
        self.combo_planning_client.pack(side="left", padx=5)
        self.combo_planning_client.bind("<<ComboboxSelected>>", lambda e: self._refresh_planning())

        ttk.Label(top, text="Afficher :").pack(side="left", padx=(10, 0))
        self.planning_show_var = tk.StringVar(value=tr(self._PLANNING_SHOW[0]))
        combo_show = ttk.Combobox(top, textvariable=self.planning_show_var, state="readonly", width=18,
                                  values=[tr(v) for v in self._PLANNING_SHOW])
        combo_show.pack(side="left", padx=5)
        combo_show.bind("<<ComboboxSelected>>", lambda e: self._refresh_planning())

        ttk.Button(top, text="Nouvelle tâche", command=self._add_tache).pack(side="left", padx=(10, 5))
        ttk.Button(top, text="Modifier", command=self._edit_tache).pack(side="left", padx=5)
        ttk.Button(top, text="Supprimer", command=self._delete_tache).pack(side="left", padx=5)
        ttk.Button(top, text="✔ Marquer comme faite", style="Success.TButton",
                   command=self._mark_tache_done).pack(side="left", padx=5)

        columns = ("prochaine", "client", "machine", "tache", "frequence", "derniere")
        self.tree_planning = ttk.Treeview(self.tab_planning, columns=columns, show="headings", selectmode="browse")
        headers = {"prochaine": "Prochaine échéance", "client": "Client", "machine": "Machine", "tache": "Tâche",
                   "frequence": "Fréquence", "derniere": "Dernière fois"}
        widths = {"prochaine": 150, "client": 150, "machine": 150, "tache": 250, "frequence": 110, "derniere": 95}
        for col in columns:
            self.tree_planning.heading(col, text=headers[col])
            self.tree_planning.column(col, width=px(widths[col]))
        self.tree_planning.tag_configure("retard", background="#fde2e2")
        self.tree_planning.tag_configure("bientot", background="#fff4dc")
        self.tree_planning.pack(fill="both", expand=True, padx=8, pady=(0, 4))
        self.tree_planning.bind("<Double-1>", lambda e: self._edit_tache())
        self.planning_info = ttk.Label(self.tab_planning, foreground=COLORS["text_muted"])
        self.planning_info.pack(anchor="w", padx=8, pady=(0, 8))

    def _refresh_planning(self):
        if not hasattr(self, "tree_planning"):
            return
        names = [tr("Tous")] + self._client_label_maps()[2]
        self.combo_planning_client["values"] = names
        if self.planning_client_var.get() not in names:
            self.planning_client_var.set(tr("Tous"))
        client_id = None
        if self.planning_client_var.get() != tr("Tous"):
            client_id = self._client_id_by_name(self.planning_client_var.get())
        show = self._PLANNING_SHOW[[tr(v) for v in self._PLANNING_SHOW].index(self.planning_show_var.get())] \
            if self.planning_show_var.get() in [tr(v) for v in self._PLANNING_SHOW] else self._PLANNING_SHOW[0]
        for row in self.tree_planning.get_children():
            self.tree_planning.delete(row)
        total = late = 0
        for t in self.db.get_taches(client_id=client_id):
            delta = days_until(t["prochaine"])
            total += 1
            if delta is not None and delta < 0:
                late += 1
            if show == "En retard" and not (delta is not None and delta < 0):
                continue
            if show == "Dans les 30 jours" and not (delta is not None and delta <= 30):
                continue
            when = display_date(t["prochaine"])
            tag = ""
            if delta is not None and delta < 0:
                when += "  " + tr("(retard {n} j)", n=-delta)
                tag = "retard"
            elif delta is not None and delta <= 15:
                when += "  " + (tr("(aujourd'hui)") if delta == 0 else tr("(dans {n} j)", n=delta))
                tag = "bientot"
            machine = tr("Toutes les machines") if not t["machine_id"] else \
                f"{t['marque'] or ''} {t['modele'] or ''}".strip()
            self.tree_planning.insert("", "end", iid=t["id"], tags=(tag,), values=(
                when, t["client_nom"], machine, t["libelle"], tr(t["frequence"] or ""), display_date(t["derniere"])))
        self.planning_info.configure(text=tr("{n} tâche(s) planifiée(s) · {m} en retard", n=total, m=late))

    def _tache_fields(self):
        client_labels = self._client_label_maps()[2]
        machine_labels = self._machine_label_maps()[2]
        return [
            ("client_id", "Client", client_labels if client_labels else ["(aucun client - créez-en un d'abord)"]),
            ("machine_id", "Machine", ["Toutes les machines du client"] + machine_labels),
            ("libelle", "Tâche", "text"),
            ("frequence", "Fréquence", FREQUENCES_TACHE),
            ("prochaine", "Prochaine échéance", "date"),
            ("notes", "Notes", "textarea"),
        ]

    def _tache_from_form(self, data):
        """Convertit les étiquettes du formulaire en identifiants ; None (avec un message) si c'est invalide."""
        client_id = self._client_id_by_name(data["client_id"])
        if not client_id:
            messagebox.showwarning(APP_NAME, "Client invalide.")
            return None
        if not data["libelle"]:
            messagebox.showwarning(APP_NAME, "Indiquez la tâche à faire.")
            return None
        if not data["prochaine"]:
            messagebox.showwarning(APP_NAME, "Indiquez la date de la prochaine échéance.")
            return None
        machine_id = None
        if data["machine_id"] != "Toutes les machines du client":
            machine_id = self._machine_label_maps()[0].get(data["machine_id"])
            machine = self.db.get_machine(machine_id) if machine_id else None
            if not machine or machine["client_id"] != client_id:
                messagebox.showwarning(APP_NAME, "Cette machine n'appartient pas au client choisi.")
                return None
        data["client_id"], data["machine_id"] = client_id, machine_id
        return data

    def _add_tache(self):
        if not self.db.get_clients():
            messagebox.showwarning(APP_NAME, "Créez d'abord un client avant de planifier une tâche.")
            return
        initial = {"prochaine": date.today().isoformat(), "frequence": "Tous les mois"}
        if self.planning_client_var.get() != tr("Tous"):
            initial["client_id"] = self.planning_client_var.get()
        data = ask_form(self, "Nouvelle tâche de maintenance", self._tache_fields(), initial)
        if data is None or self._tache_from_form(data) is None:
            return
        tache_id = self.db.add_tache(data)
        self._refresh_planning()
        self._refresh_accueil()
        if self.tree_planning.exists(str(tache_id)):
            self.tree_planning.selection_set(str(tache_id))
        self._status("Tâche planifiée.")

    def _selected_tache(self, action_text):
        sel = self.tree_planning.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, action_text)
            return None
        return self.db.get_tache(int(sel[0]))

    def _edit_tache(self):
        tache = self._selected_tache("Sélectionnez une tâche à modifier.")
        if not tache:
            return
        initial = dict(tache)
        initial["client_id"] = self._client_label_maps()[1].get(tache["client_id"], tache["client_nom"])
        initial["machine_id"] = self._machine_label_maps()[1].get(tache["machine_id"], "Toutes les machines du client") \
            if tache["machine_id"] else "Toutes les machines du client"
        data = ask_form(self, "Modifier la tâche", self._tache_fields(), initial)
        if data is None or self._tache_from_form(data) is None:
            return
        self.db.update_tache(tache["id"], data)
        self._refresh_planning()
        self._refresh_accueil()
        self._status("Tâche modifiée.")

    def _delete_tache(self):
        tache = self._selected_tache("Sélectionnez une tâche à supprimer.")
        if not tache:
            return
        if messagebox.askyesno(APP_NAME, tr("Supprimer la tâche « {t} » ?", t=tache["libelle"])):
            self.db.delete_tache(tache["id"])
            self._refresh_planning()
            self._refresh_accueil()
            self._status("Tâche supprimée.")

    def _mark_tache_done(self):
        tache = self._selected_tache("Sélectionnez la tâche qui a été faite.")
        if not tache:
            return
        fields = [("fait_le", "Fait le", "date"),
                  ("journal", "Enregistrer une intervention « Maintenance »", "check")]
        data = ask_form(self, tr("Tâche faite : {t}", t=tache["libelle"]), fields,
                        {"fait_le": date.today().isoformat(), "journal": True})
        if data is None:
            return
        if not data["fait_le"]:
            messagebox.showwarning(APP_NAME, "Indiquez la date à laquelle la tâche a été faite.")
            return
        logged = self._complete_tache(tache["id"], data["fait_le"], data["journal"])
        self._refresh_planning()
        self._refresh_interventions()
        self._refresh_accueil()
        prochaine = self.db.get_tache(tache["id"])["prochaine"]
        self._status("Tâche faite — prochaine échéance le {date} ({n} intervention(s) enregistrée(s)).",
                     date=display_date(prochaine), n=logged)

    def _complete_tache(self, tache_id, done_iso, log_intervention=True):
        """Reporte la tâche à la période suivante et, si demandé, enregistre une intervention « Maintenance »
        sur la machine concernée (ou sur chaque machine du client). Retourne le nombre d'interventions créées."""
        tache = self.db.get_tache(tache_id)
        self.db.mark_tache_done(tache_id, done_iso)
        if not log_intervention:
            return 0
        machine_ids = [tache["machine_id"]] if tache["machine_id"] else \
            [m["id"] for m in self.db.get_machines(client_id=tache["client_id"])]
        description = tache["libelle"] + (f"\n\n{tache['notes']}" if tache["notes"] else "")
        for machine_id in machine_ids:
            self.db.add_intervention({"machine_id": machine_id, "date_intervention": done_iso,
                                      "type": "Maintenance", "description": description, "statut": "Résolu",
                                      "technicien": ""})
        return len(machine_ids)

    # --- Onglet Contrats ---

    def _build_tab_contrats(self):
        top = ttk.Frame(self.tab_contrats)
        top.pack(fill="x", padx=8, pady=8)

        ttk.Label(top, text="Client :").pack(side="left")
        self.contrat_client_filter_var = tk.StringVar(value=tr("Tous"))
        self.combo_contrat_client_filter = ttk.Combobox(top, textvariable=self.contrat_client_filter_var,
                                                          state="readonly", width=25)
        self.combo_contrat_client_filter.pack(side="left", padx=5)
        self.combo_contrat_client_filter.bind("<<ComboboxSelected>>", lambda e: self._refresh_contrats())

        ttk.Button(top, text="Nouveau contrat", command=self._add_contrat).pack(side="left", padx=10)
        ttk.Button(top, text="Modifier", command=self._edit_contrat).pack(side="left", padx=5)
        ttk.Button(top, text="Supprimer", command=self._delete_contrat).pack(side="left", padx=5)

        columns = ("client", "reference", "type", "debut", "fin")
        self.tree_contrats = ttk.Treeview(self.tab_contrats, columns=columns, show="headings", selectmode="browse")
        headers = {"client": "Client", "reference": "Référence", "type": "Type",
                   "debut": "Début", "fin": "Fin"}
        widths = {"client": 200, "reference": 150, "type": 150, "debut": 110, "fin": 110}
        for col in columns:
            self.tree_contrats.heading(col, text=headers[col])
            self.tree_contrats.column(col, width=px(widths[col]))
        self.tree_contrats.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        self.tree_contrats.bind("<Double-1>", lambda e: self._edit_contrat())
        self.tree_contrats.tag_configure("expire_proche", background="#fff4d6")

    def _refresh_contrat_client_filter(self):
        names = [tr("Tous")] + self._client_label_maps()[2]
        self.combo_contrat_client_filter["values"] = names
        if self.contrat_client_filter_var.get() not in names:
            self.contrat_client_filter_var.set(tr("Tous"))

    def _refresh_contrats(self):
        for row in self.tree_contrats.get_children():
            self.tree_contrats.delete(row)
        client_id = None
        if self.contrat_client_filter_var.get() != tr("Tous"):
            client_id = self._client_id_by_name(self.contrat_client_filter_var.get())
        today = date.today()
        for c in self.db.get_contrats(client_id=client_id):
            tag = ""
            if c["date_fin"]:
                try:
                    fin = datetime.strptime(c["date_fin"], "%Y-%m-%d").date()
                    if 0 <= (fin - today).days <= 30:
                        tag = "expire_proche"
                except ValueError:
                    pass
            self.tree_contrats.insert("", "end", iid=c["id"], tags=(tag,), values=(
                c["client_nom"], c["reference"] or "", tr(c["type_contrat"] or ""),
                display_date(c["date_debut"]), display_date(c["date_fin"])
            ))
        self._refresh_contrat_client_filter()

    def _contrat_fields(self):
        client_names = self._client_label_maps()[2]
        return [
            ("client_id", "Client", client_names if client_names else ["(aucun client - créez-en un d'abord)"]),
            ("reference", "Référence", "text"),
            ("type_contrat", "Type de contrat", TYPES_CONTRAT),
            ("date_debut", "Date de début", "date"),
            ("date_fin", "Date de fin", "date"),
            ("notes", "Notes", "textarea"),
        ]

    def _add_contrat(self):
        clients = self.db.get_clients()
        if not clients:
            messagebox.showwarning(APP_NAME, "Créez d'abord un client avant d'ajouter un contrat.")
            return
        data = ask_form(self, "Nouveau contrat", self._contrat_fields())
        if data is None:
            return
        client_id = self._client_id_by_name(data["client_id"])
        if not client_id:
            messagebox.showwarning(APP_NAME, "Client invalide.")
            return
        data["client_id"] = client_id
        self.db.add_contrat(data)
        self._refresh_contrats()
        self._status("Contrat ajouté.")

    def _edit_contrat(self):
        sel = self.tree_contrats.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Sélectionnez un contrat à modifier.")
            return
        contrat_id = int(sel[0])
        contrats = self.db.get_contrats()
        current = next((c for c in contrats if c["id"] == contrat_id), None)
        if not current:
            return
        initial = dict(current)
        initial["client_id"] = self._client_label_maps()[1].get(current["client_id"], current["client_nom"])
        data = ask_form(self, "Modifier le contrat", self._contrat_fields(), initial)
        if data is None:
            return
        client_id = self._client_id_by_name(data["client_id"])
        if not client_id:
            messagebox.showwarning(APP_NAME, "Client invalide.")
            return
        data["client_id"] = client_id
        self.db.update_contrat(contrat_id, data)
        self._refresh_contrats()
        self._status("Contrat modifié.")

    def _delete_contrat(self):
        sel = self.tree_contrats.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Sélectionnez un contrat à supprimer.")
            return
        contrat_id = int(sel[0])
        if messagebox.askyesno(APP_NAME, "Supprimer ce contrat ?"):
            self.db.delete_contrat(contrat_id)
            self._refresh_contrats()
            self._status("Contrat supprimé.")

    # --- Onglet Maintenance ---

    def _build_tab_maintenance(self):
        info = ttk.Label(
            self.tab_maintenance,
            text="⚠️ Ces actions s'exécutent sur CET ordinateur (celui qui fait tourner ce logiciel), "
                 "pas à distance sur la machine du client.",
            foreground=COLORS["warning"], wraplength=px(1000), justify="left"
        )
        info.pack(fill="x", padx=10, pady=(10, 5))

        if IS_WINDOWS:
            admin_bar = ttk.Frame(self.tab_maintenance)
            admin_bar.pack(fill="x", padx=10, pady=(0, 5))
            if is_admin():
                ttk.Label(admin_bar, text="🛡️ Droits administrateur : actifs",
                          foreground=COLORS["success"]).pack(side="left")
            else:
                ttk.Label(admin_bar, text="⚠️ Droits administrateur : non actifs — les actions sensibles "
                                          "(SFC, DISM, défragmentation, réinitialisations...) seront refusées.",
                          foreground=COLORS["warning"], wraplength=px(700), justify="left").pack(side="left")
                ttk.Button(admin_bar, text="Relancer en administrateur", style="Secondary.TButton",
                           command=self._relaunch_admin).pack(side="left", padx=10)

        top = ttk.Frame(self.tab_maintenance)
        top.pack(fill="x", padx=10, pady=(0, 8))
        ttk.Label(top, text="Rattacher l'action à la machine (optionnel) :").pack(side="left")
        self.maintenance_machine_var = tk.StringVar(value=tr("Aucune"))
        self.combo_maintenance_machine = ttk.Combobox(top, textvariable=self.maintenance_machine_var,
                                                        state="readonly", width=45)
        self.combo_maintenance_machine.pack(side="left", padx=8)

        sub_notebook = ttk.Notebook(self.tab_maintenance)
        sub_notebook.pack(fill="both", expand=True, padx=10, pady=(0, 10))

        tab_actions = ttk.Frame(sub_notebook)
        tab_outils = ttk.Frame(sub_notebook)
        sub_notebook.add(tab_actions, text="⚡ Actions rapides")
        sub_notebook.add(tab_outils, text="🧳 Outils portables")

        self._build_maintenance_actions_subtab(tab_actions)
        self._build_maintenance_outils_subtab(tab_outils)

    def _build_maintenance_actions_subtab(self, parent):
        body = ttk.Frame(parent)
        body.pack(fill="both", expand=True, padx=5, pady=5)

        # Zone gauche : actions groupées par catégorie, scrollable
        left_canvas_frame = ttk.Frame(body)
        left_canvas_frame.pack(side="left", fill="y", padx=(0, 10))

        canvas = tk.Canvas(left_canvas_frame, width=px(340), bg=COLORS["bg"], highlightthickness=0)
        scrollbar = ttk.Scrollbar(left_canvas_frame, orient="vertical", command=canvas.yview)
        actions_frame = ttk.Frame(canvas)
        actions_frame.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0, 0), window=actions_frame, anchor="nw")
        canvas.configure(yscrollcommand=scrollbar.set)
        canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="left", fill="y")

        for category, actions in MAINTENANCE_ACTIONS:
            cat_frame = ttk.LabelFrame(actions_frame, text=category, padding=8)
            cat_frame.pack(fill="x", pady=5, padx=2)
            for label, func, sensitive in actions:
                style = "Danger.TButton" if sensitive else "Secondary.TButton"
                btn = ttk.Button(cat_frame, text=label, style=style, width=38,
                                  command=lambda l=label, f=func, s=sensitive: self._run_maintenance_action(l, f, s))
                btn.pack(fill="x", pady=2)
                self._action_buttons.append(btn)

        # Zone droite : console de sortie
        right_frame = ttk.Frame(body)
        right_frame.pack(side="left", fill="both", expand=True)

        console_header = ttk.Frame(right_frame)
        console_header.pack(fill="x")
        ttk.Label(console_header, text="Console", style="CardTitle.TLabel").pack(side="left")
        ttk.Button(console_header, text="Effacer", style="Secondary.TButton",
                   command=self._clear_console).pack(side="right")
        self.btn_cancel = ttk.Button(console_header, text="⛔ Annuler l'action", style="Danger.TButton",
                                     command=self._cancel_action, state="disabled")
        self.btn_cancel.pack(side="right", padx=(0, 8))

        self.maintenance_console = tk.Text(right_frame, bg="#0f172a", fg="#e2e8f0",
                                            insertbackground="white", font=("Consolas", 9),
                                            wrap="word", padx=8, pady=8)
        self.maintenance_console.pack(fill="both", expand=True, pady=(5, 0))
        self.maintenance_console.insert("end", tr("Prêt. Sélectionnez une action à gauche.") + "\n")
        self.maintenance_console.configure(state="disabled")

    def _build_maintenance_outils_subtab(self, parent):
        top = ttk.Frame(parent)
        top.pack(fill="x", padx=5, pady=8)
        ttk.Label(
            top,
            text=tr("📁 Dossier : {path}", path=PORTABLE_TOOLS_DIR),
            foreground=COLORS["text_muted"], wraplength=px(900)
        ).pack(side="left")
        ttk.Button(top, text="🔄 Actualiser", style="Secondary.TButton",
                   command=self._refresh_portable_tools).pack(side="right")
        ttk.Button(top, text="📂 Ouvrir le dossier", style="Secondary.TButton",
                   command=self._open_portable_tools_folder).pack(side="right", padx=(0, 8))

        ttk.Label(
            parent,
            text="Téléchargez les outils portables (.exe) souhaités et déposez-les dans le sous-dossier "
                 "correspondant (voir LISEZMOI.txt dans chaque dossier). Ils apparaîtront ici automatiquement.",
            foreground=COLORS["text_muted"], wraplength=px(900), justify="left"
        ).pack(fill="x", padx=5, pady=(0, 8))

        outer = ttk.Frame(parent)
        outer.pack(fill="both", expand=True, padx=5)
        canvas = tk.Canvas(outer, bg=COLORS["bg"], highlightthickness=0)
        scrollbar = ttk.Scrollbar(outer, orient="vertical", command=canvas.yview)
        self.portable_tools_frame = ttk.Frame(canvas)
        self.portable_tools_frame.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0, 0), window=self.portable_tools_frame, anchor="nw", width=px(900))
        canvas.configure(yscrollcommand=scrollbar.set)
        canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="left", fill="y")

        self._refresh_portable_tools()

    def _open_portable_tools_folder(self):
        try:
            if platform.system() == "Windows":
                os.startfile(PORTABLE_TOOLS_DIR)
            elif platform.system() == "Darwin":
                subprocess.Popen(["open", PORTABLE_TOOLS_DIR])
            else:
                subprocess.Popen(["xdg-open", PORTABLE_TOOLS_DIR])
        except Exception as e:
            messagebox.showerror(APP_NAME, tr("Impossible d'ouvrir le dossier : {err}", err=e))

    def _refresh_portable_tools(self):
        for widget in self.portable_tools_frame.winfo_children():
            widget.destroy()

        tools_by_category = scan_portable_tools()
        for folder_name, title, suggestions in PORTABLE_TOOLS_CATEGORIES:
            found = tools_by_category.get(title, [])
            cat_frame = ttk.LabelFrame(self.portable_tools_frame, text=title, padding=10)
            cat_frame.pack(fill="x", pady=5, padx=2)

            if found:
                for filename, full_path in found:
                    row = ttk.Frame(cat_frame)
                    row.pack(fill="x", pady=2)
                    ttk.Label(row, text=f"🧳 {filename}").pack(side="left")
                    ttk.Button(row, text="Lancer", style="Secondary.TButton",
                               command=lambda p=full_path: self._launch_portable_tool(p)).pack(side="right")
            else:
                suggestions_text = ", ".join(suggestions)
                ttk.Label(cat_frame, text=tr("(aucun outil détecté — suggestions : {suggestions})",
                                             suggestions=suggestions_text),
                          foreground=COLORS["text_muted"], wraplength=px(850), justify="left").pack(anchor="w")

    def _launch_portable_tool(self, path):
        success, message = launch_portable_tool(path)
        self.status_var.set(message)
        if not success:
            messagebox.showerror(APP_NAME, message)

    # --- Onglet Infos PC ---

    def _build_tab_infos_pc(self):
        top = ttk.Frame(self.tab_infos_pc)
        top.pack(fill="x", padx=10, pady=10)
        ttk.Label(top, text="💻 Informations de cet ordinateur", style="CardTitle.TLabel").pack(side="left")
        ttk.Button(top, text="🔄 Actualiser", style="Secondary.TButton",
                   command=self._refresh_pc_info).pack(side="right")

        # Zone scrollable pour accueillir toutes les sections sans surcharger l'écran
        outer = ttk.Frame(self.tab_infos_pc)
        outer.pack(fill="both", expand=True, padx=10, pady=(0, 10))
        canvas = tk.Canvas(outer, bg=COLORS["bg"], highlightthickness=0)
        scrollbar = ttk.Scrollbar(outer, orient="vertical", command=canvas.yview)
        content = ttk.Frame(canvas)
        content.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0, 0), window=content, anchor="nw", width=px(780))
        canvas.configure(yscrollcommand=scrollbar.set)
        canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="left", fill="y")

        self.pc_info_labels = {}

        def add_section(title, rows):
            card = ttk.LabelFrame(content, text=title, padding=12)
            card.pack(fill="x", pady=6)
            for i, (key, label) in enumerate(rows):
                r, c = divmod(i, 2)
                cell = ttk.Frame(card)
                cell.grid(row=r, column=c, sticky="w", padx=12, pady=5)
                ttk.Label(cell, text=tr(label) + (" :" if CURRENT_LANG == "fr" else ":"),
                          foreground=COLORS["text_muted"]).pack(anchor="w")
                val_label = ttk.Label(cell, text="—", font=("Segoe UI", 10, "bold"), wraplength=px(320))
                val_label.pack(anchor="w")
                self.pc_info_labels[key] = val_label
            return card

        add_section("Système", [
            ("hostname", "Nom de l'ordinateur"),
            ("os", "Système d'exploitation"),
            ("windows_edition", "Édition Windows"),
            ("windows_build", "Build Windows"),
            ("utilisateur", "Utilisateur connecté"),
            ("uptime", "En fonctionnement depuis"),
        ])

        add_section("Matériel", [
            ("fabricant", "Fabricant"),
            ("modele_pc", "Modèle"),
            ("processeur", "Processeur"),
            ("coeurs_physiques", "Cœurs physiques"),
            ("coeurs_logiques", "Cœurs logiques"),
            ("ram_go", "RAM (Go)"),
            ("gpu", "Carte graphique"),
            ("carte_mere", "Carte mère"),
            ("bios_version", "Version BIOS"),
            ("numero_serie", "Numéro de série"),
        ])
        if platform.system() != "Windows":
            ttk.Label(content, text="ℹ️ Fabricant, modèle, GPU, carte mère, BIOS et n° de série "
                                     "nécessitent Windows pour être détectés.",
                      foreground=COLORS["text_muted"], wraplength=px(740)).pack(fill="x", pady=(0, 6))

        network_card = add_section("Réseau", [
            ("adresse_ip", "Adresse IP (v4)"),
            ("adresse_ipv6", "Adresse IP (v6)"),
            ("masque_sous_reseau", "Masque de sous-réseau"),
            ("passerelle", "Passerelle"),
            ("serveurs_dns", "Serveurs DNS"),
            ("adresse_mac", "Adresse MAC"),
            ("carte_reseau", "Carte réseau active"),
            ("type_connexion", "Type de connexion"),
            ("vitesse_liaison", "Vitesse de liaison"),
            ("ssid_wifi", "Réseau Wi-Fi (SSID)"),
        ])
        ttk.Label(network_card, text="Toutes les interfaces détectées :", foreground=COLORS["text_muted"]).grid(
            row=5, column=0, columnspan=2, sticky="w", padx=12, pady=(8, 0))
        self.pc_interfaces_detail_label = ttk.Label(network_card, text="—", justify="left", wraplength=px(700))
        self.pc_interfaces_detail_label.grid(row=6, column=0, columnspan=2, sticky="w", padx=12, pady=(0, 4))

        disk_card = add_section("Stockage", [
            ("disque_total_go", "Disque total (Go)"),
            ("disque_libre_go", "Disque libre (Go)"),
        ])
        ttk.Label(disk_card, text="Détail par disque :", foreground=COLORS["text_muted"]).grid(
            row=2, column=0, columnspan=2, sticky="w", padx=12, pady=(8, 0))
        self.pc_disques_detail_label = ttk.Label(disk_card, text="—", justify="left", wraplength=px(700))
        self.pc_disques_detail_label.grid(row=3, column=0, columnspan=2, sticky="w", padx=12, pady=(0, 4))

        if not PSUTIL_AVAILABLE:
            ttk.Label(content, text="⚠ Module 'psutil' non installé : RAM, cœurs, disques, réseau et "
                                     "uptime non détectés — pip install psutil",
                      foreground=COLORS["warning"], wraplength=px(740)).pack(fill="x", pady=(0, 6))

        # Logiciels installés (à la demande, car potentiellement long)
        soft_card = ttk.LabelFrame(content, text="Logiciels installés", padding=12)
        soft_card.pack(fill="x", pady=6)
        ttk.Button(soft_card, text="📋 Lister les logiciels installés", style="Secondary.TButton",
                   command=self._list_installed_software).pack(anchor="w")
        self.pc_software_text = tk.Text(soft_card, height=8, bg="#0f172a", fg="#e2e8f0",
                                         font=("Consolas", 9), wrap="word")
        self.pc_software_text.pack(fill="both", pady=(8, 0))
        self.pc_software_text.insert("end", tr("(cliquez sur le bouton ci-dessus pour lister — peut prendre "
                                               "quelques secondes)"))
        self.pc_software_text.configure(state="disabled")

        add_frame = ttk.LabelFrame(content, text="Ajouter cet ordinateur au parc", padding=15)
        add_frame.pack(fill="x", pady=6)

        ttk.Label(add_frame, text="Client :").grid(row=0, column=0, sticky="w", padx=(0, 8), pady=4)
        self.pc_add_client_var = tk.StringVar()
        self.combo_pc_add_client = ttk.Combobox(add_frame, textvariable=self.pc_add_client_var,
                                                 state="readonly", width=30)
        self.combo_pc_add_client.grid(row=0, column=1, sticky="w", pady=4)

        ttk.Label(add_frame, text="Type de machine :").grid(row=1, column=0, sticky="w", padx=(0, 8), pady=4)
        self.pc_add_type_var = tk.StringVar(value=tr(TYPES_MACHINE[0]))
        ttk.Combobox(add_frame, textvariable=self.pc_add_type_var, values=tr_list(TYPES_MACHINE),
                     state="readonly", width=30).grid(row=1, column=1, sticky="w", pady=4)

        ttk.Button(add_frame, text="➕ Ajouter comme nouvelle machine",
                   command=self._add_pc_as_machine).grid(row=2, column=0, columnspan=2, pady=(10, 0))
        # Pas de détection ici : elle se fait à la première ouverture de l'onglet (voir _on_tab_changed),
        # en arrière-plan, pour ne pas ralentir le démarrage du logiciel.

    def _refresh_pc_info(self):
        if self._pc_info_loading:
            return
        self._pc_info_loading = True
        self._status("Détection des informations de l'ordinateur...")
        for label_widget in self.pc_info_labels.values():
            label_widget.configure(text="…")
        self.pc_disques_detail_label.configure(text="…")
        self.pc_interfaces_detail_label.configure(text="…")
        self._run_in_thread(get_local_pc_info, self._on_pc_info_loaded)

    def _on_pc_info_loaded(self, info, error):
        self._pc_info_loading = False
        self._pc_info_loaded = True
        if error is not None or not info:
            self._status("Prêt.")
            for label_widget in self.pc_info_labels.values():
                label_widget.configure(text="(non détecté)")
            self.pc_disques_detail_label.configure(text="(non détecté)")
            self.pc_interfaces_detail_label.configure(text="(non détecté)")
            messagebox.showerror(
                APP_NAME, tr("Impossible de détecter les informations de cet ordinateur : {err}", err=error))
            return
        self._current_pc_info = info
        self._apply_pc_info(info)
        self._status("Prêt.")

    def _apply_pc_info(self, info):
        for key, label_widget in self.pc_info_labels.items():
            value = info.get(key, "")
            label_widget.configure(text=str(value) if value not in ("", None) else "(non détecté)")
        self.pc_disques_detail_label.configure(text=info.get("disques_detail") or "(non détecté)")
        self.pc_interfaces_detail_label.configure(text=info.get("toutes_interfaces") or "(non détecté)")

    def _set_readonly_text(self, widget, text):
        widget.configure(state="normal")
        widget.delete("1.0", "end")
        widget.insert("end", text)
        widget.configure(state="disabled")

    def _list_installed_software(self):
        self._status("Récupération de la liste des logiciels installés...")
        self._set_readonly_text(self.pc_software_text, tr("Chargement..."))

        def done(result, error):
            output = tr("Erreur : {err}", err=error) if error is not None else (result[1] if result else "")
            self._set_readonly_text(self.pc_software_text, output or tr("(aucun résultat)"))
            self._software_listed = True
            self._status("Prêt.")

        self._run_in_thread(action_liste_logiciels, done)

    def _refresh_pc_add_client_combo(self):
        names = self._client_label_maps()[2]
        self.combo_pc_add_client["values"] = names
        if names and self.pc_add_client_var.get() not in names:
            self.pc_add_client_var.set(names[0])

    def _add_pc_as_machine(self):
        client_name = self.pc_add_client_var.get()
        if not client_name:
            messagebox.showwarning(APP_NAME, "Créez d'abord un client, puis sélectionnez-le dans la liste.")
            return
        client_id = self._client_id_by_name(client_name)
        if not client_id:
            messagebox.showwarning(APP_NAME, "Client invalide.")
            return

        info = self._current_pc_info
        if not info:   # pas encore détecté : on le fait maintenant (quelques secondes)
            self.config(cursor="watch")
            self.update_idletasks()
            try:
                info = get_local_pc_info()
            finally:
                self.config(cursor="")
            self._current_pc_info = info
        na = "N/A"
        caracteristiques = "\n".join([
            tr("Fabricant : {fab} — Modèle : {mod}", fab=info.get("fabricant") or na, mod=info.get("modele_pc") or na),
            tr("CPU : {cpu} ({phys} cœurs phys. / {log} logiques)", cpu=info.get("processeur") or na,
               phys=info.get("coeurs_physiques") or "?", log=info.get("coeurs_logiques") or "?"),
            tr("RAM : {ram} Go", ram=info.get("ram_go") or na),
            tr("GPU : {gpu}", gpu=info.get("gpu") or na),
            tr("Carte mère : {mb} — BIOS : {bios}", mb=info.get("carte_mere") or na, bios=info.get("bios_version") or na),
            tr("Disque total : {total} Go ({free} Go libres)", total=info.get("disque_total_go") or na,
               free=info.get("disque_libre_go") or na),
            tr("Réseau : IP {ip} — MAC {mac} ({nic})", ip=info.get("adresse_ip") or na,
               mac=info.get("adresse_mac") or na, nic=info.get("carte_reseau") or na),
            tr("OS : {os} ({ver})", os=info.get("os") or na, ver=info.get("os_version") or ""),
        ])

        data = {
            "client_id": client_id,
            "type": canon(self.pc_add_type_var.get()),
            "marque": info.get("fabricant") or info.get("hostname") or "",
            "modele": info.get("modele_pc") or info.get("os") or "",
            "numero_serie": info.get("numero_serie") or "",
            "date_achat": "",
            "fin_garantie": "",
            "statut": "En service",
            "caracteristiques": caracteristiques,
            "notes": tr("Ajoutée automatiquement depuis l'onglet Infos PC."),
            "photo_path": "",
        }
        if self.db.machine_exists_for_client(client_id, data["numero_serie"]):
            if not messagebox.askyesno(
                    APP_NAME,
                    tr("Une machine avec le même numéro de série ({serie}) existe déjà "
                       "chez « {client} ».\n\nL'ajouter quand même ?", serie=data["numero_serie"], client=client_name)):
                return
        self.db.add_machine(data)
        self._refresh_machines()
        messagebox.showinfo(APP_NAME, tr("Machine ajoutée au parc de « {client} ».", client=client_name))
        self._status("Machine ajoutée depuis Infos PC.")

    def _refresh_maintenance_machine_combo(self):
        id_by_label = self._machine_label_maps()[0]
        self._maintenance_machine_map = {tr("Aucune"): None}
        self._maintenance_machine_map.update(id_by_label)
        self.combo_maintenance_machine["values"] = list(self._maintenance_machine_map.keys())
        if self.maintenance_machine_var.get() not in self._maintenance_machine_map:
            self.maintenance_machine_var.set(tr("Aucune"))

    def _console_log(self, text, **kw):
        self._console_dirty = True
        self.maintenance_console.configure(state="normal")
        self.maintenance_console.insert("end", tr(text, **kw) + "\n")
        self.maintenance_console.see("end")
        self.maintenance_console.configure(state="disabled")

    def _clear_console(self):
        # Le widget est en lecture seule : il faut le déverrouiller pour pouvoir l'effacer.
        self.maintenance_console.configure(state="normal")
        self.maintenance_console.delete("1.0", "end")
        self.maintenance_console.configure(state="disabled")

    def _run_in_thread(self, func, on_done):
        """Exécute func() dans un thread ; on_done(résultat, erreur) est rappelé dans le thread de l'interface."""
        results = queue.Queue()

        def worker():
            try:
                results.put((func(), None))
            except Exception as e:  # noqa: BLE001 - on remonte l'erreur à l'interface
                results.put((None, e))

        threading.Thread(target=worker, daemon=True).start()

        def poll():
            try:
                result, error = results.get_nowait()
            except queue.Empty:
                self.after(150, poll)
                return
            on_done(result, error)

        self.after(150, poll)

    def _set_actions_enabled(self, enabled):
        for btn in self._action_buttons:
            btn.configure(state="normal" if enabled else "disabled")
        self.btn_cancel.configure(state="disabled" if enabled else "normal")

    def _cancel_action(self):
        cancel_current_command()
        self._console_log("⛔ Annulation demandée...")

    def _relaunch_admin(self):
        if messagebox.askyesno(APP_NAME, "Relancer le logiciel avec les droits administrateur ?\n\n"
                                         "Windows va demander une confirmation, puis vous devrez saisir "
                                         "à nouveau votre mot de passe."):
            if relaunch_as_admin():
                self.destroy()
            else:
                messagebox.showerror(APP_NAME, "La demande d'élévation a été refusée ou a échoué.")

    def _run_maintenance_action(self, label, func, sensitive):
        if self._action_running:
            messagebox.showinfo(APP_NAME, "Une action est déjà en cours. Attendez sa fin ou annulez-la.")
            return
        if sensitive:
            if not messagebox.askyesno(APP_NAME, tr("Confirmer l'exécution de : « {label} » ?\n\n"
                                                    "Cette action modifie le système.", label=tr(label))):
                return

        self._action_running = True
        self._set_actions_enabled(False)
        self._status("Exécution : {label}...", label=tr(label))
        self._console_log("\n>>> {label} — {heure}", label=tr(label), heure=datetime.now().strftime("%H:%M:%S"))
        self._console_log("⏳ En cours (certaines actions durent plusieurs minutes — la fenêtre reste utilisable)...")

        machine_id = self._maintenance_machine_map.get(self.maintenance_machine_var.get())
        self._run_in_thread(func, lambda result, error: self._on_action_done(label, machine_id, result, error))

    def _on_action_done(self, label, machine_id, result, error):
        if error is not None:
            success, output = False, tr("Erreur inattendue : {err}", err=error)
        else:
            success, output = result
        self._console_log(output)
        self._console_log("✔ Terminé avec succès" if success else "✘ Terminé avec erreur")
        self._action_running = False
        self._set_actions_enabled(True)
        self._status("Prêt.")

        # Journalisation optionnelle en tant qu'intervention si une machine est rattachée
        if machine_id:
            self.db.add_intervention({
                "machine_id": machine_id,
                "date_intervention": date.today().isoformat(),
                "type": "Maintenance",
                "description": tr("Action rapide : {label}\n\nRésultat :\n{sortie}", label=tr(label), sortie=output[:500]),
                "statut": "Résolu" if success else "En cours",
                "technicien": "",
            })
            self._refresh_interventions()
            self._console_log("→ Intervention journalisée sur la machine sélectionnée.")

    # --- Fonctions globales ---

    def _refresh_all(self):
        self._refresh_clients()
        self._refresh_machines()
        self._refresh_interventions()
        self._refresh_contrats()
        self._refresh_planning()
        self._refresh_maintenance_machine_combo()
        self._refresh_pc_add_client_combo()
        self._refresh_accueil()

    def _change_password(self):
        current = simpledialog.askstring(APP_NAME, "Mot de passe actuel :", show="*", parent=self)
        if current is None:
            return
        if not verify_password(current):
            messagebox.showerror(APP_NAME, "Mot de passe actuel incorrect.")
            return
        new_pwd = simpledialog.askstring(APP_NAME, "Nouveau mot de passe :", show="*", parent=self)
        if not new_pwd:
            return
        confirm = simpledialog.askstring(APP_NAME, "Confirmez le nouveau mot de passe :", show="*", parent=self)
        if new_pwd != confirm:
            messagebox.showerror(APP_NAME, "Les mots de passe ne correspondent pas.")
            return
        set_password(new_pwd)
        messagebox.showinfo(APP_NAME, "Mot de passe modifié.")

    def _open_folder(self, path):
        try:
            os.makedirs(path, exist_ok=True)
            if platform.system() == "Windows":
                os.startfile(path)
            elif platform.system() == "Darwin":
                subprocess.Popen(["open", path])
            else:
                subprocess.Popen(["xdg-open", path])
        except Exception as e:
            messagebox.showerror(APP_NAME, tr("Impossible d'ouvrir le dossier : {err}", err=e))

    def _open_backup_folder(self):
        self._open_folder(BACKUP_DIR)

    def _backup_db(self):
        """Sauvegarde manuelle : archive ZIP (base + photos) ou base seule (.db), copie cohérente via SQLite."""
        dest = filedialog.asksaveasfilename(
            defaultextension=".zip",
            filetypes=[("Archive ZIP (base + photos)", "*.zip"), ("Base SQLite seule", "*.db")],
            initialfile=f"parc_backup_{datetime.now().strftime('%Y%m%d_%H%M%S')}.zip"
        )
        if not dest:
            return
        try:
            if dest.lower().endswith(".db"):
                backup_db_file(self.db.path, dest)
                detail = tr("Base de données seule (sans les photos).")
            else:
                if not dest.lower().endswith(".zip"):
                    dest += ".zip"
                tmp_dir = tempfile.mkdtemp(prefix="parc_bak_")
                try:
                    tmp_db = os.path.join(tmp_dir, "parc.db")
                    backup_db_file(self.db.path, tmp_db)
                    nb_photos = 0
                    with zipfile.ZipFile(dest, "w", zipfile.ZIP_DEFLATED) as archive:
                        archive.write(tmp_db, "parc.db")
                        if os.path.isdir(PHOTOS_DIR):
                            for name in sorted(os.listdir(PHOTOS_DIR)):
                                full = os.path.join(PHOTOS_DIR, name)
                                if os.path.isfile(full):
                                    archive.write(full, f"photos/{name}")
                                    nb_photos += 1
                finally:
                    shutil.rmtree(tmp_dir, ignore_errors=True)
                detail = tr("Base de données + {n} photo(s).", n=nb_photos)
        except Exception as e:
            messagebox.showerror(APP_NAME, tr("La sauvegarde a échoué :\n{err}", err=e))
            return
        messagebox.showinfo(APP_NAME, tr("Sauvegarde effectuée :\n{dest}\n\n{detail}\n"
                                         "(Le mot de passe — config.json — n'est volontairement pas inclus.)",
                                         dest=dest, detail=detail))

    def _export_csv(self, table):
        if table == "clients":
            rows = self.db.get_clients()
            fieldnames = ["id", "nom", "contact_nom", "telephone", "email", "adresse", "notes"]
        elif table == "machines":
            rows = self.db.get_machines()
            fieldnames = ["id", "client_nom", "type", "marque", "modele", "numero_serie",
                          "date_achat", "fin_garantie", "statut", "caracteristiques", "notes"]
        elif table == "contrats":
            rows = self.db.get_contrats()
            fieldnames = ["id", "client_nom", "reference", "type_contrat", "date_debut", "date_fin", "notes"]
        elif table == "taches":
            rows = self.db.get_taches()
            fieldnames = ["id", "client_nom", "marque", "modele", "libelle", "frequence", "prochaine",
                          "derniere", "notes"]
        else:
            rows = self.db.get_interventions()
            fieldnames = ["id", "client_nom", "marque", "modele", "numero_serie", "date_intervention",
                          "heure_debut", "heure_fin", "type", "technicien", "description", "travaux", "pieces",
                          "statut"]

        if not rows:
            messagebox.showinfo(APP_NAME, "Aucune donnée à exporter.")
            return

        dest = filedialog.asksaveasfilename(
            defaultextension=".csv",
            filetypes=[("CSV", "*.csv")],
            initialfile=f"{table}_{datetime.now().strftime('%Y%m%d')}.csv"
        )
        if not dest:
            return

        try:
            # Séparateur « ; » : c'est celui qu'attend Excel en version française (sinon tout tient dans une colonne).
            with open(dest, "w", newline="", encoding="utf-8-sig") as f:
                writer = csv.DictWriter(f, fieldnames=fieldnames, extrasaction="ignore", delimiter=";")
                writer.writeheader()
                for r in rows:
                    writer.writerow(dict(r))
        except OSError as e:
            messagebox.showerror(APP_NAME, tr("Impossible d'écrire le fichier :\n{err}\n\n"
                                              "(Il est peut-être déjà ouvert dans Excel.)", err=e))
            return

        messagebox.showinfo(APP_NAME, tr("Export terminé :\n{dest}", dest=dest))

    def _export_client_pdf(self):
        if not REPORTLAB_AVAILABLE:
            messagebox.showerror(
                APP_NAME,
                "La génération de PDF nécessite le module 'reportlab'.\n"
                "Installez-le avec : pip install reportlab"
            )
            return
        sel = self.tree_clients.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Sélectionnez un client pour générer sa fiche.")
            return
        client_id = int(sel[0])
        client = self.db.get_client(client_id)
        machines = self.db.get_machines(client_id=client_id)
        contrats = self.db.get_contrats(client_id=client_id)

        dest = filedialog.asksaveasfilename(
            defaultextension=".pdf",
            filetypes=[("PDF", "*.pdf")],
            initialfile=f"fiche_{safe_filename(client['nom'])}.pdf"
        )
        if not dest:
            return

        styles = getSampleStyleSheet()
        title_style = ParagraphStyle("TitleCustom", parent=styles["Title"], fontSize=18, spaceAfter=4)
        subtitle_style = ParagraphStyle("Subtitle", parent=styles["Normal"], fontSize=10, textColor=colors.grey)
        h2_style = ParagraphStyle("H2Custom", parent=styles["Heading2"], spaceBefore=14, spaceAfter=6)
        cell_style = ParagraphStyle("Cell", parent=styles["Normal"], fontSize=8, leading=10)
        head_style = ParagraphStyle("Head", parent=cell_style, textColor=colors.white, fontName="Helvetica-Bold")
        info_style = ParagraphStyle("Info", parent=styles["Normal"], fontSize=9, leading=11)

        def txt(value):
            """Texte sûr pour ReportLab : les < > & saisis par l'utilisateur ne doivent pas être lus comme du balisage."""
            if value is None or str(value).strip() == "":
                return "-"
            return xml_escape(str(value)).replace("\n", "<br/>")

        def make_table(header, rows, widths_mm):
            data = [[Paragraph(f"<b>{xml_escape(tr(h))}</b>", head_style) for h in header]]
            for row in rows:
                data.append([Paragraph(txt(c), cell_style) for c in row])
            t = Table(data, colWidths=[w * mm for w in widths_mm], repeatRows=1)
            t.setStyle(TableStyle([
                ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#2c3e50")),
                ("GRID", (0, 0), (-1, -1), 0.5, colors.grey),
                ("ROWBACKGROUNDS", (0, 1), (-1, -1), [colors.white, colors.HexColor("#f2f2f2")]),
                ("VALIGN", (0, 0), (-1, -1), "TOP"),
                ("TOPPADDING", (0, 0), (-1, -1), 3),
                ("BOTTOMPADDING", (0, 0), (-1, -1), 3),
            ]))
            return t

        doc = SimpleDocTemplate(dest, pagesize=A4, topMargin=18 * mm, bottomMargin=18 * mm,
                                leftMargin=15 * mm, rightMargin=15 * mm)   # largeur utile : 180 mm
        elements = []
        title = Paragraph(tr("Fiche client — {nom}", nom=txt(client["nom"])), title_style)
        try:   # bandeau Ohm & Octet complet (fond blanc), proportions respectées
            banner = Image.open(io.BytesIO(get_logo_bytes("banner_light"))) if PIL_AVAILABLE else None
            ratio = (banner.height / banner.width) if banner else 0.269
            elements.append(RLImage(io.BytesIO(get_logo_bytes("banner_light")),
                                    width=75 * mm, height=75 * mm * ratio, hAlign="LEFT"))
            elements.append(Spacer(1, 6))
        except Exception:
            pass
        elements.append(title)

        def draw_footer(canvas, doc_):
            canvas.saveState()
            canvas.setFont("Helvetica", 7.5)
            canvas.setFillColor(colors.grey)
            canvas.drawCentredString(
                A4[0] / 2, 9 * mm,
                f"{APP_NAME}  |  {BRAND_EMAIL}  |  {BRAND_URL.replace('https://', '')}      "
                + tr("page {n}", n=doc_.page))
            canvas.restoreState()

        elements.append(Paragraph(tr("Générée le {date}", date=local_date(date.today().isoformat())), subtitle_style))
        elements.append(Spacer(1, 10))

        # Coordonnées
        infos = [
            [Paragraph(f"<b>{tr('Contact')}</b>", info_style), Paragraph(txt(client["contact_nom"]), info_style)],
            [Paragraph(f"<b>{tr('Téléphone')}</b>", info_style), Paragraph(txt(client["telephone"]), info_style)],
            [Paragraph(f"<b>{tr('Email')}</b>", info_style), Paragraph(txt(client["email"]), info_style)],
            [Paragraph(f"<b>{tr('Adresse')}</b>", info_style), Paragraph(txt(client["adresse"]), info_style)],
        ]
        t = Table(infos, colWidths=[35 * mm, 145 * mm])
        t.setStyle(TableStyle([("VALIGN", (0, 0), (-1, -1), "TOP"), ("BOTTOMPADDING", (0, 0), (-1, -1), 4)]))
        elements.append(t)
        if client["notes"]:
            elements.append(Spacer(1, 6))
            elements.append(Paragraph(f"<b>{tr('Notes :')}</b> {txt(client['notes'])}", styles["Normal"]))

        # Machines
        elements.append(Paragraph(tr("Parc machines"), h2_style))
        if machines:
            rows = [[tr(m["type"]), f"{m['marque'] or ''} {m['modele'] or ''}".strip(), m["numero_serie"],
                     tr(m["statut"]), local_date(m["fin_garantie"])] for m in machines]
            elements.append(make_table(["Type", "Marque / Modèle", "N° série", "Statut", "Fin garantie"],
                                       rows, [26, 52, 42, 30, 30]))
        else:
            elements.append(Paragraph(tr("Aucune machine enregistrée."), styles["Normal"]))

        # Historique des interventions (toutes les machines du client)
        elements.append(Paragraph(tr("Historique des interventions"), h2_style))
        all_interventions = []
        for m in machines:
            all_interventions += self.db.get_interventions(machine_id=m["id"])
        all_interventions.sort(key=lambda i: i["date_intervention"] or "", reverse=True)
        if all_interventions:
            rows = []
            for i in all_interventions:
                description = (i["description"] or "").strip()
                if len(description) > 1500:
                    description = description[:1500] + "…"
                rows.append([local_date(i["date_intervention"]),
                             f"{i['marque'] or ''} {i['modele'] or ''}".strip(),
                             tr(i["type"]), i["technicien"], tr(i["statut"]), description])
            elements.append(make_table(["Date", "Machine", "Type", "Technicien", "Statut", "Description"],
                                       rows, [22, 36, 22, 24, 24, 52]))
        else:
            elements.append(Paragraph(tr("Aucune intervention enregistrée."), styles["Normal"]))

        # Contrats
        if contrats:
            elements.append(Paragraph(tr("Contrats"), h2_style))
            rows = [[c["reference"], tr(c["type_contrat"]), local_date(c["date_debut"]), local_date(c["date_fin"]),
                     c["notes"]] for c in contrats]
            elements.append(make_table(["Référence", "Type", "Début", "Fin", "Notes"],
                                       rows, [38, 48, 26, 26, 42]))

        try:
            doc.build(elements, onFirstPage=draw_footer, onLaterPages=draw_footer)
        except Exception as e:
            messagebox.showerror(APP_NAME, tr("Impossible de générer le PDF :\n{err}\n\n"
                                              "(Le fichier est peut-être déjà ouvert dans un autre programme.)", err=e))
            return
        messagebox.showinfo(APP_NAME, tr("Fiche PDF générée :\n{dest}", dest=dest))

    def _export_bon_pdf(self):
        if not REPORTLAB_AVAILABLE:
            messagebox.showerror(
                APP_NAME,
                "La génération de PDF nécessite le module 'reportlab'.\n"
                "Installez-le avec : pip install reportlab"
            )
            return
        sel = self.tree_interventions.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Sélectionnez une intervention pour éditer son bon.")
            return
        intervention = self.db.get_intervention_full(int(sel[0]))
        if not intervention:
            return
        dest = filedialog.asksaveasfilename(
            defaultextension=".pdf", filetypes=[("PDF", "*.pdf")],
            initialfile=f"bon_{bon_number(intervention)}_{safe_filename(intervention['client_nom'])}.pdf")
        if not dest:
            return
        try:
            self._build_bon_pdf(intervention["id"], dest)
        except Exception as e:
            messagebox.showerror(APP_NAME, tr("Impossible de générer le PDF :\n{err}\n\n"
                                              "(Le fichier est peut-être déjà ouvert dans un autre programme.)", err=e))
            return
        self._status("Bon d'intervention généré.")
        if messagebox.askyesno(APP_NAME, tr("Bon d'intervention généré :\n{dest}\n\nL'ouvrir maintenant ?",
                                            dest=dest)):
            try:
                os.startfile(dest)
            except (AttributeError, OSError):
                pass

    def _build_bon_pdf(self, intervention_id, dest):
        """Bon d'intervention à faire signer sur place : client, machine, horaires, travaux, pièces, signatures."""
        i = self.db.get_intervention_full(intervention_id)
        styles = getSampleStyleSheet()
        title_style = ParagraphStyle("BonTitle", parent=styles["Title"], fontSize=17, spaceAfter=2, alignment=0)
        subtitle_style = ParagraphStyle("BonSub", parent=styles["Normal"], fontSize=10, textColor=colors.grey)
        h_style = ParagraphStyle("BonH", parent=styles["Normal"], fontName="Helvetica-Bold", fontSize=9.5,
                                 textColor=colors.HexColor(COLORS["primary_dark"]), spaceBefore=10, spaceAfter=3)
        body_style = ParagraphStyle("BonBody", parent=styles["Normal"], fontSize=9.5, leading=12.5)
        small_style = ParagraphStyle("BonSmall", parent=body_style, fontSize=8.5, leading=11)
        head_style = ParagraphStyle("BonHead", parent=small_style, textColor=colors.white, fontName="Helvetica-Bold")
        sign_style = ParagraphStyle("BonSign", parent=small_style, textColor=colors.HexColor("#4b5563"))
        grey_line = colors.HexColor("#9ca3af")

        def txt(value):
            if value is None or str(value).strip() == "":
                return "-"
            return xml_escape(str(value)).replace("\n", "<br/>")

        def boxed(paragraph):
            t = Table([[paragraph]], colWidths=[180 * mm])
            t.setStyle(TableStyle([("BOX", (0, 0), (-1, -1), 0.6, grey_line),
                                   ("TOPPADDING", (0, 0), (-1, -1), 5), ("BOTTOMPADDING", (0, 0), (-1, -1), 6),
                                   ("LEFTPADDING", (0, 0), (-1, -1), 6)]))
            return t

        doc = SimpleDocTemplate(dest, pagesize=A4, topMargin=15 * mm, bottomMargin=18 * mm,
                                leftMargin=15 * mm, rightMargin=15 * mm)   # largeur utile : 180 mm
        elements = []
        try:   # bandeau Ohm & Octet complet (fond blanc), proportions respectées
            banner_bytes = get_logo_bytes("banner_light")
            ratio = 0.269
            if PIL_AVAILABLE:
                banner = Image.open(io.BytesIO(banner_bytes))
                ratio = banner.height / banner.width
            elements.append(RLImage(io.BytesIO(banner_bytes), width=62 * mm, height=62 * mm * ratio, hAlign="LEFT"))
            elements.append(Spacer(1, 6))
        except Exception:
            pass
        elements.append(Paragraph(xml_escape(tr("BON D'INTERVENTION N° {num}", num=bon_number(i))), title_style))
        elements.append(Paragraph(xml_escape(tr("Intervention du {date}", date=local_date(i["date_intervention"]))),
                                  subtitle_style))
        elements.append(Spacer(1, 8))

        client_lines = [f"<b>{txt(i['client_nom'])}</b>"]
        if i["contact_nom"]:
            client_lines.append(xml_escape(tr("Contact : {v}", v=i["contact_nom"])))
        if i["adresse"]:
            client_lines.append(txt(i["adresse"]))
        contact = " · ".join(txt(v) for v in (i["telephone"], i["email"]) if v)
        if contact:
            client_lines.append(contact)
        machine_name = " ".join(v for v in (tr(i["machine_type"] or ""), i["marque"] or "", i["modele"] or "") if v)
        machine_lines = [f"<b>{txt(machine_name)}</b>",
                         xml_escape(tr("N° de série : {v}", v=i["numero_serie"] or "-"))]
        if i["fin_garantie"]:
            ended = (days_until(i["fin_garantie"]) or 0) < 0
            machine_lines.append(xml_escape(tr("Garantie terminée le {date}" if ended else "Garantie jusqu'au {date}",
                                               date=local_date(i["fin_garantie"]))))
        blocks = Table([[Paragraph(xml_escape(tr("CLIENT")), h_style), Paragraph(xml_escape(tr("MACHINE")), h_style)],
                        [Paragraph("<br/>".join(client_lines), body_style),
                         Paragraph("<br/>".join(machine_lines), body_style)]],
                       colWidths=[90 * mm, 90 * mm])
        blocks.setStyle(TableStyle([("VALIGN", (0, 0), (-1, -1), "TOP"),
                                    ("BOX", (0, 0), (0, -1), 0.6, grey_line),
                                    ("BOX", (1, 0), (1, -1), 0.6, grey_line),
                                    ("TOPPADDING", (0, 0), (-1, 0), 0), ("BOTTOMPADDING", (0, -1), (-1, -1), 7)]))
        elements.append(blocks)
        elements.append(Spacer(1, 10))

        header = [tr("Type"), tr("Technicien"), tr("Arrivée"), tr("Départ"), tr("Durée")]
        values = [tr(i["type"] or ""), i["technicien"], i["heure_debut"], i["heure_fin"], intervention_duration(i)]
        table = Table([[Paragraph(f"<b>{xml_escape(h)}</b>", head_style) for h in header],
                       [Paragraph(txt(v), small_style) for v in values]],
                      colWidths=[42 * mm, 48 * mm, 30 * mm, 30 * mm, 30 * mm])
        table.setStyle(TableStyle([("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#2c3e50")),
                                   ("GRID", (0, 0), (-1, -1), 0.5, colors.grey),
                                   ("TOPPADDING", (0, 0), (-1, -1), 4), ("BOTTOMPADDING", (0, 0), (-1, -1), 4)]))
        elements.append(table)

        for title, value in ((tr("Problème signalé"), i["description"]), (tr("Travaux réalisés"), i["travaux"]),
                             (tr("Pièces utilisées"), i["pieces"])):
            elements.append(Paragraph(xml_escape(title.upper()), h_style))
            elements.append(boxed(Paragraph(txt(value), body_style)))
        elements.append(Spacer(1, 8))
        elements.append(Paragraph(f"<b>{xml_escape(tr('Statut'))} :</b> {txt(tr(i['statut'] or ''))}", body_style))
        elements.append(Spacer(1, 14))

        signatures = Table(
            [[Paragraph(f"<b>{xml_escape(tr('Le technicien'))}</b><br/>{xml_escape(tr('Nom, date et signature'))}",
                        sign_style),
              Paragraph(f"<b>{xml_escape(tr('Le client — « bon pour accord »'))}</b><br/>"
                        f"{xml_escape(tr('Nom, date et signature'))}", sign_style)]],
            colWidths=[90 * mm, 90 * mm], rowHeights=[34 * mm])
        signatures.setStyle(TableStyle([("BOX", (0, 0), (0, 0), 0.8, colors.HexColor("#6b7280")),
                                        ("BOX", (1, 0), (1, 0), 0.8, colors.HexColor("#6b7280")),
                                        ("VALIGN", (0, 0), (-1, -1), "TOP")]))
        elements.append(signatures)

        def draw_footer(canvas, doc_):
            canvas.saveState()
            canvas.setFont("Helvetica", 7.5)
            canvas.setFillColor(colors.grey)
            canvas.drawCentredString(
                A4[0] / 2, 9 * mm,
                f"{APP_NAME}  |  {BRAND_EMAIL}  |  {BRAND_URL.replace('https://', '')}      "
                + tr("page {n}", n=doc_.page))
            canvas.restoreState()

        doc.build(elements, onFirstPage=draw_footer, onLaterPages=draw_footer)

    def _show_about(self):
        messagebox.showinfo(
            tr("À propos — {app}", app=APP_NAME),
            tr("{app} — {product}\nVersion {version}\n\n"
               "Logiciel de gestion de parc informatique.\n"
               "Base de données locale SQLite — mono-utilisateur.\n\n"
               "Contact : {email}\n"
               "Site : {url}\n"
               "Langue : {lang}",
               app=APP_NAME, product=tr(PRODUCT_NAME), version=APP_VERSION,
               email=BRAND_EMAIL, url=BRAND_URL, lang=LANGUAGES[CURRENT_LANG])
        )


# ---------------------------------------------------------------------------
# Traductions de l'interface : (français, English, Español, Deutsch, Italiano)
# Le français est la clé. Pour corriger ou ajouter une traduction, modifier uniquement cette table.
# ---------------------------------------------------------------------------
TRANSLATIONS = [
    ('En service',
     'In service',
     'En servicio',
     'Im Einsatz',
     'In servizio'),
    ('En panne',
     'Faulty',
     'Averiado',
     'Defekt',
     'Guasto'),
    ('En réparation',
     'Under repair',
     'En reparación',
     'In Reparatur',
     'In riparazione'),
    ('Hors service',
     'Out of service',
     'Fuera de servicio',
     'Außer Betrieb',
     'Fuori servizio'),
    ('PC fixe',
     'Desktop PC',
     'PC de sobremesa',
     'Desktop-PC',
     'PC desktop'),
    ('PC portable',
     'Laptop',
     'Portátil',
     'Laptop',
     'Portatile'),
    ('Serveur',
     'Server',
     'Servidor',
     'Server',
     'Server'),
    ('Imprimante',
     'Printer',
     'Impresora',
     'Drucker',
     'Stampante'),
    ('Écran',
     'Monitor',
     'Pantalla',
     'Bildschirm',
     'Monitor'),
    ('Réseau',
     'Network',
     'Red',
     'Netzwerk',
     'Rete'),
    ('Autre',
     'Other',
     'Otro',
     'Sonstiges',
     'Altro'),
    ('Panne',
     'Breakdown',
     'Avería',
     'Störung',
     'Guasto'),
    ('Maintenance',
     'Maintenance',
     'Mantenimiento',
     'Wartung',
     'Manutenzione'),
    ('Installation',
     'Installation',
     'Instalación',
     'Installation',
     'Installazione'),
    ('Mise à jour',
     'Update',
     'Actualización',
     'Aktualisierung',
     'Aggiornamento'),
    ('En cours',
     'In progress',
     'En curso',
     'In Bearbeitung',
     'In corso'),
    ('Résolu',
     'Resolved',
     'Resuelto',
     'Gelöst',
     'Risolto'),
    ('En attente de pièce',
     'Waiting for part',
     'A la espera de pieza',
     'Wartet auf Ersatzteil',
     'In attesa di ricambio'),
    ('Maintenance préventive',
     'Preventive maintenance',
     'Mantenimiento preventivo',
     'Vorbeugende Wartung',
     'Manutenzione preventiva'),
    ('Support illimité',
     'Unlimited support',
     'Soporte ilimitado',
     'Unbegrenzter Support',
     'Supporto illimitato'),
    ('Support à la carte',
     'Pay-as-you-go support',
     'Soporte a la carta',
     'Support nach Bedarf',
     'Supporto a consumo'),
    ('Contrat de service',
     'Service contract',
     'Contrato de servicio',
     'Servicevertrag',
     'Contratto di servizio'),
    ('Tous',
     'All',
     'Todos',
     'Alle',
     'Tutti'),
    ('Toutes',
     'All',
     'Todas',
     'Alle',
     'Tutte'),
    ('Aucune',
     'None',
     'Ninguna',
     'Keine',
     'Nessuna'),
    ('Gestion de Parc Informatique',
     'IT Asset Management',
     'Gestión de Parque Informático',
     'Verwaltung des IT-Bestands',
     'Gestione del Parco Informatico'),
    ('🌐 Langue',
     '🌐 Language',
     '🌐 Idioma',
     '🌐 Sprache',
     '🌐 Lingua'),
    ('🔒 Veuillez saisir votre mot de passe',
     '🔒 Please enter your password',
     '🔒 Introduzca su contraseña',
     '🔒 Bitte geben Sie Ihr Passwort ein',
     '🔒 Inserisci la tua password'),
    ('Se connecter',
     'Log in',
     'Iniciar sesión',
     'Anmelden',
     'Accedi'),
    ('Trop de tentatives. Fermeture du logiciel.',
     'Too many attempts. Closing the software.',
     'Demasiados intentos. Se cerrará el programa.',
     'Zu viele Versuche. Die Software wird geschlossen.',
     'Troppi tentativi. Chiusura del programma.'),
    ('Mot de passe incorrect ({restant} essai(s) restant(s))',
     'Incorrect password ({restant} attempt(s) left)',
     'Contraseña incorrecta ({restant} intento(s) restante(s))',
     'Falsches Passwort (noch {restant} Versuch(e))',
     'Password errata ({restant} tentativo/i rimasto/i)'),
    ('✨ Première utilisation',
     '✨ First use',
     '✨ Primer uso',
     '✨ Erste Verwendung',
     '✨ Primo utilizzo'),
    ('Définissez un mot de passe de démarrage',
     'Set a startup password',
     'Defina una contraseña de inicio',
     'Legen Sie ein Startpasswort fest',
     'Imposta una password di avvio'),
    ('Nouveau mot de passe :',
     'New password:',
     'Nueva contraseña:',
     'Neues Passwort:',
     'Nuova password:'),
    ('Confirmation :',
     'Confirm:',
     'Confirmación:',
     'Bestätigung:',
     'Conferma:'),
    ('Valider',
     'Confirm',
     'Aceptar',
     'Bestätigen',
     'Conferma'),
    ('Le mot de passe ne peut pas être vide.',
     'The password cannot be empty.',
     'La contraseña no puede estar vacía.',
     'Das Passwort darf nicht leer sein.',
     'La password non può essere vuota.'),
    ('Les mots de passe ne correspondent pas.',
     'The passwords do not match.',
     'Las contraseñas no coinciden.',
     'Die Passwörter stimmen nicht überein.',
     'Le password non corrispondono.'),
    ('Mot de passe actuel :',
     'Current password:',
     'Contraseña actual:',
     'Aktuelles Passwort:',
     'Password attuale:'),
    ('Mot de passe actuel incorrect.',
     'Current password is incorrect.',
     'La contraseña actual es incorrecta.',
     'Das aktuelle Passwort ist falsch.',
     'La password attuale non è corretta.'),
    ('Confirmez le nouveau mot de passe :',
     'Confirm the new password:',
     'Confirme la nueva contraseña:',
     'Bestätigen Sie das neue Passwort:',
     'Conferma la nuova password:'),
    ('Mot de passe modifié.',
     'Password changed.',
     'Contraseña modificada.',
     'Passwort geändert.',
     'Password modificata.'),
    ('Fichier',
     'File',
     'Archivo',
     'Datei',
     'File'),
    ('Sauvegarder (base + photos)...',
     'Back up (database + photos)...',
     'Copia de seguridad (base + fotos)...',
     'Sichern (Datenbank + Fotos)...',
     'Backup (database + foto)...'),
    ('Ouvrir le dossier des sauvegardes automatiques',
     'Open the automatic backups folder',
     'Abrir la carpeta de copias automáticas',
     'Ordner der automatischen Sicherungen öffnen',
     'Apri la cartella dei backup automatici'),
    ('Changer le mot de passe...',
     'Change password...',
     'Cambiar la contraseña...',
     'Passwort ändern...',
     'Cambia password...'),
    ('Quitter',
     'Quit',
     'Salir',
     'Beenden',
     'Esci'),
    ('Export',
     'Export',
     'Exportar',
     'Export',
     'Esporta'),
    ('Exporter les clients (CSV)',
     'Export customers (CSV)',
     'Exportar clientes (CSV)',
     'Kunden exportieren (CSV)',
     'Esporta i clienti (CSV)'),
    ('Exporter les machines (CSV)',
     'Export devices (CSV)',
     'Exportar equipos (CSV)',
     'Geräte exportieren (CSV)',
     'Esporta i dispositivi (CSV)'),
    ('Exporter les interventions (CSV)',
     'Export service calls (CSV)',
     'Exportar intervenciones (CSV)',
     'Einsätze exportieren (CSV)',
     'Esporta gli interventi (CSV)'),
    ('Exporter les contrats (CSV)',
     'Export contracts (CSV)',
     'Exportar contratos (CSV)',
     'Verträge exportieren (CSV)',
     'Esporta i contratti (CSV)'),
    ('Aide',
     'Help',
     'Ayuda',
     'Hilfe',
     'Aiuto'),
    ('À propos',
     'About',
     'Acerca de',
     'Über',
     'Informazioni'),
    ('À propos — {app}',
     'About — {app}',
     'Acerca de — {app}',
     'Über — {app}',
     'Informazioni — {app}'),
    ('{app} — {product}\nVersion {version}\n\nLogiciel de gestion de parc informatique.\nBase de données locale SQLite — mono-utilisateur.\n\nContact : {email}\nSite : {url}\nLangue : {lang}',
     '{app} — {product}\nVersion {version}\n\nIT asset management software.\nLocal SQLite database — single user.\n\nContact: {email}\nWebsite: {url}\nLanguage: {lang}',
     '{app} — {product}\nVersión {version}\n\nSoftware de gestión de parque informático.\nBase de datos SQLite local — un solo usuario.\n\nContacto: {email}\nSitio web: {url}\nIdioma: {lang}',
     '{app} — {product}\nVersion {version}\n\nSoftware zur Verwaltung des IT-Bestands.\nLokale SQLite-Datenbank — Einzelbenutzer.\n\nKontakt: {email}\nWebsite: {url}\nSprache: {lang}',
     '{app} — {product}\nVersione {version}\n\nSoftware di gestione del parco informatico.\nDatabase SQLite locale — utente singolo.\n\nContatto: {email}\nSito: {url}\nLingua: {lang}'),
    ('👥 Clients',
     '👥 Customers',
     '👥 Clientes',
     '👥 Kunden',
     '👥 Clienti'),
    ('🖥️ Machines',
     '🖥️ Devices',
     '🖥️ Equipos',
     '🖥️ Geräte',
     '🖥️ Dispositivi'),
    ('🛠️ Interventions',
     '🛠️ Service calls',
     '🛠️ Intervenciones',
     '🛠️ Einsätze',
     '🛠️ Interventi'),
    ('📄 Contrats',
     '📄 Contracts',
     '📄 Contratos',
     '📄 Verträge',
     '📄 Contratti'),
    ('🧰 Maintenance',
     '🧰 Maintenance',
     '🧰 Mantenimiento',
     '🧰 Wartung',
     '🧰 Manutenzione'),
    ('💻 Infos PC',
     '💻 PC info',
     '💻 Info del PC',
     '💻 PC-Infos',
     '💻 Info PC'),
    ("Une opération est en cours : changez de langue une fois qu'elle est terminée.",
     'An operation is in progress: change the language once it has finished.',
     'Hay una operación en curso: cambie el idioma cuando termine.',
     'Ein Vorgang läuft: Wechseln Sie die Sprache, sobald er beendet ist.',
     "Un'operazione è in corso: cambia lingua quando sarà terminata."),
    ('Prêt.',
     'Ready.',
     'Listo.',
     'Bereit.',
     'Pronto.'),
    ('Recherche :',
     'Search:',
     'Búsqueda:',
     'Suche:',
     'Cerca:'),
    ('Nouveau client',
     'New customer',
     'Nuevo cliente',
     'Neuer Kunde',
     'Nuovo cliente'),
    ('Modifier',
     'Edit',
     'Modificar',
     'Bearbeiten',
     'Modifica'),
    ('Supprimer',
     'Delete',
     'Eliminar',
     'Löschen',
     'Elimina'),
    ('Fiche PDF',
     'PDF sheet',
     'Ficha PDF',
     'PDF-Datenblatt',
     'Scheda PDF'),
    ('Nom / Raison sociale',
     'Name / Company',
     'Nombre / Razón social',
     'Name / Firma',
     'Nome / Ragione sociale'),
    ('Contact',
     'Contact',
     'Contacto',
     'Kontakt',
     'Contatto'),
    ('Téléphone',
     'Phone',
     'Teléfono',
     'Telefon',
     'Telefono'),
    ('Email',
     'Email',
     'Correo electrónico',
     'E-Mail',
     'Email'),
    ('Adresse',
     'Address',
     'Dirección',
     'Adresse',
     'Indirizzo'),
    ('Nom du contact',
     'Contact name',
     'Nombre del contacto',
     'Name des Ansprechpartners',
     'Nome del contatto'),
    ('Notes',
     'Notes',
     'Notas',
     'Notizen',
     'Note'),
    ('Notes :',
     'Notes:',
     'Notas:',
     'Notizen:',
     'Note:'),
    ('Le nom du client est obligatoire.',
     'The customer name is required.',
     'El nombre del cliente es obligatorio.',
     'Der Kundenname ist erforderlich.',
     'Il nome del cliente è obbligatorio.'),
    ("Client '{nom}' ajouté.",
     "Customer '{nom}' added.",
     "Cliente '{nom}' añadido.",
     "Kunde '{nom}' hinzugefügt.",
     "Cliente '{nom}' aggiunto."),
    ("Client '{nom}' modifié.",
     "Customer '{nom}' updated.",
     "Cliente '{nom}' modificado.",
     "Kunde '{nom}' geändert.",
     "Cliente '{nom}' modificato."),
    ('Client supprimé.',
     'Customer deleted.',
     'Cliente eliminado.',
     'Kunde gelöscht.',
     'Cliente eliminato.'),
    ('Sélectionnez un client à modifier.',
     'Select a customer to edit.',
     'Seleccione un cliente para modificar.',
     'Wählen Sie einen Kunden zum Bearbeiten aus.',
     'Seleziona un cliente da modificare.'),
    ('Sélectionnez un client à supprimer.',
     'Select a customer to delete.',
     'Seleccione un cliente para eliminar.',
     'Wählen Sie einen Kunden zum Löschen aus.',
     'Seleziona un cliente da eliminare.'),
    ('Modifier le client',
     'Edit customer',
     'Modificar cliente',
     'Kunde bearbeiten',
     'Modifica cliente'),
    ('Supprimer le client « {nom} » ?\n\nSeront aussi supprimés définitivement :\n  • {nb_machines} machine(s) et toutes leurs interventions\n  • {nb_contrats} contrat(s)\n\nUne sauvegarde automatique de la base est faite juste avant.',
     'Delete customer “{nom}”?\n\nThe following will also be permanently deleted:\n  • {nb_machines} device(s) and all their service calls\n  • {nb_contrats} contract(s)\n\nAn automatic backup of the database is made just before.',
     '¿Eliminar el cliente «{nom}»?\n\nTambién se eliminarán definitivamente:\n  • {nb_machines} equipo(s) y todas sus intervenciones\n  • {nb_contrats} contrato(s)\n\nJusto antes se hace una copia de seguridad automática de la base de datos.',
     'Kunde „{nom}“ löschen?\n\nFolgendes wird ebenfalls endgültig gelöscht:\n  • {nb_machines} Gerät(e) und alle zugehörigen Einsätze\n  • {nb_contrats} Vertrag/Verträge\n\nDirekt davor wird automatisch eine Sicherung der Datenbank erstellt.',
     'Eliminare il cliente «{nom}»?\n\nVerranno eliminati definitivamente anche:\n  • {nb_machines} dispositivo/i e tutti i relativi interventi\n  • {nb_contrats} contratto/i\n\nPrima viene eseguito un backup automatico del database.'),
    ('Client :',
     'Customer:',
     'Cliente:',
     'Kunde:',
     'Cliente:'),
    ('Statut :',
     'Status:',
     'Estado:',
     'Status:',
     'Stato:'),
    ('Nouvelle machine',
     'New device',
     'Nuevo equipo',
     'Neues Gerät',
     'Nuovo dispositivo'),
    ('Client',
     'Customer',
     'Cliente',
     'Kunde',
     'Cliente'),
    ('Type',
     'Type',
     'Tipo',
     'Typ',
     'Tipo'),
    ('Marque / Modèle',
     'Brand / Model',
     'Marca / Modelo',
     'Marke / Modell',
     'Marca / Modello'),
    ('N° de série',
     'Serial no.',
     'N.º de serie',
     'Seriennr.',
     'N. di serie'),
    ('N° série',
     'Serial no.',
     'N.º serie',
     'Seriennr.',
     'N. serie'),
    ('Fin garantie',
     'Warranty end',
     'Fin de garantía',
     'Garantieende',
     'Fine garanzia'),
    ('Statut',
     'Status',
     'Estado',
     'Status',
     'Stato'),
    ('Photo',
     'Photo',
     'Foto',
     'Foto',
     'Foto'),
    ('(aucune sélection)',
     '(no selection)',
     '(sin selección)',
     '(keine Auswahl)',
     '(nessuna selezione)'),
    ('(aucune photo)',
     '(no photo)',
     '(sin foto)',
     '(kein Foto)',
     '(nessuna foto)'),
    ('(fichier introuvable)',
     '(file not found)',
     '(archivo no encontrado)',
     '(Datei nicht gefunden)',
     '(file non trovato)'),
    ("(erreur d'affichage)",
     '(display error)',
     '(error de visualización)',
     '(Anzeigefehler)',
     '(errore di visualizzazione)'),
    ("(Pillow requis\npour l'aperçu)",
     '(Pillow required\nfor preview)',
     '(Se requiere Pillow\npara la vista previa)',
     '(Pillow erforderlich\nfür die Vorschau)',
     "(Pillow richiesto\nper l'anteprima)"),
    ("(aucun client - créez-en un d'abord)",
     '(no customer - create one first)',
     '(ningún cliente - cree uno primero)',
     '(kein Kunde - legen Sie zuerst einen an)',
     '(nessun cliente - creane uno prima)'),
    ("(aucune machine - créez-en une d'abord)",
     '(no device - create one first)',
     '(ningún equipo - cree uno primero)',
     '(kein Gerät - legen Sie zuerst eines an)',
     '(nessun dispositivo - creane uno prima)'),
    ('Marque',
     'Brand',
     'Marca',
     'Marke',
     'Marca'),
    ('Modèle',
     'Model',
     'Modelo',
     'Modell',
     'Modello'),
    ("Date d'achat",
     'Purchase date',
     'Fecha de compra',
     'Kaufdatum',
     'Data di acquisto'),
    ('Fin de garantie',
     'Warranty end',
     'Fin de la garantía',
     'Garantieende',
     'Fine della garanzia'),
    ('Caractéristiques (CPU/RAM/OS...)',
     'Specifications (CPU/RAM/OS...)',
     'Características (CPU/RAM/SO...)',
     'Eigenschaften (CPU/RAM/BS...)',
     'Caratteristiche (CPU/RAM/SO...)'),
    ("Créez d'abord un client avant d'ajouter une machine.",
     'Create a customer first before adding a device.',
     'Cree primero un cliente antes de añadir un equipo.',
     'Legen Sie zuerst einen Kunden an, bevor Sie ein Gerät hinzufügen.',
     'Crea prima un cliente prima di aggiungere un dispositivo.'),
    ('Client invalide.',
     'Invalid customer.',
     'Cliente no válido.',
     'Ungültiger Kunde.',
     'Cliente non valido.'),
    ('Machine ajoutée.',
     'Device added.',
     'Equipo añadido.',
     'Gerät hinzugefügt.',
     'Dispositivo aggiunto.'),
    ('Machine modifiée.',
     'Device updated.',
     'Equipo modificado.',
     'Gerät geändert.',
     'Dispositivo modificato.'),
    ('Machine supprimée.',
     'Device deleted.',
     'Equipo eliminado.',
     'Gerät gelöscht.',
     'Dispositivo eliminato.'),
    ('Sélectionnez une machine à modifier.',
     'Select a device to edit.',
     'Seleccione un equipo para modificar.',
     'Wählen Sie ein Gerät zum Bearbeiten aus.',
     'Seleziona un dispositivo da modificare.'),
    ('Sélectionnez une machine à supprimer.',
     'Select a device to delete.',
     'Seleccione un equipo para eliminar.',
     'Wählen Sie ein Gerät zum Löschen aus.',
     'Seleziona un dispositivo da eliminare.'),
    ('Modifier la machine',
     'Edit device',
     'Modificar equipo',
     'Gerät bearbeiten',
     'Modifica dispositivo'),
    ('Supprimer cette machine et ses interventions associées ?\n\nUne sauvegarde automatique de la base est faite juste avant.',
     'Delete this device and its related service calls?\n\nAn automatic backup of the database is made just before.',
     '¿Eliminar este equipo y sus intervenciones asociadas?\n\nJusto antes se hace una copia de seguridad automática de la base de datos.',
     'Dieses Gerät und die zugehörigen Einsätze löschen?\n\nDirekt davor wird automatisch eine Sicherung der Datenbank erstellt.',
     'Eliminare questo dispositivo e i relativi interventi?\n\nPrima viene eseguito un backup automatico del database.'),
    ('La sauvegarde automatique a échoué :\n{err}\n\nSupprimer quand même ?',
     'The automatic backup failed:\n{err}\n\nDelete anyway?',
     'La copia de seguridad automática ha fallado:\n{err}\n\n¿Eliminar de todos modos?',
     'Die automatische Sicherung ist fehlgeschlagen:\n{err}\n\nTrotzdem löschen?',
     'Il backup automatico non è riuscito:\n{err}\n\nEliminare comunque?'),
    ('Machine :',
     'Device:',
     'Equipo:',
     'Gerät:',
     'Dispositivo:'),
    ('Nouvelle intervention',
     'New service call',
     'Nueva intervención',
     'Neuer Einsatz',
     'Nuovo intervento'),
    ('Date',
     'Date',
     'Fecha',
     'Datum',
     'Data'),
    ('Machine',
     'Device',
     'Equipo',
     'Gerät',
     'Dispositivo'),
    ('Technicien',
     'Technician',
     'Técnico',
     'Techniker',
     'Tecnico'),
    ('Description',
     'Description',
     'Descripción',
     'Beschreibung',
     'Descrizione'),
    ("Créez d'abord une machine avant d'ajouter une intervention.",
     'Create a device first before adding a service call.',
     'Cree primero un equipo antes de añadir una intervención.',
     'Legen Sie zuerst ein Gerät an, bevor Sie einen Einsatz hinzufügen.',
     'Crea prima un dispositivo prima di aggiungere un intervento.'),
    ('Machine invalide.',
     'Invalid device.',
     'Equipo no válido.',
     'Ungültiges Gerät.',
     'Dispositivo non valido.'),
    ('Intervention ajoutée.',
     'Service call added.',
     'Intervención añadida.',
     'Einsatz hinzugefügt.',
     'Intervento aggiunto.'),
    ('Intervention modifiée.',
     'Service call updated.',
     'Intervención modificada.',
     'Einsatz geändert.',
     'Intervento modificato.'),
    ('Intervention supprimée.',
     'Service call deleted.',
     'Intervención eliminada.',
     'Einsatz gelöscht.',
     'Intervento eliminato.'),
    ('Sélectionnez une intervention à modifier.',
     'Select a service call to edit.',
     'Seleccione una intervención para modificar.',
     'Wählen Sie einen Einsatz zum Bearbeiten aus.',
     'Seleziona un intervento da modificare.'),
    ('Sélectionnez une intervention à supprimer.',
     'Select a service call to delete.',
     'Seleccione una intervención para eliminar.',
     'Wählen Sie einen Einsatz zum Löschen aus.',
     'Seleziona un intervento da eliminare.'),
    ("Modifier l'intervention",
     'Edit service call',
     'Modificar intervención',
     'Einsatz bearbeiten',
     'Modifica intervento'),
    ('Supprimer cette intervention ?',
     'Delete this service call?',
     '¿Eliminar esta intervención?',
     'Diesen Einsatz löschen?',
     'Eliminare questo intervento?'),
    ('Nouveau contrat',
     'New contract',
     'Nuevo contrato',
     'Neuer Vertrag',
     'Nuovo contratto'),
    ('Référence',
     'Reference',
     'Referencia',
     'Referenz',
     'Riferimento'),
    ('Début',
     'Start',
     'Inicio',
     'Beginn',
     'Inizio'),
    ('Fin',
     'End',
     'Fin',
     'Ende',
     'Fine'),
    ('Type de contrat',
     'Contract type',
     'Tipo de contrato',
     'Vertragsart',
     'Tipo di contratto'),
    ('Date de début',
     'Start date',
     'Fecha de inicio',
     'Startdatum',
     'Data di inizio'),
    ('Date de fin',
     'End date',
     'Fecha de fin',
     'Enddatum',
     'Data di fine'),
    ("Créez d'abord un client avant d'ajouter un contrat.",
     'Create a customer first before adding a contract.',
     'Cree primero un cliente antes de añadir un contrato.',
     'Legen Sie zuerst einen Kunden an, bevor Sie einen Vertrag hinzufügen.',
     'Crea prima un cliente prima di aggiungere un contratto.'),
    ('Contrat ajouté.',
     'Contract added.',
     'Contrato añadido.',
     'Vertrag hinzugefügt.',
     'Contratto aggiunto.'),
    ('Contrat modifié.',
     'Contract updated.',
     'Contrato modificado.',
     'Vertrag geändert.',
     'Contratto modificato.'),
    ('Contrat supprimé.',
     'Contract deleted.',
     'Contrato eliminado.',
     'Vertrag gelöscht.',
     'Contratto eliminato.'),
    ('Sélectionnez un contrat à modifier.',
     'Select a contract to edit.',
     'Seleccione un contrato para modificar.',
     'Wählen Sie einen Vertrag zum Bearbeiten aus.',
     'Seleziona un contratto da modificare.'),
    ('Sélectionnez un contrat à supprimer.',
     'Select a contract to delete.',
     'Seleccione un contrato para eliminar.',
     'Wählen Sie einen Vertrag zum Löschen aus.',
     'Seleziona un contratto da eliminare.'),
    ('Modifier le contrat',
     'Edit contract',
     'Modificar contrato',
     'Vertrag bearbeiten',
     'Modifica contratto'),
    ('Supprimer ce contrat ?',
     'Delete this contract?',
     '¿Eliminar este contrato?',
     'Diesen Vertrag löschen?',
     'Eliminare questo contratto?'),
    ('Contrats',
     'Contracts',
     'Contratos',
     'Verträge',
     'Contratti'),
    ('Garanties machines arrivant à échéance sous 30 jours :',
     'Device warranties expiring within 30 days:',
     'Garantías de equipos que vencen en menos de 30 días:',
     'Gerätegarantien, die innerhalb von 30 Tagen ablaufen:',
     'Garanzie dei dispositivi in scadenza entro 30 giorni:'),
    ('Contrats arrivant à échéance sous 30 jours :',
     'Contracts expiring within 30 days:',
     'Contratos que vencen en menos de 30 días:',
     'Verträge, die innerhalb von 30 Tagen ablaufen:',
     'Contratti in scadenza entro 30 giorni:'),
    ('  - {client} : {machine} (dans {jours} j)',
     '  - {client}: {machine} (in {jours} d)',
     '  - {client}: {machine} (en {jours} d)',
     '  - {client}: {machine} (in {jours} T)',
     '  - {client}: {machine} (tra {jours} g)'),
    ('Parcourir...',
     'Browse...',
     'Examinar...',
     'Durchsuchen...',
     'Sfoglia...'),
    ('Retirer',
     'Remove',
     'Quitar',
     'Entfernen',
     'Rimuovi'),
    ('(JJ/MM/AAAA)',
     '(DD/MM/YYYY)',
     '(DD/MM/AAAA)',
     '(TT.MM.JJJJ)',
     '(GG/MM/AAAA)'),
    ('Annuler',
     'Cancel',
     'Cancelar',
     'Abbrechen',
     'Annulla'),
    ('Choisir une photo',
     'Choose a photo',
     'Elegir una foto',
     'Foto auswählen',
     'Scegli una foto'),
    ('Images',
     'Images',
     'Imágenes',
     'Bilder',
     'Immagini'),
    ('Date invalide pour « {label} » : {value}\n\nFormat attendu : JJ/MM/AAAA (ou AAAA-MM-JJ).',
     'Invalid date for “{label}”: {value}\n\nExpected format: DD/MM/YYYY (or YYYY-MM-DD).',
     'Fecha no válida para «{label}»: {value}\n\nFormato esperado: DD/MM/AAAA (o AAAA-MM-DD).',
     'Ungültiges Datum für „{label}“: {value}\n\nErwartetes Format: TT.MM.JJJJ (oder JJJJ-MM-TT).',
     'Data non valida per «{label}»: {value}\n\nFormato previsto: GG/MM/AAAA (o AAAA-MM-GG).'),
    ("Erreur lors de l'exécution : {err}",
     'Error during execution: {err}',
     'Error durante la ejecución: {err}',
     'Fehler bei der Ausführung: {err}',
     "Errore durante l'esecuzione: {err}"),
    ('⏱ Délai dépassé ({minutes} min) : commande interrompue.',
     '⏱ Time limit exceeded ({minutes} min): command stopped.',
     '⏱ Tiempo agotado ({minutes} min): comando interrumpido.',
     '⏱ Zeitlimit überschritten ({minutes} Min.): Befehl abgebrochen.',
     '⏱ Tempo scaduto ({minutes} min): comando interrotto.'),
    ('⛔ Action annulée.',
     '⛔ Action cancelled.',
     '⛔ Acción cancelada.',
     '⛔ Aktion abgebrochen.',
     '⛔ Azione annullata.'),
    ('(aucune sortie)',
     '(no output)',
     '(sin salida)',
     '(keine Ausgabe)',
     '(nessun output)'),
    ("⛔ Cette action nécessite les droits administrateur.\nUtilisez le bouton « Relancer en administrateur » de l'onglet Maintenance.",
     '⛔ This action requires administrator rights.\nUse the “Restart as administrator” button in the Maintenance tab.',
     '⛔ Esta acción requiere derechos de administrador.\nUse el botón «Reiniciar como administrador» de la pestaña Mantenimiento.',
     '⛔ Diese Aktion erfordert Administratorrechte.\nVerwenden Sie die Schaltfläche „Als Administrator neu starten“ im Reiter Wartung.',
     '⛔ Questa azione richiede i diritti di amministratore.\nUsa il pulsante «Riavvia come amministratore» della scheda Manutenzione.'),
    ('Le fichier config.json (mot de passe) est illisible ou endommagé.\n\nPour repartir sur un nouveau mot de passe, supprimez ou renommez ce fichier puis relancez le logiciel (vos données dans parc.db ne sont pas affectées).',
     'The config.json file (password) is unreadable or damaged.\n\nTo start over with a new password, delete or rename this file and restart the software (your data in parc.db is not affected).',
     'El archivo config.json (contraseña) es ilegible o está dañado.\n\nPara empezar con una nueva contraseña, elimine o cambie el nombre de este archivo y reinicie el programa (sus datos en parc.db no se ven afectados).',
     'Die Datei config.json (Passwort) ist nicht lesbar oder beschädigt.\n\nUm mit einem neuen Passwort neu zu beginnen, löschen oder benennen Sie diese Datei um und starten Sie die Software neu (Ihre Daten in parc.db sind nicht betroffen).',
     'Il file config.json (password) è illeggibile o danneggiato.\n\nPer ripartire con una nuova password, elimina o rinomina questo file e riavvia il programma (i tuoi dati in parc.db non vengono toccati).'),
    ("Une erreur inattendue s'est produite :\n\n{type} : {err}\n\nDétails enregistrés dans le fichier erreurs.log (à côté du logiciel).\nVous pouvez copier ce message ou envoyer erreurs.log pour obtenir de l'aide.",
     'An unexpected error occurred:\n\n{type}: {err}\n\nDetails were saved in the erreurs.log file (next to the software).\nYou can copy this message or send erreurs.log to get help.',
     'Se ha producido un error inesperado:\n\n{type}: {err}\n\nLos detalles se han guardado en el archivo erreurs.log (junto al programa).\nPuede copiar este mensaje o enviar erreurs.log para obtener ayuda.',
     'Ein unerwarteter Fehler ist aufgetreten:\n\n{type}: {err}\n\nDetails wurden in der Datei erreurs.log gespeichert (neben der Software).\nSie können diese Meldung kopieren oder erreurs.log senden, um Hilfe zu erhalten.',
     'Si è verificato un errore imprevisto:\n\n{type}: {err}\n\nI dettagli sono stati salvati nel file erreurs.log (accanto al programma).\nPuoi copiare questo messaggio o inviare erreurs.log per ricevere aiuto.'),
    ('Système',
     'System',
     'Sistema',
     'System',
     'Sistema'),
    ('Performances / Maintenance',
     'Performance / Maintenance',
     'Rendimiento / Mantenimiento',
     'Leistung / Wartung',
     'Prestazioni / Manutenzione'),
    ('Sécurité',
     'Security',
     'Seguridad',
     'Sicherheit',
     'Sicurezza'),
    ('Diagnostic avancé',
     'Advanced diagnostics',
     'Diagnóstico avanzado',
     'Erweiterte Diagnose',
     'Diagnostica avanzata'),
    ('Applications',
     'Applications',
     'Aplicaciones',
     'Anwendungen',
     'Applicazioni'),
    ('Informations système',
     'System information',
     'Información del sistema',
     'Systeminformationen',
     'Informazioni di sistema'),
    ('Vider le cache DNS',
     'Flush the DNS cache',
     'Vaciar la caché DNS',
     'DNS-Cache leeren',
     'Svuota la cache DNS'),
    ('Réinitialiser la configuration IP',
     'Reset the IP configuration',
     'Restablecer la configuración IP',
     'IP-Konfiguration zurücksetzen',
     'Reimposta la configurazione IP'),
    ('Afficher les infos réseau',
     'Show network information',
     'Mostrar información de red',
     'Netzwerkinfos anzeigen',
     'Mostra le informazioni di rete'),
    ('Réinitialiser Winsock',
     'Reset Winsock',
     'Restablecer Winsock',
     'Winsock zurücksetzen',
     'Reimposta Winsock'),
    ('Réinitialiser la pile TCP/IP',
     'Reset the TCP/IP stack',
     'Restablecer la pila TCP/IP',
     'TCP/IP-Stack zurücksetzen',
     'Reimposta lo stack TCP/IP'),
    ('Tester la connectivité Internet',
     'Test Internet connectivity',
     'Probar la conexión a Internet',
     'Internetverbindung testen',
     'Verifica la connessione a Internet'),
    ('Afficher les connexions actives',
     'Show active connections',
     'Mostrar conexiones activas',
     'Aktive Verbindungen anzeigen',
     'Mostra le connessioni attive'),
    ('Lister les réseaux Wi-Fi enregistrés',
     'List saved Wi-Fi networks',
     'Listar las redes Wi-Fi guardadas',
     'Gespeicherte WLAN-Netzwerke auflisten',
     'Elenca le reti Wi-Fi salvate'),
    ('Vider les fichiers temporaires',
     'Delete temporary files',
     'Borrar los archivos temporales',
     'Temporäre Dateien löschen',
     'Elimina i file temporanei'),
    ('Vider la corbeille',
     'Empty the recycle bin',
     'Vaciar la papelera',
     'Papierkorb leeren',
     'Svuota il cestino'),
    ("Redémarrer l'explorateur Windows",
     'Restart Windows Explorer',
     'Reiniciar el Explorador de Windows',
     'Windows-Explorer neu starten',
     'Riavvia Esplora risorse'),
    ("Vérifier l'intégrité système (SFC)",
     'Check system integrity (SFC)',
     'Comprobar la integridad del sistema (SFC)',
     'Systemintegrität prüfen (SFC)',
     "Verifica l'integrità del sistema (SFC)"),
    ("Réparer l'image Windows (DISM)",
     'Repair the Windows image (DISM)',
     'Reparar la imagen de Windows (DISM)',
     'Windows-Image reparieren (DISM)',
     "Ripara l'immagine di Windows (DISM)"),
    ('Créer un point de restauration',
     'Create a restore point',
     'Crear un punto de restauración',
     'Wiederherstellungspunkt erstellen',
     'Crea un punto di ripristino'),
    ('Lister les services (état)',
     'List services (status)',
     'Listar los servicios (estado)',
     'Dienste auflisten (Status)',
     'Elenca i servizi (stato)'),
    ("Redémarrer le spouleur d'impression",
     'Restart the print spooler',
     'Reiniciar el servicio de impresión',
     'Druckwarteschlange neu starten',
     'Riavvia lo spooler di stampa'),
    ('Vider le cache Windows Update',
     'Clear the Windows Update cache',
     'Vaciar la caché de Windows Update',
     'Windows-Update-Cache leeren',
     'Svuota la cache di Windows Update'),
    ('Nettoyage disque',
     'Disk cleanup',
     'Limpieza de disco',
     'Datenträgerbereinigung',
     'Pulizia disco'),
    ('Défragmenter / optimiser le disque',
     'Defragment / optimize the disk',
     'Desfragmentar / optimizar el disco',
     'Datenträger defragmentieren / optimieren',
     'Deframmenta / ottimizza il disco'),
    ('Lister les programmes au démarrage',
     'List startup programs',
     'Listar los programas de inicio',
     'Autostart-Programme auflisten',
     "Elenca i programmi all'avvio"),
    ('Top processus (CPU/RAM)',
     'Top processes (CPU/RAM)',
     'Procesos principales (CPU/RAM)',
     'Top-Prozesse (CPU/RAM)',
     'Processi principali (CPU/RAM)'),
    ('Vider le cache des miniatures',
     'Clear the thumbnail cache',
     'Vaciar la caché de miniaturas',
     'Miniaturansichten-Cache leeren',
     'Svuota la cache delle miniature'),
    ('Analyse Windows Defender rapide',
     'Quick Windows Defender scan',
     'Análisis rápido de Windows Defender',
     'Schnellscan mit Windows Defender',
     'Scansione rapida di Windows Defender'),
    ('Vérifier les mises à jour Windows',
     'Check for Windows updates',
     'Buscar actualizaciones de Windows',
     'Windows-Updates prüfen',
     'Verifica gli aggiornamenti di Windows'),
    ('État du pare-feu',
     'Firewall status',
     'Estado del firewall',
     'Firewall-Status',
     'Stato del firewall'),
    ('Lister les comptes utilisateurs',
     'List user accounts',
     'Listar las cuentas de usuario',
     'Benutzerkonten auflisten',
     'Elenca gli account utente'),
    ('Tâches planifiées au démarrage',
     'Scheduled tasks at startup',
     'Tareas programadas al inicio',
     'Geplante Aufgaben beim Start',
     "Attività pianificate all'avvio"),
    ('Journal des événements (erreurs)',
     'Event log (errors)',
     'Registro de eventos (errores)',
     'Ereignisprotokoll (Fehler)',
     'Registro eventi (errori)'),
    ('Santé des disques (S.M.A.R.T.)',
     'Disk health (S.M.A.R.T.)',
     'Estado de los discos (S.M.A.R.T.)',
     'Zustand der Datenträger (S.M.A.R.T.)',
     'Stato dei dischi (S.M.A.R.T.)'),
    ('Rapport de fiabilité système',
     'System reliability report',
     'Informe de fiabilidad del sistema',
     'Systemzuverlässigkeitsbericht',
     'Report di affidabilità del sistema'),
    ('Réparer le Windows Store',
     'Repair the Windows Store',
     'Reparar la Tienda de Windows',
     'Windows Store reparieren',
     'Ripara il Windows Store'),
    ('Vider le cache des navigateurs',
     'Clear browser caches',
     'Vaciar la caché de los navegadores',
     'Browser-Caches leeren',
     'Svuota la cache dei browser'),
    ('Afficher les spécifications système',
     'Show system specifications',
     'Mostrar las especificaciones del sistema',
     'Systemspezifikationen anzeigen',
     'Mostra le specifiche di sistema'),
    ('Espace disque restant',
     'Remaining disk space',
     'Espacio libre en disco',
     'Verbleibender Speicherplatz',
     'Spazio su disco rimanente'),
    ('Corbeille vidée.',
     'Recycle bin emptied.',
     'Papelera vaciada.',
     'Papierkorb geleert.',
     'Cestino svuotato.'),
    ('Point de restauration créé.',
     'Restore point created.',
     'Punto de restauración creado.',
     'Wiederherstellungspunkt erstellt.',
     'Punto di ripristino creato.'),
    ('Analyse rapide terminée.',
     'Quick scan finished.',
     'Análisis rápido terminado.',
     'Schnellscan abgeschlossen.',
     'Scansione rapida completata.'),
    ('Nettoyage de disque terminé.',
     'Disk cleanup finished.',
     'Limpieza de disco terminada.',
     'Datenträgerbereinigung abgeschlossen.',
     'Pulizia disco completata.'),
    ('Aucune mise à jour en attente.',
     'No pending updates.',
     'No hay actualizaciones pendientes.',
     'Keine ausstehenden Updates.',
     'Nessun aggiornamento in sospeso.'),
    ('Mises à jour en attente :',
     'Pending updates:',
     'Actualizaciones pendientes:',
     'Ausstehende Updates:',
     'Aggiornamenti in sospeso:'),
    ('Échec :',
     'Failed:',
     'Error:',
     'Fehlgeschlagen:',
     'Operazione non riuscita:'),
    ('État des disques :',
     'Disk status:',
     'Estado de los discos:',
     'Status der Datenträger:',
     'Stato dei dischi:'),
    ('Compteurs de fiabilité (selon le matériel) :',
     'Reliability counters (depending on the hardware):',
     'Contadores de fiabilidad (según el hardware):',
     'Zuverlässigkeitszähler (je nach Hardware):',
     "Contatori di affidabilità (in base all'hardware):"),
    ('Historique de fiabilité (20 derniers événements) :',
     'Reliability history (last 20 events):',
     'Historial de fiabilidad (últimos 20 eventos):',
     'Zuverlässigkeitsverlauf (letzte 20 Ereignisse):',
     'Cronologia di affidabilità (ultimi 20 eventi):'),
    ('Historique de fiabilité indisponible — derniers événements système :',
     'Reliability history unavailable — latest system events:',
     'Historial de fiabilidad no disponible — últimos eventos del sistema:',
     'Zuverlässigkeitsverlauf nicht verfügbar — letzte Systemereignisse:',
     'Cronologia di affidabilità non disponibile — ultimi eventi di sistema:'),
    ('Non disponible',
     'Not available',
     'No disponible',
     'Nicht verfügbar',
     'Non disponibile'),
    ('Non applicable hors Windows',
     'Not applicable outside Windows',
     'No aplicable fuera de Windows',
     'Außerhalb von Windows nicht anwendbar',
     'Non applicabile al di fuori di Windows'),
    ('— Les plus gourmands en mémoire —',
     '— Top memory consumers —',
     '— Los que más memoria consumen —',
     '— Größte Speicherverbraucher —',
     '— Maggiori consumatori di memoria —'),
    ("— Les plus gourmands en processeur (% de l'ensemble du CPU) —",
     '— Top CPU consumers (% of total CPU) —',
     '— Los que más procesador consumen (% del total de la CPU) —',
     '— Größte Prozessorverbraucher (% der gesamten CPU) —',
     '— Maggiori consumatori di processore (% della CPU totale) —'),
    ('Erreur : {err}',
     'Error: {err}',
     'Error: {err}',
     'Fehler: {err}',
     'Errore: {err}'),
    ('Lancé : {name}',
     'Launched: {name}',
     'Iniciado: {name}',
     'Gestartet: {name}',
     'Avviato: {name}'),
    ('Erreur au lancement de {name} : {err}',
     'Error launching {name}: {err}',
     'Error al iniciar {name}: {err}',
     'Fehler beim Starten von {name}: {err}',
     "Errore all'avvio di {name}: {err}"),
    ('Erreur de lecture du registre : {err}',
     'Error reading the registry: {err}',
     'Error al leer el registro: {err}',
     'Fehler beim Lesen der Registrierung: {err}',
     'Errore di lettura del registro: {err}'),
    ('(aucun logiciel trouvé)',
     '(no software found)',
     '(no se encontró ningún programa)',
     '(keine Software gefunden)',
     '(nessun software trovato)'),
    ('{n} logiciel(s) installé(s) :',
     '{n} installed program(s):',
     '{n} programa(s) instalado(s):',
     '{n} installierte Programm(e):',
     '{n} programma/i installato/i:'),
    ('Diagnostic & Informations système',
     'Diagnostics & System information',
     'Diagnóstico e información del sistema',
     'Diagnose & Systeminformationen',
     'Diagnostica e informazioni di sistema'),
    ('Nettoyage & Performances',
     'Cleanup & Performance',
     'Limpieza y rendimiento',
     'Bereinigung & Leistung',
     'Pulizia e prestazioni'),
    ('Récupération de données',
     'Data recovery',
     'Recuperación de datos',
     'Datenrettung',
     'Recupero dati'),
    ('Antivirus & Sécurité',
     'Antivirus & Security',
     'Antivirus y seguridad',
     'Antivirus & Sicherheit',
     'Antivirus e sicurezza'),
    ('Utilitaires système',
     'System utilities',
     'Utilidades del sistema',
     'Systemprogramme',
     'Utilità di sistema'),
    ('Déposez ici les exécutables (.exe) des outils portables suivants (téléchargés séparément) :',
     'Place the executables (.exe) of the following portable tools here (downloaded separately):',
     'Coloque aquí los ejecutables (.exe) de las siguientes herramientas portables (descargadas por separado):',
     'Legen Sie hier die ausführbaren Dateien (.exe) der folgenden portablen Tools ab (separat heruntergeladen):',
     'Inserisci qui gli eseguibili (.exe) dei seguenti strumenti portatili (scaricati separatamente):'),
    ("Chaque .exe placé dans ce dossier apparaîtra automatiquement comme un bouton dans l'onglet Maintenance > Outils portables du logiciel.",
     "Each .exe placed in this folder will automatically appear as a button in the software's Maintenance > Portable tools tab.",
     'Cada .exe colocado en esta carpeta aparecerá automáticamente como un botón en la pestaña Mantenimiento > Herramientas portables del programa.',
     'Jede in diesem Ordner abgelegte .exe erscheint automatisch als Schaltfläche im Reiter Wartung > Portable Tools der Software.',
     'Ogni .exe inserito in questa cartella apparirà automaticamente come pulsante nella scheda Manutenzione > Strumenti portatili del programma.'),
    ("⚠️ Ces actions s'exécutent sur CET ordinateur (celui qui fait tourner ce logiciel), pas à distance sur la machine du client.",
     "⚠️ These actions run on THIS computer (the one running this software), not remotely on the customer's device.",
     '⚠️ Estas acciones se ejecutan en ESTE ordenador (el que ejecuta este programa), no a distancia en el equipo del cliente.',
     '⚠️ Diese Aktionen werden auf DIESEM Computer ausgeführt (auf dem diese Software läuft), nicht per Fernzugriff auf dem Gerät des Kunden.',
     '⚠️ Queste azioni vengono eseguite su QUESTO computer (quello su cui gira il programma), non da remoto sul dispositivo del cliente.'),
    ('🛡️ Droits administrateur : actifs',
     '🛡️ Administrator rights: active',
     '🛡️ Derechos de administrador: activos',
     '🛡️ Administratorrechte: aktiv',
     '🛡️ Diritti di amministratore: attivi'),
    ('⚠️ Droits administrateur : non actifs — les actions sensibles (SFC, DISM, défragmentation, réinitialisations...) seront refusées.',
     '⚠️ Administrator rights: not active — sensitive actions (SFC, DISM, defragmentation, resets...) will be refused.',
     '⚠️ Derechos de administrador: no activos — las acciones sensibles (SFC, DISM, desfragmentación, restablecimientos...) serán rechazadas.',
     '⚠️ Administratorrechte: nicht aktiv — sensible Aktionen (SFC, DISM, Defragmentierung, Zurücksetzen...) werden abgelehnt.',
     '⚠️ Diritti di amministratore: non attivi — le azioni sensibili (SFC, DISM, deframmentazione, ripristini...) verranno rifiutate.'),
    ('Relancer en administrateur',
     'Restart as administrator',
     'Reiniciar como administrador',
     'Als Administrator neu starten',
     'Riavvia come amministratore'),
    ("Rattacher l'action à la machine (optionnel) :",
     'Link the action to a device (optional):',
     'Asociar la acción a un equipo (opcional):',
     'Aktion einem Gerät zuordnen (optional):',
     "Associa l'azione a un dispositivo (facoltativo):"),
    ('⚡ Actions rapides',
     '⚡ Quick actions',
     '⚡ Acciones rápidas',
     '⚡ Schnellaktionen',
     '⚡ Azioni rapide'),
    ('🧳 Outils portables',
     '🧳 Portable tools',
     '🧳 Herramientas portables',
     '🧳 Portable Tools',
     '🧳 Strumenti portatili'),
    ('Console',
     'Console',
     'Consola',
     'Konsole',
     'Console'),
    ('Effacer',
     'Clear',
     'Borrar',
     'Löschen',
     'Cancella'),
    ("⛔ Annuler l'action",
     '⛔ Cancel the action',
     '⛔ Cancelar la acción',
     '⛔ Aktion abbrechen',
     "⛔ Annulla l'azione"),
    ('Prêt. Sélectionnez une action à gauche.',
     'Ready. Select an action on the left.',
     'Listo. Seleccione una acción a la izquierda.',
     'Bereit. Wählen Sie links eine Aktion aus.',
     "Pronto. Seleziona un'azione a sinistra."),
    ('📁 Dossier : {path}',
     '📁 Folder: {path}',
     '📁 Carpeta: {path}',
     '📁 Ordner: {path}',
     '📁 Cartella: {path}'),
    ('🔄 Actualiser',
     '🔄 Refresh',
     '🔄 Actualizar',
     '🔄 Aktualisieren',
     '🔄 Aggiorna'),
    ('📂 Ouvrir le dossier',
     '📂 Open folder',
     '📂 Abrir la carpeta',
     '📂 Ordner öffnen',
     '📂 Apri la cartella'),
    ('Téléchargez les outils portables (.exe) souhaités et déposez-les dans le sous-dossier correspondant (voir LISEZMOI.txt dans chaque dossier). Ils apparaîtront ici automatiquement.',
     'Download the portable tools (.exe) you want and place them in the matching subfolder (see LISEZMOI.txt in each folder). They will appear here automatically.',
     'Descargue las herramientas portables (.exe) que desee y colóquelas en la subcarpeta correspondiente (consulte LISEZMOI.txt en cada carpeta). Aparecerán aquí automáticamente.',
     'Laden Sie die gewünschten portablen Tools (.exe) herunter und legen Sie sie im passenden Unterordner ab (siehe LISEZMOI.txt in jedem Ordner). Sie erscheinen dann automatisch hier.',
     'Scarica gli strumenti portatili (.exe) che desideri e inseriscili nella sottocartella corrispondente (vedi LISEZMOI.txt in ogni cartella). Compariranno qui automaticamente.'),
    ("Impossible d'ouvrir le dossier : {err}",
     'Unable to open the folder: {err}',
     'No se puede abrir la carpeta: {err}',
     'Der Ordner kann nicht geöffnet werden: {err}',
     'Impossibile aprire la cartella: {err}'),
    ('Lancer',
     'Launch',
     'Iniciar',
     'Starten',
     'Avvia'),
    ('(aucun outil détecté — suggestions : {suggestions})',
     '(no tool detected — suggestions: {suggestions})',
     '(ninguna herramienta detectada — sugerencias: {suggestions})',
     '(kein Tool gefunden — Vorschläge: {suggestions})',
     '(nessuno strumento rilevato — suggerimenti: {suggestions})'),
    ('Une action est déjà en cours. Attendez sa fin ou annulez-la.',
     'An action is already running. Wait for it to finish or cancel it.',
     'Ya hay una acción en curso. Espere a que termine o cancélela.',
     'Es läuft bereits eine Aktion. Warten Sie, bis sie beendet ist, oder brechen Sie sie ab.',
     "Un'azione è già in corso. Attendi che termini o annullala."),
    ("Confirmer l'exécution de : « {label} » ?\n\nCette action modifie le système.",
     'Confirm running: “{label}”?\n\nThis action modifies the system.',
     '¿Confirmar la ejecución de: «{label}»?\n\nEsta acción modifica el sistema.',
     'Ausführung bestätigen: „{label}“?\n\nDiese Aktion verändert das System.',
     "Confermare l'esecuzione di: «{label}»?\n\nQuesta azione modifica il sistema."),
    ('Exécution : {label}...',
     'Running: {label}...',
     'Ejecutando: {label}...',
     'Ausführung: {label}...',
     'Esecuzione: {label}...'),
    ('\n>>> {label} — {heure}',
     '\n>>> {label} — {heure}',
     '\n>>> {label} — {heure}',
     '\n>>> {label} — {heure}',
     '\n>>> {label} — {heure}'),
    ('⏳ En cours (certaines actions durent plusieurs minutes — la fenêtre reste utilisable)...',
     '⏳ In progress (some actions take several minutes — the window stays usable)...',
     '⏳ En curso (algunas acciones duran varios minutos — la ventana sigue siendo utilizable)...',
     '⏳ Läuft (manche Aktionen dauern mehrere Minuten — das Fenster bleibt bedienbar)...',
     '⏳ In corso (alcune azioni durano diversi minuti — la finestra resta utilizzabile)...'),
    ('⛔ Annulation demandée...',
     '⛔ Cancellation requested...',
     '⛔ Cancelación solicitada...',
     '⛔ Abbruch angefordert...',
     '⛔ Annullamento richiesto...'),
    ('Erreur inattendue : {err}',
     'Unexpected error: {err}',
     'Error inesperado: {err}',
     'Unerwarteter Fehler: {err}',
     'Errore imprevisto: {err}'),
    ('✔ Terminé avec succès',
     '✔ Completed successfully',
     '✔ Terminado correctamente',
     '✔ Erfolgreich abgeschlossen',
     '✔ Completato con successo'),
    ('✘ Terminé avec erreur',
     '✘ Finished with an error',
     '✘ Terminado con error',
     '✘ Mit Fehler beendet',
     '✘ Terminato con errore'),
    ('Action rapide : {label}\n\nRésultat :\n{sortie}',
     'Quick action: {label}\n\nResult:\n{sortie}',
     'Acción rápida: {label}\n\nResultado:\n{sortie}',
     'Schnellaktion: {label}\n\nErgebnis:\n{sortie}',
     'Azione rapida: {label}\n\nRisultato:\n{sortie}'),
    ('→ Intervention journalisée sur la machine sélectionnée.',
     '→ Service call logged on the selected device.',
     '→ Intervención registrada en el equipo seleccionado.',
     '→ Einsatz auf dem ausgewählten Gerät protokolliert.',
     '→ Intervento registrato sul dispositivo selezionato.'),
    ('Relancer le logiciel avec les droits administrateur ?\n\nWindows va demander une confirmation, puis vous devrez saisir à nouveau votre mot de passe.',
     'Restart the software with administrator rights?\n\nWindows will ask for confirmation, then you will have to enter your password again.',
     '¿Reiniciar el programa con derechos de administrador?\n\nWindows pedirá una confirmación y después deberá volver a introducir su contraseña.',
     'Die Software mit Administratorrechten neu starten?\n\nWindows fragt nach einer Bestätigung, danach müssen Sie Ihr Passwort erneut eingeben.',
     'Riavviare il programma con i diritti di amministratore?\n\nWindows chiederà una conferma, poi dovrai inserire di nuovo la password.'),
    ("La demande d'élévation a été refusée ou a échoué.",
     'The elevation request was refused or failed.',
     'La solicitud de elevación fue rechazada o ha fallado.',
     'Die Anforderung der Rechteerhöhung wurde abgelehnt oder ist fehlgeschlagen.',
     'La richiesta di elevazione è stata rifiutata o non è riuscita.'),
    ('💻 Informations de cet ordinateur',
     '💻 Information about this computer',
     '💻 Información de este ordenador',
     '💻 Informationen zu diesem Computer',
     '💻 Informazioni su questo computer'),
    ("Nom de l'ordinateur",
     'Computer name',
     'Nombre del ordenador',
     'Computername',
     'Nome del computer'),
    ("Système d'exploitation",
     'Operating system',
     'Sistema operativo',
     'Betriebssystem',
     'Sistema operativo'),
    ('Édition Windows',
     'Windows edition',
     'Edición de Windows',
     'Windows-Edition',
     'Edizione di Windows'),
    ('Build Windows',
     'Windows build',
     'Compilación de Windows',
     'Windows-Build',
     'Build di Windows'),
    ('Utilisateur connecté',
     'Signed-in user',
     'Usuario conectado',
     'Angemeldeter Benutzer',
     'Utente connesso'),
    ('En fonctionnement depuis',
     'Running for',
     'En funcionamiento desde hace',
     'In Betrieb seit',
     'In funzione da'),
    ('Matériel',
     'Hardware',
     'Hardware',
     'Hardware',
     'Hardware'),
    ('Fabricant',
     'Manufacturer',
     'Fabricante',
     'Hersteller',
     'Produttore'),
    ('Processeur',
     'Processor',
     'Procesador',
     'Prozessor',
     'Processore'),
    ('Cœurs physiques',
     'Physical cores',
     'Núcleos físicos',
     'Physische Kerne',
     'Core fisici'),
    ('Cœurs logiques',
     'Logical cores',
     'Núcleos lógicos',
     'Logische Kerne',
     'Core logici'),
    ('RAM (Go)',
     'RAM (GB)',
     'RAM (GB)',
     'RAM (GB)',
     'RAM (GB)'),
    ('Carte graphique',
     'Graphics card',
     'Tarjeta gráfica',
     'Grafikkarte',
     'Scheda grafica'),
    ('Carte mère',
     'Motherboard',
     'Placa base',
     'Hauptplatine',
     'Scheda madre'),
    ('Version BIOS',
     'BIOS version',
     'Versión de BIOS',
     'BIOS-Version',
     'Versione BIOS'),
    ('Numéro de série',
     'Serial number',
     'Número de serie',
     'Seriennummer',
     'Numero di serie'),
    ('ℹ️ Fabricant, modèle, GPU, carte mère, BIOS et n° de série nécessitent Windows pour être détectés.',
     'ℹ️ Manufacturer, model, GPU, motherboard, BIOS and serial number require Windows to be detected.',
     'ℹ️ El fabricante, el modelo, la GPU, la placa base, la BIOS y el n.º de serie requieren Windows para detectarse.',
     'ℹ️ Hersteller, Modell, GPU, Hauptplatine, BIOS und Seriennummer können nur unter Windows erkannt werden.',
     'ℹ️ Produttore, modello, GPU, scheda madre, BIOS e numero di serie richiedono Windows per essere rilevati.'),
    ('Adresse IP (v4)',
     'IP address (v4)',
     'Dirección IP (v4)',
     'IP-Adresse (v4)',
     'Indirizzo IP (v4)'),
    ('Adresse IP (v6)',
     'IP address (v6)',
     'Dirección IP (v6)',
     'IP-Adresse (v6)',
     'Indirizzo IP (v6)'),
    ('Masque de sous-réseau',
     'Subnet mask',
     'Máscara de subred',
     'Subnetzmaske',
     'Subnet mask'),
    ('Passerelle',
     'Gateway',
     'Puerta de enlace',
     'Gateway',
     'Gateway'),
    ('Serveurs DNS',
     'DNS servers',
     'Servidores DNS',
     'DNS-Server',
     'Server DNS'),
    ('Adresse MAC',
     'MAC address',
     'Dirección MAC',
     'MAC-Adresse',
     'Indirizzo MAC'),
    ('Carte réseau active',
     'Active network adapter',
     'Adaptador de red activo',
     'Aktiver Netzwerkadapter',
     'Scheda di rete attiva'),
    ('Type de connexion',
     'Connection type',
     'Tipo de conexión',
     'Verbindungsart',
     'Tipo di connessione'),
    ('Vitesse de liaison',
     'Link speed',
     'Velocidad del enlace',
     'Verbindungsgeschwindigkeit',
     'Velocità del collegamento'),
    ('Réseau Wi-Fi (SSID)',
     'Wi-Fi network (SSID)',
     'Red Wi-Fi (SSID)',
     'WLAN-Netzwerk (SSID)',
     'Rete Wi-Fi (SSID)'),
    ('Toutes les interfaces détectées :',
     'All detected interfaces:',
     'Todas las interfaces detectadas:',
     'Alle erkannten Schnittstellen:',
     'Tutte le interfacce rilevate:'),
    ('Stockage',
     'Storage',
     'Almacenamiento',
     'Speicher',
     'Archiviazione'),
    ('Disque total (Go)',
     'Total disk (GB)',
     'Disco total (GB)',
     'Gesamtspeicher (GB)',
     'Disco totale (GB)'),
    ('Disque libre (Go)',
     'Free disk (GB)',
     'Disco libre (GB)',
     'Freier Speicher (GB)',
     'Disco libero (GB)'),
    ('Détail par disque :',
     'Details per disk:',
     'Detalle por disco:',
     'Details je Datenträger:',
     'Dettaglio per disco:'),
    ("⚠ Module 'psutil' non installé : RAM, cœurs, disques, réseau et uptime non détectés — pip install psutil",
     "⚠ 'psutil' module not installed: RAM, cores, disks, network and uptime not detected — pip install psutil",
     "⚠ Módulo 'psutil' no instalado: RAM, núcleos, discos, red y tiempo de actividad no detectados — pip install psutil",
     "⚠ Modul 'psutil' nicht installiert: RAM, Kerne, Datenträger, Netzwerk und Laufzeit nicht erkannt — pip install psutil",
     "⚠ Modulo 'psutil' non installato: RAM, core, dischi, rete e uptime non rilevati — pip install psutil"),
    ('Logiciels installés',
     'Installed software',
     'Programas instalados',
     'Installierte Software',
     'Software installato'),
    ('📋 Lister les logiciels installés',
     '📋 List installed software',
     '📋 Listar los programas instalados',
     '📋 Installierte Software auflisten',
     '📋 Elenca il software installato'),
    ('(cliquez sur le bouton ci-dessus pour lister — peut prendre quelques secondes)',
     '(click the button above to list — may take a few seconds)',
     '(haga clic en el botón de arriba para listar — puede tardar unos segundos)',
     '(Klicken Sie auf die Schaltfläche oben, um aufzulisten — kann einige Sekunden dauern)',
     '(fai clic sul pulsante qui sopra per elencare — può richiedere qualche secondo)'),
    ('Ajouter cet ordinateur au parc',
     'Add this computer to the inventory',
     'Añadir este ordenador al inventario',
     'Diesen Computer zum Bestand hinzufügen',
     'Aggiungi questo computer al parco'),
    ('Type de machine :',
     'Device type:',
     'Tipo de equipo:',
     'Gerätetyp:',
     'Tipo di dispositivo:'),
    ('➕ Ajouter comme nouvelle machine',
     '➕ Add as a new device',
     '➕ Añadir como nuevo equipo',
     '➕ Als neues Gerät hinzufügen',
     '➕ Aggiungi come nuovo dispositivo'),
    ("Détection des informations de l'ordinateur...",
     'Detecting computer information...',
     'Detectando la información del ordenador...',
     'Computerinformationen werden erkannt...',
     'Rilevamento delle informazioni del computer...'),
    ('(non détecté)',
     '(not detected)',
     '(no detectado)',
     '(nicht erkannt)',
     '(non rilevato)'),
    ('Impossible de détecter les informations de cet ordinateur : {err}',
     "Unable to detect this computer's information: {err}",
     'No se puede detectar la información de este ordenador: {err}',
     'Die Informationen dieses Computers konnten nicht erkannt werden: {err}',
     'Impossibile rilevare le informazioni di questo computer: {err}'),
    ('Récupération de la liste des logiciels installés...',
     'Retrieving the list of installed software...',
     'Obteniendo la lista de programas instalados...',
     'Liste der installierten Software wird abgerufen...',
     "Recupero dell'elenco del software installato..."),
    ('Chargement...',
     'Loading...',
     'Cargando...',
     'Wird geladen...',
     'Caricamento...'),
    ('(aucun résultat)',
     '(no result)',
     '(sin resultados)',
     '(kein Ergebnis)',
     '(nessun risultato)'),
    ("Créez d'abord un client, puis sélectionnez-le dans la liste.",
     'Create a customer first, then select it in the list.',
     'Cree primero un cliente y luego selecciónelo en la lista.',
     'Legen Sie zuerst einen Kunden an und wählen Sie ihn dann in der Liste aus.',
     "Crea prima un cliente, poi selezionalo nell'elenco."),
    ('Fabricant : {fab} — Modèle : {mod}',
     'Manufacturer: {fab} — Model: {mod}',
     'Fabricante: {fab} — Modelo: {mod}',
     'Hersteller: {fab} — Modell: {mod}',
     'Produttore: {fab} — Modello: {mod}'),
    ('CPU : {cpu} ({phys} cœurs phys. / {log} logiques)',
     'CPU: {cpu} ({phys} phys. cores / {log} logical)',
     'CPU: {cpu} ({phys} núcleos fís. / {log} lógicos)',
     'CPU: {cpu} ({phys} physische Kerne / {log} logische)',
     'CPU: {cpu} ({phys} core fisici / {log} logici)'),
    ('RAM : {ram} Go',
     'RAM: {ram} GB',
     'RAM: {ram} GB',
     'RAM: {ram} GB',
     'RAM: {ram} GB'),
    ('GPU : {gpu}',
     'GPU: {gpu}',
     'GPU: {gpu}',
     'GPU: {gpu}',
     'GPU: {gpu}'),
    ('Carte mère : {mb} — BIOS : {bios}',
     'Motherboard: {mb} — BIOS: {bios}',
     'Placa base: {mb} — BIOS: {bios}',
     'Hauptplatine: {mb} — BIOS: {bios}',
     'Scheda madre: {mb} — BIOS: {bios}'),
    ('Disque total : {total} Go ({free} Go libres)',
     'Total disk: {total} GB ({free} GB free)',
     'Disco total: {total} GB ({free} GB libres)',
     'Gesamtspeicher: {total} GB ({free} GB frei)',
     'Disco totale: {total} GB ({free} GB liberi)'),
    ('Réseau : IP {ip} — MAC {mac} ({nic})',
     'Network: IP {ip} — MAC {mac} ({nic})',
     'Red: IP {ip} — MAC {mac} ({nic})',
     'Netzwerk: IP {ip} — MAC {mac} ({nic})',
     'Rete: IP {ip} — MAC {mac} ({nic})'),
    ('OS : {os} ({ver})',
     'OS: {os} ({ver})',
     'SO: {os} ({ver})',
     'BS: {os} ({ver})',
     'SO: {os} ({ver})'),
    ("Ajoutée automatiquement depuis l'onglet Infos PC.",
     'Added automatically from the PC info tab.',
     'Añadido automáticamente desde la pestaña Info del PC.',
     'Automatisch über den Reiter PC-Infos hinzugefügt.',
     'Aggiunto automaticamente dalla scheda Info PC.'),
    ("Une machine avec le même numéro de série ({serie}) existe déjà chez « {client} ».\n\nL'ajouter quand même ?",
     'A device with the same serial number ({serie}) already exists for “{client}”.\n\nAdd it anyway?',
     'Ya existe un equipo con el mismo número de serie ({serie}) en «{client}».\n\n¿Añadirlo de todos modos?',
     'Ein Gerät mit derselben Seriennummer ({serie}) existiert bereits bei „{client}“.\n\nTrotzdem hinzufügen?',
     'Esiste già un dispositivo con lo stesso numero di serie ({serie}) presso «{client}».\n\nAggiungerlo comunque?'),
    ('Machine ajoutée au parc de « {client} ».',
     'Device added to the inventory of “{client}”.',
     'Equipo añadido al inventario de «{client}».',
     'Gerät zum Bestand von „{client}“ hinzugefügt.',
     'Dispositivo aggiunto al parco di «{client}».'),
    ('Machine ajoutée depuis Infos PC.',
     'Device added from PC info.',
     'Equipo añadido desde Info del PC.',
     'Gerät aus den PC-Infos hinzugefügt.',
     'Dispositivo aggiunto da Info PC.'),
    ('actif',
     'active',
     'activo',
     'aktiv',
     'attivo'),
    ('inactif',
     'inactive',
     'inactivo',
     'inaktiv',
     'inattivo'),
    ('{device} ({mount}) : {total} Go total, {free} Go libres',
     '{device} ({mount}): {total} GB total, {free} GB free',
     '{device} ({mount}): {total} GB en total, {free} GB libres',
     '{device} ({mount}): {total} GB gesamt, {free} GB frei',
     '{device} ({mount}): {total} GB totali, {free} GB liberi'),
    ('Archive ZIP (base + photos)',
     'ZIP archive (database + photos)',
     'Archivo ZIP (base + fotos)',
     'ZIP-Archiv (Datenbank + Fotos)',
     'Archivio ZIP (database + foto)'),
    ('Base SQLite seule',
     'SQLite database only',
     'Solo la base de datos SQLite',
     'Nur SQLite-Datenbank',
     'Solo database SQLite'),
    ('Base de données seule (sans les photos).',
     'Database only (without the photos).',
     'Solo la base de datos (sin las fotos).',
     'Nur die Datenbank (ohne Fotos).',
     'Solo il database (senza le foto).'),
    ('Base de données + {n} photo(s).',
     'Database + {n} photo(s).',
     'Base de datos + {n} foto(s).',
     'Datenbank + {n} Foto(s).',
     'Database + {n} foto.'),
    ('La sauvegarde a échoué :\n{err}',
     'The backup failed:\n{err}',
     'La copia de seguridad ha fallado:\n{err}',
     'Die Sicherung ist fehlgeschlagen:\n{err}',
     'Il backup non è riuscito:\n{err}'),
    ("Sauvegarde effectuée :\n{dest}\n\n{detail}\n(Le mot de passe — config.json — n'est volontairement pas inclus.)",
     'Backup completed:\n{dest}\n\n{detail}\n(The password — config.json — is deliberately not included.)',
     'Copia de seguridad realizada:\n{dest}\n\n{detail}\n(La contraseña — config.json — no se incluye deliberadamente.)',
     'Sicherung abgeschlossen:\n{dest}\n\n{detail}\n(Das Passwort — config.json — ist bewusst nicht enthalten.)',
     'Backup completato:\n{dest}\n\n{detail}\n(La password — config.json — non è inclusa di proposito.)'),
    ('Aucune donnée à exporter.',
     'No data to export.',
     'No hay datos que exportar.',
     'Keine Daten zum Exportieren.',
     'Nessun dato da esportare.'),
    ("Impossible d'écrire le fichier :\n{err}\n\n(Il est peut-être déjà ouvert dans Excel.)",
     'Unable to write the file:\n{err}\n\n(It may already be open in Excel.)',
     'No se puede escribir el archivo:\n{err}\n\n(Es posible que ya esté abierto en Excel.)',
     'Die Datei kann nicht geschrieben werden:\n{err}\n\n(Sie ist möglicherweise bereits in Excel geöffnet.)',
     'Impossibile scrivere il file:\n{err}\n\n(Potrebbe essere già aperto in Excel.)'),
    ('Export terminé :\n{dest}',
     'Export completed:\n{dest}',
     'Exportación terminada:\n{dest}',
     'Export abgeschlossen:\n{dest}',
     'Esportazione completata:\n{dest}'),
    ("La génération de PDF nécessite le module 'reportlab'.\nInstallez-le avec : pip install reportlab",
     "PDF generation requires the 'reportlab' module.\nInstall it with: pip install reportlab",
     "La generación de PDF requiere el módulo 'reportlab'.\nInstálelo con: pip install reportlab",
     "Für die PDF-Erstellung wird das Modul 'reportlab' benötigt.\nInstallieren Sie es mit: pip install reportlab",
     "La generazione dei PDF richiede il modulo 'reportlab'.\nInstallalo con: pip install reportlab"),
    ('Sélectionnez un client pour générer sa fiche.',
     'Select a customer to generate their sheet.',
     'Seleccione un cliente para generar su ficha.',
     'Wählen Sie einen Kunden aus, um sein Datenblatt zu erstellen.',
     'Seleziona un cliente per generare la sua scheda.'),
    ('Fiche client — {nom}',
     'Customer sheet — {nom}',
     'Ficha del cliente — {nom}',
     'Kundendatenblatt — {nom}',
     'Scheda cliente — {nom}'),
    ('Générée le {date}',
     'Generated on {date}',
     'Generada el {date}',
     'Erstellt am {date}',
     'Generata il {date}'),
    ('page {n}',
     'page {n}',
     'página {n}',
     'Seite {n}',
     'pagina {n}'),
    ('Parc machines',
     'Device inventory',
     'Inventario de equipos',
     'Gerätebestand',
     'Parco dispositivi'),
    ('Aucune machine enregistrée.',
     'No device registered.',
     'Ningún equipo registrado.',
     'Kein Gerät erfasst.',
     'Nessun dispositivo registrato.'),
    ('Historique des interventions',
     'Service call history',
     'Historial de intervenciones',
     'Einsatzverlauf',
     'Storico degli interventi'),
    ('Aucune intervention enregistrée.',
     'No service call registered.',
     'Ninguna intervención registrada.',
     'Kein Einsatz erfasst.',
     'Nessun intervento registrato.'),
    ('Impossible de générer le PDF :\n{err}\n\n(Le fichier est peut-être déjà ouvert dans un autre programme.)',
     'Unable to generate the PDF:\n{err}\n\n(The file may already be open in another program.)',
     'No se puede generar el PDF:\n{err}\n\n(Es posible que el archivo ya esté abierto en otro programa.)',
     'Das PDF kann nicht erstellt werden:\n{err}\n\n(Die Datei ist möglicherweise bereits in einem anderen Programm geöffnet.)',
     'Impossibile generare il PDF:\n{err}\n\n(Il file potrebbe essere già aperto in un altro programma.)'),
    ('Fiche PDF générée :\n{dest}',
     'PDF sheet generated:\n{dest}',
     'Ficha PDF generada:\n{dest}',
     'PDF-Datenblatt erstellt:\n{dest}',
     'Scheda PDF generata:\n{dest}'),
    # --- v1.1 : accueil, planning, bon d'intervention ---
    ('🏠 Accueil', '🏠 Home', '🏠 Inicio', '🏠 Start', '🏠 Home'),
    ('📅 Planning', '📅 Schedule', '📅 Planificación', '📅 Planung', '📅 Pianificazione'),
    ('📄 Bon PDF', '📄 Service report', '📄 Parte PDF', '📄 Einsatzbericht', '📄 Rapportino PDF'),
    ("Bonjour ! Voici l'état de votre parc au {date}.",
     'Hello! Here is the status of your IT assets on {date}.',
     '¡Hola! Este es el estado de su parque informático a {date}.',
     'Hallo! Hier ist der Stand Ihres Geräteparks am {date}.',
     'Buongiorno! Ecco lo stato del vostro parco informatico al {date}.'),
    ('interventions en cours', 'open service calls', 'intervenciones en curso', 'laufende Einsätze',
     'interventi in corso'),
    ('machines en panne ou en réparation', 'machines down or being repaired', 'equipos averiados o en reparación',
     'Geräte defekt oder in Reparatur', 'macchine guaste o in riparazione'),
    ('échéances dans les 30 jours', 'due dates within 30 days', 'vencimientos en los próximos 30 días',
     'Fälligkeiten in den nächsten 30 Tagen', 'scadenze entro 30 giorni'),
    ('maintenance(s) en retard', 'overdue maintenance task(s)', 'mantenimiento(s) atrasado(s)',
     'überfällige Wartung(en)', 'manutenzione/i in ritardo'),
    ('À traiter', 'To do', 'Pendiente', 'Zu erledigen', 'Da gestire'),
    ('Échéances', 'Due dates', 'Vencimientos', 'Fälligkeiten', 'Scadenze'),
    ('voir les interventions →', 'see service calls →', 'ver las intervenciones →', 'Einsätze ansehen →',
     'vedi gli interventi →'),
    ('voir le planning →', 'see the schedule →', 'ver la planificación →', 'Planung ansehen →',
     'vedi la pianificazione →'),
    ('Rien à traiter : tout est en ordre.', 'Nothing to do: everything is in order.',
     'Nada pendiente: todo está en orden.', 'Nichts zu erledigen: alles in Ordnung.',
     'Niente da gestire: tutto in ordine.'),
    ('Aucune échéance dans les 30 jours.', 'No due dates within 30 days.',
     'Ningún vencimiento en los próximos 30 días.', 'Keine Fälligkeiten in den nächsten 30 Tagen.',
     'Nessuna scadenza entro 30 giorni.'),
    ('… et {n} autre(s)', '… and {n} more', '… y {n} más', '… und {n} weitere', '… e altri {n}'),
    ('depuis {n} j', 'for {n} d', 'desde hace {n} d', 'seit {n} T.', 'da {n} g'),
    ('dans {n} j', 'in {n} d', 'en {n} d', 'in {n} T.', 'tra {n} g'),
    ('il y a {n} j', '{n} d ago', 'hace {n} d', 'vor {n} T.', '{n} g fa'),
    ("aujourd'hui", 'today', 'hoy', 'heute', 'oggi'),
    ("(aujourd'hui)", '(today)', '(hoy)', '(heute)', '(oggi)'),
    ('(dans {n} j)', '(in {n} d)', '(en {n} d)', '(in {n} T.)', '(tra {n} g)'),
    ('(retard {n} j)', '({n} d overdue)', '({n} d de retraso)', '({n} T. überfällig)', '({n} g di ritardo)'),
    ('machine', 'machine', 'equipo', 'Gerät', 'macchina'),
    ('En retard', 'Overdue', 'Atrasado', 'Überfällig', 'In ritardo'),
    ('Garantie', 'Warranty', 'Garantía', 'Garantie', 'Garanzia'),
    ('Contrat', 'Contract', 'Contrato', 'Vertrag', 'Contratto'),
    ('Afficher :', 'Show:', 'Mostrar:', 'Anzeigen:', 'Mostra:'),
    ('Toutes les tâches', 'All tasks', 'Todas las tareas', 'Alle Aufgaben', 'Tutte le attività'),
    ('Dans les 30 jours', 'Within 30 days', 'En los próximos 30 días', 'In den nächsten 30 Tagen',
     'Entro 30 giorni'),
    ('Nouvelle tâche', 'New task', 'Nueva tarea', 'Neue Aufgabe', 'Nuova attività'),
    ('✔ Marquer comme faite', '✔ Mark as done', '✔ Marcar como hecha', '✔ Als erledigt markieren',
     '✔ Segna come fatta'),
    ('Prochaine échéance', 'Next due date', 'Próximo vencimiento', 'Nächste Fälligkeit', 'Prossima scadenza'),
    ('Tâche', 'Task', 'Tarea', 'Aufgabe', 'Attività'),
    ('Fréquence', 'Frequency', 'Frecuencia', 'Häufigkeit', 'Frequenza'),
    ('Dernière fois', 'Last done', 'Última vez', 'Zuletzt erledigt', 'Ultima volta'),
    ('Toutes les machines', 'All machines', 'Todos los equipos', 'Alle Geräte', 'Tutte le macchine'),
    ('Toutes les machines du client', "All of the customer's machines", 'Todos los equipos del cliente',
     'Alle Geräte des Kunden', 'Tutte le macchine del cliente'),
    ('Toutes les semaines', 'Every week', 'Cada semana', 'Jede Woche', 'Ogni settimana'),
    ('Tous les mois', 'Every month', 'Cada mes', 'Jeden Monat', 'Ogni mese'),
    ('Tous les 3 mois', 'Every 3 months', 'Cada 3 meses', 'Alle 3 Monate', 'Ogni 3 mesi'),
    ('Tous les 6 mois', 'Every 6 months', 'Cada 6 meses', 'Alle 6 Monate', 'Ogni 6 mesi'),
    ('Tous les ans', 'Every year', 'Cada año', 'Jedes Jahr', 'Ogni anno'),
    ('{n} tâche(s) planifiée(s) · {m} en retard', '{n} scheduled task(s) · {m} overdue',
     '{n} tarea(s) planificada(s) · {m} atrasada(s)', '{n} geplante Aufgabe(n) · {m} überfällig',
     '{n} attività pianificata/e · {m} in ritardo'),
    ('Nouvelle tâche de maintenance', 'New maintenance task', 'Nueva tarea de mantenimiento',
     'Neue Wartungsaufgabe', 'Nuova attività di manutenzione'),
    ('Modifier la tâche', 'Edit task', 'Modificar la tarea', 'Aufgabe bearbeiten', "Modifica l'attività"),
    ('Supprimer la tâche « {t} » ?', 'Delete the task “{t}”?', '¿Eliminar la tarea «{t}»?',
     'Aufgabe „{t}“ löschen?', "Eliminare l'attività «{t}»?"),
    ('Sélectionnez une tâche à modifier.', 'Select a task to edit.', 'Seleccione una tarea para modificar.',
     'Wählen Sie eine Aufgabe zum Bearbeiten aus.', "Selezionare un'attività da modificare."),
    ('Sélectionnez une tâche à supprimer.', 'Select a task to delete.', 'Seleccione una tarea para eliminar.',
     'Wählen Sie eine Aufgabe zum Löschen aus.', "Selezionare un'attività da eliminare."),
    ('Sélectionnez la tâche qui a été faite.', 'Select the task that was done.',
     'Seleccione la tarea que se ha realizado.', 'Wählen Sie die erledigte Aufgabe aus.',
     "Selezionare l'attività svolta."),
    ("Créez d'abord un client avant de planifier une tâche.", 'Create a customer before scheduling a task.',
     'Cree primero un cliente antes de planificar una tarea.',
     'Legen Sie zuerst einen Kunden an, bevor Sie eine Aufgabe planen.',
     "Creare prima un cliente prima di pianificare un'attività."),
    ('Indiquez la tâche à faire.', 'Enter the task to be done.', 'Indique la tarea a realizar.',
     'Geben Sie die zu erledigende Aufgabe an.', "Indicare l'attività da svolgere."),
    ('Indiquez la date de la prochaine échéance.', 'Enter the next due date.',
     'Indique la fecha del próximo vencimiento.', 'Geben Sie das Datum der nächsten Fälligkeit an.',
     'Indicare la data della prossima scadenza.'),
    ('Indiquez la date à laquelle la tâche a été faite.', 'Enter the date on which the task was done.',
     'Indique la fecha en que se realizó la tarea.', 'Geben Sie das Datum an, an dem die Aufgabe erledigt wurde.',
     "Indicare la data in cui l'attività è stata svolta."),
    ("Cette machine n'appartient pas au client choisi.", 'This machine does not belong to the selected customer.',
     'Este equipo no pertenece al cliente elegido.', 'Dieses Gerät gehört nicht zum gewählten Kunden.',
     'Questa macchina non appartiene al cliente scelto.'),
    ('Tâche planifiée.', 'Task scheduled.', 'Tarea planificada.', 'Aufgabe geplant.', 'Attività pianificata.'),
    ('Tâche modifiée.', 'Task updated.', 'Tarea modificada.', 'Aufgabe geändert.', 'Attività modificata.'),
    ('Tâche supprimée.', 'Task deleted.', 'Tarea eliminada.', 'Aufgabe gelöscht.', 'Attività eliminata.'),
    ('Tâche faite : {t}', 'Task done: {t}', 'Tarea hecha: {t}', 'Aufgabe erledigt: {t}', 'Attività svolta: {t}'),
    ('Fait le', 'Done on', 'Hecha el', 'Erledigt am', 'Svolta il'),
    ('Enregistrer une intervention « Maintenance »', 'Record a “Maintenance” service call',
     'Registrar una intervención «Mantenimiento»', 'Einen Einsatz „Wartung“ erfassen',
     'Registrare un intervento «Manutenzione»'),
    ('Tâche faite — prochaine échéance le {date} ({n} intervention(s) enregistrée(s)).',
     'Task done — next due date {date} ({n} service call(s) recorded).',
     'Tarea hecha — próximo vencimiento el {date} ({n} intervención(es) registrada(s)).',
     'Aufgabe erledigt — nächste Fälligkeit am {date} ({n} Einsatz/Einsätze erfasst).',
     'Attività svolta — prossima scadenza il {date} ({n} intervento/i registrato/i).'),
    ('Exporter le planning (CSV)', 'Export the schedule (CSV)', 'Exportar la planificación (CSV)',
     'Planung exportieren (CSV)', 'Esporta la pianificazione (CSV)'),
    ('Arrivée / départ', 'Arrival / departure', 'Llegada / salida', 'Ankunft / Abfahrt', 'Arrivo / partenza'),
    ('Arrivée', 'Arrival', 'Llegada', 'Ankunft', 'Arrivo'),
    ('Départ', 'Departure', 'Salida', 'Abfahrt', 'Partenza'),
    ('Durée', 'Duration', 'Duración', 'Dauer', 'Durata'),
    ('durée : {d}', 'duration: {d}', 'duración: {d}', 'Dauer: {d}', 'durata: {d}'),
    ('(HH:MM)', '(HH:MM)', '(HH:MM)', '(HH:MM)', '(HH:MM)'),
    ('Travaux réalisés', 'Work carried out', 'Trabajos realizados', 'Durchgeführte Arbeiten', 'Lavori eseguiti'),
    ('Pièces utilisées', 'Parts used', 'Piezas utilizadas', 'Verwendete Teile', 'Pezzi utilizzati'),
    ('Problème signalé', 'Reported problem', 'Problema señalado', 'Gemeldetes Problem', 'Problema segnalato'),
    ('Heure invalide pour « {label} » : {value}\n\nFormat attendu : HH:MM (par exemple 09:15).',
     'Invalid time for “{label}”: {value}\n\nExpected format: HH:MM (for example 09:15).',
     'Hora no válida para «{label}»: {value}\n\nFormato esperado: HH:MM (por ejemplo 09:15).',
     'Ungültige Uhrzeit für „{label}“: {value}\n\nErwartetes Format: HH:MM (zum Beispiel 09:15).',
     'Ora non valida per «{label}»: {value}\n\nFormato previsto: HH:MM (per esempio 09:15).'),
    ("L'heure de départ doit être après l'heure d'arrivée.", 'The departure time must be after the arrival time.',
     'La hora de salida debe ser posterior a la de llegada.', 'Die Abfahrtszeit muss nach der Ankunftszeit liegen.',
     "L'ora di partenza deve essere successiva a quella di arrivo."),
    ('Sélectionnez une intervention pour éditer son bon.', 'Select a service call to print its report.',
     'Seleccione una intervención para generar su parte.', 'Wählen Sie einen Einsatz für den Bericht aus.',
     'Selezionare un intervento per generarne il rapportino.'),
    ("Bon d'intervention généré.", 'Service report generated.', 'Parte de intervención generado.',
     'Einsatzbericht erstellt.', 'Rapportino di intervento generato.'),
    ("Bon d'intervention généré :\n{dest}\n\nL'ouvrir maintenant ?",
     'Service report generated:\n{dest}\n\nOpen it now?',
     'Parte de intervención generado:\n{dest}\n\n¿Abrirlo ahora?',
     'Einsatzbericht erstellt:\n{dest}\n\nJetzt öffnen?',
     'Rapportino di intervento generato:\n{dest}\n\nAprirlo ora?'),
    ("BON D'INTERVENTION N° {num}", 'SERVICE REPORT No. {num}', 'PARTE DE INTERVENCIÓN N.º {num}',
     'EINSATZBERICHT Nr. {num}', 'RAPPORTINO DI INTERVENTO N. {num}'),
    ('Intervention du {date}', 'Service call of {date}', 'Intervención del {date}', 'Einsatz vom {date}',
     'Intervento del {date}'),
    ('CLIENT', 'CUSTOMER', 'CLIENTE', 'KUNDE', 'CLIENTE'),
    ('MACHINE', 'MACHINE', 'EQUIPO', 'GERÄT', 'MACCHINA'),
    ('Contact : {v}', 'Contact: {v}', 'Contacto: {v}', 'Ansprechpartner: {v}', 'Referente: {v}'),
    ('N° de série : {v}', 'Serial no.: {v}', 'N.º de serie: {v}', 'Seriennr.: {v}', 'N. di serie: {v}'),
    ("Garantie jusqu'au {date}", 'Warranty until {date}', 'Garantía hasta el {date}', 'Garantie bis {date}',
     'Garanzia fino al {date}'),
    ('Garantie terminée le {date}', 'Warranty ended on {date}', 'Garantía terminada el {date}',
     'Garantie abgelaufen am {date}', 'Garanzia scaduta il {date}'),
    ('Le technicien', 'The technician', 'El técnico', 'Der Techniker', 'Il tecnico'),
    ('Le client — « bon pour accord »', 'The customer — “approved”', 'El cliente — «conforme»',
     'Der Kunde — „einverstanden“', 'Il cliente — «per approvazione»'),
    ('Nom, date et signature', 'Name, date and signature', 'Nombre, fecha y firma', 'Name, Datum und Unterschrift',
     'Nome, data e firma'),
]
register_translations(TRANSLATIONS)


if __name__ == "__main__":
    enable_hidpi()   # affichage net (non flou) sur les écrans à 125 % / 150 % ; l'interface est mise à l'échelle par px()
    app = App()
    if not getattr(app, "_abort", False):
        app.mainloop()
