# Ohm & Octet — Gestion de Parc Informatique / IT Asset Management

[![Licence GPL v3](https://img.shields.io/badge/licence-GPL--3.0-1f7a4d)](LICENSE)
[![Dernière version](https://img.shields.io/github/v/release/octohm-coder/ohm-octet-gestion-parc?include_prereleases&label=version&color=1f7a4d)](https://github.com/octohm-coder/ohm-octet-gestion-parc/releases)
[![Téléchargements](https://img.shields.io/github/downloads/octohm-coder/ohm-octet-gestion-parc/total?label=t%C3%A9l%C3%A9chargements&color=1f7a4d)](https://github.com/octohm-coder/ohm-octet-gestion-parc/releases)
![Windows](https://img.shields.io/badge/Windows-10%20%7C%2011-0078D6?logo=windows)
![Python 3.12](https://img.shields.io/badge/Python-3.12-3776AB?logo=python&logoColor=white)
![5 langues](https://img.shields.io/badge/langues-FR%20%C2%B7%20EN%20%C2%B7%20ES%20%C2%B7%20DE%20%C2%B7%20IT-555)

**Version 1.0.1 alpha** · [Français](#français) · [English](#english) · [Nouveautés / Changelog](CHANGELOG.md)

Contact : contact@octohm.net · Site : https://www.octohm.net

![Démonstration : clients, machines, interventions, contrats et maintenance](docs/captures/demo.gif)

---

## Français

Logiciel de bureau pour suivre un parc informatique : **clients, machines, interventions et contrats**. Il détecte les caractéristiques du PC, propose 34 actions de dépannage, exporte en PDF et CSV et sauvegarde automatiquement. Les données restent en local (base SQLite), protégées par un mot de passe. Interface en **français, anglais, espagnol, allemand et italien**.

> **Alpha** : le logiciel est complet mais encore jeune. Il est conçu pour Windows ; sous Linux, les actions de maintenance propres à Windows ne s'appliquent pas. Les retours sont les bienvenus.

**Télécharger** : [GestionParc.exe pour Windows](https://github.com/octohm-coder/ohm-octet-gestion-parc/releases) (sans installer Python).

### Captures d'écran

*Données fictives.*

![Machines : parc par client, garanties et statuts](docs/captures/02-machines.png)

| Clients | Interventions |
|---|---|
| ![Clients](docs/captures/01-clients.png) | ![Interventions](docs/captures/03-interventions.png) |
| **Contrats** | **Maintenance** |
| ![Contrats](docs/captures/04-contrats.png) | ![Maintenance : 34 actions de dépannage](docs/captures/05-maintenance.png) |

### Fonctionnalités

- **Clients** : coordonnées, notes, fiche PDF complète (machines, interventions, contrats).
- **Machines** : type, marque, modèle, n° de série, dates d'achat et de garantie, statut, caractéristiques, photo.
- **Interventions** : historique par machine (date, type, technicien, description, statut).
- **Contrats** : référence, type, dates de début et de fin.
- **Maintenance** : 34 actions de dépannage réparties en 7 catégories (réseau, système, performances, sécurité, diagnostic avancé, applications, informations système). Elles s'exécutent en arrière-plan, sont annulables, et peuvent journaliser automatiquement une intervention. Les actions sensibles demandent une confirmation et les droits administrateur.
- **Outils portables** : un dossier par catégorie ; tout `.exe` déposé apparaît comme un bouton « Lancer ».
- **Infos PC** : système, matériel, réseau, stockage, logiciels installés ; ajout de l'ordinateur au parc en un clic.
- **Alertes** : garanties et contrats arrivant à échéance sous 30 jours.
- **Export CSV** (compatible Excel en version française) et **fiche PDF** client.
- **Sauvegardes** : une copie automatique par jour, une avant chaque migration de la base et avant chaque suppression ; sauvegarde manuelle en ZIP (base + photos).
- **5 langues**, modifiables à tout moment sans redémarrer.
- **Affichage net** sur les écrans zoomés (125 %, 150 %, 200 %).

### Installation

1. Installer [Python 3](https://www.python.org/downloads/) (testé avec 3.12 ; tkinter est inclus sous Windows).
2. Installer les dépendances (le logiciel démarre même s'il en manque, avec des fonctions en moins) :
   ```
   pip install -r requirements.txt
   ```
   | Module | Sert à |
   |---|---|
   | `psutil` | RAM, disques, réseau, durée de fonctionnement (Infos PC) |
   | `reportlab` | fiches PDF |
   | `Pillow` | logo et aperçu des photos |
3. Lancer :
   ```
   python gestion_parc.py
   ```
4. Au premier lancement, choisir la langue puis définir un mot de passe. Les fichiers suivants sont créés à côté du script :

   | Fichier / dossier | Contenu |
   |---|---|
   | `parc.db` | vos données |
   | `config.json` | mot de passe (haché) et langue |
   | `photos/` | photos des machines |
   | `sauvegardes/` | sauvegardes automatiques (les 10 plus récentes) |
   | `outils_portables/` | vos outils portables |
   | `erreurs.log` | journal en cas d'erreur inattendue |

### Mettre à jour sans toucher aux données

Remplacez uniquement `gestion_parc.py` et relancez. Les autres fichiers ne changent pas ; si la structure de la base évolue, elle est mise à niveau automatiquement (ajouts uniquement), après une copie de sécurité dans `sauvegardes/`. Gardez l'ancien script sous un autre nom pour pouvoir revenir en arrière.

### Langues

Français, English, Español, Deutsch, Italiano. Au premier lancement, le logiciel prend la langue de Windows. Le choix se change par le menu « 🌐 Langue » ou par la liste 🌐 des écrans de connexion. Seul l'affichage est traduit : les types et statuts restent enregistrés en français dans la base, qui se lit donc dans toutes les langues. Les traductions sont dans la table `TRANSLATIONS`, en fin de `gestion_parc.py` ; un texte sans traduction s'affiche en français.

### Sécurité

Le mot de passe n'est jamais stocké en clair (PBKDF2-SHA256, 600 000 itérations, salé). **Il protège l'interface, pas le fichier : `parc.db` n'est pas chiffré.** Toute personne ayant accès au dossier peut lire les données avec un autre outil. Protégez le dossier (session Windows protégée, BitLocker). En cas d'oubli, supprimez `config.json` pour définir un nouveau mot de passe : vos données dans `parc.db` ne sont pas affectées.

### Créer un exécutable Windows

```
pip install pyinstaller
pyinstaller --onefile --windowed --name GestionParc gestion_parc.py
```

L'exécutable est généré dans `dist/`. Placez `parc.db`, `config.json` et les autres dossiers à côté de lui.

### Retours et questions

Un bug, une idée ? [Ouvrez un signalement](https://github.com/octohm-coder/ohm-octet-gestion-parc/issues/new/choose). Une question d'utilisation ? Passez par les [Discussions](https://github.com/octohm-coder/ohm-octet-gestion-parc/discussions). N'envoyez jamais vos données (`parc.db`, `config.json`).

### Licence

Logiciel libre sous licence **[GNU GPL v3](LICENSE)** (ou toute version ultérieure). Vous pouvez l'utiliser, y compris à titre professionnel, l'étudier, le modifier et le redistribuer. Toute version modifiée que vous distribuez doit rester sous la même licence, avec son code source. Le logiciel est fourni sans garantie.

### Marque

Le nom « Ohm & Octet » et son logo identifient le projet.

---

## English

Desktop application for tracking an IT fleet: **customers, devices, service calls and contracts**. It detects the PC's specifications, offers 34 troubleshooting actions, exports to PDF and CSV, and backs up automatically. Data stays local (SQLite database), protected by a password. Interface in **French, English, Spanish, German and Italian**.

> **Alpha**: the software is feature-complete but still young. It is designed for Windows; on Linux, the Windows-specific maintenance actions do not apply. Feedback is welcome.

**Download**: [GestionParc.exe for Windows](https://github.com/octohm-coder/ohm-octet-gestion-parc/releases) (no Python needed).

### Screenshots

*Sample data, interface shown in French (5 languages available).* The animation at the top of this page shows every tab; see the [French section](#captures-décran) for full-size screenshots.

### Features

- **Customers**: contact details, notes, full PDF sheet (devices, service calls, contracts).
- **Devices**: type, brand, model, serial number, purchase and warranty dates, status, specifications, photo.
- **Service calls**: history per device (date, type, technician, description, status).
- **Contracts**: reference, type, start and end dates.
- **Maintenance**: 34 troubleshooting actions in 7 categories (network, system, performance, security, advanced diagnostics, applications, system information). They run in the background, can be cancelled, and can automatically log a service call. Sensitive actions ask for confirmation and require administrator rights.
- **Portable tools**: one folder per category; any `.exe` placed there appears as a "Launch" button.
- **PC info**: system, hardware, network, storage, installed software; add the computer to the inventory in one click.
- **Alerts**: warranties and contracts expiring within 30 days.
- **CSV export** (Excel-friendly) and customer **PDF sheet**.
- **Backups**: one automatic copy per day, one before each database migration and before each deletion; manual ZIP backup (database + photos).
- **5 languages**, switchable at any time without restarting.
- **Sharp display** on scaled screens (125%, 150%, 200%).

### Installation

1. Install [Python 3](https://www.python.org/downloads/) (tested with 3.12; tkinter is included on Windows).
2. Install the dependencies (the software starts even if some are missing, with fewer features):
   ```
   pip install -r requirements.txt
   ```
   | Module | Used for |
   |---|---|
   | `psutil` | RAM, disks, network, uptime (PC info) |
   | `reportlab` | PDF sheets |
   | `Pillow` | logo and photo preview |
3. Run:
   ```
   python gestion_parc.py
   ```
4. On first launch, choose the language and set a password. These files are created next to the script:

   | File / folder | Content |
   |---|---|
   | `parc.db` | your data |
   | `config.json` | password (hashed) and language |
   | `photos/` | device photos |
   | `sauvegardes/` | automatic backups (the 10 most recent) |
   | `outils_portables/` | your portable tools |
   | `erreurs.log` | log of unexpected errors |

### Updating without touching your data

Replace only `gestion_parc.py` and restart. The other files stay as they are; if the database structure changes, it is upgraded automatically (additions only) after a safety copy in `sauvegardes/`. Keep the old script under another name so you can roll back.

### Languages

Français, English, Español, Deutsch, Italiano. On first launch, the software uses the Windows language. Change it from the "🌐 Language" menu or the 🌐 list on the login screens. Only the display is translated: types and statuses are always stored in French in the database, so one database reads in every language. Translations live in the `TRANSLATIONS` table at the end of `gestion_parc.py`; untranslated text is shown in French.

### Security

The password is never stored in clear text (PBKDF2-SHA256, 600,000 iterations, salted). **It protects the interface, not the file: `parc.db` is not encrypted.** Anyone with access to the folder can read the data with another tool. Protect the folder (a protected Windows session, BitLocker). If you forget the password, delete `config.json` to set a new one: your data in `parc.db` is not affected.

### Building a Windows executable

```
pip install pyinstaller
pyinstaller --onefile --windowed --name GestionParc gestion_parc.py
```

The executable is generated in `dist/`. Place `parc.db`, `config.json` and the other folders next to it.

### Feedback and questions

Found a bug or have an idea? [Open an issue](https://github.com/octohm-coder/ohm-octet-gestion-parc/issues/new/choose). Usage question? Use [Discussions](https://github.com/octohm-coder/ohm-octet-gestion-parc/discussions). Never attach your data (`parc.db`, `config.json`).

### License

Free software under the **[GNU GPL v3](LICENSE)** (or any later version). You may use it, including for business, study it, modify it and redistribute it. Any modified version you distribute must stay under the same license, with its source code. The software comes with no warranty.

### Branding

The name "Ohm & Octet" and its logo identify the project.
