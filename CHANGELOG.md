# Journal des modifications / Changelog

Toutes les évolutions notables du logiciel sont listées ici, de la plus récente à la plus ancienne.
All notable changes are listed here, newest first.

## [1.1.0 alpha] — 2026-12-17

### Ajouté / Added
- **Onglet Accueil** : tableau de bord affiché au démarrage (interventions en cours, machines en panne ou en réparation, échéances sous 30 jours, maintenances en retard), avec les listes « À traiter » et « Échéances » ; un clic ouvre la fiche concernée. Il remplace la fenêtre d'alerte du démarrage.
  **Home tab**: dashboard shown at startup (open service calls, faulty devices, due dates within 30 days, overdue maintenance) with "To do" and "Due dates" lists; one click opens the record. It replaces the startup alert window.
- **Onglet Planning** : tâches de maintenance préventive récurrentes, par machine ou pour tout le parc d'un client. « Marquer comme faite » calcule la prochaine échéance et peut enregistrer une intervention « Maintenance ». Export CSV du planning.
  **Schedule tab**: recurring preventive maintenance tasks, per device or for a customer's whole fleet. "Mark as done" computes the next due date and can log a "Maintenance" service call. CSV export of the schedule.
- **Bon d'intervention PDF** (bouton « Bon PDF » des interventions) : numéroté, avec horaires, durée, travaux réalisés, pièces utilisées et cases de signature du technicien et du client.
  **Service report PDF** ("Bon PDF" button): numbered, with times, duration, work carried out, parts used and signature boxes.
- Interventions : heures d'arrivée et de départ (durée calculée), travaux réalisés, pièces utilisées ; colonne « Durée ».
  Service calls: arrival and departure times (computed duration), work carried out, parts used; "Duration" column.

### Modifié / Changed
- En-tête plus discret : petite icône et « O&O » au lieu du grand logo.
  Slimmer header: small icon and "O&O" instead of the large logo.
- La barre d'état en bas de la fenêtre reste visible même dans une petite fenêtre.
  The status bar stays visible even in a small window.
- Base de données en version 3 : les bases existantes sont mises à niveau automatiquement, après une copie de sécurité.
  Database version 3: existing databases are upgraded automatically, after a safety copy.

## [1.0.1 alpha] — 2026-12-15

### Modifié / Changed
- Les dates s'affichent au format de la langue choisie dans les tableaux et les formulaires (`14/12/2026`, ou `14.12.2026` en allemand). La saisie accepte toujours `JJ/MM/AAAA` et `AAAA-MM-JJ`. Les données existantes ne changent pas.
  Dates are shown in the selected language's format in tables and forms. Input still accepts both formats. Existing data is unchanged.
- Licence : le logiciel est désormais publié sous **GNU GPL v3** (ou ultérieure).
  License: the software is now released under the **GNU GPL v3** (or later).

## [1.0 alpha] — 2026-12-15

Première version. / First release.

- Clients, machines, interventions et contrats. / Customers, devices, service calls and contracts.
- 34 actions de dépannage en 7 catégories, outils portables. / 34 troubleshooting actions in 7 categories, portable tools.
- Infos PC, alertes de garantie et de contrat. / PC info, warranty and contract alerts.
- Export CSV, fiche PDF client. / CSV export, customer PDF sheet.
- Sauvegardes automatiques et manuelles. / Automatic and manual backups.
- 5 langues : français, anglais, espagnol, allemand, italien. / 5 languages.

[1.1.0 alpha]: https://github.com/octohm-coder/ohm-octet-gestion-parc/releases/tag/v1.1.0-alpha
[1.0.1 alpha]: https://github.com/octohm-coder/ohm-octet-gestion-parc/releases/tag/v1.0.1-alpha
