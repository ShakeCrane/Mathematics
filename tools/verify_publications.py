#!/usr/bin/env python3
"""Validate the seven-record publication registry against the human-facing index and BibTeX."""
import argparse
import json
import re
import subprocess
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--git", action="store_true", help="read committed HEAD versions of registry and indexes")
args = parser.parse_args()

def read_text(relative):
    if args.git:
        return subprocess.check_output(
            ["git", "cat-file", "blob", "HEAD:" + relative],
            cwd=ROOT,
        ).decode("utf-8")
    return (ROOT / relative).read_text(encoding="utf-8")

ledger = json.loads(read_text("docs/publications.json"))
publications_md = read_text("docs/PUBLICATIONS.md")
publications_bib = read_text("docs/PUBLICATIONS.bib")

if ledger.get("schema_version") != 1:
    raise SystemExit("Publication registry: unsupported schema_version")
records = ledger.get("records")
if not isinstance(records, list) or len(records) != 7:
    raise SystemExit("Publication registry: expected exactly seven records")

ids = set()
keys = set()
allowed_formalization = {
    "NOT_STARTED", "IN_PROGRESS", "AUXILIARY_ONLY",
    "TOP_LINE_PARTIAL", "TOP_LINE_COMPLETE",
}
sha1_re = re.compile(r"^[0-9a-f]{40}$")

for record in records:
    key = record["citation_key"]
    alpha = record["alphaXiv"]
    alpha_id = alpha["id"]
    if key in keys or alpha_id in ids:
        raise SystemExit("Publication registry: duplicate citation key or alphaXiv ID")
    keys.add(key)
    ids.add(alpha_id)
    if not isinstance(record.get("version_history"), list):
        raise SystemExit(f"{key}: version_history must be a list")

    if record["status"] != "PREPRINT_PUBLIC" or record["peer_reviewed"] is not False:
        raise SystemExit(f"{key}: public-preprint status or peer-review boundary is inconsistent")
    if alpha["url"] != "https://www.alphaxiv.org/abs/" + alpha_id:
        raise SystemExit(f"{key}: alphaXiv URL does not match its record ID")
    date.fromisoformat(alpha["public_date"])

    repository = record["repository"]
    if repository["branch"] not in {"main", "goldbach-proof-society"}:
        raise SystemExit(f"{key}: unexpected repository branch")
    if not sha1_re.fullmatch(repository["snapshot_commit"]):
        raise SystemExit(f"{key}: invalid snapshot commit SHA")
    directory = repository["directory"]
    for kind, suffix in {
        "pdf": "/article.pdf",
        "latex": "/build/source/main.tex",
        "verification": "/support/verification.md",
    }.items():
        artifact = record["artifacts"][kind]
        if artifact["path"] != directory + suffix:
            raise SystemExit(f"{key}: unexpected {kind} artifact path")
        if not sha1_re.fullmatch(artifact["git_blob_sha1"]):
            raise SystemExit(f"{key}: invalid {kind} Git blob SHA")
    formal = record["formalization"]
    if formal["status"] not in allowed_formalization:
        raise SystemExit(f"{key}: unknown Lean formalization status")
    if formal["manifest"]["path"] != "lean/formalization.yaml":
        raise SystemExit(f"{key}: unexpected formalization manifest path")
    if not sha1_re.fullmatch(formal["manifest"]["git_blob_sha1"]):
        raise SystemExit(f"{key}: invalid formalization manifest blob SHA")
    lean_files = formal.get("lean_files", [])
    if not lean_files:
        raise SystemExit(f"{key}: formalization evidence has no Lean files")
    for lean_file in lean_files:
        if not sha1_re.fullmatch(lean_file["git_blob_sha1"]):
            raise SystemExit(f"{key}: invalid Lean file blob SHA")

    matching_rows = [
        line for line in publications_md.splitlines()
        if line.startswith("|") and alpha_id in line
    ]
    if len(matching_rows) != 1 or record["version"] not in matching_rows[0]:
        raise SystemExit(f"{key}: PUBLICATIONS.md is missing or has a mismatched version row")
    if alpha["url"] not in publications_md:
        raise SystemExit(f"{key}: PUBLICATIONS.md is missing the alphaXiv URL")

    bib_pattern = re.compile(
        r"@misc\s*\{\s*" + re.escape(key) + r"\s*,([\s\S]*?)\n\}",
        re.MULTILINE,
    )
    bib_match = bib_pattern.search(publications_bib)
    if not bib_match:
        raise SystemExit(f"{key}: PUBLICATIONS.bib is missing its entry")
    bib_entry = bib_match.group(1)
    def bib_field(name):
        match = re.search(r"^\\s*" + re.escape(name) + r"\\s*=\\s*\\{(.*?)\\},?\\s*$", bib_entry, re.MULTILINE)
        return match.group(1).strip() if match else None
    if bib_field("title") != record["bibtex_title"]:
        raise SystemExit(f"{key}: BibTeX title does not match the registry")
    if bib_field("author") != record["bibtex_author"]:
        raise SystemExit(f"{key}: BibTeX author does not match the registry")
    if alpha["url"] not in bib_entry or not re.search(
        r"version\s*=\s*\{" + re.escape(record["version"]) + r"\}",
        bib_entry,
    ):
        raise SystemExit(f"{key}: BibTeX URL or version does not match the registry")

print(
    f"Publication registry PASS: {len(records)} records, "
    f"{len(ids)} unique alphaXiv IDs, {len(keys)} unique BibTeX keys",
    flush=True,
)
