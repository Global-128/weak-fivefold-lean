"""Validate the two public metadata files and their links to the verified project."""

import hashlib
import json
from pathlib import Path
import urllib.request

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
RAW = "https://raw.githubusercontent.com/"
SCHEMAS = {
    "CITATION.cff": (
        "citation-file-format/citation-file-format/396f738fb025b1d8acdb02a56ffc923f95dc8999/schema.json",
        "0b8d22140da702d766df318dcff3a91af2f39521298dcf36d76315fd99cc169b",
    ),
    "formalization.yaml": (
        "mathlib-initiative/formalization.yaml/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json",
        "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce",
    ),
}


def require(test, detail):
    if not test:
        raise SystemExit(detail)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def validate(name):
    path, sha = SCHEMAS[name]
    with urllib.request.urlopen(RAW + path, timeout=45) as response:
        data = response.read()
    require(hashlib.sha256(data).hexdigest() == sha, f"Schema digest mismatch for {name}")
    value = yaml.safe_load(read(name))
    jsonschema.validate(value, json.loads(data), format_checker=jsonschema.FormatChecker())
    print(f"{name} passed its pinned schema")
    return value


def main():
    cff = validate("CITATION.cff")
    spec = validate("formalization.yaml")
    require(spec["version"] == "v0.4", "Unexpected formalization format")
    require(cff["url"].endswith("/tree/v" + cff["version"]), "Citation version mismatch")
    require(cff["url"] in read("CITATION.bib"), "BibTeX and CFF refer to different editions")
    require(read("paper/Front.md").startswith("# " + cff["title"] + "\n"), "Title mismatch")
    require(cff.get("license") == spec["project"]["license"] == "Apache-2.0",
            "Inconsistent license metadata")
    require(hashlib.sha256((ROOT / "LICENSE").read_bytes()).hexdigest() ==
            "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
            "Apache-2.0 text changed")
    require(spec["project"]["authors"] == spec["project"]["responsible_maintainers"]
            == ["Global-128"], "Review author and maintainer attribution")
    require(cff["authors"] == [{"name": "Global-128"}] and
            "author       = {{Global-128}}" in read("CITATION.bib") and
            "Global-128" in read("paper/Front.md"), "Publication credit mismatch")
    require(cff["version"] == "0.3.1" and 'version = "0.3.1"' in read("lakefile.toml"),
            "Publication edition mismatch")
    for key, name in spec["alignment"].items():
        if key not in {"namespace", "statements"}:
            require((ROOT / name).is_file(), f"Missing alignment file for {key}")
    require(spec["sources"][1]["type"] == "paper" and
            spec["sources"][1]["relationship"] == "formalizes", "Check the source edition")
    result, = spec["status"]["main_results"]
    config = json.loads(read(result["comparator_config"]))
    require([result["declaration"]] == config["theorem_names"], "Incorrect theorem")
    require("theorem " + result["declaration"] + " :" in read(result["file"]), "Declaration missing")
    require(set(result["axioms"]) == set(config["permitted_axioms"]) ==
            set(spec["status"]["axioms"]), "Inconsistent axiom metadata")
    rows = read("verification/v0.3.1/sources.sha256").splitlines()
    expected = {p.relative_to(ROOT).as_posix() for pattern in [
        "*.lean", "WeakFivefold/**/*.lean", "docs/*.lean", "scripts/*.py", "docs/*.py",
        "comparator*.json", "lean-toolchain", "lake-manifest.json", "lakefile.toml"
    ] for p in ROOT.glob(pattern)}
    require(len(rows) == len(expected) and
            {row.split(maxsplit=1)[1] for row in rows} == expected, "Proof manifest incomplete")
    for row in rows:
        digest, path = row.split(maxsplit=1)
        require(hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == digest,
                f"Proof input differs from the recorded edition: {path}")
    print(f"Metadata, rights, manuscript and {len(rows)} proof inputs agree.")


if __name__ == "__main__":
    main()
