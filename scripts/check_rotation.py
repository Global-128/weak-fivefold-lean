"""Compile the separate rotation interpretation and audit every public theorem."""

import argparse
from pathlib import Path
import re

import verify

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--log", type=Path, default=Path("verification/local/rotation.log"))
args = parser.parse_args()
args.log.parent.mkdir(parents=True, exist_ok=True)
verify.check_sources()
source = Path("docs/RotationCheck.lean")
text = source.read_text(encoding="utf8")
imports = re.findall(r"^(?:public )?import (.+)$", text, re.M)
verify.demand("Challenge" in imports and all(
    name == "Challenge" or name.startswith("Mathlib.") for name in imports
), "The rotation check should depend only on the statement and Mathlib")
verify.demand(not re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern)\b", text),
              "Unexpected proof construct in the rotation check")
names = re.findall(r"^theorem (\w+)", text, re.M)
queries = re.findall(r"^#print axioms (\w+)$", text, re.M)
verify.demand(names and sorted(names) == sorted(queries), "Incomplete rotation audit")
verify.run(["lake", "env", "lean", str(source)], args.log)
axioms = verify.check_report(args.log.read_text(encoding="utf8"),
                             ["Fivefold.RotationCheck." + name for name in names])
print(f"Checked {len(names)} auxiliary rotation theorems. Axioms: {axioms}")
