"""Resolve the mapped names using Lean in the project environment."""
from pathlib import Path
import json
import re
import subprocess
import sys

docs = Path(__file__).resolve().parent
subprocess.run([sys.executable, str(docs / "render_map.py")], check=True)
graph = json.loads((docs / "proof-dag.json").read_text(encoding="utf8"))
names = {s for node in graph["nodes"] for s in node["lean_support"]
         if s != "Challenge.lean"}
for row in (docs / "THEOREM_MAP.md").read_text(encoding="utf8").splitlines():
    if not row.startswith("| "):
        continue
    names.update(re.findall(r"\x60([A-Za-z0-9_.']+)\x60", row.split("|")[2]))
if not names or not all(re.fullmatch(r"[A-Za-z0-9_.']+", name) for name in names):
    raise SystemExit("invalid declaration list")
code = "import Solution\n" + "".join("#check Fivefold." + name + "\n" for name in sorted(names))
r = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=docs.parent,
                   input=code, capture_output=True, encoding="utf8")
if r.returncode:
    print(r.stderr)
    print("\n".join(line for line in r.stdout.splitlines() if "error" in line))
    raise SystemExit(r.returncode)
traversal = subprocess.run(["lake", "env", "lean", "docs/Dependencies.lean"],
                           cwd=docs.parent, capture_output=True, encoding="utf8")
if traversal.returncode:
    raise SystemExit(traversal.stderr + traversal.stdout)
reachable = {line.removeprefix("reachable Fivefold.") for line in traversal.stdout.splitlines()
             if line.startswith("reachable Fivefold.")}
missing = names - reachable
if missing:
    raise SystemExit("Outside the project dependencies of the main theorem: " + ", ".join(sorted(missing)))
print(f"Lean resolved {len(names)} mapped names. All occur among the {len(reachable)} visited Fivefold declarations.")
