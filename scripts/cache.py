"""Fetch only the transitive closure of the project's direct Mathlib imports."""
from pathlib import Path
import os, re, subprocess
os.chdir(Path(__file__).resolve().parents[1])
imports=set()
for path in [Path("Challenge.lean"), *Path("WeakFivefold").rglob("*.lean")]:
    imports.update(re.findall(r"^(?:public )?import (Mathlib(?:\.[A-Za-z_0-9]+)+)\s*$",
                               path.read_text(encoding="utf8"),re.M))
if not imports: raise SystemExit("no direct Mathlib imports found")
print("Direct Mathlib imports:", *sorted(imports),sep="\n",flush=True)
subprocess.run(["lake","exe","cache","get",*sorted(imports)],check=True)
