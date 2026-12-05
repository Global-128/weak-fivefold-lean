"""Exercise both Comparator verdicts in an isolated, dependency-free project."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--out", type=Path, default=root / "verification/sandbox")
out = parser.parse_args().out.resolve()
out.mkdir(parents=True, exist_ok=True)

def run(args, label):
    with (out / (label + ".log")).open("w", encoding="utf-8") as log:
        rc = subprocess.run(args, cwd=work, stdout=log, stderr=subprocess.STDOUT).returncode
    print(label, "exit", rc, flush=True)
    return rc

with tempfile.TemporaryDirectory(prefix="fivefold-probe-") as tmp:
    work = Path(tmp)
    shutil.copyfile(root / "lean-toolchain", work / "lean-toolchain")
    decl = "theorem sandbox_probe (p q : Prop) (h : p ∧ q) : "
    modules = {
        "Expected": "q ∧ p := ⟨h.2, h.1⟩",
        "Correct": "q ∧ p := by exact And.intro h.right h.left",
        "Changed": "p ∧ q := h",
    }
    toml = 'name = "fivefoldprobe"\n'
    for name, body in modules.items():
        toml += f'\n[[lean_lib]]\nname = "{name}"\n'
        (work / (name + ".lean")).write_text(decl + body + "\n", encoding="utf-8")
    (work / "lakefile.toml").write_text(toml, encoding="utf-8")
    if run(["lake", "build", *modules], "probe-build"):
        raise SystemExit("Failed to build both valid proofs and their reference")
    verdicts = {}
    for name in ["Correct", "Changed"]:
        config = dict(challenge_module="Expected", solution_module=name,
                      theorem_names=["sandbox_probe"], definition_names=[],
                      permitted_axioms=["propext", "Classical.choice", "Quot.sound"])
        (work / "comparator.json").write_text(json.dumps(config), encoding="utf-8")
        verdicts[name] = run(["lake", "comparator", "--config=comparator.json"], name)
    (out / "verdicts.json").write_text(json.dumps(verdicts, indent=2) + "\n", encoding="utf-8")
    if verdicts != {"Correct": 0, "Changed": 1}:
        raise SystemExit("Unexpected sandbox verdicts")
    log = (out / "Changed.log").read_text(encoding="utf-8", errors="replace")
    if "theorem statement do not match: 'sandbox_probe'" not in log:
        raise SystemExit("No evidence of a statement mismatch in the negative control")
    print("Both sandbox controls passed. This test does not check the conjecture.")
