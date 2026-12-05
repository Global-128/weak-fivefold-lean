"""Check the same frozen theorem with the toolchain's nanoda and Lean kernels."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("verification/nanoda"))
    out = parser.parse_args().out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    report = out / "result.json"
    report.unlink(missing_ok=True)
    verify.check_sources()
    config = Path("comparator-nanoda.json")
    expected = json.loads(Path("comparator.json").read_text(encoding="utf8"))
    expected["external_kernels"] = {"nanoda": ["nanoda_bin"]}
    verify.demand(json.loads(config.read_text(encoding="utf8")) == expected,
                  "nanoda configuration differs from the approved target or kernels")

    # Elan can expose Lake without putting the bundled external kernel on PATH.
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    bindir = prefix / "bin"
    kernel = bindir / "nanoda_bin"
    verify.demand(kernel.is_file() and os.access(kernel, os.X_OK),
                  f"missing executable {kernel}")
    os.environ["PATH"] = str(bindir) + os.pathsep + os.environ["PATH"]
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    toolchain = Path("lean-toolchain").read_text(encoding="utf8").strip()
    verify.demand(lean.startswith("Lean (version " + toolchain.split(":v")[-1] + ","),
                  f"unexpected Lean version: {lean}")
    nanoda = subprocess.check_output([str(kernel), "--help"], text=True).splitlines()[0]
    kernel_hash = hashlib.sha256(kernel.read_bytes()).hexdigest()
    print(lean, nanoda, "nanoda SHA-256 " + kernel_hash, sep="\n", flush=True)

    log = out / "comparator.log"
    verify.run(["lake", "comparator", f"--config={config}"], log)
    lines = log.read_text(encoding="utf8").splitlines()
    for line in ("nanoda kernel accepts the solution",
                 "Lean default kernel accepts the solution", "Your solution is okay!"):
        verify.demand(line in lines, f"missing Comparator verdict: {line}")
        print(line)
    result = dict(theorem=verify.TARGET, challenge_sha256=verify.PIN, lean=lean,
                  nanoda=nanoda, nanoda_sha256=kernel_hash, comparator="passed",
                  accepted_by=["nanoda", "Lean default kernel"])
    report.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()
