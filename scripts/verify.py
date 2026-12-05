"""Verify the pinned library, public axiom inventory and sandboxed main theorem."""
from pathlib import Path
import hashlib, json, re, os, sys, subprocess, argparse
root = Path(__file__).resolve().parents[1]
os.chdir(root)
PIN = "aa83c87b6c62b537761be8e3793903a10e0e8b728703362f4e1be12edecfd2e2"
LEGACY_PIN = "6ef450dba8ad01f6f776b688c9c086b2b4b3786bfe7da418514a899dd4415b8a"
JUDGE_SUFFIX = '\n/-- The statement for the Palomar judge only. No solution imports this file.\nThe radius is exact, the clusters are closed and every center is quantified. -/\ntheorem Fivefold.weak_fivefold : Fivefold.WeakFivefold := by\n  sorry\n'
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGET = "Fivefold.weak_fivefold"

def demand(ok, msg):
    if not ok:
        raise SystemExit(msg)

def source_files():
    return [Path("Challenge.lean"), Path("WeakFivefold.lean"),
            *sorted(Path("WeakFivefold").rglob("*.lean"),
                    key=lambda p: (p.as_posix().casefold(), p.as_posix())),
            *([Path("Solution.lean")] if Path("Solution.lean").exists() else [])]

def check_sources():
    data = Path("Challenge.lean").read_bytes().replace(b"\r\n",b"\n")
    demand(hashlib.sha256(data).hexdigest()==PIN, "frozen Challenge.lean changed")
    config = json.loads(Path("comparator.json").read_text())
    demand(config == dict(challenge_module="PalomarChallenge",solution_module="Solution",
        theorem_names=[TARGET],definition_names=[],permitted_axioms=["propext","Classical.choice","Quot.sound"]),
        "unexpected comparator configuration")
    # Undo only the module-system header. The original mathematical text
    # and imports must reproduce the v0.2.0 digest byte for byte.
    legacy = data.removeprefix(b"module\n\n").replace(b"public import ", b"import ")
    legacy = legacy.replace(b"\n@[expose] public section\n", b"", 1)
    demand(hashlib.sha256(legacy).hexdigest()==LEGACY_PIN, "mathematical statement drift")
    judge = Path("PalomarChallenge.lean")
    demand(judge.read_text(encoding="utf8") == data.decode() + JUDGE_SUFFIX,
           "isolated judge must exactly mirror the frozen statement")
    reference = json.loads(Path("comparator-reference.json").read_text())
    demand(reference == dict(config, challenge_module="Reference"), "reference drift")
    for p in [*source_files(), *sorted(Path(".").glob("*.lean")), *Path("docs").rglob("*.lean")]:
        if p == judge:
            continue
        if not p.exists() and p.name=="Axioms.lean": continue
        s = p.read_text(encoding="utf8")
        demand("PalomarChallenge" not in s, f"judge dependency in {p}")
        # A source hygiene check. Kernel dependency reports are checked separately.
        bad = re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern)\b",s)
        demand(not bad,f"forbidden token in {p}: {bad.group() if bad else ''}")
    print("Challenge SHA-256 (LF)",PIN,flush=True)

def theorem_names():
    names=[]
    for p in source_files():
        stack=[]
        for line in p.read_text(encoding="utf8").splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif re.match(r"^(?:noncomputable )?section\b",line): stack.append("")
            elif re.match(r"^end(?:\s|$)",line):
                if stack: stack.pop()
            m=re.match(r"^(?:public |protected )?(?:lemma|theorem) ([^\s(:]+)",line)
            if m: names.append(".".join([x for x in stack if x]+[m[1]]))
    demand(len(names)==len(set(names)),"duplicate theorem in generated inventory")
    return names

def run(args,log):
    print("+",*args,flush=True)
    with log.open("w",encoding="utf8") as f:
        cmd=subprocess.run(args,stdout=f,stderr=subprocess.STDOUT)
    if cmd.returncode:
        print(log.read_text(encoding="utf8",errors="replace")[-3500:])
        raise SystemExit(f"{args} exited {cmd.returncode}. See {log}")

def check_report(text,names):
    rows={}
    for name, ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text):
        rows[name]={a.strip() for a in ax.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms",text): rows[name]=set()
    demand(set(names)==set(rows),f"axiom inventory mismatch: {set(names)^set(rows)}")
    for n,ax in rows.items(): demand(ax<=ALLOWED,f"forbidden axioms: {n} {ax-ALLOWED}")
    return sorted(set().union(*rows.values()))

def main():
    a=argparse.ArgumentParser()
    a.add_argument("--regenerate",action="store_true",help="write the source inventory and exit")
    a.add_argument("--full",action="store_true",help="also require the exact theorem and sandboxed Comparator")
    a.add_argument("--out",default="verification/local")
    args=a.parse_args()
    check_sources()
    names=theorem_names()
    has_sol=Path("Solution.lean").is_file()
    head="module\n\nimport WeakFivefold\n"+("import Solution\n" if has_sol else "")
    content=head+"\n#print Fivefold.WeakFivefold\n"+"".join("#print axioms "+n+"\n" for n in names)
    if args.regenerate:
        Path("Axioms.lean").write_text(content,encoding="utf8",newline="\n")
        print(len(names),"public theorems inventoried")
        return
    demand(Path("Axioms.lean").read_text(encoding="utf8")==content,"stale Axioms.lean")
    out=Path(args.out)
    out.mkdir(parents=True,exist_ok=True)
    run(["lake","build"]+(["Solution","WeakFivefold"] if has_sol else []),out/"build.log")
    run(["lake","env","lean","Axioms.lean"],out/"axioms.log")
    allowed=check_report((out/"axioms.log").read_text(encoding="utf8"),names)
    report=dict(challenge_sha256=PIN,build="passed",theorems_checked=len(names),
                used_axioms=allowed,main_theorem_in_inventory=TARGET in names,
                comparator="not run",mode="full" if args.full else "partial")
    def save():
        (out/"result.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
        print(json.dumps(report),flush=True)
    save()
    if not args.full: return
    demand(has_sol and TARGET in names,"OPEN: exact main theorem missing. Comparator has no full solution to judge.")
    # The trusted reference and the submission share definitions and auxiliary
    # geometry. Each contains a complete, independently assembled proof.
    ref=Path("Reference.lean")
    demand(ref.is_file(),"missing independent reference")
    trusted=ref.read_text(encoding="utf8")
    demand("theorem Fivefold.weak_fivefold : Fivefold.WeakFivefold :=" in trusted,
           "reference no longer states the frozen theorem")
    demand("import Solution" not in trusted,"reference must not import the submission")
    run(["lake","env","lean","Reference.lean"],out/"reference.log")
    check_report((out/"reference.log").read_text(encoding="utf8"), [TARGET])
    run(["lake","comparator","--config=comparator-reference.json"],out/"comparison-reference.log")
    run(["lake","comparator","--config=comparator.json"],out/"comparator.log")
    report["reference_comparison"]="passed"
    report["challenge_module"]="PalomarChallenge"
    report["comparator"]="passed"
    save()
if __name__=="__main__": main()
