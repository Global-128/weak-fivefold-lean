"""Offline negative controls. All mutations are confined to temporary copies."""
import contextlib, io, os, shutil, subprocess, sys, tempfile
from pathlib import Path
import verify
root=verify.root

def reject(label, f):
    try:
        f()
    except SystemExit as ex:
        print("REJECTED",label,"-",ex)
    else:
        raise RuntimeError(f"accepted {label}")

def require(x,msg):
    if not x: raise RuntimeError(msg)

def main():
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        for p in verify.source_files()+[Path("comparator.json"),Path("comparator-reference.json"),Path("PalomarChallenge.lean"),Path("Axioms.lean"),Path("scripts/verify.py")]:
            dst=work/p
            dst.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(root/p,dst)
        try:
            os.chdir(work)
            verify.check_sources()
            src=Path("Challenge.lean")
            original=src.read_bytes()
            src.write_bytes(original.replace(b"dist y x \xe2\x89\xa4 2",b"dist y x < 2"))
            require(original!=src.read_bytes(),"boundary mutation missing")
            reject("strict instead of closed cluster",verify.check_sources)
            src.write_bytes(original)
            judge = Path("PalomarChallenge.lean")
            expected = judge.read_bytes()
            judge.write_bytes(expected.replace(b"Fivefold.WeakFivefold :=",b"True :="))
            reject("registration theorem changed", verify.check_sources)
            judge.write_bytes(expected)
            sol = Path("Solution.lean")
            saved = sol.read_bytes()
            sol.write_bytes(b"import PalomarChallenge\n" + saved)
            reject("imported registration stub", verify.check_sources)
            sol.write_bytes(saved)
            inventory=Path("Axioms.lean")
            inventory.write_text(inventory.read_text(encoding="utf8")+"\n",encoding="utf8")
            r=subprocess.run([sys.executable,"scripts/verify.py"],text=True,capture_output=True)
            require(r.returncode!=0 and "stale Axioms.lean" in r.stderr,"stale inventory accepted")
            print("REJECTED stale inventory")
            reject("extra axiom",lambda: verify.check_report(
                "'T' depends on axioms: [propext, new_unproved_fact]",["T"]))
            reject("missing report",lambda: verify.check_report("",["T"]))
        finally:
            os.chdir(root)
    print("All six negative controls passed.")

if __name__=="__main__": main()
