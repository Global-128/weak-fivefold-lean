"""Render both human-readable views of the manuscript graph."""
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
graph = json.loads((HERE / "proof-dag.json").read_text(encoding="utf8"))
rows = graph["nodes"]

def render_map():
    out = ["# Manuscript and Lean declarations", "",
           "The revised [English manuscript](../paper/weak-fivefold.pdf) follows the proof exported by [Solution.lean](../Solution.lean). Names are relative to `Fivefold`. Each row lists declarations in the transitive project dependencies of the main theorem. Several paragraphs can develop a single Lean lemma, and a single paragraph may combine several declarations. The third column explains the correspondence.", "",
           "For example, A4 isolates the inequalities inside `Model.maximal_low_corner`. That declaration also uses the existence argument in A5. The proof does not assume the finished theorem to discharge any of its cases.", ""]
    for chapter in ["Framework", *"ABCDEFG"]:
        group = [r for r in rows if (r["kind"] == "framework" if chapter == "Framework" else r["kind"] == "paper" and r["id"][0] == chapter)]
        heading = "Statement and assembly" if chapter == "Framework" else (HERE.parent / group[0]["source"]).read_text(encoding="utf8").splitlines()[0][2:]
        out.extend(["## " + heading, "", "| Manuscript | Lean declarations | Role in the proof |", "|---|---|---|"])
        for r in group:
            names = ", ".join("`" + n + "`" for n in r["lean_support"])
            out.append(f"| [{r['id']}](../{r['source']}) · {r['title']} | {names} | {r['role']} |")
        out.append("")
    out += ["## How to check this table", "",
            "Run `python3 docs/check_map.py` after building the project. It resolves the listed names in Lean and checks that they occur in the dependency traversal from `Fivefold.weak_fivefold`. Name reachability cannot establish that an English sentence expresses a given Lean type. See the [mathematical audit](AUDIT.md) and [revision record](../history/README.md).", ""]
    return "\n".join(out)

def render_route():
    out = ["# Proof dependencies", "",
           "An arrow runs from a mathematical prerequisite to the argument that uses it. The graph follows the revised exposition. The [theorem map](THEOREM_MAP.md) links its nodes to actual declarations. The nodes SETUP, SPLIT and RESULT bookend the 38 numbered assertions.", "",
           "## Reading paths", "",
           "1. **No short edge.** A4 gives a conditional corner estimate. A5 supplies the corner. A6 forces unit sides, so B1–B8 give incompatible constraints on five exterior centers.",
           "2. **Short edges on both rays.** C2 covers a supporting line by short steps. C3 controls the rings and C6 rules out height zero. For positive height, C10 supplies an outgoing edge and C4–C5 and C7–C9 exclude the cycle.",
           "3. **A unique short partner.** D2 gives visibility and E4 gives reciprocity. F1–F3 bound the height by a finite midpoint argument. G2 treats height zero separately. The remaining argument uses the positive-height results of C and the unit-side exclusion in B5.",
           "", "## Directed graph", "", "```mermaid", "flowchart TD"]
    for r in rows:
        label = (r["id"] + " · " if r["kind"] == "paper" else "") + r["label"]
        out.append(f'    {r["id"]}["{label}"]')
    for r in rows:
        out += [f'    {a} --> {r["id"]}' for a in r["depends_on"]]
    out += ["    classDef focus fill:#e1f5ee,stroke:#156956,color:#193447", "    class SETUP,SPLIT,RESULT,A6,B8,C1,G1 focus", "```", "",
            "## Maintenance", "",
            "The [JSON graph](proof-dag.json) stores the manuscript titles, direct prerequisites, proof roles and Lean names. After a reviewed change run `python3 docs/render_map.py --write`. Run `python3 docs/check_proof_dag.py` and `python3 docs/check_map.py` to check both views. The proof uses finite configurations in F. No external group theorem is a prerequisite.", ""]
    return "\n".join(out)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    for name, text in [("THEOREM_MAP.md", render_map()), ("ROADMAP.md", render_route())]:
        p = HERE / name
        if args.write:
            p.write_text(text, encoding="utf8", newline="\n")
        elif text != p.read_text(encoding="utf8"):
            raise SystemExit(f"Stale {name}. Inspect proof-dag.json and regenerate both views.")
    print("Manuscript table and roadmap agree with the graph.")

if __name__ == "__main__":
    main()
