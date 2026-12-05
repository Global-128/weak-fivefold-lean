"""Validate the manuscript dependency DAG without third-party packages."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

DOCS = Path(__file__).resolve().parent
PROJECT = DOCS.parent
ID = re.compile(r"[A-Z][A-Z0-9_]*")
PAPER_HEADING = re.compile(r"^## (?:Lemma|Proposition|Theorem) ([A-G]\d+)\.", re.M)
MERMAID_NODE = re.compile(r'^\s*([A-Z][A-Z0-9_]*)\["[^"]+"\]\s*$')
MERMAID_EDGE = re.compile(r"^\s*([A-Z][A-Z0-9_]*) --> ([A-Z][A-Z0-9_]*)\s*$")
MERMAID_SUBGRAPH = re.compile(r'^\s*subgraph [A-Z][A-Z0-9_]*\["[^"]+"\]\s*$')


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def unique_fields(items: list[tuple[str, object]]) -> dict[str, object]:
    fields = {}
    for name, value in items:
        require(name not in fields, f"duplicate JSON field {name!r}")
        fields[name] = value
    return fields


def manuscript_ids() -> dict[str, str]:
    ids = {}
    for chapter in "ABCDEFG":
        source = f"paper/{chapter}.md"
        for marker in PAPER_HEADING.findall((PROJECT / source).read_text(encoding="utf-8")):
            require(marker not in ids, f"duplicate paper identifier {marker}")
            require(marker.startswith(chapter), f"{marker} is in the wrong chapter")
            ids[marker] = source
    return ids


def topological_order(dependencies: dict[str, list[str]]) -> list[str]:
    visited: set[str] = set()
    stack: list[str] = []
    active: set[str] = set()
    result: list[str] = []

    def visit(node: str) -> None:
        if node in active:
            cycle = stack[stack.index(node):] + [node]
            raise ValueError(f"dependency cycle: {' -> '.join(cycle)}")
        if node in visited:
            return
        active.add(node)
        stack.append(node)
        for prerequisite in dependencies[node]:
            visit(prerequisite)
        stack.pop()
        active.remove(node)
        visited.add(node)
        result.append(node)

    for node in sorted(dependencies):
        visit(node)
    return result


def validate_graph(graph: dict, expected_paper: dict[str, str]) -> tuple[list[str], set[tuple[str, str]]]:
    require(graph.get("schema_version") == 2, "unsupported schema version")
    root = graph.get("root")
    rows = graph.get("nodes")
    require(isinstance(rows, list) and bool(rows), "nodes must be a nonempty list")
    dependencies: dict[str, list[str]] = {}
    paper: dict[str, str] = {}
    kinds = {"paper", "framework"}
    statuses = {"mapped"}
    for row in rows:
        require(isinstance(row, dict), "each node must be an object")
        marker = row.get("id")
        require(isinstance(marker, str) and bool(ID.fullmatch(marker)), f"invalid node ID {marker!r}")
        require(marker not in dependencies, f"duplicate node ID {marker}")
        title = row.get("title")
        require(isinstance(title, str) and bool(title.strip()), f"missing title at {marker}")
        kind = row.get("kind")
        status = row.get("lean_status")
        require(isinstance(kind, str) and kind in kinds, f"invalid node kind at {marker}: {kind!r}")
        require(isinstance(status, str) and status in statuses, f"invalid Lean status at {marker}: {status!r}")
        prereqs = row.get("depends_on")
        require(isinstance(prereqs, list) and all(isinstance(x, str) for x in prereqs),
                f"invalid prerequisite list at {marker}")
        require(len(prereqs) == len(set(prereqs)), f"duplicate prerequisite at {marker}")
        support = row.get("lean_support")
        require(isinstance(support, list) and all(isinstance(x, str) and x for x in support),
                f"invalid Lean support list at {marker}")
        require(support and len(support) == len(set(support)), f"inconsistent Lean support at {marker}")
        dependencies[marker] = prereqs
        if kind in {"paper", "framework"}:
            source = row.get("source")
            require(isinstance(source, str) and bool(re.fullmatch(r"paper/[A-Za-z]+\.md", source)),
                    f"invalid manuscript file at {marker}")
            require((PROJECT / source).is_file(), f"missing manuscript file at {marker}: {source}")
            if kind == "paper":
                heading = r"^## (?:Lemma|Proposition|Theorem) " + re.escape(marker) + r"\. (.+)$"
                titles = re.findall(heading, (PROJECT / source).read_text(encoding="utf8"), re.M)
                require(titles == [title], f"manuscript title mismatch at {marker}")
                paper[marker] = source

    require(isinstance(root, str) and root in dependencies, f"unknown result node {root!r}")
    require(paper == expected_paper, "paper IDs or chapter paths differ from graph\n"
            f"  missing: {sorted(expected_paper.items() - paper.items())}\n"
            f"  extra: {sorted(paper.items() - expected_paper.items())}")

    edges = {(prerequisite, node) for node, prereqs in dependencies.items() for prerequisite in prereqs}
    for prerequisite, node in sorted(edges):
        require(prerequisite in dependencies, f"{node} depends on unknown node {prerequisite}")
    order = topological_order(dependencies)

    ancestors = {root}
    for node in reversed(order):
        if node in ancestors:
            ancestors.update(dependencies[node])
    require(ancestors == set(dependencies), f"nodes outside result closure: {sorted(set(dependencies) - ancestors)}")
    return order, edges


def validate_mermaid(nodes: set[str], edges: set[tuple[str, str]], text: str) -> None:
    blocks = re.findall(r"^\x60{3}mermaid\n(.*?)^\x60{3}\s*$", text, re.M | re.S)
    require(len(blocks) == 1, f"expected one Mermaid graph, found {len(blocks)}")
    chart_nodes = []
    chart_edges = []
    for line in blocks[0].splitlines():
        if match := MERMAID_NODE.fullmatch(line):
            chart_nodes.append(match.group(1))
        elif match := MERMAID_EDGE.fullmatch(line):
            chart_edges.append(match.groups())
        elif line.strip() not in {"", "flowchart TD", "end"}:
            require(bool(MERMAID_SUBGRAPH.fullmatch(line)) or
                    line.lstrip().startswith(("class ", "classDef ")),
                    f"unrecognized Mermaid line: {line.strip()}")
    require(len(chart_nodes) == len(set(chart_nodes)), "duplicate Mermaid node")
    require(len(chart_edges) == len(set(chart_edges)), "duplicate Mermaid edge")
    require(set(chart_nodes) == nodes, f"Mermaid node mismatch: {sorted(set(chart_nodes) ^ nodes)}")
    require(set(chart_edges) == edges, f"Mermaid edge mismatch: {sorted(set(chart_edges) ^ edges)}")


def main() -> int:
    try:
        graph = json.loads((DOCS / "proof-dag.json").read_text(encoding="utf-8"),
                           object_pairs_hook=unique_fields)
        require(isinstance(graph, dict), "graph must be a JSON object")
        paper = manuscript_ids()
        require(len(paper) == 38, "unexpected manuscript item count")
        order, edges = validate_graph(graph, paper)
        combined = "\n\n".join((PROJECT / "paper" / (k + ".md")).read_text(encoding="utf8").strip() for k in "Front A B C D E F G End".split()) + "\n"
        require(combined == (PROJECT / "paper/weak-fivefold.md").read_text(encoding="utf8"), "stale combined manuscript")
        validate_mermaid(set(order), edges, (DOCS / "ROADMAP.md").read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        print(f"Proof DAG check failed: {error}", file=sys.stderr)
        return 1

    print(f"Proof DAG valid: {len(order)} nodes, {len(edges)} edges, "
          f"{len(paper)} manuscript IDs. Mermaid matches JSON.")
    print("Topological order: " + " -> ".join(order))
    return 0


if __name__ == "__main__":
    sys.exit(main())
