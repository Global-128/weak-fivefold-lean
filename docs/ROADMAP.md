# Proof dependencies

An arrow runs from a mathematical prerequisite to the argument that uses it. The graph follows the revised exposition. The [theorem map](THEOREM_MAP.md) links its nodes to actual declarations. The nodes SETUP, SPLIT and RESULT bookend the 38 numbered assertions.

## Reading paths

1. **No short edge.** A4 gives a conditional corner estimate. A5 supplies the corner. A6 forces unit sides, so B1–B8 give incompatible constraints on five exterior centers.
2. **Short edges on both rays.** C2 covers a supporting line by short steps. C3 controls the rings and C6 rules out height zero. For positive height, C10 supplies an outgoing edge and C4–C5 and C7–C9 exclude the cycle.
3. **A unique short partner.** D2 gives visibility and E4 gives reciprocity. F1–F3 bound the height by a finite midpoint argument. G2 treats height zero separately. The remaining argument uses the positive-height results of C and the unit-side exclusion in B5.

## Directed graph

```mermaid
flowchart TD
    SETUP["Frozen geometric statement"]
    A1["A1 · Common scale"]
    SPLIT["Short-edge trichotomy"]
    A2["A2 · Four nearest sites"]
    A3["A3 · Reverse contact"]
    A4["A4 · Incident vector sum"]
    A5["A5 · A usable corner"]
    A6["A6 · Unit sides"]
    B1["B1 · Contact rule"]
    B2["B2 · Twelve vertices"]
    B3["B3 · Center separation"]
    B4["B4 · Radial steps"]
    B5["B5 · Radial exclusions"]
    B6["B6 · Exterior contacts"]
    B7["B7 · Five centers"]
    B8["B8 · Angular contradiction"]
    C1["C1 · Two rays excluded"]
    C2["C2 · Line covering"]
    C3["C3 · Ring separation"]
    C4["C4 · Edge coordinates"]
    C5["C5 · Outgoing projection"]
    C6["C6 · Two-ray equator"]
    C7["C7 · Incoming projection"]
    C8["C8 · Directed pentagon"]
    C9["C9 · Negative root"]
    C10["C10 · Two-ray separation"]
    D1["D1 · Three nearest dimers"]
    D2["D2 · Visible sides"]
    E1["E1 · Partner heights"]
    E2["E2 · Ball counts"]
    E3["E3 · No shell pairs"]
    E4["E4 · Reciprocity"]
    F1["F1 · Two short words"]
    F2["F2 · Matched dimers"]
    F3["F3 · Height bound"]
    G1["G1 · Dimers excluded"]
    G2["G2 · Positive height"]
    G3["G3 · Nonaxial projection"]
    G4["G4 · Axial exclusion"]
    G5["G5 · Incoming signs"]
    RESULT["Weak fivefold theorem"]
    SETUP --> A1
    A1 --> SPLIT
    A1 --> A2
    SPLIT --> A2
    A1 --> A3
    A2 --> A3
    A1 --> A4
    A2 --> A4
    A1 --> A5
    A2 --> A5
    A3 --> A5
    A1 --> A6
    A2 --> A6
    A4 --> A6
    A5 --> A6
    A1 --> B1
    B1 --> B2
    B2 --> B3
    B2 --> B4
    SPLIT --> B5
    B1 --> B5
    B2 --> B5
    B3 --> B5
    B4 --> B5
    A1 --> B6
    A2 --> B6
    B1 --> B6
    B2 --> B6
    B3 --> B6
    B5 --> B6
    B2 --> B7
    B3 --> B7
    B6 --> B7
    B2 --> B8
    B3 --> B8
    B7 --> B8
    A1 --> C1
    C2 --> C1
    C3 --> C1
    C4 --> C1
    C6 --> C1
    C8 --> C1
    C9 --> C1
    C10 --> C1
    A1 --> C2
    SPLIT --> C2
    A1 --> C3
    C2 --> C3
    A1 --> C4
    C4 --> C5
    A1 --> C6
    C2 --> C6
    C3 --> C6
    C4 --> C7
    C5 --> C8
    C7 --> C8
    C4 --> C9
    C7 --> C9
    C8 --> C9
    C2 --> C10
    C4 --> C10
    C5 --> C10
    A1 --> D1
    SPLIT --> D1
    A1 --> D2
    D1 --> D2
    A1 --> E1
    SPLIT --> E1
    E1 --> E2
    SPLIT --> E2
    E1 --> E3
    E2 --> E3
    D2 --> E4
    E1 --> E4
    E3 --> E4
    SETUP --> F1
    A1 --> F2
    SPLIT --> F2
    F1 --> F2
    A1 --> F3
    E3 --> F3
    F2 --> F3
    A1 --> G1
    B5 --> G1
    C4 --> G1
    C7 --> G1
    C8 --> G1
    C9 --> G1
    G2 --> G1
    G3 --> G1
    G4 --> G1
    G5 --> G1
    A1 --> G2
    D2 --> G2
    E3 --> G2
    E4 --> G2
    F3 --> G2
    C4 --> G3
    C5 --> G3
    D2 --> G3
    F3 --> G3
    G2 --> G3
    E4 --> G4
    G2 --> G4
    G3 --> G4
    C7 --> G5
    E4 --> G5
    G2 --> G5
    SPLIT --> RESULT
    A6 --> RESULT
    B8 --> RESULT
    C1 --> RESULT
    G1 --> RESULT
    classDef focus fill:#e1f5ee,stroke:#156956,color:#193447
    class SETUP,SPLIT,RESULT,A6,B8,C1,G1 focus
```

## Maintenance

The [JSON graph](proof-dag.json) stores the manuscript titles, direct prerequisites, proof roles and Lean names. After a reviewed change run `python3 docs/render_map.py --write`. Run `python3 docs/check_proof_dag.py` and `python3 docs/check_map.py` to check both views. The proof uses finite configurations in F. No external group theorem is a prerequisite.
