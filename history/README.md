# Earlier manuscript and revision record

The [previous PDF](earlier-draft.pdf) and [previous Markdown](earlier-draft.md) are preserved from the earlier archive with SHA-256 `bcaeaee553ddbcff54813d4c35894405bed0201029d599c26748c9cf6875db33`. They document the history of the argument. Use the [current manuscript](../paper/weak-fivefold.pdf) and [current theorem map](../docs/THEOREM_MAP.md) for verification.

The [detailed comparison](../DEVIATIONS.md) traces each replacement to its current Lean statements and the later steps that use it. For changes since the initial GitHub deposit, see the [publication history](../CHANGELOG.md).

The revision keeps the main statement and all 38 numbering slots. Several slots now state different intermediate results.

| ID | Earlier argument | Current proof |
|---|---|---|
| A4 | A separate angular classification | A conditional vector-sum estimate selects a low ring. A5 supplies the corner, and A6 completes the contradiction. |
| C2 | Enumeration of possible successive gaps on the axis | A nearest-site argument proves strict half-unit covering, reciprocity and the height bound. |
| F1 | A full matching of two rings | Two explicit pairs of images under a rotation and an involution have a controlled separation. |
| F2 | Unique extension of midpoint stars throughout a connected component | Reversal and local rotations preserve two ordered pairs. F1 contradicts the separation of their midpoints when the gap is small. |
| F3 | General exclusion of active dimers via discrete isometry groups and Bieberbach theory | One nearest-azimuth match proves the quantitative bound used at zero and positive heights in G. |

The revision also replaces the polyhedral face argument in B with coordinate support bounds, uses compact maximization and covering directions in D, makes the finite population estimate explicit in E, and separates the two equatorial cases in C6 and G2. The statement, all library proofs and their dependency locks are unchanged. The historical arguments have not acquired separate Lean proofs through this editorial revision.
