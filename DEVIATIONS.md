# How the manuscript and the Lean proof differ

This guide compares the [earlier draft](history/earlier-draft.md), the [current manuscript](paper/weak-fivefold.md) and the Lean sources. The two manuscripts reuse section numbers. A citation to a numbered lemma should identify the edition. The [theorem map](docs/THEOREM_MAP.md) covers the current edition only.

**Review status.** This is an AI-assisted comparison of the texts and declarations. Independent human review of the mathematical interpretation and exposition remains pending. The earlier angular, spacing and group arguments have no separate certification here. Replacing an argument leaves its validity open.

## What stays fixed

[Challenge.lean](Challenge.lean) defines the proposition `Fivefold.WeakFivefold`. It uses the exact covering radius, closed clusters of radius $2R$, ambient isometries matching the centers, and a conclusion at every site. The [expanded type check](docs/ExpandedTarget.lean) spells out the quantifiers. The [statement audit](docs/STATEMENT.md) explains the coordinate definition of a fivefold axis. Equivalence with a separate abstract rotation-group definition remains outside the formalization.

In the paper the least off-axis distance is the unit of length. Lean keeps the positive length $d$ as `M.d`. Divide distances by $d$ and squared distances by $d^2$ to read the estimates below. In Chapters F and G, $h$ denotes the normalized partner distance. Lean declaration names below omit the outer `Fivefold` namespace.

The [model equivalence](WeakFivefold/Model.lean#L104) and [three-case equivalence](WeakFivefold/Reduction.lean#L11) link the geometric arguments to the fixed proposition. [Solution.lean](Solution.lean) applies the final reduction. [Reference.lean](Reference.lean) splits a hypothetical counterexample into the same three cases. They share the geometric library. In v0.3.0 the [primary comparison](comparator.json) checks the submitted theorem against [PalomarChallenge.lean](PalomarChallenge.lean), a separate statement importing only Mathlib. Its single deliberate `sorry` supplies the expected type in the judge environment. The solution never imports it. An [additional comparison](comparator-reference.json) checks the two proof assemblies. The [dependency traversal](docs/Dependencies.lean) loads the module implementations to locate the supporting names. A reader still needs to check that the English claims accurately describe those declarations.

## Five changes of intermediate statement

### A4 · A low ring at a suitable corner

[Earlier A4](history/earlier-draft.md?plain=1#L125) ruled out the two neighbors of a vertex belonging to one off-axis ring at that vertex. Earlier A6 then counted rings. [Current A4](paper/A.md?plain=1#L59) allows the neighbors to share a ring.

In the no-short-edge case, take a maximizing unit pentagon with side $a>1$. At a vertex where the center and both neighbors are off-axis, summing the incident vectors selects a neighbor whose axial coordinate has nonnegative product with that of the center. The unit ring through the center has absolute height at most $0.1$ and radius at least $0.994$. The selected neighbor's ring has radius at most $0.865$. These radii are distances to the axis.

**Use in A6.** [A5 supplies the corner](WeakFivefold/MaxRing.lean#L195). [`Model.maximal_low_corner`](WeakFivefold/RingEnd.lean#L91) combines its existence with the conditional estimate. Its public conclusion retains the two witnesses and bounds. [`Model.low_shell_orbit`](WeakFivefold/RingEnd.lean#L123) places nearby off-axis points on the low ring. The other ring has side below $1.02$. Recentering at a vertex forces its side to be one, and the required diagonal then contradicts the available chords. See [`Model.small_ring_impossible`](WeakFivefold/RingEnd.lean#L238) and [`Model.noShort_unit_side`](WeakFivefold/RingEnd.lean#L288).

### C2 · Covering a supporting line

[Earlier C2](history/earlier-draft.md?plain=1#L382) described doubly infinite sequences with alternating gaps $0<h\le g<1$ and bounded the absolute height by $g/2$. [Current C2](paper/C.md?plain=1#L15) gives strict half-unit covering and a strict half-unit height bound under the two-ray hypothesis. It leaves the gap pattern unclassified.

For each target on the line, [`Model.column_near`](WeakFivefold/Columns.lean#L72) minimizes distance among sites with that supporting line. A short step toward the target bounds the minimum by half the step length. Lean compares both available steps with the minimizing site. [Completeness, separation and intersection](WeakFivefold/Columns.lean#L106-L136) give [reciprocity and the height bound](WeakFivefold/Columns.lean#L137-L153).

**Use in C6 and C10.** [C6](WeakFivefold/Equator.lean#L63) uses a site near a projection. In [C10](paper/C.md?plain=1#L218), reverse height $b<1/2$ excludes an axial side of length greater than one. Covering the projection and using separation give $T_+^2\le k_a+1/4$. The [cycle argument](WeakFivefold/ChartCycle.lean#L429-L435) uses these bounds. No particular alternating gaps are needed.

### F1 · Two nearby images

[Earlier F1](history/earlier-draft.md?plain=1#L878) started with an active dimer, meaning that some two points on its opposite unit rings are less than one apart. Under the old single-ring and signed-height hypotheses it derived reciprocal matching for $0\le t<h/2$ and treated negative $t$ separately. The [finite alternative following earlier F3](history/earlier-draft.md?plain=1#L958) already contained the estimate that the current F1–F3 develop.

[Current F1](paper/F.md?plain=1#L5) is a statement about a set containing $e=(L,0,0)$ with $L>0$, closed under a turn $U$ and an involution $T$ with $c^2+s^2=1$ and $c\ge0$. [`FiniteStar.close_centers`](WeakFivefold/FiniteStar.lean#L141) finds two distinct points with squared distance below $0.69L^2$.

**Use in F2.** For $c\le0.7$ compare $P=UTUe$ with $TP$. For $c\ge0.7$ compare $U^4e$ with $TUe$. The [distance identities](WeakFivefold/FiniteStar.lean#L108-L140) and [strict bounds](WeakFivefold/FiniteStar.lean#L53-L107) cover the shared endpoint. Strict positivity lets F2 apply separation to distinct midpoints.

### F2 · A local obstruction for two dimers

[Earlier F2](history/earlier-draft.md?plain=1#L909) propagated a unique pentagon of neighboring midpoints across each edge of a connected component. [Current F2](paper/F.md?plain=1#L32) excludes two dimers $xy,zw$ when $h^2\le0.618$, $|x-z|=|y-w|=1$ and $|x-w|=|y-z|>1$.

[`Model.no_small_match`](WeakFivefold/Active.lean#L14) constructs the [midpoint coordinates](WeakFivefold/FlagFrame.lean#L14). The paper calls a placement admissible if its four images are sites. Lean's [`FiniteStar.Flag`](WeakFivefold/StarExtension.lean#L77-L108) records the partner relations and the two unit distances explicitly. Reversal exchanges the ordered pairs. Rotation uses a separate visible unit contact at each endpoint. The construction requires no global symmetry of the Delone set.

**Use in F3.** [`FiniteStar.no_small_flag`](WeakFivefold/StarExtension.lean#L109) applies F1 to points sent to midpoints by every such placement. Since $L\le1$, their squared distance is below $0.69$. [`Model.centers_separated`](WeakFivefold/Star.lean#L329) gives at least $1-h^2/2\ge0.691$. The contradiction includes $h^2=0.618$.

### F3 · The partner gap and unit height

[Earlier F3](history/earlier-draft.md?plain=1#L944) excluded active dimers under its stated hypotheses via a discrete group of isometries and Bieberbach theory. [Current F3](paper/F.md?plain=1#L53) assumes a unique short partner at each site. For **any** unit neighbor with absolute axial height at most $b$, it proves

$$
1 \le (h+2b)^2+0.382.
$$

A violation implies $h^2<0.618$. Place the same reference neighbor at the two endpoints. [E3](WeakFivefold/Star.lean#L389) excludes equality in the opposite-endpoint distance bound. [`Model.opposite_near`](WeakFivefold/Active.lean#L78) gives a short match, and [`Model.dimer_active_bound`](WeakFivefold/Active.lean#L111) applies F2. This needs just one match and permits either sign of the height.

**Two uses in G.**

- [G2](WeakFivefold/DimerEnd.lean#L34-L40) sets $b=0$, giving $h^2\ge0.618$. The [equatorial argument](WeakFivefold/DimerEquator.lean#L206) forces $h^2<0.382$.
- In [G3](paper/G.md?plain=1#L45), a missing arrow in the nonaxial case forces $b<0.02$ and $h<0.4$. The selected height $a\le b$ permits F3, but $0.44^2+0.382<1$. Lean [passes the bound](WeakFivefold/DimerEnd.lean#L97-L101) for every $b\ge a$ to [`dimer_chart_obstruction`](WeakFivefold/DimerChart.lean#L88). G4 handles axial sides separately. The resulting [unit-side conclusion](WeakFivefold/DimerEnd.lean#L82) feeds [the dimer exclusion](WeakFivefold/NoDimer.lean#L12).

## Other points to check

- **A2 and B3.** Current A2 keeps the [visibility bound](WeakFivefold/Cover.lean#L150-L170). The earlier three-ring count drops out. B3 uses [directional support from explicit vertices](WeakFivefold/IcoSupport.lean#L219). An icosahedral center need not be a site.
- **D and E.** The dimer case needs [three nearest sites in different pairs](WeakFivefold/Cover.lean#L250) and a separate [visibility argument](WeakFivefold/Cone.lean#L315). E2 gives a [finite population bound](WeakFivefold/Dimer.lean#L433) for the incidence count.
- **C and G.** The forward longitude is strictly below $1/2$ but the reverse longitude may equal $1/2$. Cyclic labels may reverse under a change of frame. Only the positive-height cycle argument is shared. [C6](WeakFivefold/Equator.lean#L178) relies on line covering, while G2 uses F3.

## Independent reader checklist

- [ ] Compare the original conjecture with the [expanded statement](docs/ExpandedTarget.lean), including the radius, boundary, center matching and interpretation of a fivefold axis.
- [ ] Check the units and the hypotheses at each use of A4, C2 and F1–F3. Trace both uses of F3 and both zero-height arguments.
- [ ] Follow each case to the [final assembly](Solution.lean) using the [proof graph](docs/ROADMAP.md). Record the commit, sections checked, remaining questions and any corrections when reporting a review.
