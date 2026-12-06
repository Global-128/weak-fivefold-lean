# Local fivefold symmetry in three-dimensional Delone sets

**A proof of Dolbilin’s weak fivefold conjecture**

**Global-128** · Project author and maintainer · [Apache-2.0](https://github.com/Global-128/weak-fivefold-lean/blob/v0.3.1/LICENSE)

Public research draft 0.3.1 · 6 December 2026 · Lean 4 and Mathlib

[github.com/Global-128/weak-fivefold-lean](https://github.com/Global-128/weak-fivefold-lean) · [Corrections and questions](https://github.com/Global-128/weak-fivefold-lean/issues)

AI assistants developed the argument, wrote the Lean proof and manuscript, and ran the checks. Independent human review of the mathematics and the formal statement is pending.

## Abstract

Let $X$ be a Delone set in three-dimensional Euclidean space with covering radius $R$. We prove that if its closed $2R$-clusters are pairwise congruent by isometries matching their centers, no cluster admits a fivefold rotation about its center. We select an axis at each site and normalize the shortest off-axis distance to one. All shorter edges are axial. In their absence, pentagonal contact rings force icosahedral centers whose separation contradicts an angular bound. Short edges on both rays lead to a directed pentagon with incompatible projections. For isolated short pairs we obtain a quantitative height bound by composing local rotations and a half-turn at most four times. The same projection argument then forces unit-sided contact rings, which exclude isolated pairs. The proof is formalized in Lean 4 with Mathlib.

## The claim

Write $|p-q|$ for Euclidean distance. A set $X\subset\mathbb R^3$ is **Delone** if there is a number $\delta>0$ such that $|x-y|\ge\delta$ for all distinct $x,y\in X$, and there is a finite $b>0$ such that every point of space lies within distance $b$ of some element of $X$. Put
$$
R=\sup_{p\in\mathbb R^3}\inf_{x\in X}|p-x|,\qquad
C_x=X\cap\overline{B}(x,2R).
$$
A bounded subset of $X$ is finite, by packing disjoint open balls of radius $\delta/2$. Consequently the inner infimum is attained, including when it equals $R$. The outer supremum need not be attained.

**Main theorem.** Suppose that for all $x,y\in X$ there is an isometry $f$ of the ambient Euclidean space with $f(x)=y$ and $f(C_x)=C_y$. Then for every $x\in X$, no rotation through $2\pi/5$ about any line through $x$ preserves $C_x$.

This is Conjecture 3 in [Dolbilin, *Local Groups in Delone Sets*, p. 4](https://arxiv.org/pdf/2011.00558#page=4). Dolbilin restates it as Conjecture 7.1 in §7 of [6]. A rotation by $4\pi/5$ or either inverse generates the same cyclic group. Reflections are allowed in the maps matching clusters. Neither periodicity nor vertex transitivity is assumed. The rotation at a site is required to preserve only its closed cluster.

## Organization of the argument

Suppose one such rotation exists. Pointed congruence transports it to every center. Choose frames by mapping each cluster to the same marked reference cluster. This also matches the selected axes even if a cluster has several. Lemma A1 gives a common positive shortest off-axis distance, which we scale to one. Call a segment between distinct sites **short** if its length is strictly below one. A short edge lies on the selected axis at both endpoints. Its direction therefore determines the axis at each end.

The following alternatives are exhaustive. With no short edges, A6 forces every unit ring to have side length one. Chapter B then rules out the resulting icosahedra. If some site has short neighbors on opposite rays, all sites do, and C1 rules out that arrangement. In the remaining case there is just one short neighbor at each site. Indeed, if two were on the same ray, the nearer of them would have short neighbors in both directions. The short edges thus form disjoint pairs, called dimers. In this case D2 establishes visibility of the sides, E4 gives reciprocity, and F3 bounds the heights of unit neighbors. G2 excludes height zero. G3–G5 then use the positive-height argument of Chapter C, and B5 completes the exclusion.

All inequalities involving decimals use exact rational endpoints. Angles written in degrees abbreviate multiples of $\pi/180$. Symbols for distances and coordinate axes are local to each chapter. The same letters may denote different geometric quantities after a change of coordinates.

# A. The shortest off-axis distance and its pentagonal rings

## Lemma A1. Normalization and elementary ring bounds

Choose a frame at a reference site in which the given rotation is the positive turn through $72^\circ$ about the vertical axis. At each $x\in X$, compose a pointed cluster congruence to the reference site with this frame. The resulting isometry $F_x$ maps $x$ to zero and $C_x$ to a common finite set $K$. Let $L_x$ be the inverse image of the vertical axis. All uses of a change of frame below concern sites in the indicated closed clusters.

The minimum distance from $x$ to a site off $L_x$ exists, is independent of $x$, and is at most $2R$. Indeed, take a unit vector $e$ perpendicular to $L_x$. For every $\varepsilon>0$ the closed $R$-ball about $x+(R+\varepsilon)e$ misses $L_x$ and contains a site. Taking $\varepsilon=1$ first gives a nonempty finite set of off-axis candidates within distance $2R+1$ of $x$. Its minimum is a global minimum, and the bound $2R+\varepsilon$ for every $\varepsilon>0$ puts a minimizer in $C_x$. The common frame now gives the same positive minimum at every site.

Use this minimum as the unit of length. The Lean proofs retain the scale and multiply distances in this chapter by it. Write

$$
k=2\sin36^\circ,\qquad B=\frac1k,\qquad H=\sqrt{1-B^2},\qquad
c=\cos36^\circ,\qquad u=\cos72^\circ .
\tag{A.1}
$$

A ring at $x$ is the orbit of an off-axis site in $C_x$ under the chosen rotation. It is a regular pentagon of side $k$ times its cylindrical radius. A unit ring has distance $1$ from $x$. Every edge shorter than $1$ is axial at both endpoints. Two incident edges of a pentagon are noncollinear, so its side is at least $1$. Thus every cylindrical radius is at least $B$, and every unit ring has absolute axial height at most $H$. The elementary identities

$$
c=\frac{1+\sqrt5}{4},\qquad u=\frac{\sqrt5-1}{4},\qquad
B^2=\frac{5+\sqrt5}{10},\qquad H^2=\frac{5-\sqrt5}{10}
\tag{A.2}
$$

give $1.175<k<1.176$, $c>0.809$, $B>0.85$ and $H<0.527$. Each center has a unit ring, and the largest side of a unit ring is attained in $K$.

## Lemma A2. Visibility of the sides of unit rings

Assume for the rest of this chapter that no two distinct sites are closer than $1$. Then $2R\ge\sqrt{3/2}>k$. In particular, the two neighbors of a vertex of a unit ring lie in the closed cluster at that vertex.

**Proof.** Fix $x\in X$. Its Voronoi cell, consisting of points at least as close to $x$ as to any other site, is closed, nonempty and contained in the closed $R$-ball about $x$. Choose a point $p$ of the cell farthest from $x$. At least four sites are nearest to $p$. Otherwise, alongside $x$ there are at most two tied sites. Choose a unit vector $w$ perpendicular to both differences from $x$ to those sites, with sign chosen so that $w\cdot(p-x)\ge0$. A small displacement of $p$ along $w$ preserves the ties by the squared-distance formula. All strict inequalities persist for sufficiently small displacements, since only finitely many sites are within $|p-x|+1$ of $p$ and the other gaps exceed $1$. The displaced point is strictly farther from $x$, a contradiction.

For four distinct nearest sites $p_i$ with centroid $g$ we have

$$
6\le\sum_{i<j}|p_i-p_j|^2
=4\sum_{i=1}^4|p_i-g|^2
\le4\sum_{i=1}^4|p_i-p|^2\le16R^2 .
$$

The last claim follows since the side of a unit ring is at most $k$. $\square$

## Lemma A3. Reverse unit contacts are off-axis for sides greater than one

Let $y$ be a vertex of a unit ring of side $a>1$ at $x$. Then $x$ is off $L_y$.

**Proof.** We first record two facts about the unit shell at any site $o$. Off-axis unit points in a common closed hemisphere about the chosen axis lie on the same ring. Otherwise choose points of the two rings with azimuths differing by at most $36^\circ$. The dot product of their directions is at least $cB^2>1/2$, contrary to separation.

Now suppose five distinct points on this shell are equidistant from a point $p$ off $L_o$. They lie in a plane normal to $p-o$. At a fixed height this plane cuts the horizontal circle in at most two points, since $p-o$ has a nonzero transverse component. There are at most two off-axis heights by the hemisphere observation. Hence at least one of the five points is a pole, meaning an axial unit point. At most two points are poles, so at least three are off-axis. These require two different off-axis heights, necessarily of opposite strict signs.

Suppose $x\in L_y$. By A2 we can rotate a neighbor of $y$ in the given pentagon about $yx$ at $y$. The triangle with sides $1,1,a$ is nondegenerate, so we obtain five distinct sites at distance $a$ from $y$ and $1$ from $x$. Apply the preceding facts with $o=x$ and $p=y$. For the pole among these five points, the dot product of its unit direction with $y-x$ is $1-a^2/2$. The cylindrical radius of $y$ about $L_x$ is $a/k$, hence

$$
(1-a^2/2)^2=1-a^2/k^2,\qquad a^2=4(1-k^{-2})<1.12.
$$

The two opposite unit-ring heights in the common model also occur at $y$. The ring just rotated there has cylindrical radius at least $B$. Choose a unit ring in its closed hemisphere and take a nearest-azimuth pair from the two rings. Their dot product is at least $cB^2>0.56$. Their different lengths $1,a$ and separation at least $1$ bound the dot product by $a^2/2<0.56$. This contradiction proves the assertion. $\square$

## Lemma A4. The sum of the incident directions selects a low ring

Suppose the largest unit-ring side is $a>1$. At a vertex $y$ of such a ring centered at $x$, assume that $x$ and the two neighbors $z_+,z_-$ of $y$ are all off $L_y$. Then in the frame at $y$ the unit ring through $x$ has absolute height at most $0.1$ and cylindrical radius at least $0.994$. One of the rings through $z_\pm$ has cylindrical radius at most $0.865$.

**Proof.** Write $v=x-y$ and $w_\pm=z_\pm-y$, with subscripts $\perp$ and $3$ denoting the transverse part and axial coordinate. By the two isosceles triangles and the pentagon diagonal,

$$
|v|=1,\quad |w_\pm|=a,\quad v\cdot w_\pm=a^2/2,\quad
|w_+-w_-|^2=(4-k^2)a^2.
\tag{A.3}
$$

Thus $|w_++w_-|=ka$. Maximality gives $k|v_\perp|\le a$. If both products $v_3(w_\pm)_3$ were negative, we would have

$$
a^2<v_\perp\cdot(w_++w_-)_\perp\le |v_\perp|ka\le a^2.
$$

Choose $w$ from the two neighbors with $v_3w_3\ge0$. Put $r=|v_\perp|$, $t=|v_3|$, $s=|w_\perp|$ and $z=|w_3|$. Align the two azimuths to within $36^\circ$ using the rotations at $y$. Because their lengths differ, the rotated sites are distinct. Separation yields

$$
0.809rs+tz\le a^2/2\le0.692,\qquad
r^2+t^2=1,\qquad s^2+z^2=a^2 .
\tag{A.4}
$$

Here $r,s\ge0.85$ and $a\le k$. First $s\le0.692/(0.809\cdot0.85)<1.007$, while $a^2\ge2\cdot0.809\cdot0.85^2$. Subtraction gives $z^2>0.38^2$. Consequently

$$
t\le\frac{0.692-0.809\cdot0.85^2}{0.38}<0.29,\qquad r>0.955.
$$

Using $0.955$ in place of the first factor $0.85$ in the numerator improves the bound to $t<0.1$. Thus $r>0.994$ and $s\le0.692/(0.809\cdot0.994)<0.865$. The argument allows both neighbors to belong to the same ring. $\square$

## Lemma A5. A vertex with two off-axis neighbors

If the largest unit-ring side $a$ exceeds $1$, some vertex of a maximizing pentagon satisfies the hypotheses of A4.

**Proof.** Suppose the edge $yz$ is axial at $y$. Rotate $x$ at $y$ around $yz$. The five resulting points are all at unit distance from $y$ and $z$, since $a<2$. Their height at $y$ toward $z$ is $a/2$, so $a\le2H<1.054$. At every center, maximality now bounds the transverse radius of every unit point by $1.054/k<0.9$. Each such point has absolute height greater than $0.42$.

If $y$ were off $L_z$, the five-point observation in A3 would give an axial point $p$ among the five at $z$. Let $q$ be two steps from $p$ on the orbit about $yz$. Their unit vectors from $z$ have dot product

$$
(p-z)\cdot(q-z)=(a/2)^2-\bigl(1-(a/2)^2\bigr)c.
$$

Its absolute value is less than $0.42$, since $1/4<(a/2)^2\le H^2<0.28$ and $0.80<c<0.82$. As $p$ is axial, this contradicts the height bound on $q$. Axial incidence is therefore mutual.

The incident edges at any vertex are noncollinear. Thus the mutually axial edges are disjoint and cannot cover the five vertices. At an uncovered vertex both neighbors are off-axis, and A3 puts the center off-axis there too. $\square$

## Proposition A6. Every unit ring has side one in the absence of short edges

**Proof.** If a side exceeds $1$, apply A5 and A4. In the common cluster we have a unit ring with height of absolute value at most $0.1$ and transverse radius at least $0.994$. Every off-axis point of distance at most $1.02$ from the center lies on this ring. Otherwise, rotating a ring point to within $36^\circ$ of its azimuth gives two distinct sites whose dot product is at least

$$
0.809\cdot0.994\cdot0.85-0.1\cdot1.02>1.02^2/2,
$$

contrary to separation. This conclusion holds in the selected frame at every site.

A4 also produces a ring of side $b$ with $1\le b\le0.865k<1.02$. Recenter at one vertex of this ring. Its two neighbors are visible by A2, and at least one is off-axis. The preceding paragraph puts that neighbor on the low unit ring, so $b=1$. The two neighbors must therefore have squared distance $4-k^2$ from one another. If one is axial, their dot product has absolute value at most $0.1$, giving squared distance at most $2.2<4-k^2$. If both are off-axis, they lie on the low ring. Its side lies between $0.994k>1$ and $k$, so its squared side is less than $4-k^2$ and its squared diagonal exceeds $4-k^2$. Neither chord realizes the required distance. This contradiction and the lower bound in A1 finish the proof. $\square$

# B. Unit-sided rings and icosahedral centers

Use the scale and axes of A1. Throughout this chapter suppose every unit ring has side $1$. We shall exclude two cases under this hypothesis. In the first case there are no short edges. In the second each site has exactly one short neighbor. These pairs have a common length $b\in(0,1)$ because the short neighbors are visible in every marked cluster.

## Lemma B1. Unit contacts and pentagon continuation

In the unit shell at any site, two points are at distance $1$ from each other precisely when they are consecutive vertices of a common ring. For three distinct shell points $a,b',e$ in this order with $|a-b'|=|b'-e|=1$, the next site of that ring is

$$
N(a,b',e)=a+\varphi(e-b'),\qquad \varphi=1+2u=\frac{1+\sqrt5}{2}.
$$

**Proof.** The cylindrical radius of any unit ring is $B$ and its height is $\pm H$, where $H>1/2$. Every axial shell point has absolute height $1$. If one of two shell points at mutual distance $1$ were axial, the other would have absolute height $1/2$ by the perpendicular bisector equation. Thus both are off-axis. Opposite heights differ by $2H>1$, so their heights agree. On their common circle the chord $1=kB$ gives exactly the two rotations by $\pm72^\circ$. This proves the contact criterion, including its converse. For the continuation formula, the next vertex minus $a$ is a diagonal parallel to $e-b'$ in the same direction, of length $\varphi$ times that side. Equivalently, substitute the three consecutive powers of the rotation in the displayed expression. The formula commutes with every Euclidean isometry. $\square$

## Lemma B2. Twelve sites and an intrinsic incident center

Call $O$ an **incident center** at $x$ if $x$ and three consecutive shell points as in B1 are equidistant from $O$. Each unit ring determines such a center. It produces twelve sites of $X$ forming a unit-edge icosahedral configuration, all incident to that center. In every chosen frame at $x$, each incident center lies on $L_x$ at distance $r_0$ from $x$. Write

$$
r_0=\sqrt{\frac{5+\sqrt5}{8}},\qquad
i_0=\frac{\sqrt3(3+\sqrt5)}{12},\qquad
r_0^2-i_0^2=\frac13,\qquad 2r_0H=1 .
\tag{B.1}
$$

**Proof.** Set $x=0$ and orient the vertical axis toward the given ring. Write $v_j$ for its successive vertices, of height $H$, with subscripts modulo five. The perpendicular bisectors for any three successive vertices give the equations $2O\cdot v_j=1$ on that triple. Subtracting the equations makes the horizontal component of $O$ vanish, because the three vertices are noncollinear. Hence $O=r_0e_3$. This determines the center from the three contacts in any frame. Conversely the contact criterion in B1 places every defining triple on such a ring.

Put $P=2O$ and $w_j=P-v_{j+3}$. At $v_j$ the shell contains the path $v_{j-1},0,v_{j+1}$. Apply the continuation rule twice, using the second path at $w_j$. The two identities are

$$
N(v_{j-1},0,v_{j+1})=w_j,\qquad
N(v_j,v_{j+1},w_{j+1})=P .
$$

For the first equality, the horizontal parts satisfy $v_{j-1,\perp}+\varphi v_{j+1,\perp}=-v_{j+3,\perp}$ by the $72^\circ$ step, while $(2+\varphi)H=2r_0$. Hence $w_j$ is a site at unit distance from $v_j,v_{j+1}$. Consecutive $w_j$ are at distance $1$ by central reflection, so the second path is valid. The second identity follows by substitution using $\varphi^2=\varphi+1$ and the same horizontal rotation formula. In each application the three contacts lie in the unit shell of the current site, even when the new site is outside the original cluster.

The twelve points $0,v_j,w_j,P$ have four distinct levels and lie at radius $r_0$ about $O$. Relative to $O$, their levels are $-r_0,-r_0/\sqrt5,r_0/\sqrt5,r_0$. The horizontal pentagons have radius $B=2r_0/\sqrt5$ and differ in phase by $36^\circ$. The paths at the lower pole and each lower vertex exhibit incidence with $O$, and their central reflections do the same for the upper six points. In particular, each site has at least one incident center. Two different centers incident to the same site must be opposite along its axis, at distance $2r_0$ from one another. $\square$

## Lemma B3. Directional support and center separation

For each configuration of B2 with center $O$ and every unit vector $w$ there is a vertex $v$ with $(v-O)\cdot w\ge i_0$. In particular, if $t=|p-O|$ then

$$
\min_v|p-v|^2\le r_0^2+t(t-2i_0)=(t-i_0)^2+\frac13.
\tag{B.2}
$$

**Proof.** Let $s$ be the maximum of $(v-O)\cdot w$ over the twelve vertices. Set $J=1/\sqrt5$, $T=1-2J$, $r=B|w_\perp|$ and $z=Jr_0w_3$. The pole projections give $|z|\le Js$. For a horizontal projection $a=v_{j,\perp}\cdot w_\perp$ of a lower vertex, the vertex and its opposite give $|a-z|\le s$. Choosing a nearest azimuth on each of the two pentagons shows $cr+|z|\le s$. We prove $r^2+4z^2\le12Ts^2$.

When $Ts\le|z|\le Js$, the expression $(s-|z|)^2/c^2+4|z|^2$ bounds $r^2+4z^2$ from above. It is convex in $|z|$, and at both endpoints it equals $12Ts^2$ by (A.2).

Suppose $|z|\le Ts$. Choose a lower vertex giving $a\ge cr$ and write $U=s+z$, $V=s-z$. Then $a\le U$. The lower vertices two steps in either direction have horizontal projections $-ca\pm\sqrt{1-c^2}\sqrt{r^2-a^2}$, up to their order. Using the opposite vertices gives

$$
ca+\sqrt{1-c^2}\sqrt{r^2-a^2}\le V.
$$

Thus $(1-c^2)r^2\le U^2+V^2-2cUV$. Indeed, if $a\le cV$ then $r\le V$, and the difference between the right side and $(1-c^2)V^2$ is $(U-cV)^2$. Otherwise squaring the preceding bound gives the same inequality with $a$ in place of $U$, and $(a-cV)^2\le(U-cV)^2$. It follows that

$$
(1-c^2)(r^2+4z^2)\le 2(1-c)s^2+5z^2
\le 12T(1-c^2)s^2,
$$

using $2(1+c)+4(1-c^2)=5$ and $2(1-c)+5T^2=12T(1-c^2)$. Since $r^2+4z^2=B^2=12Ti_0^2$ and $s\ge0$, we get $s\ge i_0$. Taking $w=(p-O)/t$ proves (B.2) for $t>0$. For $t=0$ it is an equality.

If all distances from $p$ to these vertices are at least $d\ge1$, then

$$
t\ge F(d),\qquad F(d)=i_0+\sqrt{d^2-\frac13}.
\tag{B.3}
$$

The other square-root branch is negative because $d>r_0$. If all distances between sites incident to two centers are at least $d$, apply (B.3) to each vertex of the first configuration relative to the second, and then to the second center relative to the first. The center distance is at least

$$
M(d)=F(F(d))>d+1.217\qquad(d\ge1).
\tag{B.4}
$$

Indeed, $F(d)-d=i_0-(1/3)/(d+\sqrt{d^2-1/3})$ is positive and increasing. Thus the excess $M(d)-d$ is minimized at $1$. Use $i_0>0.7557$, $\sqrt{2/3}>0.8164$ and $1.5721^2-1/3>1.4613^2$ to obtain $M(1)>0.7557+1.4613=2.217$. $\square$

## Lemma B4. Reciprocal radial steps force two close centers

Suppose there is a fixed $s>0$ such that for every site $x$ incident to a center $O$, one can step from $O$ a distance $s$ toward $x$ to another center $A$, and some site $y$ incident to $A$ gives the reciprocal direction toward $O$. Then two distinct centers are at distance less than $0.57s$.

**Proof.** Fix such a step $OA$. At $A$, choose a unit neighbor of $y$ in the incident configuration and step in its radial direction to a center $D$. At $O$, take the five unit neighbors of $x$ in its incident ring. Their radial steps yield a pentagon of centers about $OA$. Choose one of these centers $C$ with azimuth within $36^\circ$ of $D$.

The directions from a center to adjacent vertices have dot product $1-1/(2r_0^2)$ after normalization, by the unit chord. This number lies in $[0.4469,0.4476]$ by (B.1). Thus $C$ advances by this fraction of $s$ along $OA$, and $D$ advances by the same fraction along $AO$. Their axial levels differ by a positive amount at most $0.1062s$. Both transverse radii lie between $0.894s$ and $0.895s$ by squaring. Hence

$$
0<\frac{|C-D|^2}{s^2}\le
0.1062^2+2(0.895)^2-2(0.809)(0.894)^2<0.57^2.
\tag{B.5}
$$

Only the radial steps at the exhibited incidences are used. $\square$

## Lemma B5. Uniqueness, radial exclusion and the short-pair contradiction

**Two incident centers.** In the absence of short edges, each site has a unique incident center. Otherwise the two distinct choices in one marked cluster transport to every site by B2. They give reciprocal steps of length $2r_0$ through each site. The two centers supplied by B4 are closer than $2r_0$, so they share no incident site. All their cross distances between sites are at least $1$. By B3 these centers are more than $2.217$ apart, contradicting (B.5).

**Reciprocal outward contacts.** Suppose distances between sites incident to different centers are at least $d\ge1$. For every incidence $(x,O)$ suppose there is an incidence $(y,A)$ with $|x-y|=d$ such that $y$ lies outward along the ray from $O$ through $x$ and $x$ lies outward from $A$ through $y$. The four points then occur in the order $O,x,y,A$ and give reciprocal steps of length $2r_0+d$. By B4 two distinct centers have distance less than $0.57(2r_0+d)<d+1.217$, contradicting (B.4).

**Short pairs.** Now suppose every site $x$ has exactly one short neighbor $y$, of distance $b$. At $x$ the partner lies on the chosen axis. Every unit ring lies on the opposite side from $y$, since otherwise each ring vertex would have squared distance $1+b^2-2bH<1$ from $y$. Thus B2 gives a unique incident center at $x$, and the partner lies outward. The same holds at $y$. The resulting steps have length $s=2r_0+b$. The centers produced by B4 are distinct and closer than $s$. They cannot share an incident site by uniqueness. No short pair can join their incident sites, since each short pair gives center distance exactly $s$. By B3 their separation exceeds $2.217$, whereas $0.57s<1.71$. This proves the impossibility of the short-pair case under the unit-side hypothesis. $\square$

## Lemma B6. Nearest exterior contacts

In the absence of short edges let $O_x$ denote the unique center incident to $x$. Call $y$ exterior to $x$ when $O_y\ne O_x$. Every site has the same least exterior distance $d$, attained in its closed cluster. There is an off-axis exterior contact at distance $d$, and every such off-axis contact generates a ring of side at least $d$. Moreover $1<d\le\varphi$.

**Proof.** First, $O_y\ne O_x$ is equivalent to $|y-O_x|>r_0$. Indeed when the centers differ, $y$ is distinct from every vertex constructed at $O_x$ and is at distance at least $1$ from each. Apply (B.3) to get $|y-O_x|\ge F(1)>r_0$. The converse follows from the incidence radius.

Let $e=(x-O_x)/r_0$ be the outward unit vector. Some site $y\ne x$ lies within $R$ of $x+Re$. Otherwise $x+Re$ would maximize distance to $x$ on its Voronoi cell with $x$ as its only nearest site, contrary to the perturbation in A2. Hence $|y-x|\le2R$ and $|y-x|^2\le 2R(y-x)\cdot e$. Thus $(y-x)\cdot e>0$, giving $|y-O_x|>r_0$. In the common frame $O_x$ has fixed coordinates by uniqueness and B2. Minimizing distance over the exterior points in the finite cluster therefore gives a common global minimum $1\le d\le2R$. The same criterion shows that the nearest exterior points are invariant under rotation about $L_x$.

An axial nearest contact must be outward. An inward one would be at squared distance $1+d^2-2dH<d^2$ from each unit-ring vertex, contrary to the exterior minimum. There is consequently at most one axial contact at distance $d$. If all nearest contacts were axial, they would be outward at both ends and the second part of B5 would apply. Thus an off-axis contact exists. If $d=1$, this contact lies in a unit ring and shares the center $O_x$ by B2. Hence $d>1$.

**Two contacts with a common exterior center.** Suppose $y,z$ are distinct nearest exterior sites at $x$ with $O_y=O_z=D$. Write $m=(y+z)/2$, $t=|x-D|$, $\ell=|y-z|$ and $q=|m-D|$. The midpoint identities and (B.2) give

$$
q^2=r_0^2-\ell^2/4,\qquad
(t-q)^2\le |x-m|^2=d^2-\ell^2/4,\qquad
d^2\le r_0^2+t^2-2i_0t.
$$

Since $t>r_0$, cancellation gives $q\ge i_0$ and $\ell^2\le4/3$. In fact $\ell=1$. To see this, $z$ is visible at $y$ by A2 since $\ell\le\sqrt{4/3}<k$. It cannot be axial there, since on the sphere about $D$ the other axial point is at distance $2r_0>\ell$. In coordinates at $y$ directed toward $D$, its axial coordinate is $\ell^2/(2r_0)$ by equality of the radii. By A1 its transverse radius is at least $B$. If $\ell>1$, a nearest-azimuth vertex $v$ of the unit ring at $y$ is distinct from $z$ and satisfies

$$
\frac{\ell^2}{2}\ge(v-y)\cdot(z-y)
\ge cB^2+\frac{H\ell^2}{2r_0}
\ge cB^2+H^2>\frac23.
\tag{B.6}
$$

The first inequality uses $|v-z|\ge1$. This contradicts the bound on $\ell$.

**An off-axis orbit.** Take the five rotated nearest contacts. If their side were less than $d$, consecutive vertices would share their incident center, and hence all five would share it. By the preceding argument both a side and a diagonal would equal $1$, which is impossible. Thus the side is at least $d$ and every two orbit points are at distance at least $d>1$. They have distinct centers. If an axial nearest contact exists, its distance to every orbit point is the same. A distance less than $d$ would again force a common center, so this contact has a sixth distinct exterior center.

A nearest off-axis point has transverse radius at least $Bd$ and absolute axial coordinate at most $Hd$ by the side bound. Its distance to each of the five local unit-ring vertices is at least $d$. Taking the local vertex of nearest azimuth and bounding the dot product above and below yields

$$
\frac12\ge d(cB^2-H^2)=du,\qquad 1<d\le\frac1{2u}=\varphi.
\tag{B.7}
$$

This also gives an upper bound for the distance from a nearest off-axis point $y$ to $O_x$. Indeed $2r_0H=1$, so

$$
|y-O_x|^2\le d^2+r_0^2+2r_0Hd=d^2+d+r_0^2.
\tag{B.8}
$$

The direction of incidence matters when we use this estimate at the other end. $\square$

## Lemma B7. Selection of five exterior centers

There is a site $x$ with five nearest exterior contacts $y_j$ having distinct incident centers $D_j=O_{y_j}$ and with $x$ off $L_{y_j}$ for every $j$. Thus with $W=\sqrt{d^2+d+r_0^2}$ we have $|D_j-x|\le W$. The six centers $O_x,D_0,\ldots,D_4$ have pairwise separation at least $M(d)$.

**Proof.** If the common frame has no axial nearest contact, any orbit from B6 works. Otherwise every site has one such contact. Direct an arrow from each site to its unique axial nearest exterior neighbor. We show that some site receives at most one arrow.

By compactness a closed ball of radius $2$ is covered by a fixed finite number $C$ of open unit balls. Translation and scaling give the same bound for radii $2T,T$ for every $T>0$. Put $n=C+1$ and $T=nd$. Among closed balls of radius $T$ take one with the greatest number $m$ of sites. Such a maximum exists since uniform separation bounds the count independently of the center, and $m>0$. If every site received at least two arrows, a ball with $k'$ sites would have at least $2k'$ sites in the concentric ball of radius larger by $d$. The two sources for different targets are disjoint because a site emits just one arrow. In each of $n$ enlargements the count therefore grows by at least $m$. At radius $2T$ the count exceeds $Cm$, contrary to the cover and maximality.

At a site $x$ receiving at most one arrow, take an off-axis nearest orbit and the axial nearest neighbor. By B6 these six sites have different exterior centers. At most one has $x$ on its chosen axis, since that would give an incoming arrow. Retain five of the others. Apply (B.8) at each retained $y_j$ with $x$ as its nearest off-axis contact. All sites incident to different centers are at distance at least $d$, so (B.3) applied twice supplies the advertised separation. $\square$

## Proposition B8. The five exterior centers violate the separation bound

**Proof.** Write $M=M(d)$ and $O_x=x-r_0e$. For $P=D_j-x$ the lower bound $|D_j-O_x|\ge M>r_0$ implies $P\ne0$. In fact

$$
2r_0(P\cdot e)\ge M^2-W^2-r_0^2>\frac{2r_0W}{3}.
\tag{B.9}
$$

Indeed $r_0^2<0.905$, $r_0<0.952$, and $W<d+0.705$ by squaring for $d\ge1$. Hence (B.4) gives

$$
\begin{aligned}
M^2-W^2-r_0^2&>(d+1.217)^2-(d+0.705)^2-0.905\\
&=1.024d+0.079064>\tfrac23(0.952)(d+0.705).
\end{aligned}
$$

Thus every unit direction $P/|P|$ has axial component greater than $1/3$. Among the five vectors, two have azimuthal separation at most $72^\circ$ about $e$, with arbitrary azimuth for an axial vector. Indeed if every pair were farther apart, subtracting the smallest azimuth would put all five in $[0,288^\circ)$ by the wraparound bound. Two must occupy the same one of four intervals of width $72^\circ$.

Let the chosen unit directions have axial components $a,b'$ and nonnegative transverse lengths $p,q$. Then $p\ge\sqrt2(1-a)$ by $(1-a)(3a-1)\ge0$, and likewise for $q$. Their dot product is at least

$$
ab'+upq\ge ab'+2u(1-a)(1-b')\ge u.
$$

The last expression before the bound is affine in each variable separately. At the corners of $[1/3,1]^2$ its values are $1$, $1/3$, $1/3$ and $(1+8u)/9$, all at least $u$. For the actual lengths $l,m\in[0,W]$, the squared distance is therefore bounded by $l^2+m^2-2ulm$. Using $l^2\le Wl$, $m^2\le Wm$ and $(W-l)(W-m)\ge0$ bounds this by $2(1-u)W^2=k^2W^2$, since $2u<1$.

Finally $kW<1.176(d+0.705)<d+1.217<M$ because $d\le\varphi<1.619$. This contradicts B7. With A6 this excludes the entire case without short edges. The short-pair case under the unit-side hypothesis was already excluded in B5. $\square$

# C. Short edges in both axial directions

## Theorem C1. Exclusion of two-sided short edges

Use the marked axes $L_x$ and the length scale of Lemma A1. No site can have a short neighbor on each of the two open rays of its axis.

Write $E_x$ for the off-axis unit neighbors of $x$. This nonempty finite set is a union of five-point orbits, the unit rings. For a unit normal $n_x$ to the ring planes, the height of $y\in E_x$ is $n_x\cdot(y-x)$. The absolute height is independent of the orientation of $n_x$. The frames identifying the marked clusters carry all the rings and their absolute heights to the common model. We use
$$
u=\cos72^\circ=\frac{\sqrt5-1}{4},\qquad
B=\frac1{2\sin36^\circ},\qquad H=\sqrt{1-B^2}.
$$

Suppose there are short neighbors on both rays at one site. This property holds at every site by marked congruence. We first analyze the axial lines and the unit rings. Lemmas C4, C5 and C7–C9 give a positive-height argument that will also apply in Chapter G. Lemma C6 treats height zero using the two-ray hypothesis.

## Lemma C2. Covering by sites on a supporting line

Every point of $L_x$ lies at distance strictly less than $1/2$ from a site with that same axis. Every site on $L_x$ has axis $L_x$. Distinct supporting lines are disjoint, and sites on different lines are at least one unit apart. If $y\in E_x$, then $x\in E_y$ and the absolute height of $y$ at $x$ is strictly less than $1/2$.

**Proof.** A short edge determines the supporting line at both of its endpoints by Lemma A1. Thus a short step from any site with axis $L_x$ ends at another such site. Given $t\in L_x$, choose a nearest site $p$ among those with axis $L_x$. The closed ball of radius $|x-t|$ about $t$ contains $x$ and only finitely many sites, so the minimum exists. If $p\ne t$, choose a short step of length $s$ from $p$ toward $t$. The site reached by this step is at least as far from $t$ as $p$ is. Hence
$$
|p-t|^2\le (|p-t|-s)^2,\qquad |p-t|\le s/2<1/2.
$$
The bound also holds for $p=t$. Applying it at any site on the line shows that this site has the same axis, since it either equals the selected site or is a short step away.

If two supporting lines meet, choose a site on each within distance $1/2$ of the intersection. They coincide or form a short edge, so the lines coincide. This also proves separation of sites on distinct lines and reciprocity of off-axis unit neighbors.

For $y\in E_x$, let $a$ be its absolute height at $x$. Choose any short step of length $p$ from $x$ toward the projection of $y$ on $L_x$, using either direction if $a=0$. Since the new site is on a different line from $y$, we obtain
$$
1\le 1+p^2-2pa,\qquad a\le p/2<1/2.
\tag{C.1}
$$

## Lemma C3. The number and separation of unit rings

There are one or two unit rings at each center. Each point of $E_x$ is at distance at least one from every other site on the unit sphere about $x$. In the two-ring case the heights have opposite signs, both absolute heights exceed $0.32$, and every short edge has length greater than $0.64$.

**Proof.** Call two distinct sites on the unit sphere linked if their distance is less than one. A site $p$ on this sphere has at most one link, since its linked neighbors lie on $L_p$ and the sphere has at most two intersections with that line, including $p$. For a link $pq$ of length $\ell$, the perpendicular bisector plane contains $x$. Hence the absolute height of $x$ at $p$ is $\ell/2$. In particular $x$ is off $L_p$, so this height occurs in the common list of unit-ring heights.

First we bound the number of rings. If a ring has absolute height at most $0.32$, fix a vertex $p$ of it. Every other ring has a vertex with azimuth within $36^\circ$ of that of $p$. The inner product of the corresponding unit vectors is at least
$$
0.947\cdot0.866\cdot0.809-0.32/2>1/2,
$$
by (C.1) and $\cos36^\circ>0.809$. Each other ring therefore gives a link at $p$, allowing at most one other ring.

If all absolute heights exceed $0.32$, the radii lie in $[0.866,0.948]$. Two distinct rings in the same hemisphere have a pair of vertices with azimuths within $36^\circ$, height difference at most $0.18$ and radial difference at most $0.082$. Their squared distance is at most
$$
0.18^2+0.082^2+2(0.948)^2(1-0.809)<0.64^2.
$$
This link produces an absolute height below $0.32$ upon recentering, a contradiction. Thus each hemisphere contains at most one ring.

Now suppose $p\in E_x$ has a link to some $q$ on the unit sphere. If $q$ were axial, rotation about $L_x$ would give it five links. Nor can $q$ belong to the orbit of $p$. A power of the rotation taking $p$ to $q$ would have to take $q$ back to $p$ by uniqueness of the link, which is impossible for order five. The two rings through $p,q$ thus exhaust $E_x$. Rotating the link matches every vertex to another at the same distance $\ell$. Marked congruence transports this matching to every center. For each $y\in E_x$, the point $x\in E_y$ has such a link on the unit sphere about $y$. The bisector argument now gives absolute height $\ell/2$ for $y$ at $x$.

If $p,q$ have equal signed heights, their supporting line and its image under a $72^\circ$ rotation about $L_x$ are nonparallel lines in the same horizontal plane. They intersect, contradicting Lemma C2. If the heights have opposite signs, the vertical separation is $\ell$, so the link is parallel to $L_x$. Let $p'$ be the next vertex after $p$ on its ring. The lines $L_p,L_{p'}$ are both parallel to $L_x$. Put $r=\operatorname{dist}(p,L_x)$ and $\kappa=2\sin36^\circ$. Relative to the axis $L_p$, the point $p'$ is at height zero and radius $\kappa r$. The orbit of $x$ at $p$ has radius $r$ and consists of sites since $|p-x|=1\le 2R$. Choose a vertex $w$ of that orbit within $36^\circ$ of the azimuth of $p'$. Then
$$
|w-p'|^2\le 1+\kappa^2r^2-2\kappa r^2\cos36^\circ<1.
$$
Here $1<\kappa<2\cos36^\circ$. The radii $r$ and $\kappa r$ differ, so $w$ is off $L_{p'}$. This contradicts axiality of short edges.

With links excluded, the low-height argument above forces both absolute heights to exceed $0.32$ whenever two rings occur. The same-hemisphere estimate then forces opposite signs. For any short edge, choose at one endpoint the ring on the side of the other endpoint. Applying (C.1) with that edge as the step gives the asserted strict lower bound on its length.

## Lemma C4. Coordinates at a unit edge

For the common positive-height argument, assume off-axis unit contacts are reciprocal and short edges lie on the axes at both endpoints. Choose a unit ring of least absolute height $a$ at $x$, with $0<a<H$. Label its sites $y_i$ by successive rotations, with indices modulo five. For $y=y_i$ let $b$ be the absolute height of $x$ at $y$. The common list of heights gives $a\le b\le H$. The upper endpoint $b=H$ is allowed.

For $0<t\le H$ put
$$
\begin{aligned}
r_t&=\sqrt{1-t^2},& U_t&=u+(1-u)t^2,\\
P_t&=\sqrt{1-U_t^2},& k_t&=1-2U_t,\\
\cos\theta_t&=t\sqrt{\frac{1-u}{1+U_t}},&0&<\theta_t\le\pi/2.
\end{aligned}
$$
The squared side length at absolute height $t$ is $2-2U_t=1+k_t$. Since $U_H=1/2$, we have $k_a>0$ and $k_b\ge0$. The quantity $\cos^2\theta_t=(U_t-u)/(1+U_t)$ increases with $t$ and is at most $0.14\le\cos^2(3\pi/8)$. Thus
$$
3\pi/8\le\theta_b\le\theta_a\le\pi/2.
\tag{C.2}
$$

Orient the two axes by $n_x\cdot(y-x)=a$ and $n_y\cdot(x-y)=b$. With origin $x$, take $y-x$ as longitudinal unit vector and the normalized transverse projection of $n_x$ as azimuth zero. Choose the sign of the second transverse coordinate so that the projection of $n_y$ has azimuth $\psi\in[0,\pi]$. Then the two neighbors of $y$ on its ring at $x$ and the two neighbors of $x$ on its ring at $y$ admit the labels

| Point | Longitudinal coordinate | Transverse radius | Azimuth |
|---|---:|---:|---:|
| $z_\pm$ | $U_a$ | $P_a$ | $\pm\theta_a$ |
| $w_\pm$ | $1-U_b$ | $P_b$ | $\psi\pm\theta_b$ |

The first row consists of $y_{i+1},y_{i-1}$ in an order that may depend on $i$. We keep track of which one is $z_+$ at each vertex. The projections at $y$ satisfy
$$
T_\pm=n_y\cdot(z_\pm-y)
=b(1-U_a)+r_bP_a\cos(\psi\mp\theta_a),
\tag{C.3}
$$
$$
0\le\frac{T_++T_-}{2}
=(1-U_a)\left(b+a\frac{r_b}{r_a}\cos\psi\right)
\le b(1+k_a).
\tag{C.4}
$$

**Proof.** The longitudinal coordinate of $z_\pm$ is the inner product of two neighboring unit vectors on the first ring, namely $a^2+(1-a^2)u=U_a$. The height equation $a=aU_a+r_aP_a\cos\theta_a$ fixes the first transverse coordinate. The two distinct neighbors must realize both possible signs of the second coordinate. At $y$ the longitudinal direction back toward $x$ is reversed. Applying the same calculation with $b$ and measuring azimuth relative to the projection of $n_y$ gives the second row. The rows are disjoint because $U_a<1/2\le 1-U_b$. The longitudinal component of $n_y$ is $-b$, giving (C.3). Average the two projections and use $a r_b/r_a\le b$ to obtain (C.4).

For each $z\in\{z_+,z_-\}$ choose a point $w\in\{w_+,w_-\}$ minimizing $|w-z|$. Draw the arrow $y\to z$ exactly when this minimum is below one. We call the chosen $w$ a witness for that arrow. Ties can be resolved either way.

## Lemma C5. Projection and direction of an outgoing edge

If the arrow from $y$ to $z_+$ is absent, then
$$
T_+\ge b(1-U_a)+r_bP_a\sin\delta\ge 0.849P_a+0.24b,
\qquad
\cos\delta=\frac{(1-U_a)(1-U_b)}{P_aP_b}.
\tag{C.5}
$$
If exactly one arrow leaves $y$, it points to $z_+$ and $T_+>T_-$.

**Proof.** For azimuth difference $\Delta$, a squared distance between the rows is
$$
(1-U_a-U_b)^2+P_a^2+P_b^2-2P_aP_b\cos\Delta.
$$
This equals one at the angle $\delta\in[0,\pi]$ in (C.5). Since $U_a,U_b\ge0.309$, the product defining $\cos\delta$ lies in $[0,0.528]$. Thus $\pi/4<\delta\le\pi/2$ and $\sin\delta\ge0.849$.

If the arrow to $z_+$ is absent, both distances from $z_+$ to the second row are at least one. Writing $\theta=\theta_a$ and $\beta=\theta_b$, we have
$$
|\psi-\theta+\beta|\ge\delta,\qquad
|\psi-\theta-\beta|\ge\delta,
$$
since a smaller absolute argument would have cosine greater than $\cos\delta$. The first expression inside the absolute value is at least $-\pi/8$ and the second is at most $\pi/4$ by (C.2). Hence $\delta-\beta\le\psi-\theta\le\beta-\delta$. This gives $\cos(\psi-\theta)\ge\sin\delta$. For the numerical bound use $1-r_b=b^2/(1+r_b)\le0.285b$, since $b\le H<0.526$ and $r_b\ge B>0.85$. Now apply $P_a\le1$, $1-U_a>1/2$ and $1/2-0.849\cdot0.285>0.24$.

Finally for $\alpha=\theta_a-\theta_b$ or $\theta_a+\theta_b$,
$$
\cos(\psi-\alpha)-\cos(\psi+\alpha)=2\sin\psi\sin\alpha\ge0.
$$
The two distances at $z_+$ are therefore at most the respective reflected distances at $z_-$. If $\sin\psi=0$ both comparisons are equalities. A unique outgoing arrow requires $\sin\psi>0$ and must point to $z_+$. Equation (C.3) gives $T_+-T_-=2r_bP_a\sin\psi\sin\theta_a>0$.

## Lemma C6. The equatorial case on two-sided lines

Under the two-ray hypothesis no unit ring has height zero.

**Proof.** If one such ring exists, Lemma C3 and marked congruence give a single equatorial unit ring at every site. Take adjacent vertices $y,z$ on the ring at $x$. Set $\kappa=2\sin36^\circ$, so $1<\kappa<1.176$ and $|y-z|=\kappa$. By Lemma C2, $x$ lies on the equatorial unit rings at both $y$ and $z$.

The point $z$ is off $L_y$, since otherwise $|x-z|^2=1+\kappa^2$. A site on $L_y$ within $1/2$ of the projection of $z$ is separated from $z$ by at least one. Thus the transverse radius of $z$ at $y$ is at least $0.866$. Rotate $x$ about $L_y$ by a multiple of $72^\circ$ to a site $w$ within $36^\circ$ of the azimuth of $z$. Then
$$
|w-z|^2\le 1+\kappa^2-2(0.809)(0.866)<1.
$$
As $|w-y|=1\ne\kappa$, this is a short edge. We have $w\in L_z$ and $x-z$ perpendicular to $L_z$, so $|w-x|^2=1+|w-z|^2\in[1,2)$. Among the chords of the equatorial pentagon at $y$, only sides have squared length in this interval. Hence $|w-x|=\kappa$ and $|w-z|^2=\kappa^2-1$.

Interchanging $y,z$ produces $v\in L_y$ with $|v-z|=1$ and $|v-y|^2=\kappa^2-1$. Since $|y-z|^2=|v-y|^2+|v-z|^2$ and $v\ne y$, the projection of $z$ onto $L_y$ is $v$. In the frame at $y$, the point $w$ is equatorial and $|w-z|=|v-y|$. This forces $w$ to be the projection of $z$ onto the equatorial plane. But $x$ lies in that plane, giving $1=|x-z|^2\ge |x-w|^2=\kappa^2>1$.

## Lemma C7. Projections of incoming edges

Return to the positive-height setting of Lemma C4. For $y\to z$ with witness $w$, let $c$ be the absolute height of $x$ at $z$, orient $n_z$ so that $n_z\cdot(x-z)=c$, and write $w-z=\varepsilon\ell n_z$ with $\ell=|w-z|\in(0,1)$ and $\varepsilon\in\{-1,1\}$. Then
$$
\ell^2-2\varepsilon c\ell=k_b,\qquad
\ell=\sqrt{k_b+c^2}+\varepsilon c,\qquad
n_z\cdot(y-z)=\varepsilon\frac{k_a+\ell^2}{2\ell}.
\tag{C.6}
$$
A positive-sign arrow gives a projection strictly above the mean of the two neighboring projections at $z$. If every reverse height equals $a$, at most one arrow enters any vertex.

**Proof.** The squared distances from $x$ to $w,z$ are $1+k_b,1$, respectively. Those from $y$ to $z,w$ are $1+k_a,1$. Expanding with $w-z=\varepsilon\ell n_z$ gives the first and last identities. For $k_b>0$ the quadratic has a unique positive root. At $k_b=0$ only the positive sign can occur, with $\ell=2c$.

For a positive sign, $k_b\ge0$ gives $2c\le\ell<1$. Thus
$$
n_z\cdot(y-z)=c+\frac{k_a+k_b}{2\ell}>c(1+k_a),
\tag{C.7}
$$
since $k_a>0$ and $1/(2\ell)>1/2>c$. By (C.4) at $z$, the right hand side bounds the mean from above.

When all reverse heights equal $a$, put $D=\sqrt{k_a+a^2}=\sqrt{1-2u}\,r_a$. Equation (C.6) gives incoming projection $D$ or $-D$ according to the sign. Two positive projections cannot both exceed their mean. Two negative ones contradict its nonnegativity. Opposite signs give mean zero, forcing $\cos\psi=-1$ in (C.4) at $z$ since $a=c>0$. But then (C.3) gives identical projections, also impossible.

## Lemma C8. The directed pentagon

Suppose every vertex has an outgoing arrow. Assume either that every reverse height equals $a$, or that $a>0.29$ and every short edge has length greater than $0.58$. Then the arrows form a directed five-cycle, all reverse heights equal $a$, and all signs are negative.

**Proof.** Under the two numerical lower bounds a negative sign would give
$$
0.382\ge k_b=\ell^2+2c\ell>0.58^2+2(0.29)(0.58)>0.382
$$
by $c\ge a$ and $u>0.309$. Thus all incoming projections in this case exceed the mean at the target, allowing at most one incoming arrow there. Under the equal-height hypothesis the same indegree bound follows from Lemma C7. Summing the indegrees and outdegrees over the five vertices shows that each vertex has exactly one incoming and one outgoing arrow.

Suppose $y_i\to y_{i+1}$. Then $y_{i+2}$ cannot send an arrow to $y_{i+1}$, so it sends one to $y_{i+3}$. Repeating this step visits every index modulo five and forces precisely the forward arrows. If the starting arrow points backward, the reversed argument forces precisely the backward arrows. Thus at each vertex the source of its incoming arrow is the neighbor opposite its outgoing choice. By Lemma C5 the source has projection strictly below the mean, excluding every positive sign by (C.7). This rules out the numerical alternative and leaves the equal-height case with negative signs.

## Lemma C9. The negative root

The remaining possibility in Lemma C8 is impossible.

**Proof.** Write
$$
r=r_a,\quad P=P_a,\quad U=U_a,\quad k=k_a,\quad
\theta=\theta_a,\quad \eta=\sqrt{1-2u},\quad D=\eta r.
$$
Every witness has length $\ell=D-a>0$ by (C.6). At $y$ the arrow goes to $z_+$ and the incoming arrow comes from $z_-$. Since $a=b$, the distances for $(z_+,w_+)$ and $(z_-,w_-)$ agree. The latter is at least one. Therefore the short pair must be $(z_+,w_-)$. Its longitudinal separation is $k$ and its transverse radii are $P$. Put $\gamma=|\psi-2\theta|\le\pi$ and $q=2P\sin(\gamma/2)$. The squared distance gives
$$
q^2=\ell^2-k^2,\qquad k=(D-a)(D+a).
$$

With $\lambda=\pi/2-\theta\in[0,\pi/8]$, we have $a(1-U)=rP\sin\lambda$. By (C.3) the incoming projection at $y$ is
$$
T_-=rP\{\sin\lambda+\cos(3\theta\pm\gamma)\}
\ge rP\{\sin\lambda-\sin(3\lambda+\gamma)\}.
$$
Indeed $\cos(3\theta\pm\gamma)=-\sin(3\lambda\mp\gamma)$, and $2\cos(3\lambda)\sin\gamma\ge0$. The difference of sines satisfies
$$
\sin(3\lambda+\gamma)-\sin\lambda
=2\cos(2\lambda+\gamma/2)\sin(\lambda+\gamma/2)
\le 2\{\sin\lambda+\sin(\gamma/2)\},
$$
using $0\le\lambda+\gamma/2<\pi$. Hence $T_-\ge-r\{(1+\eta^2)ar+q\}$ because $2(1-U)=(1+\eta^2)r^2$.

Now $a^2+r^2=1$ gives
$$
\{\ell(r-\eta a)\}^2-q^2=(\ell\eta)^2>0.
$$
Since $r>a$ and $\eta\le1$, it follows that $q<\ell(r-\eta a)$. Consequently
$$
(1+\eta^2)ar+q<(1+\eta^2)ar+(\eta r-a)(r-\eta a)=\eta.
$$
We conclude $T_->-r\eta=-D$, in contradiction with Lemma C7.

## Lemma C10. The projection bound on a supporting line

In the two-ray case every vertex on the selected positive-height ring has an arrow to $z_+$ in its local coordinates.

**Proof.** Let $z=z_+$ at $y$. If $z$ lay on $L_y$, the equality $|x-z|=|x-y|=1$ would force the signed height of $z$ at $y$ to be $2b$. But $2b<1$ by (C.1), whereas $|z-y|^2=1+k_a>1$. Thus $z$ is off $L_y$. By Lemma C2 a site on $L_y$ lies within $1/2$ of the projection of $z$ and is at least one unit away from $z$. Pythagoras gives
$$
1\le |z-y|^2-T_+^2+1/4,\qquad T_+^2\le k_a+1/4.
$$
If the arrow were absent, (C.5) would give $T_+^2\ge0.849^2(1-U_a^2)$. The difference $0.849^2(1-U^2)-(1-2U+1/4)$ is positive at $U=0.309$ and increasing up to $U=1/2$. This contradicts the upper bound.

## Proof of Theorem C1

The finite nonempty set of off-axis unit neighbors contains a site minimizing the absolute height. Lemmas C2 and C6 give $0<a<1/2<H$ for its ring. Use the cyclic labels of Lemma C4 at an actual center $x$. At each of the five sites reciprocity and (C.1) supply a reverse ring of absolute height $a\le b<1/2$. Each choice of local azimuth labels still identifies the physical successor and predecessor on the original pentagon. Lemma C10 supplies an outgoing arrow at each vertex.

If all reverse heights equal $a$, the first alternative of Lemma C8 applies. Otherwise the common model contains two distinct rings, since a rotation preserves height. Lemma C3 gives $a>0.32$ and all short lengths greater than $0.64$, which imply the second alternative of Lemma C8. In both cases Lemma C9 yields a contradiction. This proves Theorem C1. $\square$

# D. Visibility of unit-ring sides

We now assume that each site $x$ has exactly one short neighbor $x'$. We use the scale of Lemma A1, so a short edge has length strictly between $0$ and $1$, and $1\le 2R$. The edge $xx'$ lies on the selected axis at $x$. Since $x$ is a short neighbor of $x'$, partnership is reciprocal. The pairs $\{x,x'\}$ are called **dimers**. Pointed congruence of the closed $2R$-clusters gives them a common length $h\in(0,1)$. Endpoints from different dimers are at distance at least $1$. These assumptions remain in force through Chapter G.

A unit ring at $x$ is a five-point orbit of off-axis sites at distance $1$ from $x$. Write
$$
A=2R,\qquad k=2\sin36^\circ,\qquad
B=1/k,\qquad H=\sqrt{1-B^2},\qquad c=\cos36^\circ .
$$
For any off-axis site in the cluster at $x$, consecutive points of its orbit have distance $k\rho$, where $\rho$ is the cylindrical radius. Both neighbors are distinct, so uniqueness of the partner gives $k\rho\ge1$ and $\rho\ge B$.

## Lemma D1. Three nearest sites from different dimers

Given $x$, there are sites $y,z$ from two other dimers such that $x,y,z$ are all nearest sites of a common point. Consequently $A\ge 2/\sqrt3$.

**Proof.** Let $V_x$ be the closed set of points at least as close to $x$ as to every other site. It contains $x$ and lies in the closed $R$-ball about $x$, so it is compact. At any $p\in V_x$, all strict distance inequalities persist on a common neighborhood. Indeed, only finitely many sites lie within $|p-x|+1$ of $p$, and a displacement of norm below $1/2$ preserves every strict comparison with the rest. For a site $z$ tied with $x$ at $p$, the exact change in the comparison is
$$
|p+v-z|^2-|p+v-x|^2=2v\cdot(x-z).
$$

Choose $p$ maximizing $|p-x|$ on $V_x$. If every nearest site at $p$ belonged to $\{x,x'\}$, choose a small nonzero $v$ perpendicular to $x-x'$ with $v\cdot(p-x)\ge0$. Then $p+v$ would still belong to $V_x$, while its squared distance to $x$ would increase by at least $|v|^2$. Thus there is a nearest site $y$ outside the dimer of $x$.

Choose a unit vector $w$ perpendicular to both $x-y$ and $x-x'$, with sign chosen so that $w\cdot(x-y')\ge0$. Maximize $q\cdot w$ on the nonempty compact set
$$
\{q\in V_x: |q-x|=|q-y|\}.
$$
If all nearest sites at a maximizer $q$ belonged to $\{x,x',y,y'\}$, the same comparison formula would keep $q+\varepsilon w$ in this set for all sufficiently small $\varepsilon>0$. This contradicts maximality. A third nearest site $z$ therefore belongs to neither dimer.

The three mutual distances are at least $1$. Subtracting the nonnegative square $|x+y+z-3q|^2$ from three times the sum of the squared distances to $q$ gives the sum of their squared pair distances. Thus
$$
3\le |x-y|^2+|y-z|^2+|z-x|^2
\le 3\bigl(|x-q|^2+|y-q|^2+|z-q|^2\bigr)\le 9R^2 .
$$
This gives the claimed bound. $\square$

## Lemma D2. Visibility at the endpoints of a unit-ring side

Every unit-ring side has length at most $A$. The closed cluster at a vertex therefore contains the ring center and both adjacent vertices.

**Proof.** Put the center at $0$ and let $n$ be the unit axial direction pointing away from its partner. Suppose a ring vertex $y=re+sn$, with $e$ a horizontal unit vector perpendicular to $n$, has side length $kr>A$. By D1, $A\ge 2/\sqrt3>1.1546$. Since $k<1.176$ and $r^2+s^2=1$, we have
$$
A<k,\qquad r>0.9818,\qquad |s|<0.19 .
$$

For any horizontal unit vector $f$, put $w=Bn+Hf$. The point $Rw$ lies in the closed $R$-ball of a site $p\ne0$. Indeed, if the origin were its only covering site, $Rw$ would be a farthest point of $V_0$ with no other nearest site. The first perturbation in D1 excludes this. Thus $0<|p|\le A$, and expansion of $|Rw-p|^2\le R^2$ yields
$$
B|p|^2<|p|^2/A\le p\cdot w.
\tag{D.1}
$$
Here the strict inequality uses $A<k=1/B$.

Write $p=Zn+\rho e'$ with $e'$ a horizontal unit vector, chosen arbitrarily if $\rho=0$. If $\rho=0$, (D.1) would imply $Z^2<Z$, giving a short site in the direction opposite the unique partner. Thus $\rho\ge B$. Using $e'\cdot f\le1$ in (D.1) gives
$$
Z(1-Z)>\rho^2-(H/B)\rho .
\tag{D.2}
$$
For the estimates below we use
$$
B^2=(5+\sqrt5)/10,\quad H^2=(5-\sqrt5)/10,\quad
H/B=(\sqrt5-1)/2,\quad c=(1+\sqrt5)/4.
$$
Squaring rational endpoints gives $2.23606<\sqrt5<2.23607$, hence $B>0.85065$, $H<0.52574$, $H/B<0.61804$ and $c>0.809$. The function $a\mapsto a^2-0.61804a$ increases for $a\ge0.85065$. At $0.85065$ its value exceeds $0.1971=0.27\cdot0.73$ and at $0.9$ it exceeds $1/4$. As $Z(1-Z)\le1/4$, every such witness satisfies
$$
0.27<Z<0.73,\qquad B\le\rho<0.9 .
\tag{D.3}
$$

First use $f=e$ to choose $p$. Now use $f=-e'$ to choose a second witness $q$ with cylindrical radius $\sigma$. If $q$ belonged to the orbit of $p$, its horizontal projection on $-e'$ would be at most $c\sigma$, since the five azimuths are multiples of $72^\circ$ from $e'$. Equation (D.1) for $q$ and the identity $Hc/B=1/2$ would give
$$
\sigma^2-1/4<\sigma/2 .
$$
This is impossible for $\sigma\ge B>0.85065$. Rotate $q$ about $n$ by a multiple of $72^\circ$ to a site $v$ within $36^\circ$ in azimuth of $p$. The sites are distinct and both satisfy (D.3). Consequently
$$
|p-v|^2<0.46^2+0.05^2+2(0.9)^2(1-c)<1.
\tag{D.4}
$$

On the other hand, (D.1) for $p$ gives $H\rho e'\cdot e>B(|p|^2-Z)$. Here $|p|^2-Z\ge B^2-1/4>0$, and the bounds on $r,B,H$ give $rB/H>1.58$. It follows that
$$
\begin{aligned}
p\cdot y-\tfrac12|p|^2
 &=r\rho e'\cdot e+sZ-\tfrac12|p|^2\\
 &>1.08|p|^2-1.77Z\\
 &\ge 1.08(B^2+Z^2)-1.77Z>0 .
\end{aligned}
$$
The last inequality holds since $1.77^2<4(1.08)^2B^2$. Thus $|p-y|^2=|p|^2+1-2p\cdot y<1$. The height of $y$ is below $0.19$, whereas $p$ and $v$ have heights above $0.27$. This gives $p$ two distinct short neighbors, a contradiction. $\square$

# E. Pairing and reciprocity of the off-axis unit neighbors

Retain the dimer hypotheses and notation of Chapter D. At each site $x$ orient the axis toward the partner, so $n_x=(x'-x)/h$. Write
$$
S_x=\{y\in X:|x-y|=1\},\qquad
E_x=\{y\in S_x:y-x\notin\mathbb R n_x\},\qquad u=\cos72^\circ .
$$
Both sets are visible at $x$ since $1\le A$. Lemma A1 gives at least one unit ring in $E_x$. The signed height $t=n_x\cdot(y-x)$ is constant on each ring.

## Lemma E1. Unit heights and partners on a common hemisphere

For a unit ring the cylindrical radius is at least $B$, and the height satisfies $-H\le t\le h/2$. At any unit site $y$ the equality $t=h/2$ is equivalent to $|y-x'|=1$. The only possible axial unit site is $x-n_x$. Two different rings in a common closed hemisphere are matched by partnership.

**Proof.** The side bound from A1 gives $\rho\ge B$ and hence $|t|\le H$ on a unit ring. Every $y\in S_x$ belongs to a different dimer from $x$, so
$$
|y-x'|^2=1+h^2-2ht\ge1.
\tag{E.1}
$$
This proves the upper bound and the equality criterion. The point $x+n_x$ is excluded because its distance to $x'$ would be $1-h<1$.

Choose any point on the first ring and a point on the second with azimuthal difference at most $36^\circ$. The two heights have nonnegative product. The inner product of the unit vectors from $x$ is therefore at least $B^2c>1/2$. The sites are distinct and their distance is less than $1$. Rotating the pair by successive multiples of $72^\circ$ gives five pairs at the same short distance. Uniqueness of partners gives the claimed matching. $\square$

## Lemma E2. Counting paired sites by expansion of balls

Define
$$
M_x=\{y\in S_x:y'\in S_x\},\qquad
P_x=\{y\in S_x:|y-x'|=1\}.
$$
Then $M_x=P_x\subset E_x$. If these sets are nonempty, they consist of exactly two unit rings, paired across the rings.

**Proof.** Equality in (E.1) puts every point of $P_x$ at height $h/2$, strictly between $0$ and $1$, so it lies off the axis. A pair in $S_x$ has at least one off-axis point since distinct axial unit sites would be distance $2$ apart. If the other point were axial, the local rotation would fix it and give it five short neighbors. Thus $M_x\subset E_x$ as well.

The condition defining $M_x$ can be read inside $S_x$ by searching for a distinct site at distance less than $1$. The selection of $x'$ is intrinsic to the marked cluster. Consequently $m=|M_x|$ and $p=|P_x|$ are independent of $x$. Reversing an ordered pair gives
$$
y\in M_x\quad\Longleftrightarrow\quad x\in P_y,
\tag{E.2}
$$
since both conditions say $|x-y|=|x-y'|=1$. In particular, the two counts vanish together.

We first show $m\le p$. Write $N(a,r)=|X\cap\overline B(a,r)|$. Every incidence starting in this ball ends in $\overline B(a,r+1)$, so (E.2) gives
$$
mN(a,r)\le pN(a,r+1).
\tag{E.3}
$$
There is an integer $C$ such that every ball of radius $2r$ for $r>0$ is covered by $C$ balls of radius $r$. This follows by translating and scaling a finite cover of the closed ball of radius $2$ by open unit balls. For any fixed $r$, the integer $N(a,r)$ has a finite maximum over $a$. Indeed, covering a ball of radius $r$ by translates of finitely many balls of radius $h/3$ gives a uniform bound, since each small ball contains at most one site.

Suppose $m\ge p+1$. Set $n=Cp+1$, and choose $a$ maximizing $K=N(a,n)$, where $K>0$ because $X$ is nonempty. For $i=0,\ldots,n-1$, (E.3) yields
$$
pN(a,n+i+1)\ \ge\ pN(a,n+i)+K.
$$
Summation gives $nK\le pN(a,2n)\le pCK$, a contradiction, including when $p=0$.

If $m>0$, a pair in $S_x$ occupies two distinct rings, since each chord of one ring is at least its side length, which is at least $1$. Rotation carries both partners through their rings, so $m\ge10$. Thus $p\ge10$. All points of $P_x$ occur in complete rings of height $h/2$. There can be at most two such rings by E1, since every point of one would have a partner in each of the others. Therefore $p=10$, and the two rings of $P_x$ are matched, giving $P_x\subseteq M_x$. The count $m\le p$ now gives equality of the sets. $\square$

## Lemma E3. Exclusion of pairs in the unit shell

At every center $M_x=P_x=\varnothing$. Each unit site has signed height strictly less than $h/2$. There are at most two unit rings, and any two distinct rings have heights of opposite strict signs.

**Proof.** If a pair $y,y'$ lies in $S_x$, then both belong to $P_x$ by E2. The dimers $x,x'$ and $y,y'$ thus have all four cross distances equal to $1$. We rule out this configuration using only two local rotations.

For any two distinct dimers with midpoints $p,q$, averaging the four squared distances between their endpoints gives
$$
|p-q|^2+h^2/2.
$$
This follows by expanding the endpoints about their midpoints. All four distances are at least $1$, so distinct dimers have midpoint separation at least $\lambda=\sqrt{1-h^2/2}$. For four unit cross distances we have equality. In that case each dimer lies in the perpendicular bisector plane of the other. The two axes are perpendicular to each other and to $q-p$.

Let $p$ be the midpoint of $xx'$ and $q$ that of $yy'$. Consider any point $z$ in the perpendicular bisector plane of $xx'$ satisfying
$$
|z-p|=\lambda,\qquad |z-q|=k\lambda.
\tag{E.4}
$$
There are exactly two choices, given by rotating $q$ through $\pm72^\circ$ about the axis $xx'$. Indeed, the two radius vectors of length $\lambda$ have inner product $\lambda^2(1-k^2/2)=u\lambda^2$. Both choices give dimer midpoints. The two sites $y,y'$ are visible from $x$, and either rotation sends them to two sites still at distance $h$ from one another. Their midpoint is the corresponding $z$.

Fix one such $z$ and let $U$ be a rotation through $72^\circ$ about $yy'$. Both $x$ and $x'$ lie in the unit shell at $y$. Thus $Ux,Ux'$ form a dimer with midpoint $Up$ and still have four unit cross distances to $y,y'$. The point $Uz$ lies in the perpendicular bisector plane of $Ux,Ux'$ and satisfies (E.4) with $Up,q$ in place of $p,q$. By the two-choice argument, $Uz$ is also a dimer midpoint. This deduction requires no visibility of $z$ from $y$.

Choose coordinates with $p=0$, $q=\lambda(1,0,0)$, $xx'$ vertical and $yy'$ parallel to the second coordinate axis. Then $z=\lambda(u,\pm\sin72^\circ,0)$ has distance $(1-u)\lambda$ to the axis through $q$, so
$$
0<|Uz-z|=k(1-u)\lambda<\lambda,
$$
where $k<1.176$ and $1-u<0.691$. This contradicts midpoint separation. Hence $M_x$ is empty, and E2 gives the same conclusion for $P_x$. Now (E.1) is strict. By E1 any two rings with heights of nonnegative product would give a pair in the shell. This proves the sign and number assertions. $\square$

## Lemma E4. Reciprocity of off-axis unit contacts

If $y\in E_x$, then $x\in E_y$.

**Proof.** Suppose that $y\in E_x$ but $x$ is axial at $y$. Use the marked frames to identify both clusters with the same set $K$ centered at $0$. Write $p$ for the coordinates of $y$ in the frame at $x$, $T$ for the isometry changing coordinates from the first frame to the second, and $J$ for the standard vertical $72^\circ$ turn. Then $Tp=0$ and $a=T0$ is an axial unit site of $K$. In both copies of $K$ we measure signed heights toward the unique short partner. By E1 the unique axial unit site is the negative pole $a$.

The adjacent point $Jp$ is visible from $y$ by D2. Its coordinates $T(Jp)$ lie off the second axis, since $0,p,Jp$ are noncollinear. Indeed $p$ and $Jp$ are distinct unit vectors at distance at most $k<2$. Rotating in the second frame and returning to the first gives five distinct vectors
$$
v_i=T^{-1}J^iT(Jp),\qquad 0\le i<5.
$$
These are sites of the first unit shell because the rotation fixes $a=T0$, hence preserves the distance to $x$. All five are equidistant from $p$.

At least one $v_i$ is axial. Otherwise record for each $v_i$ whether its height is nonnegative and whether the horizontal determinant of $p,v_i$ is nonnegative. The first answer determines the height by E3. At that height the unit norm and the prescribed distance to $p$ determine the horizontal radius and the horizontal inner product with $p$. Since $p$ has nonzero horizontal projection, the second answer then determines the point, including the zero-determinant case. Four possible pairs of answers cannot distinguish five points. Thus $v_i=a$ for some $i$, and $q=Ta=J^iT(Jp)$ belongs to $K$.

Put $t$ equal to the signed height of $p$. Since $|p-a|=|p-Jp|$, expanding both sides gives
$$
-t=u+(1-u)t^2 .
$$
The root $-1$ is axial. Hence $t=-\alpha$ where $\alpha=u/(1-u)=1/\sqrt5$. The horizontal radius of $p$ is $2/\sqrt5$. The identities $|q|=|p-a|$ and $|q-a|=1$ give $q$ height $-1+\alpha$ and the same horizontal radius.

The point $z=T^{-1}J^2q$ is another $v_j$ with the index read modulo five. Its height is $\alpha$, since
$$
|z-a|^2=|J^2q-q|^2=\tfrac85(1-\cos144^\circ)=2+2\alpha
$$
and $z$ is a unit vector. Thus E3 gives $h>2\alpha$. Finally rotate $q$ in $K$ to a point $w$ with azimuth within $36^\circ$ of $p$. Their heights differ since $\alpha<1/2$, and
$$
|w-p|^2\le(1-2\alpha)^2+\tfrac85(1-c)<4\alpha^2<h^2,
$$
using $\alpha>2/5$ and $c>0.809$. This violates the minimum distance $h$ in $K$ and proves reciprocity. $\square$

# F. A finite bound from two matched dimers

Continue to measure lengths in units of the least off-axis distance. All dimers have length $h\in(0,1)$, and sites in different dimers are at least one unit apart. We derive a lower bound on $h$ in terms of the height of any unit neighbor. The key step compares midpoints obtained by at most four successive isometries.

## Lemma F1. Two close images of a point

Put $e=(L,0,0)$ with $L>0$. Let $U$ be rotation through $72^\circ$ about the third coordinate axis. For $c^2+s^2=1$ and $c\ge0$, define the isometric involution
$$
T(X,Y,Z)=(L-X,-cY+sZ,sY+cZ).
$$
Any set containing $e$ and closed under $U$ and $T$ contains two points $p,q$ with
$$
0<|p-q|^2<0.69L^2.
\tag{F.1}
$$

**Proof.** Write $u=\cos72^\circ$ and $v=\sin72^\circ$. We use $0.309<u<0.310$ and $0.900<v^2<0.905$. If $c\ge0.7$, the two images $U^4e$ and $TUe$ give
$$
\frac{|U^4e-TUe|^2}{L^2}=(1-2u)^2+2(1-c)v^2
<0.382^2+0.6(0.905)<0.69.
$$
The first square is positive. For $0\le c\le0.7$, take $P=UTUe$. Multiplying the matrices gives
$$
\begin{aligned}
P/L&=\bigl(u(1-u)+cv^2,\ v(1-u-cu),\ sv\bigr),\\
|P-TP|^2/L^2&=A^2+2(1+c)v^2 B^2,\\
A&=2\bigl(u(1-u)+cv^2\bigr)-1,\qquad B=(1-u)c-u .
\end{aligned}
$$
For $0\le c\le0.4$, substitution in the two affine expressions gives $|A|<0.60$ and $|B|<0.31$. The upper bound is $0.60^2+2.8(0.31)^2<0.69$. For $0.4\le c\le0.7$, the bounds $|A|<0.71$ and $|B|<0.19$ give $0.71^2+3.4(0.19)^2<0.69$. If $B=0$, then $c=u/(1-u)>0.4$, so $A>0$. Thus $P$ and $TP$ are distinct as well. $\square$

## Lemma F2. An obstruction to a matched pair of dimers

Assume $h^2\le0.618$. There cannot be two dimers $x,y$ and $z,w$ with
$$
|x-z|=|y-w|=1,\qquad |x-w|=|y-z|>1.
$$

**Proof.** Let $m,n$ be the midpoints of any two different dimers. Averaging the four squared distances between endpoints of different dimers cancels the mixed terms and gives $|m-n|^2+h^2/2$. Each distance is at least one, hence
$$
|m-n|^2\ge 1-h^2/2\ge0.691.
\tag{F.2}
$$

Suppose the two specified dimers exist. Put $x=(0,0,-h/2)$ and $y=(0,0,h/2)$. Since the sums of squared distances from $x$ and $y$ to $z,w$ agree, the midpoint of $z,w$ lies in the perpendicular bisector plane of $x,y$. By (F.2) we can choose the first horizontal axis so that this midpoint is $e=(L,0,0)$ with $L>0$. Averaging $z-x$ and $w-y$ gives $L\le1$.

The analogous sums from $z$ and $w$ to $x,y$ agree as well. Thus $|z|=|w|$ and $w-z$ is perpendicular to $e$. Write $w-z=h(0,s,c)$ with $s^2+c^2=1$. We have $c>0$ because $w$ is closer to $y$ than to $x$. The map $T$ in F1 exchanges $x$ with $z$ and $y$ with $w$.

Call an isometric placement $g$ admissible when $gx,gy,gz,gw$ are sites. The identity is admissible. If $g$ is admissible, then $gT$ is admissible by the exchanges above. The short segment $gx,gy$ determines the axis at both its endpoints. The conjugate $gUg^{-1}$ rotates $gz$ within the unit shell at $gx$, and $gw$ within the unit shell at $gy$. Both senses of rotation are available, even for a reflected frame. The two unit shells are visible by A1. Thus $gU$ is admissible as well. This step uses a separate local rotation at each endpoint.

Consider the points $p$ for which $gp$ is a dimer midpoint for every admissible $g$. They include $e$, and the two placement rules show that they are closed under $U,T$. Apply F1 and then use the identity placement. We obtain distinct midpoints at squared distance below $0.69L^2\le0.69$, contrary to (F.2). $\square$

## Lemma F3. The height bound at a dimer endpoint

If a unit neighbor has absolute axial height at most $b$ relative to its center, then
$$
1\le (h+2b)^2+0.382.
\tag{F.3}
$$

**Proof.** Suppose the right side is less than one. Then $h^2<0.618$. At the endpoints $x,y$ of a dimer realize the same unit neighbor of the common marked cluster. Each frame maps the other endpoint to the unique short position. The two neighbors have the same transverse radius $\rho\le1$ and the same signed height $t$ toward the partner, where $|t|\le b$. Their distances to the opposite endpoints agree and exceed one. Indeed uniqueness of the short partner gives the weak inequality, and E3 rules out equality.

Rotate the neighbor of $x$ through a multiple of $72^\circ$ to bring the two azimuths within $36^\circ$. If $\rho=0$, no rotation is needed. Denote the resulting points by $z,w$, respectively. Rotation fixes both endpoints and preserves the cross distances. We have $z\ne w$ because $|x-z|=1<|x-w|$. Their separation satisfies
$$
|z-w|^2\le (h-2t)^2+2\rho^2(1-\cos36^\circ)
\le (h+2b)^2+0.382<1 .
$$
Consequently $z,w$ form a second dimer satisfying all the conditions excluded by F2. This proves (F.3). $\square$

# G. Exclusion of isolated short edges

## Theorem G1. The isolated-dimer case

In the common marked model, it is impossible for every site to have exactly one short neighbor.

Suppose otherwise. Write $x'$ for the partner of $x$, $h=|x-x'|\in(0,1)$ for the common length and $L_x$ for their line. The direction $(x'-x)/h$ fixes the sign of the **partner height**. The orientations in the coordinate tables of Chapter C may reverse that sign. Write $E_x$ for the off-axis unit neighbors of $x$.

We first show that a ring with side greater than one would give a directed pentagon of the kind excluded in Chapter C. This will force all unit rings to have unit sides, bringing the configuration under B5.

## Lemma G2. Selection of a positive least height

Every off-axis unit neighbor has nonzero partner height $t$, with
$$
-H\le t<h/2,\qquad u=\cos72^\circ,\qquad
K=2\sin36^\circ,\quad B=1/K,\quad H=\sqrt{1-B^2}.
\tag{G.1}
$$
If two unit rings occur, their heights have opposite signs, both absolute heights exceed $0.29$, and $h>0.58$. If any unit ring has side greater than one, choose one of minimum absolute height $a$. Its side $L$ satisfies
$$
0<a<H,\qquad 1<L=K\sqrt{1-a^2}\le 2R.
\tag{G.2}
$$

**Proof.** A1 gives $|t|\le H<0.527$. The distance from a unit neighbor to the partner is strictly greater than one by E3. Squaring gives $t<h/2$. By E3 the heights of distinct rings have opposite signs. If one has absolute height at most $0.29$, its radius exceeds $0.957$. Choose a point on each ring with azimuths differing by at most $36^\circ$. Their unit vectors have inner product at least
$$
0.957(0.85)(0.809)-0.29(0.527)>1/2,
$$
contrary to the exclusion of a short pair in the unit shell. The positive height now gives $h>0.58$.

**Exclusion of height zero.** Suppose an equatorial unit ring exists. It is the only off-axis unit ring at each center. By F3 with $b=0$, we have $h^2\ge0.618$, so $0.78<h<1$. Take three consecutive vertices $z,y,v$ on this ring at $x$. Then $|z-y|=|v-y|=K$, and D2 places both neighbors in the cluster at $y$. By E4 the point $x$ is equatorial in the frames at both $y$ and $z$.

The pentagon identity $(z-y)+(v-y)=2(1-u)(x-y)$ shows that the two heights at $y$ are opposite. Write them as $q,-q$ in the partner direction. Each neighbor is distinct from $y'$ since $K>1$, and is at least one unit from $y'$. Hence
$$
2h|q|\le K^2-1+h^2.
$$
For $0.78\le h\le1$, the inequality $h^2\le1.78h-0.78$ and $K<1.176$ give $|q|\le0.7$. The transverse radius of $z$ at $y$ is therefore at least $\sqrt{K^2-0.7^2}>0.866$. Rotate $x$ about $L_y$ to a point $w$ within $36^\circ$ of the azimuth of $z$. Then
$$
|w-z|^2\le 1+K^2-2(0.809)(0.866)<1.
$$
Their different distances to $y$ ensure $w\ne z$. Thus $w=z'$. Since $x$ is equatorial at $z$, we have $|w-x|^2=1+h^2\in(1,2)$. On the pentagon at $y$ the only chord with squared length in this interval is a side. It follows that $h^2=K^2-1<0.382$, a contradiction.

**Selection.** The unit shell is finite and nonempty off the axis. The side $K\sqrt{1-t^2}$ is largest at minimum absolute height. A side greater than one gives $a<H$, and D2 gives the upper bound in (G.2). $\square$

## Lemma G3. The nonaxial projection estimate

Fix the selected ring at $x$, let $y$ be a vertex, and let $b$ be the absolute height of $x$ at $y$. Reciprocity E4 and minimality give $0<a\le b\le H$. Use the oriented table of C4. In its notation
$$
r_t=\sqrt{1-t^2},\quad U_t=u+(1-u)t^2,\quad
P_t=\sqrt{1-U_t^2},\quad k_t=1-2U_t .
$$
We have $L^2=1+k_a$, $k_a>0$, and $k_b$ may vanish. The two neighbors of $y$ on the chosen pentagon are $z_+,z_-$. The two neighbors of $x$ on the reverse ring at $y$ are $w_+,w_-$. Draw $y\to z$ when a point $w$ of the second pair satisfies $|w-z|<1$. The rows in C4 are disjoint, so $w=z'$.

Let $n_y$ be the unit vector along $L_y$ with $n_y\cdot(x-y)=b$, and put $T_\pm=n_y\cdot(z_\pm-y)$. With the labels of C4, if $z_+$ is off $L_y$, then $y\to z_+$.

**Proof.** Suppose the arrow to $z_+$ is absent. The mean bound of C4 and the projection estimate of C5 give
$$
\frac{T_++T_-}{2}\le b(1+k_a),\qquad
T_+\ge0.849P_a+0.24b.
\tag{G.3}
$$
Since $z_+$ is visible by D2 and nonaxial, A1 gives transverse radius at least $B$. Thus
$$
T_+^2\le 2-2U_a-B^2,\qquad B^2\ge0.7236.
\tag{G.4}
$$

Set $U=U_a$ and $P=P_a$. On $0.309\le U\le0.5$ we have $P\ge0.85$. If $b\ge0.02$, squaring the lower bound in (G.3) and subtracting the upper bound in (G.4) gives a lower bound of
$$
0.849^2(1-U^2)+2(0.849)(0.85)(0.0048)+0.0048^2-2+2U+0.7236 .
$$
This concave quadratic is positive at both endpoints, which is impossible. Thus $b<0.02$. The same endpoint check on $[0.32,0.5]$, even after dropping the two terms containing $0.0048$, forces $U<0.32$. Hence $P>0.945$, $T_+>0.80$, and
$$
T_-<2(0.02)(1.382)-0.80<-0.74.
$$
Here $k_a\le0.382$. Whichever way the partner lies, one of the two neighbors has projection $t>0.74$ toward it. Its distance to $y'$ is at least one, so $2ht\le k_a+h^2$. If $0.4\le h\le1$, the convex quadratic $0.382+h^2-1.48h$ is negative at both endpoints, a contradiction. Thus $h<0.4$. Apply F3 at $x$ with the bound $a\le b$ to obtain
$$
1\le(h+2b)^2+0.382<0.44^2+0.382<1.
$$
This proves the claim. $\square$

## Lemma G4. An axial side is impossible

Neither neighbor $z$ of $y$ on the chosen pentagon lies on $L_y$. Consequently every vertex has an outgoing edge.

**Proof.** Suppose $z\in L_y$, and let $v$ be the other neighbor. In the frame at $y$, the unit point $x$ is equidistant from $y,z$, so its signed height equals half the signed axial coordinate of $z$. This gives $b=L/2$ and $L\le2H<1.054$. The radius of the chosen ring at $x$ is $L/K<0.9$. Therefore $a>0.43$.

Suppose another ring occurs at $y$. Its height has sign opposite to that of $z$ and absolute value at least $a$. The positive ring gives $h>0.86$. Since the interior angle of the regular pentagon is $108^\circ$, the axial coordinate of $v$ is $-u$ times that of $z$, and $v$ is off-axis. Its transverse radius and that of the other ring are at least $B>0.85$ by A1 and D2. A point $w$ on that ring within $36^\circ$ of the azimuth of $v$ then satisfies
$$
|w-v|^2\le1+1.054^2-2\bigl(0.30(0.43)+0.809(0.85)^2\bigr)<0.86^2 .
$$
The sites are distinct since $L>1$. This contradicts the minimum distance $h$.

In the single-ring case all off-axis unit points in the marked frame at $y$ have the same height, half that of $z$. Transport the axial position of $z$ to each site $q$, obtaining a site $j(q)$ at distance $L$. This uses visibility and the unique partner direction. The five sites of $E_q$ are equidistant from $q$ and $j(q)$.

In the frame at $j(q)$, the site $q$ must be axial. Otherwise these five unit sites lie in a plane not parallel to the unique ring plane there. At most two can lie on the ring and at most two more can be poles, a contradiction. For $q\in E_x$, reciprocity gives $x\in E_q$, so $|x-j(q)|=1$. The triangle with sides $1,1,L$ is nondegenerate. Since $q$ is axial at $j(q)$, the point $x$ is off-axis there. Reciprocity gives $j(q)\in E_x$. At $j(q)$ the height of $x$ is half the signed coordinate of $q$, so $q$ occupies exactly the transported axial position. Thus $j(j(q))=q$. This would partition the five points of $E_x$ into disjoint pairs. The contradiction excludes the axial case, and G3 gives the final assertion. $\square$

## Lemma G5. The two alternatives for incoming edges

Either every reverse height $b$ equals $a$, or $a>0.29$ and every short edge has length greater than $0.58$. In the second alternative all incoming edges have positive sign in C7.

**Proof.** If one reverse height differs from $a$, its image in the marked cluster belongs to a different ring from the selected point. Apply G2 to these rings. For an edge $y\to z$ let $c$ be the reverse height at $z$, and orient $n_z$ toward the side containing $x$. The witness $w$ equals $z'$. Write $w-z=\varepsilon h n_z$ with $\varepsilon\in\{1,-1\}$. By C7,
$$
h^2-2\varepsilon ch=k_b,\qquad
n_z\cdot(y-z)=\varepsilon\frac{k_a+h^2}{2h}.
\tag{G.5}
$$
A negative sign in the second alternative would give $k_b=h^2+2ch>0.58^2+2(0.29)(0.58)>0.382$, although $k_b\le1-2u<0.382$. For a positive sign the partner direction is $n_z$, and (G.1) gives $c<h/2<1/2$. The projection identities and bounds used in C7–C8 allow the endpoint $k_b=0$ throughout. $\square$

## Proof of Theorem G1

If any unit-ring side exceeds one, G2 supplies a positive minimum height and a chosen pentagon. At each vertex the reverse ring exists by E4. Use C4 to label the adjacent vertices in the cyclic order of that pentagon. The signs of the local coordinate frames need not agree. G3–G4 give the outgoing edges and G5 gives the alternatives required in C7–C8. The resulting directed cycle would have to use the negative root with every reverse height equal to $a$. Lemma C9 rules this out. Thus every unit ring has side one by A1. Lemma B5 excludes this configuration in the dimer case. $\square$

# Conclusion and scope

Suppose the marked cluster at one site admits a fivefold rotation. Lemma A1 supplies a common model of all the clusters and a positive length scale. Short edges in that model have the three exhaustive patterns described in the introduction.

If there are short edges on both rays, C1 gives a contradiction. If they form dimers, G1 gives a contradiction. In the remaining case A6 forces every unit ring to have side one, and B8 excludes the five exterior centers obtained in B7. This proves the main theorem. $\square$

## Local symmetry and the scope of the result

The argument uses only rotations of sites known to lie in the relevant closed cluster. In particular, F2 transports a configuration of two dimers by applying the rotations separately at the ends of a short edge. A rotation preserving an entire infinite point set is never assumed.

Dolbilin [1] asks whether a fivefold axis can occur when all pointed $2R$-clusters are congruent. In that setting, Theorem 4.4 of the preprint [2] excludes a cluster group containing the full rotation group of an icosahedron. The journal version is listed separately as [3]. A single fivefold axis generates a smaller group. Here the icosahedra in Chapter B arise from unit contacts at several sites. Their centers need not belong to $X$.

Shtogrin [4] discusses Dolbilin’s question and uses a shortest off-axis segment in the analysis of an axis of order six. In A1 we use the least off-axis distance as our unit. Every shorter edge must be axial at both ends, while the fivefold rotation puts each nearest off-axis neighbor on a regular pentagon.

For an arbitrary three-dimensional Delone set, Dolbilin and Shtogrin [5] show that sites at which all local rotations have order at most six form a Delone set. That bound still allows order five. The congruence hypothesis used here lets us transfer a single local rotation to every site. The stronger conjectures for arbitrary Delone sets and the sharp regularity radius remain outside the scope of this proof.

Dolbilin’s survey [6, §7] states the conjecture at radius $2R$ as Conjecture 7.1. Theorem 7.6 there assumes congruence of the pointed $4R$-clusters and rules out rotations of order five in their groups $S_x(4R)$. A footnote cites work in preparation. Our theorem implies this result because both the congruences and any such rotation restrict to the concentric $2R$-clusters. The $2R$ formulation requires no extension of either map.

## Formal statement and verification

The theorem `Fivefold.weak_fivefold` in `Solution.lean` proves the proposition fixed in `Challenge.lean`. The formal development keeps the positive length scale explicit. The divisions by this scale correspond to choosing unit length in A1. The formal argument also retains the two possible cyclic labels in each local coordinate frame.

The [theorem map](https://github.com/Global-128/weak-fivefold-lean/blob/v0.3.1/docs/THEOREM_MAP.md) identifies the Lean lemmas for each numbered assertion. Comparator checks the solution against two targets. The standalone statement in `PalomarChallenge.lean` contains one `sorry` in place of a proof. The proof modules never import this template. The second target, `Reference.lean`, assembles the theorem separately from shared geometric lemmas. Independent human review of the argument and its [coordinate formulation](https://github.com/Global-128/weak-fivefold-lean/blob/v0.3.1/Challenge.lean) remains open.

## Contributions and revision history

Global-128 initiated the project, chose the research direction, organized the work, set the verification requirements and made the publication decisions. As project author and maintainer, Global-128 accepts responsibility for the published work. AI assistants developed the mathematical argument, wrote the Lean formalization and manuscript, and ran the recorded checks. Global-128 makes no claim to have personally derived the proof, written the Lean code or reviewed the mathematics.

The [initial public version](https://github.com/Global-128/weak-fivefold-lean/tree/e943a4611ee1e547d742775ac86a2a30928d48bf) includes the revised arguments in A4, C2 and F1–F3. Version 0.3.0 adopted Lean’s module system and retained the theorem and Chapters A–G of version 0.2.0. Version 0.3.1 records the project author’s role and responsibility. The proof is unchanged. The [literature search](https://github.com/Global-128/weak-fivefold-lean/blob/v0.3.1/PRIORITY.md) leaves priority open. This draft claims neither peer review nor Palomar registration.

## References

1. N. Dolbilin. [Local Groups in Delone Sets](https://arxiv.org/pdf/2011.00558#page=4). arXiv:2011.00558 (2020), §2, Conjecture 3, p. 4.
2. N. Dolbilin, A. Garber, U. Leopold and E. Schulte. [On the regularity radius of Delone sets in $\mathbb R^3$](https://arxiv.org/pdf/1909.05805#page=13). arXiv:1909.05805 (2019), Theorem 4.4, p. 13.
3. N. Dolbilin, A. Garber, U. Leopold, E. Schulte and M. Senechal. [On the Regularity Radius of Delone Sets in $\mathbb R^3$](https://doi.org/10.1007/s00454-021-00292-6). *Discrete Comput. Geom.* **66** (2021), 996–1024.
4. M. I. Shtogrin. [On a convex polyhedron in a regular point system](https://doi.org/10.1070/IM9265). *Izv. Math.* **86** (2022), 586–619.
5. N. Dolbilin and M. Shtogrin. [Local groups in Delone sets in the Euclidean space](https://doi.org/10.1107/S2053273322007549). *Acta Cryst. A* **78** (2022), 452–458.
6. N. P. Dolbilin. [Local Theory of Regular Systems and Delone Sets](https://doi.org/10.1134/S008154382402007X). *Proc. Steklov Inst. Math.* **325** (2024), 120–135. [Russian original](https://doi.org/10.4213/tm4397), *Trudy Mat. Inst. Steklova* **325** (2024), 129–145, §7, pp. 143–144.
