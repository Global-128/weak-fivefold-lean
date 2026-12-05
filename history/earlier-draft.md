# Local fivefold symmetry in three-dimensional Delone sets

**A proof of Dolbilin’s weak fivefold conjecture**

Research draft for independent review · 6 December 2026

## Abstract

Suppose every closed cluster of radius twice the covering radius of a Delone set in three dimensions is congruent to every other one by an isometry matching the centers. We prove that such a cluster cannot admit a fivefold rotation fixing its center. We choose the shortest distance to a point off a transported axis as the unit of length. Shorter edges must be axial. If none exist, contact pentagons force regular icosahedra whose centers violate a separation bound. If shorter edges extend in both directions, a directed pentagon imposes incompatible projection inequalities. Isolated short pairs require a visibility estimate and a separate analysis of rotations of midpoint configurations before the directed-pentagon argument applies. We formalize the theorem in Lean 4 with Mathlib. The formal argument gives a finite midpoint calculation that replaces the group-theoretic step in the isolated-pair case.

## The claim

Write $|p-q|$ for Euclidean distance. A set $X\subset\mathbb R^3$ is **Delone** if there is a number $\delta>0$ such that $|x-y|\ge\delta$ for all distinct $x,y\in X$, and there is a finite $b>0$ such that every point of space lies within distance $b$ of some element of $X$. Put
$$
R=\sup_{p\in\mathbb R^3}\inf_{x\in X}|p-x|,\qquad
C_x=X\cap\overline{B}(x,2R).
$$
A bounded subset of $X$ is finite, by packing disjoint open balls of radius $\delta/2$. Consequently the inner infimum is attained, including when it equals $R$. The outer supremum need not be attained.

**Main theorem.** Suppose that for all $x,y\in X$ there is an isometry $f$ of the ambient Euclidean space with $f(x)=y$ and $f(C_x)=C_y$. Then for every $x\in X$, no rotation through $2\pi/5$ about any line through $x$ preserves $C_x$.

This is Conjecture 3 in [Dolbilin, *Local Groups in Delone Sets*, p. 4](https://arxiv.org/pdf/2011.00558#page=4). A rotation by $4\pi/5$ or either inverse generates the same cyclic group. Reflections are allowed in the maps matching clusters. Neither periodicity nor vertex transitivity is assumed. The rotation at a site is required to preserve only its closed cluster.

## Organization of the argument

Suppose one such rotation exists. Pointed congruence transports it to every center. Choose frames by mapping each cluster to the same marked reference cluster. This also matches the selected axes even if a cluster has several. Lemma A1 gives a common positive shortest off-axis distance, which we scale to one. Call a segment between distinct sites **short** if its length is strictly below one. A short edge lies on the selected axis at both endpoints. Its direction therefore determines the axis at each end.

The following alternatives are exhaustive. With no short edges, A6 forces every unit ring to have side length one. Chapter B then rules out the resulting icosahedra. If some site has short neighbors on opposite rays, all sites do, and C1 rules out that arrangement. In the remaining case there is just one short neighbor at each site. Indeed, if two were on the same ray, the nearer of them would have short neighbors in both directions. The short edges thus form disjoint pairs, called dimers. Chapters D–F prepare the proof of G1, which rules out dimers.

All inequalities involving decimals use exact rational endpoints. Angles written in degrees abbreviate multiples of $\pi/180$. Symbols for distances and coordinate axes are local to each chapter. The same letters may denote different geometric quantities after a change of coordinates.

# A. The shortest off-axis distance and its pentagonal rings

## Lemma A1. Normalization and elementary ring bounds

Let $X\subset\mathbb R^3$ be a Delone set with covering radius $R$. Assume that the closed clusters $C_x=X\cap\overline B(x,2R)$ are pairwise congruent by isometries taking center to center, and that their stabilizers contain rotations through $72^\circ$. Fix one such axis at a reference center and use pointed cluster isometries to choose corresponding axes $L_x$ at all centers. Thus for any two centers there is a cluster isometry carrying the chosen axis at one to the chosen axis at the other. Define the off-axis distance of $x$ to be the least distance from $x$ to a point of $X\setminus L_x$.

The off-axis distance is at most $2R$. To see this, take a unit vector $e$ perpendicular to $L_x$ and, for $\varepsilon>0$, choose a point of $X$ in the closed $R$-ball centered at $x+(R+\varepsilon)e$. This ball misses $L_x$. Local finiteness allows us to choose the same point along a sequence $\varepsilon\downarrow0$, so that point is at distance at most $2R$ from $x$. It follows that the off-axis distance is attained in the closed cluster and is constant by the choice of axes. Rescale it to $1$.

Write

$$
k=2\sin36^\circ,\qquad B=\frac1k,\qquad H=\sqrt{1-B^2},\qquad
c=\cos36^\circ,\qquad u=\cos72^\circ .
\tag{A.1}
$$

A ring at $x$ is the five-point orbit of an off-axis point in $C_x$ under rotation through $72^\circ$ about $L_x$. Its side length is $k$ times its cylindrical radius about $L_x$. A unit ring lies on the sphere of radius $1$ about $x$. Every edge of length less than $1$ lies on the chosen axes at both endpoints, by the normalization. Each ring has side length at least $1$, since two shorter sides at one of its vertices would give two noncollinear edges on that vertex's chosen axis. Hence every ring has cylindrical radius at least $B$, and every unit ring has absolute axial height at most $H$. We shall use

$$
c=\frac{1+\sqrt5}{4},\qquad u=\frac{\sqrt5-1}{4},\qquad
B^2=\frac{5+\sqrt5}{10},\qquad H^2=\frac{5-\sqrt5}{10}.
\tag{A.2}
$$

## Lemma A2. At most three rings of radius at most $k$

Assume that the global minimum interpoint distance is $1$. Then $2R\ge\sqrt{3/2}>k$. Indeed, each Voronoi cell is a bounded, full-dimensional polytope. It contains a neighborhood of its site and lies in the closed $R$-ball about that site. To see that finitely many half-spaces suffice, retain the constraints from sites at distance at most $2(R+1)$. Inside the ball of radius $R+1$, all other constraints hold automatically by the triangle inequality. If the intersection of the retained half-spaces contained a point outside that ball, the segment to it from the site would meet the sphere of radius $R+1/2$ at a point of the Voronoi cell, which is impossible. At a vertex, four of its nearest sites affinely span $\mathbb R^3$, since the active facet normals span $\mathbb R^3$. If $g$ is the centroid of these four sites $p_i$ and $v$ is the Voronoi vertex, then

$$
6\le\sum_{i<j}|p_i-p_j|^2
=4\sum_{i=1}^4|p_i-g|^2
\le4\sum_{i=1}^4|p_i-v|^2
\le16R^2 .
$$

Consequently, all points at distance at most $k$ from the center belong to its cluster and can be rotated there. For two different rings at one center, each with distance from the center at most $k$, choose one point on each with azimuthal separation $\Delta\le36^\circ$. Let their distances from the center be $s,t\in[1,k]$, let $\gamma$ be the angle between their radial vectors, and let $\alpha,\beta\in[0,180^\circ]$ be the corresponding polar angles relative to a chosen direction of the axis. Since the points are distinct,

$$
\cos\gamma\le\frac{s^2+t^2-1}{2st}
\le 1-\frac{1}{2k^2}.
$$

For the last inequality the displayed rational function increases in both variables on $[1,k]^2$ because its derivative in $s$ has the sign of $s^2-t^2+1\ge 2-k^2>0$, and the derivative in $t$ is analogous. Further,

$$
\begin{aligned}
\cos(\alpha-\beta)
&=\cos\gamma+\sin\alpha\sin\beta(1-\cos\Delta)\\
&\le 1-\frac{1}{2k^2}+1-c
=\frac32-\frac{3\sqrt5}{10}<\cos30^\circ .
\end{aligned}
$$

For example, the last expression is less than $0.84$ by $\sqrt5>2.2$, whereas $\cos30^\circ>0.85$ by $\sqrt3>1.7$. Each polar angle lies strictly between $45^\circ$ and $135^\circ$, because its sine is at least $B/k=B^2>1/\sqrt2$. Hence there can be at most three such rings, as any four would give three successive gaps greater than $30^\circ$ within an interval of width $90^\circ$.

For the rest of this chapter, retain the global minimum distance $1$. Pointed congruence preserving the axes makes the maximum side length of a unit ring independent of its center. Suppose this maximum is $a>1$ and choose a unit ring of side $a$ centered at $x$. At any of its vertices $y$, write $z_+$ and $z_-$ for the two adjacent vertices. Define unit vectors

$$
v=x-y,\qquad w_\pm=\frac{z_\pm-y}{a}.
$$

The two isosceles triangles $xyz_\pm$ and the interior angle of the pentagon give

$$
v\cdot w_\pm=\frac a2,\qquad w_+\cdot w_-=\cos108^\circ=-u.
\tag{A.3}
$$

## Lemma A3. The center is off the axis at each vertex of a maximal unit ring

Suppose that $x$ lies on $L_y$. In coordinates based at $y$ with positive axis direction $v$, each $z_\pm$ has axial height $a^2/2$ and cylindrical radius $a\sqrt{1-a^2/4}\le 1$, by (A.3). Since $a\le k<2R$, both points generate rings at $y$. Two distinct rings of this radius and height around the same axis would contain a pair at distance at most $2\sin18^\circ<1$, by choosing their closest azimuths. Thus $z_+$ and $z_-$ lie on the same ring. Their normalized vectors have mutual dot product $-u$, whereas an azimuthal difference of $72^\circ$ would give a dot product at least $u>0$. The azimuthal difference must therefore be $144^\circ$, which gives

$$
\frac{-u-a^2/4}{1-a^2/4}=\cos144^\circ=-c .
$$

Using (A.2), this forces $a=2H>1$. In particular, the axial configuration already fails for a ring of side length $1$, independently of maximality. At the exceptional value $a=2H$, the ring through $z_\pm$ has height $a^2/2=2H^2$ and cylindrical radius $2HB=2/\sqrt5$. The side length of any unit ring is at most $a$, so its absolute height is at least

$$
\sqrt{1-(2H/k)^2}=\frac1{\sqrt5}.
\tag{A.4}
$$

A unit ring on the same side of $L_y$ as the ring through $z_\pm$ is impossible. A nearest-azimuth pair of points from these two rings, with radial vectors based at $y$, would have dot product at least

$$
\frac{a^2}{2\sqrt5}+B\frac2{\sqrt5}\,c>\frac{a^2}{2}.
$$

For the strict inequality one may use $B>0.85$, $2/\sqrt5>0.89$, $c>0.8$, and $a^2/2=2H^2<0.56$. Since the radial lengths are $1$ and $a$, the points would be at distance less than $1$. Thus all unit rings at $y$ are on the other side. Two unit rings in the same closed hemisphere already give a pair of points with dot product at least $B^2c>1/2$ and hence at distance less than $1$. Therefore $y$, and by congruence $x$, has exactly one unit ring.

Rotating $z_+$ around the line $yx$ at $y$ produces five distinct points in $X$, each on the unit sphere about $x$, because the rotations fix $x$. Their plane has normal parallel to $yx$. It is different from and nonparallel to the plane of the only unit ring at $x$, whose normal is parallel to $L_x$, since $y$ is off $L_x$. The intersection of the two planes is a line, which meets the unit sphere in at most two points. Even after including the two possible axial points of the unit sphere at $x$, this accounts for at most four of the five points. The contradiction proves the claim.

## Lemma A4. The two neighbors cannot belong to a single ring at their common vertex

If $z_+$ and $z_-$ belong to the same off-axis ring at $y$, then as above their azimuthal difference is $144^\circ$. In their normalized vectors $w_\pm$, the transverse radius and absolute axial height are respectively

$$
\frac{|w_+-w_-|}{2\sin72^\circ}
=\frac{\sin54^\circ}{\sin72^\circ}=B,\qquad H.
$$

By (A.3), $v$ is perpendicular to $w_+-w_-$. Its transverse component is therefore either zero or parallel to the bisector of the two transverse radial vectors. Its dot product with either such radial vector is at most the product of the transverse lengths times $\cos72^\circ=u$. Lemma A3 places $x$ on a unit ring at $y$, so the absolute height $b$ of $v$ satisfies $0\le b\le H$. Hence

$$
\frac a2\le bH+\sqrt{1-b^2}\,Bu
\le H^2+B^2u=\frac12 .
$$

The middle expression is strictly increasing on $[0,H]$, since its derivative is $H-Bu\,b/\sqrt{1-b^2}\ge H(1-u)>0$, using $\sqrt{1-H^2}=B$. This contradicts $a>1$.

## Lemma A5. Some vertex has two off-axis ring neighbors

First suppose that $yz$ is an edge of the maximal unit ring at $x$ and that $z$ lies on $L_y$. Orient this axis toward $z$. By (A.3), $x$ has height $a/2$ at $y$ and is off-axis by Lemma A3, so $1/2<a/2\le H$. Maximality again implies (A.4) for all unit-ring heights. Rotating $x$ about $yz$ at $y$ gives a five-point set $P\subset X$ whose points are all at distance $1$ from both $y$ and $z$.

Suppose that $y$ is off $L_z$. If there were three unit rings at $z$, then the point $y$ would generate a fourth ring of distance at most $k$ at $z$, of radius $a>1$, contradicting Lemma A2. Thus there are at most two unit rings at $z$. Moreover, $P$ lies in a plane normal to $yz$, which is nonparallel to any plane normal to $L_z$. Each unit ring at $z$ contains at most two points of $P$ by the plane intersection argument of Lemma A3. Consequently at least one point $p\in P$ is axial at $z$.

Let $q$ be a vertex of $P$ two steps away from $p$. The axial height of the unit vector $q-z$ along the direction $p-z$ equals their dot product. Since the common height of the five points at $z$ along the direction toward $y$ is $a/2$, this dot product is

$$
(q-z)\cdot(p-z)=\left(\frac a2\right)^2+
\left(1-\left(\frac a2\right)^2\right)\cos144^\circ.
$$

As $(a/2)^2$ runs from $1/4$ to $H^2$, the expression increases from $(1-3c)/4>-0.36$ to $-u<-0.30$. Its absolute value is therefore less than $1/\sqrt5$ and less than $1$. The latter puts $q$ off $L_z$, and the former contradicts (A.4). Thus if a ring edge is axial at one end, it is axial at both.

At a given vertex the two incident edges of the pentagon are noncollinear, so at most one can be axial. If every vertex had one axial neighbor, the mutually axial edges would be a perfect matching of the five-cycle. A matching cannot cover an odd number of vertices. Hence there is a vertex $y$ for which both $z_+$ and $z_-$ are off $L_y$.

## Proposition A6. Every unit ring has side length one if the global minimum is one

Use the vertex $y$ supplied by Lemma A5. By Lemma A4, $z_+$ and $z_-$ belong to two different rings at distance $a$ from $y$. Along with the unit ring through $x$, this accounts for three rings at distance at most $k$. Lemma A2 permits no fourth such ring, so the unit ring at every center is unique. Orient $L_y$ by the unit vector $n$ with $v\cdot n=h\ge0$, and set $r=\sqrt{1-h^2}$. As this unique unit ring has side length $a$ by congruence, $a=kr$.

By (A.3), $|w_++w_-|=\sqrt{2-2u}=k$ and $(w_++w_-)\cdot v=a$. Thus the unit vector $(w_++w_-)/k$ has component $r$ along $v$ and perpendicular component of length $h$. The unit vector $n$ has component $h$ along $v$ and perpendicular component of length $r$. Their dot product is at least $rh-hr=0$, so the height of at least one of the two rings through $z_\pm$ is nonnegative. Denote this height by $t$ and the ring's cylindrical radius by $\rho$. Choose a closest-azimuth pair from that ring and the unit ring at $y$. Its dot product, computed with origin $y$, is at least $ht+r\rho c$ and at most $a^2/2$ by the global minimum distance. Consequently

$$
ht+r\rho c\le\frac{a^2}{2},\qquad
B\le\rho\le\frac{k^2r}{2c}<0.855r .
$$

Here $k^2/(2c)=(3\sqrt5-5)/2<0.855$. It follows that $r>0.994$, $h<0.11$, and $a>1.16$. The side length $b=k\rho$ of the selected ring satisfies $1\le b<1.006<a$. For explicit numerical checks, $2.236<\sqrt5<2.237$ and (A.2) give $B>0.8506$ and $k>1.175$. The sharper upper bound $\sqrt5<2.2361$ gives $k^2/(2c)<0.855$, and $\sqrt5>2.236$ gives $k<1.176$. Thus $0.855(0.994)<B$, $1-0.994^2<0.11^2$, $1.175(0.994)>1.16$, and $1.176(0.855)<1.006$.

If $b>1$, consider a vertex of the selected ring. Its two neighboring vertices are at distance $b$ and are noncollinear with it. At least one is off its chosen axis, and so generates an additional ring at distance $b<k<2R$. At this center, pointed congruence already supplies rings at distances $1,a,a$, contradicting Lemma A2.

If $b=1$, these same neighbors give two unit directions at angle $108^\circ$, whose dot product is $-u$. Two distinct axial directions have dot product $-1$. An axial direction and a direction from the unique unit ring give absolute dot product $h<0.11$. Two from that ring give dot product either $h^2+(1-h^2)u>0$ or $h^2+(1-h^2)\cos144^\circ<-0.7$, since $h<0.11$ and $\cos144^\circ=-c<-0.8$. These exhaust the unit shell and none gives $-u$. Both alternatives for $b$ are impossible. This excludes $a>1$, and Lemma A1 supplies the lower bound of $1$ on every ring side length.

# B. Unit-sided rings and the resulting icosahedra

Retain the normalization, chosen axes, and constants of Lemma A1. Throughout this chapter, assume that every unit ring has side length $1$. We study two cases. In the first, the global minimum distance is $1$. In the second, every point has exactly one neighbor at distance less than $1$. In the second case the relation of being at distance less than $1$ gives disjoint pairs. Pointed congruence makes their common length $b\in(0,1)$ independent of the pair, since $1\le 2R$.

## Lemma B1. The unit contact graph consists of one or two pentagon cycles and possibly an isolated pole

At $x$, form a graph on the points of $X$ at distance $1$ from $x$, with an edge between two such points when their mutual distance is $1$. Each unit ring has cylindrical radius $B$ and signed height either $H$ or $-H$. Its graph is a five-cycle, since its diagonals have length $\varphi=(1+\sqrt5)/2$.

Two distinct rings at the same height contain a closest-azimuth pair $y,y'$ at distance at most $2B\sin18^\circ<1$. This is impossible if the global minimum distance is $1$. In the pair case the edge $yy'$ has length $b$ and lies on $L_y$. The point $x$ is at unit distance from both $y$ and $y'$, so its axial coordinate at $y$ along $yy'$ equals $b/2<1/2$, as follows by subtracting the squared distances. Since $x$ is off $L_y$, it belongs to a unit ring at $y$, which would require absolute height $H>1/2$. Thus each signed height carries at most one ring in either case.

Points from opposite rings have mutual distance at least $2H>1$. In the pair case there cannot be two opposite rings. Indeed, the partner $y$ of $x$ lies on $L_x$, and if there were a ring on that side of $x$, each of its five points would be at distance $\sqrt{1+b^2-2bH}<1$ from $y$, since $b<1<2H$. That contradicts uniqueness of the partner of $y$.

A unit point on $L_x$ is a pole of the unit sphere at $x$. Its distance to a point of a same-side ring is $\sqrt{2-2H}<1$. Such a pole is prohibited in the minimum-distance case and would have at least five shorter neighbors in the pair case. Its distances to points of an opposite-side ring are $\sqrt{2+2H}>1$. Thus the graph consists of one or two disjoint five-cycles, with at most one isolated pole in the single-ring case. There is exactly one ring in the pair case. Pointed congruence preserves this graph and its number of rings and carries axis to axis, since the lines through the center normal to the planes of the five-cycles are exactly the chosen axes.

## Lemma B2. Each unit ring extends uniquely to a unit-edge regular icosahedron in $X$

Let $r_0$ and $i_0$ denote the circumradius and inradius of a regular icosahedron of edge length $1$, respectively. They satisfy

$$
r_0=\sqrt{\frac{5+\sqrt5}{8}},\qquad
i_0=\frac{\sqrt3(3+\sqrt5)}{12},\qquad
r_0^2-i_0^2=\frac13,\qquad 2r_0H=1 .
\tag{B.1}
$$

For an explicit model, place the center at the origin and the poles at $\pm r_0e_3$. With $\theta=72^\circ$ and $j\in\mathbb Z/5\mathbb Z$, the two sets of ring vertices are

$$
\begin{aligned}
v_j&=r_0\left(\frac2{\sqrt5}\cos(j\theta),\frac2{\sqrt5}\sin(j\theta),
-\frac1{\sqrt5}\right),\\
w_j&=r_0\left(\frac2{\sqrt5}\cos((j+\tfrac12)\theta),
\frac2{\sqrt5}\sin((j+\tfrac12)\theta),\frac1{\sqrt5}\right).
\end{aligned}
$$

The unit edges are the edges from each pole to the nearer ring, consecutive pairs within each ring, and the edges from $w_j$ to $v_j,v_{j+1}$. This can be checked by normalizing all twelve radial vectors to unit length. Distinct vectors have dot products $1/\sqrt5$, $-1/\sqrt5$, or $-1$, and the first value gives the listed edges of length $1$. The twenty triangles of unit edges are supporting faces. There are five faces at each pole and ten between the two rings. For any such triple of normalized radial vectors, their sum has dot product $1+2/\sqrt5$ with each vector of the triple and has dot product at most $3/\sqrt5$ with every other vertex. All twelve points are vertices, as they are distinct on a common sphere, and a convex polyhedron on twelve vertices has at most twenty faces by Euler's formula. Thus these are all the faces. Their circumradius in the face plane is $1/\sqrt3$, giving $i_0^2=r_0^2-1/3$ and the inradius in (B.1).

Given a unit ring at $x$, place the lower pole of the model at $x$ and the lower ring at the five given points. The offset from the pole to that ring is $r_0(1-1/\sqrt5)=H$, and the ring's cylindrical radius is $2r_0/\sqrt5=B$. Hence the model fits, and the center is at distance $r_0$ from $x$ along the axis toward the given ring. This determines its orientation up to symmetries preserving the same vertex set.

In the unit contact graph at $v_j$, the points $v_{j-1},x,v_{j+1}$ are already present and form a path with two edges, with $x$ as its middle vertex. By Lemma B1 the three points lie on one unit ring. Three consecutive vertices determine a regular pentagon uniquely because they span its plane, fix its circumcircle, and fix the step of $72^\circ$. This unit ring is therefore the corresponding model ring at $v_j$, so all the $w_j$ are in $X$. At $w_j$, the points $v_j,v_{j+1},w_{j+1}$ form another path of two edges in the unit contact graph. Its ring contains the upper pole of the model, giving the full icosahedron in $X$.

Call the resulting twelve-point vertex sets the icosahedra. At any vertex of one such icosahedron, the five incident unit edges give an entire cycle of that vertex's unit contact graph. Conversely, each cycle determines the unique icosahedron just constructed. Thus a point belongs to exactly as many icosahedra as it has unit rings. If two distinct icosahedra share a vertex, their centers lie on opposite sides of it along its axis, at distance $r_0$ from it, so their centers are at distance $2r_0$ from each other.

## Lemma B3. A lower bound for the distance between icosahedral centers

Let $O$ be the center of one icosahedron and let $t=|p-O|$. The convex hull of its vertices contains the ball of radius $i_0$ centered at $O$, so some vertex $v$ satisfies $(v-O)\cdot(p-O)/t\ge i_0$ when $t>0$. Therefore

$$
\min_v|p-v|^2\le r_0^2+t(t-2i_0)=(t-i_0)^2+\frac13.
\tag{B.2}
$$

The bound also holds at $t=0$. In particular, if $t\le 2i_0$ then the nearest vertex is at distance at most $r_0<1$. If all vertex distances are at least $s\ge1$, then $t\ge F(s)$, where

$$
F(s)=i_0+\sqrt{s^2-\frac13}.
\tag{B.3}
$$

Indeed, the other solution branch is $t\le i_0-\sqrt{s^2-1/3}<0$, because $s\ge1>r_0$. If all distances between a vertex of one icosahedron and a vertex of another are at least $d\ge1$, first apply (B.3) to each vertex of the first with respect to the second. Then apply (B.3) to the second center with respect to the first icosahedron. This gives a separation of at least $F(F(d))$ between the centers.

For later use,

$$
F(F(d))>d+1.217\qquad(d\ge1).
\tag{B.4}
$$

In fact $F(s)-s=i_0-(1/3)/(s+\sqrt{s^2-1/3})$ is positive and increasing for $s\ge1$. The difference $F(F(d))-d$ is the sum of that excess at $F(d)$ and at $d$, so it is increasing on this interval. At $d=1$, use $i_0>0.7557$, $\sqrt{2/3}>0.8164$, and $1.5721^2-1/3>1.4613^2$. They give $F(1)>1.5721$ and $F(F(1))>0.7557+1.4613=2.217$. The first bound follows from $\sqrt3>1.732$ and $\sqrt5>2.236$ in (B.1). The other two follow by squaring and clearing denominators.

## Lemma B4. A uniform radial center step produces a close pair of centers

Suppose there is a common step length $s>0$ such that from the center of any of these icosahedra one can step in each of its twelve unit vertex directions to another center, and at the arrival icosahedron the backward direction is also a vertex direction. Take one step from $O$ to $A=O+s e$, with $|e|=1$. The steps from $O$ in directions of dot product $1/\sqrt5$ with $e$ give a five-point ring of centers. The steps from $A$ in the directions of dot product $-1/\sqrt5$ with $e$ give another. The two axial levels differ by $(1-2/\sqrt5)s>0$ and both cylindrical radii are $2s/\sqrt5$, by the model in Lemma B2. Take one center from each ring at azimuthal separation at most $36^\circ$. Their distance $D$ satisfies

$$
D\le\kappa s,\qquad
\kappa^2=\left(1-\frac2{\sqrt5}\right)^2+
\frac{16}{5}\sin^218^\circ
=3-\frac65\sqrt5<0.57^2 .
\tag{B.5}
$$

Indeed $\sqrt5>2.23$ gives $\kappa^2<0.324<0.57^2$. The positive difference of axial levels makes the two centers distinct.

## Lemma B5. Double rings, mutually axial nearest contacts, and short pairs are impossible

**Double rings.** Each vertex is shared by two icosahedra, with the same line from one center to the vertex and on to the other center. Lemma B4 applies with $s=2r_0$. It yields two centers at distance $D<1.14<2i_0$ and $D<2r_0$. These two icosahedra cannot share a vertex by Lemma B2. Apply (B.2) first to one center with respect to the other icosahedron, to obtain a vertex at distance at most $r_0$ from that center, and then to this vertex with respect to the first icosahedron. This is legitimate since $r_0<1<2i_0$ and gives two distinct vertices at distance at most $r_0<1$. Double rings occur only in the global-minimum case of Lemma B1, so this is a contradiction.

**Mutually axial nearest contacts.** Suppose that each point is in a single icosahedron, all distances across different icosahedra are at least $d\ge1$, and each vertex is paired to an external vertex at distance $d$ along its outward radial direction, with reciprocity at the other end. Lemma B4 applies with $s=2r_0+d$, yielding two centers at distance

$$
D<0.57(d+2)<d+1.217<F(F(d)).
$$

The second inequality holds for all $d\ge1$. This contradicts Lemma B3. This also excludes an isolated unit pole in the single-ring, global-minimum case. In the unit contact graph an isolated pole is the endpoint of an edge with no common unit neighbor, so it corresponds to an isolated vertex of the contact graph at the other endpoint too. Lemma B1 places each pole opposite its ring, which is the outward direction, and congruence provides such a contact at every vertex if one exists. Since each point belongs to a unique icosahedron, the pole is an external vertex.

**Short pairs.** If each point has a partner at distance $b<1$, Lemma B1 gives single rings. At $x$, write $e$ for its outward unit radial direction. The short edge $xy$ lies on the axes at both endpoints. If $y=x-be$, each of the five ring vertices $p$ at $x$ would satisfy $|y-p|^2=1+b^2-2bH<1$, giving $y$ more than one short neighbor. Thus $y=x+be$, and the same argument at $y$ puts $x$ on its outward ray. These edges are external, since two distinct vertices of the same icosahedron are always at distance at least $1$. They provide all the center steps of Lemma B4 with $s=2r_0+b$. The two centers it produces have distance strictly less than $s$, so there is no short pair between the two icosahedra, since any short pair gives center distance exactly $s$. Their vertex distances are consequently all at least $1$. Lemma B3 gives $D\ge F(F(1))>2.217$, while (B.5) gives $D<0.57(2r_0+b)<1.71$. This is impossible.

## Lemma B6. Nearest external contacts for single rings

It remains to treat the global-minimum case with one unit ring at every point. Write $P_x$ for the unique icosahedron containing $x$. The minimum distance $d$ between points in distinct icosahedra is attained and is at most $2R$. Indeed, the graph on $X$ with edges of length at most $2R$ is connected. The closed $R$-balls meeting a segment between two sites form a finite cover of the segment. Their intersections with the segment have a connected intersection graph by connectedness of the segment, so one can move between the sites through intersecting balls, whose centers have distance at most $2R$. Since each icosahedron is finite and $X$ is infinite, there is an edge joining distinct icosahedra. At its endpoint the minimum external distance is therefore attained in its closed $2R$ cluster. Any pointed cluster isometry transports its unit ring to the ring at the other center and, by Lemma B2, carries its canonically determined icosahedron to that at the other center. Thus it transports the in-cluster minimum external distance, which is the global minimum at every site. The same argument transports the axial and off-axis portions of the set of nearest external neighbors.

An external contact at distance $1$ must be an isolated pole, since every point of a unit ring at $x$ belongs to $P_x$. That case was excluded in Lemma B5. Hence $d>1$. For an external edge $xy$ of length $d$, let $e$ be the outward unit radial direction at $x$ and let $t=(y-x)\cdot e/d$. The unit ring at $x$ has height $-H$ along $e$ and cylindrical radius $B$. Take a vertex $p$ in it with azimuth within $36^\circ$ of $y-x$, allowing any $p$ if $y-x$ is axial. Since $p\in P_x$ and $y\notin P_x$, $|y-p|\ge d$, giving

$$
g(t):=Bc\sqrt{1-t^2}-Ht\le\frac1{2d}.
\tag{B.6}
$$

On $[-1,0]$ the function $g$ is concave and its endpoint values $H$ and $Bc$ are both greater than $1/2$. Therefore $t>0$. In particular an axial nearest exterior contact is outward.

If the contact $xy$ is off-axis at $x$, rotating $y$ about $L_x$ gives five distinct nearest external neighbors of $x$. They remain external because the rotation preserves $P_x$. The vertices of any other icosahedron at distance $d$ from $x$ are all its nearest vertices to $x$. For that icosahedron's center $O'$, being nearest is equivalent to maximizing $(x-O')\cdot(v-O')$ on its vertex set. The functional is nonzero, since $x=O'$ would give distance $r_0<1$ to its vertices. Thus these nearest vertices lie in one proper face, which contains at most three vertices, at pairwise distance $1$ if two or more occur.

Let $a$ be the side length of the five-point orbit of $y$ about $x$. If $a<d$, consecutive orbit points belong to the same external icosahedron by the definition of $d$. It would then contain all five nearest neighbors of $x$, which is impossible by the support-face argument. So $a\ge d>1$. Since the distances between the five points are at least $a$, no two are from the same external icosahedron. The relation $a=kd\sqrt{1-t^2}$ now gives $0<t\le H$. On $[0,H]$, $g$ decreases, and (A.2) gives $g(H)=B^2c-H^2=u$. In particular if any off-axis contact exists, then

$$
1<d\le\frac1{2u}=\varphi .
\tag{B.7}
$$

## Lemma B7. Five external neighbors can be chosen with off-axis contacts at their ends

If only axial contacts occur, all edges of length $d$ between different icosahedra are axial at both endpoints by congruence, and they are outward at both endpoints by Lemma B6. Each vertex has exactly one such contact, since an outward axial point at distance $d$ is unique. Lemma B5 excludes this case. If only off-axis contacts occur, use any of the five-point orbits from Lemma B6. All five are off-axis at their respective endpoints, and belong to distinct external icosahedra.

In the mixed case each point has one outward axial nearest external contact and also an off-axis orbit. Direct an arrow from each point to its unique axial neighbor at length $d$. Some point $x$ has at most one incoming arrow. To prove this, write $N_T=|X\cap\overline B(0,T)|$. Covering the ball of radius $T-R$ by the $R$-balls of these sites yields $N_T\ge C T^3$ for a constant $C>0$ and sufficiently large $T$. Also $N_{T+d}-N_T=O(T^2)$, by placing disjoint open balls of radius $1/2$ about the points of the annulus and comparing volumes in the annulus enlarged by $1/2$. If every point had at least two incoming arrows, then $2N_T\le N_{T+d}$, because all arrows into the ball of radius $T$ start in the ball of radius $T+d$, and each site emits just one. The two estimates contradict this as $T$ tends to infinity.

At the chosen $x$ take one off-axis orbit at distance $d$ and the axial neighbor $z$ at distance $d$. These six points belong to different icosahedra. The five orbit points already do so by Lemma B6. If one belonged to the same icosahedron as $z$, both would be in the supporting face of its vertices nearest to $x$, so their distance would be $1$. Rotation about $L_x$ fixes $z$, making its distance to each orbit point $1<d$. This would force all six into the same icosahedron, contradicting the proper-face bound of three nearest vertices. Since at most one of these six vertices points to $x$ along its axis, at least five have off-axis contacts at their respective ends. Thus in either surviving case there exist five distinct nearest external neighbors $y_0,\ldots,y_4$ of $x$, belonging to different icosahedra, for which $x$ is off the axis at each $y_j$.

## Proposition B8. The five external centers cannot have the required separation

Retain $x$ and $y_0,\ldots,y_4$ from Lemma B7. Let $D_j$ be the center of $P_{y_j}$, let $O=x-r_0e$ be the center of $P_x$ with $e$ the outward radial direction at $x$, and let $e_j$ be the outward radial direction at $y_j$. By Lemma B6 applied at $y_j$,

$$
0<\frac{(x-y_j)\cdot e_j}{d}\le H .
$$

Consequently, with $W=\sqrt{d^2+d+r_0^2}$,

$$
|D_j-x|^2
=|y_j-r_0e_j-x|^2
\le d^2+r_0^2+2r_0dH=W^2 .
\tag{B.8}
$$

Every pair among the six centers $O,D_0,\ldots,D_4$ is separated by at least $M=F(F(d))$, by Lemma B3. Expanding $|D_j-O|^2$ gives

$$
(D_j-x)\cdot e\ge\frac{M^2-W^2-r_0^2}{2r_0}>0.33W .
\tag{B.9}
$$

For the strict inequality, (B.1) gives $r_0^2<0.905$ and $r_0<0.952$, by $\sqrt5<2.24$. It follows that $W<d+0.705$, since the difference of the squared bounds is greater than or equal to $0.41d+0.705^2-0.905>0$ for $d\ge1$. By (B.4),

$$
\begin{aligned}
M^2-W^2-r_0^2
&>(d+1.217)^2-(d+0.705)^2-0.905\\
&=1.024d+0.079064\\
&>0.66\cdot0.952(d+0.705)>0.66r_0W .
\end{aligned}
$$

The middle strict inequality follows by comparing the coefficients of $d$ and then checking the difference at $d=1$.

Among the five vectors $D_j-x$, two have azimuthal separation at most $72^\circ$ around $e$. A vector parallel to $e$ may be assigned any azimuth. By (B.8)–(B.9) their inclinations $\alpha,\beta$ from $e$ are in $[0,\arccos(0.33)]$. The dot product of their unit directions is at least

$$
\cos\alpha\cos\beta+u\sin\alpha\sin\beta\ge u .
$$

To verify the second inequality, the expression is nonnegative and separately concave in $\alpha,\beta$, since the second derivative with respect to either variable is the negative of the expression. Its minimum is therefore bounded below by the least of the four corner values $1$, $0.33$, $0.33$, and $0.33^2+(1-0.33^2)u$, all at least $u$. The squared distance between the two centers is then at most $\max\{W^2,2(1-u)W^2\}=k^2W^2$. Indeed, for lengths $s,t\in[0,W]$, the bound $s^2+t^2-2ust$ is separately convex, so its maximum is attained at a corner.

This pair of distinct centers therefore has distance at most $kW$, but

$$
kW<1.176(d+0.705)<d+1.217<M.
$$

For the first bound use $k<1.176$ and $W<d+0.705$. For the second, subtract $1.176(d+0.705)$ from $d+1.217$ to obtain $0.38792-0.176d>0$ by $d\le\varphi<1.619$. This contradicts the center separation $M$ and completes the exclusion of the global-minimum case. Together with Lemma B5, it also completes the exclusion of the short-pair case when all unit rings have side length $1$.

# C. Short edges in both axial directions

## Theorem C1. Exclusion of two-sided short edges

Let $X\subset\mathbb R^3$ be a Delone set of covering radius $R$. Suppose that the closed clusters $X\cap\overline B(x,2R)$ are congruent by isometries taking center to center, and that each cluster admits a rotation of order five about its center. Transport one choice of fivefold axis in a reference cluster to an axis $L_x$ at each $x$. The distance from the center to the nearest point off its axis is then independent of the center. It is at most $2R$ since the cluster spans space. Indeed, the Voronoi cell is bounded and each of its facet neighbors is at distance at most $2R$.

Scale this common distance to $1$. Call a segment joining distinct points of $X$ **short** if its length is strictly less than $1$. The endpoints of every short segment lie on each other's axes. Put

$$
E_x=\{y\in X\setminus L_x: |y-x|=1\}.
$$

The five-point orbits in $E_x$ under rotation through $72^\circ$ are the **unit rings** at $x$. For a unit vector $n_x$ along $L_x$, the height of a ring is the common value of $n_x\cdot(y-x)$ on that ring. Reversing $n_x$ preserves all absolute heights. As in Lemma A1, we use

$$
u=\cos72^\circ=\frac{\sqrt5-1}{4},\qquad s=\sin72^\circ,\qquad
B=\frac1{2\sin36^\circ},\qquad H=\sqrt{1-B^2}.
$$

**Claim.** No point of $X$ has a short neighbor on each of the two open rays of its axis.

We prove the theorem allowing different nearest-neighbor distances on the two rays. Lemmas C4–C9 concern the geometry of two incident rings and will also be used in Chapter G.

## Lemma C2. The point sequences on the axes

If some point has a short neighbor on each open axial ray, $X$ splits into doubly infinite sequences on pairwise disjoint lines. Consecutive gaps on every line alternate between the same two numbers $0<h\le g<1$. Distinct sequences have mutual point distances at least $1$. If $y\in E_x$, then $x\in E_y$, and the absolute height of $y$ at $x$ is at most $g/2$.

**Proof.** All short neighbors of a center lie on its chosen axis. As soon as any exist, they determine that line uniquely. Any fivefold rotation preserving this nonempty collinear set and fixing the center must have this line as its axis. Thus cluster congruence transports the two rays as an unordered pair. The closest points on the two rays at every center have the same unordered pair of distances $\{h,g\}$, counted with multiplicity.

Starting at any point, proceed in each direction to the nearest point on that ray. Every step is short, so the axis at the new point is the same line. The step just taken is the nearest gap on the ray pointing back. This proves alternation, including the possibility $h=g$. The lower bound $h>0$ gives unbounded extent in both directions. The construction by consecutive neighbors leaves no further point on this line between successive terms.

Every location on a supporting line is at distance at most $g/2$ from a term of its sequence. If two supporting lines met, choose a term on each within $g/2$ of their intersection. They would coincide or be at distance at most $g<1$, forcing their axes to coincide. Thus distinct lines are disjoint. A short edge always lies on one supporting line, giving the claimed separation between sequences.

In particular, $y\in E_x$ places $x,y$ on different lines, so $x\in E_y$. Let $a$ be the absolute height of $y$ at $x$ and take the next step of length $p$ on $L_x$ towards the projection of $y$, using either ray if the projection is $x$. The new point is at distance at least $1$ from $y$. Hence

$$
1\le 1+p^2-2pa,\qquad a\le p/2\le g/2<1/2.
\tag{C.1}
$$

## Lemma C3. The number and separation of unit rings

Under the assumptions of Lemma C2, there are one or two unit rings at each center. No two points of $E_x$ form a short edge. In the two-ring case the heights have opposite signs, both absolute heights exceed $0.32$, and $h>0.64$.

**Proof.** The horizontal radius of each ring is at least $\sqrt{3/4}$ by (C.1), so its side is at least $\sqrt3\sin36^\circ>1$. Two rings in the same closed hemisphere have vertices of azimuthal difference at most $36^\circ$ and hence unit vectors of inner product at least $(3/4)\cos36^\circ>1/2$. These vertices are at distance less than $1$. Rotating this pair gives a matching of the two rings. Each point of $E_x$ has at most one short neighbor in $E_x$, since all such neighbors lie on its axis and a line meets a sphere in at most two points.

If the distances between two rings are all at least $1$, their heights therefore have opposite signs. Both absolute heights must exceed $0.32$. Otherwise a pair of closest azimuths would give an inner product at least

$$
\sqrt{1-0.32^2}\sqrt{3/4}\cos36^\circ-0.32/2>1/2.
$$

Suppose there are at least three rings. Two in the same closed hemisphere have already been matched, so every other ring is separated by at least $1$ from each of those two. The preceding argument bounds all absolute heights below by $0.32$. For the two matched rings, the heights now differ by at most $0.18$, and the horizontal radii differ by less than $0.082$, since both radii lie between $\sqrt{3/4}$ and $\sqrt{1-0.32^2}$. A matched pair $y,z$ chosen at closest azimuths satisfies

$$
|y-z|^2\le 0.18^2+0.082^2+2(1-0.32^2)(1-\cos36^\circ)<0.64^2.
$$

The segment $yz$ lies on $L_y$. As $x$ is equidistant from $y$ and $z$, the absolute height of $x\in E_y$ is $|y-z|/2<0.32$. Congruence transports the multiset of absolute heights to every center, giving a contradiction.

Suppose next that exactly two rings occur and contain a short pair between them. The five pairs all have the same length $q<1$, and this length is common to every center by congruence. For each $y\in E_x$, the point $x\in E_y$ has a partner on $L_x$ at distance $q$ from $x$. Equidistance of $y$ from this pair gives absolute height $q/2$ for $y$ at $x$. Thus both rings at $x$ have absolute height $q/2$.

If the heights are equal, the five supporting lines of the pairs lie in one horizontal plane, with directions differing successively by $72^\circ$. Two of the lines intersect, contrary to Lemma C2. If the heights have opposite signs, the height difference of each pair is already $q$. The points in each pair are vertically aligned. With $L_x$ vertical, write

$$
x=0,\quad y=(r,0,q/2),\quad z=(ru,rs,q/2),\quad r^2=1-q^2/4.
$$

Both $L_y$ and $L_z$ are vertical. Rotating $x$ about $L_y$ in the appropriate direction gives $w=(r(1-u),rs,0)\in X$. But $w-z=(r(1-2u),0,-q/2)$ has length strictly between $0$ and $1$ and is not vertical. This contradicts the axiality of short edges.

These arguments give all the assertions except the bound on $h$. In the two-ring case the ring on the side of the gap $h$ has absolute height greater than $0.32$. Apply (C.1) with $p=h$.

## Lemma C4. Coordinates at a unit edge

For Lemmas C4–C9 we use the following common hypotheses. The sets $E_x$ have one or two unit rings with a common multiset of absolute heights, and $y\in E_x$ implies $x\in E_y$. Short edges lie on the axes at both endpoints. Fix a unit ring at $x$ of least absolute height $a$. We allow the wider range

$$
0\le a<H,\qquad a\le b\le H,
$$

where $b$ is the absolute height of $x$ at a variable vertex $y$ of the chosen ring. In the present chapter Lemmas C2 and C3 give these hypotheses with $b<1/2$. No spacing along the axes is assumed in Lemmas C4–C9.

For $0\le t\le H$ define

$$
\begin{aligned}
r_t&=\sqrt{1-t^2},& U_t&=u+(1-u)t^2,\\
P_t&=\sqrt{1-U_t^2},& k_t&=1-2U_t,\\
\cos\theta_t&=t\sqrt{\frac{1-u}{1+U_t}},& 0&<\theta_t\le\pi/2 .
\end{aligned}
$$

The squared side length at absolute height $t$ is $2-2U_t=1+k_t$. We have $U_H=1/2$, so $k_a>0$ and $k_b\ge0$. Since $t^2/(1+U_t)$ is increasing, $\theta_b\le\theta_a$. Also $\cos^2\theta_H<\cos^2(3\pi/8)=(2-\sqrt2)/4$, whence

$$
67.5^\circ<\theta_b\le\theta_a\le90^\circ.
\tag{C.2}
$$

Let $z_+,z_-$ be the two neighbors of $y$ on the ring at $x$, and $w_+,w_-$ the two neighbors of $x$ on the ring through $x$ at $y$. Orient the axes so that $n_x\cdot(y-x)=a$ and $n_y\cdot(x-y)=b$, choosing either direction when the height vanishes.

In cylindrical coordinates with origin $x$, longitudinal unit vector $y-x$ and azimuth zero given by the transverse projection of $n_x$, the points can be labeled as follows. Choose the sense of azimuth so that the projection of $n_y$ has azimuth $\psi\in[0,\pi]$.

| Point | Longitudinal coordinate | Transverse radius | Azimuth |
|---|---:|---:|---:|
| $z_\pm$ | $U_a$ | $P_a$ | $\pm\theta_a$ |
| $w_\pm$ | $1-U_b$ | $P_b$ | $\psi\pm\theta_b$ |

In particular the two rows are disjoint. Their projections at $y$ satisfy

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

**Proof.** The unit vectors $z_\pm-x$ make inner product $a^2+(1-a^2)u=U_a$ with $y-x$. Their heights at $x$ give $a=aU_a+r_aP_a\cos\theta_a$, using $1-U_a=(1-u)r_a^2$. This fixes the two azimuths, which are distinct. Interchanging the centers gives the second row, since the transverse plane is unchanged and the longitudinal direction is reversed. We have $U_a<1/2\le 1-U_b$. The components of $n_y$ are $-b$ in the longitudinal direction and $r_b$ in azimuth $\psi$. Taking inner products gives (C.3). Averaging and using $a r_b/r_a\le b$ gives (C.4).

Draw a directed edge $y\to z$ on the chosen pentagon at $x$ if $z$ is one of $z_\pm$ and some $w\in\{w_+,w_-\}$ satisfies $|w-z|<1$. In Chapter C this $w$ is unique. Otherwise $w_+$ and $w_-$ would both lie on $L_z$, hence on the same supporting line. Their separation as two intersections of that line with the unit sphere about $y$ would be twice the absolute height of $y$ at $w_+$, strictly less than $1$ by (C.1). Their separation on the same unit ring is greater than $1$. In Chapter G uniqueness follows directly from the unique short neighbor.

## Lemma C5. Projection and direction of an outgoing edge

If $y$ has no outgoing edge, at least one of $z_+,z_-$ satisfies

$$
T=n_y\cdot(z-y)\ge b(1-U_a)+r_bP_a\sin\delta
\ge 0.849P_a+0.24b,\qquad
\cos\delta=\frac{(1-U_a)(1-U_b)}{P_aP_b},\quad 0<\delta<\pi/2.
\tag{C.5}
$$

If $y$ has exactly one outgoing edge, it points to $z_+$ and $T_+>T_-$.

**Proof.** In the absence of an outgoing edge all four distances between the rows of the table are at least $1$. For an azimuth difference $\Delta$ the squared distance is

$$
(1-U_a-U_b)^2+P_a^2+P_b^2-2P_aP_b\cos\Delta.
$$

Thus each cross-row angular separation on the circle is at least $\delta$. Since $\cos\delta\le(1-u)/(1+u)$, we have $\sin\delta>0.849$ and $\delta>54^\circ$. The two $w$ directions divide the circle into arcs of lengths $2\theta_b$ and $2\pi-2\theta_b$. Removing an angular distance $\delta$ at both ends leaves each available arc of length less than $360^\circ-135^\circ-108^\circ=117^\circ$, if nonempty. The two $z$ directions are more than $135^\circ$ apart. Consequently one lies in each arc. In the arc centered at $\psi$ its angular distance to $\psi$ is at most $\theta_b-\delta\le\pi/2-\delta$. This also covers two semicircles. Formula (C.3) gives the first inequality of (C.5). For the second use

$$
1-r_b=\frac{b^2}{1+r_b}\le\frac{H}{1+B}b<0.285b\quad (b>0)
$$

and $1-U_a>1/2$, $P_a\le1$, $1/2-0.849\cdot0.285>0.24$. At $b=0$ the loss $1-r_b$ vanishes.

For the last assertion compare the two pairs of azimuth differences by

$$
\cos(\psi-\theta_a\pm\theta_b)-\cos(\psi+\theta_a\mp\theta_b)
=2\sin\psi\sin(\theta_a\mp\theta_b)\ge0.
$$

Both choices of sign give a nonnegative difference by (C.2). A short cross-row distance at $z_-$ thus forces one at $z_+$. If $\sin\psi=0$ the two comparisons are equalities. A unique outgoing edge therefore requires $\sin\psi>0$, and (C.3) gives $T_+-T_-=2r_bP_a\sin\psi\sin\theta_a>0$.

## Lemma C6. The equatorial case

Suppose every center has just one unit ring, of height $0$. The chosen pentagon cannot have an outgoing edge at every vertex.

**Proof.** Take $x=0$ with vertical axis, $y=(1,0,0)$ and $z=(u,s,0)$ one of its two neighbors on the ring. Put $c_y=|n_x\cdot n_y|$. Since $x\in E_y$, the axis at $y$ is perpendicular to $y$. The two neighbors of $x$ on the ring at $y$ are of the form $(1-u,\pm sc_y,\pm s\sqrt{1-c_y^2})$ with the two transverse vectors opposite. Thus the four cross-row squared distances are the two values

$$
(1-2u)^2+2s^2(1\pm c_y),
$$

each attained twice. If there is an outgoing edge, one can take $w=(1-u,sc_y,\pm s\sqrt{1-c_y^2})$ with $0<|w-z|<1$. The vector $w-z$ lies along $L_z$. Since $x\in E_z$, it is perpendicular to $z$. Taking the inner product yields

$$
c_y=1-\frac{u(1-2u)}{s^2}\in(0.869,0.870),\qquad
|w-z|^2=1-2u.
$$

Its vertical component now gives

$$
|n_x\cdot n_z|=\frac{s\sqrt{1-c_y^2}}{\sqrt{1-2u}}\in(0.759,0.761).
$$

An outgoing edge at $z$ would put this same number in $(0.869,0.870)$ by the calculation at $y$.

## Lemma C7. Projections of incoming edges

Let $a>0$ and $y\to z$ with witness $w$. Write $c$ for the absolute height of $x$ at $z$, choose $n_z\cdot(x-z)=c$, and set $w-z=\varepsilon\ell n_z$ with $\ell=|w-z|\in(0,1)$ and $\varepsilon\in\{-1,1\}$. Then

$$
\ell^2-2\varepsilon c\ell=k_b,\qquad
\ell=\sqrt{k_b+c^2}+\varepsilon c,\qquad
n_z\cdot(y-z)=\varepsilon\frac{k_a+\ell^2}{2\ell}.
\tag{C.6}
$$

For $\varepsilon=+1$ and $c<1/2$, this last projection strictly exceeds the mean of the projections of the two ring neighbors at $z$. For a single ring at each center, the indegree of each vertex is at most one, provided every positive-sign edge has $c<1/2$.

**Proof.** The squared distances from $x$ to $w,z$ are respectively $1+k_b,1$. Those from $y$ to $z,w$ are $1+k_a,1$. Subtraction gives the two projection identities. The quadratic has just the displayed positive root when $k_b>0$. When $k_b=0$ the only possible positive root is $2c$ for the positive sign. In the latter sign case, for any $k_b\ge0$,

$$
n_z\cdot(y-z)=c+\frac{k_a+k_b}{2\ell}>c(1+k_a)
\quad\text{if } c<1/2.
\tag{C.7}
$$

Indeed $k_a>0$ and $1/(2\ell)>1/2$. Apply (C.4) at $z$ with $c$ in place of $b$ to obtain the mean bound.

With a single ring we have $a=b=c$. Set $D=\sqrt{k_a+a^2}=\sqrt{1-2u}\,r_a$. Formula (C.6) shows that the incoming projection is $+D$ or $-D$ according to the sign. Two positive projections violate (C.7) and two negative ones violate the nonnegative mean in (C.4). Opposite signs give mean zero, which forces $\psi=\pi$ in (C.4) at $z$ since $a=c>0$. Then (C.3) makes the two projections equal, a contradiction.

## Lemma C8. The directed pentagon

Suppose $a>0$, each vertex has at least one outgoing edge, and every positive-sign edge has $c<1/2$ in the notation of Lemma C7. If there are two rings, suppose also that every edge has positive sign. Then the only remaining possibility is a single ring with all edges of negative sign forming a directed five-cycle.

**Proof.** In the two-ring case every incoming projection exceeds the mean at the target by (C.7), so there is at most one incoming edge there. In the one-ring case use Lemma C7. The sum of indegrees equals the sum of outdegrees. Thus each vertex has exactly one of each. The resulting permutation consists of cycles along the sides of a pentagon. Two-cycles alone cannot cover five vertices, and the only simple cycle of length greater than two in the pentagon graph has length five. Hence the arrows run around the whole pentagon in one direction. At each vertex the incoming edge comes from the neighbor opposite the outgoing choice. By Lemma C5 this source has projection strictly below the mean. This excludes every positive sign by (C.7) and hence excludes the two-ring case.

## Lemma C9. The negative root

The remaining possibility in Lemma C8 is impossible.

**Proof.** Use the abbreviations

$$
r=r_a,\quad P=P_a,\quad U=U_a,\quad k=k_a,\quad
\theta=\theta_a,\quad \eta=\sqrt{1-2u},\quad D=\eta r.
$$

All witness distances are $\ell=D-a>0$ by (C.6). At $y$ the outgoing edge goes to $z_+$ and the incoming edge comes from $z_-$. The pairs $(z_+,w_+)$ and $(z_-,w_-)$ have equal distances since $a=b$. Thus the short pair giving the unique outgoing edge must be $(z_+,w_-)$. Its longitudinal separation is $k$ and its transverse radii are $P$. Consequently

$$
\psi=2\theta\pm\gamma\pmod{2\pi},\qquad
2P\sin(\gamma/2)=\sqrt{\ell^2-k^2},\qquad 0\le\gamma\le\pi.
$$

Put $\lambda=\pi/2-\theta$. We have $a(1-U)=rP\sin\lambda$. By (C.3) the projection of the source of the incoming edge is

$$
T_-=rP\{\sin\lambda+\cos(3\theta\pm\gamma)\}
\ge rP\{\sin\lambda-\sin(3\lambda+\gamma)\}.
$$

Indeed $\cos(3\theta\pm\gamma)=-\sin(3\lambda\mp\gamma)$, and $\sin(3\lambda+\gamma)-\sin(3\lambda-\gamma)=2\cos(3\lambda)\sin\gamma\ge0$ by (C.2). The difference-of-sines identity also gives

$$
\sin(3\lambda+\gamma)-\sin\lambda
=2\cos(2\lambda+\gamma/2)\sin(\lambda+\gamma/2)
\le 2\{\sin\lambda+\sin(\gamma/2)\}.
$$

Here $0\le\lambda+\gamma/2<\pi$. Using $k=(D-a)(D+a)$ and $\ell=D-a$ we obtain

$$
\begin{aligned}
2P\{\sin\lambda+\sin(\gamma/2)\}
&=(1+\eta^2)ar+(D-a)\sqrt{1-(D+a)^2}\\
&<(1+\eta^2)ar+(D-a)(r-\eta a)=\eta.
\end{aligned}
$$

The radical is real because $\ell\ge k$ implies $D+a\le1$. The strict inequality follows from $(D+a)^2+(r-\eta a)^2=1+\eta^2$ and $r-\eta a\ge B-\eta H>0$. The final equality follows by expanding $D=\eta r$ and using $a^2+r^2=1$. Thus $T_->-r\eta=-D$, contradicting the required projection $-D$ in Lemma C7.

## Lemma C10. Existence of outgoing edges on the axial sequences

Under the hypotheses of Lemmas C2 and C3, every vertex of the chosen ring has an outgoing edge.

**Proof.** If $y$ had none, choose $z$ from Lemma C5. The point $z$ cannot lie on $L_y$, since in that case

$$
b=\frac{1-U_a}{|z-y|}=\sqrt{(1-U_a)/2}>1/2,
$$

contrary to (C.1). Therefore the distance from $z$ to every point of the sequence on $L_y$ is at least $1$. Some term lies within $g/2$ of the orthogonal projection of $z$ onto that line. With $T$ from (C.5) this gives

$$
1\le |z-y|^2-T^2+g^2/4,\qquad
T^2\le k_a+g^2/4<1-2U_a+1/4 .
$$

But (C.5) gives $T^2\ge0.849^2(1-U_a^2)$. The difference $0.849^2(1-U^2)-(1-2U+1/4)$ is positive at $U=0.309$ and increasing up to $U=1/2$, a contradiction.

## Proof of Theorem C1

**Proof.** By Lemma C10 every vertex has an outgoing edge. If $a=0$, Lemma C3 forces a single equatorial ring, excluded by Lemma C6. If $a>0$, all heights are less than $1/2$ in absolute value by (C.1). In the two-ring case a negative-sign edge would satisfy

$$
h\le\ell=\sqrt{k_b+c^2}-c<\sqrt{k_b}\le\sqrt{1-2u}<0.619,
$$

contrary to Lemma C3. Here $\ell\ge h$ follows from the minimum gap on a supporting line. Lemmas C8 and C9 now exclude both ring counts. This proves Theorem C1 for equal as well as alternating gaps.

# D. Visibility of unit-ring sides

Throughout Chapters D and E, let $X\subset\mathbb R^3$ be a Delone set of covering radius $R$. Its centered closed $2R$-clusters are congruent and each admits a rotation of order five. Normalize the closest off-axis distance to $1$ as in Lemma A1, so $1\le 2R$. Suppose each point has exactly one neighbor at distance less than $1$. This neighbor, called its **partner**, is in the closed $2R$-cluster, so centered congruence gives a common partner distance $h\in(0,1)$. Partnership is reciprocal and partitions $X$ into two-point sets, called **dimers**. Points in different dimers are at distance at least $1$. The fivefold axis at a point is unique because every rotation of order five there fixes its partner. A **unit ring** is an orbit of five off-axis points at distance $1$ from the center. Write

$$
A=2R,\qquad k=2\sin36^\circ,\qquad
B=\frac1k,\qquad H=\sqrt{1-B^2},\qquad c=\cos36^\circ .
$$

## Lemma D1. The Voronoi lower bound

Under the isolated-dimer hypothesis, $A\ge 2/\sqrt3$.

**Proof.** The Voronoi cell of $x\in X$ is the intersection of its nearest-site half-spaces. It is contained in $\overline B(x,R)$ by the covering property and contains an open ball about $x$ by uniform discreteness. This cell is a polytope. Indeed, fixing $L>R$, every point on $\partial B(x,L)$ is closer to some site within distance $L+R<2L$ of $x$ than to $x$. The finitely many inequalities from sites within $2L$ therefore define a convex intersection contained in $B(x,L)$. Sites farther than $2L$ impose no further inequalities there.

Choose an edge of one such cell. Its relative interior has at least three common nearest sites, including the cell's defining site, because the active constraints have rank at least two. These sites remain nearest at both endpoints by continuity. At each endpoint, there are at least four nearest sites affinely spanning $\mathbb R^3$, since the active constraints at a vertex have rank three.

Suppose every Voronoi vertex has nearest sites from at most two dimers. Then the nearest sites at either endpoint of the chosen edge consist of exactly two complete dimers. The two endpoints have at least three nearest sites in common. Those three sites already determine both dimers, so both endpoints are equidistant from the same four affinely independent sites. The circumcenter of four affinely independent points is unique, contrary to the endpoints being distinct.

Hence some Voronoi vertex $v$ has three nearest sites $p_1,p_2,p_3$ from different dimers. The three pair distances are at least $1$, while $|p_j-v|\le R$. With centroid $\bar p$, the sum-of-squares identity gives

$$
3\le \sum_{j<\ell}|p_j-p_\ell|^2
 =3\sum_{j=1}^3|p_j-\bar p|^2
 \le 3\sum_{j=1}^3|p_j-v|^2
 \le 9R^2.
$$

Thus $A=2R\ge2/\sqrt3$. $\square$

## Lemma D2. Visibility at the endpoints of a unit-ring side

Every side of a unit ring has length at most $A$. In particular, either neighbor of a vertex in that ring lies in the vertex's closed $2R$-cluster.

**Proof.** In any orbit of five off-axis points contained in a closed $A$-cluster, each point has two distinct ring neighbors at the side length. This length must be at least $1$, since each point has only one neighbor at distance less than $1$. Thus every such orbit has cylindrical radius at least $B$.

Suppose that a unit ring at $x$ has side length $a>A$. Translate $x$ to the origin and let $n$ be the unit axial direction away from its partner. A point $y$ of the ring is $y=re+sn$, where $e\perp n$ is a unit vector. The bounds $a=kr\le k$ and Lemma D1 imply

$$
A<k,\qquad r>\frac{2B}{\sqrt3}>0.981,\qquad |s|=\sqrt{1-r^2}<0.19 .
$$

For each horizontal unit vector $f\perp n$, the vector $w=Bn+Hf$ is a unit vector. On the ray in direction $w$, the first boundary point of the Voronoi cell has the form $\tau w$ with $0<\tau\le R$. Choose a second nearest site $p$ there. The equality $|\tau w-p|=|\tau w|$ gives

$$
|p|\le 2\tau\le A,\qquad
p\cdot w=\frac{|p|^2}{2\tau}\ge\frac{|p|^2}{A}>B|p|^2.
\tag{D.1}
$$

This $p$ is off-axis. A negative axial point has negative inner product with $w$, while a positive axial point has coordinate $Z\ge1$ along $n$, since the only point within distance $1$ is the partner on the opposite side. Such a positive axial point has $p\cdot w=BZ\le BZ^2$.

Write $p=Zn+\rho e'$ with $e'\perp n$ a unit vector. We have $\rho\ge B$, and from (D.1),

$$
Z^2-Z+\rho^2-\frac HB\rho<0.
\tag{D.2}
$$

The function $g(\rho)=\rho^2-(H/B)\rho$ is increasing on $[B,\infty)$. Moreover, $g(B)=B^2-H>0.27\cdot0.73$ and $g(0.9)>1/4$. Since $Z(1-Z)>g(\rho)$ and $Z(1-Z)\le1/4$, it follows that

$$
0.27<Z<0.73,\qquad B\le\rho<0.9 .
\tag{D.3}
$$

Consider the set of all sites $p$ in the closed $A$-cluster that satisfy the strict inequality in (D.1) for at least one choice of $f$. This set is invariant under the cluster's fivefold rotation, since the rotation fixes $n$ and permutes the horizontal directions. Thus it consists of complete five-point orbits and every point satisfies (D.3). If there were only one orbit, choose $f$ halfway in azimuth between two successive orbit points. For every point of this orbit, $e'\cdot f\le c$. For (D.1) to hold in this direction, the common orbit radius would have to satisfy

$$
\rho^2-\frac14<\frac HB\,\rho c .
$$

But the difference between the left and right sides is positive at $\rho=B$, where it is $B^2-1/4-Hc>0$, and is increasing for $\rho\ge B$. Hence there are at least two orbits.

For any site in one of these orbits, take the site in another such orbit with nearest azimuth. The angular difference is at most $36^\circ$. By (D.3) the squared distance between the two sites is less than

$$
0.46^2+0.05^2+2(0.9)^2(1-c)<1.
\tag{D.4}
$$

The two sites are distinct because they belong to different orbits. Hence every site in the set already has a partner in the set, and every such partner has height greater than $0.27$.

Finally, use $f=e$ in (D.1) to choose a site $p$. Then $\rho e'\cdot e>(B/H)(|p|^2-Z)$, where $|p|^2-Z\ge B^2-1/4>0$. Since $rB/H>1.58$, $s>-0.19$, and $Z>0$, we obtain

$$
\begin{aligned}
p\cdot y-\tfrac12|p|^2
 &=r\rho e'\cdot e+sZ-\tfrac12|p|^2\\
 &>1.08|p|^2-1.77Z\\
 &\ge 1.08(B^2+Z^2)-1.77Z>0 .
\end{aligned}
$$

The last quadratic has positive leading coefficient and negative discriminant, since $1.77^2<4(1.08)^2B^2$. All numerical bounds used above follow, for instance, from $B^2=(5+\sqrt5)/10$, $H^2=(5-\sqrt5)/10$, $H/B=(\sqrt5-1)/2$, $c=(1+\sqrt5)/4$ and the rational enclosures $2.23606<\sqrt5<2.23607$, $1.73205<\sqrt3<1.73206$, which are checked by squaring.

The resulting inequality gives $|p-y|^2=|p|^2+1-2p\cdot y<1$. Since $|s|<0.19$, the site $y$ is distinct from $p$ and from its partner, both of which have height above $0.27$. This would give $p$ a second partner, a contradiction. $\square$

# E. Pairing and reciprocity of the off-axis unit neighbors

We use the isolated-dimer hypotheses of Chapter D. Let $x'$ denote the partner of $x$, and orient the axis at $x$ by $n_x=(x'-x)/h$. Put

$$
E_x=\{y\in X: |x-y|=1,\ y-x\notin\mathbb R n_x\},
\qquad u=\cos72^\circ .
$$

The points of $E_x$ form a nonempty union of unit rings by the normalization of the closest off-axis distance. For each point $y\in E_x$, its signed height is $t=n_x\cdot(y-x)$. This height is constant on each ring. Since $A\ge1$, the oriented axis and the sets $E_x$ are preserved by centered cluster congruences.

## Lemma E1. Heights and pairing on a hemisphere

Every unit ring has cylindrical radius at least $B$. Its height satisfies $-H\le t\le h/2$, and a point $y\in E_x$ has distance $1$ from $x'$ if and only if $t=h/2$. The only possible axial unit point at $x$ is $x-n_x$. Any two different unit rings in the same closed hemisphere about the oriented axis are matched to each other by partnership.

**Proof.** If a ring has cylindrical radius $\rho$, its side length is $k\rho$. Each ring point has two distinct neighbors at that length, so $k\rho\ge1$. Consequently $|t|\le H$. As $y$ lies in a different dimer from $x,x'$,

$$
|y-x'|^2=1+h^2-2ht\ge1 .
\tag{E.1}
$$

This proves both claims about $h/2$. The axial unit point $x+n_x$ would have distance $1-h<1$ from $x'$, giving $x'$ a second partner, so only the opposite axial unit point is possible.

For different rings in the same closed hemisphere, choose a point from each with azimuths differing by at most $36^\circ$. Their signed heights have nonnegative product, so their unit radius vectors have inner product at least $B^2c>1/2$. This yields a distance less than $1$, forcing the two points to be partners. The local rotation sends these points around their respective rings, producing five distinct pairs at the same distance. Uniqueness of partners makes this a matching of the two rings. $\square$

## Lemma E2. Counting pairs in the unit shell

Define

$$
M_x=\{y\in E_x:y'\in E_x\},
\qquad
P_x=\{y\in E_x:n_x\cdot(y-x)=h/2\}.
$$

The cardinalities $m=|M_x|$ and $p=|P_x|$ are independent of $x$ and satisfy $m=p$. If $m>0$, then at every center $P_x=M_x$ consists of exactly two unit rings, with their points paired across the rings.

**Proof.** The cardinalities are determined by the closed $A$-cluster and its partner. In particular, to compute $M_x$ it suffices to test whether a given $y\in E_x$ has a second point of $E_x$ at distance less than $1$, since partnership is unique in $X$. We claim that

$$
y\in M_x\quad\Longleftrightarrow\quad x\in P_y .
\tag{E.2}
$$

If $y,y'\in E_x$, then $x$ is equidistant from $y,y'$. It lies on their perpendicular bisector plane, which meets their axis only at the midpoint. The midpoint has distance $h/2<1$ from $y$, so $x$ is off-axis and has height $h/2$ at $y$.

Conversely, if $x\in P_y$, then $|x-y|=|x-y'|=1$ by (E.1). Suppose that $y$ lies on the axis at $x$. The two points $y,y'$ cannot both lie on that axis, because distinct axial unit points have distance $2$. Thus $y'$ has a five-point orbit under the local rotation at $x$. All five points lie in $X$ and have distance $h$ from $y$, because the rotation fixes $y$ and preserves the unit shell at $x$. This contradicts the uniqueness of $y$'s partner. Interchanging $y,y'$ excludes the case in which $y'$ alone is axial. Hence $y,y'\in E_x$, proving (E.2).

Write $N(L)=|X\cap\overline B(0,L)|$. Counting pairs in (E.2) with both vertices in the ball gives the same count on both sides. The omitted ordered pairs have one vertex inside and one outside, at distance $1$ from each other. Their vertices lie in the shell between radii $L-1$ and $L+1$. Uniform discreteness, applied by packing balls of radius $h/2$ about sites, bounds the number of sites in that shell by $O(L^2)$ and the number of unit neighbors of each site by a constant. On the other hand, the $R$-balls around the $N(L)$ sites cover $\overline B(0,L-R)$, so $N(L)\gg L^3$ as $L\to\infty$. Therefore

$$
|m-p|\,N(L)=O(L^2)
$$

implies $m=p$.

If $m>0$, one partner pair in $E_x$ must use two different rings, since all chords within any unit ring have length at least its side length, which is at least $1$. Its orbit yields five pairs, so $m=p\ge10$. The set $P_x$ is a union of rings, all of height $h/2$. Any two such rings are matched by Lemma E1, so uniqueness of partners permits exactly two, giving $p=10$. The paired points of these two rings exhaust $M_x$. This argument permits additional rings outside $P_x$ at this stage. $\square$

## Lemma E3. Exclusion of pairs within the off-axis unit shell

At every center $M_x=P_x=\varnothing$. Accordingly every unit-ring height satisfies $-H\le t<h/2$, and there are at most two unit rings. If there are two, their heights have opposite strict signs.

**Proof.** Suppose $m>0$. Form a graph whose vertices are dimer midpoints. Join two midpoints when all four distances between the endpoints of the two dimers are $1$. If $x,x'$ is the first dimer, each of the five pairs $y,y'$ in $P_x=M_x$ gives such a neighbor by (E.1). Conversely, if $y,y'$ belongs to a neighboring dimer, both endpoints lie in the perpendicular bisector plane of $xx'$ and are unit points about $x$. Their signed height is $h/2<1$, so they are off-axis and belong to $P_x$. Every vertex therefore has exactly five neighbors.

For distinct dimers with midpoints $p,q$, the average of the four squared distances between their endpoints is

$$
|p-q|^2+\frac{h^2}{2}.
$$

This follows by writing the endpoints as $p\pm(h/2)n_x$ and $q\pm(h/2)n_y$ and canceling the cross terms. Every cross-dimer distance is at least $1$, so distinct dimer midpoints are at distance at least

$$
\lambda=\sqrt{1-h^2/2},
$$

and each graph edge has length exactly $\lambda$.

For neighboring midpoints $p,q$, the two endpoints of each dimer lie in the perpendicular bisector plane of the other dimer. Consequently the axis directions of the two dimers are perpendicular to each other and both are perpendicular to $q-p$. The local rotation at $x$ fixes $x'$ and cyclically permutes the five pairs in $P_x$, because both paired rings lie in the closed $A$-cluster and have unique partners. Thus the neighbors of each midpoint form a regular pentagon centered at that midpoint, in a plane perpendicular to its dimer axis.

The pentagon at $p$ determines the dimer axis at $p$. Given a neighbor $q$, its axis is then determined by being perpendicular both to the axis at $p$ and to $q-p$. The pentagon at $q$ is uniquely determined by this axis, its center $q$, and its known vertex $p$. These constructions commute with Euclidean isometries.

Choose one edge $pq$, and let $z$ be a vertex adjacent to $q$ in the pentagon at $p$. In suitable Cartesian coordinates,

$$
p=0,\qquad q=\lambda(1,0,0),\qquad
z=\lambda(\cos72^\circ,\sin72^\circ,0).
$$

The axis at $q$ is parallel to the second coordinate axis. The $72^\circ$ rotation about it permutes the pentagon at $q$. In particular it maps $p$ to a neighbor of $q$. By the preceding uniqueness applied across this edge, it also maps the pentagon at $p$ to the pentagon at that image. Hence the image $z'$ of $z$ is a dimer midpoint. The distance of $z$ from the axis through $q$ is $(1-\cos72^\circ)\lambda$, giving

$$
0<|z'-z|=2\sin36^\circ(1-\cos72^\circ)\lambda<\lambda .
$$

For the last inequality, use $2\sin36^\circ(1-\cos72^\circ)<1.176(0.691)<1$. This contradicts the midpoint separation, hence $m=p=0$.

The strict height bound follows from (E.1). By Lemma E1, two rings in the same closed hemisphere would give a pair in $E_x$. Any three rings include two in the same closed hemisphere. This proves the remaining assertions, including strict opposite signs in the two-ring case. $\square$

## Lemma E4. Reciprocity of the off-axis unit relation

If $y\in E_x$, then $x\in E_y$.

**Proof.** Suppose that $y\in E_x$ but $x$ is axial at $y$. By Lemma E1, $x-y=-n_y$. Translate $x$ to $0$, put $t=n_x\cdot y$, and take a ring point $z$ adjacent to $y$ in the ring at $x$. Their unit radius vectors satisfy

$$
y\cdot z=U=u+(1-u)t^2 .
$$

By Lemma D2, $|y-z|\le A$. Rotation about the axis at $y$, which is the line through $0,y$, produces five sites of $X$ from $z$. This orbit has five distinct points, because $|U|<1$ implies $z$ is off the line through $0,y$. They are all on the unit sphere at $x=0$ and in the plane $y\cdot v=U$. Since $y$ is off-axis at $x$, this plane is not parallel to the plane of any unit ring at $x$. As two different planes intersect in at most a line, each unit ring at $x$ contains at most two of the five sites. There are at most two such rings by Lemma E3, so the orbit must contain an axial unit point at $x$, necessarily $-n_x$.

It follows that $-t=y\cdot(-n_x)=U=u+(1-u)t^2$. The two roots are $-1$ and $-1/\sqrt5$. The first would put $y$ on the axis at $x$, so $t=-1/\sqrt5$ and $U=1/\sqrt5$. In the orbit about the unit axis $y$, the two points one step from $-n_x$ have inner product $U^2+(1-U^2)\cos72^\circ=1/\sqrt5$ with $-n_x$, and the two points two steps away have inner product $U^2+(1-U^2)\cos144^\circ=-1/\sqrt5$ with $-n_x$. Their signed heights at $x$ therefore exhibit both values $\pm1/\sqrt5$. The height bound in Lemma E1 implies $h\ge2/\sqrt5$. By oriented cluster congruence, $y$ also has a unit ring of height $-1/\sqrt5$ and cylindrical radius $2/\sqrt5$.

The orbit of $z$ just constructed has, in coordinates centered at $y$ with axial direction $n_y=y$, height $U-1$ and cylindrical radius $2/\sqrt5$. The heights of these two orbits at $y$ differ. Choose points in the two orbits at azimuthal distance at most $36^\circ$. They are distinct and have squared distance at most

$$
(1-2/\sqrt5)^2+\frac85(1-\cos36^\circ)<0.57^2<h^2 .
$$

This contradicts the global minimum separation $h$ and proves reciprocity. $\square$

# F. Short matches between the unit rings of a dimer

Let $X$ satisfy the Delone and cluster hypotheses of Lemma A1, with closest off-axis distance normalized to $1$ and $A=2R\ge1$. For this chapter it suffices initially to assume that each site has a unique neighbor at the global minimum separation $h\in(0,1)$. These pairs are dimers, and the line through the two endpoints is the fivefold axis at both. Indeed, each local fivefold rotation fixes the unique neighbor at distance $h$. Every distance below $1$ is axial at both endpoints by the normalization. Suppose that each site has exactly one unit ring. With the axis oriented toward the partner, its signed height $t$ is independent of the site by centered cluster congruence. Assume $t<h/2$, as ensured by Lemma E3 in the isolated-dimer case.

Call a dimer **active** if there are points in the unit rings at its two endpoints whose distance is less than $1$.

## Lemma F1. A nearest-azimuth match

Fix an active dimer. For each point in one endpoint's unit ring, choose a point in the other endpoint's ring with nearest azimuth. If $0\le t<h/2$, the matched pair is unique and is itself an active dimer. The matching is reciprocal between the two dimers in the sense specified below. If $t<0$, the nearest-azimuth distance is $h-2t>h$. In particular, an active dimer with $t<0$ is impossible when every distance below $1$ equals $h$.

**Proof.** Put the endpoints at $x=0,\ y=hu$, where $u$ is a unit vector. The two rings have the same cylindrical radius $\rho=\sqrt{1-t^2}>0$, at axial coordinates $t,h-t$ in this common coordinate system. For a point $p$ of the ring at $x$, take a point $q$ of the ring at $y$ with nearest azimuth. The angle $\delta\in[0,36^\circ]$ is independent of the choice of $p$, since each ring is a regular pentagon about the same axis. Define

$$
\Delta=h-2t>0,\qquad w=\rho^2(1-\cos\delta),\qquad s=|p-q|.
$$

For all choices of $p$, the distance $s$ is the minimum between the two rings, since the axial difference and both cylindrical radii are fixed. Thus $0<s<1$ and

$$
s^2=\Delta^2+2w .
$$

The line $pq$ is the local axis at both $p,q$, because $s<1$. Neither $x$ nor $y$ lies on $pq$. If $\delta>0$, the horizontal projections of $p,q$ are two linearly independent vectors from the axis to the circle, so the line through their projections avoids the origin. If $\delta=0$, the projection of $pq$ is a single nonzero point. Since $|x-p|=|y-q|=1$, it follows that $x$ belongs to the unit ring at $p$ and $y$ to the unit ring at $q$.

The dot product of $x-p$ with $q-p$ is $w-t\Delta$. The absolute projection of a unit ring point on the axis at $p$ is $|t|$, regardless of how that axis is oriented. Therefore

$$
t^2(\Delta^2+2w)=(w-t\Delta)^2,
\qquad
w\bigl(w-2t(h-t)\bigr)=0 .
\tag{F.1}
$$

If $t>0$, the root $w=0$ would imply $s=h-2t<h$. The other root gives $s=h$. If $t=0$, the equation forces $w=0$ and $s=h$. If $t<0$, the root $2t(h-t)$ is negative and therefore ineligible. Then $w=0$ and $s=h-2t>h$, as claimed.

Now take $t\ge0$. A tie in the choice of $q$ would give $p$ two different neighbors at distance $h$, so the match is unique. The two ring sets are each invariant under the same physical $72^\circ$ rotation about $xy$, since this rotation generates the cyclic group of order five on each ring. The rotation therefore permutes the five matches. The points in either ring are all distinct, and their planes are different because $\Delta>0$. Thus there are five distinct dimers $p,q$, each disjoint from $x,y$. Each is active because its two unit rings contain $x,y$ respectively, and $|x-y|=h$. When the same matching procedure is applied at $p,q$, the point $x$ has a nearest corresponding point at distance at most $h$, since $y$ is a candidate. The distance must be $h$ and the unique point at that distance from $x$ is $y$. This is the required reciprocal matching. $\square$

## Lemma F2. The midpoint stars extend uniquely along their edges

Suppose $0\le t<h/2$ and at least one dimer is active. Form a graph of active dimers, joining two dimers if one is obtained from the other by the matching of Lemma F1. Identify each graph vertex with the dimer's midpoint. The five neighbors of a vertex are the vertices of a regular pentagon centered at it. In each connected component the pentagons extend uniquely across graph edges, by a rule invariant under orientation-preserving Euclidean isometries.

**Proof.** No two dimer midpoints coincide. In fact, all four distances between endpoints of different dimers are at least $h$. The mean of their squares, computed from the two endpoint displacements about each midpoint, is $|m-n|^2+h^2/2$. Hence their midpoints have separation at least $h/\sqrt2$. Lemma F1 therefore gives an undirected graph of degree five.

Along a graph edge, label the two dimers $x,y$ and $p,q$ with $x$ matched to $p$ and $y$ to $q$. Set

$$
m=\frac{x+y}{2},\qquad n=\frac{p+q}{2},\qquad
e=n-m,\qquad u=\frac{y-x}{h},\qquad v=\frac{q-p}{h}.
$$

The ring point at each endpoint has signed height $t$ toward the endpoint's partner. Applying this at all four endpoints gives

$$
(p-x)\cdot u=(y-q)\cdot u=t,\qquad
(x-p)\cdot v=(q-y)\cdot v=t.
$$

Subtracting within each pair of equalities gives $e\cdot u=e\cdot v=0$. Using $p-x=e+(h/2)(u-v)$, the first equality gives $u\cdot v=1-2t/h$, and $|p-x|=1$ then gives $|e|^2=1-ht$. The rotation in Lemma F1 permutes these five edges, so the midpoint neighbors form a regular pentagon in the plane normal to $u$, with circumradius $\sqrt{1-ht}$.

If $t=0$, then $u\cdot v=1$, so $v=u$. For $t>0$, the angle $\beta=\arccos(1-2t/h)$ lies strictly between $0$ and $90^\circ$. Given the directed line $u$ and edge $e$, there are two candidate vectors $v$ in the plane $e^\perp$, namely the two directions at angle $\beta$ from $u$. Define

$$
\chi(m,n)=\operatorname{sgn}\bigl(u\cdot(e\times v)\bigr).
\tag{F.2}
$$

For $t>0$, this sign is nonzero and distinguishes the two candidates. It is independent of the endpoint labels because interchanging $x,y$ interchanges $p,q$ by matching, and switching both $u,v$ to their negatives leaves the scalar triple product unchanged. Reading the edge from the other end replaces $(u,e,v)$ by $(v,-e,u)$, and $v\cdot((-e)\times u)=u\cdot(e\times v)$. Hence the sign is the same at either end of the edge.

At a given vertex $m$, the local $72^\circ$ rotation in Lemma F1 simultaneously permutes the endpoints of the five matched pairs, inducing a cyclic permutation of the five incident edges. A rotation preserves scalar triple products, so all five incident edges have the same sign. Reading each edge from either endpoint thus propagates one common sign throughout the connected component. This argument uses only invariance of the two rings about their common axis. Their union need not belong to a single centered cluster.

To extend a pentagon from $m$ across an edge to $n$, its normal gives the axis at $m$. Orient this normal arbitrarily as $u$. For $t=0$, the axis at $n$ is parallel to $u$. For $t>0$, $e$, $u$, and the common sign in (F.2) determine $v$ uniquely, and reversing $u$ reverses $v$ without changing the resulting axis line. The pentagon at $n$ is then determined by its center $n$, its normal, and its known vertex $m$. These constructions involve only lengths, dot products, and, when $t>0$, the oriented sign. They therefore commute with orientation-preserving isometries. $\square$

## Lemma F3. An active dimer is impossible in the isolated-dimer case

Under the hypotheses of this chapter with $0\le t<h/2$, there is no active dimer. The same conclusion holds for $t<0$ if every distance below $1$ equals $h$.

**Proof.** The case $t<0$ under the stated extra hypothesis is already excluded by Lemma F1. Suppose $0\le t<h/2$ and take a connected component of the graph in Lemma F2. At any midpoint, rotation by $72^\circ$ about the dimer axis permutes the pentagon there. By the unique extension rule in Lemma F2, the rotation carries the pentagon at any adjacent vertex to the pentagon at its image. Induction on path length now shows that the rotation maps the component into itself, carrying each pentagon to the pentagon at its image. Applying this to the inverse rotation shows that it acts on the component bijectively.

Let $G$ be the group of orientation-preserving isometries generated by these rotations in the component. It is discrete. In fact, an element sufficiently close to the identity must fix each of three fixed noncollinear component vertices, since it preserves the midpoint set and distinct midpoints have separation at least $h/\sqrt2$. An orientation-preserving isometry of $\mathbb R^3$ that fixes three noncollinear points is the identity because it fixes their affine plane pointwise, and its orthogonal linear part acts on the one-dimensional normal space by $+1$. Thus the identity is isolated in $G$.

Bieberbach's theorem for discrete Euclidean isometry groups gives a nonempty $G$-invariant affine subspace $F$ on which the restricted action is crystallographic. Bieberbach's first theorem then gives a full-rank translation lattice on $F$, preserved by every linear part of the restricted group. These are the two theorem statements in Abels, §1, p. 323. [H. Abels, *Discrete groups of affine isometries*, Journal of Lie Theory **9** (1999), 321–349](https://www.heldermann-verlag.de/jlt/jlt09/ABELSPL9903.PDF#page=3).

In a basis of the translation lattice, a restricted linear part is an integer matrix of dimension $\dim F\le3$. For a $72^\circ$ rotation in $G$, that matrix has order dividing $5$. A nonidentity matrix with this property would have minimal polynomial over $\mathbb Q$ divisible by the degree-four cyclotomic polynomial $\Phi_5$ because its minimal polynomial divides $z^5-1=(z-1)\Phi_5(z)$, which has no repeated factors. This is impossible in dimension at most three. Thus the restricted isometry is a translation, and since it has finite order it is the identity on $F$. This conclusion also holds when $F$ is a single point.

It follows that the axis of every $72^\circ$ rotation in $G$ contains $F$. But for adjacent midpoints $m,n$, their axes lie in two distinct planes perpendicular to $n-m$, respectively the planes through $m$ and through $n$, by Lemma F2. Thus these axes are disjoint. They cannot both contain the nonempty space $F$. This contradiction rules out the component and hence every active dimer. $\square$

## A finite alternative for the estimate in G3

Here is the argument used in the formal proof. In the isolated-dimer case let $h$ be the partner distance, and let $p$ be any unit neighbor of one endpoint. If the absolute axial coordinate of $p$ relative to that endpoint is at most $b$, then
$$
1\le (h+2b)^2+0.382.
\tag{F.3}
$$
The argument uses E3 and the local rotations. It needs neither a global group action nor the classification of discrete groups.

**Proof.** Suppose the right hand side is less than one, so $h^2<0.618$. Write $x,y$ for the two partners. Place the same reference neighbor at both endpoints using the marked frames. In each frame the other endpoint occupies the unique short position. The two neighbors therefore have equal transverse radii $\rho\le1$ and the same signed height $t$ toward the other endpoint. By E3 and uniqueness of the short partner, the two cross distances to the opposite endpoints are equal and strictly greater than one.

Rotate the first neighbor through a multiple of $72^\circ$ to bring the azimuths within $36^\circ$. Call the resulting points $z,w$, respectively. Their squared separation is at most
$$
(h+2b)^2+2\rho^2(1-\cos36^\circ)<1.
$$
They are distinct since $|x-z|=1<|x-w|$. Thus they form another dimer, with $|z-w|=h$. We have
$$
|x-z|=|y-w|=1,\qquad |x-w|=|y-z|>1.
$$

For any two different dimers with midpoints $m,n$, the average of the four squared distances between their endpoints is $|m-n|^2+h^2/2$. All four distances are at least one, hence
$$
|m-n|^2\ge1-h^2/2>0.691.
$$
Put the first midpoint at the origin and take $x,y=(0,0,\mp h/2)$, respectively. The second midpoint lies in the perpendicular bisector plane by equality of the sums of squared distances from $x$ and $y$ to $z,w$. Write it as $e=(L,0,0)$ with $L>0$. Averaging $z-x$ and $w-y$ gives $L\le1$. The corresponding sums from $z$ and $w$ to $x,y$ are equal too, so $|z|=|w|$ and $w-z$ is perpendicular to $e$. Write $w-z=h(0,s,c)$, where $s^2+c^2=1$ and $c>0$ because $w$ is closer to $y$ than to $x$. The isometry
$$
T(X,Y,Z)=(L-X,-cY+sZ,sY+cZ)
$$
interchanges $x,z$ and $y,w$ and satisfies $T^2=1$.

Let $U$ be the positive vertical rotation through $72^\circ$. Call an ambient isometry $g$ admissible if the four images of $x,y,z,w$ are sites. For every such $g$, both $gT$ and $gU$ are admissible. The first permutes the four images. For the second, the line through $g x,g y$ is the short axis at both endpoints. The conjugate of $U$ rotates $g z$ in the unit shell at $g x$ and $g w$ in the unit shell at $g y$. Each rotation or its inverse is available there. This only uses the respective local clusters. Starting at the identity, every finite word in $U,T$ thus carries $e$ to a dimer midpoint.

Set $u=\cos72^\circ$, $v=\sin72^\circ$. We have $0.309<u<0.310$ and $0.900<v^2<0.905$. If $c\ge0.7$, direct substitution gives
$$
\frac{|U^4 e-TUe|^2}{L^2}
=(1-2u)^2+2(1-c)v^2
\in(0,0.69).
$$
If $0\le c\le0.7$, take $P=UTUe$. Substitution now gives
$$
\begin{aligned}
|P-TP|^2/L^2 &= A^2+2(1+c)v^2 B^2,\\
A&=2\bigl(u(1-u)+cv^2\bigr)-1,\qquad B=(1-u)c-u.
\end{aligned}
$$
For $c\le0.4$, the bounds $|A|<0.60$, $|B|<0.31$ give an upper bound of $0.60^2+2.8(0.31)^2<0.69$. For $0.4\le c\le0.7$, use $|A|<0.71$, $|B|<0.19$ and $0.71^2+3.4(0.19)^2<0.69$. If $B=0$, then $c>0.4$ and $A>0$, so the distance is positive in this case too. In either range we have distinct dimer midpoints with squared separation less than $0.69L^2\le0.69$, contradicting the separation just proved. This establishes (F.3). $\square$

# G. Exclusion of isolated short edges

## Theorem G1. The isolated-dimer case

Assume the centered closed $2R$-clusters of a three-dimensional Delone set are congruent and admit fivefold rotations. Scale the common nearest off-axis distance to $1$. It is impossible for every point to have exactly one neighbor at distance less than $1$.

Suppose otherwise. Write $x'$ for the unique short neighbor of $x$. Then $(x')'=x$, the length $h=|x-x'|\in(0,1)$ is common to all centers, and the pairs $\{x,x'\}$ are the dimers of Chapters D–F. Points in different dimers are at least $1$ apart. The line $L_x$ through $x,x'$ is the unique fivefold axis at $x$. We call the direction $(x'-x)/h$ the **partner direction**. The auxiliary orientations of the axes used in Chapter C may differ from the partner directions.

## Lemma G2. Reduction to a longest unit-ring side

With $E_x$ denoting the off-axis points at distance $1$ from $x$, there are one or two unit rings at every center. Membership is reciprocal, so $y\in E_x$ if and only if $x\in E_y$. Each ring has signed height $t$ in the partner direction satisfying

$$
-H\le t<h/2,\qquad
u=\cos72^\circ,\qquad B=\frac{1}{2\sin36^\circ},\qquad H=\sqrt{1-B^2}.
\tag{G.1}
$$

In the two-ring case the heights have opposite signs, both absolute heights exceed $0.29$, and $h>0.58$. Unless the configuration is already excluded by Chapter B, a ring of least absolute height $a$ has side length $L$ satisfying

$$
0\le a<H,\qquad 1<L=2\sqrt{1-a^2}\sin36^\circ\le 2R.
\tag{G.2}
$$

**Proof.** Lemma D2 puts every unit-ring side within the visibility radius $2R$. Lemmas E3 and E4 give the ring count, the opposite signs in the two-ring case, the exclusion of partner pairs in $E_x$ and reciprocity. Lemmas E2 and E3 also exclude rings of height $h/2$ by counting paired points at the other center. More explicitly, the ring side is at least $1$, so $|t|\le H$, while $|y-x'|^2=1+h^2-2ht\ge1$ for $y\in E_x$. Equality would give the excluded height $h/2$. This proves (G.1).

If two rings occur and one has absolute height at most $0.29$, take a point from each ring with azimuths differing by at most $36^\circ$. Their unit vectors from the center have inner product at least

$$
\sqrt{1-0.29^2}\,B\cos36^\circ-0.29H>0.506>1/2.
$$

Their distance is less than $1$, contrary to the absence of partner pairs in $E_x$. Applying (G.1) on the positive side gives $h>0.58$.

Lemmas B1–B5 exclude the case in which every unit ring has side $1$ and every point has a unique short neighbor. The short neighbor determines the axis uniquely here, although Chapter B permits any transported choice of axis. Hence some side is greater than $1$. The side decreases with absolute height and the multiset of heights is the same at every center. Choosing a ring of least absolute height gives (G.2).

## Lemma G3. The directed graph and the nonaxial projection bound

Fix one such ring at $x$. At a vertex $y$ of this pentagon let $b$ be the absolute height of $x$ on its ring at $y$. Thus $0\le a\le b\le H$ and $a<H$. We use the definitions and orientations of Lemma C4, in particular

$$
r_t=\sqrt{1-t^2},\qquad U_t=u+(1-u)t^2,\qquad
P_t=\sqrt{1-U_t^2},\qquad k_t=1-2U_t .
$$

Here $L^2=1+k_a$, $k_a>0$ and $k_b$ may vanish. Let $z_\pm$ be the two ring neighbors of $y$ at $x$ and $w_\pm$ the two ring neighbors of $x$ at $y$. Draw $y\to z$ if $z\in\{z_+,z_-\}$ has $|w-z|<1$ for some $w\in\{w_+,w_-\}$. The two rows of the table in Lemma C4 are disjoint, so such a $w$ is the unique partner $z'$.

Orient $n_y$ along $L_y$ with $n_y\cdot(x-y)=b$, using either sign when $b=0$. Define $T_\pm=n_y\cdot(z_\pm-y)$. Formula (C.4) gives

$$
0\le\frac{T_++T_-}{2}
=(1-U_a)\left(b+a\frac{r_b}{r_a}\cos\psi\right)
\le b(1+k_a).
\tag{G.3}
$$

If $y$ has no outgoing edge, any $z\in\{z_+,z_-\}$ satisfying the projection bound of Lemma C5 lies on $L_y$.

**Proof.** In the absence of an outgoing edge Lemma C5 supplies at least one $z$ with

$$
T=n_y\cdot(z-y)\ge 0.849P_a+0.24b.
\tag{G.4}
$$

Suppose such a point lies off $L_y$. Since $|z-y|=L\le2R$, all five points obtained by rotating $z$ about $L_y$ belong to $X$. Their circular radius is at least $B$, since a shorter side than $1$ would give two short neighbors at each vertex. Consequently

$$
0.849P_a+0.24b\le T\le \sqrt{2-2U_a-B^2}.
$$

For $u\le U\le1/2$ let $f(U)=\sqrt{2-2U-B^2}-0.849\sqrt{1-U^2}$. Its derivative is

$$
f'(U)=-\frac{1}{\sqrt{2-2U-B^2}}+\frac{0.849U}{\sqrt{1-U^2}}< -1+0.5<0.
$$

Since $f(u)<0.004$, this gives $0.24b<0.004$ and $0\le a\le b<0.02$. By Lemma G2 there is just one unit ring per center.

Now $P_a>0.95$, so (G.4) gives $T>0.80$. By (G.3) the projection of the other ring neighbor is at most

$$
2(0.02)(1.382)-0.80<-0.74.
$$

In either orientation of $n_y$, one of the two neighbors, say $v$, therefore has projection greater than $0.74$ in the partner direction. We have $|v-y|=L>1$, so $v\ne y'$. The only short neighbor of $y'$ is $y$, which gives $|v-y'|\ge1$. Expanding this inequality yields

$$
0.74<\frac{y'-y}{h}\cdot(v-y)
\le\frac{k_a+h^2}{2h}
\le\frac{1-2u+h^2}{2h}.
$$

The last function of $h$ is convex for $h>0$. Its values at $0.4$ and $1$ are both below $0.692$, so $h<0.4$.

At $x$ and $x'$ the two unique unit rings have the same signed height $t$ in their respective partner directions, with $|t|=a<0.02$. Measured along the common axis from $x$ towards $x'$, their planes have separation $0<h-2t<0.44$ by (G.1). Their radii are equal and at most $1$. Choosing two points with azimuths at most $36^\circ$ apart gives distinct points with squared distance at most

$$
0.44^2+2(1-\cos36^\circ)<1.
$$

This is precisely the configuration excluded by Lemma F3. For $t<0$ its extra hypothesis holds because every distance strictly below $1$ between distinct points is $h$. Equivalently, (F.3) applied with $b=0.02$ would imply $1\le (h+0.04)^2+0.382<0.44^2+0.382<1$. This proves Lemma G3.

## Lemma G4. The axial projection case

Every vertex of the chosen pentagon has at least one outgoing edge.

**Proof.** If $y$ has none, take $z$ from (G.4). By Lemma G3 it lies on $L_y$. The triangle with side lengths $|x-y|=|x-z|=1$ and $|y-z|=L$ gives

$$
(x-y)\cdot(z-y)=L^2/2,\qquad b=L/2>1/2.
$$

In particular $L\le2H$, so (G.2) implies

$$
a\ge\sqrt{1-(H/\sin36^\circ)^2}=1/\sqrt5.
$$

The signed height of $x$ at $y$ in the partner direction must be $-b$, since a positive height would violate (G.1). The positive inner product above then puts $z$ on the ray pointing away from $y'$.

Suppose there are two rings at $y$. The other ring has positive height $p$ with $1/\sqrt5\le a\le p<h/2<1/2$. Hence $h>2/\sqrt5$. Write $v$ for the other neighbor of $y$ on the chosen pentagon at $x$. The angle between $z-y$ and $v-y$ is $108^\circ$, so $v-y$ has height $Lu$ in the partner direction and transverse radius $L\sin72^\circ$. The latter is in $(0.951,1]$ since $2H\sin72^\circ=1$. Comparing $v$ with the positive ring at $y$, the height difference is below $0.20$ and the radial difference below $0.16$. Indeed $u<Lu\le 2Hu$, $1/\sqrt5\le p<1/2$ and $\sqrt{3/4}<r_p\le2/\sqrt5$. A point on this ring within $36^\circ$ in azimuth of $v$ is distinct from $v$ because $L>1$. Their squared distance is at most

$$
0.20^2+0.16^2+2(1-\cos36^\circ)<0.448<4/5<h^2.
$$

This contradicts the global minimum distance $h$.

Suppose instead there is a single ring. Then $a=b=L/2$. At every point $q$ there is a point $j(q)$ on the ray opposite its partner at distance $L$. This follows by transporting the pair $y,z$ by centered cluster congruences, since $L\le2R$ and the partner direction is intrinsic. The point $j(q)$ is unique on that ray. The unique ring $E_q$ has signed height $-L/2$, so its five vertices lie on the perpendicular bisector plane of $q,j(q)$ and are at distance $1$ from both.

We claim $E_q=E_{j(q)}$. On the unit sphere about $j(q)$ the points of $X$ lie in its one ring or at one of at most two axial poles. If the planes of the two rings are distinct, they intersect in at most a line, which meets this sphere in at most two points. Even with the two poles this accounts for at most four of the five vertices of $E_q$. Hence the planes coincide. The plane of the nondegenerate ring $E_{j(q)}$ contains neither pole of its sphere. Therefore all five vertices belong to $E_{j(q)}$, proving the claim.

The common points at unit distance from the five vertices of a regular pentagon lie on the line perpendicular to its plane through its circumcenter. There are at most two such points, and $q,j(q)$ already give two. Thus $j(j(q))=q$, since $j(j(q))$ is such a point distinct from $j(q)$. For every $q\in E_x$ we have $x\in E_q=E_{j(q)}$ by reciprocity, and reciprocity again gives $j(q)\in E_x$. This produces a fixed-point-free involution on a set of five points, a contradiction. Both cases being impossible, every vertex has an outgoing edge.

## Lemma G5. The signs of the incoming edges

Suppose $a>0$. Every positive-sign edge in the notation of Lemma C7 has target height $c<1/2$. If there are two rings, every edge has positive sign.

**Proof.** For $y\to z$, let $w=z'$ be the point on the ring at $y$ witnessing that edge. Orient $n_z$ to have $n_z\cdot(x-z)=c>0$, and set $w-z=\varepsilon h n_z$. By (C.6),

$$
h^2-2\varepsilon ch=k_b,\qquad
n_z\cdot(y-z)=\varepsilon\frac{k_a+h^2}{2h}.
\tag{G.5}
$$

For $\varepsilon=+1$ the vector $n_z$ is the partner direction at $z$, so (G.1) gives $c<h/2<1/2$. In particular (C.7) applies. Even the endpoint $k_b=0$ poses no difficulty, since (G.5) would then require $c=h/2$ for a positive edge.

In the two-ring case $c>0.29$ and $h>0.58$. If $\varepsilon=-1$, (G.5) would give

$$
h=\sqrt{k_b+c^2}-c
\le\sqrt{1-2u+0.29^2}-0.29<0.4.
$$

Here $k_b\le1-2u$ and the function $\sqrt{k+c^2}-c$ decreases with $c$ for fixed $k>0$, and vanishes for $k=0$. This contradiction proves Lemma G5.

## Proof of Theorem G1

**Proof.** If $a=0$, Lemma G2 leaves a single equatorial ring. Every vertex has an outgoing edge by Lemma G4, which contradicts Lemma C6. Suppose then that $a>0$. The ring and reciprocity hypotheses of Lemmas C4–C9 follow from Lemma G2. Lemma G4 supplies the outgoing edges and Lemma G5 supplies the sign and height restrictions of Lemma C8.

To make the application explicit, in the two-ring case every incoming projection is strictly above the mean at its target by (C.7), so indegrees are at most one. For a single ring, Lemma C7 gives the same indegree bound using the two possible projections $\pm\sqrt{k_a+a^2}$. The arrows must therefore form the directed five-cycle of Lemma C8. The incoming projection at each vertex is strictly below the mean, leaving only the negative sign and a single ring. With $D=\sqrt{k_a+a^2}$, (G.5) now gives $h=D-a$ and incoming projection $-D$. Lemma C9 with $\ell=h$ proves the strict opposite bound $T_->-D$. Its constant $\eta=\sqrt{1-2u}$ is independent of the ring side $L$ used here. This proves Theorem G1.

# Conclusion and scope

A counterexample would fall into one of the three alternatives in the introduction. Proposition A6 and Chapter B exclude the first, Theorem C1 excludes the second, and Theorem G1 excludes the third. This proves the main theorem. $\square$

## Relation to earlier results

Theorem 4.4 of Dolbilin, Garber, Leopold and Schulte excludes a local group containing the whole rotation group of a regular icosahedron. The argument in Chapter B starts with a single transported axis at each site. The sites become vertices of icosahedra, and the centers of those solids need not belong to $X$. This distinction is essential when applying earlier results.

The first proof in Chapter F invokes the two Bieberbach theorems only after establishing a discrete group acting on a component of the midpoint graph. We never extend an arbitrary symmetry of the original closed cluster to a symmetry of $X$. The argument does not address the two stronger conjectures in Dolbilin’s paper for arbitrary Delone sets, or give a sharp regularity radius.

## References

1. N. Dolbilin. [Local Groups in Delone Sets](https://arxiv.org/abs/2011.00558). 2020. Section 2, Conjecture 3.
2. N. Dolbilin, A. Garber, U. Leopold and E. Schulte. [On the regularity radius of Delone sets in three dimensions](https://arxiv.org/abs/1909.05805). Sections 4 and 7.
3. H. Abels. [Discrete groups of affine isometries](https://www.heldermann-verlag.de/jlt/jlt09/ABELSPL9903.PDF#page=3). Journal of Lie Theory 9 (1999), 321–349. Both Bieberbach statements appear on p. 323.

## Verification status

The Lean theorem `Fivefold.weak_fivefold` proves the statement defined in `Challenge.lean`. The formal argument keeps the distance scale explicit and uses the finite estimate (F.3) in G3. Several other intermediate results are replaced by direct geometric arguments. The theorem map identifies these differences. The accompanying verification report records the checks and their limits. The manuscript and code are AI-assisted research drafts awaiting independent human review.
