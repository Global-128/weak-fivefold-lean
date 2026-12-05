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
