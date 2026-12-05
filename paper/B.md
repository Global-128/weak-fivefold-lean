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
