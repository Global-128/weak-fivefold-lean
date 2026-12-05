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
