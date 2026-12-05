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
