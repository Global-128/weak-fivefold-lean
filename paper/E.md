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
