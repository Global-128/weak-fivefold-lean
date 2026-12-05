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
