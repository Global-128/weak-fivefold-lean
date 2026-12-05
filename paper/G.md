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
