# Proof and statement audit

The declarations are in namespace `Four`. [Audit.lean](Audit.lean) prints the definitions and theorem signatures used below. Its output and the subsequent kernel replay are in [verification/check.txt](verification/check.txt).

## 1. Graph and objective

For $0<x<y$, `Adj` compares the absolute integer difference with the list $x,y,y-x,x+y$. The predicate `Standard` bounds every color in $[0,p)$ and imposes $q\le |c(a)-c(b)|\le p-q$ on every edge. For colors in that range this is equivalent to imposing the same bounds on $(c(b)-c(a))\bmod p$. The four pairs used in `Coloring` generate all the required pairs by translation. In particular the two vertices $t+x,t+y$ test the difference $y-x$. Each translate of $(0,x,y,x+y)$ is a clique.

`Exact x y A B` requires $B>0$, $2B\le A$, attainment at $(A,B)$, and $Aq\le pB$ for **every** integer $p$, positive integer $q$ and valid coloring of the whole line. This attained-minimum formulation avoids rounding a real infimum. Restriction to multiples of the gcd and lifting by floor division give the same attainable pairs after reduction.

* [Graph](Four/Graph.lean) — `standard_iff` and `scale_iff`, with negative integers included.
* [Exact](Four/Exact.lean) — `exact_all`, `exact_odd`, `exact_mixed` and the explicit formula `ratio`.
* [Oriented](Four/Oriented.lean) — `four_le`, `parameters` and `lower_odd`.

## 2. Construction

Use coprime odd steps for now. Let $s=0$ for $x\equiv3\bmod4$ and $s=2$ otherwise. Set $P=2y+x-s=4Q+1$, $h=2Q+1$. Choose integers $u,v$ with $ux+vy=1$. The following expression is evaluated modulo $P$.

$$
c(t)=uth+\big(vt-s\lfloor vt/x\rfloor\big)Q .
$$

The identity $yh-(x-s)Q=P(y-Q)$ makes the horizontal increment equal to $h$ modulo $P$. In the vertical direction the increment is $Q$ or $-Q$, according to whether the floor changes by the extra unit and $s=2$. The four pairs of the square meet the separation bounds. When $x\equiv1\bmod4$ and $y=x+2$, one can also take $y$ horizontal and use $s=0$.

[Bezout](Four/Bezout.lean) and [Upper](Four/Upper.lean) prove `bezout`, `tilted_odd`, `upper_odd_period` and `upper_mixed_period`. [Exist](Four/Exist.lean) proves realization of both forms in the tie case.

## 3. A lift using cyclic order

Write $p=4q+r$. A clique forces $r\ge0$. If $r\ge q$ the desired lower bound follows by arithmetic. Suppose $0\le r<q$. Around each clique the four gaps between consecutive colors are at least $q$ with total excess $r$. For a directed edge of clockwise displacement $d$ let $R$ be its rank in cyclic order. Then $R\in\{1,2,3\}$ and $Rq\le d\le Rq+r$. The disjoint intervals make this rank intrinsic to the edge. Define the error $T=4d-Rp$.

Write $h,v$ for horizontal and vertical ranks, $H,V$ for their errors, all based at $t$. Let $J=H(t+y)$ and $W=V(t+x)$. The six possible orders of the other three corners relative to the first give

$$
H+W=V+J,\quad A=H+J\le4r,\quad A-C\le6r,\qquad C=V+W.
$$

If $v=2$ then $A\le2r$. If $h=2$ and $v=3$ then $A-C\le2r$. These sharpenings come from using both parallel edges of a clique together. See [Local](Four/Local.lean), `clique_size`, `rank_range`, `local_bounds`, and [Base](Four/Base.lean) for the three rank patterns.

Let $S_a^n F(t)=\sum_{i=0}^{n-1}F(t+ia)$. The two paths from $t$ to $t+xy$ give

$$
S_x^y H(t)-S_y^x V(t)=kp,\qquad
S_x^y h(t)-S_y^x v(t)+k\equiv0\pmod4 .
$$

Indeed, replace each displacement by the actual color difference minus a whole number of turns. The actual differences telescope. The square identity makes the first difference unchanged under both shifts $x,y$, hence constant by coprimality. Reflecting the palette negates the errors, so take $k\ge0$. See [Winding](Four/Winding.lean), `linked` and `winding`, and [Oriented](Four/Oriented.lean), `orient`.

## 4. Rank obstruction

A horizontal rank 2 propagates vertically and a vertical rank 2 propagates horizontally. An intersection of these two kinds is impossible. At a square where neither is 2, the two ranks sum to 4. On a horizontal path starting there, the vertical ranks stay adjacent and

$$
2 S_x^y h(t)=4y+v(t+xy)-v(t).
$$

The transposed identity holds on the other path. At least one of the two paths has no opposite ranks along it, by the intersection argument. Along this path the transverse rank flips at every step. Both path lengths are odd. The final square again has both ranks adjacent, so the other transverse rank also flips. Subtracting the two identities gives a difference of rank sums congruent to 2 modulo 4. This rules out such a square for $k=0,1$.

For those two possible values of $k$ the same axis must therefore be opposite everywhere, by propagation and connectivity. The two rank sums then have different parities, excluding zero winding. When $k=1$ and horizontal edges are opposite, an all-forward vertical block would require $2y-x+1\equiv0\bmod4$. Thus for $x\equiv1\bmod4$ every block of $x$ vertical steps contains at least one rank 3. See [Ranks](Four/Ranks.lean), `rank_result`.

## 5. A finite averaging argument

Let $B(t)$ be $4r$ at a square with $h=2,v=3$, and zero elsewhere. Then $A-C+B\le6r$. Some $t$ satisfies

$$
2kp+S_y^x B(t)\le yA(t)-xC(t)+xB(t).
$$

To see this, the left minus right side is a sum of differences of translates of bounded functions. For example, $S_x^y H-yH$ is such a sum, as is $y(H-H(\cdot+y))$. Each is a discrete derivative of a bounded integer-valued function. A strictly positive derivative everywhere would force unbounded growth. [Average](Four/Average.lean), `budget`, implements this argument for arbitrary bounded charges. In particular the proof does not need a density limit for the coloring.

The right side is $(y-x)A+x(A-C+B)\le2(2y+x)r$. If $k\ge2$ this already suffices. When $k=1$ and $x\equiv1\bmod4$, vertically opposite edges improve the bound to $2(y+2x)r\le2(2y+x-2)r$. Horizontally opposite edges force the extra $4r$ on the left by the previous step. In every case $p\le Pr$, which yields $Pq\le pQ$. See [Estimate](Four/Estimate.lean), `estimate`, and [Oriented](Four/Oriented.lean), `lower_odd`.

## 6. Equality and periods

At $(P,Q)$ with $Q>1$, $r=1$. The estimates force $k=1$. The vertical-opposite possibility requires $x\equiv1\bmod4$ and $y=x+2$. Otherwise the horizontal rank is always 2. The number of rank-3 vertical edges in an $x$-step block is independent of its start by horizontal invariance and cyclic rotation. The sharp budget and the rank congruence give zero such edges if $x\equiv3\bmod4$ and exactly one otherwise. See [Rigidity](Four/Rigidity.lean), `rigidity`.

With horizontal rank 2 the horizontal error is $2$ or $-2$, and $V(t)+V(t+x)\ge-2$. If $H(t)=-2$, the two horizontal paths starting at $t-x,t$ both lose four units. The paired vertical sums cannot compensate. This forces $H=2$ everywhere. The square then fixes each vertical displacement as $Q$ or $-Q$ according to rank. In the exceptional vertical-opposite case transpose and reflect, obtaining the form with no reversal. See [Tight](Four/Tight.lean), [Saturation](Four/Saturation.lean) and [Form](Four/Form.lean), `normal_form`.

Translations align the reversed edges, if present. Once increments agree, connectivity fixes the remaining palette offset. The two possible axes are distinguished by the circular length across an $x$-edge. Doubling the horizontal increment gives one modulo $P$. When a block contains one reversal, double counting the marks over an $x$ by $d$ array forces $x$ to divide every period $d$. The horizontal return then requires $P$ to divide $d/x$. With no reversal, both increments are constant and coprimality gives period $P$.

[Align](Four/Align.lean), [Unique](Four/Unique.lean), [Period](Four/Period.lean) and [Cycles](Four/Cycles.lean) prove `align`, `unique_mode`, `different_modes`, `horizontal_period` and `mode_periods`. [Classification](Four/Classification.lean) assembles the disjunction and its witnesses in `classification`. For $Q=1$ see `small_case` and `five_periods`, which use overlapping cliques of size five. The symmetry relation permits source translations and palette rotations and reflections. The class count is for this specific relation.

## 7. Unreduced palettes and the obstruction

Assume coprime odd steps. At the optimum $pQ=Pq$ with $P=4Q+1$ implies $(p,q)=m(P,Q)$ for a positive integer $m$. Project by $u(t)=\lfloor c(t)/m\rfloor$. This is a reduced coloring. On an edge where $u$ advances by exactly $Q$ clockwise, the residual $f(t)=c(t)\bmod m$ cannot decrease. If orientation requires reflection, use $-f$ instead.

In the oriented form a tight two-edge path goes from $t+x$ to $t$. There is also a tight step from $t$ to $t+y$ for a forward vertical edge, or to $t+y-x$ for a reversed one. These statements use the axes of the chosen form. The sign is invariant under horizontal steps. Thus $x$ of the latter moves gain $x(y-j)$, where $j$ is zero or one. Since $y\ge2$ on the chosen vertical axis, this is a positive multiple of $x$. Horizontal monotonicity in the opposite direction forces equality along $x$, then along $y$. Connectivity forces a single common residue. For $(1,3)$ the projected colors in each five-clique give a tight cycle, so their residues agree. Conversely, any common residue in the allowed range works by direct scaling.

See [Project](Four/Project.lean), [Routes](Four/Routes.lean), [Slack](Four/Slack.lean), and [Dilation](Four/Dilation.lean) for `project`, `tight_order`, `routes`, `slack_constant` and `dilation`. Only integer palettes are quantified here.

In the strict range $x>1$, $x\equiv1\bmod4$, $y>x+2$, constant consecutive increments would descend to constant increments after removing that common residue. This gives period $P$, contradicting the forced period $xP$. [Obstruction](Four/Obstruction.lean) proves `factor_optimum`, `no_constant_step` and `no_affine` without any real-variable estimate for $\kappa$.

## 8. Mixed parity

Let the even step be $2^k m$ with $m$ odd. In a four-coloring the pair on an odd-step edge is replaced by its complementary pair when translated by the even step. Consequently no odd multiple of the even step can be a multiple of a period. Extracting powers of two gives the necessary divisibility. Conversely the coloring

$$
2\big(\lfloor t/2^k\rfloor\bmod2\big)+(t\bmod2)
$$

admits period $2^{k+1}$ and separates all four distances. [Mixed](Four/Mixed.lean) proves `mixed_period_iff` and `mixed_periods`. Here a period need not be the least period and coprimality is unnecessary.
