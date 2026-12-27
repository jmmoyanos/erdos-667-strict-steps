# More strict steps in the local clique exponent

*Research note, 27 December 2026. Partial result on [Erdős problem 667](https://erdosproblemaday.com/problem/667).*

## 1. Statement

All graphs are finite and simple. Write $B_p=\binom p2$. Given $p\ge 2$ and
$1\le q\le B_{p-1}+1$, let $H(n;p,q)$ be the minimum clique number of an
$n$-vertex graph in which every $p$ vertices span at least $q$ edges. Put

$$
 c(p,q)=\liminf_{n\to\infty}\frac{\log H(n;p,q)}{\log n},
 \qquad S(p)=\#\{1\le q\le B_{p-1}:c(p,q)<c(p,q+1)\}.
$$

Erdős, Faudree, Rousseau and Schelp ask if $S(p)=B_{p-1}$ for every $p$.
All logarithms below are natural.

**Theorem.** We have

$$
 \liminf_{p\to\infty}\frac{(\log p)^{1/4}}p S(p)
 \ \ge\ \frac{\pi}{2^{5/4}}.
$$

This leaves the full question open. The [LogarithmicWindow argument of
ToskElCalcetin](https://github.com/ToskElCalcetin/erdos-lean/blob/11a8c87045edef68d232d2d4096c30101f4f5b59/problems/Erdos667/LogarithmicWindow/Main.lean#L1910-L1911)
gives, for $p\ge3$, $S(p)\ge p/(16\sqrt{\log_2 p})$. The layer recursion,
its slope-dependent losses and the neighbourhood argument are prior work.
In particular, the function `loss` in the [December note](https://erdosproblemaday.com/submission/b5gfed)
already charges $(1+\beta_j)+(u_j-1)\beta_j=2+\beta_{j+1}$ at each
nonterminal stage, using $J_K\le p/2$ and a uniform bound $3K+5$.
We give a direct induction with cutoff $J_K\le p$ instead. The improvement
comes from integrating over typical slopes and summing rows with their
individual widths. The proof includes both estimates.

## 2. A density cost depending on the slope

Fix irrational $0<\beta<1$. Define

$$
 \beta_0=\beta,\quad u_j=\lceil 1/\beta_j\rceil,\quad
 \beta_{j+1}=u_j\beta_j-1,\quad
 J_0=1,\quad J_{j+1}=u_jJ_j.
$$

Every remainder is irrational and $0<\beta_{j+1}<\beta_j$.
Write $K(P,\beta)=\max\{j:J_j\le P\}$ for an integer $P\ge1$, and put

$$
 D(P,\beta)=5+\sum_{j=0}^{K(P,\beta)-1}(2+\beta_{j+1}).
$$

An empty sum is zero. For fixed $\beta$ the cost is nondecreasing in $P$.

**Lemma 1.** Let $F$ have independence number $\alpha\ge1$ and order at
least $X^{1+\beta}$, where $X=(8P+2)\alpha$. Some $P$ vertices span at least
$(1+\beta)P-D(P,\beta)$ edges.

*Proof.* Induct on $P$, allowing all irrational slopes at each step. Write
$b=1+\beta$ and $u=u_0$. The average degree of $F$ is at least
$|F|/\alpha-1$ by the independent set bound obtained by retaining the
vertices that precede all their neighbours in a random ordering and using
convexity. Thus the average degree is at least $(8P+1)X^\beta$.
Deleting vertices of degree below half the original average leaves a
nonempty induced subgraph $G$ with minimum degree at least $4P X^\beta$.
Indeed, deleting everything would account for fewer than all the edges.

If $u>P-1$, take a star on $P$ vertices in $G$ (a singleton when $P=1$).
Its deficit from $bP$ is $1+\beta P\le1+\beta u<3$. This includes the
base case.

Suppose $u\le P-1$. Around any vertex $v$ in $G$ take the distance
layers $S_i$. We first handle a possible collision. Suppose there is
$1\le i<u$ and $z\in S_i\cup S_{i+1}$ with at least $P$ neighbours in
$S_i$. Start with a shortest path from $v$ to $z$. Its vertex set $W$
has size at most $i+2\le P$, and $b|W|-e_G(W)\le 1+\beta(i+2)$.
Here $e_G(W)$ counts induced edges.

While at least $i$ slots remain, choose a neighbour $x\in S_i$ of $z$
outside $W$ and add a shortest path from $v$ to $x$. This introduces
$1\le m\le i$ vertices and at least $m+1$ new edges. Each new vertex
has a preceding edge on the path, and $xz$ is an additional edge since
$z$ cannot precede $x$ there. The deficit increases by at most
$\beta m-1<0$. Fill the remaining at most $i-1$ slots with unused
neighbours of $v$. Each costs at most $\beta$, so the final deficit is
at most $1+\beta(2i+1)<5$, using $\beta i<1$. This proves the claim in
the collision case.

Otherwise $|S_1|\ge X^\beta$. For $1\le i<u$, each vertex of $S_i$ has
fewer than $P$ neighbours in its own layer and fewer than $P$ in the
preceding layer (just one for $i=1$). Each vertex of $S_{i+1}$ has fewer
than $P$ neighbours in $S_i$. Counting edges between these layers gives

$$
 |S_{i+1}|\ge |S_i|(4P X^\beta-2P)/P \ge |S_i| X^\beta .
$$

Hence $|S_u|\ge X^{u\beta}=X^{1+\beta_1}$. Put
$\ell=\lfloor(P-1)/u\rfloor\ge1$. Since $\ell<P$ and
$(8\ell+2)\alpha(G[S_u])\le X$, induction supplies $\ell$ vertices in
$S_u$ spanning at least $u\beta\ell-D(\ell,\beta_1)$ edges.
Join each to $v$ by a shortest path. The union is connected, has at most
$1+u\ell\le P$ vertices, and uses no edges inside $S_u$ as path edges.
Fill to $P$ using unused neighbours of $v$. We have at least $P-1$
edges in addition to those counted inside the last layer. The deficit
is at most

$$
 D(\ell,\beta_1)+1+\beta(P-u\ell)
 \le D(\ell,\beta_1)+2+\beta_1\le D(P,\beta).
$$

Indeed $1\le P-u\ell\le u$ and each product of the shifted digits
bounded by $\ell$ becomes a product bounded by $P$ after multiplication
by $u$. This proves Lemma 1. $\square$

**Corollary 2.** For integers $0\le h<p$ put $t=h+1+\beta$. Every graph
$F$ of order at least $((8p+2)\alpha(F))^t$ with $\alpha(F)\ge1$ contains
$p$ vertices spanning at least

$$
 tp-D(p,\beta)-h(1+\beta)-h(h+1)/2
$$

edges.

*Proof.* Write $X=(8p+2)\alpha(F)$. An induced subgraph of order
at least $X^s$ with $s>1$ has a vertex of degree at least
$X^s/\alpha(F)-1\ge X^{s-1}$. Pass to its neighbourhood and repeat
$h$ times. The chosen vertices form a clique complete to the final
neighbourhood. Apply Lemma 1 there with $P=p-h$ and slope $\beta$.
Add back the clique, gaining $h(p-h)+\binom h2$ edges, and expand.
$\square$

## 3. The typical cost

**Lemma 3.** For almost every $\beta\in(0,1)$,

$$
 D(p,\beta)/\sqrt{\log p}\longrightarrow 2\sqrt{2}.
$$

*Proof.* We give a coupling for the Engel digits. Under Lebesgue measure,
conditional on an admissible prefix of length $j\ge1$, the variable
$\beta_j$ is uniform on $(0,1/(u_{j-1}-1))$. This follows by induction.
For a possible next digit $m\ge u_{j-1}$ the entire interval
$(1/m,1/(m-1))$ is available, and $x\mapsto mx-1$ maps it linearly onto
$(0,1/(m-1))$. The initial step uses the whole unit interval.

Put $v_j=u_j-1$ and $v_{-1}=1$. The digit process therefore has the same
law as the recursion

$$
 v_j=\lfloor v_{j-1}/U_j\rfloor
$$

with independent uniform variables $U_j$ on $(0,1)$. In this coupling,
$-\log U_j$ have mean one, and $v_j$ is nondecreasing and at least doubles
whenever $U_j<1/2$. Thus $v_j\to\infty$ almost surely. The difference
$\log v_j-\log v_{j-1}+\log U_j$ tends to zero, since taking the floor
changes the ratio by a relative error of at most $1/v_{j-1}$.
The strong law of large numbers and Cesàro averaging give
$\log u_j/j\to1$ almost surely. Consequently $\log J_k/k^2\to1/2$,
and sandwiching $p$ between $J_K$ and $J_{K+1}$ gives
$K(p,\beta)\sim\sqrt{2\log p}$. Also $\beta_{j+1}<1/v_j\to0$ for
almost every original slope. Substitution in $D$ proves the lemma.
$\square$

## 4. Counting strict steps

Write $\gamma_p(r)=c(p,B_p-r)$ for $p-2\le r\le B_p-1$.
This is nonincreasing. In the complement graph $F$, the local condition
is $e_F(W)\le r$ for every $p$-set $W$, and the objective is to minimize
$\alpha(F)$.

We use the elementary upper bound $\gamma_p(r)\le(p-1)/(r+1)$.
For $r\ge p-1$, fix $(p-1)/(r+1)<a<1$. In a random graph on $2n$
vertices with independent edge probability $n^{-a}$ the expected number
of $p$-sets with at least $r+1$ edges is $O_p(n^{p-a(r+1)})=o(n)$.
The probability of an independent set of size
$m=\lceil 6n^a\log n\rceil$ is at most
$(2n)^m\exp(-n^{-a}\binom m2)=o(1)$. Thus some realization has fewer
than $n$ bad sets and independence number below $m$. Delete one vertex
from each remaining bad set and trim to $n$ vertices. Letting $a$ decrease
proves the bound. At $r=p-2$ it is trivial.

Fix $0<\eta<1/2$, $\varepsilon>0$ and $A>0$. Put

$$
 L=(\log p)^{1/4},\quad B=2\sqrt{2}+\varepsilon,\quad
 E_p=\{\beta\in(\eta,1-\eta)\setminus\mathbb Q:D(p,\beta)\le BL^2\}.
$$

These sets are measurable since $K\le\log_2 p$ and each digit is measurable.
By Lemma 3 and dominated convergence, $|E_p|\to1-2\eta$, where bars
denote Lebesgue measure. For $0\le h\le\lfloor AL\rfloor$ put

$$
 W_h=BL^2+2h+h(h+1)/2,\qquad
 r_0=\lceil tp-W_h\rceil-1,\qquad r_1=\lceil tp\rceil ,
 \quad t=h+1+\beta .
$$

For $\beta\in E_p$ and all sufficiently large $p$ both indices are in
the allowed range, uniformly in $h$, since $W_h=O_{A,B}(L^2)=o(p)$
and $tp=O_A(pL)$. Corollary 2 forces any $F$ feasible at $r_0$ to have
$n<((8p+2)\alpha(F))^t$, since $tp-W_h>r_0$. Taking the lower limit
in $n$ with $p,h,\beta$ fixed and using the random graph bound at $r_1$
gives

$$
 \gamma_p(r_0)\ge 1/t > (p-1)/(r_1+1)\ge \gamma_p(r_1).
$$

There is a strict step $s$ with $r_0\le s<r_1$ and
$\gamma_p(s)>\gamma_p(s+1)$. This corresponds to $q=B_p-s-1$.
For each such $s$ the slopes it can cover satisfy

$$
 s<tp\le s+W_h+1 .
$$

Thus at least $p|E_p|/(W_h+1)$ distinct steps are needed for row $h$.
Different rows use disjoint steps for large $p$, since their target
intervals for $tp$ are separated by at least $2\eta p$ and their widths
$W_h+1$ are $o(p)$. Hence

$$
 \frac{L S(p)}{p}
 \ge |E_p|\frac1L\sum_{h=0}^{\lfloor AL\rfloor}
       \frac{1}{B+(h/L)^2/2+(5h/2+1)/L^2}.
$$

The right side converges by Riemann summation to
$(1-2\eta)\int_0^A (B+x^2/2)^{-1}\,dx$.
Now send $A$ to infinity and $\eta,\varepsilon$ to zero.
The integral over the positive half-line is $\pi/\sqrt{2B}$, proving
the theorem. $\square$

## Scope and credit

The argument counts strict steps without locating each of them. It gives
no proof of strictness at every adjacent pair. All graph estimates above
are proved in this note. The [July report](https://erdosproblemaday.com/report/667)
uses the complement formulation and a stronger upper estimate. The
[December submission](https://erdosproblemaday.com/submission/b5gfed)
and its linked Lean source are the starting point for the layer recursion.
The December note credits Yi Yu for the [earlier row count](https://zenodo.org/records/24766120)
and cites [Yu's third note](https://zenodo.org/records/24766131) for the deletion argument.
The metric argument for the digits is the classical growth law for Engel
expansions, included here for completeness. See Erdős, Rényi and Szüsz,
[On Engel's and Sylvester's series](https://users.renyi.hu/~p_erdos/1958-07.pdf#page=10)
(1958), §3, Theorem 3 (Borel). The contribution claimed here is
its use with a slope-dependent graph cost and weighted row count.

Developed with OpenAI Codex (GPT-6), including AI subagents. This draft
has no human referee report or Lean verification. The accompanying
finite checks illustrate the argument and are not premises of the theorem.
