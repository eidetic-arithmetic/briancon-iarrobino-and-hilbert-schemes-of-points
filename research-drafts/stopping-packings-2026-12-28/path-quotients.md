# How many independent obstructions to paths can three arrows sustain?

Jason Gray and Nick Etz · Eidetic Arithmetic · 27 December 2026  
With AI assistance from OpenAI Codex

A large splitting loss forces a large vector space of independent failures of interpolation by small rank steps. We prove this simultaneously along both flags, allowing excursions outside the marked equations. We then construct triples where this stronger obstruction has quadratic dimension on both axes, for typical flags inside **every** kernel of small codimension, even though the sharp small-cutoff count holds. This rules out a universal subquadratic bound on these quotients as a route to weighted splitting.

## 1. The quotient by paths

Let $E\le\operatorname{Hom}(K,W)$ over $\mathbb F_q$, with dimensions $n,m$ for $K,W$. Let $A_h(Z)$ count members of $Z+E$ of rank at most $h$. Write $U_0=m+n+1$ and suppose

$$
\Delta=\log_q(A_h(Z)/A_{h+u}(0))\ge128U_0,\qquad
w=\lfloor\Delta/(16U_0)\rfloor,\quad u\ge0.
$$

Choose a uniform success and uniform flags as in [the strip theorem](tuple-test.tex#L427-L508). At a cell $R\le K,D\le W^*$ of dimensions $j,l$ write $E_{RD}$ for the matrices killing $R$ whose transposes kill $D$. Put

$$
b(X)=\operatorname{rank}(X|_R)+\operatorname{rank}(X^*|_D).
$$

Let $P_{a,c}$ consist of endpoints in $E_{RD}$ of paths from zero in $E$ with successive differences of rank at most $a$ and $b(X)\le c$ throughout. This is a subspace. Concatenate paths after translating the second by the first endpoint, and scale paths. Let $d$ be the minimum codimension in $E_{RD}$ of a linear subspace of maximum rank at most $h+u$.

**Theorem 1.** Except with probability $q^{-\Omega(\Delta)}$, at every cell with $\Delta/8\le d\le\Delta/4$, every minimizing subspace $L$ contains $P_{w+u,w}$. In particular the quotient has dimension at least $\Delta/8$. These cells meet every monotone path to either far edge. The same conclusion holds for any $a,c$ with $a\le w+u,c\le w$.

**Proof.** Count all $X\in E$ of rank in $[h-w,h+u]$ with $b(X)\le w$, dividing by $|E_{RD}|$. The expectation is at most

$$
256(w+1)^2 q^{-\Delta+(j+l)w+(n+m)w}.
$$

Indeed the probability of a specific cell is bounded by $|E_{RD}|$ divided by $A_h(Z)$ and the two Gaussian coefficients counting the marks in the chosen kernel planes. For a fixed $X$ of rank $r$, if its restriction has rank $i$, choose a $(j-i)$-plane in its kernel then extend. Relative to the Gaussian denominator the cost is at most

$$
16 q^{(j-i)(n-r-j+i)+i(n-j)-j(n-h-j)}
=16 q^{j(h-r)+i(r+j-i)}
\le16 q^{jw+in}.
$$

The last inequality uses feasibility $j-i\le n-r$. Transpose for the other mark and sum. Markov and a union bound give a ratio below $q^{-\Delta/2}$ everywhere except with probability $q^{-\Omega(\Delta)}$.

Consequently every affine coset $X+L$ with $b(X)\le w$ and maximum rank at most $h+u$ has maximum strictly below $h-w$. Otherwise the finite-field minor bound [here](rank-drops.tex#L53-L68) gives at least $q^{-m-\Delta/4}|E_{RD}|$ matrices in the forbidden band. Along a path the maximum on the moving coset changes by at most $w+u$ per step. Starting at $L$, it can never cross. At the endpoint every nonzero scalar multiple gives the same coset maximum by scaling. Adjoining that endpoint to $L$ therefore preserves its rank bound, forcing membership by minimal codimension. The edge assertion follows as in the strip theorem since each step decreases $d$ by at most $\max(m,n)$, from at least $\Delta$ to zero. $\square$

For a weighted loss $q^{N z}$ with $z\to\infty$, [the slack reduction](tuple-test.tex#L387-L425) supplies a graph with $u=\lfloor z/12\rfloor$ for triples and $\Delta\ge Nz/2-\log_q4$. Thus the dimension forced is $\Omega(Nz)$ with both path allowances growing proportionally to $z$. The same applies to a family above the [common-kernel threshold](common-kernels.tex#L170-L245) by first realizing a weighted loss. The earlier strip only quotiented by sums of small matrices. Here each summand may take arbitrarily many steps through different errors.

## 2. A quadratic quotient in both directions

**Theorem 2.** For even $s$ tending to infinity put $m=n=3s/2$, and take independent uniform triples $S_i:k^s\to W$, $T_i:K\to k^s$. Put $Q_i=T_i^*$ and

$$
\Phi(F)=\sum_{i=1}^3 S_i F T_i,\qquad E=\operatorname{im}\Phi.
$$

With probability tending to one the following hold for some absolute $\epsilon>0$.

1. For every shift and $0\le h\le\epsilon s$ the log count is at most $2sh/3-h^2/9+O(s)$, attained to this precision at zero.
2. Inside **any** subspace of $K$ of codimension $\le\epsilon s$, draw a uniform flag. Except with probability $q^{-\Omega(s)}$, simultaneously at every level $.59s\le j\le .61s$, the axis cell $(R_j,0)$ has $P_{\lfloor\epsilon s\rfloor,\lfloor\epsilon s\rfloor}\text{ of dimension at most } .008s^2+O(1)$ and $\dim E_{R_j,0}\ge .085s^2$. The transposed assertion holds on the same instance. The two flags may be drawn inside the two kernels of any one successful output.

**Proof.** Use $\theta=.01$. Both $S,Q$ have expansion at least $2.2t$ on all $t$-spaces for $1\le t\le\theta s$ with high probability. Indeed the union bound for images contained in a $b$-plane has exponent

$$
t(s-t)-(3t-b)(1.5s-b)
$$

up to a factor 16. At $b\le2.2t$ this is at most $-.17st$. They also satisfy global expansion $1.5$ and local expansion $2t+1$ in this range by [the calculation for balanced triples](two-pivots.tex#L353-L370). Thus [Theorem 1.1](two-pivots.tex#L34-L81) applies with both local slopes two. We verify injectivity below to pass from parameters to outputs.

For fixed $F$ of rank $t$, $\Phi(F)$ is distributed as the product of independent uniform matrices of sizes $m\times 3t$ and $3t\times m$. At first rank $b$, the probability of product rank at most $a$ is at most

$$
16q^{-(m-b)(3t-b)-mb+a(m+b)}
$$

including the probability of first rank $b$. Condition on the first matrix and factor the remaining rank-$\le a$ matrix through $a$ coordinates. The cost before the error is at least $3mt-9t^2/4$ by completing the square. Subtracting the parameter exponent $t(2s-t)$ leaves at least $1.25st$. Thus with high probability every output of rank $\le\epsilon s$ comes from rank $t<.002s$, taking $\epsilon\le10^{-5}$ and summing the polynomial number of labels. For $t\le\theta s$ the two local expansions and the product rank inequality give $\operatorname{rank}\Phi(F)\ge1.4t$. In particular the map is injective, proving part 1.

Only a single interval of parameter ranks needs to be blocked. Put $j_0=\lceil .59s\rceil$. For a fixed $j_0$-plane $R$ the restricted triple $T_i|_R$ has uniform adjoints. The same union bound for the adjoints with $.004s\le t\le .01s$ gives failure probability at most

$$
16\sum_t q^{t(s-t)-1.9t(.59s-1.1t)}\le q^{-.00035s^2}
$$

for expansion $1.1$ in this interval, for large $s$. By Markov, for typical arrows the fraction of bad planes is at most $q^{-.00016s^2}$. Restricting the sampling to any ambient subspace of codimension $e\le\epsilon s$ multiplies this by at most $4q^{ej_0}$ by the Gaussian bounds. This is uniform without a union bound over ambient spaces. Expansion persists on enlarging the plane.

For such a flag, $\operatorname{rank}(\Phi(F)|_{R_j})\ge .3t$ throughout this interval by factoring through $3t$ coordinates and using the two slopes $2.2,1.1$. Lift a path uniquely to parameters. Its increments have rank below $.002s$ by the small-output estimate. The first parameter rank reaching $.004s$ would be below $.006s$ and would violate the path error bound. Thus every endpoint has parameter rank below $.004s$. The endpoint subspace has dimension at most $.008s^2+O(1)$ by factoring all its parameters through $\lfloor .004s\rfloor$ dimensions. The full cell has dimension at least $s^2-mj\ge .085s^2$. This proves the claimed quadratic quotient. Transpose and intersect the two high probability events. $\square$

The example also works for flags of a successful matrix chosen after the arrows. Indeed at these cells every space of maximum rank at most $h+u\le\epsilon s$ has dimension at most $.004s^2+O(1)$ by the small-output estimate and factorization. Hence $d\ge .081s^2-O(1)$. The remaining issue is whether those spaces can occur together with a sufficiently large mass of compatible kernels. Large path quotients on their own cannot answer it.
