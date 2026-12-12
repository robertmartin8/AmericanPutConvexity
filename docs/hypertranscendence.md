# Hypertranscendence of the American put exercise boundary

**Robert Martin · 12 December 2026 · Preliminary research note with Lean 4 formalization**

For the Black–Scholes American put, the optimal exercise level satisfies **no algebraic differential equation over $\mathbb C(\tau)$ on any open interval of positive remaining maturities**. The same holds for the logarithm of the level relative to strike.

[Lean statement, including the stopping problem](../AmericanPutConvexity/Hypertranscendence.lean#L114) · [Main proof](../AmericanPutConvexity/Hyper/PhysicalHyper.lean#L85) · [Distinct shifts and recurrences](../AmericanPutConvexity/Hyper/ShiftMain.lean)

## Statement

Fix strike $K>0$, interest rate $r>0$, volatility $\sigma>0$ and dividend yield $q\ge 0$. All parameters are constant. For remaining time $\tau>0$, set

$$
V(S,\tau)=\sup_{0\le\theta\le\tau}
\mathbb E\left[e^{-r\theta}\left(K-S e^{(r-q-\sigma^2/2)\theta+\sigma W_\theta}\right)^+\right].
$$

The supremum is over stopping times of the usual Brownian filtration. Let $B(\tau)$ be the upper endpoint of the set of spots at which immediate exercise is optimal.

**Theorem.** We have $0<B(\tau)<K$. Take either $f=B$ or $f=\log(B/K)$. Then $f$ is real analytic on $(0,\infty)$. For every integer $n\ge 0$ and every nonzero polynomial $P\in\mathbb C[t,X_0,\ldots,X_n]$, the function

$$
\tau\longmapsto P\big(\tau,f(\tau),f'(\tau),\ldots,f^{(n)}(\tau)\big)
$$

has only finitely many zeros on each compact subset of $(0,\infty)$. Clearing denominators gives the obstruction over $\mathbb C(\tau)$.

This proves the exercise-boundary assertion of [Charlie Yan, Conjecture 8.2](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7435319), posed for $q=0$ and $2r=\sigma^2$, and extends it to all the parameters above. The result leaves room for integral equations, infinite series and other representations.

**Further consequence.** Derivatives at finitely many distinct maturity shifts are jointly algebraically independent over the rational functions in time. Choose one observable at each shift. For $\Delta>0$ and $x_j=B(b+j\Delta)$, no nonzero polynomial in $j,x_j,\ldots,x_{j+m}$ vanishes for all sufficiently large integers $j$.

## Proof outline

1. Starting from Brownian stopping, obtain real analyticity, a holomorphic extension on a right half-plane and a signed Laplace density for the gap above the perpetual log boundary. See [Brownian.lean](../AmericanPutConvexity/Hyper/Brownian.lean). [Hedenmalm](https://doi.org/10.1016/j.jmaa.2005.03.082) studied the first spectral singularity and the large-time expansion.
2. Localize the inverse Laplace transform at integer multiples of the first threshold. With normalized time $\sigma^2\tau/2$, write $k=2r/\sigma^2$, $h=2q/\sigma^2$ and $\rho=k+(k-h-1)^2/4$. At threshold $j\rho$, differentiating in normalized time multiplies the leading coefficient by $-j\rho$. Products give products of formal series. An algebraic differential equation would therefore impose a polynomial relation on a particular formal series.
3. Such a relation would put the coefficients in a finitely generated field. Reduction modulo large primes $p$ at the adjacent indices $p,p+1$ forces new square roots that cannot all belong to that field. This rules out the relation. See [the arithmetic obstruction](../AmericanPutConvexity/Hyper/Obstruction.lean) and [the transfer to the boundary](../AmericanPutConvexity/Hyper/PacketPhysical.lean).

## Reproduce the verification

Use the repository's pinned Lean toolchain and Lake manifest. From a Git checkout run

~~~sh
lake exe cache get
lake build AmericanPutConvexity.Hypertranscendence
python3 tools/replay_hypertranscendence.py
~~~

The dedicated build checks the axiom lists for seven statements. The last command builds the target and runs [the repository's dependency checker](../tools/ProofDependencyAudit.lean) on their combined proof dependencies. It replays them in a fresh Lean kernel environment and writes `.lake/hypertranscendence-audit.json`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Unrelated upstream declarations can emit warnings during the build.

The note and formalization were produced with substantial AI assistance. This is a preliminary release for independent review.
