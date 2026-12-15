# No differentially algebraic formula for the American put price

**14 December 2026 · Research note with a Lean 4 proof**

The Black–Scholes formula for a European put uses two evaluations of the normal CDF. **No finite sum of European put formulas can price the American put on any open spot interval in continuation, even at one prescribed maturity.** On any open part of the continuation region, the obstruction extends to every regular elementary formula.

[Maturity theorem](../AmericanPutConvexity/PriceHypertranscendence.lean#L72) · [Closed-form obstruction](../AmericanPutConvexity/PriceHypertranscendence.lean#L55) · [All Lean statements](../AmericanPutConvexity/PriceHypertranscendence.lean) · [Kernel replay](audits/price-dependencies.json)

## Statement

Fix $K,r,\sigma>0$ and $q\ge 0$, all constant. Use the same [Brownian stopping value and contact threshold](../AmericanPutConvexity/Hypertranscendence.lean#L25) as the [exercise-boundary theorem](hypertranscendence.md). For spot $S>0$ and remaining time $\tau>0$ the price is

$$
V(S,\tau)=\sup_{0\le\theta\le\tau}
\mathbb E\!\left[e^{-r\theta}
\left(K-S e^{(r-q-\sigma^2/2)\theta+\sigma W_\theta}\right)^+\right].
$$

The supremum is over stopping times of the usual Brownian filtration. Continuation means $S>B(\tau)$. On the exercise side the price is exactly $K-S$. Write $B_\infty=\lim_{\tau\to\infty}B(\tau)$ and $x=\log(S/K)$.

| Variable allowed to change | What is ruled out in continuation |
|---|---|
| $S$ or $x$, outside an at most countable set of positive maturities | Every nonzero algebraic ordinary differential equation. A single exceptional set works for every strike at fixed $r,q,\sigma$. |
| $x$, **at every positive maturity** | Every nonzero linear ordinary differential equation with polynomial coefficients. In particular no finite combination of the Gaussian expressions below can give the price. |
| $\tau$, **at every fixed $S>B_\infty$** | Every nonzero algebraic ordinary differential equation. The same holds for any one nonzero polynomial in $S\partial_S$ applied to the price before fixing $S$, including delta and gamma up to constant factors. |

The first and third rows assert **hypertranscendence**. For every order $n$ and every nonzero polynomial $P\in\mathbb C[u,Y_0,\ldots,Y_n]$,

$$
 P(u,f(u),f'(u),\ldots,f^{(n)}(u))
$$

has only finitely many zeros on each compact subset of the continuation interval. Clearing denominators covers rational coefficients in $u$. At $S\le B_\infty$ the put is always in exercise. At $S>B_\infty$ the continuation dates form a nonempty open ray. The proofs concern positive remaining time.

The simplest case has no boundary condition in the statement. **For $S=K$, the function $\tau\mapsto V(K,\tau)$ is hypertranscendental on every nonempty open interval of positive maturities.** The same holds for every $S\ge K$, because $B(\tau)<K$.

## Which closed forms?

- **At a prescribed maturity**, start with polynomials $P(x)$, exponentials $e^{P(x)}$ and Gaussian CDFs $\Phi(P(x))$. Allow sums, differences, products, differentiation and antiderivatives in $x$. This includes any finite sum of terms $cS^\alpha\Phi(b\log(S/K)+d)$, with arbitrary real coefficients. A [countable list of such formulas](../AmericanPutConvexity/Price/Gaussian.lean) can hit the correct value at only countably many continuation spots. There is no restriction on how the branch is selected.
- **On the surface**, take any nonempty open set contained in continuation. At each date you may supply a different countable list of formulas in spot, with arbitrary constants such as the exact $B(\tau)$. Even selecting a different formula at each point cannot give the price throughout that set. Here each branch need only be [admissible at the point of use](../AmericanPutConvexity/Price/Expressions.lean). The class contains every real analytic differentially algebraic germ, arithmetic, elementary functions, the normal CDF, composition, differentiation, univariate antiderivatives and smooth local inverses. At a fixed spot, any one countable list of such formulas in time can match the price at only countably many continuation dates.
- **At distinct maturity shifts**, the derivatives of any one of the fixed-spot observables above are jointly algebraically independent over $\mathbb C(\tau)$. For $\Delta>0$, $S>B_\infty$ and $x_n=V(S,b+n\Delta)$, no nonzero polynomial in $n,x_n,\ldots,x_{n+m}$ vanishes for all sufficiently large $n$.

A completely unrestricted use of “closed form” would be ambiguous. The pricing PDE, infinite series, integral equations, and functions outside the stated classes remain available. Integrating a function with spot as a separate parameter can go beyond univariate antidifferentiation. The all-date linear theorem concerns polynomial coefficients in $x=\log(S/K)$. It does not settle general nonlinear equations in spot or even general linear equations with polynomial coefficients in $S$ at the exceptional maturities.

## Why the boundary theorem implies a price theorem

Use $t=\sigma^2\tau/2$, $k=2r/\sigma^2$, $h=2q/\sigma^2$, $2a=k-h-1$, $p=V/K$ and $b(t)=\log(B(\tau)/K)$. Analytically continue the continuation branch in $x$ up to and through the boundary. Let $P_j(t)$ be its $j$th spatial derivative at $x=b(t)$. Smooth fit and the pricing PDE give

$$
 P_2-P_1=k-he^b>0,\qquad
 b'=\frac{kP_1-2aP_2-P_3}{P_2-P_1},\qquad
 P_j'=P_{j+2}+(2a+b')P_{j+1}-kP_j.
$$

The price and payoff touch with equal slopes, so differentiating their equality alone loses the speed. The positive **continuation-side curvature** in the first identity lets the next derivative recover it. Iterating recovers every time derivative of $b$ from a single spatial Taylor series.

A spatial algebraic ODE would put those Taylor coefficients in one finitely generated field over $\mathbb Q$, even if its leading coefficient vanished at contact. Yet outside a countable set, the boundary derivatives at the chosen time are algebraically independent over $\mathbb Q$. Each rational polynomial in them has isolated zeros by the boundary theorem, and there are only countably many such polynomials. This contradiction already proves the open-set obstruction.

For the all-date linear result let $D=\partial_x$. The operator $M_s=x+(t-s)(2D+2a)$ maps solutions of the pricing PDE to solutions and is multiplication by $x$ at $t=s$. Replace every coefficient $A_j(x)$ in a proposed linear identity at $s$ by $A_j(M_s)$. The result solves the PDE with zero data at $s$. Analyticity in time forces it to vanish everywhere, giving a nontrivial linear identity at nearby generic dates. The Gaussian formulas have linear ODEs because their derivatives are polynomial combinations of finitely many functions.

For a **prescribed spot**, one needs more than the boundary's hypertranscendence. The proof transports its local Fourier coefficients to the price gap from the perpetual value. At log-distance $d=\log(S/B_\infty)$ the higher coefficients acquire a factor $e^{-i d\sqrt{\rho(n-1)}}$, where $\rho=k+a^2$. Taking squared absolute values cancels this phase. A calculation at the three indices $p,p+1,p+2$ for arbitrarily large primes $p\equiv3\bmod4$ proves that the squared amplitudes still escape every finitely generated field. This is what removes all exceptional spots.

## Proof map

All public statements are in `AmericanPutConvexity.StatementCheck`. In `arguments n f u` the coordinate `none` is $u$ and `some i` is derivative $i$, starting with the value at $i=0$.

| Public statements | Main steps |
|---|---|
| `price_spot`, `price_log_spot` | [Analytic continuation](../AmericanPutConvexity/Price/Extension.lean), [Taylor coefficients](../AmericanPutConvexity/Price/Taylor.lean), [boundary recovery](../AmericanPutConvexity/Price/WallJets.lean), [exceptional set and market units](../AmericanPutConvexity/Price/Spot.lean) |
| `price_no_closed_form`, `price_no_maturity_formula` | [Countable coincidences](../AmericanPutConvexity/Price/Coincidences.lean), [formula grammar](../AmericanPutConvexity/Price/Expressions.lean) |
| `price_fixed_date`, `price_no_gaussian_formula` | [Propagation](../AmericanPutConvexity/Price/Propagate.lean), [transport of polynomial coefficients](../AmericanPutConvexity/Price/Transport.lean), [fixed date](../AmericanPutConvexity/Price/FixedDate.lean), [finite spans](../AmericanPutConvexity/Price/FiniteSpan.lean), [Gaussian formulas](../AmericanPutConvexity/Price/Gaussian.lean) |
| `price_maturity`, `price_at_or_above_strike`, `price_observable`, `price_regimes` | [Green identity](../AmericanPutConvexity/Price/Green.lean), [Fourier coefficients](../AmericanPutConvexity/Price/AtCenters.lean), [arithmetic](../AmericanPutConvexity/Price/SquaredModulus.lean), [phase cancellation](../AmericanPutConvexity/Price/Phases.lean), [maturity](../AmericanPutConvexity/Price/Maturity.lean), [dates](../AmericanPutConvexity/Price/Dates.lean), [exercise](../AmericanPutConvexity/Price/Exercise.lean) |
| `price_shift_independence`, `price_no_recurrence` | [Shifts](../AmericanPutConvexity/Price/Shifts.lean), [sampling](../AmericanPutConvexity/Price/Grid.lean) |

## Verification

Use the pinned Lean toolchain and Lake manifest. Run the following from the project root, with `lake exe cache get` needed only to populate a new dependency cache.

~~~sh
lake exe cache get
lake build AmericanPutConvexity.PriceHypertranscendence
python3 tools/replay_price_hypertranscendence.py
~~~

The shorter direct implication can also be built separately with `lake build AmericanPutConvexity.Price.Formula`. Its `no_open_formula` excludes arbitrary countable selection of analytic differentially algebraic branches in spot without using the price transform.

The [replay script](../tools/replay_price_hypertranscendence.py) builds the public module, verifies the twelve axiom guards and replays the transitive proof dependencies in a fresh Lean kernel. It rejects missing declarations, `sorryAx`, unsafe or partial dependencies and nonstandard axioms. The report is written to `.lake/price-hypertranscendence-audit.json`. Only `propext`, `Classical.choice` and `Quot.sound` occur. Three warnings from unrelated BrownianMotion declarations during the build lie outside this closure.

The [Lean 4.32.0 replay](audits/price-dependencies.json) verified **87,668 declarations** across all twelve statements, including `price_maturity` and `price_no_closed_form`. It ran on an isolated copy of the staged sources, so the project revision reads `source archive`. To compare a fresh replay with the recorded one, check `source_sha256` for the 557 build inputs and the revision fields for the external packages.

This research note and formalization were produced with substantial AI assistance. They are preliminary results for independent review.
