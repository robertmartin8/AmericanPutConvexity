import AmericanPutConvexity.Hyper.Balance
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # A weighted growth test for differential equations at expiry -/
namespace AmericanPutConvexity.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff ComplexOrder
noncomputable section

/-- The time under the logarithmic substitution. -/
def expiryTime (x : ℝ) : ℝ := Real.exp (-2*x)

/-- Ratio to the square-root time scale. -/
def expiryRatio (f : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp x * f (expiryTime x)

/-- Growth strictly between a constant and a linear function in log time. -/
def ExpiryGrowth (g : ℝ → ℝ) : Prop :=
  Tendsto g atTop atTop ∧ Tendsto (fun x => g x / x) atTop (𝓝 0)

/-- A purported classical relation on a punctured expiry interval. -/
def ExpiryEquation (f : ℝ → ℝ) (n : ℕ) (P : ℕ → Polynomial ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), ContDiffAt ℝ n f t) ∧
  (∀ᶠ t in 𝓝[>] (0:ℝ), ∑ j ∈ Finset.range (n+1), (P j).eval t * iteratedDeriv j f t = 0)

/-- Polynomial coefficients with at least one nonzero constant term. -/
def ExpiryUnit (n : ℕ) (P : ℕ → Polynomial ℝ) : Prop :=
  ∃ i ≤ n, (P i).eval 0 ≠ 0

/-- The original derivatives, all normalized at the same scale. -/
def expiryJet (f : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  Real.exp ((1-2*(i:ℝ))*x) * iteratedDeriv i f (expiryTime x)

/-- The nonconstant modes are bounded by a decaying exponential. -/
def ExpirySmall (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, |g x| ≤ C * Real.exp (-x)

/-- Test written in divergence form in log time. -/
def expiryDiv (g : ℝ → ℝ) (n : ℕ) (P : ℕ → Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), iteratedDeriv i (fun u => (P i).eval (expiryTime u) * g u) x

end
end AmericanPutConvexity.Hyper
