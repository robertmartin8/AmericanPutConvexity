import AmericanPutConvexity.Hyper.Rate
import Mathlib.Analysis.Calculus.Taylor

/-! # An obstruction to complete monotonicity via the lower half-plane

Use finite positive exponential sums as an intermediate step. The construction
needs only Taylor's formula with integral remainder, not a representation
theorem for completely monotone functions.
-/

namespace AmericanPutConvexity.Hyper
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

def CompletelyMonotoneFrom (f : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t : ℝ, T ≤ t → ContDiffAt ℝ ∞ f t ∧
    ∀ j : ℕ, 0 ≤ (-1:ℝ)^j * iteratedDeriv j f t

def mixSum (A : ℕ → ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n^2+1), A n j * Real.exp (-((j:ℝ)/n) * t)

def mixTransform (A : ℕ → ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n^2+1), (A n j : ℂ) / (((j:ℝ)/n:ℝ) - z)

structure MixtureBound (A : ℕ → ℕ → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  nonneg : ∀ n j : ℕ, 0 ≤ A n j
  bound : ∀ n : ℕ, ∑ j ∈ Finset.range (n^2+1), A n j ≤ C

def lowerDomain : Set ℂ := {z | z.im < 0}

def HasLowerPick (f : ℝ → ℝ) : Prop :=
  ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P lowerDomain ∧
    (∀ z ∈ lowerDomain, (P z).im ≤ 0) ∧
    ∀ z ∈ lowerDomain, z.re < 0 → P z = rateTransform 0 (fun t => (f t : ℂ)) z

end
end AmericanPutConvexity.Hyper
