import AmericanPutConvexity.Hyper.WindowLimit

/-!
# A square-root Tauberian theorem with a pointwise envelope

Subtract two explicit model tails to obtain a twice continuously
differentiable Fourier transform. Band-limited smoothing and a
one-sided comparison then recover the leading coefficient pointwise.
-/

namespace AmericanPutConvexity.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform
noncomputable section

def edgeFreq (y : ℝ) : ℂ := 2 * Real.pi * (y:ℂ) * Complex.I

def edgeLaplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-z * t) * f t

def edgeWeight (t : ℝ) : ℝ := rayWeight (3/2) t

def edgeModel (t : ℝ) : ℂ :=
  if 1 ≤ t then (((t * Real.sqrt t)⁻¹ : ℝ) : ℂ) else 0

def edgeModel₂ (t : ℝ) : ℂ := edgeModel t / t

def edgeSignal (ρ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  if 0 < t then ((Real.exp (ρ*t) * f t : ℝ) : ℂ) else 0

/-- Only the germ at zero and smoothness elsewhere on the imaginary axis matter. -/
def EdgeBranch (g : ℝ → ℂ) (A : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ A 0 ∧
  (∀ᶠ y : ℝ in 𝓝 0, 𝓕 g y = A (Complex.sqrt (edgeFreq y))) ∧
  ∀ y : ℝ, y ≠ 0 → ContDiffAt ℝ 2 (𝓕 g) y

end
end AmericanPutConvexity.Hyper
