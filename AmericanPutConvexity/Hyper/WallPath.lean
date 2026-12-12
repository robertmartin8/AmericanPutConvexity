import AmericanPutConvexity.Hyper.WallWeights

/-! # Radial profiles and their integral in maturity -/

namespace AmericanPutConvexity.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

def zone (ρ T δ : ℝ) := {w : ℂ | 0 < w.re ∧ Real.exp (-ρ*T) * small ‖w‖ < δ}

structure Radial (E : Set ℂ) : Prop where
  pos : ∀ {w : ℂ}, w ∈ E → 0 < w.re
  seg : ∀ {w : ℂ}, w ∈ E → ∀ s ∈ Ioc (0:ℝ) 1, (s:ℂ) * w ∈ E

def Bounded (E : Set ℂ) (M : ℝ) (V : ℂ → ℂ) :=
  ∀ ⦃w : ℂ⦄, w ∈ E → ‖V w‖ ≤ M * shape ‖w‖

def Smooth (E : Set ℂ) (V : ℂ → ℂ) :=
  ∀ ⦃w : ℂ⦄, w ∈ E → DifferentiableAt ℂ V w

def travel (ρ T : ℝ) (V : ℂ → ℂ) (w : ℂ) : ℂ :=
  w * ∫ s in Ioo (0:ℝ) 1, Complex.exp (-(ρ:ℂ) * ((T:ℂ) + (s:ℂ) * w)) * V ((s:ℂ) * w)

def hover (V : ℂ → ℂ) (w : ℂ) (s : ℝ) : ℂ := V w - V ((s:ℂ)*w)

end
end AmericanPutConvexity.Hyper.Wall
