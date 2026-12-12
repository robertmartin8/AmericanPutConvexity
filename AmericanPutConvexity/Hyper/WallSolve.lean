import AmericanPutConvexity.Hyper.WallPath

/-! # The integral equation for normalized velocity -/

namespace AmericanPutConvexity.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- Bounds on an analytic continuation of the carrying cost and its reciprocal. -/
structure Chart (Q : ℂ → ℂ) (p b B : ℝ) : Prop where
  regular : ∀ {z : ℂ}, ‖z-p‖ ≤ b → DifferentiableAt ℂ Q z
  nz : ∀ {z : ℂ}, ‖z-p‖ ≤ b → Q z ≠ 0
  size : ∀ {z : ℂ}, ‖z-p‖ ≤ b → ‖Q z‖ ≤ B
  inv : ∀ {z : ℂ}, ‖z-p‖ ≤ b → ‖(Q z)⁻¹‖ ≤ B
  lip : ∀ {z u : ℂ}, ‖z-p‖ ≤ b → ‖u-p‖ ≤ b → ‖Q z - Q u‖ ≤ B * ‖z-u‖
  ilip : ∀ {z u : ℂ}, ‖z-p‖ ≤ b → ‖u-p‖ ≤ b → ‖(Q z)⁻¹ - (Q u)⁻¹‖ ≤ B * ‖z-u‖

def recent (X U : ℂ → ℂ) (w : ℂ) : ℂ :=
  w * ∫ s in Ioo (0:ℝ) 1, kernel (hover X w s) (((1-s:ℝ):ℂ) * w) * U ((s:ℂ)*w)

namespace Data

structure Model (D : Data) (Q : ℂ → ℂ) : Prop where
  exterior : D.Exterior
  lip : D.Lip
  extends_q : ∀ y : ℝ, Q y = (D.q y : ℂ)
  entire : Differentiable ℂ Q

def V (D : Data) (t : ℝ) : ℝ := D.J t / D.q (D.F t)

def actual (D : Data) (T : ℝ) (w : ℂ) : ℂ := D.V (T+w.re)

def old (D : Data) (T : ℝ) (w d : ℂ) : ℂ :=
  (D.M:ℂ) * kernel (((D.L - D.F T:ℝ):ℂ)+d) ((T:ℂ)+w) -
    ∫ y in Ioo (D.F T) D.L,
      kernel (((y - D.F T:ℝ):ℂ) + d) (((T-D.τ y:ℝ):ℂ)+w) * (D.mass y:ℂ)

def costAt (D : Data) (Q : ℂ → ℂ) (T : ℝ) (U : ℂ → ℂ) (w : ℂ) : ℂ :=
  Q ((D.F T : ℂ) - travel D.ρ T U w)

def phi (D : Data) (Q : ℂ → ℂ) (T : ℝ) (U : ℂ → ℂ) (w : ℂ) : ℂ :=
  (D.old T w (travel D.ρ T U w) - recent (travel D.ρ T U) (D.costAt Q T U * U) w)
    * (D.costAt Q T U w)⁻¹

end Data

end
end AmericanPutConvexity.Hyper.Wall
