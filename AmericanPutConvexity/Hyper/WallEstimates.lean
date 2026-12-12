import AmericanPutConvexity.Hyper.WallSolve

/-! # Uniform estimates separating old and new history -/

namespace AmericanPutConvexity.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

def Motion (E : Set ℂ) (c : ℝ) (X : ℂ → ℂ) : Prop :=
  ∀ ⦃w : ℂ⦄, w ∈ E → ∀ s ∈ Ioo (0:ℝ) 1,
    ‖hover X w s‖ ≤ c * min ((1-s)*‖w‖) 1

structure NewBound (A C : ℝ) : Prop where
  size : ∀ {E : Set ℂ} {M c : ℝ} {X U : ℂ → ℂ}, Radial E → 0 ≤ M → 0 ≤ c → c ≤ A →
    ContinuousOn X E → ContinuousOn U E → Motion E c X → Bounded E M U →
    ∀ {w}, w ∈ E → ‖recent X U w‖ ≤ C * c * M * small ‖w‖ * shape ‖w‖
  diff : ∀ {E : Set ℂ} {M c N e : ℝ} {X Y U V : ℂ → ℂ},
    Radial E → 0 ≤ M → 0 ≤ c → c ≤ A → 0 ≤ N → 0 ≤ e →
    ContinuousOn X E → ContinuousOn Y E → ContinuousOn U E → ContinuousOn V E →
    Motion E c X → Motion E c Y → Bounded E M U → Bounded E M V →
    Motion E e (X-Y) → Bounded E N (U-V) →
    ∀ {w}, w ∈ E → ‖recent X U w - recent Y V w‖ ≤ C * (c*N+e*M) * small ‖w‖ * shape ‖w‖

namespace Data

structure OldBound (D : Data) (a C : ℝ) : Prop where
  size : ∀ {T}, a ≤ T → ∀ {w d : ℂ}, 0 < w.re → ‖d‖ ≤ small ‖w‖ →
    ‖D.old T w d‖ ≤ C * shape ‖w‖
  diff : ∀ {T}, a ≤ T → ∀ {w d e : ℂ}, 0 < w.re → ‖d‖ ≤ small ‖w‖ → ‖e‖ ≤ small ‖w‖ →
    ∀ {r : ℝ}, 0 ≤ r → ‖d-e‖ ≤ r * small ‖w‖ →
      ‖D.old T w d - D.old T w e‖ ≤ C * r * shape ‖w‖

def oldMajor (R u : ℝ) := (min u 1 + small R) / amp (R+u)

end Data

end
end AmericanPutConvexity.Hyper.Wall
