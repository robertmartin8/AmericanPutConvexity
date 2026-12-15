import AmericanPutConvexity.Stopping.PlanePricingDerivative
import AmericanPutConvexity.Stopping.ActualHeatTheta
import AmericanPutConvexity.Boundary.DirichletHalfLine

/-! # Smooth heat solutions and their spatial derivatives -/

namespace AmericanPutConvexity.Price
open Set Filter Stopping
open scoped Topology ContDiff
noncomputable section

abbrev Plane := ℝ × ℝ → ℝ
abbrev X (f : Plane) := heatPartial f (1,0)
abbrev Tm (f : Plane) := heatPartial f (0,1)

/-- In this file the first coordinate is space. -/
structure Caloric (u : Plane) (U : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen U
  smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ u z
  heat : ∀ z ∈ U, Tm u z = (1/2) * X (X u) z

variable {u : Plane} {U : Set (ℝ × ℝ)} {x t : ℝ}

theorem Caloric.dx (h : Caloric u U) (hz : (x,t) ∈ U) :
    HasDerivAt (fun y => u (y,t)) (X u (x,t)) x :=
  heatPartial_time ((h.smooth _ hz).differentiableAt (by simp))

theorem Caloric.dt (h : Caloric u U) (hz : (x,t) ∈ U) :
    HasDerivAt (fun s => u (x,s)) ((1/2) * X (X u) (x,t)) t :=
  h.heat _ hz ▸ heatPartial_space ((h.smooth _ hz).differentiableAt (by simp))

theorem Caloric.next (h : Caloric u U) : Caloric (X u) U := by
  refine ⟨h.isOpen,fun z hz => heatPartial_smoothAt (h.smooth z hz) _,?_⟩
  intro z hz
  have he : Tm u =ᶠ[𝓝 z] (fun p => (1/2) * X (X u) p) :=
    (h.isOpen.eventually_mem hz).mono fun p hp => h.heat p hp
  have hd := ((heatPartial_smoothAt (heatPartial_smoothAt (h.smooth z hz) (1,0))
    (1,0)).differentiableAt (by simp)).hasFDerivAt.const_mul (1/2)
  have he' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) (he.fderiv_eq.trans hd.fderiv)
  exact (heatPartial_comm ((h.smooth _ hz).of_le (WithTop.coe_le_coe.mpr le_top))
    (1,0) (0,1)).trans he'

theorem Caloric.iter (h : Caloric u U) (n : ℕ) : Caloric (X^[n] u) U := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next

theorem Caloric.jet (h : Caloric u U) (n : ℕ) (hz : (x,t) ∈ U) :
    iteratedDeriv n (fun y => u (y,t)) x = X^[n] u (x,t) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hc : ContinuousAt (fun y => (y,t)) x := by fun_prop
    have he : iteratedDeriv n (fun y => u (y,t)) =ᶠ[𝓝 x] (fun y => X^[n] u (y,t)) :=
      (hc.eventually (h.isOpen.eventually_mem hz)).mono fun _ hy => ih hy
    rw [iteratedDeriv_succ,he.deriv_eq,Function.iterate_succ_apply']
    exact ((h.iter n).dx hz).deriv

theorem caloric_of_price {k h : ℝ} (ho : IsOpen U)
    (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ u z) (hp : ∀ z ∈ U, pricingOperator k h u z = 0) :
    Caloric (heatFromPrice u k h) {z : ℝ × ℝ | (z.1,z.2/2) ∈ U} := by
  have hf (z : ℝ × ℝ) (hz : (z.1,z.2/2) ∈ U) :
      ContDiffAt ℝ ∞ (heatFromPrice u k h) z := heatFromPrice_contDiffAt (hs _ hz)
  refine ⟨ho.preimage (show Continuous (fun z : ℝ × ℝ => (z.1,z.2/2)) by fun_prop),hf,?_⟩
  rintro ⟨x,s⟩ hz
  have he := heatFromPrice_equation (h := h) (k := k) (x := x) (s := s) (hs _ hz) (hp _ hz)
  rw [(heatPartial_space ((hf _ hz).differentiableAt (by simp))).deriv,
    heatPartial_spatial_second (hf _ hz)] at he
  exact he

end
end AmericanPutConvexity.Price
