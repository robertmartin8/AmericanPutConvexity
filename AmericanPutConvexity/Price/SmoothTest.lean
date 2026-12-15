import AmericanPutConvexity.Price.Caloric
import AmericanPutConvexity.Stopping.ActualSmoothComparison
import AmericanPutConvexity.Stopping.PricingDirichlet
import AmericanPutConvexity.Boundary.OneSidedContact

/-! # A homogeneous pricing solution glued to zero along a moving wall

A stationary first derivative suffices at the contact. In particular, we
do not differentiate the stopping price twice there.
-/

namespace AmericanPutConvexity.Price
open Set Filter Stopping Boundary
open scoped Topology ContDiff
noncomputable section

structure Classical (k h : ℝ) (f : Plane) (z : ℝ × ℝ) : Prop where
  space : ContDiffAt ℝ 2 (fun x => f (x,z.2)) z.1
  time : DifferentiableAt ℝ (fun t => f (z.1,t)) z.2
  pde : pricingOperator k h f z = 0

variable {k h x t : ℝ} {u v : Plane} {z : ℝ × ℝ} {b : ℝ → ℝ}

theorem Classical.of_smooth (hs : ContDiffAt ℝ ∞ u z) (he : pricingOperator k h u z = 0) :
    Classical k h u z := by
  refine ⟨?_,?_,he⟩
  · exact (hs.of_le (WithTop.coe_le_coe.mpr le_top)).comp z.1
      (show ContDiffAt ℝ 2 (fun y => (y,z.2)) z.1 by fun_prop)
  · exact (hs.differentiableAt (by simp)).comp z.2
      (show DifferentiableAt ℝ (fun y => (z.1,y)) z.2 by fun_prop)

theorem Classical.neg (hu : Classical k h u z) : Classical k h (fun p => -u p) z :=
  ⟨hu.space.neg,hu.time.neg,by rw [pricingOperator_neg,hu.pde,neg_zero]⟩

private theorem pricing_sub (hs : ContDiffAt ℝ 2 (fun y => u (y,z.2)) z.1)
    (ht : DifferentiableAt ℝ (fun s => u (z.1,s)) z.2)
    (hs' : ContDiffAt ℝ 2 (fun y => v (y,z.2)) z.1)
    (ht' : DifferentiableAt ℝ (fun s => v (z.1,s)) z.2) (k h : ℝ) :
    pricingOperator k h (fun p => u p - v p) z =
      pricingOperator k h u z - pricingOperator k h v z := by
  have he : deriv (deriv (fun y => u (y,z.2) - v (y,z.2))) z.1 =
      deriv (deriv (fun y => u (y,z.2))) z.1 - deriv (deriv (fun y => v (y,z.2))) z.1 := by
    simpa [iteratedDeriv_succ] using iteratedDeriv_fun_sub (n := 2) hs hs'
  unfold pricingOperator
  rw [deriv_fun_sub ht ht',he,deriv_fun_sub (hs.differentiableAt (by norm_num))
    (hs'.differentiableAt (by norm_num))]
  ring

theorem Classical.sub (hu : Classical k h u z) (hv : Classical k h v z) :
    Classical k h (fun p => u p - v p) z :=
  ⟨hu.space.sub hv.space,hu.time.sub hv.time,by
    rw [pricing_sub hu.space hu.time hv.space hv.time,hu.pde,hv.pde,sub_self]⟩

theorem Classical.congr (hu : Classical k h u z) (he : u =ᶠ[𝓝 z] v) :
    Classical k h v z := by
  have ht : (fun s => v (z.1,s)) =ᶠ[𝓝 z.2] (fun s => u (z.1,s)) :=
    he.symm.comp_tendsto (show Tendsto (fun s => (z.1,s)) (𝓝 z.2) (𝓝 z) by
      exact (continuous_const.prodMk continuous_id).tendsto _)
  have hx : (fun y => v (y,z.2)) =ᶠ[𝓝 z.1] (fun y => u (y,z.2)) :=
    he.symm.comp_tendsto (show Tendsto (fun y => (y,z.2)) (𝓝 z.1) (𝓝 z) by
      exact (continuous_id.prodMk continuous_const).tendsto _)
  refine ⟨hu.space.congr_of_eventuallyEq hx,hu.time.congr_of_eventuallyEq ht,?_⟩
  unfold pricingOperator
  rw [ht.deriv_eq,hx.deriv.deriv_eq,hx.deriv_eq,← he.self_of_nhds]
  exact hu.pde

private theorem Classical.test (hu : Classical k h u (x,t)) (hs : ContDiff ℝ 3 v)
    (he : v (x,t) = u (x,t)) (hm : ∀ᶠ p in 𝓝 (x,t), u p ≤ v p) :
    pricingOperator k h v (x,t) ≤ 0 := by
  let f (p : ℝ × ℝ) := u p - v p
  have hv : ContDiffAt ℝ 2 (fun y => v (y,t)) x :=
    (hs.contDiffAt.of_le (by norm_num)).comp x
      (show ContDiffAt ℝ 2 (fun y => (y,t)) x by fun_prop)
  have ht : DifferentiableAt ℝ (fun s => v (x,s)) t :=
    (hs.differentiable (by norm_num) _).comp t
      (show DifferentiableAt ℝ (fun s => (x,s)) t by fun_prop)
  have hf : f (x,t) = 0 := sub_eq_zero.mpr he.symm
  have hx : IsLocalMax (fun y => f (y,t)) x := by
    have hc : ContinuousAt (fun y => (y,t)) x := by fun_prop
    exact (hc.eventually hm).mono fun y hy => (sub_nonpos.mpr hy).trans hf.ge
  have hy : IsLocalMax (fun s => f (x,s)) t := by
    have hc : ContinuousAt (fun s => (x,s)) t := by fun_prop
    exact (hc.eventually hm).mono fun s hy => (sub_nonpos.mpr hy).trans hf.ge
  have hp : 0 ≤ pricingOperator k h f (x,t) := by
    simp only [pricingOperator,hx.deriv_eq_zero,hy.deriv_eq_zero,hf,mul_zero,sub_zero,add_zero]
    exact sub_nonneg.mpr (second_deriv_nonpos_at_local_max hx
      (hu.space.continuousAt.sub hv.continuousAt))
  unfold f at hp
  rw [pricing_sub hu.space hu.time hv ht,hu.pde] at hp
  exact sub_nonneg.mp hp

structure Fits (k h : ℝ) (b : ℝ → ℝ) (u : Plane) : Prop where
  left : ∀ {x t}, 0 < t → x ≤ b t → u (x,t) = 0
  slope : ∀ {x t}, 0 < t → x ≤ b t → HasDerivAt (fun y => u (y,t)) 0 x
  right : ∀ {x t}, 0 < t → b t < x → Classical k h u (x,t)

theorem Fits.neg (hu : Fits k h b u) : Fits k h b (fun z => -u z) :=
  ⟨fun ht hx => by rw [hu.left ht hx,neg_zero],
    fun ht hx => by exact neg_zero (G := ℝ) ▸ (hu.slope ht hx).neg,fun ht hx => (hu.right ht hx).neg⟩

theorem Fits.test (hu : Fits k h b u) (hb : AntitoneOn b (Ioi 0)) (ht : 0 < t)
    (hs : ContDiff ℝ 3 v) (he : v (x,t) = u (x,t)) (hm : ∀ᶠ p in 𝓝 (x,t), u p ≤ v p) :
    pricingOperator k h v (x,t) ≤ 0 := by
  rcases lt_or_ge (b t) x with hx|hx
  · exact (hu.right ht hx).test hs he hm
  let f (p : ℝ × ℝ) := -v p
  have hz : f (x,t) = 0 := by simp only [f,he,hu.left ht hx,neg_zero]
  have hv : DifferentiableAt ℝ (fun y => v (y,t)) x :=
    (hs.differentiable (by norm_num) _).comp x
      (show DifferentiableAt ℝ (fun y => (y,t)) x by fun_prop)
  have hw : DifferentiableAt ℝ (fun s => v (x,s)) t :=
    (hs.differentiable (by norm_num) _).comp t
      (show DifferentiableAt ℝ (fun s => (x,s)) t by fun_prop)
  have h₁ : ContinuousAt (fun y => (y,t)) x := by fun_prop
  have h₂ : ContinuousAt (fun s => (x,s)) t := by fun_prop
  have hmax : IsLocalMax (fun y => u (y,t) - v (y,t)) x := by
    filter_upwards [h₁.eventually hm] with y hy
    exact (sub_nonpos.mpr hy).trans (sub_eq_zero.mpr he.symm).ge
  have hstat : deriv (fun y => f (y,t)) x = 0 := by
    have hd := hmax.deriv_eq_zero
    rw [deriv_fun_sub (hu.slope ht hx).differentiableAt hv,(hu.slope ht hx).deriv,zero_sub] at hd
    exact (hv.hasDerivAt.neg.deriv).trans hd
  have hxx : deriv (deriv (fun y => f (y,t))) x ≤ 0 := by
    apply second_deriv_nonpos_at_left_stationary_max hv.neg.continuousAt hstat
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h₁.eventually hm),self_mem_nhdsWithin]
      with y hy (hy' : y < x)
    rw [hu.left ht (hy'.le.trans hx)] at hy
    exact (neg_nonpos.mpr hy).trans hz.ge
  have hdt : 0 ≤ deriv (fun s => f (x,s)) t := by
    apply deriv_nonneg_at_left_max hw.neg
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h₂.eventually hm),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht),self_mem_nhdsWithin]
      with s hs (hs₀ : 0 < s) (hs' : s < t)
    rw [hu.left hs₀ (hx.trans (hb hs₀ ht hs'.le))] at hs
    exact (neg_nonpos.mpr hs).trans hz.ge
  have hp : 0 ≤ pricingOperator k h f (x,t) := by
    simp only [pricingOperator,hstat,hz,mul_zero,sub_zero,add_zero]
    exact sub_nonneg.mpr (hxx.trans hdt)
  exact neg_nonneg.mp ((pricingOperator_neg k h v (x,t)) ▸ hp)

end
end AmericanPutConvexity.Price
