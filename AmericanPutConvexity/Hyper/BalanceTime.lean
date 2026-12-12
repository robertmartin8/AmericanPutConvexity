import AmericanPutConvexity.Hyper.BalanceData
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Time derivative of the weighted premium on a finite strip

Joint continuity gives continuity of the integral through expiry.
At positive time the continuous time derivative of the actual price
on a compact rectangle supplies a uniform integrable bound. -/

namespace AmericanPutConvexity.Hyper
open Stopping MeasureTheory Set Filter
open scoped Topology

theorem balance_continuous {k h : ℝ} (hk : 0 < k) (l d L : ℝ) :
    Continuous (balanceMass k h l d L) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t x => Real.exp (-l*x) * canonicalIntrinsicPremium k h x t)
  exact (show Continuous (fun z : ℝ × ℝ => Real.exp (-l*z.2)) by fun_prop).mul
    ((canonicalIntrinsicPremium_continuous (h := h) hk.le).comp continuous_swap)

theorem balance_time {k h l d L t : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (hhk : h ≤ k) (hd : d ≤ L) (ht : 0 < t) :
    HasDerivAt (balanceMass k h l d L) (∫ x in d..L, balanceDensity k h l x t) t := by
  let F := fun s x => Real.exp (-l*x) * canonicalIntrinsicPremium k h x s
  let G := fun s x => balanceDensity k h l x s
  let S := Icc (t/2) (t+1)
  have hS : S ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (lt_add_one t)
  have hpos {s : ℝ} (hs : s ∈ S) : 0 < s := (half_pos ht).trans_le hs.1
  have hF (s : ℝ) : Continuous (F s) :=
    (show Continuous (fun x : ℝ => Real.exp (-l*x)) by fun_prop).mul
      ((canonicalIntrinsicPremium_continuous (h := h) hk.le).comp
        (continuous_id.prodMk continuous_const))
  have hG {s x : ℝ} (hs : 0 < s) :
      ContinuousAt (fun z : ℝ × ℝ => G z.2 z.1) (x,s) :=
    (show ContinuousAt (fun z : ℝ × ℝ => Real.exp (-l*z.1)) (x,s) by fun_prop).mul
      (canonicalPrice_time_deriv_continuousAt hk hh hhk hs)
  have hGt : Continuous (G t) := continuous_iff_continuousAt.mpr (fun x =>
    (hG (x := x) ht).comp (f := fun y => (y,t)) (continuousAt_id.prodMk_nhds continuousAt_const))
  have hc : ContinuousOn (fun z : ℝ × ℝ => G z.2 z.1) (Icc d L ×ˢ S) :=
    fun _ hz => (hG (hpos hz.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) hS
    (Eventually.of_forall (fun s => (hF s).aestronglyMeasurable))
    ((hF t).intervalIntegrable d L) hGt.aestronglyMeasurable _
    (continuous_const.intervalIntegrable d L) _).2
  · refine Eventually.of_forall (fun x hx s hs => ?_)
    rw [uIoc_of_le hd] at hx
    exact hC (x,s) ⟨⟨hx.1.le,hx.2⟩,hs⟩
  · refine Eventually.of_forall (fun x _ s hs => ?_)
    have hp := canonicalPrice_differentiableAt_time (x := x) hk hh hhk (hpos hs)
    exact (hp.hasDerivAt.sub_const (1-Real.exp x)).const_mul (Real.exp (-l*x))

end AmericanPutConvexity.Hyper
