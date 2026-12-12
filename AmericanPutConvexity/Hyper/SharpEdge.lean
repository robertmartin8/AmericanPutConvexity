import AmericanPutConvexity.Hyper.FirstCut
import AmericanPutConvexity.Geometry.SharpLower

/-! # A singularity for the actual exercise boundary, without any continuation input -/
namespace AmericanPutConvexity.Hyper
open Geometry Stopping Filter
open scoped Topology
noncomputable section

variable {k h : ℝ}

theorem canonical_weighted_floor (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → 0 < t →
      c ≤ t * Real.sqrt t * Real.exp (speed k h ^ 2 * t) *
        (canonicalLogBoundary k h t - Real.log (floorPrice k h)) := by
  let v := speed k h
  let C := lowerCoeff v (beta k h) (Real.log (floorPrice k h))
  have hc : 0 < C := lowerCoeff_pos (beta_pos hk h) (floor_log_neg hk h)
  refine ⟨C/4,by positivity,?_⟩
  intro t ht hp
  have he : Real.exp (3/2*Real.log (1+t)) = (1+t)*Real.sqrt (1+t) := by
    rw [show 3/2*Real.log (1+t) = Real.log (1+t) + Real.log (1+t)*(1/2) by ring,
      Real.exp_add, Real.exp_log (by positivity), Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity)]
  have hr : Real.sqrt (1+t) ≤ 2*Real.sqrt t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt hp.le]⟩
  have hlim : Real.exp (3/2*Real.log (1+t)) ≤ 4*(t*Real.sqrt t) := by
    rw [he]
    nlinarith only [mul_le_mul (show 1+t ≤ 2*t by linarith) hr
      (Real.sqrt_nonneg _) (by positivity)]
  have heq : tailScale v t * (Real.exp (v^2*t) * Real.exp (3/2*Real.log (1+t))) = 1 := by
    unfold tailScale
    rw [← Real.exp_add, ← Real.exp_add, show -(v^2)*t - 3/2*Real.log (1+t) +
      (v^2*t + 3/2*Real.log (1+t)) = 0 by ring, Real.exp_zero]
  have hsc : 0 < tailScale v t := Real.exp_pos _
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlim (Real.exp_pos (v^2*t)).le) hsc.le
  rw [heq] at hm
  apply le_trans _ (mul_le_mul_of_nonneg_left (canonical_sharp_lower hk hh hp)
    (by positivity : 0 ≤ t * Real.sqrt t * Real.exp (speed k h ^ 2 * t)))
  change C/4 ≤ t * Real.sqrt t * Real.exp (v^2*t) * (C * tailScale v t)
  linarith only [mul_le_mul_of_nonneg_left hm hc.le]

theorem canonical_ray_derivative (hk : 0 < k) (hh : 0 ≤ h) {F : ℂ → ℂ}
    (ha : AnalyticAt ℂ F 0) (hm : MatchesRay k h F) : deriv F 0 ≠ 0 := by
  obtain ⟨c,hc,hlo⟩ := canonical_weighted_floor hk hh
  exact ray_derivative hk hh hc hlo ha hm

theorem canonical_rate_singular (hk : 0 < k) (hh : 0 ≤ h) :
    ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ((speed k h : ℂ)^2) ∧
      MatchesRay k h (fun w => G ((speed k h : ℂ)^2 - w^2)) := by
  rintro ⟨G,hG,hg⟩
  have hG' : AnalyticAt ℂ G ((speed k h : ℂ)^2 - (0:ℂ)^2) := by simpa using hG
  have ha : AnalyticAt ℂ (fun w => G ((speed k h : ℂ)^2 - w^2)) 0 :=
    hG'.comp (f := fun w : ℂ => (speed k h : ℂ)^2 - w^2)
      (analyticAt_const.sub (analyticAt_id.pow 2))
  exact no_analytic_descent (canonical_ray_derivative hk hh ha hg)
    ⟨G,hG,EventuallyEq.rfl⟩

theorem canonical_linear_mode (hk : 0 < k) (hh : 0 ≤ h) {source : ℂ → ℂ}
    (hsrc : MasterIdentity k h source) : deriv (firstSheet k h source) 0 ≠ 0 := by
  apply canonical_ray_derivative hk hh (firstSheet_analytic hk hh hsrc.entire)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
    (gt_mem_nhds (speed_pos hk h))] with w hw hv
  exact firstSheet_eq_real hk hh hsrc hw hv

end
end AmericanPutConvexity.Hyper
