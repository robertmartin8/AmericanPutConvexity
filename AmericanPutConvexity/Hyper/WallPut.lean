import AmericanPutConvexity.Hyper.WallInverse
import AmericanPutConvexity.Hyper.WallLayers
import AmericanPutConvexity.Hyper.WallHolder
import AmericanPutConvexity.Hyper.Put
import AmericanPutConvexity.Hyper.Cusp
import AmericanPutConvexity.Hyper.CanonicalMaster
import AmericanPutConvexity.Geometry.LateContinuity

/-! # Layer representation for the Brownian exercise boundary -/

namespace AmericanPutConvexity.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

open Stopping Geometry
variable {k h : ℝ}

def drift (k h : ℝ) := (k-h-1)/2
def carry (k h y : ℝ) : ℝ :=
  Real.exp (drift k h * y) * (k - h * floorPrice k h * Real.exp y) / beta k h

structure Market (D : Data) (k h : ℝ) : Prop where
  rate : D.ρ = speed k h^2
  gap : D.F = realLogGap k h
  cap : D.L = - Real.log (floorPrice k h)
  atom : D.M = Real.exp (drift k h * D.L) / beta k h
  cost : D.q = carry k h

private theorem carry_zero (hk : 0 < k) (h : ℝ) : carry k h 0 = 1 := by
  simp only [carry,mul_zero,Real.exp_zero,one_mul,mul_one,balance_floor_gamma hk h]
  apply (div_eq_iff (beta_pos hk h).ne').mpr
  linarith [balance_beta_gamma hk h]

private theorem carry_pos (hk : 0 < k) (hh : 0 ≤ h) {t : ℝ} (ht : 0 < t) :
    0 < carry k h (realLogGap k h t) := by
  apply div_pos _ (beta_pos hk h)
  apply mul_pos (Real.exp_pos _)
  rw [realLogGap, Real.exp_sub, Real.exp_log (floor_pos hk h), weak_exp_boundary hk hh ht,
    mul_assoc,mul_div_cancel₀ _ (floor_pos hk h).ne']
  exact sub_pos.mpr (canonical_carry_strict hk hh ht)

theorem market_exists (hk : 0 < k) (hh : 0 ≤ h) : ∃ D, Market D k h := by
  let F := realLogGap k h
  let L := -Real.log (floorPrice k h)
  have hp {t : ℝ} (ht : 0 < t) : 0 < F t := sub_pos.mpr (log_floor_strict hk hh ht)
  have ha : StrictAntiOn F (Ioi 0) :=
    fun _ hs _ ht hst => sub_lt_sub_right (canonical_strict_all hk hh hs ht hst) _
  have hc {t : ℝ} (ht : 0 < t) : ContinuousAt F t :=
    (canonical_log_continuous_pos hk hh ht).sub continuousAt_const
  have hv : Tendsto F atTop (𝓝 0) := by
    simpa only [sub_self] using!
      (canonical_log_limit hk hh).sub_const (Real.log (floorPrice k h))
  have hl {t : ℝ} (ht : 0 < t) : F t < L := by
    unfold F L realLogGap
    linarith [weak_log_neg hk hh ht]
  have hL := (hp one_pos).trans (hl one_pos)
  have hr := pow_pos (speed_pos hk h) 2
  obtain ⟨τ,hm,hn,hb,hτ⟩ := inverse_exists hp ha hc hv
  have hi := layer_moment hr hL hm hn hb hp hl (canonical_critical_integrable hk hh)
  refine ⟨⟨_,_,Real.exp (drift k h * L) / beta k h,F,carry k h,τ,hr,hL,
    div_pos (Real.exp_pos _) (beta_pos hk h),hp,hl,ha,hc,hv,?_,carry_zero hk h,carry_pos hk hh,
    hm,hn,hb,hτ,hi⟩,rfl,rfl,rfl,rfl,rfl⟩
  unfold carry
  fun_prop

end
end AmericanPutConvexity.Hyper.Wall
