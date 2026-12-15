import AmericanPutConvexity.Price.MaturityUnits

/-! # Partition of the actual stopping value into its two regimes -/

namespace AmericanPutConvexity.Price
open Hyper Stopping Geometry Boundary StatementCheck
noncomputable section

theorem exercise_iff {K r q σ S τ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) (hS : 0 < S) (ht : 0 < τ) :
    value K r q σ S τ = K-S ↔ S ≤ boundary K r q σ τ := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate;positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate;positivity
  have h : value K r q σ S τ = max (K-S) 0 ↔ S ≤ boundary K r q σ τ := by
    rw [value_eq,brownianUsualAmericanPut_normalization hK hr.le hσ hS,
      Real.coe_toNNReal τ ht.le,boundary_units hK hr hq hσ ht,
      weak_exp_boundary hk hh (by positivity)]
    have he : max (K-S) 0 = K*putPayoff (Real.log (S/K)) := by
      rw [putPayoff,Real.exp_log (div_pos hS hK),mul_max_of_nonneg _ _ hK.le,
        mul_sub,mul_one,mul_zero,mul_div_cancel₀ _ hK.ne']
    rw [he,mul_right_inj' hK.ne',canonicalPrice_contact_iff hk.le _ (by positivity),
      Real.exp_log (div_pos hS hK),div_le_iff₀ hK,mul_comm]
  constructor
  · intro he
    apply h.mp
    have hp := brownianUsualAmericanPut_pos (q := q) hK hr.le hσ hS
      (Real.toNNReal_pos.mpr ht)
    rw [← value_eq,he] at hp
    rwa [max_eq_left hp.le]
  · intro hs
    rw [h.mpr hs,max_eq_left (sub_nonneg.mpr (hs.trans (boundary_bounds hK hr hq hσ ht).2.le))]

end
end AmericanPutConvexity.Price
