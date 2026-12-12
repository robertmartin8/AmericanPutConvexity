import AmericanPutConvexity.Hyper.StockSeries

/-!
# Finite coefficient formula for the scaled exponential increment
-/

namespace AmericanPutConvexity.Hyper

open PowerSeries

/-- At positive degree, only powers of order one through `n` contribute. -/
theorem coeff_stockSeries_sub_one {a : PowerSeries ℂ} (ha : coeff 0 a = 0)
    (s : ℂ) {n : ℕ} (hn : 0 < n) :
    coeff n (C s * (stockSeries a - 1)) =
      s * ∑ k ∈ Finset.Icc 1 n, (k.factorial : ℂ)⁻¹ * coeff n (a ^ k) := by
  rw [coeff_zero_eq_constantCoeff] at ha
  rw [coeff_C_mul, map_sub, coeff_one, if_neg hn.ne', sub_zero, stockSeries,
    coeff_subst' (HasSubst.of_constantCoeff_zero' ha)]
  simp only [coeff_exp, one_div, map_inv₀, map_natCast, smul_eq_mul]
  congr 1
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra! h
    have : k = 0 := by omega
    simp [this, coeff_one, hn.ne'] at hk
  · by_contra! h
    have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr ha) k) n h
    exact hk (by rw [hz, mul_zero])

end AmericanPutConvexity.Hyper
