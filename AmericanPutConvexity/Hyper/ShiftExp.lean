import AmericanPutConvexity.Hyper.ShiftCore

namespace AmericanPutConvexity.Hyper.Shift
open PowerSeries

/-- Removing the linear term in the stock gap leaves at degree `n`
    only products of lower-order coefficients and rational scalars. -/
theorem exp_triangular {a : PowerSeries ℂ} (ha : coeff 0 a = 0)
    (K : IntermediateField ℚ ℂ) (n : ℕ) (h : ∀ j < n, coeff j a ∈ K) :
    coeff n (stockGapSeries 1 a) - coeff n a ∈ K := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [stockGapSeries, coeff_C_mul, map_sub, stockSeries_coeff_zero ha, coeff_one, ha]
    simp
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rw [stockGapSeries, coeff_stockSeries_sub_one ha 1 hn, one_mul,
    ← Finset.add_sum_erase _ _ hmem, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul, pow_one, add_sub_cancel_left]
  apply K.sum_mem
  intro m hm
  obtain ⟨hne,hm'⟩ := Finset.mem_erase.mp hm
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm'
  apply K.mul_mem (K.inv_mem (K.natCast_mem _))
  exact coeff_pow_mem K.toSubring ha h1 h2 (fun j hj => h j (by omega))

end AmericanPutConvexity.Hyper.Shift
