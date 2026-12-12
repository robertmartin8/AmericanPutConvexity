import AmericanPutConvexity.Hyper.PickGridMass

/-! # Negative alternating differences at arbitrarily late maturities

For every starting date T > 0, take the n²+1 samples from T to T+n in
steps of 1/n. For every sufficiently large n, one of the alternating
differences ending at the final sample is strictly negative. Its order
can exceed any prescribed bound. No smoothness or integral representation
of the exercise boundary is assumed in the theorem.
-/

namespace AmericanPutConvexity.Hyper
open Set Filter Geometry Stopping
open scoped Topology
noncomputable section

variable {f : ℝ → ℝ} {k h C a T : ℝ}

def NegativeGrid (f : ℝ → ℝ) (n m : ℕ) : Prop :=
  ∃ j : ℕ, m < j ∧ j ≤ n^2 ∧ gridDiff j (gridValues f n) (n^2-j) < 0

theorem grid_failure (hc : ∀ t : ℝ, 0 < t → ContinuousAt f t)
    (hC : 0 ≤ C) (ha : 0 < a)
    (hf : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-a*x))
    (hn : ¬ HasLowerPick f) (m : ℕ) : ∀ᶠ n in atTop, NegativeGrid f n m := by
  have hb : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C :=
    fun x hx => (hf x hx).trans (mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx)))
  obtain ⟨η,hη,hlo⟩ := negative_mass_separated hc ⟨C,hb⟩ hn
  have hs : Tendsto (fun n => ∑ j ∈ Finset.range (m+1), max (-sampleWeight f n j) 0)
      atTop (𝓝 0) := by
    have ht (j : ℕ) (_ : j ∈ Finset.range (m+1)) :
        Tendsto (fun n => max (-sampleWeight f n j) 0) atTop (𝓝 0) := by
      simpa only [sampleWeight, neg_zero, max_self] using
        (grid_weight_zero hC ha hf j).neg.max (tendsto_const_nhds (x := (0:ℝ)))
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range (m+1)) ht
  filter_upwards [hlo,hs.eventually (gt_mem_nhds hη),eventually_ge_atTop (m+1)] with n hl hu hnm
  change (∑ j ∈ Finset.range (m+1), max (-sampleWeight f n j) 0) < η at hu
  have hN : m+1 ≤ n^2+1 := by nlinarith
  unfold negativeMass at hl
  rw [← Finset.sum_range_add_sum_Ico _ hN] at hl
  unfold NegativeGrid
  by_contra! hbad
  have he : (∑ j ∈ Finset.Ico (m+1) (n^2+1), max (-sampleWeight f n j) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [max_eq_right]
    apply neg_nonpos.mpr
    obtain ⟨hm,hu⟩ := Finset.mem_Ico.mp hj
    exact mul_nonneg (Nat.cast_nonneg _) (hbad j hm (Nat.le_of_lt_succ hu))
  linarith

theorem grid_stock_le_log (hk : 0 < k) (hh : 0 ≤ h) {x : ℝ} (hx : 0 < x) :
    |realStockGap k h x| ≤ |realLogGap k h x| := by
  have hf := stock_floor hk hh hx
  have hp := (floor_pos hk h).trans_le hf
  have hs := canonicalStockBoundary_lt_one (h := h) hk.le hx
  have ha := Real.add_one_le_exp (-realLogGap k h x)
  have he : Real.exp (-realLogGap k h x) = floorPrice k h / canonicalStockBoundary k h x := by
    unfold realLogGap canonicalLogBoundary
    rw [neg_sub,Real.exp_sub,Real.exp_log (floor_pos hk h),Real.exp_log hp]
  rw [he,le_div_iff₀ hp] at ha
  have hg : 0 ≤ realLogGap k h x := sub_nonneg.mpr (Real.log_le_log (floor_pos hk h) hf)
  rw [realStockGap,abs_of_nonneg (sub_nonneg.mpr hf),abs_of_nonneg hg]
  nlinarith

/-- The finite grid statement for both gaps without any derivative hypothesis. -/
theorem canonical_grid_failure (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hphase : Real.pi < speed k h * (-Real.log (floorPrice k h))) (hT : 0 < T) (m : ℕ) :
    ∀ᶠ n in atTop, NegativeGrid (fun t => realLogGap k h (T+t)) n m ∧
      NegativeGrid (fun t => realStockGap k h (T+t)) n m := by
  have hr : 0 < speed k h ^ 2 := pow_pos (speed_pos hk h) 2
  obtain ⟨C,hC,hb⟩ := power_decay hk hh 1
  have hl (x : ℝ) (hx : 0 ≤ x) :
      |realLogGap k h (T+x)| ≤ C*Real.exp (-speed k h ^ 2*x) := by
    have hw := hb (T+x) (by linarith)
    have he : logGap k h (T+x) = (realLogGap k h (T+x) : ℂ) := by
      rw [realLogGap,Complex.ofReal_sub]; rfl
    rw [pow_one,he,Complex.norm_real,Real.norm_eq_abs,Nat.cast_one,one_mul] at hw
    apply hw.trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [Real.exp_le_exp]
    nlinarith
  have hs (x : ℝ) (hx : 0 ≤ x) :=
    (grid_stock_le_log hk hh (show 0 < T+x from add_pos_of_pos_of_nonneg hT hx)).trans (hl x hx)
  obtain ⟨hn,hv⟩ := canonical_not_pick hk hh hhk hphase hT.le
  refine (grid_failure ?_ hC hr hl hn m).and (grid_failure ?_ hC hr hs hv m)
  · intro t ht
    exact ((canonicalLogBoundary_continuousAt hk hh hhk (add_pos hT ht).le).comp
      (continuousAt_const.add continuousAt_id)).sub continuousAt_const
  · intro t ht
    exact ((canonicalStockBoundary_continuousAt hk hh hhk (add_pos hT ht).le).comp
      (continuousAt_const.add continuousAt_id)).sub continuousAt_const

private theorem grid_sub_constant (f : ℝ → ℝ) (d : ℝ) (n j r : ℕ) :
    gridDiff (j+1) (gridValues (fun x => f x - d) n) r =
    gridDiff (j+1) (gridValues f n) r := by
  induction j generalizing r with
  | zero => simp only [gridDiff,gridValues]; ring
  | succ j ih => rw [gridDiff,ih,ih,← gridDiff]

theorem NegativeGrid.of_sub {n m : ℕ} {d : ℝ}
    (h : NegativeGrid (fun x => f x - d) n m) : NegativeGrid f n m := by
  obtain ⟨j,hj,hn,ht⟩ := h
  cases j with
  | zero => omega
  | succ j =>
    rw [grid_sub_constant] at ht
    exact ⟨_,hj,hn,ht⟩

/-- A rational, parameter-only sufficient condition for a wrong sign on
both *unshifted price levels*. The orders for the two observables can differ. -/
theorem canonical_grid_failure_low_rate (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hsmall : k ≤ 1/529) (hT : 0 < T) (m : ℕ) :
    ∀ᶠ n in atTop, NegativeGrid (fun t => canonicalLogBoundary k h (T+t)) n m ∧
      NegativeGrid (fun t => canonicalStockBoundary k h (T+t)) n m := by
  filter_upwards [canonical_grid_failure hk hh hhk
    (pick_low_rate_uniform hk hh hsmall) hT m] with n hn
  exact ⟨NegativeGrid.of_sub (d := Real.log (floorPrice k h)) hn.1,
    NegativeGrid.of_sub (d := floorPrice k h) hn.2⟩

end
end AmericanPutConvexity.Hyper
