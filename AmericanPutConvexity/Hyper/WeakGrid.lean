import AmericanPutConvexity.Hyper.PickGrid

/-!
# Finite differences of antitone gaps

The binomial mixtures need only converge almost everywhere on the positive
ray. Countably many discontinuities of the target therefore do not obstruct
the transform argument. No regularity of the target at zero is needed.
-/

namespace AmericanPutConvexity.Hyper

open Set Filter MeasureTheory Geometry Stopping
open scoped Topology
noncomputable section

variable {f : ℝ → ℝ} {k h C a T : ℝ}

private theorem mix_converges_ae {A : ℕ → ℕ → ℝ} (hb : MixtureBound A C)
    (F : Filter ℕ) [F.IsCountablyGenerated]
    (hf : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => mixSum A n t) F (𝓝 (f t)))
    {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun n => mixTransform A n z) F
      (𝓝 (rateTransform 0 (fun t => (f t : ℂ)) z)) := by
  -- Apply the pointwise theorem at a single index to identify its integral.
  have he (n : ℕ) : mixTransform A n z =
      rateTransform 0 (fun t => (mixSum A n t : ℂ)) z :=
    tendsto_nhds_unique (tendsto_pure_nhds (fun i => mixTransform A i z) n)
      (mix_converges_with (g := mixSum A n) hb (pure n)
        (fun t _ => tendsto_pure_nhds (fun i => mixSum A i t) n) hz)
  simp_rw [he, rateTransform]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => C * Real.exp (z.re*t))
  · filter_upwards with n
    apply Continuous.aestronglyMeasurable
    unfold rateKernel mixSum
    fun_prop
  · filter_upwards with n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [rateKernel, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hpos : 0 ≤ mixSum A n t :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hb.nonneg n j) (Real.exp_pos _).le
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    apply le_trans _ (hb.bound n)
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_of_le_one_right (hb.nonneg n j)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (mem_Ioi.mp ht).le)
  · exact (integrableOn_exp_mul_Ioi hz 0).const_mul C
  · filter_upwards [hf] with t ht
    exact ((Complex.continuous_ofReal.tendsto _).comp ht).const_mul (Complex.exp (z*t))

private theorem antitone_continuous_ae (hc : AntitoneOn f (Ici 0)) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ContinuousAt f t := by
  have hnull := hc.countable_not_continuousWithinAt.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  refine measure_mono_null ?_ hnull
  intro t ht
  obtain ⟨hpos, hbad⟩ := Classical.not_imp.mp ht
  exact ⟨(mem_Ioi.mp hpos).le, fun hw => hbad (hw.continuousAt (Ici_mem_nhds hpos))⟩

/-- Antitonicity on the shifted ray uses only the positive perpetual floor. -/
theorem shifted_gap_log_antitone (hk : 0 < k) (hh : 0 ≤ h) (hT : 0 < T) :
    AntitoneOn (fun t => realLogGap k h (T+t)) (Ici 0) := by
  intro x _ y hy hxy
  refine sub_le_sub_right (Real.log_le_log ?_ ?_) _
  · exact (floor_pos hk h).trans_le (stock_floor hk hh (add_pos_of_pos_of_nonneg hT hy))
  · exact canonicalStockBoundary_antitone hk.le (add_le_add_right hxy T)

theorem shifted_gap_stock_antitone (hk : 0 < k) (h : ℝ) (T : ℝ) :
    AntitoneOn (fun t => realStockGap k h (T+t)) (Ici 0) := by
  intro x _ y _ hxy
  exact sub_le_sub_right (canonicalStockBoundary_antitone hk.le (add_le_add_right hxy T)) _

private def weakPositiveWeight (f : ℝ → ℝ) (n j : ℕ) : ℝ :=
  if negativeMass f n ≤ 1 then max (sampleWeight f n j) 0 else 0

variable {t : ℝ} {n : ℕ}

private theorem weak_positive_bound (f : ℝ → ℝ) : MixtureBound (weakPositiveWeight f) (|f 0|+1) := by
  refine ⟨by positivity,fun n j => ?_,fun n => ?_⟩
  · unfold weakPositiveWeight
    split
    · exact le_max_right _ _
    · exact le_rfl
  by_cases h : negativeMass f n ≤ 1
  · have hj (j : ℕ) : weakPositiveWeight f n j =
        sampleWeight f n j + max (-sampleWeight f n j) 0 := by
      rw [weakPositiveWeight,if_pos h]
      rcases le_total 0 (sampleWeight f n j) with h | h <;> simp [max_def] <;> split_ifs <;> linarith
    simp only [hj,Finset.sum_add_distrib]
    have he : ∑ j ∈ Finset.range (n^2+1), sampleWeight f n j = f 0 := by
      simpa only [sampleWeight,gridValues,Nat.cast_zero,zero_div] using grid_weight_sum (gridValues f n) (n^2)
    rw [he]
    exact add_le_add (le_abs_self _) h
  · simp only [weakPositiveWeight,if_neg h,Finset.sum_const_zero]
    positivity

private theorem weak_positive_error (ht : 0 < t) (hn : negativeMass f n ≤ 1) :
    gridAverage f n t ≤ mixSum (weakPositiveWeight f) n t ∧
    mixSum (weakPositiveWeight f) n t ≤ gridAverage f n t + negativeMass f n := by
  rw [← grid_average_eq]
  simp only [mixSum,weakPositiveWeight,if_pos hn]
  unfold negativeMass
  constructor
  · apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    let w := sampleWeight f n j
    let u := Real.exp (-((j:ℝ)/n)*t)
    have he : u ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.le)
    change max w 0 * u ≤ w*u + max (-w) 0
    rcases le_total 0 w with hw | hw
    · simp [max_eq_left hw,max_eq_right (neg_nonpos.mpr hw)]
    · rw [max_eq_right hw,max_eq_left (neg_nonneg.mpr hw),zero_mul]
      nlinarith

private theorem weak_grid_lower_pick_of_small (hf : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ContinuousAt f t)
    (hb : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |f x| ≤ C)
    (F : Filter ℕ) [F.NeBot] [F.IsCountablyGenerated] (hF : F ≤ atTop)
    (hm : Tendsto (negativeMass f) F (𝓝 0)) : HasLowerPick f := by
  have hw := weak_positive_bound f
  have hconv : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n => mixSum (weakPositiveWeight f) n t) F (𝓝 (f t)) := by
    filter_upwards [hf, ae_restrict_mem measurableSet_Ioi] with t hc ht
    have h₁ := (grid_average_limit hc hb ht).mono_left hF
    have h₂ := h₁.add hm
    rw [add_zero] at h₂
    have h := (hm.eventually (gt_mem_nhds zero_lt_one)).mono
      (fun n hn => weak_positive_error ht (show negativeMass f n ≤ 1 from le_of_lt hn))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ (h.mono fun _ hh => hh.1) (h.mono fun _ hh => hh.2)
  obtain ⟨P,L,hL,hLa,hP,hs,hlim⟩ := mix_normal_with hw F
  refine ⟨P,hP,hs,?_⟩
  intro z hz hz'
  exact tendsto_nhds_unique (hlim z hz) ((mix_converges_ae hw F hconv hz').mono_left hLa)

theorem weak_negative_mass_separated (hf : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ContinuousAt f t)
    (hb : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |f x| ≤ C) (hn : ¬ HasLowerPick f) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, η ≤ negativeMass f n := by
  by_contra! h
  have hs (m : ℕ) : ∃ n ≥ m, negativeMass f n < 1/((m:ℝ)+1) := by
    have he := h (1/((m:ℝ)+1)) (by positivity)
    exact frequently_atTop.mp he m
  choose a ha hm using hs
  have hA : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  apply hn
  refine weak_grid_lower_pick_of_small hf hb (map a atTop) hA ?_
  apply tendsto_map'
  exact squeeze_zero (fun m => by simp only [Function.comp_apply,negativeMass]; exact Finset.sum_nonneg (fun _ _ => le_max_right _ _))
    (fun m => (hm m).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- Continuity almost everywhere on the open ray suffices. -/
theorem weak_grid_failure_ae (hc : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ContinuousAt f t)
    (hC : 0 ≤ C) (ha : 0 < a)
    (hf : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-a*x))
    (hn : ¬ HasLowerPick f) (m : ℕ) : ∀ᶠ n in atTop, NegativeGrid f n m := by
  have hb : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C :=
    fun x hx => (hf x hx).trans (mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx)))
  obtain ⟨η,hη,hlo⟩ := weak_negative_mass_separated hc ⟨C,hb⟩ hn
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

/-- An antitone target can have jumps even arbitrarily late on the positive ray. -/
theorem weak_grid_failure (hc : AntitoneOn f (Ici 0))
    (hC : 0 ≤ C) (ha : 0 < a)
    (hf : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-a*x))
    (hn : ¬ HasLowerPick f) (m : ℕ) : ∀ᶠ n in atTop, NegativeGrid f n m :=
  weak_grid_failure_ae (antitone_continuous_ae hc) hC ha hf hn m

/-- The finite grid statement for both gaps without any derivative hypothesis. -/
theorem canonical_grid_failure_of_violation (hk : 0 < k) (hh : 0 ≤ h)
    (hphase : PickViolation k h) (hT : 0 < T) (m : ℕ) :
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
  obtain ⟨hn,hv⟩ := canonical_not_pick_of_violation hk hh hphase hT.le
  exact (weak_grid_failure (shifted_gap_log_antitone hk hh hT) hC hr hl hn m).and
    (weak_grid_failure (shifted_gap_stock_antitone hk h T) hC hr hs hv m)

/-- For low rates and dividends through k+1, the price levels themselves
have wrong signs at arbitrarily high orders on all sufficiently fine grids. -/
theorem canonical_grid_failure_extended (hk : 0 < k) (hh : 0 ≤ h) (hu : h ≤ k+1)
    (hsmall : k ≤ Real.exp (-10)) (hT : 0 < T) (m : ℕ) :
    ∀ᶠ n in atTop, NegativeGrid (fun t => canonicalLogBoundary k h (T+t)) n m ∧
      NegativeGrid (fun t => canonicalStockBoundary k h (T+t)) n m := by
  filter_upwards [canonical_grid_failure_of_violation hk hh
    (pick_violation_extended hk hh hu hsmall) hT m] with n hn
  exact ⟨NegativeGrid.of_sub (d := Real.log (floorPrice k h)) hn.1,
    NegativeGrid.of_sub (d := floorPrice k h) hn.2⟩

end
end AmericanPutConvexity.Hyper
