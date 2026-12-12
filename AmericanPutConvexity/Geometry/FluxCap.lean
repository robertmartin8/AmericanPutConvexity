import AmericanPutConvexity.Geometry.LateCurvature
import AmericanPutConvexity.Geometry.OldHistory
import AmericanPutConvexity.Geometry.Recent

/-!
# An upper bound for the canonical heat flux

The two subtracted terms of the split heat formula are nonnegative.
Monotonicity of the stopping boundary and eventual positivity of the
Stefan flux suffice to discard them. Bounding the initial kernel directly
also gives the inverse three-halves power bound, without differentiating
the formula or assuming any a priori bound on J.
-/

namespace AmericanPutConvexity.Geometry

open Filter MeasureTheory Set Hyper Stopping

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] {k h B a : ℝ} {J : ℝ → ℝ}

private theorem initial_cap {t r C : ℝ} (ht : 0 < t) (hr : |r| ≤ C) :
    ‖oldHeatKernel r (t-0)‖ ≤ C / (t * Real.sqrt t) := by
  have hden : 0 < t * Real.sqrt t := mul_pos ht (Real.sqrt_pos.mpr ht)
  have hgauss : Real.exp (-(r^2)/(4*t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r))
      (by positivity))
  rw [oldHeatKernel, sub_zero, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hden,
    abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hden.le) hgauss).trans
    (div_le_div_of_nonneg_right hr hden.le)

/-- A quantitative bound obtained from the split value identity alone.
No finiteness or time support hypothesis on the sink measure ν is needed. -/
theorem canonical_flux_decay_cap (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hμ : ∀ᵐ y ∂μ, |y| ≤ B) (ha : 0 ≤ a)
    (heq : let b := canonicalLogBoundary k h
      ∀ᶠ t in atTop, J t = (∫ y, oldHeatKernel (y - b t) (t-0) ∂μ) -
        (∫ s in Iic (t-1), oldHeatKernel (b s - b t) (t-s) ∂ν) -
        a * (∫ u in Ioo (0:ℝ) 1, recent b J u t)) :
    ∀ᶠ t in atTop, |J t| ≤ (|B| + (|Real.log (floorPrice k h)| + 1)) * μ.real univ /
      (t * Real.sqrt t) := by
  let b := canonicalLogBoundary k h
  let C := |B| + (|Real.log (floorPrice k h)| + 1)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hs.J_pos
  have hwall := (canonical_log_limit hk hh).abs.eventually_lt_const
    (lt_add_one |Real.log (floorPrice k h)|)
  filter_upwards [heq, hwall, eventually_ge_atTop (T+1), eventually_gt_atTop 0] with t he hb ht ht0
  have hmono (s : ℝ) (hst : s ≤ t) : b t ≤ b s :=
    Real.log_le_log ((floor_pos hk h).trans_le (stock_floor hk hh ht0))
      (canonicalStockBoundary_antitone hk.le hst)
  have hold : 0 ≤ ∫ s in Iic (t-1), oldHeatKernel (b s - b t) (t-s) ∂ν := by
    apply setIntegral_nonneg measurableSet_Iic
    intro s hs'
    have hst : s ≤ t := hs'.trans (sub_le_self _ zero_le_one)
    unfold oldHeatKernel
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (hmono s hst))
      (mul_nonneg (sub_nonneg.mpr hst) (Real.sqrt_nonneg _))) (Real.exp_pos _).le
  have hrecent : 0 ≤ ∫ u in Ioo (0:ℝ) 1, recent b J u t := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro u hu
    unfold recent
    exact mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr (hmono _ (sub_le_self _ hu.1.le)))
      (mul_nonneg hu.1.le (Real.sqrt_nonneg _))) (Real.exp_pos _).le)
      (hT _ (by linarith [hu.2])).le
  have hborn : ∀ᵐ y ∂μ, ‖oldHeatKernel (y - b t) (t-0)‖ ≤ C / (t * Real.sqrt t) := by
    filter_upwards [hμ] with y hy
    exact initial_cap ht0 ((abs_sub y (b t)).trans
      (add_le_add (hy.trans (le_abs_self _)) hb.le))
  have hnorm := norm_integral_le_of_norm_le_const hborn
  rw [Real.norm_eq_abs] at hnorm
  rw [abs_of_pos (hT t (by linarith)), he]
  refine (sub_le_self _ (mul_nonneg ha hrecent)).trans ((sub_le_self _ hold).trans ?_)
  exact ((le_abs_self _).trans hnorm).trans_eq (div_mul_eq_mul_div _ _ _)

/-- In particular the uniform cap needed for the recent-history estimate
is a consequence of the split formula. -/
theorem canonical_flux_cap (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hμ : ∀ᵐ y ∂μ, |y| ≤ B) (ha : 0 ≤ a)
    (heq : let b := canonicalLogBoundary k h
      ∀ᶠ t in atTop, J t = (∫ y, oldHeatKernel (y - b t) (t-0) ∂μ) -
        (∫ s in Iic (t-1), oldHeatKernel (b s - b t) (t-s) ∂ν) -
        a * (∫ u in Ioo (0:ℝ) 1, recent b J u t)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in atTop, |J t| ≤ D := by
  let D := (|B| + (|Real.log (floorPrice k h)| + 1)) * μ.real univ
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [canonical_flux_decay_cap hk hh hs hμ ha heq, eventually_ge_atTop 1] with t hb ht
  exact hb.trans (div_le_self hD (one_le_mul_of_one_le_of_one_le ht (Real.one_le_sqrt.mpr ht)))

end AmericanPutConvexity.Geometry
