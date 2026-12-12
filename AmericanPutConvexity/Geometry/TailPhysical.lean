import AmericanPutConvexity.Geometry.TailClock
import AmericanPutConvexity.Stopping.ActualBoundaryNormalization

/-! # Physical maturities for all nonnegative yields -/
namespace AmericanPutConvexity.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem physical_normalization {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    brownianUsualExerciseBoundary K r q σ τ.toNNReal =
      K*Real.exp (canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ)) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  let b := canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ)
  let B := K*Real.exp (b (σ^2/2*τ))
  have ht : 0 < σ^2/2*τ := by positivity
  have hBpos : 0 < B := mul_pos hK (Real.exp_pos _)
  have hBK : B ≤ K := by
    have he := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (Hyper.weak_log_neg hk hh ht).le) hK.le
    simpa only [mul_one] using he
  have hcontact (S : ℝ) (hS : 0 < S) :
      brownianUsualAmericanPut K r q σ S τ.toNNReal = max (K-S) 0 ↔ S ≤ B := by
    rw [brownianUsualAmericanPut_normalization hK hr.le hσ hS,
      Real.coe_toNNReal _ hτ.le,← putPayoff_in_stock_units hK hS,mul_right_inj' hK.ne',
      Hyper.weak_contact hk hh ht]
    rw [← Real.exp_le_exp,Real.exp_log (div_pos hS hK),div_le_iff₀ hK]
    dsimp [B,b]
    rw [mul_comm K]
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ path ∂μ, brownian 0 path = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  letI : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  change exerciseThreshold μ brownianUsualFiltration brownian K r q σ τ.toNNReal = B
  have hmem : B ∈ exerciseSet μ brownianUsualFiltration brownian K r q σ τ.toNNReal := by
    refine ⟨hBpos.le,hBK,?_⟩
    have he := (hcontact B hBpos).mpr le_rfl
    rw [max_eq_left (sub_nonneg.mpr hBK)] at he
    convert! he using 1
  apply le_antisymm _ (le_csSup exerciseSet_bddAbove hmem)
  apply csSup_le ⟨0,zero_mem_exerciseSet brownian_completed_measurable hz hK.le hr.le⟩
  intro S hS
  by_cases hSpos : 0 < S
  · apply (hcontact S hSpos).mp
    exact hS.2.2.trans (max_eq_left (sub_nonneg.mpr hS.2.1)).symm
  · exact (le_of_not_gt hSpos).trans hBpos.le

theorem physical_stock_normalization {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    brownianUsualExerciseBoundary K r q σ τ.toNNReal =
      K*canonicalStockBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  rw [physical_normalization hK hr hq hσ hτ,
    Hyper.weak_exp_boundary hk hh (by positivity)]

theorem physical_log_normalization {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal/K) =
      canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ) := by
  rw [physical_normalization hK hr hq hσ hτ,
    mul_div_cancel_left₀ _ hK.ne',Real.log_exp]

variable {K r q σ L : ℝ}

theorem physical_tail (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) (hL : 0 ≤ L)
    (hc : ConvexOn ℝ (Ioi L) (canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ))) :
    ConvexOn ℝ (Ioi (L / (σ^2/2)))
      (fun τ : ℝ => Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal/K)) ∧
    StrictConvexOn ℝ (Ioi (L / (σ^2/2)))
      (fun τ : ℝ => brownianUsualExerciseBoundary K r q σ τ.toNNReal) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have ha : 0 < σ^2/2 := by positivity
  have hstart := div_nonneg hL ha.le
  have ht {x : ℝ} (hx : x ∈ Ioi (L / (σ^2/2))) : L < σ^2/2*x := (div_lt_iff₀' ha).mp hx
  constructor
  · refine ⟨convex_Ioi _,?_⟩
    intro x hx y hy u v hu hv huv
    have hxy := (convex_Ioi (𝕜 := ℝ) _) hx hy hu hv huv
    have he := hc.2 (ht hx) (ht hy) hu hv huv
    simp only [physical_log_normalization hK hr hq hσ (hstart.trans_lt hx),
      physical_log_normalization hK hr hq hσ (hstart.trans_lt hy),
      physical_log_normalization hK hr hq hσ (hstart.trans_lt hxy)]
    simpa only [smul_eq_mul,mul_add,mul_left_comm] using he
  · have hs := canonical_strictStock_of_convex hk hh hL hc
    refine ⟨convex_Ioi _,?_⟩
    intro x hx y hy hne u v hu hv huv
    have hxy := (convex_Ioi (𝕜 := ℝ) _) hx hy hu.le hv.le huv
    have hn : σ^2/2*x ≠ σ^2/2*y := fun he => hne (mul_left_cancel₀ ha.ne' he)
    have he := mul_lt_mul_of_pos_left (hs.2 (ht hx) (ht hy) hn hu hv huv) hK
    simp only [physical_stock_normalization hK hr hq hσ (hstart.trans_lt hx),
      physical_stock_normalization hK hr hq hσ (hstart.trans_lt hy),
      physical_stock_normalization hK hr hq hσ (hstart.trans_lt hxy)]
    simpa only [smul_eq_mul,mul_add,mul_left_comm] using he

def physicalDeadline (r q σ : ℝ) :=
  recoveryDeadline (normalizedRate r σ) (normalizedRate q σ) / (σ^2/2)

/-- The physical Brownian stopping problem has a parameter-only recovery time. -/
theorem physical_recovery (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    ConvexOn ℝ (Ioi (physicalDeadline r q σ))
      (fun τ : ℝ => Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal/K)) ∧
    StrictConvexOn ℝ (Ioi (physicalDeadline r q σ))
      (fun τ : ℝ => brownianUsualExerciseBoundary K r q σ τ.toNNReal) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  exact physical_tail hK hr hq hσ (recoveryDeadline_nonneg hk _) (canonical_log_recovery hk hh)

end
end AmericanPutConvexity.Geometry
