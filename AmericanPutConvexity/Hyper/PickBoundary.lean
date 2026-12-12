import AmericanPutConvexity.Hyper.PickObstruction
import AmericanPutConvexity.Hyper.PickRange

/-! # Failure of complete monotonicity on every tail of the stopping boundary -/

namespace AmericanPutConvexity.Hyper
open Stopping Filter
open scoped Topology ContDiff
noncomputable section

variable {k h T : ℝ}

/-- The log price above its perpetual level, in normalized maturity. -/
def realLogGap (k h t : ℝ) := canonicalLogBoundary k h t - Real.log (floorPrice k h)

/-- The stock price above its perpetual level, in normalized maturity. -/
def realStockGap (k h t : ℝ) := canonicalStockBoundary k h t - floorPrice k h

theorem canonical_not_pick_of_violation (hk : 0 < k) (hh : 0 ≤ h) (hphase : PickViolation k h) (hT : 0 ≤ T) :
    (¬ HasLowerPick (fun t => realLogGap k h (T+t))) ∧
    (¬ HasLowerPick (fun t => realStockGap k h (T+t))) := by
  have hs := floor_pos hk h
  have hm := (canonicalStockBoundary_antitone (h := h) hk.le).measurable
  constructor
  · apply no_lower_pick (f := realLogGap k h) hk hh hphase hT (hm.log.sub measurable_const) _
      zero_lt_one (H := fun _ => 0) (fun _ _ => analyticAt_const) (fun _ _ => rfl)
    · intro z _
      unfold logGap logPrice
      simp [realLogGap]
    · refine ⟨-Real.log (floorPrice k h),?_⟩
      intro t ht
      have hlo : Real.log (floorPrice k h) ≤ canonicalLogBoundary k h t :=
        Real.log_le_log hs (stock_floor hk hh ht)
      unfold realLogGap
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith [weak_log_neg hk hh ht]
  · obtain ⟨H,hH,hreal,he⟩ := pick_stock_correction hk hh
    apply no_lower_pick (f := realStockGap k h) hk hh hphase hT (hm.sub measurable_const) _ hs hH hreal
    · intro z hz
      simp only [realStockGap,Complex.ofReal_sub]
      exact he z hz
    · refine ⟨1,?_⟩
      intro t ht
      unfold realStockGap
      rw [abs_of_nonneg (sub_nonneg.mpr (stock_floor hk hh ht))]
      linarith [canonicalStockBoundary_lt_one (h := h) hk.le ht]

theorem canonical_not_pick (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hphase : Real.pi < speed k h * (-Real.log (floorPrice k h))) (hT : 0 ≤ T) :
    (¬ HasLowerPick (fun t => realLogGap k h (T+t))) ∧
    (¬ HasLowerPick (fun t => realStockGap k h (T+t))) :=
  canonical_not_pick_of_violation hk hh (pick_below hk hh hhk hphase) hT

theorem canonical_not_cm (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hphase : Real.pi < speed k h * (-Real.log (floorPrice k h))) (hT : 0 ≤ T) :
    (¬ CompletelyMonotoneFrom (realLogGap k h) T) ∧
    (¬ CompletelyMonotoneFrom (realStockGap k h) T) := by
  obtain ⟨hx,hy⟩ := canonical_not_pick hk hh hhk hphase hT
  exact ⟨fun hf => hx hf.lowerPick, fun hf => hy hf.lowerPick⟩

/-- A sufficient uniform range using only a rational parameter bound. -/
theorem canonical_not_cm_low_rate (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hsmall : k ≤ 1/529) (hT : 0 ≤ T) :
    (¬ CompletelyMonotoneFrom (realLogGap k h) T) ∧
    (¬ CompletelyMonotoneFrom (realStockGap k h) T) :=
  canonical_not_cm hk hh hhk (pick_low_rate_uniform hk hh hsmall) hT

private theorem cm_drop_constant {f : ℝ → ℝ} {d : ℝ} (hh : ∀ t, T ≤ t → d ≤ f t)
    (hf : CompletelyMonotoneFrom f T) :
    CompletelyMonotoneFrom (fun t => f t - d) T := by
  intro t ht
  obtain ⟨ha,hb⟩ := hf t ht
  refine ⟨ha.sub contDiffAt_const,?_⟩
  intro j
  change 0 ≤ (-1:ℝ)^j * iteratedDeriv j (f-(fun _ => d)) t
  rw [iteratedDeriv_sub (ha.of_le (WithTop.coe_le_coe.mpr le_top)) contDiffAt_const,iteratedDeriv_const]
  split
  · subst j
    simpa using hh t ht
  · simpa using hb j

theorem stock_boundary_not_cm (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hphase : Real.pi < speed k h * (-Real.log (floorPrice k h))) (hT : 0 < T) :
    ¬ CompletelyMonotoneFrom (canonicalStockBoundary k h) T :=
  fun hf => (canonical_not_cm hk hh hhk hphase hT.le).2
    (cm_drop_constant (fun _ ht => stock_floor hk hh (hT.trans_le ht)) hf)

/-- A single low-rate condition covering both the low- and the
high-dividend regimes, including the transition h = k+1. -/
theorem pick_violation_extended (hk : 0 < k) (hh : 0 ≤ h) (hu : h ≤ k+1)
    (hsmall : k ≤ Real.exp (-10)) : PickViolation k h := by
  rcases le_or_gt h k with hhk | hkh
  · apply pick_below hk hh hhk
    apply pick_low_rate_uniform hk hh
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hpow : (529:ℝ) ≤ Real.exp 10 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 10
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp
      linarith
    apply hsmall.trans
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hpow
  · exact pick_above hk hkh hu (weak_phase hk hkh hu hsmall)

theorem canonical_not_cm_of_violation (hk : 0 < k) (hh : 0 ≤ h)
    (hphase : PickViolation k h) (hT : 0 ≤ T) :
    (¬ CompletelyMonotoneFrom (realLogGap k h) T) ∧
    (¬ CompletelyMonotoneFrom (realStockGap k h) T) := by
  obtain ⟨hx,hy⟩ := canonical_not_pick_of_violation hk hh hphase hT
  exact ⟨fun hf => hx hf.lowerPick, fun hf => hy hf.lowerPick⟩

theorem canonical_not_cm_extended (hk : 0 < k) (hh : 0 ≤ h) (hu : h ≤ k+1)
    (hsmall : k ≤ Real.exp (-10)) (hT : 0 ≤ T) :
    (¬ CompletelyMonotoneFrom (realLogGap k h) T) ∧
    (¬ CompletelyMonotoneFrom (realStockGap k h) T) :=
  canonical_not_cm_of_violation hk hh (pick_violation_extended hk hh hu hsmall) hT

theorem stock_boundary_not_cm_extended (hk : 0 < k) (hh : 0 ≤ h) (hu : h ≤ k+1)
    (hsmall : k ≤ Real.exp (-10)) (hT : 0 < T) :
    ¬ CompletelyMonotoneFrom (canonicalStockBoundary k h) T :=
  fun hf => (canonical_not_cm_extended hk hh hu hsmall hT.le).2
    (cm_drop_constant (fun _ ht => stock_floor hk hh (hT.trans_le ht)) hf)

end
end AmericanPutConvexity.Hyper
