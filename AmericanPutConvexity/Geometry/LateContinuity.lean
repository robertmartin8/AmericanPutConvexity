import AmericanPutConvexity.Stopping.ActualBoundaryContinuity
import AmericanPutConvexity.Stopping.AmericanWaiting
import AmericanPutConvexity.Hyper.StrictFloor
import AmericanPutConvexity.Boundary.NeumannMaximum

/-! # Positive-maturity continuity for all nonnegative dividend rates

The deterministic waiting test bounds the exercise level by the zero of
the instantaneous running reward. This provides the local strict forcing
needed inside any proposed jump, also when the dividend exceeds the rate.
-/

namespace AmericanPutConvexity.Geometry
open Stopping Hyper Boundary Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ContDiff

variable {k h t : ℝ}

private theorem heat_payoff_lower (u : ℝ≥0) (x : ℝ) :
    1 - Real.exp x * Real.exp ((u:ℝ)/2) ≤ brownianHeatFlow putPayoff u x := by
  have hm := mgf_gaussianReal (hasLaw_brownian_eval (t := u)).map_eq 1
  have hp : 0 < mgf (brownian u) gaussianLimit 1 := hm.symm ▸ Real.exp_pos _
  have hi := mgf_pos_iff.mp hp
  simp only [mgf, one_mul, one_pow, mul_one, zero_add] at hm hi
  have hg : Integrable (fun w => Real.exp (x + brownian u w)) gaussianLimit := by
    simp only [Real.exp_add]
    exact hi.const_mul _
  have hf := (integrable_const (1:ℝ)).sub hg
  have hle := integral_mono hf hf.pos_part (fun _ => le_max_left _ _)
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (integrable_const _) hg, integral_const, probReal_univ, one_smul] at hle
  have he : (∫ w, Real.exp (x + brownian u w) ∂gaussianLimit) =
      Real.exp x * Real.exp ((u:ℝ)/2) := by
    simp only [Real.exp_add, integral_const_mul, hm]
  rw [he] at hle
  exact hle

theorem canonical_waiting_lower (hk : 0 ≤ k) (h x : ℝ) (ht : 0 ≤ t) :
    Real.exp (-k*t) - Real.exp x * Real.exp (-h*t) ≤ canonicalPrice k h x t := by
  have hw := canonicalPrice_wait (h := h) hk t.toNNReal 0 x
  simp only [add_zero, NNReal.coe_zero, Real.coe_toNNReal t ht,
    canonicalPrice_initial hk] at hw
  have hp := heat_payoff_lower (2*t).toNNReal (x+(k-h-1)*t)
  rw [Real.coe_toNNReal _ (by positivity)] at hp
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans hw)
  rw [mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- At any positive maturity a marginal delay cannot strictly improve on exercise. -/
theorem canonical_exercise_ceiling (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    h * canonicalStockBoundary k h t ≤ k := by
  let x := canonicalLogBoundary k h t
  have hp := (floor_pos hk h).trans (stock_floor_strict hk hh ht)
  have hex : Real.exp x = canonicalStockBoundary k h t := Real.exp_log hp
  have hcontact := (canonicalPrice_contact_iff hk.le x ht).mpr hex.le
  have hlow : 0 ≤ 1 - Real.exp x :=
    sub_nonneg.mpr (hex.le.trans (canonicalStockBoundary_lt_one hk.le ht).le)
  rw [putPayoff, max_eq_left hlow] at hcontact
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul (-k)).exp).fun_sub
    ((((hasDerivAt_id' (0:ℝ)).const_mul (-h)).exp).const_mul (Real.exp x))
  have hm : ∀ᶠ s in 𝓝[>] (0:ℝ), Real.exp (-k*s) - Real.exp x * Real.exp (-h*s) ≤
      Real.exp (-k*0) - Real.exp x*Real.exp (-h*0) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs hs'
    have hs0 : 0 < s := hs
    have hst : s < t := hs'
    simp only [mul_zero,Real.exp_zero,mul_one]
    exact (canonical_waiting_lower hk.le h x hs0.le).trans
      ((canonicalPrice_monotone_time hk.le x hst.le).trans_eq hcontact)
  have hder := right_deriv_nonpos_at_max hd.hasDerivWithinAt hm
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one, hex] at hder
  linarith

private theorem no_jump_forced {k h c ρ a : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hρ : 0 < ρ) (hR : h * Real.exp (c+ρ) < k)
    (hinitL : canonicalPrice k h (c-ρ) a = 1-Real.exp (c-ρ))
    (hinitR : canonicalPrice k h (c+ρ) a = 1-Real.exp (c+ρ))
    (hcont : ∀ t : ℝ, a < t → ∀ x ∈ Ioo (c-ρ) (c+ρ),
      (x,t) ∈ canonicalContinuationRegion k h) : False := by
  let δ := k-h*Real.exp (c+ρ)
  let D := 1+|k-h-1| * ρ
  let η := δ/(4*D)
  have hδ : 0 < δ := sub_pos.mpr hR
  have hD : 0 < D := by dsimp [D]; positivity
  have hη : 0 < η := div_pos hδ (by positivity)
  have hscale : 2*η*(1+|k-h-1| * ρ) < δ := by
    have he : η*(4*D) = δ := div_mul_cancel₀ δ (by positivity : 4*D ≠ 0)
    change 2*η*D < δ
    nlinarith
  have hbound : 0 < η*ρ^2 := mul_pos hη (sq_pos_of_pos hρ)
  have hpL : Continuous (fun t => canonicalIntrinsicPremium k h (c-ρ) t) :=
    (canonicalIntrinsicPremium_continuous hk.le).comp (continuous_const.prodMk continuous_id)
  have hpR : Continuous (fun t => canonicalIntrinsicPremium k h (c+ρ) t) :=
    (canonicalIntrinsicPremium_continuous hk.le).comp (continuous_const.prodMk continuous_id)
  have heL : canonicalIntrinsicPremium k h (c-ρ) a < η*ρ^2 := by
    simpa only [canonicalIntrinsicPremium,hinitL,sub_self] using hbound
  have heR : canonicalIntrinsicPremium k h (c+ρ) a < η*ρ^2 := by
    simpa only [canonicalIntrinsicPremium,hinitR,sub_self] using hbound
  have hsmall : ∀ᶠ t in 𝓝[>] a,
      canonicalIntrinsicPremium k h (c-ρ) t < η*ρ^2 ∧
      canonicalIntrinsicPremium k h (c+ρ) t < η*ρ^2 :=
    nhdsWithin_le_nhds (((hpL.tendsto a).eventually (Iio_mem_nhds heL)).and
      ((hpR.tendsto a).eventually (Iio_mem_nhds heR)))
  have hta : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hsmallL,hsmallR⟩ := (hta.and hsmall).exists
  apply no_small_forced_profile (f := fun x => canonicalIntrinsicPremium k h x t)
    hk.le hρ hη hscale
    (((canonicalIntrinsicPremium_continuous hk.le).comp
      (continuous_id.prodMk continuous_const)).continuousOn)
    (fun x hx => canonicalIntrinsicPremium_contDiffAt hk.le (hcont t ht x hx))
    (fun x _ => canonicalIntrinsicPremium_nonneg hk.le x t) _ hsmallL hsmallR
  intro x hx
  have hforce := canonicalIntrinsicPremium_forcing hk.le (hcont t ht x hx)
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2.le) hh
  dsimp [δ]
  linarith


private theorem later_gt {k h a u : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ha : 0 < a)
    (hu : u < canonicalStockBoundary k h a) :
    ∃ t : ℝ, a < t ∧ u < canonicalStockBoundary k h t := by
  by_contra! hdown
  have hu0 : 0 < u :=
    ((floor_pos hk h).trans (stock_floor_strict hk hh (show 0 < a+1 by linarith))).trans_le
      (hdown (a+1) (by linarith))
  let l := Real.log u
  let r := canonicalLogBoundary k h a
  have hlr : l < r := Real.log_lt_log hu0 hu
  have hp := (floor_pos hk h).trans (stock_floor_strict hk hh ha)
  have hr0 : r ≤ 0 := Real.log_nonpos hp.le (canonicalStockBoundary_lt_one hk.le ha).le
  have hex : Real.exp r = canonicalStockBoundary k h a := Real.exp_log hp
  let c := (l+r)/2
  let ρ := (r-l)/4
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hL : l < c-ρ := by dsimp [c,ρ]; linarith
  have hR : c+ρ < r := by dsimp [c,ρ]; linarith
  have hR0 : c+ρ < 0 := hR.trans_le hr0
  have hforce : h * Real.exp (c+ρ) < k := by
    rcases hh.eq_or_lt with he | hh'
    · rw [← he,zero_mul]
      exact hk
    · have he := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hR) hh'
      rw [hex] at he
      exact he.trans_le (canonical_exercise_ceiling hk hh ha)
  have hinit (x : ℝ) (hx : x ≤ c+ρ) : canonicalPrice k h x a = 1-Real.exp x := by
    have hx0 : x < 0 := hx.trans_lt hR0
    have hp : canonicalPrice k h x a = putPayoff x :=
      (canonicalPrice_contact_iff hk.le x ha).mpr ((Real.exp_le_exp.mpr (hx.trans hR.le)).trans_eq hex)
    simpa only [putPayoff,max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx0.le))] using hp
  apply no_jump_forced hk hh hρ hforce
    (hinit (c-ρ) (by linarith)) (hinit (c+ρ) le_rfl)
  intro t ht x hx
  have ht0 : 0 < t := ha.trans ht
  have hux : u < Real.exp x := by
    calc
      u = Real.exp l := (Real.exp_log hu0).symm
      _ < Real.exp x := Real.exp_lt_exp.mpr (hL.trans hx.1)
  exact ⟨ht0,(canonicalPrice_strict_continuation_iff hk.le x ht0).mpr
    ((hdown t ht).trans_lt hux)⟩

theorem canonical_stock_continuous_pos {k h a : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ha : 0 < a) :
    ContinuousAt (canonicalStockBoundary k h) a := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨t,ht,hut⟩ := later_gt hk hh ha hu
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact hut.trans_le (canonicalStockBoundary_antitone hk.le hs.le)
  · intro u hu
    exact canonicalStockBoundary_upperSemicontinuous hk.le a u hu

theorem canonical_log_continuous_pos (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    ContinuousAt (canonicalLogBoundary k h) t :=
  (canonical_stock_continuous_pos hk hh ht).log
    ((floor_pos hk h).trans (stock_floor_strict hk hh ht)).ne'

theorem canonical_stock_continuous_tail (hk : 0 < k) (hh : 0 ≤ h) :
    ∀ᶠ t in atTop, ContinuousAt (canonicalStockBoundary k h) t :=
  (eventually_gt_atTop 0).mono fun _ ht => canonical_stock_continuous_pos hk hh ht

theorem canonical_log_continuous_tail (hk : 0 < k) (hh : 0 ≤ h) :
    ∀ᶠ t in atTop, ContinuousAt (canonicalLogBoundary k h) t :=
  (eventually_gt_atTop 0).mono fun _ ht => canonical_log_continuous_pos hk hh ht

end AmericanPutConvexity.Geometry
