import AmericanPutConvexity.Hyper.ExpiryData
import AmericanPutConvexity.Stopping.ActualLogConvexity

/-! # Real transform bounds at expiry, including coincident rate and yield -/
namespace AmericanPutConvexity.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff ComplexOrder
noncomputable section

open Stopping
variable {k h l t u : ℝ}

theorem expiry_rate_bounds (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hl : 4 ≤ l) (hkl : k ≤ l) :
    l^2/2 ≤ balanceRate k h l ∧ balanceRate k h l ≤ 2*l^2 := by
  have hp : 0 ≤ l := by linarith
  unfold balanceRate
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hhk) hp]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hkl) hp, mul_nonneg hh hp]

/-- A single contact below a trial line controls the entire log boundary
up to a factor of two, without differentiability. -/
private lemma log_depth_line (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (ht : 0 < t) (hu : 0 < u) :
    -canonicalLogBoundary k h u ≤
      -canonicalLogBoundary k h t * (1 + 2 * u / t) := by
  have hneg := canonicalLogBoundary_neg hk hh hhk ht
  rcases le_or_gt u t with hut | hut
  · have h0 := canonicalLogBoundary_antitoneOn hk hh hhk hu.le ht.le hut
    nlinarith [mul_nonneg (neg_pos.mpr hneg).le
      (show 0 ≤ 2 * u / t by positivity)]
  have hp : 0 < t/2 := by positivity
  have hc := (canonicalLogBoundary_convexOn hk hh hhk).slope_mono_adjacent
    (x := t/2) (y := t) (z := u) hp hu (by linarith) hut
  have hs := (div_le_div_iff₀ (by linarith : 0 < t - t/2) (sub_pos.mpr hut)).mp hc
  have hhalf := canonicalLogBoundary_neg hk hh hhk hp
  rw [mul_add, mul_one, ← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ ht]
  nlinarith [mul_neg_of_neg_of_pos hhalf (sub_pos.mpr hut)]

/-- If the exponent at the wall is bounded by a line of small slope, then
the right side of spatial balance forces a finite upper bound for the exponent. -/
theorem expiry_balance_cap (hk : 0 < k) (hh : 0 ≤ h)
    (hl : 4 ≤ l) (hr : l^2/2 ≤ balanceRate k h l)
    {A : ℝ} (ha : ∀ u > 0, -l * canonicalLogBoundary k h u ≤ A + l^2/4*u) :
    l ≤ 4 * k * Real.exp A := by
  have hp : 0 < l := by linarith
  have h1 : 1 < l := by linarith
  have hm := sub_pos.mpr h1
  have hr0 := lt_of_lt_of_le (by positivity : 0 < l^2/2) hr
  have hn : -(l^2/4) < 0 := by exact neg_neg_of_pos (by positivity)
  have hi := (integrableOn_exp_mul_Ioi hn 0).const_mul (k/l * Real.exp A)
  have hc : 1 / (l*(l-1)) ≤
      ∫ u in Ioi (0:ℝ), k/l * Real.exp A * Real.exp (-(l^2/4)*u) := by
    rw [← canonical_spatial_balance hk hh l h1 hr0]
    apply setIntegral_mono_on (balance_source_integrable hk hh l hr0) hi measurableSet_Ioi
    intro u hu
    have hu' : 0 < u := hu
    unfold balanceSource
    refine (mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_right hr hu'.le, ha u hu'])) (by positivity)
  rw [integral_const_mul,integral_exp_mul_Ioi hn,mul_zero,Real.exp_zero] at hc
  have hpos := Real.exp_pos A
  have h' : l^2 ≤ 4*k*Real.exp A * (l-1) := by
    field_simp at hc
    nlinarith
  apply le_of_mul_le_mul_right _ hp
  nlinarith [mul_pos hk hpos]


theorem expiry_balance_low (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hl : 4 ≤ l) (hkl : k ≤ l) (ht : 0 < t) :
    l ≤ 4 * k * Real.exp (-l * canonicalLogBoundary k h t) ∨
    l*t < 8 * -canonicalLogBoundary k h t := by
  by_cases hm : l*t < 8 * -canonicalLogBoundary k h t
  · exact Or.inr hm
  have hp : 0 < l := by linarith
  apply Or.inl
  apply expiry_balance_cap hk hh hl (expiry_rate_bounds hk hh hhk hl hkl).1
  intro u hu
  have hy := mul_le_mul_of_nonneg_left (log_depth_line hk hh hhk ht hu) hp.le
  rw [mul_add,mul_one] at hy
  have hs : (-canonicalLogBoundary k h t) * (2 * u / t) ≤ l/4*u := by
    rw [← mul_div_assoc,div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hm) hu.le]
  nlinarith [mul_le_mul_of_nonneg_left hs hp.le]

private lemma source_nonneg_offset (hk : 0 < k) (hhk : h ≤ k)
    (hl : 4 ≤ l) {x : ℝ} (hx : x ≤ 0) :
    0 ≤ balanceSource k h l x + k*Real.exp 4/(l*(l-1)) ∧
    (4 ≤ -l*x → k/(l*(l-1)) * Real.exp (-l*x) ≤ balanceSource k h l x) := by
  have hp : 0 < l := by linarith
  have h1 : 0 < l-1 := by linarith
  have hs : Real.exp (-(l-1)*x) = Real.exp (-l*x) * Real.exp x := by
    rw [← Real.exp_add]
    ring_nf
  have hle : h * Real.exp x ≤ k := by
    refine (mul_le_mul_of_nonneg_right hhk (Real.exp_pos x).le).trans ?_
    exact mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.mpr hx)
  have hr : k / (l*(l-1)) * Real.exp (-l*x) ≤
      balanceSource k h l x + k / (l*(l-1)) * (2 * Real.exp (-l*x)) := by
    rw [balanceSource,hs]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hp.le) (Real.exp_pos (-l*x)).le]
  have hbig : 4 ≤ -l*x → k/(l*(l-1)) * Real.exp (-l*x) ≤ balanceSource k h l x := by
    intro h4
    have hex : l * Real.exp x ≤ l-2 := by
      have he := Real.add_one_le_exp (-x)
      rw [Real.exp_neg] at he
      rw [← one_div,le_div_iff₀ (Real.exp_pos x)] at he
      apply le_of_mul_le_mul_right _ (show 0 < -x+1 by linarith)
      have hx' : -2*x ≤ -l*x/2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left he hp.le]
    have ha := mul_le_mul_of_nonneg_left hex hk.le
    have hb := mul_le_mul_of_nonneg_right hhk (mul_pos hp (Real.exp_pos x)).le
    rw [balanceSource,hs]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show h * l * Real.exp x ≤ k * (l-2) by nlinarith)
      (Real.exp_pos (-l*x)).le]
  refine ⟨?_,hbig⟩
  rcases le_total 4 (-l*x) with h4 | h4
  · exact add_nonneg ((show 0 ≤ k / (l*(l-1)) * Real.exp (-l*x) by positivity).trans
      (hbig h4)) (by positivity)
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4)
    (show 0 ≤ k/(l*(l-1)) by positivity)
  rw [show k*Real.exp 4/(l*(l-1)) = k/(l*(l-1))*Real.exp 4 by ring]
  linarith



/-- Pointwise upper envelope for every large Laplace parameter. -/
theorem expiry_balance_high (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hl : 4 ≤ l) (hkl : k ≤ l) (ht : 0 < t) :
    Real.exp (-l * canonicalLogBoundary k h t - balanceRate k h l * t) ≤
      balanceRate k h l / k + Real.exp 4 := by
  have hp : 0 < l := by linarith
  have hl1 : 1 < l := by linarith
  have hm : 0 < l-1 := sub_pos.mpr hl1
  let R := balanceRate k h l
  have hr : 0 < R := lt_of_lt_of_le (by positivity : 0 < l^2/2)
    (expiry_rate_bounds hk hh hhk hl hkl).1
  rcases le_total (-l * canonicalLogBoundary k h t) 4 with h4 | h4
  · apply le_trans _ (le_add_of_nonneg_left (div_nonneg hr.le hk.le))
    apply Real.exp_le_exp.mpr
    exact (sub_le_self _ (mul_pos hr ht).le).trans h4
  let A := k * Real.exp 4/(l*(l-1))
  let B := k/(l*(l-1)) * Real.exp (-l * canonicalLogBoundary k h t)
  let g := fun u => Real.exp (-R*u) * balanceSource k h l (canonicalLogBoundary k h u) +
    A * Real.exp (-R*u)
  have hi : IntegrableOn g (Ioi 0) :=
    (balance_source_integrable hk hh l hr).add
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).const_mul A)
  have hni : ∀ u ∈ Ioi (0:ℝ), 0 ≤ g u := by
    intro u hu
    have hu' : 0 < u := hu
    have hc := (source_nonneg_offset hk hhk hl (weak_log_neg hk hh hu').le).1
    dsimp [g,A]
    rw [mul_comm (k*Real.exp 4 / _), ← mul_add]
    exact mul_nonneg (Real.exp_pos _).le hc
  have hc : (∫ u in Ioi t, B * Real.exp (-R*u)) ≤ ∫ u in Ioi (0:ℝ), g u := by
    refine le_trans ?_ (setIntegral_mono_set hi (ae_restrict_of_forall_mem
      measurableSet_Ioi hni) (Filter.Eventually.of_forall fun _ h => ht.trans h))
    apply setIntegral_mono_on ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) t).const_mul B)
      (hi.mono_set (Ioi_subset_Ioi ht.le)) measurableSet_Ioi
    intro u hu
    have htu : t < u := hu
    have hu' := ht.trans htu
    have hy := mul_le_mul_of_nonpos_left
      (canonicalLogBoundary_antitoneOn hk hh hhk ht.le hu'.le htu.le) (neg_nonpos.mpr hp.le)
    have hs := (source_nonneg_offset hk hhk hl (weak_log_neg hk hh hu').le).2 (h4.trans hy)
    have hb : B ≤ balanceSource k h l (canonicalLogBoundary k h u) :=
      le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) hs
    dsimp [g]
    rw [mul_comm B]
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
      (le_add_of_nonneg_right (by unfold A; positivity))
  dsimp only [g] at hc
  rw [integral_add (balance_source_integrable hk hh l hr)
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).const_mul A),
    integral_const_mul, integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hr),
    integral_exp_mul_Ioi (neg_neg_of_pos hr), mul_zero,Real.exp_zero,
    canonical_spatial_balance hk hh l hl1 hr] at hc
  change Real.exp (-l * canonicalLogBoundary k h t - R * t) ≤ R / k + Real.exp 4
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add]
  unfold B A at hc
  field_simp at hc ⊢
  linarith


end
end AmericanPutConvexity.Hyper
