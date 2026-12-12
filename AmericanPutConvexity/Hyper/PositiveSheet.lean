import AmericanPutConvexity.Hyper.Synthesis
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The original transform on the positive square-root ray

The rate vanishes at `w = speed k h`. Multiplying the identity by the rate
before continuation allows the identity theorem to cross this point.
-/

namespace AmericanPutConvexity.Hyper
open Filter Set
open scoped Topology
noncomputable section

variable {k h : ℝ} {source : ℂ → ℂ}

open scoped ComplexOrder in
private theorem principalRate_real {w : ℝ} (hw : 0 < w) :
    principalRate k h ((speed k h : ℂ)^2 - (w : ℂ)^2) + speed k h = w := by
  rw [principalRate, neg_add_cancel_comm, sub_sub_cancel, ← Complex.ofReal_pow,
    Complex.sqrt_of_nonneg (by exact_mod_cast sq_nonneg w), Complex.ofReal_re,
    Real.sqrt_sq hw.le]

/-- The identity with its denominator cleared holds on the full positive
real ray, including the point of zero rate. -/
theorem master_positive_ray (hk : 0 < k) (hh : 0 ≤ h) (hm : MasterIdentity k h source)
    {w : ℝ} (hw : 0 < w) :
    source (w - (speed k h : ℂ)) =
      (rateTransform 0 (logGap k h) ((speed k h : ℂ)^2 - (w : ℂ)^2) +
       remainderTransform k h (gamma k h) 1 (w - speed k h) ((speed k h : ℂ)^2 - (w : ℂ)^2)) *
        ((speed k h : ℂ)^2 - (w : ℂ)^2) := by
  let v := speed k h
  have hv : 0 < v := speed_pos hk h
  let x := fun z : ℂ => (v : ℂ)^2 - z^2
  let r := fun z : ℂ => z - v
  let U := Complex.ofReal '' Ioi (0 : ℝ)
  have hU : IsPreconnected U := isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn
  have hx : ∀ z ∈ U, (x z).re < v^2 := by
    rintro _ ⟨t,ht,rfl⟩
    simp only [x, Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sub_lt_self _ (pow_pos ht 2)
  have hA : AnalyticOnNhd ℂ (fun z => source (r z)) U := fun z _ =>
    (hm.entire (r z) (mem_univ _)).comp (analyticAt_id.sub analyticAt_const)
  have hB : AnalyticOnNhd ℂ (fun z =>
      (rateTransform 0 (logGap k h) (x z) +
       remainderTransform k h (gamma k h) 1 (r z) (x z)) * x z) U := by
    intro z hz
    have hxx : AnalyticAt ℂ x z := analyticAt_const.sub (analyticAt_id.pow 2)
    have hr : AnalyticAt ℂ r z := analyticAt_id.sub analyticAt_const
    have ht : AnalyticAt ℂ (rateTransform 0 (logGap k h)) (x z) := by
      simpa only [pow_one, Nat.cast_one, one_mul] using
        (canonical_rate_analytic hk hh 1 (x z) (by simpa using hx z hz))
    have hz' : (x z).re < ((1 + 1 : ℕ) : ℝ) * speed k h ^ 2 := by
      change (x z).re < ((1 + 1 : ℕ) : ℝ) * v ^ 2
      push_cast
      nlinarith [hx z hz]
    exact ((ht.comp hxx).add (canonical_remainder_analytic hk hh _ 1 hxx hr hz')).mul hxx
  refine hA.eqOn_of_preconnected_of_frequently_eq hB hU
    (show (v : ℂ) ∈ U from ⟨v,hv,rfl⟩) ?_ (show (w : ℂ) ∈ U from ⟨w,hw,rfl⟩)
  have hl : Tendsto Complex.ofReal (𝓝[>] v) (𝓝[≠] (v : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto v).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun he => (ne_of_gt ht) (Complex.ofReal_injective he)
  apply hl.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htv : v < t := ht
  have hneg : (x t).re < 0 := by
    simp only [x, Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    nlinarith
  have hne : x t ≠ 0 := fun he => by simp [he] at hneg
  have he := master_firstSheet hk hh hm hneg
  rw [show principalRate k h (x t) + speed k h = t from principalRate_real (hv.trans htv),
    firstSheet] at he
  exact (div_eq_iff hne).mp (eq_sub_iff_add_eq.mp he).symm

/-- At zero rate the source necessarily cancels the apparent pole. -/
theorem MasterIdentity.source_zero (hm : MasterIdentity k h source)
    (hk : 0 < k) (hh : 0 ≤ h) : source 0 = 0 := by
  simpa using master_positive_ray hk hh hm (speed_pos hk h)

theorem firstSheet_eq_real (hk : 0 < k) (hh : 0 ≤ h) {source : ℂ → ℂ}
    (hm : MasterIdentity k h source) {w : ℝ} (hw : 0 < w) (hw' : w < speed k h) :
    firstSheet k h source w =
      rateTransform 0 (logGap k h) ((speed k h : ℂ)^2 - (w : ℂ)^2) := by
  have hne : (speed k h : ℂ)^2 - (w : ℂ)^2 ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith)
  rw [firstSheet, master_positive_ray hk hh hm hw, mul_div_cancel_right₀ _ hne,
    add_sub_cancel_right]

end
end AmericanPutConvexity.Hyper
