import AmericanPutConvexity.Hyper.TraceLaw
import AmericanPutConvexity.Hyper.Put

/-! # Differential transcendence from the master identity and continuation sheets

The two boundary trace equations in LogTransform are now derived by
analytic uniqueness. The actual construction of the sheets and the
local jump calculus is still required.
-/

namespace AmericanPutConvexity.Hyper
variable {k h : ℝ}

/-- The case n=1 in the square-root coordinate, before any contour
inversion. The entire source and nonlinear remainder determine a
holomorphic germ through the first branch point. -/
noncomputable def firstSheet (k h : ℝ) (source : ℂ → ℂ) (w : ℂ) : ℂ :=
  source (w - speed k h) / ((speed k h : ℂ)^2 - w^2) -
    remainderTransform k h (gamma k h) 1 (w - speed k h) ((speed k h : ℂ)^2 - w^2)

theorem firstSheet_analytic (hk : 0 < k) (hh : 0 ≤ h) {source : ℂ → ℂ}
    (he : AnalyticOnNhd ℂ source Set.univ) : AnalyticAt ℂ (firstSheet k h source) 0 := by
  have hv := Complex.ofReal_ne_zero.mpr (speed_pos hk h).ne'
  have hs : AnalyticAt ℂ (fun w => source (w - speed k h)) 0 :=
    (he _ (Set.mem_univ _)).comp (analyticAt_id.sub analyticAt_const)
  apply (hs.div (analyticAt_const.sub (analyticAt_id.pow 2)) _).sub
    (canonical_remainder_at_first hk hh (gamma k h) le_rfl)
  simpa using pow_ne_zero 2 hv

theorem master_firstSheet (hk : 0 < k) (hh : 0 ≤ h) {source : ℂ → ℂ}
    (hm : MasterIdentity k h source) {z : ℂ} (hz : z.re < 0) :
    rateTransform 0 (logGap k h) z = firstSheet k h source (principalRate k h z + speed k h) := by
  have he := qKernel_rate_split hk hh (hz.trans (pow_pos (speed_pos hk h) 2))
    (gamma k h) (principalRate k h z) (n := 1) le_rfl
  rw [hm.identity z hz, Finset.Icc_eq_empty_of_lt (by decide : 1 < (2:ℕ)),
    Finset.sum_empty,add_zero] at he
  have hs : (principalRate k h z + speed k h)^2 = (speed k h : ℂ)^2 - z := by
    simp only [principalRate,neg_add_cancel_comm,Complex.sqrt,Complex.cpow_ofNat_inv_pow]
  rw [firstSheet,add_sub_cancel_right,hs,sub_sub_cancel]
  exact eq_sub_of_add_eq he.symm

theorem canonical_hyper_of_sheets (hk : 0 < k) (hh : 0 ≤ h)
    (ha : AnalyticOnNhd ℝ (logGap k h) (Set.Ioi 0)) (d : TraceLaw k h)
    (hl : (d.toLogTransform hk hh).respects_regular)
    (hj : CompatibleJets d.base (stockGap k h)) :
    LocallyHypertranscendental (logPrice k h) ∧ LocallyHypertranscendental (stockPrice k h) :=
  canonical_hyper_of_transform hk hh ha (d.toLogTransform hk hh) hl hj

end AmericanPutConvexity.Hyper
