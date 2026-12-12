import AmericanPutConvexity.Hyper.PacketLower
import AmericanPutConvexity.Hyper.EdgeLimits
import AmericanPutConvexity.Hyper.PickContinuation

/-! # The lower trace through the first square-root edge -/
namespace AmericanPutConvexity.Hyper.Packet
open Set Filter
open scoped Topology ContDiff ComplexOrder
noncomputable section

variable {k h : ℝ}

/-- The first sheet, expressed in the original rate coordinate. -/
def start (k h : ℝ) (z : ℂ) :=
  firstSheet k h (balanceEntire k h) (Complex.sqrt ((speed k h:ℂ)^2 - z))

private theorem recover_rate (k h : ℝ) (z : ℂ) :
    pickRate k h (Complex.sqrt ((speed k h:ℂ)^2 - z)) = z := by
  rw [pickRate, Complex.sqrt, Complex.cpow_ofNat_inv_pow, sub_sub_cancel]

theorem start_eq (k h : ℝ) (z : ℂ) :
    start k h z = balanceEntire k h (principalRate k h z) / z -
      remainderTransform k h (gamma k h) 1 (principalRate k h z) z := by
  have he := recover_rate k h z
  unfold pickRate at he
  rw [start, firstSheet, he, principalRate, sub_eq_neg_add _ (speed k h:ℂ)]

theorem slope_ne (hk : 0 < k) (hh : 0 ≤ h) :
    deriv (firstSheet k h (balanceEntire k h)) 0 ≠ 0 := by
  intro hz
  have hpos := putEdge_pos hk hh
  simp [putEdge, edgeCoefficient, hz] at hpos

private theorem start_sheet (hk : 0 < k) (hh : 0 ≤ h) {z : ℂ}
    (hz : z.re ∈ band (speed k h ^ 2) 1) :
    AnalyticAt ℂ (firstSheet k h (balanceEntire k h))
      (Complex.sqrt ((speed k h:ℂ)^2 - z)) := by
  have hb : 0 < z.re ∧ z.re < 2 * speed k h ^ 2 := by
    simpa [band, two_mul] using hz
  apply pick_sheet_analytic hk hh
  · rw [recover_rate]
    exact fun he => hb.1.ne' (by rw [he, Complex.zero_re])
  · rw [recover_rate]
    exact hb.2

private theorem root_lower_cont (r : ℝ) {e x : ℝ} (he : 0 ≤ e) :
    ContinuousWithinAt
      (fun p : ℝ × ℝ => Complex.sqrt ((r:ℂ) - ((p.2:ℂ) - p.1 * Complex.I)))
      (Ici 0 ×ˢ univ) (e,x) := by
  let W := fun p : ℝ × ℝ => (r:ℂ) - ((p.2:ℂ) - p.1 * Complex.I)
  let F := fun p => (Real.sqrt ((‖W p‖ + (W p).re)/2) : ℂ) +
    (Real.sqrt ((‖W p‖ - (W p).re)/2) : ℂ) * Complex.I
  have hW : Continuous W := by unfold W; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  refine hF.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨he, mem_univ _⟩
  filter_upwards [self_mem_nhdsWithin] with p hp
  have him : 0 ≤ (W p).im := by simpa [W] using (show 0 ≤ p.1 from hp.1)
  change Complex.sqrt (W p) = F p
  rw [Complex.sqrt_eq_real_add_ite, if_pos him, one_mul]

theorem start_cont (hk : 0 < k) (hh : 0 ≤ h) {e x : ℝ} (he : 0 ≤ e)
    (hx : x ∈ band (speed k h ^ 2) 1) :
    ContinuousWithinAt (fun p : ℝ × ℝ => start k h ((p.2:ℂ) - p.1 * Complex.I))
      (Ici 0 ×ˢ univ) (e,x) := by
  have hs := start_sheet hk hh (z := (x:ℂ) - e*Complex.I) (by simpa using hx)
  have hc := root_lower_cont (speed k h ^ 2) (x := x) he
  rw [Complex.ofReal_pow] at hc
  exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℝ × ℝ =>
    Complex.sqrt ((speed k h:ℂ)^2 - ((p.2:ℂ) - p.1 * Complex.I))) hs.continuousAt hc

private theorem root_real_smooth {r x : ℝ} (hne : x ≠ r) :
    ContDiffAt ℝ ∞ (fun t : ℝ => Complex.sqrt ((r:ℂ) - t)) x := by
  have ho : ContDiff ℝ ∞ (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  rcases hne.lt_or_gt with h | h
  · have hs : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt (r-t)) x :=
      (contDiffAt_const.sub contDiffAt_id).sqrt (sub_ne_zero.mpr h.ne')
    apply (ho.contDiffAt.comp x hs).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    rw [← Complex.ofReal_sub, Complex.sqrt_of_nonneg
      (by exact_mod_cast (show 0 ≤ r-t from sub_nonneg.mpr (le_of_lt ht))), Complex.ofReal_re]
    rfl
  · have hs : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt (t-r)) x :=
      (contDiffAt_id.sub contDiffAt_const).sqrt (sub_ne_zero.mpr h.ne')
    have hc : ContDiffAt ℝ ∞ (fun t : ℝ => Complex.I * Real.sqrt (t-r)) x :=
      contDiffAt_const.mul (ho.contDiffAt.comp x hs)
    apply hc.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    have hpos : 0 ≤ ((t-r:ℝ):ℂ) := by
      exact_mod_cast (show 0 ≤ t-r from sub_nonneg.mpr (le_of_lt ht))
    rw [← Complex.ofReal_sub, ← neg_sub, Complex.ofReal_neg, Complex.sqrt_neg_of_nonneg hpos,
      Complex.sqrt_of_nonneg hpos, Complex.ofReal_re]

theorem start_smooth (hk : 0 < k) (hh : 0 ≤ h) {x : ℝ}
    (hx : x ∈ band (speed k h ^ 2) 1) (hne : x ≠ speed k h ^ 2) :
    ContDiffAt ℝ ∞ (fun t : ℝ => start k h t) x := by
  have hs := start_sheet hk hh (z := (x:ℂ)) hx
  have hc := root_real_smooth hne
  rw [Complex.ofReal_pow] at hc
  exact ContDiffAt.comp (f := fun t : ℝ => Complex.sqrt ((speed k h:ℂ)^2 - t)) x
    (hs.contDiffAt.restrict_scalars ℝ) hc

end
end AmericanPutConvexity.Hyper.Packet
