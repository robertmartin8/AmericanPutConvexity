import AmericanPutConvexity.Hyper.PacketSheetData
import AmericanPutConvexity.Hyper.CauchyWindowRegular

/-! # Multiplication of a compact window by a locally analytic factor -/

namespace AmericanPutConvexity.Hyper.Packet
open Filter Set MeasureTheory CauchyWindow Metric
open scoped Topology ContDiff
noncomputable section

variable {s : Set ℝ} {χ : ℝ → ℂ} {P : ℂ → ℂ}

/-- Only analyticity near the support matters. Outside, the product is locally zero. -/
theorem Test.mul_analytic (hχ : Test s χ) (hp : ∀ x ∈ s, AnalyticAt ℂ P (x:ℂ)) :
    Test s (fun x => χ x * P x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hχ.compact.mul_right (f' := fun x : ℝ => P x),
    tsupport_mul_subset_left.trans hχ.sub⟩
  intro x
  by_cases hx : x ∈ tsupport χ
  · have ha : ContDiffAt ℝ ∞ P (x:ℂ) :=
      (hp x (hχ.sub hx)).contDiffAt.restrict_scalars ℝ
    exact hχ.smooth.contDiffAt.mul (ha.comp x Complex.ofRealCLM.contDiff.contDiffAt)
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [show χ y = 0 from hy]

def traceRemainder (Y : ℝ) (χ : ℝ → ℂ) (P H : ℂ → ℂ) (e x : ℝ) :=
  osc Y x * χ x * (P (x - e * Complex.I) - P x) * H (x - e * Complex.I)

theorem traceRemainder_compact (hχ : Test s χ) (Y : ℝ) (P H : ℂ → ℂ) (e : ℝ) :
    HasCompactSupport (traceRemainder Y χ P H e) := by
  exact ((hχ.compact.mul_left (f := osc Y)).mul_right
    (f' := fun x : ℝ => P (x - e * Complex.I) - P x)).mul_right
      (f' := fun x : ℝ => H (x - e * Complex.I))
/-- A single integrable envelope controls all the small vertical displacements,
even when the multiplier has no regularity off its analytic neighborhood. -/
theorem traceRemainder_bound (hχ : Test s χ) (hp : ∀ x ∈ s, AnalyticAt ℂ P (x:ℂ))
    (Y : ℝ) {H : ℂ → ℂ} (hH : Continuous H) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ᶠ e in 𝓝[>] (0:ℝ),
      Continuous (traceRemainder Y χ P H e) ∧
        ∀ x, ‖traceRemainder Y χ P H e x‖ ≤ B x * e := by
  let A := Complex.ofReal '' tsupport χ
  have hA : IsCompact A :=
    (show IsCompact (tsupport χ) from hχ.compact).image Complex.continuous_ofReal
  have hsub : A ⊆ {z | AnalyticAt ℂ P z} := by
    rintro _ ⟨x,hx,rfl⟩
    exact hp x (hχ.sub hx)
  obtain ⟨δ,hδ,hδA⟩ := hA.exists_cthickening_subset_open (isOpen_analyticAt ℂ P) hsub
  have ha : AnalyticOnNhd ℂ P (cthickening δ A) := fun _ hz => hδA hz
  have hc : IsCompact (cthickening δ A) := hA.cthickening
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (deriv P) (cthickening δ A) from
      fun z hz => (ha z hz).deriv.continuousAt.continuousWithinAt)
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn hH.continuousOn
  refine ⟨fun x => ‖χ x‖ * C * L,
    ((hχ.smooth.continuous.integrable_of_hasCompactSupport hχ.compact).norm.mul_const C).mul_const L,
    ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with e he0 heδ
  have he : 0 < e := he0
  let z (x : ℝ) := (x:ℂ) - e * Complex.I
  have hz : Continuous z := by unfold z; fun_prop
  have hd (x : ℝ) : ‖z x - x‖ = e := by
    rw [show z x - x = -(e * Complex.I) by unfold z; ring, norm_neg, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg he.le]
  have hb (x : ℝ) : z x ∈ closedBall (x:ℂ) δ := by
    rw [mem_closedBall, dist_eq_norm, hd]
    exact le_of_lt heδ
  have hball (x : ℝ) (hx : x ∈ tsupport χ) :
      closedBall (x:ℂ) δ ⊆ cthickening δ A :=
    closedBall_subset_cthickening (mem_image_of_mem Complex.ofReal hx) δ
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hosc : Continuous (osc Y) := by unfold osc; fun_prop
      have h1 := (ha (z x) (hball x hx (hb x))).continuousAt.comp (x := x) hz.continuousAt
      have h2 := (hp x (hχ.sub hx)).continuousAt.comp (x := x)
        Complex.continuous_ofReal.continuousAt
      exact (((hosc.mul hχ.smooth.continuous).continuousAt).mul (h1.sub h2)).mul
        (hH.comp hz).continuousAt
    · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [traceRemainder, show χ y = 0 from hy]
  · intro x
    by_cases hx : χ x = 0
    · simp [traceRemainder,hx]
    have ht := hball x (subset_tsupport χ hx)
    have hdiff : ‖P (z x) - P x‖ ≤ C * e := by
      rw [← hd x]
      exact (convex_closedBall (x:ℂ) δ).norm_image_sub_le_of_norm_deriv_le
        (fun u hu => (ha u (ht hu)).differentiableAt) (fun u hu => hC u (ht hu))
        (mem_closedBall_self hδ.le) (hb x)
    simp only [traceRemainder, norm_mul, osc_norm, one_mul]
    calc
      _ ≤ ‖χ x‖ * (C * e) * L :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)) (hL _ (ht (hb x)))
          (norm_nonneg _) ((by positivity : 0 ≤ ‖χ x‖ * ‖P (z x) - P x‖).trans
            (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)))
      _ = _ := by ring

end
end AmericanPutConvexity.Hyper.Packet

