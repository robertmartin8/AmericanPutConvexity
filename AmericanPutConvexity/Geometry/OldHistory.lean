import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Heat normal flux from old history

The initial heat data and the history up to half the current time are handled
by a common finite measure. The lag map is constant zero for the initial
data and the identity for the time history. The derivative below is taken
inside the integral, leaving any moving-cutoff term separate. -/

namespace AmericanPutConvexity.Geometry
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- Heat flux without the universal normalization, at gap `r` and elapsed time `u`. -/
def oldHeatKernel (r u : ℝ) : ℝ :=
  r/(u*Real.sqrt u)*Real.exp (-(r^2)/(4*u))

/-- Partial time derivative for gap velocity `-v` and elapsed-time velocity one. -/
def oldHeatKernelDt (r u v : ℝ) : ℝ :=
  (-v - 3*r/(2*u) + r*(2*r*v + r^2/u)/(4*u)) /
    (u*Real.sqrt u)*Real.exp (-(r^2)/(4*u))

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {σ y b v : ℝ → ℝ} {B l : ℝ}

private theorem ratio_limit (a : ℝ) :
    Tendsto (fun t : ℝ => (t/(t-a), (t-a)⁻¹)) atTop (𝓝 (1,0)) := by
  have h : Tendsto (fun t : ℝ => t-a) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (c+a)] with t ht
    linarith
  have hi : Tendsto (fun t : ℝ => (t-a)⁻¹) atTop (𝓝 0) := h.inv_tendsto_atTop
  have hq : Tendsto (fun t : ℝ => t/(t-a)) atTop (𝓝 1) := by
    have hh : Tendsto (fun t : ℝ => 1+a*(t-a)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul a)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop a] with t ht
    have hta : 0 < t-a := by linarith
    field_simp
    ring
  exact hq.prodMk_nhds hi

private theorem oldHistory_dct (hσ : Measurable σ) (hy : Measurable y)
    (hs : ∀ᵐ s ∂μ, 0 ≤ σ s) (hY : ∀ᵐ s ∂μ, |y s| ≤ B)
    (hb : Tendsto b atTop (𝓝 l)) (hv : Tendsto (fun t => t*v t) atTop (𝓝 0))
    (F : ℝ × ℝ × ℝ × ℝ → ℝ) (hF : Continuous F) :
    Tendsto (fun t => ∫ s in {s | σ s ≤ t/2},
      F (y s-b t,t*v t,t/(t-σ s),(t-σ s)⁻¹) ∂μ)
      atTop (𝓝 (∫ s, F (y s-l,0,1,0) ∂μ)) := by
  let R := B+|l|+1
  let K := Icc (-R) R ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  let E := fun t : ℝ => {s | σ s ≤ t/2}
  have hE (t : ℝ) : MeasurableSet (E t) := measurableSet_le hσ measurable_const
  let G := fun t : ℝ => (E t).indicator
    (fun s => F (y s-b t,t*v t,t/(t-σ s),(t-σ s)⁻¹))
  have hi : Tendsto (fun t => ∫ s, G t s ∂μ) atTop (𝓝 (∫ s, F (y s-l,0,1,0) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => |C|)
    · refine Eventually.of_forall (fun t => ?_)
      apply AEStronglyMeasurable.indicator _ (hE t)
      apply Measurable.aestronglyMeasurable
      exact hF.measurable.comp ((hy.sub measurable_const).prodMk
        (measurable_const.prodMk ((measurable_const.div (measurable_const.sub hσ)).prodMk
          (measurable_const.sub hσ).inv)))
    · filter_upwards [eventually_ge_atTop (2 : ℝ),
        hb.eventually (Metric.ball_mem_nhds _ zero_lt_one),
        hv.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with t ht hbt hvt
      filter_upwards [hs,hY] with s hss hys
      by_cases he : s ∈ E t
      · rw [show G t s = F (y s-b t,t*v t,t/(t-σ s),(t-σ s)⁻¹) from indicator_of_mem he _]
        apply le_trans (hC _ _) (le_abs_self C)
        change σ s ≤ t/2 at he
        rw [Real.dist_eq] at hbt hvt
        have hu : 1 ≤ t-σ s := by linarith
        have hu' : 0 < t-σ s := by linarith
        refine ⟨?_, ?_, ⟨div_nonneg (by linarith) hu'.le, (div_le_iff₀ hu').mpr (by linarith)⟩,
          ⟨inv_nonneg.mpr hu'.le, inv_le_one_of_one_le₀ hu⟩⟩
        · unfold R
          rw [mem_Icc, ← abs_le]
          exact (abs_sub _ _).trans (by
            have hh := abs_sub_abs_le_abs_sub (b t) l
            linarith)
        · rw [mem_Icc, ← abs_le]
          simpa using hvt.le
      · unfold G
        rw [indicator_of_notMem he, norm_zero]
        exact abs_nonneg _
    · exact integrable_const _
    · refine Eventually.of_forall (fun s => ?_)
      have hh := (tendsto_const_nhds (x := y s) |>.sub hb).prodMk_nhds
        (hv.prodMk_nhds (ratio_limit (σ s)))
      apply ((hF.tendsto _).comp hh).congr'
      filter_upwards [eventually_ge_atTop (2*σ s)] with t ht
      unfold G
      rw [indicator_of_mem (show s ∈ E t from show σ s ≤ t/2 by linarith)]
      rfl
  simpa only [G, integral_indicator (hE _), E] using hi

theorem oldHistory_limit (hσ : Measurable σ) (hy : Measurable y)
    (hs : ∀ᵐ s ∂μ, 0 ≤ σ s) (hY : ∀ᵐ s ∂μ, |y s| ≤ B)
    (hb : Tendsto b atTop (𝓝 l)) :
    Tendsto (fun t => t*Real.sqrt t * ∫ s in {s | σ s ≤ t/2},
      oldHeatKernel (y s-b t) (t-σ s) ∂μ) atTop (𝓝 (∫ s, y s-l ∂μ)) := by
  let F := fun p : ℝ × ℝ × ℝ × ℝ =>
    p.1*p.2.2.1*Real.sqrt p.2.2.1 * Real.exp (-(p.1^2)*p.2.2.2/4)
  have hv : Tendsto (fun t : ℝ => t*(0 : ℝ)) atTop (𝓝 0) := by
    simp only [mul_zero]
    exact tendsto_const_nhds
  have hh := oldHistory_dct (v := fun _ => 0) hσ hy hs hY hb hv F (by unfold F; fun_prop)
  have h0 (r : ℝ) : F (r,0,1,0) = r := by simp [F]
  simp only [h0] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall (fun s => ?_)
  unfold F oldHeatKernel
  dsimp only
  rw [Real.sqrt_div ht.le]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring_nf

theorem oldHistoryDt_limit (hσ : Measurable σ) (hy : Measurable y)
    (hs : ∀ᵐ s ∂μ, 0 ≤ σ s) (hY : ∀ᵐ s ∂μ, |y s| ≤ B)
    (hb : Tendsto b atTop (𝓝 l)) (hv : Tendsto (fun t => t*v t) atTop (𝓝 0)) :
    Tendsto (fun t => t^2*Real.sqrt t * ∫ s in {s | σ s ≤ t/2},
      oldHeatKernelDt (y s-b t) (t-σ s) (v t) ∂μ)
      atTop (𝓝 ((-3/2)*(∫ s, y s-l ∂μ))) := by
  let F := fun p : ℝ × ℝ × ℝ × ℝ =>
    let r := p.1
    let w := p.2.1
    let q := p.2.2.1
    let u := p.2.2.2
    (-w - 3*r*q/2 + r*(2*r*w + r^2*q)*u/4)*q*Real.sqrt q*Real.exp (-(r^2)*u/4)
  have hh := oldHistory_dct hσ hy hs hY hb hv F (by unfold F; fun_prop)
  have h0 (r : ℝ) : F (r,0,1,0) = -3/2*r := by simp [F]; ring
  simp only [h0, integral_const_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall (fun s => ?_)
  unfold F oldHeatKernelDt
  dsimp only
  rw [Real.sqrt_div ht.le]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring_nf

theorem oldHeatKernel_hasDerivAt {t s w : ℝ} (ht : s < t) (z : ℝ)
    (hb : HasDerivAt b w t) :
    HasDerivAt (fun u => oldHeatKernel (z-b u) (u-s))
      (oldHeatKernelDt (z-b t) (t-s) w) t := by
  have hu : 0 < t-s := sub_pos.mpr ht
  have hr := hb.const_sub z
  have hd := (hasDerivAt_id' t).sub_const s
  have hden : HasDerivAt (fun u => (u-s)*Real.sqrt (u-s)) (3*Real.sqrt (t-s)/2) t := by
    convert! hd.mul (hd.sqrt hu.ne') using 1
    field_simp
    nlinarith [Real.sq_sqrt hu.le]
  have hquot := hr.div hden (by change (t-s)*Real.sqrt (t-s) ≠ 0; positivity)
  have hexp := (((hr.pow 2).neg).div (hd.const_mul 4)
    (by change 4*(t-s) ≠ 0; positivity)).exp
  unfold oldHeatKernel oldHeatKernelDt
  convert! hquot.mul hexp using 1
  simp only [Pi.div_apply, Pi.neg_apply, Pi.pow_apply]
  norm_num
  field_simp

end
end AmericanPutConvexity.Geometry
