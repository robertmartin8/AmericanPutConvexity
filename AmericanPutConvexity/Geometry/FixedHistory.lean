import AmericanPutConvexity.Geometry.OldHistory
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of the flux from a fixed finite history

When the history lags stay bounded below, inverse elapsed time lies in a
compact interval, even if the history extends indefinitely into the past.
-/

namespace AmericanPutConvexity.Geometry
open Filter MeasureTheory Set
open scoped Topology

noncomputable section

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {σ y b : ℝ → ℝ} {B t : ℝ}

private theorem kernel_pair_bound (R V : ℝ) :
    ∃ C : ℝ, ∀ r v u : ℝ, |r| ≤ R → |v| ≤ V → 1/2 ≤ u →
      ‖oldHeatKernel r u‖ ≤ C ∧ ‖oldHeatKernelDt r u v‖ ≤ C := by
  let F := fun p : ℝ × ℝ × ℝ =>
    let r := p.1
    let v := p.2.1
    let q := p.2.2
    let W := q * Real.sqrt q * Real.exp (-(r^2)*q/4)
    (r * W, (-v - 3*r*q/2 + r*(2*r*v + r^2*q)*q/4) * W)
  have hF : Continuous F := by unfold F; fun_prop
  have hK : IsCompact (Icc (-R) R ×ˢ Icc (-V) V ×ˢ Icc (0:ℝ) 2) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C, fun r v u hr hv hu => ?_⟩
  have hu' : 0 < u := by linarith
  have hq : u⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hu']
    linarith
  have h := hC (r,v,u⁻¹)
    ⟨abs_le.mp hr, abs_le.mp hv, inv_nonneg.mpr hu'.le, hq⟩
  have he : F (r,v,u⁻¹) = (oldHeatKernel r u, oldHeatKernelDt r u v) := by
    unfold F oldHeatKernel oldHeatKernelDt
    dsimp only
    rw [Real.sqrt_inv]
    simp only [div_eq_mul_inv, mul_inv_rev]
    congr 1 <;> ring_nf
  rw [he, Prod.norm_def] at h
  exact max_le_iff.mp h

private theorem fixed_meas (hσ : Measurable σ) (hy : Measurable y) (x z v : ℝ) :
    Measurable (fun s => oldHeatKernel (y s-z) (x-σ s)) ∧
    Measurable (fun s => oldHeatKernelDt (y s-z) (x-σ s) v) := by
  unfold oldHeatKernel oldHeatKernelDt
  constructor <;> fun_prop

private theorem fixed_history_aux (hσ : Measurable σ) (hy : Measurable y)
    (hs : ∀ᵐ s ∂μ, σ s ≤ t-1 ∧ |y s| ≤ B)
    (hb : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ b x) (hc : ContinuousAt (deriv b) t) :
    (∀ᶠ x in 𝓝 t, Integrable (fun s => oldHeatKernel (y s-b x) (x-σ s)) μ) ∧
    Integrable (fun s => oldHeatKernelDt (y s-b t) (t-σ s) (deriv b t)) μ ∧
    HasDerivAt (fun x => ∫ s, oldHeatKernel (y s-b x) (x-σ s) ∂μ)
      (∫ s, oldHeatKernelDt (y s-b t) (t-σ s) (deriv b t) ∂μ) t := by
  let F := fun x s => oldHeatKernel (y s-b x) (x-σ s)
  let G := fun x s => oldHeatKernelDt (y s-b x) (x-σ s) (deriv b x)
  obtain ⟨C, hC⟩ := kernel_pair_bound (B+|b t|+1) (|deriv b t|+1)
  have hn : ∀ᶠ x in 𝓝 t, t-1/2 < x ∧ DifferentiableAt ℝ b x ∧
      |b x| ≤ |b t|+1 ∧ |deriv b x| ≤ |deriv b t|+1 := by
    filter_upwards [lt_mem_nhds (show t-1/2 < t by linarith), hb,
      hb.self_of_nhds.continuousAt.abs.eventually
        (gt_mem_nhds (show |b t| < |b t|+1 by linarith)),
      hc.abs.eventually (gt_mem_nhds (show |deriv b t| < |deriv b t|+1 by linarith))]
      with x hx hbx hz hv
    exact ⟨hx,hbx,hz.le,hv.le⟩
  obtain ⟨S,hS,hz⟩ := hn.exists_mem
  have hbound : ∀ᵐ s ∂μ, ∀ x ∈ S, ‖F x s‖ ≤ C ∧ ‖G x s‖ ≤ C := by
    filter_upwards [hs] with s hs'
    intro x hx
    obtain ⟨he,_,hr,hv⟩ := hz x hx
    exact hC _ _ _ ((abs_sub _ _).trans (by linarith [hs'.2])) hv (by linarith [hs'.1])
  have hFm : ∀ x, AEStronglyMeasurable (F x) μ :=
    fun x => (fixed_meas hσ hy x (b x) (deriv b x)).1.aestronglyMeasurable
  have hGm : AEStronglyMeasurable (G t) μ :=
    (fixed_meas hσ hy t (b t) (deriv b t)).2.aestronglyMeasurable
  have hFi : ∀ᶠ x in 𝓝 t, Integrable (F x) μ := by
    filter_upwards [hS] with x hx
    exact (integrable_const C).mono' (hFm x) (hbound.mono fun _ h => (h x hx).1)
  refine ⟨hFi, hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hS (Eventually.of_forall hFm) hFi.self_of_nhds hGm
    (hbound.mono fun _ h x hx => (h x hx).2) (integrable_const C) ?_⟩
  filter_upwards [hs] with s hs'
  intro x hx
  exact oldHeatKernel_hasDerivAt (show σ s < x by linarith [hs'.1, (hz x hx).1])
    (y s) (hz x hx).2.1.hasDerivAt

theorem fixedHistory_integrable_near (hσ : Measurable σ) (hy : Measurable y)
    (hs : ∀ᵐ s ∂μ, σ s ≤ t-1 ∧ |y s| ≤ B)
    (hb : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ b x) (hc : ContinuousAt (deriv b) t) :
    ∀ᶠ x in 𝓝 t, Integrable (fun s => oldHeatKernel (y s-b x) (x-σ s)) μ :=
  (fixed_history_aux hσ hy hs hb hc).1

theorem fixedHistory_integrable (hσ : Measurable σ) (hy : Measurable y)
    (hs : ∀ᵐ s ∂μ, σ s ≤ t-1 ∧ |y s| ≤ B)
    (hb : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ b x) (hc : ContinuousAt (deriv b) t) :
    Integrable (fun s => oldHeatKernel (y s-b t) (t-σ s)) μ ∧
    Integrable (fun s => oldHeatKernelDt (y s-b t) (t-σ s) (deriv b t)) μ :=
  ⟨(fixedHistory_integrable_near hσ hy hs hb hc).self_of_nhds,
    (fixed_history_aux hσ hy hs hb hc).2.1⟩

theorem fixedHistory_hasDerivAt (hσ : Measurable σ) (hy : Measurable y)
    (hs : ∀ᵐ s ∂μ, σ s ≤ t-1 ∧ |y s| ≤ B)
    (hb : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ b x) (hc : ContinuousAt (deriv b) t) :
    HasDerivAt (fun x => ∫ s, oldHeatKernel (y s-b x) (x-σ s) ∂μ)
      (∫ s, oldHeatKernelDt (y s-b t) (t-σ s) (deriv b t) ∂μ) t :=
  (fixed_history_aux hσ hy hs hb hc).2.2

end
end AmericanPutConvexity.Geometry
