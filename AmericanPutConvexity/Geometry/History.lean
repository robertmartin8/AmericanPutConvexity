import AmericanPutConvexity.Geometry.OldHistory
import AmericanPutConvexity.Geometry.Absorption
import AmericanPutConvexity.Geometry.SecondOrder

/-! # Eventual restoration from the heat history

The initial measure and the measure of absorbed heat carry a common
factor 1/√(4π). Only the contribution from the first half of the history
is needed to compute the limiting curvature correction. The remaining
terms are allowed to involve the unknown derivative at a recent time.
-/

namespace AmericanPutConvexity.Geometry
open Filter MeasureTheory Set Hyper Stopping
open scoped Topology
noncomputable section

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {b J E : ℝ → ℝ} {L b₀ B k h : ℝ}

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- A positive initial moment suffices when all absorption occurs at or
below the initial wall. -/
theorem moment_pos_of_initial (hcent : 0 < ∫ y, y - b₀ ∂μ)
    (hb : ∀ᵐ s ∂ν, b s ≤ b₀) :
    0 < (∫ y, y - b₀ ∂μ) - ∫ s, b s - b₀ ∂ν := by
  have hneg : (∫ s, b s - b₀ ∂ν) ≤ 0 :=
    integral_nonpos_of_ae (hb.mono fun _ h => sub_nonpos.mpr h)
  exact sub_pos.mpr (hneg.trans_lt hcent)

omit [IsFiniteMeasure μ] in
/-- Initial heat concentrated at the initial wall has zero moment.
Positive absorption mass strictly below that wall gives a strictly
positive net moment even then. -/
theorem moment_pos_of_absorption (hcent : 0 ≤ ∫ y, y - b₀ ∂μ)
    (hj : Integrable b ν) (hb : ∀ᵐ s ∂ν, b s ≤ b₀) (hstrict : ∃ᵐ s ∂ν, b s < b₀) :
    0 < (∫ y, y - b₀ ∂μ) - ∫ s, b s - b₀ ∂ν := by
  have hn : 0 ≤ᵐ[ν] (fun s => b₀ - b s) := hb.mono fun _ h => sub_nonneg.mpr h
  have hp : 0 < ∫ s, b₀ - b s ∂ν := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro he
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hn
      ((integrable_const b₀).sub hj)).mp he.symm
    exact hstrict (hzero.mono fun _ h hlt => (sub_pos.mpr hlt).ne' h)
  rw [show (fun s => b₀ - b s) = (fun s => -(b s - b₀)) by
    funext s; exact (neg_sub _ _).symm, integral_neg, neg_pos] at hp
  exact sub_pos.mpr (hp.trans_le hcent)

/-- Moving the reference level downwards cannot decrease the net
moment when the absorbed mass is at most the initial mass. -/
theorem gap_moment_pos (hl : L ≤ b₀) (hm : ν.real univ ≤ μ.real univ)
    (hi : Integrable (fun y : ℝ => y) μ) (hj : Integrable b ν)
    (hcent : 0 < (∫ y, y - b₀ ∂μ) - ∫ s, b s - b₀ ∂ν) :
    0 < (∫ y, y - L ∂μ) - ∫ s, b s - L ∂ν := by
  have h₁ : (∫ s, b s - L ∂ν) = (∫ s, b s - b₀ ∂ν) + ∫ _ : ℝ, b₀ - L ∂ν := by
    rw [integral_sub hj (integrable_const L), integral_sub hj (integrable_const b₀),
      integral_sub (integrable_const b₀) (integrable_const L)]
    ring
  have h₂ : (∫ _ : ℝ, b₀ - L ∂ν) ≤ ∫ _ : ℝ, b₀ - L ∂μ := by
    simp only [integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hl)
  have h₃ : (∫ y, y - L ∂μ) = (∫ y, y - b₀ ∂μ) + ∫ _ : ℝ, b₀ - L ∂μ := by
    rw [integral_sub hi (integrable_const L), integral_sub hi (integrable_const b₀),
      integral_sub (integrable_const b₀) (integrable_const L)]
    ring
  linarith only [hcent,h₁,h₂,h₃]

def past (μ ν : Measure ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  (∫ y in {_s : ℝ | (0:ℝ) ≤ t/2}, oldHeatKernel (y - b t) (t-0) ∂μ) -
    ∫ s in Iic (t/2), oldHeatKernel (b s - b t) (t-s) ∂ν

def pastDt (μ ν : Measure ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  (∫ y in {_s : ℝ | (0:ℝ) ≤ t/2}, oldHeatKernelDt (y - b t) (t-0) (deriv b t) ∂μ) -
    ∫ s in Iic (t/2), oldHeatKernelDt (b s - b t) (t-s) (deriv b t) ∂ν

/-- A sufficient set of history estimates. Both recent-time errors use
one envelope. The derivative error can depend on its own unknown local
maximum. This leaves room for the weakly singular heat kernel. -/
structure HistoryEstimates (μ ν : Measure ℝ) (b J E : ℝ → ℝ) (b₀ B : ℝ) : Prop where
  time : ∀ᵐ s ∂ν, 0 ≤ s
  mass : ν.real univ ≤ μ.real univ
  initial : ∀ᵐ y ∂μ, |y| ≤ B
  moment : 0 < (∫ y, y - b₀ ∂μ) - ∫ s, b s - b₀ ∂ν
  wall : ∀ᵐ s ∂ν, |b s| ≤ B
  below : ∀ᵐ s ∂ν, b s ≤ b₀
  speed : Tendsto (fun t => t * deriv b t) atTop (𝓝 0)
  smooth : ∀ᶠ t in atTop, ContinuousAt (deriv J) t
  small : Tendsto (fun t => t^2 * Real.sqrt t * E t) atTop (𝓝 0)
  flux : ∀ᶠ t in atTop, |J t - past μ ν b t| ≤ E t
  gradient : ∀ᶠ t in atTop, ∃ s ∈ Icc (t-1) t,
    |deriv J t - pastDt μ ν b t| ≤ E t * (1 + |deriv J s|)

/-- The limiting flux coefficient is the initial moment about the limiting wall
minus the moment removed by absorption. -/
theorem HistoryEstimates.precise (d : HistoryEstimates μ ν b J E b₀ B)
    (hm : Measurable b) (hl : L ≤ b₀) (hb : Tendsto b atTop (𝓝 L)) :
    let A := (∫ y, y - L ∂μ) - ∫ s, b s - L ∂ν
    0 < A ∧ Tendsto (fun t => t * Real.sqrt t * J t) atTop (𝓝 A) ∧
      Tendsto (fun t => t * (deriv J t / J t)) atTop (𝓝 (-(3/2:ℝ))) := by
  have hi : Integrable (fun y : ℝ => y) μ :=
    (integrable_const B).mono' measurable_id.aestronglyMeasurable (by
      simpa only [Real.norm_eq_abs] using d.initial)
  have hj : Integrable b ν :=
    (integrable_const B).mono' hm.aestronglyMeasurable (by
      simpa only [Real.norm_eq_abs] using d.wall)
  have hp := gap_moment_pos hl d.mass hi hj d.moment
  have hzero : ∀ᵐ _ : ℝ ∂μ, (0 : ℝ) ≤ 0 := Eventually.of_forall (fun _ => le_rfl)
  have hf := (oldHistory_limit measurable_const measurable_id hzero d.initial hb).sub
    (oldHistory_limit measurable_id hm d.time d.wall hb)
  have hD := (oldHistoryDt_limit measurable_const measurable_id hzero d.initial hb d.speed).sub
    (oldHistoryDt_limit measurable_id hm d.time d.wall hb d.speed)
  refine ⟨hp,?_⟩
  apply history_limits hp d.smooth _ _ d.small d.flux d.gradient
  · simp only [past,mul_sub]
    exact hf
  · simp only [pastDt,mul_sub]
    simp only [neg_div] at hD
    exact hD

theorem HistoryEstimates.correction (d : HistoryEstimates μ ν b J E b₀ B)
    (hm : Measurable b) (hl : L ≤ b₀) (hb : Tendsto b atTop (𝓝 L)) :
    ∃ A : ℝ, 0 < A ∧ Tendsto (fun t => t * Real.sqrt t * J t) atTop (𝓝 A) ∧
      Tendsto (fun t => t * (deriv J t / J t)) atTop (𝓝 (-(3/2:ℝ))) :=
  ⟨_, d.precise hm hl hb⟩

theorem canonical_second_order_of_history (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hl : Real.log (floorPrice k h) ≤ b₀)
    (d : HistoryEstimates μ ν (canonicalLogBoundary k h) J E b₀ B) :
    SecondOrderCurvature (canonicalLogBoundary k h) (canonicalStockBoundary k h)
      (k + ((k-h-1)/2)^2) := by
  have hm : Measurable (canonicalLogBoundary k h) :=
    (canonicalStockBoundary_antitone hk.le).measurable.log
  obtain ⟨_,_,_,hr⟩ := d.correction hm hl (canonical_log_limit hk hh)
  exact canonical_second_order hk hh hs hr

end
end AmericanPutConvexity.Geometry
