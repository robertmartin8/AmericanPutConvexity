import AmericanPutConvexity.Hyper.Branch
import AmericanPutConvexity.Hyper.PositiveSheet
import AmericanPutConvexity.Hyper.EdgeLower
import AmericanPutConvexity.Geometry.GapLower
import AmericanPutConvexity.Geometry.HistorySplit

/-! # The link between maturity curvature and the first singularity

The same positive heat moment that determines the curvature correction
forces a nonremovable singularity. Only after adding the master identity
do we identify a regular square-root coordinate with nonzero derivative.
-/

namespace AmericanPutConvexity.Hyper
open Geometry Stopping Filter MeasureTheory
open scoped Topology
noncomputable section

variable {k h c T : ℝ}

/-- A function in the square-root coordinate agreeing with the actual
integral along the positive ray, with a common value only required near 0. -/
def MatchesRay (k h : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ᶠ w : ℝ in 𝓝[>] 0, F w =
    rateTransform 0 (logGap k h) ((speed k h : ℂ)^2 - (w : ℂ)^2)

theorem ray_derivative (hk : 0 < k) (hh : 0 ≤ h)
    (hc : 0 < c) (hlo : ∀ t : ℝ, T ≤ t → 0 < t →
      c ≤ t * Real.sqrt t * Real.exp (speed k h ^ 2 * t) *
        (canonicalLogBoundary k h t - Real.log (floorPrice k h))) {F : ℂ → ℂ}
    (ha : AnalyticAt ℂ F 0) (hm : MatchesRay k h F) : deriv F 0 ≠ 0 := by
  have h2 : Tendsto (fun w : ℝ => 2*w) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hi : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hi.const_mul (2:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact mul_pos (by norm_num) (show 0 < w from hw)
  have ht : Tendsto (fun w : ℝ => 1 / w^2) (𝓝[>] 0) atTop := by
    simpa only [one_div,inv_pow,Function.comp_def] using
      (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hpos : 0 < Real.exp (-2) - Real.exp (-4) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
  apply edge_derivative_ne (mul_pos (div_pos hc (by norm_num : (0:ℝ) < 4)) hpos) ha
  unfold MatchesRay at hm
  filter_upwards [hm,h2.eventually hm,ht.eventually (eventually_ge_atTop T),
    self_mem_nhdsWithin] with w he he' ht' hw
  rw [he,he']
  exact edge_difference hk hh hc hlo hw ht'

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {J δ : ℝ → ℝ} {b₀ B D a : ℝ}

/-- Simultaneous conclusions under heat-history estimates. The rate transform
cannot agree near the threshold with a holomorphic function of the rate,
even when agreement is required only on the real approach from below. -/
theorem restoration_and_singularity (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hl : Real.log (floorPrice k h) ≤ b₀)
    (d : SplitHistory μ ν (canonicalLogBoundary k h) J δ b₀ B D a) :
    SecondOrderCurvature (canonicalLogBoundary k h) (canonicalStockBoundary k h)
      (k + ((k-h-1)/2)^2) ∧
    (¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ((speed k h : ℂ)^2) ∧
      MatchesRay k h (fun w => G ((speed k h : ℂ)^2 - w^2))) ∧
    (∀ source, MasterIdentity k h source → deriv (firstSheet k h source) 0 ≠ 0) := by
  have hm : Measurable (canonicalLogBoundary k h) :=
    (canonicalStockBoundary_antitone hk.le).measurable.log
  obtain ⟨A,hA,hj,hr⟩ := d.combine.correction hm hl (canonical_log_limit hk hh)
  obtain ⟨c,T,hc,hlo⟩ := canonical_gap_lower hk hh hs hA hj
  refine ⟨canonical_second_order hk hh hs hr,?_,?_⟩
  · rintro ⟨G,hG,hg⟩
    have hG' : AnalyticAt ℂ G ((speed k h : ℂ)^2 - (0:ℂ)^2) := by simpa using hG
    have ha : AnalyticAt ℂ (fun w => G ((speed k h : ℂ)^2 - w^2)) 0 :=
      hG'.comp (f := fun w : ℂ => (speed k h : ℂ)^2 - w^2)
        (analyticAt_const.sub (analyticAt_id.pow 2))
    exact no_analytic_descent (ray_derivative hk hh hc hlo ha hg)
      ⟨G,hG,EventuallyEq.rfl⟩
  · intro source hsrc
    apply ray_derivative hk hh hc hlo (firstSheet_analytic hk hh hsrc.entire)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (gt_mem_nhds (speed_pos hk h))] with w hw hv
    exact firstSheet_eq_real hk hh hsrc hw hv

end
end AmericanPutConvexity.Hyper
