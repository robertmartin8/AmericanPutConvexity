import AmericanPutConvexity.Geometry.History
import AmericanPutConvexity.Geometry.Recent

/-! # Closing the recent-time feedback loop

The heat formula is split at fixed elapsed time 1. Its recent term is
integrated in elapsed time, so its derivative has only the integrable
square-root singularity. We allow the differentiated Stefan bound to
involve J' itself. Compactness locates its largest recent value.
-/

namespace AmericanPutConvexity.Geometry
open Filter MeasureTheory Set Hyper Stopping
open scoped Topology

variable {μ ν : Measure ℝ}
variable {b J δ : ℝ → ℝ} {L b₀ B D k h : ℝ}

/-- The normal kernel is normalized by a constant a = 1/√(4π).
The residual here covers the middle interval and the moving endpoint
term at elapsed time 1 in the differentiated identity. -/
structure SplitHistory (μ ν : Measure ℝ) (b J δ : ℝ → ℝ) (b₀ B D a : ℝ) : Prop where
  time : ∀ᵐ s ∂ν, 0 ≤ s
  mass : ν.real univ ≤ μ.real univ
  initial : ∀ᵐ y ∂μ, |y| ≤ B
  moment : 0 < (∫ y, y - b₀ ∂μ) - ∫ s, b s - b₀ ∂ν
  wall : ∀ᵐ s ∂ν, |b s| ≤ B
  below : ∀ᵐ s ∂ν, b s ≤ b₀
  speed : Tendsto (fun t => t * deriv b t) atTop (𝓝 0)
  smooth : ∀ᶠ t in atTop, ContinuousAt (deriv J) t
  small : Tendsto (fun t => t^2 * Real.sqrt t * δ t) atTop (𝓝 0)
  bound : 0 ≤ D
  local_bounds : ∀ᶠ t in atTop, 0 < δ t ∧ δ t ≤ 1 ∧
    ∀ s ∈ Icc (t-1) t, DifferentiableAt ℝ b s ∧ DifferentiableAt ℝ (deriv b) s ∧
      DifferentiableAt ℝ J s ∧ |J s| ≤ D ∧ |deriv b s| ≤ δ t ∧
      |deriv (deriv b) s| ≤ δ t * (1+|deriv J s|)
  value : ∀ᶠ t in atTop, |J t - past μ ν b t +
    a * (∫ u in Ioo (0:ℝ) 1, recent b J u t)| ≤ δ t
  gradient : ∀ᶠ t in atTop, |deriv J t - pastDt μ ν b t +
    a * (∫ u in Ioo (0:ℝ) 1, deriv (recent b J u) t)| ≤ δ t

variable {a : ℝ}

theorem SplitHistory.controls (d : SplitHistory μ ν b J δ b₀ B D a) :
    ∀ᶠ t in atTop, ∃ s ∈ Icc (t-1) t, RecentBounds b J t D |deriv J s| (δ t) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp d.smooth
  filter_upwards [d.local_bounds,eventually_ge_atTop (T+1)] with t h ht
  have hc : ContinuousOn (fun y => |deriv J y|) (Icc (t-1) t) :=
    continuousOn_of_forall_continuousAt fun y hy =>
      (hT y (by linarith [hy.1])).abs
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show t-1 ≤ t by linarith)) hc
  obtain ⟨hp,hle,hb⟩ := h
  refine ⟨s,hs,d.bound,abs_nonneg _,hp,hle,fun y hy => (hb y hy).1,
    fun y hy => (hb y hy).2.1,fun y hy => (hb y hy).2.2.1,
    fun y hy => (hb y hy).2.2.2.1,fun _ hy => hmax hy,fun y hy => (hb y hy).2.2.2.2.1,?_⟩
  intro y hy
  exact (hb y hy).2.2.2.2.2.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (hmax hy) _) hp.le)

private theorem residual {x z e a y : ℝ} (hx : |x+a*z| ≤ e) (hz : |z| ≤ y) :
    |x| ≤ e + |a| * y := by
  calc
    _ = |(x+a*z) - a*z| := by rw [add_sub_cancel_right]
    _ ≤ |x+a*z| + |a*z| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; exact add_le_add hx (mul_le_mul_of_nonneg_left hz (abs_nonneg _))

theorem SplitHistory.combine (d : SplitHistory μ ν b J δ b₀ B D a) :
    HistoryEstimates μ ν b J (fun t => (1+2*|a| * (1+D))*δ t) b₀ B := by
  refine ⟨d.time,d.mass,d.initial,d.moment,d.wall,d.below,d.speed,d.smooth,?_,?_,?_⟩
  · have ht := d.small.const_mul (1+2*|a| * (1+D))
    rw [mul_zero] at ht
    exact ht.congr (fun _ => by ring)
  · filter_upwards [d.controls,d.value] with t ht he
    obtain ⟨s,_,hs⟩ := ht
    have h := residual he (abs_integral_recent_le hs)
    linarith only [h,mul_nonneg (abs_nonneg a) hs.δ_pos.le]
  · filter_upwards [d.controls,d.gradient] with t ht he
    obtain ⟨s,hst,hs⟩ := ht
    refine ⟨s,hst,?_⟩
    have h := residual he (abs_integral_recent_deriv_le hs)
    linarith only [h,mul_nonneg hs.δ_pos.le (abs_nonneg (deriv J s))]

theorem canonical_second_order_of_split [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hl : Real.log (floorPrice k h) ≤ b₀)
    (d : SplitHistory μ ν (canonicalLogBoundary k h) J δ b₀ B D a) :
    SecondOrderCurvature (canonicalLogBoundary k h) (canonicalStockBoundary k h)
      (k + ((k-h-1)/2)^2) :=
  canonical_second_order_of_history hk hh hs hl d.combine

end AmericanPutConvexity.Geometry
