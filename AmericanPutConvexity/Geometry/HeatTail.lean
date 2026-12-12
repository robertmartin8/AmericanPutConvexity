import AmericanPutConvexity.Geometry.NormalDerivative
import AmericanPutConvexity.Geometry.FiniteMass
import AmericanPutConvexity.Geometry.StefanBounds
import AmericanPutConvexity.Geometry.Middle
import AmericanPutConvexity.Geometry.FluxCap
import AmericanPutConvexity.Geometry.GapLower

/-! # Permanent restoration directly from the boundary heat identities

No derivative of the integral equation, asymptotic estimates, or bounds
on J or its derivative are required as inputs.
-/

namespace AmericanPutConvexity.Geometry
open Filter MeasureTheory Set Hyper Stopping
open scoped Topology
noncomputable section

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {J δ : ℝ → ℝ} {k h b₀ B D a : ℝ}

private theorem small_abs {f : ℝ → ℝ}
    (h : Tendsto (fun t => t^2*Real.sqrt t * f t) atTop (𝓝 0)) :
    Tendsto (fun t => t^2*Real.sqrt t * |f t|) atTop (𝓝 0) := by
  simpa only [abs_zero, abs_mul, abs_of_nonneg (sq_nonneg (_ : ℝ)),
    abs_of_nonneg (Real.sqrt_nonneg _)] using h.abs

theorem middleGradient_limit (ν : Measure ℝ) [IsFiniteMeasure ν] (hk : 0 < k) (hh : 0 ≤ h)
    (hD : ∀ᶠ t in atTop, |J t| ≤ D)
    (hv : Tendsto (fun t => t^2*Real.sqrt t * |deriv (canonicalLogBoundary k h) t|)
      atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun t => t^2*Real.sqrt t * middleGradient ν (canonicalLogBoundary k h) J a t)
      atTop (𝓝 0) := by
  have hbd : IsBoundedUnder (· ≤ ·) atTop ((fun x : ℝ => ‖x‖) ∘
      (fun t => a * J (t-1))) := by
    apply isBoundedUnder_of_eventually_le (a := |a| * D)
    filter_upwards [one_earlier hD] with t ht
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_mul] using
      mul_le_mul_of_nonneg_left ht (abs_nonneg a)
  have he := (middleEndpoint_limit hk hh).zero_mul_isBoundedUnder_le hbd
  have hs := (middleDt_limit ν hk hh hv).add he
  rw [zero_add] at hs
  exact hs.congr (fun _ => by unfold middleGradient; ring)

theorem HeatIdentities.split (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (d : HeatIdentities μ ν (canonicalLogBoundary k h) J b₀ B a) :
    ∃ δ D, SplitHistory μ ν (canonicalLogBoundary k h) J δ b₀ B D a := by
  let b := canonicalLogBoundary k h
  have hm : Measurable b := (canonicalStockBoundary_antitone hk.le).measurable.log
  have hmass := heat_mass_le hm (canonical_log_limit hk hh) d.finite d.balance
  obtain ⟨D,hd,hD⟩ := canonical_flux_cap hk hh hs d.initial d.scale d.normal
  obtain ⟨δ,hδ⟩ := canonical_stefan_bounds hk hh hs hD
  have hb : ∀ᶠ t in atTop, DifferentiableAt ℝ b t ∧ ContinuousAt (deriv b) t := by
    filter_upwards [hδ.local_bounds] with t ht
    have ht' := ht.2.2 t ⟨by linarith,le_rfl⟩
    exact ⟨ht'.1, ht'.2.1.continuousAt⟩
  have he := d.errors hm hb (recent_window d.smooth hd hδ.local_bounds)
  let E := fun t => δ t + |middleValue ν b t| + |middleGradient ν b J a t|
  have hE : Tendsto (fun t => t^2 * Real.sqrt t * E t) atTop (𝓝 0) := by
    have ht := (hδ.small.add (small_abs (middle_limit ν hk hh))).add
      (small_abs (middleGradient_limit ν hk hh hD hδ.speed_small a))
    simpa only [zero_add,E,middleValue,b,mul_add] using ht
  have hle (t) : δ t ≤ E t := by
    unfold E
    linarith [abs_nonneg (middleValue ν b t),abs_nonneg (middleGradient ν b J a t)]
  refine ⟨E,D,d.time,hmass,d.initial,d.moment,d.wall,d.below,hδ.speed,d.smooth,hE,hd,?_,?_,?_⟩
  · have hz : Tendsto E atTop (𝓝 0) := by
      apply squeeze_zero' _ _ hE
      · filter_upwards [hδ.local_bounds] with t ht using ht.1.le.trans (hle t)
      · filter_upwards [hδ.local_bounds,eventually_ge_atTop (1:ℝ)] with t ht ht'
        have hw : 1 ≤ t^2 * Real.sqrt t := one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ ht') (Real.one_le_sqrt.mpr ht')
        exact le_mul_of_one_le_left (ht.1.le.trans (hle t)) hw
    filter_upwards [hδ.local_bounds,hz.eventually_lt_const zero_lt_one] with t ht ht'
    refine ⟨ht.1.trans_le (hle t),ht'.le,?_⟩
    intro s hs'
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht.2.2 s hs'
    exact ⟨h₁,h₂,h₃,h₄,h₅.trans (hle t),h₆.trans
      (mul_le_mul_of_nonneg_right (hle t) (by positivity))⟩
  · filter_upwards [he,hδ.local_bounds] with t ht hh'
    rw [ht.1,abs_neg]
    unfold E b
    linarith only [hh'.1,abs_nonneg (middleGradient ν (canonicalLogBoundary k h) J a t)]
  · filter_upwards [he,hδ.local_bounds] with t ht hh'
    rw [ht.2,abs_neg]
    unfold E b
    linarith only [hh'.1,abs_nonneg (middleValue ν (canonicalLogBoundary k h) t)]

def fluxMoment (μ ν : Measure ℝ) (k h : ℝ) : ℝ :=
  (∫ y, y - Real.log (floorPrice k h) ∂μ) -
    ∫ s, canonicalLogBoundary k h s - Real.log (floorPrice k h) ∂ν

def gapAmplitude (μ ν : Measure ℝ) (k h : ℝ) : ℝ :=
  perpetualStefanFactor k h * fluxMoment μ ν k h / speed k h ^ 2

omit [IsFiniteMeasure ν] in
theorem canonical_heat_tail (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hl : Real.log (floorPrice k h) ≤ b₀)
    (d : HeatIdentities μ ν (canonicalLogBoundary k h) J b₀ B a) :
    SecondOrderCurvature (canonicalLogBoundary k h) (canonicalStockBoundary k h)
      (k + ((k-h-1)/2)^2) ∧
    0 < fluxMoment μ ν k h ∧
    Tendsto (fun t => t * Real.sqrt t * J t) atTop (𝓝 (fluxMoment μ ν k h)) ∧
    0 < gapAmplitude μ ν k h ∧
      Tendsto (fun t => t * Real.sqrt t * Real.exp (speed k h ^ 2 * t) *
        (canonicalLogBoundary k h t - Real.log (floorPrice k h))) atTop
        (𝓝 (gapAmplitude μ ν k h)) := by
  have hm : Measurable (canonicalLogBoundary k h) :=
    (canonicalStockBoundary_antitone hk.le).measurable.log
  haveI := heat_mass_finite hm (canonical_log_limit hk hh) d.finite d.balance
  obtain ⟨_,_,hsplit⟩ := d.split hk hh hs
  obtain ⟨hA,hJ,hr⟩ := hsplit.combine.precise hm hl (canonical_log_limit hk hh)
  exact ⟨canonical_second_order hk hh hs hr,hA,hJ,
    div_pos (mul_pos (perpetualStefanFactor_pos hk h) hA) (pow_pos (speed_pos hk h) 2),
    canonical_gap_scaled_limit hk hh hs hA hJ⟩

end
end AmericanPutConvexity.Geometry
