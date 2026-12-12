import AmericanPutConvexity.Geometry.LateCurvature
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The inverse-maturity correction to normalized curvature

The logarithmic derivative of the Stefan trace determines the correction
for both observables. Exponential discounting absorbs the moving boundary
terms even after multiplication by maturity. We need no separate limit on
the trace itself.
-/

namespace AmericanPutConvexity.Geometry

open Filter Hyper Stopping
open scoped Topology

/-- The first correction to the limiting curvature-to-speed ratio is
3/(2t) for both log and stock exercise boundaries. -/
structure SecondOrderCurvature (b B : ℝ → ℝ) (ρ : ℝ) : Prop extends LateCurvature b B ρ where
  speed_scaled_zero : Tendsto (fun t => t * deriv b t) atTop (𝓝 0)
  log_correction : Tendsto (fun t => t * (deriv (deriv b) t / (-deriv b t) - ρ))
    atTop (𝓝 (3/2))
  stock_correction : Tendsto (fun t => t * (deriv (deriv B) t / (-deriv B t) - ρ))
    atTop (𝓝 (3/2))

variable {k h L : ℝ} {b B J : ℝ → ℝ}

/-- The Stefan velocity decays faster than every inverse power.
Split the exponential into two halves, one each for the trace and the power. -/
theorem TailStefan.speed_rpow_zero (hs : TailStefan k h b J) (hk : 0 < k)
    (hb : Tendsto b atTop (𝓝 L)) (hf : 0 < k - h * Real.exp L)
    (hr : Tendsto (fun t => deriv J t / J t) atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun t => t ^ s * deriv b t) atTop (𝓝 0) := by
  let a := (k-h-1)/2
  let ρ := k + a^2
  have hc : 0 < ρ/2 := by unfold ρ; positivity
  have hJ := stefan_trace_decay hc hs.J_diff hs.J_pos hr
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s _ hc
  have hz := (((hb.const_mul (-a)).rexp.neg).div
    ((hb.rexp.const_mul h).const_sub k) hf.ne').mul (ht.mul hJ)
  rw [mul_zero, mul_zero] at hz
  apply hz.congr'
  filter_upwards [hs.law] with t he
  have hvel : deriv b t = -Real.exp (-a * b t - ρ*t) / (k - h * Real.exp (b t)) * J t := he
  rw [hvel, show -a * b t - ρ*t = -a * b t + (-(ρ/2)*t + -(ρ/2)*t) by ring,
    Real.exp_add, Real.exp_add]
  simp only [Pi.div_apply]
  ring

/-- A heat trace with logarithmic slope asymptotic to -3/(2t) gives
the same first curvature correction in both coordinates. -/
theorem TailStefan.second_order (hs : TailStefan k h b J) (hk : 0 < k)
    (hb : Tendsto b atTop (𝓝 L)) (hf : 0 < k - h * Real.exp L)
    (hB : ∀ᶠ t in atTop, B t = Real.exp (b t))
    (ht : Tendsto (fun t => t * (deriv J t / J t)) atTop (𝓝 (-(3/2:ℝ)))) :
    SecondOrderCurvature b B (k + ((k-h-1)/2)^2) := by
  have hr : Tendsto (fun t => deriv J t / J t) atTop (𝓝 0) := by
    apply (ht.div_atTop tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht' using
      mul_div_cancel_left₀ _ ht'.ne'
  have hz : Tendsto (fun t => t * deriv b t) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using hs.speed_rpow_zero hk hb hf hr 1
  have hden := (hb.rexp.const_mul h).const_sub k
  have hd := hs.ratio_formula (hden.eventually_const_lt hf)
  have hlog : Tendsto (fun t => t *
      (deriv (deriv b) t / (-deriv b t) - (k + ((k-h-1)/2)^2))) atTop (𝓝 (3/2)) := by
    have hc := ((hb.rexp.const_mul h).div hden hf.ne').const_sub ((k-h-1)/2)
    have hu := (hc.mul hz).sub ht
    rw [mul_zero, zero_sub, neg_neg] at hu
    apply hu.congr'
    filter_upwards [hd] with t he
    rw [he.2.2]
    simp only [Pi.div_apply]
    ring
  refine ⟨hs.late_curvature hk hb hf hB hr, hz, hlog, ?_⟩
  have hstock := stock_ratio_formula hB (hd.mono fun _ he => ⟨he.1, he.2.1⟩)
  have hu := hlog.sub hz
  rw [sub_zero] at hu
  apply hu.congr'
  filter_upwards [hstock] with t he
  rw [he.2]
  ring

/-- Canonical put application. The perpetual limit and the positive
limiting denominator are unconditional in the whole dividend range. -/
theorem canonical_second_order (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (ht : Tendsto (fun t => t * (deriv J t / J t)) atTop (𝓝 (-(3/2:ℝ)))) :
    SecondOrderCurvature (canonicalLogBoundary k h) (canonicalStockBoundary k h)
      (k + ((k-h-1)/2)^2) := by
  apply hs.second_order hk (canonical_log_limit hk hh) _ _ ht
  · unfold floorPrice
    rw [perpetual_forcing (beta_pos hk h) (beta_eq hk h) (Real.exp_log (floor_pos hk h))]
    exact beta_pos hk h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
    exact (Real.exp_log ((floor_pos hk h).trans_le (stock_floor hk hh ht'))).symm

end AmericanPutConvexity.Geometry
