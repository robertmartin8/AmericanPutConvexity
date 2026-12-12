import AmericanPutConvexity.Geometry.LateCurvature
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform control of the recent Stefan history

For a bounded heat trace J, the Stefan law controls b' and the part of b''
independent of J'. The coefficient of J' is itself exponentially small.
The bounds hold simultaneously throughout each moving unit interval, with
any exponential rate strictly below the limiting rate.
-/

namespace AmericanPutConvexity.Geometry

open Set Filter Hyper Stopping
open scoped Topology

/-- The pointwise bounds and decay used in the split heat history. -/
structure StefanBounds (b J δ : ℝ → ℝ) (D : ℝ) : Prop where
  speed : Tendsto (fun t => t * deriv b t) atTop (𝓝 0)
  speed_small : Tendsto (fun t => t^2 * Real.sqrt t * |deriv b t|) atTop (𝓝 0)
  small : Tendsto (fun t => t^2 * Real.sqrt t * δ t) atTop (𝓝 0)
  bound : 0 ≤ D
  local_bounds : ∀ᶠ t in atTop, 0 < δ t ∧ δ t ≤ 1 ∧
    ∀ s ∈ Icc (t-1) t, DifferentiableAt ℝ b s ∧ DifferentiableAt ℝ (deriv b) s ∧
      DifferentiableAt ℝ J s ∧ |J s| ≤ D ∧ |deriv b s| ≤ δ t ∧
      |deriv (deriv b) s| ≤ δ t * (1+|deriv J s|)

variable {b J F : ℝ → ℝ} {k h L D σ : ℝ}

/-- The shift by 1 in the weight allows a bound at s to be used at
the right endpoint t of any unit window containing s. -/
private theorem window_bound (hσ : 0 < σ)
    (hf : Tendsto (fun s => Real.exp (σ*(s+1)) * F s) atTop (𝓝 0)) :
    ∀ᶠ s in atTop, ∀ t : ℝ, t-1 ≤ s → |F s| ≤ Real.exp (-σ*t) := by
  have hz := hf.abs
  rw [abs_zero] at hz
  filter_upwards [hz.eventually_lt_const zero_lt_one] with s hs
  intro t ht
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hs
  calc
    |F s| ≤ Real.exp (-(σ*(s+1))) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos _)]
      exact hs.le
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

private theorem window_decay (hσ : 0 < σ) :
    Tendsto (fun t => t^2 * Real.sqrt t * Real.exp (-σ*t)) atTop (𝓝 0) := by
  apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 + 1/2) σ hσ).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_add ht, Real.rpow_two, ← Real.sqrt_eq_rpow]

private theorem speed_decay (hσ : 0 < σ)
    (hv : ∀ᶠ s in atTop, |deriv b s| ≤ Real.exp (-σ*s)) :
    Tendsto (fun t => t * deriv b t) atTop (𝓝 0) ∧
    Tendsto (fun t => t^2 * Real.sqrt t * |deriv b t|) atTop (𝓝 0) := by
  constructor
  · apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have ht : Tendsto (fun t => t * Real.exp (-σ*t)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 σ hσ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hv, eventually_gt_atTop (0 : ℝ)] with s hs hp
    simp only [Function.comp_apply, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hs hp.le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (window_decay hσ)
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [hv] with s hs using mul_le_mul_of_nonneg_left hs (by positivity)

private theorem stefan_acceleration {c v w e j u : ℝ} (hv : v < 0) (hj : 0 < j)
    (hlaw : v = -e * j) (hr : w / (-v) = c - u / j) :
    |w| ≤ |c * (-v)| + |e| * |u| := by
  have he : w = c * (-v) - e * u := by
    rw [div_eq_iff (neg_pos.mpr hv).ne'] at hr
    rw [hr, sub_mul]
    congr 1
    rw [hlaw]
    field_simp
  rw [he, ← abs_mul]
  exact abs_sub _ _

/-- For every subcritical rate, the exponential weight times the Stefan
coefficient tends to zero even with a one-unit shift. -/
private theorem coefficient_decay (hb : Tendsto b atTop (𝓝 L))
    (hf : 0 < k - h * Real.exp L) (hr : σ < k + ((k-h-1)/2)^2) :
    Tendsto (fun t => Real.exp (σ*(t+1)) *
      (Real.exp (-((k-h-1)/2) * b t - (k + ((k-h-1)/2)^2) * t) /
      (k - h * Real.exp (b t)))) atTop (𝓝 0) := by
  let ρ := k + ((k-h-1)/2)^2
  have hz : Tendsto (fun t => Real.exp (-(ρ-σ)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (sub_pos.mpr hr)))
  have he := (((hb.const_mul (-((k-h-1)/2))).rexp.mul_const (Real.exp σ)).div
    ((hb.rexp.const_mul h).const_sub k) hf.ne').mul hz
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with t
  simp only [Pi.div_apply]
  rw [div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add, ← mul_div_assoc, ← Real.exp_add]
  unfold ρ
  ring_nf

/-- A bounded positive trace suffices for the recent history bounds.
The derivative of the trace is allowed to be unbounded. -/
theorem TailStefan.exp_bounds (hs : TailStefan k h b J)
    (hb : Tendsto b atTop (𝓝 L)) (hf : 0 < k - h * Real.exp L)
    (hD : ∀ᶠ t in atTop, |J t| ≤ D)
    (hσ : 0 < σ) (hr : σ < k + ((k-h-1)/2)^2) :
    StefanBounds b J (fun t => Real.exp (-σ*t)) D := by
  let a := (k-h-1)/2
  let ρ := k + a^2
  let E := fun t => Real.exp (-a * b t - ρ * t) / (k - h * Real.exp (b t))
  let C := fun t => ρ + (a - h * Real.exp (b t) / (k - h * Real.exp (b t))) * deriv b t
  let W := fun t => Real.exp (σ * (t+1))
  have he : Tendsto (fun t => W t * E t) atTop (𝓝 0) := coefficient_decay hb hf hr
  have hbounded : IsBoundedUnder (· ≤ ·) atTop (norm ∘ J) := by
    refine ⟨D, ?_⟩
    rw [eventually_map]
    simpa only [Function.comp_apply, Real.norm_eq_abs] using hD
  have hvel : ∀ᶠ t in atTop, deriv b t = -E t * J t := by
    filter_upwards [hs.law] with t ht
    unfold E a ρ
    rw [ht, neg_div]
  have hv : Tendsto (fun t => W t * deriv b t) atTop (𝓝 0) := by
    have hj := (he.zero_mul_isBoundedUnder_le hbounded).neg
    rw [neg_zero] at hj
    apply hj.congr'
    filter_upwards [hvel] with t ht
    rw [ht]
    ring
  have hwin := window_bound (F := deriv b) hσ hv
  have hspeed : ∀ᶠ t in atTop, |deriv b t| ≤ Real.exp (-σ*t) :=
    hwin.mono fun t ht => ht t (by linarith)
  have hd : Tendsto (deriv b) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have hz : Tendsto (fun t => Real.exp (-σ*t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hσ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun _ => abs_nonneg _) hspeed
  have hden := (hb.rexp.const_mul h).const_sub k
  have hc : Tendsto C atTop (𝓝 ρ) := by
    have hl := ((((hb.rexp.const_mul h).div hden hf.ne').const_sub a).mul hd).const_add ρ
    rw [mul_zero, add_zero] at hl
    exact hl
  have ha : Tendsto (fun t => W t * (C t * (-deriv b t))) atTop (𝓝 0) := by
    have ht := (hc.mul hv).neg
    rw [mul_zero, neg_zero] at ht
    exact ht.congr (fun t => by ring)
  have hacc := window_bound (F := fun t => C t * (-deriv b t)) hσ ha
  have hE := window_bound (F := E) hσ he
  have hrule := hs.ratio_formula (hden.eventually_const_lt hf)
  obtain ⟨hv₁,hv₂⟩ := speed_decay hσ hspeed
  obtain ⟨u,hu⟩ := hD.exists
  refine ⟨hv₁, hv₂, window_decay hσ, (abs_nonneg (J u)).trans hu, ?_⟩
  have hpoint : ∀ᶠ s in atTop, ∀ t : ℝ, t-1 ≤ s →
      DifferentiableAt ℝ b s ∧ DifferentiableAt ℝ (deriv b) s ∧
      DifferentiableAt ℝ J s ∧ |J s| ≤ D ∧ |deriv b s| ≤ Real.exp (-σ*t) ∧
      |deriv (deriv b) s| ≤ Real.exp (-σ*t) * (1+|deriv J s|) := by
    filter_upwards [hrule, hs.J_pos, hs.J_diff, hD, hvel, hwin, hacc, hE] with
      s hR hp hJ hDs hVs hWs hAs hEs
    intro t ht
    refine ⟨differentiableAt_of_deriv_ne_zero hR.1.ne, hR.2.1, hJ, hDs, hWs t ht, ?_⟩
    have hform : deriv (deriv b) s / (-deriv b s) = C s - deriv J s / J s := hR.2.2
    have hle := stefan_acceleration hR.1 hp hVs hform
    rw [mul_add, mul_one]
    exact hle.trans (add_le_add (hAs t ht)
      (mul_le_mul_of_nonneg_right (hEs t ht) (abs_nonneg _)))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hpoint
  filter_upwards [eventually_ge_atTop (T+1), eventually_gt_atTop (0 : ℝ)] with t ht hp
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith),
    fun s hs => hT s (by linarith [hs.1]) t hs.1⟩

/-- Application to the actual stopping boundary with any exponential rate
below speed². -/
theorem canonical_stefan_exp_bounds (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hD : ∀ᶠ t in atTop, |J t| ≤ D) (hσ : 0 < σ) (hr : σ < speed k h ^ 2) :
    StefanBounds (canonicalLogBoundary k h) J (fun t => Real.exp (-σ*t)) D := by
  rw [speed_sq hk h] at hr
  apply hs.exp_bounds (canonical_log_limit hk hh) _ hD hσ hr
  unfold floorPrice
  rw [perpetual_forcing (beta_pos hk h) (beta_eq hk h) (Real.exp_log (floor_pos hk h))]
  exact beta_pos hk h

theorem canonical_stefan_bounds (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hD : ∀ᶠ t in atTop, |J t| ≤ D) :
    ∃ δ : ℝ → ℝ, StefanBounds (canonicalLogBoundary k h) J δ D := by
  have hr := pow_pos (speed_pos hk h) 2
  exact ⟨_, canonical_stefan_exp_bounds hk hh hs hD (half_pos hr) (half_lt_self hr)⟩

end AmericanPutConvexity.Geometry
