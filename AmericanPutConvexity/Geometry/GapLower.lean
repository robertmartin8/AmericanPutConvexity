import AmericanPutConvexity.Geometry.LateCurvature
import AmericanPutConvexity.Hyper.StrictFloor
import Mathlib.Analysis.Calculus.LHopital

/-!
# The leading positive log-boundary gap

With a positive limiting scaled normal trace, the Stefan law fixes the
leading velocity. A one-unit mean value estimate transfers this to a
uniform lower bound on the gap to the perpetual exercise threshold.
-/

namespace AmericanPutConvexity.Geometry

open Set Filter Hyper Stopping
open scoped Topology

variable {k h A ρ : ℝ} {J : ℝ → ℝ}

/-- The Stefan factor at the perpetual wall. -/
noncomputable def perpetualStefanFactor (k h : ℝ) : ℝ :=
  Real.exp (-((k-h-1)/2) * Real.log (floorPrice k h)) / beta k h

theorem perpetualStefanFactor_pos (hk : 0 < k) (h : ℝ) :
    0 < perpetualStefanFactor k h :=
  div_pos (Real.exp_pos _) (beta_pos hk h)

/-- The scaled velocity has an exact limit, using no derivative estimate
on the wall trace. -/
theorem canonical_speed_scaled_limit (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hJ : Tendsto (fun t => t * Real.sqrt t * J t) atTop (𝓝 A)) :
    Tendsto (fun t => t * Real.sqrt t * Real.exp (speed k h ^ 2 * t) *
      (-deriv (canonicalLogBoundary k h) t)) atTop (𝓝 (perpetualStefanFactor k h * A)) := by
  have hb := canonical_log_limit hk hh
  have hf : k - h * Real.exp (Real.log (floorPrice k h)) = beta k h :=
    perpetual_forcing (beta_pos hk h) (beta_eq hk h) (Real.exp_log (floor_pos hk h))
  have hd := (hb.rexp.const_mul h).const_sub k
  rw [hf] at hd
  have hu := (((hb.const_mul (-((k-h-1)/2))).rexp).div hd (beta_pos hk h).ne').mul hJ
  apply hu.congr'
  filter_upwards [hs.law] with t ht
  rw [ht, speed_sq hk h, Real.exp_sub]
  simp only [Pi.div_apply]
  field_simp

private theorem scale_growth {x y : ℝ} (hρ : 0 < ρ) (hx : 1 ≤ x)
    (hy : y ∈ Ioo x (x+1)) :
    y * Real.sqrt y * Real.exp (ρ*y) ≤ 4 * Real.exp ρ * (x * Real.sqrt x * Real.exp (ρ*x)) := by
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans hy.1
  have hy2 : y ≤ 2*x := by linarith [hy.2]
  have hs : Real.sqrt y ≤ 2 * Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt hx'.le]
    exact ⟨by positivity, by linarith⟩
  have he : Real.exp (ρ*y) ≤ Real.exp (ρ*(x+1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2.le hρ.le)
  calc
    _ ≤ 2*x * (2 * Real.sqrt x) * Real.exp (ρ*(x+1)) :=
      mul_le_mul (mul_le_mul hy2 hs (by positivity) (by positivity)) he (by positivity) (by positivity)
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring

/-- Uniform lower bound for the scaled log gap from a one-unit
mean-value comparison with the velocity. -/
theorem canonical_gap_lower (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J) (hA : 0 < A)
    (hJ : Tendsto (fun t => t * Real.sqrt t * J t) atTop (𝓝 A)) :
    ∃ c T : ℝ, 0 < c ∧ ∀ t : ℝ, T ≤ t → 0 < t →
      c ≤ t * Real.sqrt t * Real.exp (speed k h ^ 2 * t) *
        (canonicalLogBoundary k h t - Real.log (floorPrice k h)) := by
  let ρ := speed k h ^ 2
  let C := perpetualStefanFactor k h * A
  let b := canonicalLogBoundary k h
  have hρ : 0 < ρ := pow_pos (speed_pos hk h) 2
  have hC : 0 < C := mul_pos (perpetualStefanFactor_pos hk h) hA
  let W := fun t => t * Real.sqrt t * Real.exp (ρ*t)
  have he : ∀ᶠ t in atTop, C/2 < W t * (-deriv b t) :=
    (canonical_speed_scaled_limit hk hh hs hJ).eventually_const_lt (half_lt_self hC)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and he)
  have hn (t : ℝ) (ht : T ≤ t) : 0 < -deriv b t := by
    have hp := (half_pos hC).trans (hT t ht).2
    have ht' : 0 < t := lt_of_lt_of_le zero_lt_one (hT t ht).1
    exact pos_of_mul_pos_right hp (by unfold W; positivity)
  have hd (t : ℝ) (ht : T ≤ t) : DifferentiableAt ℝ b t :=
    differentiableAt_of_deriv_ne_zero (neg_pos.mp (hn t ht)).ne
  refine ⟨C/2 / (4 * Real.exp ρ), T, by positivity, ?_⟩
  intro t ht ht'
  obtain ⟨y,hy,hy'⟩ := exists_deriv_eq_slope b (show t < t+1 by linarith)
    (fun u hu => (hd u (ht.trans hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (ht.trans hu.1.le)).differentiableWithinAt)
  rw [add_sub_cancel_left, div_one] at hy'
  have hTy := ht.trans hy.1.le
  have hgap : -deriv b y ≤ b t - Real.log (floorPrice k h) := by
    have hL : Real.log (floorPrice k h) < b (t+1) := log_floor_strict hk hh (by positivity)
    linarith
  apply (div_le_iff₀' (by positivity : 0 < 4 * Real.exp ρ)).mpr
  calc
    C/2 ≤ W y * (-deriv b y) := (hT y hTy).2.le
    _ ≤ (4 * Real.exp ρ * W t) * (b t - Real.log (floorPrice k h)) :=
      mul_le_mul (scale_growth hρ (hT t ht).1 hy) hgap (hn y hTy).le (by unfold W; positivity)
    _ = _ := mul_assoc _ _ _

private theorem inv_scale_deriv (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => (y * Real.sqrt y * Real.exp (ρ*y))⁻¹)
      (-(ρ + (3/2)/t) / (t * Real.sqrt t * Real.exp (ρ*t))) t := by
  have h := hasDerivAt_id' t
  have hd := ((h.fun_mul (h.sqrt ht.ne')).fun_mul (h.const_mul ρ).exp).inv
    (show t * Real.sqrt t * Real.exp (ρ*t) ≠ 0 by positivity)
  convert hd using 1 <;> try rfl
  have hs := Real.sqrt_pos.mpr ht
  field_simp
  nlinarith [Real.sq_sqrt ht.le]

/-- In fact the scaled gap converges to the scaled speed constant divided
by the decay rate. This uses l'Hôpital on the gap and the inverse scale. -/
theorem canonical_gap_scaled_limit (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J) (hA : 0 < A)
    (hJ : Tendsto (fun t => t * Real.sqrt t * J t) atTop (𝓝 A)) :
    Tendsto (fun t => t * Real.sqrt t * Real.exp (speed k h ^ 2 * t) *
      (canonicalLogBoundary k h t - Real.log (floorPrice k h))) atTop
      (𝓝 (perpetualStefanFactor k h * A / speed k h ^ 2)) := by
  let ρ := speed k h ^ 2
  let b := canonicalLogBoundary k h
  let W := fun t => t * Real.sqrt t * Real.exp (ρ*t)
  let F := fun t => b t - Real.log (floorPrice k h)
  let g := fun t : ℝ => ρ + (3/2)/t
  have hρ : 0 < ρ := pow_pos (speed_pos hk h) 2
  have hvel := canonical_speed_scaled_limit hk hh hs hJ
  have hdf : ∀ᶠ t in atTop, HasDerivAt F (deriv b t) t := by
    filter_upwards [hvel.eventually_const_lt (mul_pos (perpetualStefanFactor_pos hk h) hA),
      eventually_gt_atTop (0 : ℝ)] with t hp ht
    have hn : 0 < -deriv b t := pos_of_mul_pos_right hp (by positivity)
    exact (differentiableAt_of_deriv_ne_zero (neg_pos.mp hn).ne).hasDerivAt.sub_const _
  have hds : ∀ᶠ t in atTop, HasDerivAt (fun y => (W y)⁻¹) (-g t / W t) t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using inv_scale_deriv ρ ht
  have hne : ∀ᶠ t in atTop, -g t / W t ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_ne_zero (neg_ne_zero.mpr (by unfold g; positivity)) (by unfold W; positivity)
  have hfl : Tendsto F atTop (𝓝 0) := by
    simpa only [sub_self] using (canonical_log_limit hk hh).sub_const (Real.log (floorPrice k h))
  have hwl : Tendsto W atTop atTop :=
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_sqrt_atTop).atTop_mul_atTop₀
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hρ))
  have hg : Tendsto g atTop (𝓝 ρ) := by
    have hz : Tendsto (fun t : ℝ => (3/2)/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using hz.const_add ρ
  have hratio : Tendsto (fun t => deriv b t / (-g t / W t)) atTop
      (𝓝 (perpetualStefanFactor k h * A / ρ)) := by
    apply (hvel.div hg hρ.ne').congr'
    filter_upwards with t
    change W t * (-deriv b t) / g t = _
    rw [div_div_eq_mul_div, div_neg, mul_neg, neg_div, mul_comm]
  have lim := HasDerivAt.lhopital_zero_atTop hdf hds hne hfl hwl.inv_tendsto_atTop hratio
  apply lim.congr'
  filter_upwards with t
  change F t / (W t)⁻¹ = W t * F t
  rw [div_inv_eq_mul, mul_comm]

end AmericanPutConvexity.Geometry
