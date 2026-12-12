import AmericanPutConvexity.Hyper.Put
import Mathlib.Analysis.Convex.Deriv

/-!
# Late-maturity curvature from the one-sided heat trace

In the coordinates of INFLECTIONS §2, J is the normal derivative of the
conjugated heat solution at the moving wall. The Stefan law and a vanishing
logarithmic derivative of J suffice. No rate for the approach of b to its
limit and no boundedness condition on J or b' are required here.
-/

namespace AmericanPutConvexity.Geometry

open Set Filter Hyper Stopping
open scoped Topology

/-- The positive Stefan trace on a tail, in normalized remaining time. -/
structure TailStefan (k h : ℝ) (b J : ℝ → ℝ) : Prop where
  J_diff : ∀ᶠ t in atTop, DifferentiableAt ℝ J t
  J_pos : ∀ᶠ t in atTop, 0 < J t
  law : ∀ᶠ t in atTop, deriv b t =
    -Real.exp (-((k-h-1)/2) * b t - (k + ((k-h-1)/2)^2) * t) /
      (k - h * Real.exp (b t)) * J t

/-- Both logarithmic and stock curvature have the same asymptotic ratio
to the respective negative first derivatives. -/
structure LateCurvature (b B : ℝ → ℝ) (ρ : ℝ) : Prop where
  speed_zero : Tendsto (deriv b) atTop (𝓝 0)
  log_ratio : Tendsto (fun t => deriv (deriv b) t / (-deriv b t)) atTop (𝓝 ρ)
  stock_ratio : Tendsto (fun t => deriv (deriv B) t / (-deriv B t)) atTop (𝓝 ρ)
  log_pos : ∀ᶠ t in atTop, 0 < deriv (deriv b) t
  stock_pos : ∀ᶠ t in atTop, 0 < deriv (deriv B) t
  strict : ∃ T : ℝ, 0 < T ∧ StrictConvexOn ℝ (Ici T) b ∧ StrictConvexOn ℝ (Ici T) B

variable {k h ρ L : ℝ} {b B J : ℝ → ℝ}

/-- A positive function with vanishing logarithmic derivative grows more
slowly than every positive exponential. -/
theorem stefan_trace_decay (hρ : 0 < ρ)
    (hd : ∀ᶠ t in atTop, DifferentiableAt ℝ J t)
    (hp : ∀ᶠ t in atTop, 0 < J t)
    (hr : Tendsto (fun t => deriv J t / J t) atTop (𝓝 0)) :
    Tendsto (fun t => Real.exp (-ρ * t) * J t) atTop (𝓝 0) := by
  let c := ρ / 2
  have hc : 0 < c := half_pos hρ
  let F := fun t => Real.exp (-c * t) * J t
  have hF : ∀ᶠ t in atTop, DifferentiableAt ℝ F t ∧ deriv F t ≤ 0 := by
    filter_upwards [hd, hp, hr.eventually_lt_const hc] with t hdt hpt hrt
    have hf := ((hasDerivAt_id' t).const_mul (-c)).exp.fun_mul hdt.hasDerivAt
    refine ⟨hf.differentiableAt, ?_⟩
    change deriv (fun t => Real.exp (-c * t) * J t) t ≤ 0
    rw [hf.deriv]
    have hs := (div_lt_iff₀ hpt).mp hrt
    nlinarith [mul_neg_of_pos_of_neg (Real.exp_pos (-c * t)) (sub_neg.mpr hs)]
  obtain ⟨T,hT⟩ := eventually_atTop.mp hF
  have ha : AntitoneOn F (Ici T) := antitoneOn_of_deriv_nonpos (convex_Ici T)
    (fun t ht => (hT t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hT t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hT t (interior_subset ht)).2)
  have he : Tendsto (fun t => Real.exp (-c * t) * F T) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply, id_eq] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).mul_const (F T)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [hp] with t ht using (mul_pos (Real.exp_pos _) ht).le
  · filter_upwards [eventually_ge_atTop T] with t ht
    calc
      Real.exp (-ρ * t) * J t = Real.exp (-c * t) * F t := by
        unfold F
        rw [← mul_assoc, ← Real.exp_add, show -c * t + -c * t = -ρ * t by unfold c; ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ha self_mem_Ici ht ht) (Real.exp_pos _).le

private theorem late_nhds {P : ℝ → Prop} (hP : ∀ᶠ t in atTop, P t) :
    ∀ᶠ t in atTop, ∀ᶠ s in 𝓝 t, P s := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hP
  filter_upwards [eventually_gt_atTop T] with t ht
  filter_upwards [Ici_mem_nhds ht] with s hs using hT s hs

namespace TailStefan

theorem speed_zero (hs : TailStefan k h b J) (hk : 0 < k)
    (hb : Tendsto b atTop (𝓝 L)) (hf : 0 < k - h * Real.exp L)
    (hr : Tendsto (fun t => deriv J t / J t) atTop (𝓝 0)) :
    Tendsto (deriv b) atTop (𝓝 0) := by
  have hρ : 0 < k + ((k-h-1)/2)^2 := by positivity
  have hd := stefan_trace_decay hρ hs.J_diff hs.J_pos hr
  have hz := (((hb.const_mul (-((k-h-1)/2))).rexp.neg).div
    ((hb.rexp.const_mul h).const_sub k) hf.ne').mul hd
  rw [mul_zero] at hz
  apply hz.congr'
  filter_upwards [hs.law] with t ht
  rw [ht, sub_eq_add_neg _ ((k + ((k-h-1)/2)^2) * t), Real.exp_add]
  simp only [neg_mul, Pi.div_apply]
  ring

/-- Exact differentiated Stefan law. With a = (k-h-1)/2, the correction
to ρ is (a - h exp(b)/(k-h exp(b))) b' - J'/J. -/
theorem ratio_formula (hs : TailStefan k h b J)
    (hf : ∀ᶠ t in atTop, 0 < k - h * Real.exp (b t)) :
    ∀ᶠ t in atTop, deriv b t < 0 ∧ DifferentiableAt ℝ (deriv b) t ∧
      deriv (deriv b) t / (-deriv b t) =
        (k + ((k-h-1)/2)^2) +
          ((k-h-1)/2 - h * Real.exp (b t) / (k - h * Real.exp (b t))) * deriv b t -
          deriv J t / J t := by
  filter_upwards [late_nhds hs.law, hs.J_pos, hs.J_diff, hf] with t he hp hd ht
  have ht' : deriv b t < 0 := by
    rw [he.self_of_nhds]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) ht) hp
  have db := (differentiableAt_of_deriv_ne_zero ht'.ne).hasDerivAt
  let a := (k-h-1)/2
  let r := k + a^2
  have hnum := ((db.const_mul (-a)).sub ((hasDerivAt_id' t).const_mul r)).exp.neg
  have hden := (db.exp.const_mul h).const_sub k
  have hdd := ((hnum.div hden ht.ne').mul hd.hasDerivAt).congr_of_eventuallyEq
    (f₁ := deriv b) he
  refine ⟨ht', hdd.differentiableAt, ?_⟩
  have heq : deriv b t = -Real.exp (-a * b t - r * t) / (k - h * Real.exp (b t)) * J t :=
    he.self_of_nhds
  rw [hdd.deriv]
  simp only [Pi.div_apply, Pi.neg_apply, Pi.sub_apply, mul_one]
  conv_lhs =>
    rhs
    rw [heq]
  change _ = r + (a - h * Real.exp (b t) / (k - h * Real.exp (b t))) * deriv b t - deriv J t / J t
  field_simp
  ring

/-- At any finite limit with positive limiting forcing the speed correction
in the differentiated Stefan law goes to zero. -/
theorem log_ratio (hs : TailStefan k h b J) (hk : 0 < k)
    (hb : Tendsto b atTop (𝓝 L)) (hf : 0 < k - h * Real.exp L)
    (hr : Tendsto (fun t => deriv J t / J t) atTop (𝓝 0)) :
    Tendsto (fun t => deriv (deriv b) t / (-deriv b t)) atTop
      (𝓝 (k + ((k-h-1)/2)^2)) := by
  have hden := (hb.rexp.const_mul h).const_sub k
  have hc := ((hb.rexp.const_mul h).div hden hf.ne').const_sub ((k-h-1)/2)
  have hl := ((hc.mul (hs.speed_zero hk hb hf hr)).const_add (k + ((k-h-1)/2)^2)).sub hr
  rw [mul_zero, add_zero, sub_zero] at hl
  apply hl.congr'
  filter_upwards [hs.ratio_formula (hden.eventually_const_lt hf)] with t ht
  exact ht.2.2.symm

end TailStefan

/-- Transferring from the logarithm to the stock level subtracts b' from
the normalized curvature. -/
theorem stock_ratio_formula
    (hB : ∀ᶠ t in atTop, B t = Real.exp (b t))
    (hd : ∀ᶠ t in atTop, deriv b t < 0 ∧ DifferentiableAt ℝ (deriv b) t) :
    ∀ᶠ t in atTop, deriv B t < 0 ∧
      deriv (deriv B) t / (-deriv B t) =
        deriv (deriv b) t / (-deriv b t) - deriv b t := by
  have hb' : ∀ᶠ t in atTop, deriv B t = Real.exp (b t) * deriv b t := by
    filter_upwards [late_nhds hB, hd] with t ht hdt
    have db := (differentiableAt_of_deriv_ne_zero hdt.1.ne).hasDerivAt
    exact (db.exp.congr_of_eventuallyEq (f₁ := B) ht).deriv
  filter_upwards [late_nhds hb', hd] with t ht hdt
  have hbt := hdt.1
  have db := (differentiableAt_of_deriv_ne_zero hbt.ne).hasDerivAt
  have hdd := (db.exp.fun_mul hdt.2.hasDerivAt).congr_of_eventuallyEq (f₁ := deriv B) ht
  rw [hdd.deriv, ht.self_of_nhds]
  refine ⟨mul_neg_of_pos_of_neg (Real.exp_pos _) hbt, ?_⟩
  field_simp
  ring

private theorem ratio_positive_tail {f : ℝ → ℝ} (hρ : 0 < ρ)
    (hn : ∀ᶠ t in atTop, deriv f t < 0)
    (hr : Tendsto (fun t => deriv (deriv f) t / (-deriv f t)) atTop (𝓝 ρ)) :
    ∀ᶠ t in atTop, 0 < deriv (deriv f) t := by
  filter_upwards [hn, hr.eventually_const_lt hρ] with t hnt hrt
  simpa only [zero_mul] using (lt_div_iff₀ (neg_pos.mpr hnt)).mp hrt

private theorem strict_on_tail {f : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t, T ≤ t → deriv f t < 0 ∧ 0 < deriv (deriv f) t) :
    StrictConvexOn ℝ (Ici T) f :=
  strictConvexOn_of_deriv2_pos' (convex_Ici T)
    (fun t ht => (differentiableAt_of_deriv_ne_zero (hd t ht).1.ne).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht).2)

/-- A local-in-time criterion for both notions of eventual strict convexity. -/
theorem TailStefan.late_curvature (hs : TailStefan k h b J) (hk : 0 < k)
    (hb : Tendsto b atTop (𝓝 L)) (hf : 0 < k - h * Real.exp L)
    (hB : ∀ᶠ t in atTop, B t = Real.exp (b t))
    (hr : Tendsto (fun t => deriv J t / J t) atTop (𝓝 0)) :
    LateCurvature b B (k + ((k-h-1)/2)^2) := by
  have hρ : 0 < k + ((k-h-1)/2)^2 := by positivity
  have hz := hs.speed_zero hk hb hf hr
  have hl := hs.log_ratio hk hb hf hr
  have hf' := ((hb.rexp.const_mul h).const_sub k).eventually_const_lt hf
  have hd := hs.ratio_formula hf'
  have hD := stock_ratio_formula hB (hd.mono fun _ ht => ⟨ht.1, ht.2.1⟩)
  have hS : Tendsto (fun t => deriv (deriv B) t / (-deriv B t)) atTop
      (𝓝 (k + ((k-h-1)/2)^2)) := by
    have hu := hl.sub hz
    rw [sub_zero] at hu
    exact hu.congr' (hD.mono fun _ ht => ht.2.symm)
  have hn := hd.mono fun _ ht => ht.1
  have hN := hD.mono fun _ ht => ht.1
  have hp := ratio_positive_tail hρ hn hl
  have hP := ratio_positive_tail hρ hN hS
  refine ⟨hz, hl, hS, hp, hP, ?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
    ((hn.and hp).and (hN.and hP)))
  exact ⟨T, (hT T le_rfl).1, strict_on_tail (fun t ht => (hT t ht).2.1),
    strict_on_tail (fun t ht => (hT t ht).2.2)⟩

/-- Application to the actual canonical American put, including h > k.
The perpetual limit and positivity of limiting forcing are proved for this
price. The positive Stefan trace and its logarithmic derivative are inputs. -/
theorem canonical_late_curvature (hk : 0 < k) (hh : 0 ≤ h)
    (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hr : Tendsto (fun t => deriv J t / J t) atTop (𝓝 0)) :
    LateCurvature (canonicalLogBoundary k h) (canonicalStockBoundary k h)
      (k + ((k-h-1)/2)^2) := by
  apply hs.late_curvature hk (canonical_log_limit hk hh) _ _ hr
  · unfold floorPrice
    rw [perpetual_forcing (beta_pos hk h) (beta_eq hk h) (Real.exp_log (floor_pos hk h))]
    exact beta_pos hk h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (Real.exp_log ((floor_pos hk h).trans_le (stock_floor hk hh ht))).symm


end AmericanPutConvexity.Geometry
