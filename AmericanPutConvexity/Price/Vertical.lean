import AmericanPutConvexity.Price.Series

/-! # Vertical bounds for moving Cauchy series

The factor controlling the boundary on vertical lines is uniform on
unit disks, up to a fixed multiplicative constant. This lets us retain
the full integrable bound when continuing the solution in space.
-/

namespace AmericanPutConvexity.Price
open Hyper Hyper.Wall Set Metric Filter
open scoped Topology
noncomputable section

def weight (ρ : ℝ) (z : ℂ) := Real.exp (-ρ*z.re) * shape |z.im|

variable {ρ T M : ℝ} {z w : ℂ} {G : ℂ → ℂ}

theorem weight_pos (ρ : ℝ) (z : ℂ) : 0 < weight ρ z :=
  mul_pos (Real.exp_pos _) (shape_pos (abs_nonneg _))

theorem weight_le (hρ : 0 < ρ) (hz : 0 < z.re) : weight ρ z ≤ 1 := by
  apply mul_le_one₀ _ (shape_pos (abs_nonneg z.im)).le (shape_le (abs_nonneg _))
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.le)

theorem near_re (hw : w ∈ closedBall z 1) : z.re - 1 ≤ w.re := by
  have h : (z-w).re ≤ 1 := (Complex.re_le_norm (z-w)).trans (by
    rw [← dist_eq_norm,dist_comm]
    exact mem_closedBall.mp hw)
  rw [Complex.sub_re] at h
  linarith

theorem weight_near (hρ : 0 < ρ) (hw : w ∈ closedBall z 1) :
    weight ρ w ≤ (4 * Real.exp ρ) * weight ρ z := by
  have hd : |z.im| ≤ |w.im|+1 := by
    have hi : |(z-w).im| ≤ 1 := (Complex.abs_im_le_norm (z-w)).trans (by
      rw [← dist_eq_norm,dist_comm]
      exact mem_closedBall.mp hw)
    rw [Complex.sub_im] at hi
    linarith [abs_sub_abs_le_abs_sub z.im w.im]
  have hs : shape |w.im| ≤ 4 * shape |z.im| := by
    have hb : 1 + |z.im| ≤ 2 * (1 + |w.im|) := by linarith [abs_nonneg w.im]
    have h : Real.sqrt (1+|z.im|) ≤ 2 * Real.sqrt (1+|w.im|) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt (by positivity)]; linarith [abs_nonneg w.im]⟩
    unfold shape
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (amp_pos (by positivity)) (amp_pos (by positivity))]
    unfold amp
    exact (one_mul _).le.trans ((mul_le_mul hb h (by positivity) (by positivity)).trans_eq (by ring))
  have he : Real.exp (-ρ*w.re) ≤ Real.exp ρ * Real.exp (-ρ*z.re) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [near_re hw]
  exact (mul_le_mul he hs (shape_pos (abs_nonneg _)).le (by positivity)).trans_eq
    (by unfold weight; ring)

/-- Holomorphic with a prescribed rate and integrable vertical bound. -/
structure Control (ρ T M : ℝ) (G : ℂ → ℂ) : Prop where
  rate : 0 < ρ
  start : 0 < T
  size : 0 < M
  hol : ∀ z : ℂ, T < z.re → AnalyticAt ℂ G z
  bound : ∀ z : ℂ, T < z.re → ‖G z‖ ≤ M * weight ρ z

def Tame (ρ : ℝ) (G : ℂ → ℂ) := ∃ T M, Control ρ T M G

theorem right_nhds (hz : T < z.re) : ∀ᶠ w : ℂ in 𝓝 z, T < w.re :=
  Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)

theorem Control.uniform (hg : Control ρ T M G) (hz : T < z.re) : ‖G z‖ ≤ M :=
  (hg.bound _ hz).trans (mul_le_of_le_one_right hg.size.le (weight_le hg.rate (hg.start.trans hz)))

theorem Control.near (hg : Control ρ T M G) (hz : T+1 < z.re) (hw : w ∈ closedBall z 1) :
    ‖G w‖ ≤ M * (4 * Real.exp ρ) * weight ρ z := by
  rw [mul_assoc]
  exact (hg.bound _ (by linarith [near_re hw])).trans
    (mul_le_mul_of_nonneg_left (weight_near hg.rate hw) hg.size.le)

theorem Control.packet (hg : Control ρ T M G) {f : ℝ → ℂ}
    (hf : ∀ᶠ t : ℝ in atTop, f t = G t) :
    Packet.Rep T ρ f (lineDensity G (T+1)) := by
  apply HalfPlaneBound.packet_rep (g := fun y => M*shape |y|) _ hf
  refine ⟨fun z hz => (hg.hol z hz).differentiableAt,abs_shape_int.const_mul _,
    abs_shape_decay _,?_⟩
  intro u hu y
  unfold lineTrace
  apply (hg.bound _ (by simpa using hu)).trans_eq
  simp [weight]
  ring

theorem Tame.deriv (hg : Tame ρ G) : Tame ρ (deriv G) := by
  obtain ⟨T,M,h⟩ := hg
  have hm := h.size
  refine ⟨T+1,M*(4*Real.exp ρ),h.rate,by linarith [h.start],by positivity,
    fun z hz => (h.hol _ (by linarith)).deriv,?_⟩
  intro z hz
  have hd : DifferentiableOn ℂ G (closure (ball z 1)) :=
    fun w hw => (h.hol _ (by linarith [near_re (closure_ball_subset_closedBall hw)])).differentiableAt.differentiableWithinAt
  simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
    hd.diffContOnCl (fun _ hw => h.near hz (sphere_subset_closedBall hw))

theorem tame_wall {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ G, Tame (speed k h ^ 2) G ∧ ∀ᶠ t : ℝ in atTop, G t = logGap k h t := by
  obtain ⟨D,hd⟩ := market_exists hk hh
  obtain ⟨Q,hm⟩ := hd.model hk hh
  obtain ⟨M,δ,hM,hδ,h⟩ := Data.extension hm (show (0:ℝ) < 1 by norm_num)
  have hx : Tendsto (fun u : ℝ => Real.exp (-D.ρ*u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr D.ρpos))
  obtain ⟨T,hT,hth⟩ := ((eventually_ge_atTop (1:ℝ)).and (hx.eventually (gt_mem_nhds hδ))).exists
  have he : zone D.ρ T δ = {w : ℂ | 0 < w.re} := by
    ext w
    exact ⟨fun hw => hw.1,fun hw => ⟨hw,(mul_le_of_le_one_right (Real.exp_pos _).le
      (small_le _)).trans_lt hth⟩⟩
  obtain ⟨U,hu,hb,ht⟩ := h T hT
  rw [he] at hu hb ht
  have ht' : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨G,hg,hF⟩ := Data.half_plane_shape hm ht' hM hu hb (fun t h => ht t h)
  refine ⟨G,?_,?_⟩
  · rw [← hd.rate]
    refine ⟨T,M/D.ρ,D.ρpos,ht',div_pos hM D.ρpos,?_,?_⟩
    · intro z hz
      exact DifferentiableOn.analyticAt (s := {w : ℂ | T < w.re})
        (fun w hw => (hg.hol w hw).differentiableWithinAt) (right_nhds hz)
    · intro z hz
      have h := hg.bound z.re hz z.im
      rw [lineTrace,Complex.re_add_im] at h
      exact h.trans_eq (by unfold weight; ring)
  · filter_upwards [eventually_gt_atTop T] with t hu
    rw [hF t hu,hd.gap,realLogGap,Complex.ofReal_sub]
    rfl

end
end AmericanPutConvexity.Price
