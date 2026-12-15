import AmericanPutConvexity.Price.TailAlgebra

/-! # Uniform estimates on bounded sets of spatial arguments -/

namespace AmericanPutConvexity.Price
open Set Metric Filter
open scoped Topology
noncomputable section

/-- A family at complex spatial arguments, uniformly controlled on disks. -/
structure Profile (ρ : ℝ) (F : ℂ → ℂ → ℂ) : Prop where
  rate : 0 < ρ
  local_bound : ∀ R : ℝ, 0 < R → ∃ T M : ℝ, 0 < T ∧ 0 < M ∧ ∀ z : ℂ, T < z.re →
    Continuous (fun y => F y z) ∧
    (∀ Y : ℂ → ℂ, AnalyticAt ℂ Y z → AnalyticAt ℂ (fun u => F (Y u) u) z) ∧
    ∀ y : ℂ, ‖y‖ ≤ R → ‖F y z‖ ≤ M * weight ρ z

variable {ρ : ℝ} {G F H : ℂ → ℂ} {P : ℂ → ℂ → ℂ}

theorem Profile.fixed (hp : Profile ρ P) (d : ℂ) : Tame ρ (P d) := by
  obtain ⟨T,M,ht,hm,h⟩ := hp.local_bound (‖d‖+1) (by positivity)
  exact ⟨T,M,hp.rate,ht,hm,fun z hz => (h z hz).2.1 (fun _ => d) analyticAt_const,
    fun z hz => (h z hz).2.2 _ (le_add_of_nonneg_right one_pos.le)⟩

def rowTerm (u : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (j n : ℕ) (y z : ℂ) :=
  u (j+n) z * (y - G z)^n / (n.factorial:ℂ)

def rowSum (u : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (j : ℕ) (y z : ℂ) :=
  ∑' n, rowTerm u G j n y z

variable {k c : ℂ} {u : ℕ → ℂ → ℂ} {j : ℕ} {T : ℝ}

structure Majorant (ρ T : ℝ) (u : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (j : ℕ) : Prop where
  rate : 0 < ρ
  start : 0 < T
  hol : ∀ z : ℂ, T < z.re → AnalyticAt ℂ G z ∧ ∀ i, AnalyticAt ℂ (u i) z
  bound : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, T < z.re →
    ∀ y : ℂ, ‖y‖ ≤ R → ∀ n, ‖rowTerm u G j n y z‖ ≤ C * weight ρ z * (1/2:ℝ)^n

theorem moving_majorant (hf : Tame ρ F) (hh : Tame ρ H) (hg : Tame ρ G) (k c : ℂ) (j : ℕ) :
    ∃ T, Majorant ρ T (cauchy k (fun z => c + deriv G z) F H) G j := by
  let d := fun z => c + deriv G z
  let u := cauchy k d F H
  obtain ⟨T,M,h₀,h₁⟩ := common_control (tame_cauchy hf hh hg.deriv k c j)
    (tame_cauchy hf hh hg.deriv k c (j+1))
  obtain ⟨U,N,hg₀,hd⟩ := common_control hg hg.deriv
  obtain ⟨V,A,hf₀,hh₀⟩ := common_control hf hh
  let W := max (max T U) V
  have ht : T ≤ W := (le_max_left _ _).trans (le_max_left _ _)
  have hu : U ≤ W := (le_max_right _ _).trans (le_max_left _ _)
  have hv : V ≤ W := le_max_right _ _
  have ha (z : ℂ) (hz : W < z.re) (i : ℕ) : AnalyticAt ℂ (u i) z :=
    cauchy_analytic (analyticAt_const.add (hd.hol _ (hu.trans_lt hz)))
      (hf₀.hol _ (hv.trans_lt hz)) (hh₀.hol _ (hv.trans_lt hz)) _ _
  have hm := h₀.size
  have hn := hg₀.size
  have hw := h₀.start.trans_le ht
  refine ⟨W+1,h₀.rate,by linarith,fun z hz =>
    ⟨hg₀.hol z (by linarith),ha z (by linarith)⟩,?_⟩
  intro R hR
  let B := max ‖k‖ (‖c‖+N)
  have hB : 0 ≤ B := le_max_of_le_left (norm_nonneg _)
  obtain ⟨L,hL,hb⟩ := disk_geometric (by norm_num : (0:ℝ) < 1/2) hB
    (show 0 < R+N by positivity)
  refine ⟨M*(4*Real.exp ρ)*L,by positivity,?_⟩
  intro z hz y hy n
  have hw' {w : ℂ} (h : w ∈ closedBall z (2*(1/2:ℝ))) : w ∈ closedBall z 1 := by
    norm_num at h
    exact h
  have hx {w : ℂ} (h : w ∈ closedBall z (2*(1/2:ℝ))) : W < w.re := by
    linarith [near_re (hw' h)]
  have hq : Disk (fun i => u (j+i)) z (1/2) (M*(4*Real.exp ρ) * weight ρ z) B := by
    refine cauchy_disk (d := d) (f := F) (g := H) (by norm_num)
      (mul_nonneg (by positivity) (weight_pos _ _).le) hB (le_max_left _ _) ?_
      (fun i w h => ha w (hx h) i) j (fun w h => h₀.near (by linarith) (hw' h))
      (fun w h => h₁.near (by linarith) (hw' h))
    intro w h
    exact (norm_add_le _ _).trans (le_max_of_le_right
      (add_le_add le_rfl (hd.uniform (hu.trans_lt (hx h)))))
  have hy' := (norm_sub_le y (G z)).trans (add_le_add hy (hg₀.uniform (by linarith)))
  simp only [rowTerm,norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hy' _) (norm_nonneg _)) (by positivity)).trans ?_
  exact (hb hq n z (mem_closedBall_self (by norm_num))).trans_eq (by ring)

theorem Majorant.normal (h : Majorant ρ T u G j) {z : ℂ} (hz : T < z.re) {y : ℂ} :
    NormalAt (fun n (p : ℂ × ℂ) => rowTerm u G j n p.1 p.2) (y,z) := by
  obtain ⟨C,hC,hb⟩ := h.bound (‖y‖+1) (by positivity)
  refine NormalAt.geom (M := C) ?_
  have he : ∀ᶠ p : ℂ × ℂ in 𝓝 (y,z), T < p.2.re := continuousAt_snd.eventually (right_nhds hz)
  filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖)),he]
    with p hp hq n
  exact (hb _ hq _ (le_of_lt hp) n).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC.le (weight_le h.rate (h.start.trans hq))) (by positivity))

theorem Majorant.profile (h : Majorant ρ T u G j) : Profile ρ (rowSum u G j) := by
  refine ⟨h.rate,?_⟩
  intro R hR
  obtain ⟨C,hC,hb⟩ := h.bound R hR
  refine ⟨T,C*2,h.start,by positivity,?_⟩
  intro z hz
  refine ⟨continuous_iff_continuousAt.mpr (fun y => ?_),?_,?_⟩
  · have hc : ContinuousAt (fun x : ℂ => (x,z)) y := by fun_prop
    apply ((h.normal hz).comp hc.tendsto).continuous
    refine Eventually.of_forall fun w n => ?_
    change ContinuousAt (fun x => rowTerm u G j n x z) w
    unfold rowTerm
    fun_prop
  · intro Y hy
    have hc : ContinuousAt (fun x => (Y x,x)) z := hy.continuousAt.prodMk (continuousAt_id' z)
    apply ((h.normal hz).comp hc.tendsto).analytic
    filter_upwards [hy.eventually_analyticAt,right_nhds hz] with w hw hw' n
    exact (((h.hol w hw').2 (j+n)).fun_mul
      ((hw.fun_sub (h.hol w hw').1).fun_pow n)).div_const
  · intro y hy
    have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (C*weight ρ z)
    exact ((h.normal (y := y) hz).summable.hasSum.norm_le_of_bounded hs
      (hb z hz y hy)).trans_eq (by ring)

end
end AmericanPutConvexity.Price
