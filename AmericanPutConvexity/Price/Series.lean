import AmericanPutConvexity.Price.Normal

/-! # Entire continuation in log spot from analytic exercise data

The same time disk works for every spatial point. Its size depends on the
boundary germ alone. No regularity of the stopping value across the contact
has been presumed.
-/

namespace AmericanPutConvexity.Price
open Set Metric Filter
open scoped Topology
noncomputable section

variable {b : ℝ → ℝ} {t k h r : ℝ} {B : ℂ → ℂ}

theorem Chart.bound (hb : Chart b t B) (k c : ℝ) (j : ℕ) {Y : ℝ} (hY : 0 < Y) :
    ∃ A : ℝ, ∀ᶠ z in 𝓝 (t:ℂ), ∀ n : ℕ,
      ‖lifted k c B (j+n) z‖ * Y^n / n.factorial ≤ A * (1/2 : ℝ)^n := by
  obtain ⟨δ,hδ,hb'⟩ := nhds_basis_closedBall.eventually_iff.mp hb.hol.eventually_analyticAt
  let r := δ/2
  let U := closedBall (t:ℂ) (2*r)
  have hr : 0 < r := half_pos hδ
  have hu : IsCompact U := isCompact_closedBall _ _
  have ha : AnalyticOnNhd ℂ B U := by
    unfold U r
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hb'
  have hx (i : ℕ) : AnalyticOnNhd ℂ (lifted k c B i) U :=
    fun z hz => lifted_analytic (ha z hz) k c i
  let d (z : ℂ) := (c:ℂ) + deriv B z
  have hd : AnalyticOnNhd ℂ d U := fun z hz => analyticAt_const.add (ha z hz).deriv
  obtain ⟨D,hD⟩ := hu.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨F,hF⟩ := hu.exists_bound_of_continuousOn (hx j).continuousOn
  obtain ⟨G,hG⟩ := hu.exists_bound_of_continuousOn (hx (j+1)).continuousOn
  let C := max ‖(k:ℂ)‖ D
  let M := max 0 (max F G)
  have hC : 0 ≤ C := le_max_of_le_left (norm_nonneg _)
  have hm : 0 ≤ M := le_max_left _ _
  have h : Disk (fun n => lifted k c B (j+n)) (t:ℂ) r M C :=
    cauchy_disk (d := d) (f := fun z => 1 - Complex.exp (B z))
      (g := fun z => -Complex.exp (B z)) hr hm hC (le_max_left _ _)
      (fun z hz => le_max_of_le_right (hD z hz)) hx j
      (fun z hz => le_max_of_le_right (le_max_of_le_left (hF z hz)))
      (fun z hz => le_max_of_le_right (le_max_of_le_right (hG z hz)))
  obtain ⟨L,_,hl⟩ := disk_geometric hr hC hY
  refine ⟨M*L,?_⟩
  filter_upwards [closedBall_mem_nhds (t:ℂ) hr] with z hz n using hl h n z hz

def term (k c : ℝ) (b : ℝ → ℝ) (j n : ℕ) (x t : ℝ) :=
  wall k c b (j+n) t * (x - b t)^n / (n.factorial:ℝ)

def branch (k c : ℝ) (b : ℝ → ℝ) (j : ℕ) (x t : ℝ) :=
  ∑' n, term k c b j n x t

def cterm (k c : ℝ) (B : ℂ → ℂ) (j n : ℕ) (x t : ℂ) :=
  lifted k c B (j+n) t * (x - B t)^n / (n.factorial:ℂ)

def cbranch (k c : ℝ) (B : ℂ → ℂ) (j : ℕ) (x t : ℂ) :=
  ∑' n, cterm k c B j n x t

theorem Chart.cterm (hb : Chart b t B) (k c : ℝ) (j n : ℕ) (x : ℝ) :
    Price.cterm k c B j n x t = Complex.ofReal (term k c b j n x t) := by
  simp only [Price.cterm,term,(hb.lift k c (j+n)).agree.self_of_nhds,hb.agree.self_of_nhds]
  push_cast
  rfl

theorem Chart.cbranch (hb : Chart b t B) (k c : ℝ) (j : ℕ) (x : ℝ) :
    Price.cbranch k c B j x t = Complex.ofReal (branch k c b j x t) := by
  simp only [Price.cbranch,branch,Complex.ofReal_tsum,hb.cterm]

theorem Chart.normalℂ (hb : Chart b t B) (k c : ℝ) (j : ℕ) (x : ℂ) :
    NormalAt (fun n (p : ℂ × ℂ) => Price.cterm k c B j n p.1 p.2) (x,(t:ℂ)) := by
  let Y := ‖x - B t‖ + 1
  obtain ⟨A,ha⟩ := hb.bound k c j (show 0 < Y by unfold Y; positivity)
  have hc : ContinuousAt (fun p : ℂ × ℂ => ‖p.1 - B p.2‖) (x,(t:ℂ)) :=
    (continuousAt_fst.sub (hb.hol.continuousAt.comp (f := Prod.snd) continuousAt_snd)).norm
  refine NormalAt.geom (M := A) ?_
  filter_upwards [hc.eventually (gt_mem_nhds (show ‖x - B t‖ < Y from lt_add_one _)),
    continuousAt_snd.eventually ha] with p hp hq n
  simp only [Price.cterm,norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  apply le_trans _ (hq n)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hp) _) (norm_nonneg _)) (by positivity)

theorem Chart.normal (hb : Chart b t B) (k c : ℝ) (j : ℕ) (x : ℝ) :
    NormalAt (fun n (p : ℝ × ℝ) => term k c b j n p.1 p.2) (x,t) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (x,t) := by fun_prop
  obtain ⟨m,hm,h⟩ := (hb.normalℂ k c j x).comp hc.tendsto
  refine ⟨m,hm,?_⟩
  filter_upwards [h,continuousAt_snd.eventually hb.near] with p hp hq n
  simpa only [hq.cterm,Complex.norm_real] using hp n

theorem Chart.continuous (hb : Chart b t B) (k c : ℝ) (j : ℕ) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => branch k c b j p.1 p.2) (x,t) := by
  apply (hb.normal k c j x).continuous
  filter_upwards [continuousAt_snd.eventually hb.near] with p hp n
  exact (((wall_analytic hp.real k c (j+n)).continuousAt.comp continuousAt_snd).mul
    ((continuousAt_fst.sub (hp.real.continuousAt.comp continuousAt_snd)).pow _)).div_const _

theorem Chart.space (hb : Chart b t B) (k c : ℝ) (j : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun y => branch k c b j y t) x := by
  have hc : ContinuousAt (fun z : ℂ => (z,(t:ℂ))) x := by fun_prop
  have hx : AnalyticAt ℂ (fun z => Price.cbranch k c B j z t) x := by
    apply ((hb.normalℂ k c j x).comp hc.tendsto).analytic
    apply Eventually.of_forall
    intro z n
    change AnalyticAt ℂ (fun w : ℂ => lifted k c B (j+n) t * (w-B t)^n / (n.factorial:ℂ)) z
    exact (analyticAt_const.fun_mul ((analyticAt_id.fun_sub analyticAt_const).fun_pow n)).div_const
  exact Chart.real (B := fun z => Price.cbranch k c B j z t)
    ⟨hx,Eventually.of_forall fun y => hb.cbranch k c j y⟩

theorem Chart.time (hb : Chart b t B) (k c : ℝ) (j : ℕ) (x : ℝ) :
    Chart (branch k c b j x) t (Price.cbranch k c B j x) := by
  refine ⟨?_,hb.near.mono fun u hu => hu.cbranch k c j x⟩
  have hc : ContinuousAt (fun z : ℂ => ((x:ℂ),z)) (t:ℂ) := by fun_prop
  apply ((hb.normalℂ k c j x).comp hc.tendsto).analytic
  filter_upwards [hb.hol.eventually_analyticAt] with z hz n
  change AnalyticAt ℂ (fun w : ℂ => lifted k c B (j+n) w * ((x:ℂ)-B w)^n / (n.factorial:ℂ)) z
  exact ((lifted_analytic hz k c (j+n)).fun_mul
    ((analyticAt_const.fun_sub hz).fun_pow n)).div_const

theorem branch_contact (k c : ℝ) (b : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    branch k c b j (b t) t = wall k c b j t := by
  unfold branch
  rw [tsum_eq_single 0]
  · simp [term]
  · intro n hn
    simp [term,zero_pow hn]

end
end AmericanPutConvexity.Price
