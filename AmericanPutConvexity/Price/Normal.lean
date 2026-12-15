import AmericanPutConvexity.Price.Chart

/-! # Local summable majorants and differentiation of the Cauchy series -/

namespace AmericanPutConvexity.Price
open Set Metric Filter
open scoped Topology
noncomputable section

variable {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]

/-- A single summable sequence dominates all terms in a neighborhood. -/
def NormalAt (f : ℕ → α → E) (a : α) : Prop :=
  ∃ m : ℕ → ℝ, Summable m ∧ ∀ᶠ x in 𝓝 a, ∀ n, ‖f n x‖ ≤ m n

variable {a : α} {f g : ℕ → α → E}

theorem NormalAt.geom {M : ℝ}
    (h : ∀ᶠ x in 𝓝 a, ∀ n, ‖f n x‖ ≤ M * (1/2 : ℝ)^n) : NormalAt f a :=
  ⟨_,(summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left M,h⟩

theorem NormalAt.comp {β : Type*} [TopologicalSpace β] {u : β → α} {b : β}
    (hf : NormalAt f a) (h : Tendsto u (𝓝 b) (𝓝 a)) :
    NormalAt (fun n x => f n (u x)) b := by
  obtain ⟨m,hm,hb⟩ := hf
  exact ⟨m,hm,h.eventually hb⟩

theorem NormalAt.summable [CompleteSpace E] (hf : NormalAt f a) :
    Summable (fun n => f n a) := by
  obtain ⟨_,hm,hb⟩ := hf
  exact Summable.of_norm_bounded hm hb.self_of_nhds

theorem NormalAt.continuous [CompleteSpace E] (hf : NormalAt f a)
    (hc : ∀ᶠ x in 𝓝 a, ∀ n, ContinuousAt (f n) x) :
    ContinuousAt (fun x => ∑' n, f n x) a := by
  obtain ⟨m,hm,hb⟩ := hf
  obtain ⟨s,hs,hd⟩ := (hc.and hb).exists_mem
  exact (continuousOn_tsum (f := f) (s := s)
    (fun n x hx => ((hd x hx).1 n).continuousWithinAt)
    hm (fun n x hx => (hd x hx).2 n)).continuousAt hs

theorem NormalAt.analytic {F : ℕ → ℂ → ℂ} {z : ℂ} (hf : NormalAt F z)
    (hc : ∀ᶠ w in 𝓝 z, ∀ n, AnalyticAt ℂ (F n) w) :
    AnalyticAt ℂ (fun w => ∑' n, F n w) z := by
  obtain ⟨m,hm,hb⟩ := hf
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff_ball.mp (hc.and hb)
  exact (Complex.differentiableOn_tsum_of_summable_norm (F := F) (U := ball z r)
    hm (fun n w hw => ((hd w hw).1 n).differentiableAt.differentiableWithinAt)
    isOpen_ball (fun n w hw => (hd w hw).2 n)).analyticAt (ball_mem_nhds _ hr)

theorem NormalAt.add (hf : NormalAt f a) (hg : NormalAt g a) :
    NormalAt (fun n x => f n x + g n x) a := by
  obtain ⟨m,hm,hb⟩ := hf
  obtain ⟨l,hl,hc⟩ := hg
  refine ⟨_, hm.add hl, ?_⟩
  filter_upwards [hb,hc] with x hx hy n
  exact (norm_add_le _ _).trans (add_le_add (hx n) (hy n))

theorem NormalAt.sub (hf : NormalAt f a) (hg : NormalAt g a) :
    NormalAt (fun n x => f n x - g n x) a := by
  obtain ⟨m,hm,hb⟩ := hf
  obtain ⟨l,hl,hc⟩ := hg
  refine ⟨_, hm.add hl, ?_⟩
  filter_upwards [hb,hc] with x hx hy n
  exact (norm_sub_le _ _).trans (add_le_add (hx n) (hy n))

theorem NormalAt.mul {F : ℕ → α → ℝ} {u : α → ℝ} (hf : NormalAt F a)
    (hc : ContinuousAt u a) : NormalAt (fun n x => u x * F n x) a := by
  obtain ⟨m,hm,hb⟩ := hf
  refine ⟨_,hm.mul_left (‖u a‖ + 1),?_⟩
  filter_upwards [hb,hc.norm.eventually (gt_mem_nhds (lt_add_one ‖u a‖))] with x hx hu n
  rw [norm_mul]
  exact mul_le_mul (le_of_lt hu) (hx n) (norm_nonneg _) (by positivity)

def shift {A : Type*} [Zero A] (F : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => F n

theorem hasSum_shift {F : ℕ → E} {v : E} (h : HasSum F v) : HasSum (shift F) v := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [shift] using h

theorem NormalAt.shifted (hf : NormalAt f a) :
    NormalAt (fun n x => shift (fun l => f l x) n) a := by
  obtain ⟨m,hm,hb⟩ := hf
  refine ⟨_,(hasSum_shift hm.hasSum).summable,?_⟩
  filter_upwards [hb] with x hx n
  cases n with
  | zero => simp [shift]
  | succ n => exact hx n

theorem normal_deriv {F G : ℕ → ℝ → ℝ} {x y : ℝ}
    (hf : Summable (fun n => F n x)) (hg : NormalAt G x)
    (hd : ∀ᶠ u in 𝓝 x, ∀ n, HasDerivAt (F n) (G n u) u)
    (he : HasSum (fun n => G n x) y) : HasDerivAt (fun u => ∑' n, F n u) y x := by
  obtain ⟨m,hm,hb⟩ := hg
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and hb)
  rw [← he.tsum_eq]
  exact hasDerivAt_tsum_of_isPreconnected (g := F) (g' := G) hm
    isOpen_ball (convex_ball x r).isPreconnected (fun n u h => (hu u h).1 n)
    (fun n u h => (hu u h).2 n) (mem_ball_self hr) hf (mem_ball_self hr)

end
end AmericanPutConvexity.Price
