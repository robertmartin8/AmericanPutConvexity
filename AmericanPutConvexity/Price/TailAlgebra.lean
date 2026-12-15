import AmericanPutConvexity.Price.Vertical

/-! # Stability of the decay estimate under the Cauchy recurrence -/

namespace AmericanPutConvexity.Price
open Set Metric Filter
open scoped Topology
noncomputable section

variable {ρ T M : ℝ} {G F H : ℂ → ℂ}

theorem Tame.combine (hf : Tame ρ F) (hg : Tame ρ G)
    (ha : ∀ z, AnalyticAt ℂ F z → AnalyticAt ℂ G z → AnalyticAt ℂ H z)
    (hb : ∀ z, ‖H z‖ ≤ ‖F z‖ + ‖G z‖) : Tame ρ H := by
  obtain ⟨T,M,hm⟩ := hf
  obtain ⟨U,N,hn⟩ := hg
  refine ⟨max T U,M+N,hm.rate,lt_max_of_lt_left hm.start,add_pos hm.size hn.size,
    fun z hz => ha _ (hm.hol z ((le_max_left _ _).trans_lt hz))
      (hn.hol z ((le_max_right _ _).trans_lt hz)),?_⟩
  intro z hz
  rw [add_mul]
  exact (hb _).trans (add_le_add (hm.bound _ ((le_max_left _ _).trans_lt hz))
    (hn.bound _ ((le_max_right _ _).trans_lt hz)))

theorem Tame.add (hf : Tame ρ F) (hg : Tame ρ G) : Tame ρ (fun z => F z + G z) :=
  hf.combine hg (fun _ h g => h.add g) (fun _ => norm_add_le _ _)

theorem Tame.sub (hf : Tame ρ F) (hg : Tame ρ G) : Tame ρ (fun z => F z - G z) :=
  hf.combine hg (fun _ h g => h.sub g) (fun _ => norm_sub_le _ _)

theorem Tame.const_mul (hf : Tame ρ F) (a : ℂ) : Tame ρ (fun z => a * F z) := by
  obtain ⟨T,M,h⟩ := hf
  have hm := h.size
  refine ⟨T,(‖a‖+1)*M,h.rate,h.start,by positivity,
    fun z hz => analyticAt_const.mul (h.hol z hz),?_⟩
  intro z hz
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right one_pos.le) (h.bound z hz) (norm_nonneg _)
    (by positivity)

theorem Tame.mul (hf : Tame ρ F) (hg : Tame ρ G) : Tame ρ (fun z => F z * G z) := by
  obtain ⟨T,M,hm⟩ := hf
  obtain ⟨U,N,hn⟩ := hg
  refine ⟨max T U,M*N,hm.rate,lt_max_of_lt_left hm.start,mul_pos hm.size hn.size,
    fun z hz => (hm.hol z ((le_max_left _ _).trans_lt hz)).mul
      (hn.hol z ((le_max_right _ _).trans_lt hz)),?_⟩
  intro z hz
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (hm.uniform ((le_max_left _ _).trans_lt hz))
    (hn.bound _ ((le_max_right _ _).trans_lt hz)) (norm_nonneg _) hm.size.le

theorem Tame.comp (hf : Tame ρ F) (hg : ∀ z, AnalyticAt ℂ G z) (hg₀ : G 0 = 0) :
    Tame ρ (fun z => G (F z)) := by
  obtain ⟨T,M,h⟩ := hf
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) M).exists_bound_of_continuousOn
    (show ContinuousOn (_root_.deriv G) _ from fun z _ => (hg z).deriv.continuousAt.continuousWithinAt)
  have hm := h.size
  refine ⟨T,(|C|+1)*M,h.rate,h.start,by positivity,
    fun z hz => (hg _).comp (h.hol z hz),?_⟩
  intro z hz
  have hx := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hg z).differentiableAt) hC (convex_closedBall (0:ℂ) M)
    (mem_closedBall_self hm.le) (show F z ∈ closedBall (0:ℂ) M by
      simpa [mem_closedBall] using h.uniform hz)
  rw [hg₀,sub_zero,sub_zero] at hx
  rw [mul_assoc]
  exact hx.trans (mul_le_mul (by linarith [le_abs_self C]) (h.bound z hz)
    (norm_nonneg _) (by positivity))

theorem tame_cauchy (hf : Tame ρ F) (hg : Tame ρ G) (hd : Tame ρ H) (k c : ℂ) (j : ℕ) :
    Tame ρ (cauchy k (fun z => c + H z) F G j) := by
  induction j using Nat.twoStepInduction with
  | zero => exact hf
  | one => exact hg
  | more j h₀ h₁ =>
    simp only [cauchy,add_mul]
    exact (h₀.deriv.sub ((h₁.const_mul c).add (hd.mul h₁))).add (h₀.const_mul k)

theorem common_control (hf : Tame ρ F) (hg : Tame ρ G) :
    ∃ T M, Control ρ T M F ∧ Control ρ T M G := by
  obtain ⟨T,M,hm⟩ := hf
  obtain ⟨U,N,hn⟩ := hg
  have ht : 0 < max T U := lt_max_of_lt_left hm.start
  have hM : 0 < max M N := lt_max_of_lt_left hm.size
  refine ⟨max T U,max M N,⟨hm.rate,ht,hM,?_,?_⟩,⟨hn.rate,ht,hM,?_,?_⟩⟩
  · exact fun z hz => hm.hol z ((le_max_left _ _).trans_lt hz)
  · exact fun z hz => (hm.bound z ((le_max_left _ _).trans_lt hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_pos _ _).le)
  · exact fun z hz => hn.hol z ((le_max_right _ _).trans_lt hz)
  · exact fun z hz => (hn.bound z ((le_max_right _ _).trans_lt hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_pos _ _).le)

end
end AmericanPutConvexity.Price
