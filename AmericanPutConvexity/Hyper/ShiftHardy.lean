import AmericanPutConvexity.Hyper.ShiftCore

/-! # Bounded holomorphic continuation of normalized polynomial tests -/

namespace AmericanPutConvexity.Hyper.Shift
open Filter
open scoped Topology
noncomputable section

private theorem hardy_const {T : ℝ} (c : ℂ) : Hardy T (fun _ => c) :=
  ⟨fun _ => c, fun _ _ => analyticAt_const, ⟨‖c‖, fun _ _ => le_rfl⟩,
    Eventually.of_forall fun _ => rfl⟩

private theorem hardy_add {T : ℝ} {v w : ℝ → ℂ} (hv : Hardy T v) (hw : Hardy T w) :
    Hardy T (fun t => v t + w t) := by
  obtain ⟨V,hV,⟨A,hA⟩,he⟩ := hv
  obtain ⟨W,hW,⟨B,hB⟩,hf⟩ := hw
  refine ⟨fun z => V z + W z, fun z hz => (hV z hz).add (hW z hz),
    ⟨A+B, fun z hz => (norm_add_le _ _).trans (add_le_add (hA z hz) (hB z hz))⟩, ?_⟩
  filter_upwards [he,hf] with t ht hu
  rw [ht,hu]

private theorem hardy_mul {T : ℝ} {v w : ℝ → ℂ} (hv : Hardy T v) (hw : Hardy T w) :
    Hardy T (fun t => v t * w t) := by
  obtain ⟨V,hV,⟨A,hA⟩,he⟩ := hv
  obtain ⟨W,hW,⟨B,hB⟩,hf⟩ := hw
  refine ⟨fun z => V z * W z, fun z hz => (hV z hz).mul (hW z hz), ⟨A*B, ?_⟩, ?_⟩
  · intro z hz
    rw [norm_mul]
    exact mul_le_mul (hA z hz) (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hA z hz))
  · filter_upwards [he,hf] with t ht hu
    rw [ht,hu]

theorem hardy_price {T : ℝ} {v : ℝ → ℂ} (hv : Hardy T v) (c d : ℂ) :
    Hardy T (fun t => c * v t + d) :=
  hardy_add (hardy_mul (hardy_const c) hv) (hardy_const d)

theorem hardy_scale {T a : ℝ} {v : ℝ → ℂ} (hv : Hardy T v) (ha : 0 < a) :
    Hardy (T/a) (fun t => v (a*t)) := by
  obtain ⟨V,hV,⟨A,hA⟩,he⟩ := hv
  have hs : ∀ z : ℂ, T/a < z.re → T < ((a:ℂ)*z).re := by
    intro z hz
    simpa [Complex.mul_re, mul_comm] using (div_lt_iff₀ ha).mp hz
  refine ⟨fun z => V ((a:ℂ)*z), ?_, ⟨A, fun z hz => hA _ (hs z hz)⟩, ?_⟩
  · intro z hz
    exact (hV _ (hs z hz)).comp (f := fun w : ℂ => (a:ℂ)*w) (analyticAt_const.mul analyticAt_id)
  · filter_upwards [(tendsto_id.const_mul_atTop ha).eventually he] with t ht
    simpa using ht

private theorem hardy_norm_time {T : ℝ} (ht : 1 ≤ T) {j d : ℕ} (hj : j ≤ d) :
    Hardy T (fun t => (t:ℂ)^j / (t:ℂ)^d) := by
  have hn : ∀ z : ℂ, T < z.re → 1 ≤ ‖z‖ :=
    fun z hz => (ht.trans hz.le).trans (Complex.re_le_norm _)
  refine ⟨fun z => z^j / z^d, ?_, ⟨1, ?_⟩, Eventually.of_forall fun _ => rfl⟩
  · intro z hz
    have hz' : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hn z hz))
    exact (analyticAt_id.pow j).div (analyticAt_id.pow d) (pow_ne_zero d hz')
  · intro z hz
    have h := hn z hz
    rw [norm_div, norm_pow, norm_pow, div_le_one (pow_pos (zero_lt_one.trans_le h) d)]
    exact pow_le_pow_right₀ h hj

private theorem hardy_poly {ι : Type} {Y : ι → ℝ → ℂ} {T : ℝ}
    (h : ∀ i, Hardy T (Y i)) (P : MvPolynomial ι ℂ) :
    Hardy T (fun t => MvPolynomial.eval (fun i => Y i t) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (hardy_const (T := T) c)
  | add _ _ hp hq => simpa only [map_add] using hardy_add hp hq
  | mul_X _ i hp => simpa only [map_mul, MvPolynomial.eval_X] using hardy_mul hp (h i)

private theorem hardy_sum {T : ℝ} (s : Finset ℕ) (f : ℕ → ℝ → ℂ)
    (h : ∀ j ∈ s, Hardy T (f j)) :
    Hardy T (fun t => ∑ j ∈ s, f j t) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hardy_const (T := T) 0)
  | @insert j s hj ih =>
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hj] using hardy_add (h j (Finset.mem_insert_self _ _)) hs

/-- Normalizing by the upper degree in time bounds every time coefficient
on the half-plane, independently of the number of observations. -/
theorem hardy_expr {ι : Type} {Y : ι → ℝ → ℂ} {T : ℝ}
    (ht : 1 ≤ T) (h : ∀ i, Hardy T (Y i)) (d : ℕ) (P : ℕ → MvPolynomial ι ℂ) :
    Hardy T (fun t => expr Y d P t / (t:ℂ)^d) := by
  simp only [expr, Finset.sum_div, mul_div_right_comm]
  apply hardy_sum
  intro j hj
  exact hardy_mul (hardy_norm_time ht (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (hardy_poly h (P j))

end
end AmericanPutConvexity.Hyper.Shift
