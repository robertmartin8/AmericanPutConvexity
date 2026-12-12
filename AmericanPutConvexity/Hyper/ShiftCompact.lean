import AmericanPutConvexity.Hyper.ShiftCore
import Mathlib.Analysis.PSeries

/-! # Compact zero sets for tests at shifted maturities and arithmetic grids -/

namespace AmericanPutConvexity.Hyper.Shift
open Set Filter MvPolynomial

private theorem analytic_eval {ι : Type} {Y : ι → ℝ → ℂ} {x : ℝ}
    (hY : ∀ i, AnalyticAt ℝ (Y i) x) (P : MvPolynomial ι ℂ) :
    AnalyticAt ℝ (fun t => eval (fun i => Y i t) P) x := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hY i)

/-- The common domain includes every sufficiently large time, including for
negative shifts. It is order-connected, so an analytic identity there would
contradict freedom on tails. -/
theorem finite_zeros_mixed {m l d : ℕ} {f : Fin m → ℝ → ℂ} {s : Fin m → ℝ}
    (ha : ∀ i, AnalyticOnNhd ℝ (f i) (Ioi 0)) (hf : Free (fun i : Fin m × Fin l => jets (f i.1) s l i))
    (P : ℕ → MvPolynomial (Fin m × Fin l) ℂ) (hp : ∃ j ≤ d, P j ≠ 0)
    {S : Set ℝ} (hs : IsCompact S) (hS : ∀ t ∈ S, ∀ i, 0 < t + s i) :
    {t ∈ S | expr (fun i : Fin m × Fin l => jets (f i.1) s l i) d P t = 0}.Finite := by
  let U := {t : ℝ | ∀ i, 0 < t + s i}
  have hconn : IsPreconnected U := by
    apply Set.OrdConnected.isPreconnected
    constructor
    intro x hx y _ t ht i
    exact (hx i).trans_le (add_le_add_left ht.1 _)
  have htail : ∀ᶠ t : ℝ in atTop, t ∈ U := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_gt_atTop (-s i)] with t ht
    exact neg_lt_iff_pos_add.mp ht
  have he : AnalyticOnNhd ℝ (expr (fun i : Fin m × Fin l => jets (f i.1) s l i) d P) U := by
    intro t ht
    have hj (i : Fin m × Fin l) : AnalyticAt ℝ (jets (f i.1) s l i) t := by
      have hx : AnalyticAt ℝ (fun r => r + s i.1) t := analyticAt_id.add analyticAt_const
      have hc := (ha i.1 _ (ht i.1)).comp (f := fun r => r + s i.1) hx
      rw [jets, iteratedDeriv_eq_iterate]
      exact hc.iterated_deriv i.2.val
    unfold expr
    apply Finset.analyticAt_fun_sum
    intro i _
    exact ((Complex.ofRealCLM.analyticAt t).pow i).mul (analytic_eval hj (P i))
  rcases he.eqOn_zero_or_eventually_ne_zero_of_preconnected hconn with h|h
  · exact (hf P hp (htail.mono fun _ ht => h ht)).elim
  · have hsub : S ⊆ U := fun t ht => hS t ht
    have hu : {x | expr (fun i : Fin m × Fin l => jets (f i.1) s l i) d P x ≠ 0} ∈ codiscreteWithin S :=
      Filter.codiscreteWithin_mono hsub h
    exact (hs.finite_sdiff_of_mem_codiscreteWithin hu).subset fun _ hx =>
      ⟨hx.1,fun hn => hn hx.2⟩

theorem finite_zeros {m l d : ℕ} {f : ℝ → ℂ} {s : Fin m → ℝ}
    (ha : AnalyticOnNhd ℝ f (Ioi 0)) (hf : Free (jets f s l))
    (P : ℕ → MvPolynomial (Fin m × Fin l) ℂ) (hp : ∃ j ≤ d, P j ≠ 0)
    {S : Set ℝ} (hs : IsCompact S) (hS : ∀ t ∈ S, ∀ i, 0 < t + s i) :
    {t ∈ S | expr (jets f s l) d P t = 0}.Finite := by
  exact finite_zeros_mixed (f := fun _ => f) (s := s) (fun _ => ha) hf P hp hs hS

/-- A fixed step of positive size gives a thick grid for any real offset. -/
theorem grid_linear {a b : ℝ} (ha : 0 < a) : Grid (fun n : ℕ => a*n+b) := by
  constructor
  · intro n m h
    exact Nat.cast_injective (mul_left_cancel₀ ha.ne' (add_right_cancel h))
  · exact tendsto_atTop_add_const_right _ b (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  · intro h
    apply (lt_irrefl (1:ℝ))
    apply (Real.summable_one_div_nat_add_rpow (b/a) 1).mp
    apply (h.norm.mul_left a).congr
    intro n
    rw [Real.norm_eq_abs, abs_inv, Real.rpow_one, one_div,
      show a * n + b = a * (n + b/a) by rw [mul_add, mul_div_cancel₀ _ ha.ne'],
      abs_mul, abs_of_pos ha, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

end AmericanPutConvexity.Hyper.Shift
