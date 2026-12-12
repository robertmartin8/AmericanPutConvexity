import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

namespace AmericanPutConvexity.Hyper

open Filter
open scoped Topology

/-- Changing from logarithmic to stock coordinates preserves analyticity
and convergence of every derivative of the displacement to zero. -/
theorem stock_regular {f g : ℝ → ℂ} {s : ℂ} (hf : AnalyticOnNhd ℝ f (Set.Ioi 0))
    (hd : ∀ j : ℕ, Tendsto (iteratedDeriv j f) atTop (𝓝 0))
    (hg : ∀ t : ℝ, 0 < t → g t = s * (Complex.exp (f t) - 1)) :
    AnalyticOnNhd ℝ g (Set.Ioi 0) ∧
    ∀ j : ℕ, Tendsto (iteratedDeriv j g) atTop (𝓝 0) := by
  have heq (t : ℝ) (ht : 0 < t) :
      g =ᶠ[𝓝 t] (fun x => s * (Complex.exp (f x) - 1)) := by
    filter_upwards [lt_mem_nhds ht] with x hx using hg x hx
  have ha : AnalyticOnNhd ℝ g (Set.Ioi 0) := by
    intro t ht
    have he : AnalyticAt ℝ Complex.exp (f t) := analyticAt_cexp.restrictScalars
    apply AnalyticAt.congr _ (heq t ht).symm
    exact (analyticAt_const (v := s)).mul ((he.comp (hf t ht)).sub (analyticAt_const (v := 1)))
  have hdg (t : ℝ) (ht : 0 < t) : deriv g t = (s + g t) * deriv f t := by
    have h₀ := ((hf t ht).differentiableAt.hasDerivAt.cexp.sub_const 1).const_mul s
    have h := h₀.congr_of_eventuallyEq (heq t ht)
    rw [h.deriv, hg t ht]
    ring
  refine ⟨ha, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [iteratedDeriv_zero]
      have hf₀ : Tendsto f atTop (𝓝 0) := by simpa using hd 0
      have hg₀ := (hf₀.cexp.sub_const 1).const_mul s
      simp only [Complex.exp_zero, sub_self, mul_zero] at hg₀
      exact hg₀.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (hg t ht).symm)
    | succ n =>
      let term := fun (i : ℕ) (t : ℝ) => (n.choose i : ℂ) *
        iteratedDeriv i (fun x => s + g x) t * iteratedDeriv (n-i) (deriv f) t
      have hterm (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
          Tendsto (term i) atTop (𝓝 0) := by
        have hleft : ∃ z : ℂ, Tendsto (iteratedDeriv i (fun x => s + g x)) atTop (𝓝 z) := by
          have hi' := ih i (Finset.mem_range.mp hi)
          by_cases h : i = 0
          · subst i
            rw [iteratedDeriv_zero] at hi' ⊢
            exact ⟨_, hi'.const_add s⟩
          · refine ⟨0, hi'.congr' ?_⟩
            exact Eventually.of_forall fun t =>
              (iteratedDeriv_const_add (x := t) (f := g) (Nat.pos_of_ne_zero h) s).symm
        obtain ⟨z, hz⟩ := hleft
        have hright := hd (n-i+1)
        rw [iteratedDeriv_succ'] at hright
        simpa only [term, mul_zero] using (hz.const_mul (n.choose i : ℂ)).mul hright
      have hsum := tendsto_finsetSum (f := term) (a := fun _ => (0 : ℂ))
        (Finset.range (n+1)) hterm
      rw [Finset.sum_const_zero] at hsum
      apply hsum.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hnear : deriv g =ᶠ[𝓝 t] (fun x => (s + g x) * deriv f x) := by
        filter_upwards [lt_mem_nhds ht] with x hx using hdg x hx
      rw [iteratedDeriv_succ', hnear.iteratedDeriv_eq n]
      exact (iteratedDeriv_fun_mul (n := n) (f := fun x => s + g x)
        ((analyticAt_const (v := s)).add (ha t ht)).contDiffAt
        (hf t ht).deriv.contDiffAt).symm

end AmericanPutConvexity.Hyper
