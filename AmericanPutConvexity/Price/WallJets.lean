import AmericanPutConvexity.Price.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Time derivatives of the wall from spatial derivatives of the continuation price

The recurrence is the spatial Cauchy problem for pₜ = pₓₓ + c pₓ - k p
at x = b(t). Only the two starting functions come from the payoff.
The reconstruction divides by the nonzero continuation-side curvature.
-/

namespace AmericanPutConvexity.Price
open Filter
open scoped Topology ContDiff
noncomputable section

def wall (k c : ℝ) (b : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun u => 1 - Real.exp (b u)
  | 1 => fun u => -Real.exp (b u)
  | j+2 => fun u => deriv (wall k c b j) u -
      (c + deriv b u) * wall k c b (j+1) u + k * wall k c b j u

variable {b f g : ℝ → ℝ} {k h c t : ℝ} {K : IntermediateField ℚ ℂ} {n : ℕ}

theorem wall_analytic (hb : AnalyticAt ℝ b t) (k c : ℝ) (j : ℕ) :
    AnalyticAt ℝ (wall k c b j) t := by
  match j with
  | 0 => exact analyticAt_const.sub hb.rexp
  | 1 => exact hb.rexp.neg
  | j+2 =>
    have ha := wall_analytic hb k c j
    have hd := wall_analytic hb k c (j+1)
    exact (ha.deriv.sub ((analyticAt_const.add hb.deriv).mul hd)).add (analyticAt_const.mul ha)

/-- The coefficient is the log-coordinate form of stock gamma. -/
theorem wall_gamma (hb : AnalyticAt ℝ b t) (k h : ℝ) :
    wall k (k-h-1) b 2 t - wall k (k-h-1) b 1 t = k - h * Real.exp (b t) := by
  simp only [wall]
  rw [((hb.differentiableAt.hasDerivAt.exp).const_sub 1).deriv]
  ring

theorem wall_motion (hb : AnalyticAt ℝ b t) (k c : ℝ) :
    (fun u => deriv b u * (wall k c b 2 u - wall k c b 1 u)) =ᶠ[𝓝 t]
      (fun u => k * wall k c b 1 u - c * wall k c b 2 u - wall k c b 3 u) := by
  filter_upwards [hb.eventually_analyticAt] with u hu
  have h₁ : deriv (wall k c b 1) u = wall k c b 1 u * deriv b u := by
    exact (hu.differentiableAt.hasDerivAt.exp.neg).deriv.trans (neg_mul _ _).symm
  rw [show wall k c b 3 u = deriv (wall k c b 1) u -
    (c + deriv b u) * wall k c b 2 u + k * wall k c b 1 u from rfl, h₁]
  ring

/-- The value and derivatives through order n belong to K. -/
def InField (K : IntermediateField ℚ ℂ) (t : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ j, j ≤ n → Complex.ofReal (iteratedDeriv j f t) ∈ K

theorem InField.congr (hf : InField K t n f) (he : f =ᶠ[𝓝 t] g) : InField K t n g := by
  intro j hj
  rw [← he.iteratedDeriv_eq]
  exact hf j hj

theorem InField.const (hk : (k : ℂ) ∈ K) : InField K t n (fun _ => k) := by
  intro j _
  rw [iteratedDeriv_const]
  split
  · exact hk
  · simp

theorem InField.add_smooth (hf : InField K t n f) (hg : InField K t n g)
    (ha : ContDiffAt ℝ ∞ f t) (hb : ContDiffAt ℝ ∞ g t) : InField K t n (fun u => f u + g u) := by
  intro j hj
  rw [iteratedDeriv_fun_add (contDiffAt_infty.mp ha j) (contDiffAt_infty.mp hb j), Complex.ofReal_add]
  exact K.add_mem (hf j hj) (hg j hj)

theorem InField.sub_smooth (hf : InField K t n f) (hg : InField K t n g)
    (ha : ContDiffAt ℝ ∞ f t) (hb : ContDiffAt ℝ ∞ g t) : InField K t n (fun u => f u - g u) := by
  intro j hj
  rw [iteratedDeriv_fun_sub (contDiffAt_infty.mp ha j) (contDiffAt_infty.mp hb j), Complex.ofReal_sub]
  exact K.sub_mem (hf j hj) (hg j hj)

theorem InField.smul (hf : InField K t n f) (hk : (k : ℂ) ∈ K) :
    InField K t n (fun u => k * f u) := by
  intro j hj
  rw [iteratedDeriv_const_mul_field, Complex.ofReal_mul]
  exact K.mul_mem hk (hf j hj)

theorem InField.mul_smooth (hf : InField K t n f) (hg : InField K t n g)
    (ha : ContDiffAt ℝ ∞ f t) (hb : ContDiffAt ℝ ∞ g t) : InField K t n (fun u => f u * g u) := by
  intro j hj
  rw [iteratedDeriv_fun_mul (contDiffAt_infty.mp ha j) (contDiffAt_infty.mp hb j), Complex.ofReal_sum]
  refine K.sum_mem fun i hi => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact K.mul_mem (K.mul_mem (K.natCast_mem _) (hf i
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj))) (hg _ ((Nat.sub_le j i).trans hj))

/-- Reverse the product rule, starting with a nonzero value of the known factor. -/
theorem InField.of_mul_smooth (hp : InField K t n (fun u => f u * g u)) (hg : InField K t n g)
    (ha : ContDiffAt ℝ ∞ f t) (hb : ContDiffAt ℝ ∞ g t) (hne : g t ≠ 0) :
    InField K t n f := by
  have h₀ : (g t : ℂ) ∈ K := hg 0 (Nat.zero_le _)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have h := hp j hj
    rw [iteratedDeriv_fun_mul (contDiffAt_infty.mp ha j) (contDiffAt_infty.mp hb j), Finset.sum_range_succ,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
      Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul] at h
    have hm : (∑ i ∈ Finset.range j, Complex.ofReal
        ((j.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (j-i) g t)) ∈ K := by
      refine K.sum_mem fun i hi => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
      have hlt := Finset.mem_range.mp hi
      exact K.mul_mem (K.mul_mem (K.natCast_mem _) (ih i hlt (hlt.le.trans hj)))
        (hg _ ((Nat.sub_le j i).trans hj))
    simpa only [add_sub_cancel_left, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hne)]
      using K.div_mem (K.sub_mem h hm) h₀

theorem InField.add (hf : InField K t n f) (hg : InField K t n g)
    (ha : AnalyticAt ℝ f t) (hb : AnalyticAt ℝ g t) : InField K t n (fun u => f u + g u) :=
  InField.add_smooth hf hg ha.contDiffAt hb.contDiffAt

theorem InField.sub (hf : InField K t n f) (hg : InField K t n g)
    (ha : AnalyticAt ℝ f t) (hb : AnalyticAt ℝ g t) : InField K t n (fun u => f u - g u) :=
  InField.sub_smooth hf hg ha.contDiffAt hb.contDiffAt

theorem InField.mul (hf : InField K t n f) (hg : InField K t n g)
    (ha : AnalyticAt ℝ f t) (hb : AnalyticAt ℝ g t) : InField K t n (fun u => f u * g u) :=
  InField.mul_smooth hf hg ha.contDiffAt hb.contDiffAt

theorem InField.of_mul (hp : InField K t n (fun u => f u * g u)) (hg : InField K t n g)
    (ha : AnalyticAt ℝ f t) (hb : AnalyticAt ℝ g t) (hne : g t ≠ 0) :
    InField K t n f :=
  InField.of_mul_smooth hp hg ha.contDiffAt hb.contDiffAt hne

private theorem speed_in_field (hb : AnalyticAt ℝ b t) (hk : (k : ℂ) ∈ K) (hc : (c : ℂ) ∈ K)
    (hn : wall k c b 2 t - wall k c b 1 t ≠ 0)
    (hw : ∀ i, InField K t n (wall k c b i)) : InField K t n (deriv b) := by
  have ha := wall_analytic hb k c
  have hg := (hw 2).sub (hw 1) (ha 2) (ha 1)
  have hp := (((hw 1).smul hk).sub ((hw 2).smul hc)
    (analyticAt_const.mul (ha 1)) (analyticAt_const.mul (ha 2))).sub (hw 3)
      ((analyticAt_const.mul (ha 1)).sub (analyticAt_const.mul (ha 2))) (ha 3)
  exact (hp.congr (wall_motion hb k c).symm).of_mul hg hb.deriv ((ha 2).sub (ha 1)) hn

private theorem wall_in_field (hb : AnalyticAt ℝ b t) (hk : (k : ℂ) ∈ K) (hc : (c : ℂ) ∈ K)
    (hn : wall k c b 2 t - wall k c b 1 t ≠ 0)
    (hw : ∀ i, Complex.ofReal (wall k c b i t) ∈ K) (n : ℕ) :
    ∀ i, InField K t n (wall k c b i) := by
  have ha := wall_analytic hb k c
  induction n with
  | zero =>
    intro i j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hw i
  | succ n ih =>
    have hv := speed_in_field hb hk hc hn ih
    have hA := (InField.const hc).add hv analyticAt_const hb.deriv
    intro i j hj
    cases j with
    | zero => exact hw i
    | succ j =>
      have hC := ((analyticAt_const (v := c)).add hb.deriv).mul (ha (i+1))
      have hD := ((ih (i+2)).add (hA.mul (ih (i+1)) (analyticAt_const.add hb.deriv)
        (ha (i+1))) (ha _) hC).sub ((ih i).smul hk)
          ((ha _).add hC) (analyticAt_const.mul (ha _))
      rw [iteratedDeriv_succ']
      apply (hD.congr (g := deriv (wall k c b i)) _) j (Nat.le_of_succ_le_succ hj)
      filter_upwards with u
      rw [show wall k c b (i+2) u = deriv (wall k c b i) u -
        (c + deriv b u) * wall k c b (i+1) u + k * wall k c b i u from rfl]
      ring

/-- One entire spatial Taylor series at contact determines the time derivatives
of the log boundary at this same time by field operations. -/
theorem recover (hb : AnalyticAt ℝ b t) (hk : (k : ℂ) ∈ K) (hc : (c : ℂ) ∈ K)
    (hn : wall k c b 2 t - wall k c b 1 t ≠ 0)
    (hw : ∀ i, Complex.ofReal (wall k c b i t) ∈ K) (n : ℕ) :
    Complex.ofReal (iteratedDeriv (n+1) b t) ∈ K := by
  rw [iteratedDeriv_succ']
  exact speed_in_field hb hk hc hn (wall_in_field hb hk hc hn hw n) n le_rfl

end
end AmericanPutConvexity.Price
