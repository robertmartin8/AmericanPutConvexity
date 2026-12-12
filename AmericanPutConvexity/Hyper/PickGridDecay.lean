import AmericanPutConvexity.Hyper.PickGridData
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Escape of the weights at fixed grid indices

At fixed order j, each sample entering the difference is taken at a
maturity at least n-1 once n ≥ j and n > 0. Exponential decay there
dominates both the difference and the polynomial binomial factor.
-/

namespace AmericanPutConvexity.Hyper

open Filter Geometry
open scoped Topology

private theorem grid_diff_tail {u : ℕ → ℝ} {M : ℝ} {r : ℕ}
    (h : ∀ i : ℕ, r ≤ i → |u i| ≤ M) (j i : ℕ) (hi : r ≤ i) :
    |gridDiff j u i| ≤ 2^j * M := by
  induction j generalizing i with
  | zero => simpa only [gridDiff, pow_zero, one_mul] using h i hi
  | succ j ih =>
    rw [gridDiff, pow_succ]
    apply (abs_sub _ _).trans
    exact (add_le_add (ih i hi) (ih (i+1) (by omega))).trans_eq (by ring)

theorem grid_weight_zero {f : ℝ → ℝ} {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hf : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-a*x)) (j : ℕ) :
    Tendsto (fun n => gridWeight (gridValues f n) (n^2) j) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ =>
      ((n:ℝ)^(2*j) * Real.exp (-a*n)) * (2^j * C * Real.exp a)) atTop (𝓝 0) := by
    have hz := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2*j : ℕ)) a ha).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, Real.rpow_natCast, zero_mul] using
      hz.mul_const (2^j * C * Real.exp a)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop j, eventually_gt_atTop (0 : ℕ)] with n hj hn
  have hn' : 0 < (n:ℝ) := by positivity
  have hnj : j ≤ n^2 := hj.trans (Nat.le_self_pow (by decide) n)
  have htail (i : ℕ) (hi : n^2-j ≤ i) :
      |gridValues f n i| ≤ C * Real.exp (-a*((n:ℝ)-1)) := by
    have hmn : (n:ℝ)-1 ≤ (i:ℝ) / n := by
      have hi' : ((n^2-j:ℕ):ℝ) ≤ i := by exact_mod_cast hi
      rw [Nat.cast_sub hnj, Nat.cast_pow] at hi'
      have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
      apply (le_div_iff₀ hn').mpr
      nlinarith
    exact (hf _ (by positivity : 0 ≤ (i:ℝ)/n)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hmn (neg_nonpos.mpr ha.le))) hC)
  have hdiff := grid_diff_tail htail j (n^2-j) le_rfl
  have hchoose : (((n^2).choose j : ℕ):ℝ) ≤ ((n:ℝ)^2)^j := by
    exact_mod_cast Nat.choose_le_pow (n^2) j
  simp only [Function.comp_apply, gridWeight, abs_mul, Nat.abs_cast]
  apply (mul_le_mul hchoose hdiff (abs_nonneg _) (by positivity)).trans_eq
  rw [← pow_mul, show -a*((n:ℝ)-1) = -a*n + a by ring, Real.exp_add]
  ring

end AmericanPutConvexity.Hyper
