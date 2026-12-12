import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Coefficients of the formal logarithm of a stock series

The coefficient of degree n in the logarithmic derivative uses only
stock coefficients of degrees at most n+1 and division by the initial
stock value. Recovering the logarithm adds division by a positive integer.
-/

namespace AmericanPutConvexity.Hyper

open PowerSeries

variable {a b : PowerSeries ℂ}


/-- Recover all logarithmic coefficients over the same intermediate field. -/
theorem coeff_mem_of_stock (ha : coeff 0 a = 0) (hb : coeff 0 b ≠ 0)
    (h : derivative ℂ b = b * derivative ℂ a) (K : IntermediateField ℚ ℂ)
    (hf : ∀ n, coeff n b ∈ K) : ∀ n, coeff n a ∈ K := by
  have hmem : ∀ n, coeff n (derivative ℂ a) ∈ K := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hf' : coeff n (derivative ℂ b) ∈ K := by
        rw [coeff_derivative]
        exact K.mul_mem (hf _) (K.add_mem (K.natCast_mem _) K.one_mem)
      -- Isolate the only term involving the unknown coefficient of degree n.
      let f := fun ij : ℕ × ℕ => coeff ij.1 b * coeff ij.2 (derivative ℂ a)
      let s := Finset.antidiagonal n
      have h0 : (0, n) ∈ s := by simp [s]
      have hsub : (∑ ij ∈ s.erase (0, n), f ij) ∈ K := by
        refine K.sum_mem ?_
        rintro ⟨i, j⟩ hij
        obtain ⟨hne, hsum⟩ := Finset.mem_erase.mp hij
        have he : i + j = n := Finset.mem_antidiagonal.mp hsum
        simp only [ne_eq, Prod.mk.injEq] at hne
        exact K.mul_mem (hf i) (ih j (by omega))
      have hc := congrArg (coeff n) h
      rw [coeff_mul, ← Finset.add_sum_erase s f h0] at hc
      have hd := K.sub_mem hf' hsub
      rw [hc, add_sub_cancel_right] at hd
      change coeff 0 b * coeff n (derivative ℂ a) ∈ K at hd
      simpa only [mul_div_cancel_left₀ _ hb] using K.div_mem hd (hf 0)
  intro n
  cases n with
  | zero =>
    rw [ha]
    exact K.zero_mem
  | succ m =>
    have ht := hmem m
    rw [coeff_derivative] at ht
    have hn : (m : ℂ) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr m.succ_ne_zero
    simpa only [mul_div_cancel_right₀ _ hn] using
      K.div_mem ht (K.add_mem (K.natCast_mem m) K.one_mem)

/-- Finitely many field generators for the stock coefficients also suffice for the log. -/
theorem stock_coeff_field (ha : coeff 0 a = 0) (hb : coeff 0 b ≠ 0)
    (h : derivative ℂ b = b * derivative ℂ a)
    (hf : ∃ S : Finset ℂ, ∀ n, coeff n b ∈ IntermediateField.adjoin ℚ (S : Set ℂ)) :
    ∃ S : Finset ℂ, ∀ n, coeff n a ∈ IntermediateField.adjoin ℚ (S : Set ℂ) := by
  obtain ⟨S, hS⟩ := hf
  exact ⟨S, coeff_mem_of_stock ha hb h _ hS⟩

/-- The normalized stock series obtained by taking the formal exponential. -/
noncomputable def stockSeries (a : PowerSeries ℂ) : PowerSeries ℂ :=
  subst a (exp ℂ)

theorem stockSeries_coeff_zero (ha : coeff 0 a = 0) :
    coeff 0 (stockSeries a) = 1 := by
  rw [coeff_zero_eq_constantCoeff] at ha ⊢
  have hh := HasSubst.of_constantCoeff_zero' ha
  have h := constantCoeff_subst_eq_zero (a := a) ha (exp ℂ - 1)
    (by rw [map_sub, constantCoeff_exp, map_one, sub_self])
  rw [← coe_substAlgHom hh, map_sub, map_one, map_sub, map_one, sub_eq_zero,
    coe_substAlgHom hh] at h
  exact h

theorem stockSeries_derivative (ha : coeff 0 a = 0) :
    derivative ℂ (stockSeries a) = stockSeries a * derivative ℂ a := by
  rw [coeff_zero_eq_constantCoeff] at ha
  unfold stockSeries
  rw [derivative_subst ℂ (HasSubst.of_constantCoeff_zero' ha), derivative_exp]

theorem exists_stock_series (ha : coeff 0 a = 0) :
    ∃ b : PowerSeries ℂ, coeff 0 b = 1 ∧ derivative ℂ b = b * derivative ℂ a :=
  ⟨stockSeries a, stockSeries_coeff_zero ha, stockSeries_derivative ha⟩

end AmericanPutConvexity.Hyper
