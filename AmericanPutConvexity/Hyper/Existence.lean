import AmericanPutConvexity.Hyper.Definitions
import Mathlib.Analysis.Real.Sqrt

/-!
# Existence of the formal jump series

For n ≥ 2, all nonlinear terms of the recurrence use coefficients
of strictly smaller degree. This allows one to generate the series
without making any existence assumption about a price transform.
-/

namespace AmericanPutConvexity.Hyper

open PowerSeries

/-- Upper lateral branch of the square root of 1 - n, including
the unused initial entries. -/
noncomputable def canonicalRoot : ℕ → ℂ
  | 0 => 1
  | j + 1 => Complex.I * (Real.sqrt j : ℂ)

theorem canonicalRoot_sq (j : ℕ) : canonicalRoot j ^ 2 = 1 - (j : ℂ) := by
  cases j with
  | zero => simp [canonicalRoot]
  | succ n =>
    rw [canonicalRoot, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast, Nat.cast_succ,
      neg_one_mul, add_comm (n : ℂ), sub_add_cancel_left]

private theorem coeff_pow_agree {n : ℕ} {a b : PowerSeries ℂ} (m : ℕ)
    (h : ∀ i ≤ n, coeff i a = coeff i b) :
    coeff n (a ^ m) = coeff n (b ^ m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl ?_
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    rw [ih (n := ij.1) (fun i hi => h i (by omega)), h ij.2 (by omega)]

/-- Strict causality of nonlinear terms in a series with zero constant term. -/
theorem coeff_nonlinear_agree {n m : ℕ} {a b : PowerSeries ℂ}
    (ha : coeff 0 a = 0) (hb : coeff 0 b = 0)
    (h : ∀ i < n, coeff i a = coeff i b) (hm : 2 ≤ m) :
    coeff n (a ^ m) = coeff n (b ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [pow_succ, pow_succ b, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  by_cases h₁ : ij.1 = 0
  · rw [h₁, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      map_pow constantCoeff, map_pow constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply b, ha, hb, zero_pow (Nat.succ_ne_zero k),
      zero_mul, zero_mul]
  by_cases h₂ : ij.2 = 0
  · rw [h₂, ha, hb, mul_zero, mul_zero]
  rw [coeff_pow_agree (a := a) (b := b) (n := ij.1) (k+1) (fun i hi => h i (by omega)),
    h ij.2 (by omega)]

/-- Explicit triangular recursion. Only coefficients below n
are supplied to the nonlinear terms at degree n. -/
noncomputable def cutCoeff (v γ : ℂ) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then 1 else
    -∑ m ∈ Finset.Icc 2 n,
      q γ (-v + v * u n) m *
        coeff n ((PowerSeries.mk fun j => if _h : j < n then cutCoeff v γ u j else 0) ^ m)
termination_by n

/-- The normalized formal series with all coefficients given by recursion. -/
noncomputable def cutSeries (v γ : ℂ) (u : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (cutCoeff v γ u)

theorem cutSeries_recurrence (v γ : ℂ) (u : ℕ → ℂ)
    (hv : v ≠ 0) (hsv : star v = v) (hsg : star γ = γ)
    (hu : ∀ j, u j ^ 2 = 1 - (j : ℂ)) :
    CutRecurrence v γ u (cutSeries v γ u) := by
  have h0 : coeff 0 (cutSeries v γ u) = 0 := by
    rw [cutSeries, coeff_mk, cutCoeff, if_pos rfl]
  have h1 : coeff 1 (cutSeries v γ u) = 1 := by
    rw [cutSeries, coeff_mk, cutCoeff, if_neg one_ne_zero, if_pos rfl]
  refine ⟨h0, h1, hu, hv, hsv, hsg, ?_⟩
  intro n hn
  have hs : coeff n (cutSeries v γ u) =
      -∑ m ∈ Finset.Icc 2 n, q γ (-v + v * u n) m *
        coeff n ((PowerSeries.mk fun j => if j < n then cutCoeff v γ u j else 0) ^ m) := by
    rw [cutSeries, coeff_mk, cutCoeff, if_neg (show n ≠ 0 by omega),
      if_neg (show n ≠ 1 by omega)]
    simp only [dite_eq_ite]
  rw [hs, neg_add_eq_zero]
  refine Finset.sum_congr rfl ?_
  intro m hm
  congr 1
  apply coeff_nonlinear_agree _ h0 _ (Finset.mem_Icc.mp hm).1
  · rw [coeff_mk, if_pos (show 0 < n by omega), cutCoeff, if_pos rfl]
  · intro i hi
    rw [coeff_mk, if_pos hi, cutSeries, coeff_mk]

theorem CutRecurrence.unique {v γ : ℂ} {u : ℕ → ℂ} {a b : PowerSeries ℂ}
    (ha : CutRecurrence v γ u a) (hb : CutRecurrence v γ u b) : a = b := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · rw [h0, ha.zero, hb.zero]
    by_cases h1 : n = 1
    · rw [h1, ha.one, hb.one]
    have hn : 2 ≤ n := by omega
    rw [eq_neg_of_add_eq_zero_left (ha.step n hn), eq_neg_of_add_eq_zero_left (hb.step n hn)]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [coeff_nonlinear_agree ha.zero hb.zero ih (Finset.mem_Icc.mp hm).1]

theorem cutRecurrence_existsUnique (v γ : ℂ) (u : ℕ → ℂ)
    (hv : v ≠ 0) (hsv : star v = v) (hsg : star γ = γ)
    (hu : ∀ j, u j ^ 2 = 1 - (j : ℂ)) :
    ∃! a, CutRecurrence v γ u a :=
  let h := cutSeries_recurrence v γ u hv hsv hsg hu
  ⟨cutSeries v γ u, h, fun _ h' => h'.unique h⟩

/-- The branch in (H1) admits a unique solution for every positive
speed and every real target-shape parameter. -/
theorem canonicalCutRecurrence (v γ : ℝ) (hv : 0 < v) :
    ∃! a, CutRecurrence v γ canonicalRoot a :=
  cutRecurrence_existsUnique v γ canonicalRoot
    (Complex.ofReal_ne_zero.mpr hv.ne') (by simp) (by simp) canonicalRoot_sq

end AmericanPutConvexity.Hyper
