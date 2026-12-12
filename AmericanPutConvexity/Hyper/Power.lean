import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Triangular support in powers of a normalized formal series

The threshold recursion uses a series with constant term zero and linear term one.
Removing one factor of X in each copy keeps the coefficient bounds explicit.
-/

namespace AmericanPutConvexity.Hyper

open PowerSeries

variable {a : PowerSeries ℂ} {n m p : ℕ}

private noncomputable def tailSeries (a : PowerSeries ℂ) : PowerSeries ℂ :=
  mk fun j => coeff (j + 1) a

private theorem tail_coeff (a : PowerSeries ℂ) (j : ℕ) :
    coeff j (tailSeries a) = coeff (j + 1) a :=
  coeff_mk _ _

private theorem tail_const (h1 : coeff 1 a = 1) :
    constantCoeff (tailSeries a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, tail_coeff, zero_add, h1]

private theorem strip_X (h0 : coeff 0 a = 0) (d m : ℕ) :
    coeff (d + m) (a ^ m) = coeff d ((tailSeries a) ^ m) := by
  have ha : a = tailSeries a * X := by
    have he := eq_shift_mul_X_add_const a
    rw [← coeff_zero_eq_constantCoeff_apply, h0, map_zero, add_zero] at he
    exact he
  calc
    _ = coeff (d + m) ((tailSeries a * X) ^ m) :=
      congrArg (fun b => coeff (d + m) (b ^ m)) ha
    _ = _ := by rw [mul_pow, coeff_mul_X_pow]

/-- The leading term of every power has coefficient one. -/
theorem coeff_diag (h0 : coeff 0 a = 0) (h1 : coeff 1 a = 1) (n : ℕ) :
    coeff n (a ^ n) = 1 := by
  have he := strip_X h0 0 n
  rw [zero_add, coeff_zero_eq_constantCoeff_apply, map_pow constantCoeff,
      tail_const h1, one_pow] at he
  exact he

/-- The next term selects the quadratic coefficient in one of the factors. -/
theorem coeff_next (h0 : coeff 0 a = 0) (h1 : coeff 1 a = 1) (n : ℕ) :
    coeff (n + 1) (a ^ n) = (n : ℂ) * coeff 2 a := by
  rw [Nat.add_comm, strip_X h0, coeff_one_pow, tail_const h1, one_pow, mul_one, tail_coeff]

private theorem pow_mem_aux (S : Subring ℂ) (a : PowerSeries ℂ) (m d : ℕ)
    (hs : ∀ j, j ≤ d → coeff j a ∈ S) :
    coeff d (a ^ m) ∈ S := by
  induction m generalizing d with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · exact S.one_mem
    · exact S.zero_mem
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    apply S.sum_mem
    intro ij hij
    have ht := Finset.mem_antidiagonal.mp hij
    exact S.mul_mem (ih _ (fun j hj => hs _ (by omega))) (hs _ (by omega))

/-- For a series with vanishing constant term, the degree n coefficient in its
m-th power only needs input coefficients through degree n+1-m. -/
theorem coeff_pow_mem (S : Subring ℂ) (h0 : coeff 0 a = 0)
    (_hm : 1 ≤ m) (hmn : m ≤ n)
    (hs : ∀ j, j ≤ n + 1 - m → coeff j a ∈ S) :
    coeff n (a ^ m) ∈ S := by
  have hd : n = n - m + m := by omega
  rw [hd, strip_X h0]
  apply pow_mem_aux
  intro j hj
  rw [tail_coeff]
  exact hs _ (by omega)

/-- The degree p+1 term in the square is twice the degree p coefficient
plus a contribution using strictly earlier coefficients. -/
theorem coeff_sq_sub_mem (S : Subring ℂ) (h0 : coeff 0 a = 0) (h1 : coeff 1 a = 1)
    (hp : 3 ≤ p) (hs : ∀ j, j < p → coeff j a ∈ S) :
    coeff (p + 1) (a ^ 2) - 2 * coeff p a ∈ S := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  rw [show k + 3 + 1 = k + 2 + 2 by omega, strip_X h0, pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [tail_coeff, Nat.zero_add, h1, one_mul, mul_one]
  rw [← add_assoc, ← two_mul, add_sub_cancel_left]
  apply S.sum_mem
  intro ij hij
  have ht := Finset.mem_antidiagonal.mp hij
  exact S.mul_mem (hs _ (by omega)) (hs _ (by omega))

end AmericanPutConvexity.Hyper
