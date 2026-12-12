import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic

namespace AmericanPutConvexity.Hyper

open Filter Asymptotics Polynomial Bornology
open scoped Topology

private theorem normalized_exp_poly (r : ℝ) (hr : 0 ≤ r) (d : ℕ) (P : Polynomial ℂ)
    (hd : r = 1 → P.natDegree = d) (hle : r ≤ 1) :
    Tendsto (fun n : ℕ => (r : ℂ)^n / (n : ℂ)^d * P.eval (n : ℂ))
      atTop (𝓝 (if r = 1 then P.leadingCoeff else 0)) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (isEquivalent_cobounded_leading_monomial (P := P)).comp_tendsto hcast
  let g := fun n : ℕ => (r : ℂ)^n / (n : ℂ)^d
  apply ((IsEquivalent.refl (u := g)).mul hp.symm).tendsto_nhds
  change Tendsto (fun n : ℕ => (r : ℂ)^n / (n : ℂ)^d *
    (P.leadingCoeff * (n : ℂ)^P.natDegree)) _ _
  rcases hle.eq_or_lt with he | hlt
  · rw [hd he, if_pos he]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [he, Complex.ofReal_one, one_pow, mul_left_comm, one_div,
      inv_mul_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr hn.ne')), mul_one]
  rw [if_neg hlt.ne]
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one P.natDegree hr hlt).const_mul
    ‖P.leadingCoeff‖
  rw [mul_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg hr, Complex.norm_natCast]
  calc
    _ ≤ r^n * (‖P.leadingCoeff‖ * (n : ℝ)^P.natDegree) :=
      mul_le_mul_of_nonneg_right (div_le_self (pow_nonneg hr _)
        (one_le_pow₀ (by exact_mod_cast hn))) (by positivity)
    _ = _ := by ring


/-- Among the nonzero coefficient polynomials, the largest positive base
dominates after normalization by its exponential and leading power. -/
theorem exp_poly_eventually_ne_zero {m : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hinj : Function.Injective b) (P : Fin m → Polynomial ℂ) (hP : ∃ i, P i ≠ 0) :
    ∀ᶠ n : ℕ in atTop, (∑ i, (b i : ℂ)^n * (P i).eval (n : ℂ)) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := hP
  let s := Finset.univ.filter fun i => P i ≠ 0
  have hmem (j) : j ∈ s ↔ P j ≠ 0 := by simp [s]
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image b ⟨i, (hmem i).mpr hi⟩
  let d := (P k).natDegree
  let term := fun (j : Fin m) (n : ℕ) =>
    ((b j / b k : ℝ) : ℂ)^n / (n : ℂ)^d * (P j).eval (n : ℂ)
  have heq (j : Fin m) : b j / b k = 1 ↔ j = k :=
    (div_eq_one_iff_eq (hb k).ne').trans hinj.eq_iff
  have hterm (j : Fin m) (_ : j ∈ Finset.univ) :
      Tendsto (term j) atTop (𝓝 (if j = k then (P j).leadingCoeff else 0)) := by
    by_cases hj : P j = 0
    · simp [term, hj]
    have hle : b j / b k ≤ 1 := (div_le_one (hb k)).mpr (hmax j ((hmem j).mpr hj))
    have hd (h : b j / b k = 1) : (P j).natDegree = d := by rw [(heq j).mp h]
    simpa only [heq, term] using
      normalized_exp_poly _ (div_pos (hb j) (hb k)).le d (P j) hd hle
  have hsum := tendsto_finsetSum (f := term)
    (a := fun j => if j = k then (P j).leadingCoeff else 0) Finset.univ hterm
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hsum
  filter_upwards [hsum.eventually_ne (leadingCoeff_ne_zero.mpr ((hmem k).mp hk))]
    with n hn
  intro hzero
  apply hn
  calc
    _ = ((b k : ℂ)^n)⁻¹ * ((n : ℂ)^d)⁻¹ *
        (∑ j, (b j : ℂ)^n * (P j).eval (n : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [term, Complex.ofReal_div, div_pow]
      simp only [div_eq_mul_inv]
      ring
    _ = 0 := by rw [hzero, mul_zero]

/-- Coefficient-array version, including the case of trailing zero coefficients. -/
theorem exp_poly_eventually_ne_zero_fin {m q : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hinj : Function.Injective b) (P : Fin m → Fin q → ℂ) (hP : ∃ i j, P i j ≠ 0) :
    ∀ᶠ n : ℕ in atTop, (∑ i, (b i : ℂ)^n * (∑ j, P i j * (n : ℂ)^j.val)) ≠ 0 := by
  let Q := fun i => ∑ j, Polynomial.monomial j.val (P i j)
  obtain ⟨i, j, hij⟩ := hP
  have hi : Q i ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff j.val) hz
    simp only [Q, finsetSum_coeff, coeff_monomial, Fin.val_inj, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, coeff_zero] at hc
    exact hij hc
  simpa only [Q, eval_finsetSum, eval_monomial] using
    exp_poly_eventually_ne_zero b hb hinj Q ⟨i, hi⟩

end AmericanPutConvexity.Hyper
