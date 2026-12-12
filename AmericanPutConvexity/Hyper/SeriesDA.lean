import AmericanPutConvexity.Hyper.FiniteField
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Differential algebraicity and coefficient fields

This extends the Euler-polynomial result to an arbitrary algebraic
differential equation with polynomial coefficients in the formal variable.
The characteristic-zero falling factorials account for ordinary derivatives.
-/

namespace AmericanPutConvexity.Hyper

open Filter
noncomputable section
variable {m : ℕ}

/-- A polynomial in the formal variable and the first m jets. The zero
index is time, and the successor of j is derivative j of the series. -/
def ordinaryJets (a : PowerSeries ℂ) : Fin (m+1) → PowerSeries ℂ :=
  Fin.cases PowerSeries.X (fun i : Fin m => (PowerSeries.derivative ℂ)^[i.val] a)

open MvPolynomial in
private theorem d_eval (P : MvPolynomial (Fin m) ℂ) (x : Fin m → PowerSeries ℂ) :
    PowerSeries.derivative ℂ (aeval x P) =
    ∑ i, aeval x (pderiv i P) * PowerSeries.derivative ℂ (x i) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, Derivation.map_algebraMap]
    simp
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P i hP =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hP, pderiv_X,
      Pi.single_apply, map_add, add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        simp [Ne.symm hne]
      · simp
    · apply Finset.sum_congr rfl
      intros
      ring

open MvPolynomial in
private theorem nonsingular_ordinary (x : Fin (m+1) → PowerSeries ℂ) (hx : x 0 = PowerSeries.X)
    (Q : MvPolynomial (Fin (m+1)) ℂ) (hQ : Q ≠ 0) (he : aeval x Q = 0) :
    ∃ P : MvPolynomial (Fin (m+1)) ℂ,
      aeval x P = 0 ∧ ∃ j : Fin m, aeval x (pderiv j.succ P) ≠ 0 := by
  have hdeg : Q.totalDegree ≠ 0 := by
    intro h
    have hh := totalDegree_eq_zero_iff_eq_C.mp h
    conv_lhs at he => rw [hh, aeval_C, PowerSeries.algebraMap_apply]
    have hz := congrArg PowerSeries.constantCoeff he
    simp at hz
    exact hQ (hh.trans (by rw [hz, map_zero]))
  obtain ⟨i, hP, hlt⟩ := partial_exists Q hdeg
  by_cases hi : aeval x (pderiv i Q) = 0
  · exact nonsingular_ordinary x hx (pderiv i Q) hP hi
  · refine ⟨Q, he, ?_⟩
    by_contra! hall
    have hd := d_eval Q x
    rw [he, map_zero, Fin.sum_univ_succ, hx, PowerSeries.derivative_X, mul_one] at hd
    have hz : aeval x (pderiv 0 Q) = 0 := by simpa [hall] using hd.symm
    revert hi
    exact Fin.cases (motive := fun j => ¬ aeval x (pderiv j Q) = 0 → False)
      (fun h => h hz) (fun j h => h (hall j)) i
termination_by Q.totalDegree

private theorem coeff_iterated_derivative (a : PowerSeries ℂ) (l j : ℕ) :
    PowerSeries.coeff l ((PowerSeries.derivative ℂ)^[j] a) =
    ((l+j).descFactorial j : ℂ) * PowerSeries.coeff (l+j) a := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih,
      Nat.descFactorial_succ, show l+1+j = l+j.succ by omega,
      show l+j.succ-j = l+1 by omega]
    push_cast
    ring

private theorem eventually_falling_nonzero (c : Fin m → ℂ) (hc : ∃ i, c i ≠ 0) :
    ∀ᶠ n : ℕ in atTop, (∑ i : Fin m, c i * (n.descFactorial i.val : ℂ)) ≠ 0 := by
  classical
  let T := Finset.univ.filter fun i => c i ≠ 0
  have ht : T.Nonempty := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i := T.min' ht
  let R : Polynomial ℂ := ∑ j : Fin m, Polynomial.C (c j) * descPochhammer ℂ j.val
  have h_eval (n : ℕ) : Polynomial.eval (n : ℂ) R =
      ∑ j : Fin m, c j * (n.descFactorial j.val : ℂ) := by
    unfold R
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
  have hR : R ≠ 0 := by
    have hne : Polynomial.eval (i.val : ℂ) R ≠ 0 := by
      rw [h_eval, Finset.sum_eq_single i]
      · have hi : c i ≠ 0 := (Finset.mem_filter.mp (T.min'_mem ht)).2
        rw [Nat.descFactorial_self]
        exact mul_ne_zero hi (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      · intro j _ hji
        by_cases hj : c j = 0
        · rw [hj, zero_mul]
        have hij : i ≤ j := T.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        rw [Nat.descFactorial_of_lt (show i.val < j.val from lt_of_le_of_ne hij (fun h => hji (Fin.ext h.symm))),
          Nat.cast_zero, mul_zero]
      · simp
    exact fun h => hne (by rw [h, Polynomial.eval_zero])
  have fin : {n : ℕ | R.IsRoot (n : ℂ)}.Finite :=
    (Polynomial.finite_setOf_isRoot hR).preimage
      (Set.injOn_of_injective (Nat.cast_injective (R := ℂ)))
  obtain ⟨N, hN⟩ := fin.bddAbove
  refine eventually_atTop.mpr ⟨N+1, fun n hn he => ?_⟩
  have hroot : R.IsRoot (n : ℂ) := (h_eval n).trans he
  exact absurd (hN (show n ∈ {j : ℕ | R.IsRoot (j : ℂ)} from hroot)) (by omega)

open PowerSeries in
private theorem jet_high_difference (a : PowerSeries ℂ) (n i : ℕ) (hi : i ≤ n) :
    let a' := PowerSeries.mk fun l => if l < n then coeff l a else 0
    ∃ g : PowerSeries ℂ, ((derivative ℂ)^[i] a' - (derivative ℂ)^[i] a) = X^(n-i) * g ∧
      coeff 0 g = -((n.descFactorial i : ℂ) * coeff n a) := by
  intro a'
  have hd : (X : PowerSeries ℂ) ^ (n-i) ∣
      ((derivative ℂ)^[i] a' - (derivative ℂ)^[i] a) := by
    rw [X_pow_dvd_iff]
    intro l hl
    rw [map_sub, coeff_iterated_derivative, coeff_iterated_derivative]
    simp [a', show l+i < n by omega]
  obtain ⟨g,hg⟩ := hd
  refine ⟨g,hg,?_⟩
  rw [← coeff_X_pow_mul g (n-i) 0, ← hg, map_sub, coeff_iterated_derivative,
    coeff_iterated_derivative, zero_add, Nat.sub_add_cancel hi]
  simp [a']

open PowerSeries in
private theorem linear_jet (u v : PowerSeries ℂ) {b i n : ℕ} (hi : i ≤ m) (hn : m ≤ n)
    (hu : ∀ l < b, coeff l (X^(m-i) * u) = 0)
    (g : PowerSeries ℂ) (hg : v = X^(n-i) * g) :
    coeff (b+(n-m)) (u * v) = coeff b (X^(m-i) * u) * coeff 0 g := by
  rw [hg, show n-i = (n-m)+(m-i) by omega, pow_add, show
      u * (X^(n-m) * X^(m-i) * g) = X^(n-m) * (X^(m-i) * u * g) by ring,
      coeff_X_pow_mul]
  exact coeff_linear_term _ _ (n:=0) hu (by simp)

open PowerSeries in
private theorem ordinary_linearization (P : MvPolynomial (Fin (m+1)) ℂ)
    (a : PowerSeries ℂ) (b n : ℕ) (hn : m+b < n)
    (h : ∀ l < b, ∀ i : Fin m,
      coeff l (X^(m-i.val) * MvPolynomial.aeval (ordinaryJets a) (P.pderiv i.succ)) = 0)
    (hp : MvPolynomial.aeval (ordinaryJets a) P = 0) :
    let a' := PowerSeries.mk fun l => if l < n then coeff l a else 0
    coeff (b+(n-m)) (MvPolynomial.aeval (ordinaryJets a') P) =
      -((∑ i : Fin m,
       coeff b (X^(m-i.val) * MvPolynomial.aeval (ordinaryJets a) (P.pderiv i.succ)) *
       (n.descFactorial i.val : ℂ)) * coeff n a) := by
  intro a'
  let x : Fin (m+1) → PowerSeries ℂ := ordinaryJets a
  let y : Fin (m+1) → PowerSeries ℂ := ordinaryJets a'
  have hd : ∀ i : Fin m, ∃ g : PowerSeries ℂ, y i.succ - x i.succ = X^(n-i.val)*g ∧
      coeff 0 g = -((n.descFactorial i.val : ℂ) * coeff n a) := by
    intro i
    simpa only [x, y, ordinaryJets, Fin.cases_succ, a'] using
      jet_high_difference a n i.val (by omega)
  have h0 : y 0 - x 0 = 0 := by simp [x, y, ordinaryJets]
  have hdiv : ∀ i, (X : PowerSeries ℂ) ^ (n-m) ∣ y i - x i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h0]
      exact dvd_zero _
    · obtain ⟨g, hg, _⟩ := hd j
      rw [hg]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have ht := (eval_taylor x y _ hdiv P).2
  rw [← pow_add, X_pow_dvd_iff] at ht
  have he := ht (b+(n-m)) (by omega)
  rw [show MvPolynomial.aeval x P = 0 from hp, sub_zero, map_sub, sub_eq_zero, map_sum,
    Fin.sum_univ_succ] at he
  simp only [h0, mul_zero, map_zero, zero_add] at he
  rw [he, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨g, hg, hg0⟩ := hd i
  rw [linear_jet _ _ (i:=i.val) (m:=m) (by omega) (by omega) (fun l hl => h l hl i)
    g hg, hg0]
  ring

/-- Every ordinary algebraic differential relation with polynomial time
dependence forces finite generation of the coefficient field. No separant
hypothesis or regularity assumption on the formal solution is needed. -/
theorem finite_coeff_field_ordinary (Q : MvPolynomial (Fin (m+1)) ℂ) (a : PowerSeries ℂ)
    (hQ : Q ≠ 0) (h : MvPolynomial.aeval (ordinaryJets a) Q = 0) :
    ∃ S : Finset ℂ, ∀ n, PowerSeries.coeff n a ∈ IntermediateField.adjoin ℚ (S : Set ℂ) := by
  classical
  let x : Fin (m+1) → PowerSeries ℂ := ordinaryJets a
  obtain ⟨P, hP, i, hi⟩ := nonsingular_ordinary x (by simp [x, ordinaryJets]) Q hQ h
  let L : Fin m → PowerSeries ℂ := fun j =>
    PowerSeries.X ^ (m-j.val) * MvPolynomial.aeval x (P.pderiv j.succ)
  have hw : ∃ b : ℕ, ∃ j, PowerSeries.coeff b (L j) ≠ 0 := by
    by_contra! hneg
    have hz : L i = 0 := PowerSeries.ext fun n => (hneg n i).trans (map_zero _).symm
    exact (mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) hi) hz
  let b := Nat.find hw
  let c : Fin m → ℂ := fun j => PowerSeries.coeff b (L j)
  have hb : ∀ l < b, ∀ j, PowerSeries.coeff l (L j) = 0 := by
    intro l hl j
    by_contra hlj
    exact Nat.find_min hw hl ⟨j, hlj⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_falling_nonzero c (Nat.find_spec hw))
  obtain ⟨S, hS⟩ := eval_field P
  let N := b + m + N₀ + 1
  let T := S ∪ Finset.univ.image c ∪ (Finset.range N).image (fun n => PowerSeries.coeff n a)
  let K := IntermediateField.adjoin ℚ (T : Set ℂ)
  have hK : ∀ z ∈ T, z ∈ K := fun _ hz => IntermediateField.subset_adjoin _ _ hz
  refine ⟨T, ?_⟩
  intro n
  change PowerSeries.coeff n a ∈ K
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N
    · exact hK _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_range.mpr hn)))
    have hbig : m + b < n ∧ N₀ ≤ n := by unfold N at hn; omega
    let a' := PowerSeries.mk fun l => if l < n then PowerSeries.coeff l a else 0
    have hyK : ∀ j : Fin (m+1), ∀ l, PowerSeries.coeff l (ordinaryJets a' j) ∈ K := by
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · intro l
        simp only [ordinaryJets, Fin.cases_zero, PowerSeries.coeff_X]
        split
        · exact K.one_mem
        · exact K.zero_mem
      · intro l
        simp only [ordinaryJets, Fin.cases_succ, coeff_iterated_derivative, a', PowerSeries.coeff_mk]
        exact K.mul_mem (K.natCast_mem _) (by
          split
          · next hl => exact ih _ hl
          · exact K.zero_mem)
    have heK := hS K (fun _ hz => hK _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hz))) _ hyK (b+(n-m))
    have he := ordinary_linearization P a b n hbig.left hb hP
    rw [he, neg_mem_iff] at heK
    let R := ∑ j : Fin m, c j * (n.descFactorial j.val : ℂ)
    have hRK : R ∈ K := K.sum_mem (fun j _ => K.mul_mem
      (hK _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_univ j))))) (K.natCast_mem _))
    have hne : R ≠ 0 := hN₀ n hbig.right
    change R * PowerSeries.coeff n a ∈ K at heK
    simpa only [mul_div_cancel_left₀ _ hne] using K.div_mem heK hRK

end

end AmericanPutConvexity.Hyper

