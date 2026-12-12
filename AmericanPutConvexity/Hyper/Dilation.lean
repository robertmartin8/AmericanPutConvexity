import AmericanPutConvexity.Hyper.DilationField
import AmericanPutConvexity.Hyper.ExpPoly
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Algebraic independence of Euler jets at distinct positive dilations

The added index zero is the series variable. Passing to the fraction
field will then give independence over the rational functions in it.
-/

namespace AmericanPutConvexity.Hyper

open Filter PowerSeries
noncomputable section

variable {m q : ℕ} {a : PowerSeries ℂ}

/-- Entry `(i,j)` is the j-th Euler derivative of `a(bᵢ w)`. -/
def dilatedEulerJets (a : PowerSeries ℂ) (b : Fin m → ℝ) (q : ℕ) :
    Fin m × Fin q → PowerSeries ℂ :=
  fun ij => eulerJet (PowerSeries.rescale (b ij.1 : ℂ) a) ij.2

/-- The variable followed by the dilated jets in lexicographic order. -/
def dilationJets (a : PowerSeries ℂ) (b : Fin m → ℝ) (q : ℕ) :
    Fin (m * q + 1) → PowerSeries ℂ :=
  Fin.cases X (dilatedEulerJets a b q ∘ finProdFinEquiv.symm)

theorem coeff_dilatedEulerJets (a : PowerSeries ℂ) (b : Fin m → ℝ)
    (i : Fin m) (j : Fin q) (n : ℕ) :
    coeff n (dilatedEulerJets a b q (i, j)) =
      ((b i : ℂ) ^ n * (n : ℂ) ^ j.val) * coeff n a := by
  simp only [dilatedEulerJets, eulerJet, coeff_mk, coeff_rescale]
  ring

private def dilationMultiplier (b : Fin m → ℝ) (q : ℕ) (k : Fin (m * q)) (n : ℕ) : ℂ :=
  let ij : Fin m × Fin q := finProdFinEquiv.symm k
  (b ij.1 : ℂ) ^ n * (n : ℂ) ^ ij.2.val

private theorem dilation_eventually_nonzero (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hinj : Function.Injective b) (c : Fin (m * q) → ℂ) (hc : ∃ i, c i ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∑ k, c k * dilationMultiplier b q k n ≠ 0 := by
  let P := fun (i : Fin m) (j : Fin q) => c (finProdFinEquiv (i,j))
  have hP : ∃ i j, P i j ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    exact ⟨i, j, hk⟩
  filter_upwards [exp_poly_eventually_ne_zero_fin b hb hinj P hP] with n hn
  have he : (∑ k, c k * dilationMultiplier b q k n) =
      ∑ i, (b i : ℂ)^n * ∑ j, P i j * (n : ℂ)^j.val := by
    rw [← finProdFinEquiv.sum_comp (fun k => c k * dilationMultiplier b q k n),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [P, dilationMultiplier, Equiv.symm_apply_apply]
    ring
  exact he ▸ hn

/-- Any polynomial relation in the variable and the dilated jets forces
the original series to have a finitely generated coefficient field. -/
theorem finite_coeff_field_dilation (a : PowerSeries ℂ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 < b i) (hinj : Function.Injective b)
    (Q : MvPolynomial (Fin (m * q + 1)) ℂ)
    (hQ : Q ≠ 0) (he : MvPolynomial.aeval (dilationJets a b q) Q = 0) :
    ∃ S : Finset ℂ, ∀ n, coeff n a ∈ IntermediateField.adjoin ℚ (S : Set ℂ) := by
  classical
  refine finite_coeff_field_diagonal a (dilationJets a b q) (by simp [dilationJets])
    (dilationMultiplier b q) ?_ (Finset.univ.image fun i => (b i : ℂ)) ?_
    (dilation_eventually_nonzero b hb hinj) Q hQ he
  · intro k n
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    simpa only [dilationJets, Fin.cases_succ, Function.comp_apply, Equiv.symm_apply_apply,
      dilationMultiplier] using coeff_dilatedEulerJets a b i j n
  · intro K hK k n
    unfold dilationMultiplier
    exact K.mul_mem (pow_mem (hK _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) _)
      (pow_mem (K.natCast_mem n) _)

/-- Algebraic independence of the variable together with all the jets. -/
theorem dilation_independent
    (ha : ∀ S : Finset ℂ, ∃ n, coeff n a ∉ IntermediateField.adjoin ℚ (S : Set ℂ))
    (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) (q : ℕ) :
    AlgebraicIndependent ℂ (dilationJets a b q) := by
  refine algebraicIndependent_iff.mpr ?_
  intro Q he
  by_contra hQ
  obtain ⟨S, hS⟩ := finite_coeff_field_dilation a b hb hinj Q hQ he
  obtain ⟨n, hn⟩ := ha S
  exact hn (hS n)

/-- The canonical embedding of formal series in their field of fractions. -/
def seriesEmbedding : PowerSeries ℂ →ₐ[ℂ] FractionRing (PowerSeries ℂ) :=
  IsScalarTower.toAlgHom ℂ _ _

/-- The rational function field ℂ(w) inside the fraction field of ℂ[[w]]. -/
def seriesRationalField : IntermediateField ℂ (FractionRing (PowerSeries ℂ)) :=
  IntermediateField.adjoin ℂ {seriesEmbedding X}

/-- Algebraic independence of all the dilated Euler jets over ℂ(w). -/
theorem dilatedEulerJets_independent
    (ha : ∀ S : Finset ℂ, ∃ n, coeff n a ∉ IntermediateField.adjoin ℚ (S : Set ℂ))
    (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) (q : ℕ) :
    AlgebraicIndependent seriesRationalField (seriesEmbedding ∘ dilatedEulerJets a b q) := by
  let ι : (Fin m × Fin q) ⊕ Unit → Fin (m * q + 1) :=
    Sum.elim (fun ij => (finProdFinEquiv ij).succ) (fun _ => 0)
  have hi : Function.Injective ι := by
    intro i j h
    cases i <;> cases j
    · exact congrArg Sum.inl (finProdFinEquiv.injective ((Fin.succ_injective _) h))
    · exact (Fin.succ_ne_zero _ h).elim
    · exact (Fin.succ_ne_zero _ h.symm).elim
    · rfl
  have hE : Function.Injective seriesEmbedding :=
    IsFractionRing.injective (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))
  have h := ((dilation_independent ha b hb hinj q).map (f := seriesEmbedding) hE.injOn).comp ι hi
  have he : seriesEmbedding ∘ dilationJets a b q ∘ ι =
      Sum.elim (seriesEmbedding ∘ dilatedEulerJets a b q)
        (fun _ : Unit => seriesEmbedding X) := by
    funext i
    cases i <;> simp [ι, dilationJets]
  have hsum : AlgebraicIndependent ℂ (Sum.elim (seriesEmbedding ∘ dilatedEulerJets a b q)
      (fun _ : Unit => seriesEmbedding X)) := he ▸ h
  have hadj := (AlgebraicIndependent.sumElim_iff.mp hsum).2
  unfold seriesRationalField
  rw [← Set.range_const (ι := Unit) (c := seriesEmbedding X)]
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr hadj

/-- All positive real dilations and all finite Euler orders at once. -/
def allDilatedEulerJets (a : PowerSeries ℂ) : Set.Ioi (0 : ℝ) × ℕ → PowerSeries ℂ :=
  fun ij => eulerJet (PowerSeries.rescale ((ij.1 : ℝ) : ℂ) a)
    (⟨ij.2, Nat.lt_succ_self _⟩ : Fin (ij.2 + 1))

/-- The entire continuum of positive dilations, with all Euler jets, is
algebraically independent over the rational function field. -/
theorem allDilatedEulerJets_independent
    (ha : ∀ S : Finset ℂ, ∃ n, coeff n a ∉ IntermediateField.adjoin ℚ (S : Set ℂ)) :
    AlgebraicIndependent seriesRationalField (seriesEmbedding ∘ allDilatedEulerJets a) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let S := Prod.fst '' t
  letI : Fintype S := (ht.image Prod.fst).fintype
  let e := Fintype.equivFin S
  let b := fun i => ((e.symm i).val : ℝ)
  have hb : ∀ i, 0 < b i := fun i => (e.symm i).val.property
  have hinj : Function.Injective b := by
    intro i j he
    exact e.symm.injective (Subtype.ext (Subtype.ext he))
  obtain ⟨N, hN⟩ := (ht.image Prod.snd).bddAbove
  let fst := fun i : t => (⟨i.val.1, Set.mem_image_of_mem Prod.fst i.property⟩ : S)
  let f := fun i : t => (e (fst i), (⟨i.val.2, Nat.lt_succ_of_le
    (hN (Set.mem_image_of_mem Prod.snd i.property))⟩ : Fin (N+1)))
  have hf : Function.Injective f := by
    intro i j hij
    have h₁ : e (fst i) = e (fst j) := congrArg Prod.fst hij
    have h₂ : i.val.2 = j.val.2 := congrArg (fun x => (Prod.snd x).val) hij
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (e.injective h₁)) h₂)
  have heq : (fun i : t => (seriesEmbedding ∘ allDilatedEulerJets a) i.val) =
      (seriesEmbedding ∘ dilatedEulerJets a b (N+1)) ∘ f := by
    funext i
    simp only [Function.comp_apply, dilatedEulerJets, allDilatedEulerJets, f, b,
      Equiv.symm_apply_apply]
    rfl
  rw [heq]
  exact (dilatedEulerJets_independent ha b hb hinj (N+1)).comp f hf

/-- The coefficientwise definition agrees with iteration of w times
ordinary differentiation after substituting the scaled variable. -/
theorem allDilatedEulerJets_eq_iterate (a : PowerSeries ℂ)
    (b : Set.Ioi (0 : ℝ)) (j : ℕ) :
    allDilatedEulerJets a (b, j) =
      (fun f : PowerSeries ℂ => X * derivative ℂ f)^[j]
        (PowerSeries.rescale ((b : ℝ) : ℂ) a) := by
  induction j with
  | zero =>
    ext n
    simp [allDilatedEulerJets, eulerJet]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    ext n
    cases n with
    | zero =>
      simp only [allDilatedEulerJets, eulerJet, coeff_mk]
      simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative]
      simp only [allDilatedEulerJets, eulerJet, coeff_mk, pow_succ, Nat.cast_succ]
      ring

/-- The algebraically independent family, stated directly in terms of
the iterated Euler differential operator and rescaling. -/
theorem iteratedEulerDilations_independent
    (ha : ∀ S : Finset ℂ, ∃ n, coeff n a ∉ IntermediateField.adjoin ℚ (S : Set ℂ)) :
    AlgebraicIndependent seriesRationalField
      (fun ij : Set.Ioi (0 : ℝ) × ℕ =>
        seriesEmbedding ((fun f : PowerSeries ℂ => X * derivative ℂ f)^[ij.2]
          (PowerSeries.rescale ((ij.1 : ℝ) : ℂ) a))) := by
  have h := allDilatedEulerJets_independent ha
  have hfun : (seriesEmbedding ∘ allDilatedEulerJets a) =
      (fun ij : Set.Ioi (0 : ℝ) × ℕ =>
        seriesEmbedding ((fun f : PowerSeries ℂ => X * derivative ℂ f)^[ij.2]
          (PowerSeries.rescale ((ij.1 : ℝ) : ℂ) a))) := by
    funext ij
    rw [Function.comp_apply, ← allDilatedEulerJets_eq_iterate]
  exact hfun ▸ h

/-- Different triangular changes of the series, each with unit diagonal,
are allowed at different dilations. -/
theorem triangular_dilations
    (ha : ∀ S : Finset ℂ, ∃ n, coeff n a ∉ IntermediateField.adjoin ℚ (S : Set ℂ))
    (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) (q : ℕ)
    (g : Fin m → PowerSeries ℂ)
    (hg : ∀ (i : Fin m) (K : IntermediateField ℚ ℂ) (n : ℕ),
      (∀ j < n, coeff j a ∈ K) → coeff n (g i) - coeff n a ∈ K) :
    AlgebraicIndependent ℂ (fun i : Fin m × Fin q => dilatedEulerJets (g i.1) b q i) := by
  classical
  let F := fun i : Fin m × Fin q => dilatedEulerJets (g i.1) b q i
  let x : Fin (m*q+1) → PowerSeries ℂ := Fin.cases X (F ∘ finProdFinEquiv.symm)
  let S := Finset.univ.image fun i => (b i:ℂ)
  have hD (K : IntermediateField ℚ ℂ) (hK : ∀ z ∈ S, z ∈ K) (i : Fin (m*q)) (n : ℕ) :
      dilationMultiplier b q i n ∈ K := by
    unfold dilationMultiplier
    exact K.mul_mem (pow_mem (hK _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) _)
      (pow_mem (K.natCast_mem n) _)
  have h : AlgebraicIndependent ℂ x := by
    refine algebraicIndependent_iff.mpr ?_
    intro P he
    by_contra hP
    have hd (K : IntermediateField ℚ ℂ) (hK : ∀ z ∈ S, z ∈ K)
        (i : Fin (m*q)) (n : ℕ) (hn : ∀ j < n, coeff j a ∈ K) :
        coeff n (x i.succ) - dilationMultiplier b q i n * coeff n a ∈ K := by
      have hx : coeff n (x i.succ) = dilationMultiplier b q i n *
          coeff n (g (finProdFinEquiv.symm i).1) := by
        obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
        simp only [x,Fin.cases_succ,Function.comp_apply,Equiv.symm_apply_apply,F,
          dilationMultiplier,coeff_dilatedEulerJets]
      rw [hx,← mul_sub]
      exact K.mul_mem (hD K hK i n) (hg _ K n hn)
    obtain ⟨R,hR⟩ := finite_coeff_field_triangular a x (by simp [x])
      (dilationMultiplier b q) S hd hD (dilation_eventually_nonzero b hb hinj) P hP he
    obtain ⟨n,hn⟩ := ha R
    exact hn (hR n)
  let ι : Fin m × Fin q → Fin (m*q + 1) := Fin.succ ∘ finProdFinEquiv
  have heq : x ∘ ι = F := by funext i; simp [x,ι]
  change AlgebraicIndependent ℂ F
  rw [← heq]
  exact h.comp ι ((Fin.succ_injective _).comp finProdFinEquiv.injective)

end

end AmericanPutConvexity.Hyper
