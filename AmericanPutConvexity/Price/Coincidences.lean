import AmericanPutConvexity.Price.Formula

/-! # Countably many hits even for smooth formulae with small Taylor fields

The choice of coefficient field can depend on both the branch and the
point. Only differentiability to all orders at a hit is needed.
-/

namespace AmericanPutConvexity.Price
open Filter Set Metric MvPolynomial
open scoped Topology ContDiff
noncomputable section

variable {I : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}

/-- A finite-zero condition on compact subsets implies countably many hits. -/
theorem countable_of_finite_compacts {U : Set ℝ} (ho : IsOpen U) {p : ℝ → Prop}
    (h : ∀ C : Set ℝ, IsCompact C → C ⊆ U → {x ∈ C | p x}.Finite) :
    {x ∈ U | p x}.Countable := by
  let Z := {x ∈ U | p x}
  have hc : Zᶜ ∈ codiscreteWithin U := by
    apply codiscreteWithin_iff_locallyFiniteComplementWithin.mpr
    intro y hy
    obtain ⟨r,hr,hd⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hy)
    refine ⟨_,closedBall_mem_nhds y hr,(h _ (isCompact_closedBall y r) hd).subset ?_⟩
    rintro z ⟨hz,_,hx⟩
    exact ⟨hz,(not_not.mp hx).2⟩
  have hu : Z ⊆ U := fun _ hz => hz.1
  have hd : IsDiscrete Z := by
    simpa only [inter_eq_self_of_subset_left hu] using isDiscrete_of_codiscreteWithin hc
  exact IsLindelof.of_coe.countable_of_isDiscrete hd

theorem HyperOn.countable_zeros (hf : HyperOn f I) (hi : IsOpen I)
    (m : ℕ) (P : MvPolynomial (Fin (m+1)) ℂ) (hp : P ≠ 0) :
    {x ∈ I | eval (args m f x) P = 0}.Countable := by
  exact countable_of_finite_compacts hi (hf.2 m P hp)

theorem HyperOn.free (hf : HyperOn f I) (hi : IsOpen I) :
    {x ∈ I | ¬ FreeAt f x}.Countable := by
  let Z (n : ℕ) (P : {P : MvPolynomial (Fin n) ℚ // P ≠ 0}) :=
    {x ∈ I | aeval
      (fun i : Fin n => Complex.ofReal (iteratedDeriv i.val f x)) P.val = 0}
  haveI (n : ℕ) : Countable (MvPolynomial (Fin n) ℚ) := by
    change Countable (AddMonoidAlgebra ℚ (Fin n →₀ ℕ))
    exact AddMonoidAlgebra.coeff_injective.countable
  have hc : (⋃ n, ⋃ P, Z n P).Countable := by
    refine countable_iUnion fun n => countable_iUnion fun P => ?_
    let Q := MvPolynomial.map (algebraMap ℚ ℂ) P.val
    have hq : Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective
      (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective)).mpr P.property
    have hr := (map_ne_zero_iff _ (rename_injective Fin.succ (Fin.succ_injective n))).mpr hq
    apply (hf.countable_zeros hi n _ hr).mono
    rintro y ⟨hy,hz⟩
    refine ⟨hy,?_⟩
    rw [eval_rename]
    rw [aeval_def,eval₂_eq_eval_map] at hz
    exact hz
  apply hc.mono
  rintro t ⟨ht,hh⟩
  by_contra hn
  apply hh
  intro n
  refine algebraicIndependent_iff.mpr fun P hp => ?_
  by_contra hP
  exact hn (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨P,hP⟩,ht,hp⟩⟩)

theorem smooth_jet (h : ContDiffAt ℝ ∞ g x) (j : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv j g) x := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

/-- Each place at which two successive derivatives first disagree gives
an isolated zero of the previous difference. -/
theorem countable_simple (f g : ℝ → ℝ) :
    {y | DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y ∧
      f y = g y ∧ deriv f y ≠ deriv g y}.Countable := by
  let Z := {y | DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y ∧
    f y = g y ∧ deriv f y ≠ deriv g y}
  have hc : Zᶜ ∈ codiscreteWithin Z := by
    apply mem_codiscreteWithin.mpr
    rintro y ⟨hf,hg,_,hn⟩
    apply disjoint_principal_right.mpr
    filter_upwards [(hf.hasDerivAt.sub hg.hasDerivAt).eventually_ne
      (c := 0) (sub_ne_zero.mpr hn)] with u hu
    exact fun h => hu (sub_eq_zero.mpr h.1.2.2.1)
  have hd : IsDiscrete Z := by simpa only [inter_self] using isDiscrete_of_codiscreteWithin hc
  exact IsLindelof.of_coe.countable_of_isDiscrete hd

def SmallAt (g : ℝ → ℝ) (x : ℝ) := ContDiffAt ℝ ∞ g x ∧ FiniteDataAt g x

theorem HyperOn.small_hits (hf : HyperOn f I) (hi : IsOpen I) (g : ℝ → ℝ) :
    {x ∈ I | SmallAt g x ∧ g x = f x}.Countable := by
  have hc := countable_iUnion fun j => countable_simple (iteratedDeriv j f) (iteratedDeriv j g)
  apply ((hf.free hi).union hc).mono
  rintro y ⟨hy,⟨hg,E,hE,hd⟩,he⟩
  by_cases h : FreeAt f y
  · right
    by_contra hn
    apply h.escape hE
    intro j
    suffices h : iteratedDeriv j f y = iteratedDeriv j g y by rw [h];exact hd j
    induction j with
    | zero => exact he.symm
    | succ j ih =>
      rw [iteratedDeriv_succ,iteratedDeriv_succ]
      by_contra hx
      exact hn (mem_iUnion.mpr ⟨j,(analytic_jet (hf.1 y hy) j).differentiableAt,
        (smooth_jet hg j).differentiableAt (by simp),ih,hx⟩)
  · exact Or.inl ⟨hy,h⟩

theorem DAAt.small (h : DAAt g x) : SmallAt g x := by
  obtain ⟨ha,_,_,hp,hz⟩ := h
  obtain ⟨S,hS⟩ := finite_field_at ha hp hz
  exact ⟨ha.contDiffAt,_,⟨S,rfl⟩,hS⟩

end
end AmericanPutConvexity.Price
