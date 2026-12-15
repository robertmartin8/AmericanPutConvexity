import AmericanPutConvexity.Price.Spot
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Arbitrary selection among countably many pricing formulae -/

namespace AmericanPutConvexity.Price
open MvPolynomial Set Filter Metric StatementCheck
open scoped Topology
noncomputable section

/-- A regular differentially algebraic germ with arbitrary complex constants.
The equation need only hold locally. Coordinate 0 is the independent variable
and coordinate i+1 is derivative i, starting with the value. -/
def DAAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  AnalyticAt ℝ f x ∧ ∃ (m : ℕ) (P : MvPolynomial (Fin (m+1)) ℂ), P ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, eval (args m f y) P = 0

/-- No regularity, measurability or definability of the branch selector is
required. Even the local equation of a branch may vary from point to point. -/
def Covered (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∃ F : ℕ → ℝ → ℝ, ∀ x ∈ D, ∃ n, DAAt (F n) x ∧ F n x = f x

variable {f g : ℝ → ℝ} {I D : Set ℝ} {x : ℝ}

theorem DAAt.congr (hf : DAAt f x) (he : f =ᶠ[𝓝 x] g) : DAAt g x := by
  obtain ⟨ha,m,P,hp,h⟩ := hf
  refine ⟨ha.congr he,m,P,hp,?_⟩
  filter_upwards [h,eventually_eventually_nhds.mpr he] with y hy hy'
  have hh : args m f y = args m g y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [args,Fin.cases_zero]
    · simp only [args,Fin.cases_succ,(show f =ᶠ[𝓝 y] g from hy').iteratedDeriv_eq]
  rwa [← hh]

theorem HyperOn.no_equation (hf : HyperOn f I) (hi : IsOpen I) (hx : x ∈ I) :
    ¬ DAAt f x := by
  rintro ⟨_,m,P,hp,h⟩
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.eventually_iff.mp ((hi.eventually_mem hx).and h)
  have hh := hf.2 m P hp _ (isCompact_closedBall x δ) (fun y hy => (hd hy).1)
  have hfin : (closedBall x δ).Finite := hh.subset (fun _ hy => ⟨hy,(hd hy).2⟩)
  rw [Real.closedBall_eq_Icc] at hfin
  exact (Icc_infinite (by linarith : x-δ < x+δ)) hfin

theorem HyperOn.coincidences (hf : HyperOn f I) (hi : IsOpen I) (g : ℝ → ℝ) :
    {x ∈ I | DAAt g x ∧ g x = f x}.Countable := by
  let E := {x ∈ I | DAAt g x ∧ g x = f x}
  have hc : Eᶜ ∈ codiscreteWithin E := by
    apply mem_codiscreteWithin.mpr
    rintro x ⟨hx,hg,_⟩
    have ha : AnalyticAt ℝ (fun y => g y - f y) x := hg.1.fun_sub (hf.1 x hx)
    rcases ha.eventually_eq_zero_or_eventually_ne_zero with he|he
    · exact (hf.no_equation hi hx (hg.congr (he.mono fun _ h => sub_eq_zero.mp h))).elim
    · apply disjoint_principal_right.mpr
      filter_upwards [he] with y hy
      exact fun h => hy (sub_eq_zero.mpr h.1.2.2)
  have hd : IsDiscrete E := by simpa only [inter_self] using isDiscrete_of_codiscreteWithin hc
  exact IsLindelof.of_coe.countable_of_isDiscrete hd

theorem HyperOn.countable_of_covered (hf : HyperOn f I) (hi : IsOpen I)
    (hd : D ⊆ I) (hc : Covered f D) : D.Countable := by
  obtain ⟨F,h⟩ := hc
  apply (countable_iUnion fun n => hf.coincidences hi (F n)).mono
  intro x hx
  obtain ⟨n,hn⟩ := h x hx
  exact mem_iUnion.mpr ⟨n,hd hx,hn⟩

theorem HyperOn.no_formula (hf : HyperOn f I) (hi : IsOpen I)
    (hd : D ⊆ I) (ho : IsOpen D) (hn : D.Nonempty) : ¬ Covered f D := by
  intro he
  obtain ⟨_,hx,hy⟩ := ((hf.countable_of_covered hi hd he).dense_compl ℝ).exists_mem_open ho hn
  exact hx hy

/-- The open-set conclusion uses a slice in an open time projection.
The branch menu can itself be chosen anew after the time is fixed. -/
theorem no_open_formula {K r q σ : ℝ} (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q)
    (hσ : 0 < σ) {U : Set (ℝ × ℝ)} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ p ∈ U, 0 < p.2 ∧ boundary K r q σ p.2 < p.1) :
    ¬ ∀ τ : ℝ, 0 < τ → Covered (fun S => value K r q σ S τ) {S | (S,τ) ∈ U} := by
  intro he
  have hd := (countable_exceptional_dates hr hq hσ).dense_compl ℝ
  obtain ⟨_,ht,⟨S,τ⟩,hp,rfl⟩ := hd.exists_mem_open (isOpenMap_snd U ho) (hn.image Prod.snd)
  have hτ := (hu _ hp).1
  apply (spot hK hr hq hσ hτ ht).no_formula isOpen_Ioi (D := {y | (y,τ) ∈ U})
    (fun _ hy => (hu _ hy).2) _ ⟨S,hp⟩ (he τ hτ)
  exact ho.preimage (show Continuous (fun y => (y,τ)) by fun_prop)

end
end AmericanPutConvexity.Price
