import AmericanPutConvexity.Price.Standard

/-! # A finite expression grammar and its obstruction

This is an inductive predicate on functions at regular arguments. It does
not require a parser, named constants or a uniform choice of a formula.
The DA constructor permits any analytic differentially algebraic germ.
-/

namespace AmericanPutConvexity.Price
open Filter Set
open scoped Topology ContDiff
noncomputable section

/-- Finite univariate recipes, interpreted as local real functions. A
primitive is an antiderivative of a previously admitted function. -/
inductive FormulaAt : (ℝ → ℝ) → ℝ → Prop
  | const (a x : ℝ) : FormulaAt (fun _ => a) x
  | var (x : ℝ) : FormulaAt id x
  | exp (x : ℝ) : FormulaAt Real.exp x
  | log {x : ℝ} (hx : 0 < x) : FormulaAt Real.log x
  | sqrt {x : ℝ} (hx : 0 < x) : FormulaAt Real.sqrt x
  | sin (x : ℝ) : FormulaAt Real.sin x
  | cos (x : ℝ) : FormulaAt Real.cos x
  | atan (x : ℝ) : FormulaAt Real.arctan x
  | normal (x : ℝ) : FormulaAt normalCDF x
  | da {f : ℝ → ℝ} {x : ℝ} (h : DAAt f x) : FormulaAt f x
  | add {f g : ℝ → ℝ} {x : ℝ} (hf : FormulaAt f x) (hg : FormulaAt g x) :
      FormulaAt (fun y => f y + g y) x
  | sub {f g : ℝ → ℝ} {x : ℝ} (hf : FormulaAt f x) (hg : FormulaAt g x) :
      FormulaAt (fun y => f y - g y) x
  | mul {f g : ℝ → ℝ} {x : ℝ} (hf : FormulaAt f x) (hg : FormulaAt g x) :
      FormulaAt (fun y => f y * g y) x
  | div {f g : ℝ → ℝ} {x : ℝ} (hf : FormulaAt f x) (hg : FormulaAt g x) (hn : g x ≠ 0) :
      FormulaAt (fun y => f y / g y) x
  | power {f g : ℝ → ℝ} {x : ℝ} (hf : FormulaAt f x) (hg : FormulaAt g x) (hp : 0 < f x) :
      FormulaAt (fun y => (f y) ^ (g y)) x
  | comp {f g : ℝ → ℝ} {x : ℝ} (hf : FormulaAt f (g x)) (hg : FormulaAt g x) :
      FormulaAt (fun y => f (g y)) x
  | diff {f : ℝ → ℝ} {x : ℝ} (hf : FormulaAt f x) : FormulaAt (deriv f) x
  | primitive {f g : ℝ → ℝ} {x : ℝ} (hf : FormulaAt f x)
      (hd : ∀ᶠ y in 𝓝 x, HasDerivAt g (f y) y) : FormulaAt g x
  | inverse {f g : ℝ → ℝ} {x : ℝ} (hf : FormulaAt f (g x))
      (hg : ContDiffAt ℝ ∞ g x) (he : (fun y => f (g y)) =ᶠ[𝓝 x] id) : FormulaAt g x
  | germ {f g : ℝ → ℝ} {x : ℝ} (hf : FormulaAt f x) (he : f =ᶠ[𝓝 x] g) : FormulaAt g x

theorem FormulaAt.small {g : ℝ → ℝ} {x : ℝ} (h : FormulaAt g x) : SmallAt g x := by
  induction h with
  | const a x => exact SmallAt.const a x
  | var x => exact SmallAt.var x
  | exp x => exact SmallAt.exponential x
  | log hx => exact SmallAt.log hx.ne'
  | sqrt hx => exact SmallAt.sqrt hx
  | sin x => exact (SmallAt.trig x).1
  | cos x => exact (SmallAt.trig x).2
  | atan x => exact SmallAt.arctan x
  | normal x => exact SmallAt.normal x
  | da h => exact h.small
  | add _ _ hf hg => exact hf.add hg
  | sub _ _ hf hg => exact hf.sub hg
  | mul _ _ hf hg => exact hf.mul hg
  | div _ _ hn hf hg => exact hf.div hg hn
  | power _ _ hp hf hg => exact hf.rpow hg hp
  | comp _ _ hf hg => exact hf.comp hg
  | diff _ hf => exact hf.diff
  | primitive _ hd hf => exact hf.primitive hd
  | inverse _ hg he hf => exact hf.inverse hg he
  | germ _ he hf => exact hf.congr he

theorem HyperOn.formula_hits {I : Set ℝ} {f : ℝ → ℝ}
    (hf : HyperOn f I) (hi : IsOpen I) (F : ℕ → ℝ → ℝ) :
    {x ∈ I | ∃ i, FormulaAt (F i) x ∧ F i x = f x}.Countable := by
  apply (countable_iUnion fun i => hf.small_hits hi (F i)).mono
  rintro x ⟨hx,i,hg,he⟩
  exact mem_iUnion.mpr ⟨i,hx,hg.small,he⟩

theorem HyperOn.no_expression {I D : Set ℝ} {f : ℝ → ℝ}
    (hf : HyperOn f I) (hi : IsOpen I) (hD : D ⊆ I) (ho : IsOpen D) (hn : D.Nonempty) :
    ¬ ∃ F : ℕ → ℝ → ℝ, ∀ x ∈ D, ∃ i, FormulaAt (F i) x ∧ F i x = f x := by
  rintro ⟨F,h⟩
  obtain ⟨x,hx,he⟩ := ((hf.formula_hits hi F).dense_compl ℝ).exists_mem_open ho hn
  exact hx ⟨hD he,h x he⟩

end
end AmericanPutConvexity.Price
