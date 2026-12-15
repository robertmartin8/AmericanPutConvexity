import AmericanPutConvexity.Price.FixedDate
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Functions whose derivatives lie in a finite polynomial span

The module need not be free. A dependence between the coefficient vectors
of the first N+1 derivatives in an N-generator presentation suffices.
-/

namespace AmericanPutConvexity.Price
open Polynomial
open scoped ContDiff
noncomputable section

def InSpan {ι : Type} [Fintype ι] (B : ι → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a : ι → Polynomial ℝ, ∀ x, f x = ∑ i, (a i).eval x * B i x

def FiniteSpan (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∃ (ι : Type) (_ : Fintype ι) (B : ι → ℝ → ℝ),
    ∀ n, InSpan B (iteratedDeriv n f)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : ι → ℝ → ℝ} {D : κ → ℝ → ℝ}
  {f g : ℝ → ℝ}

theorem InSpan.sum {α : Type} {V : α → ℝ → ℝ} (S : Finset α)
    (h : ∀ j, InSpan B (V j)) : InSpan B (fun x => ∑ j ∈ S, V j x) := by
  choose a ha using h
  refine ⟨fun i => ∑ j ∈ S, a j i,fun x => ?_⟩
  simp_rw [ha,eval_finsetSum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem InSpan.scale (h : InSpan B f) (c : ℝ) : InSpan B (fun x => c * f x) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun i => C c * a i,fun x => ?_⟩
  simp [ha,Finset.mul_sum,mul_assoc]

theorem InSpan.mul (hf : InSpan B f) (hg : InSpan D g) :
    InSpan (fun i : ι × κ => fun x => B i.1 x * D i.2 x) (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨fun i => a i.1 * b i.2,fun x => ?_⟩
  dsimp only
  rw [ha,hb,Finset.sum_mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_mul]
  ring

theorem FiniteSpan.add (hf : FiniteSpan f) (hg : FiniteSpan g) :
    FiniteSpan (fun x => f x + g x) := by
  obtain ⟨hs,I,_,U,hU⟩ := hf
  obtain ⟨ht,J,_,V,hV⟩ := hg
  refine ⟨hs.add ht,I ⊕ J,inferInstance,Sum.elim U V,fun n => ?_⟩
  obtain ⟨a,ha⟩ := hU n
  obtain ⟨b,hb⟩ := hV n
  refine ⟨Sum.elim a b,fun x => ?_⟩
  rw [iteratedDeriv_fun_add (contDiff_infty.mp hs n).contDiffAt
    (contDiff_infty.mp ht n).contDiffAt,ha,hb,Fintype.sum_sum_type]
  rfl

theorem FiniteSpan.mul (hf : FiniteSpan f) (hg : FiniteSpan g) :
    FiniteSpan (fun x => f x * g x) := by
  obtain ⟨hs,I,_,U,hU⟩ := hf
  obtain ⟨ht,J,_,V,hV⟩ := hg
  refine ⟨hs.mul ht,I × J,inferInstance,fun i x => U i.1 x * V i.2 x,fun n => ?_⟩
  rw [show iteratedDeriv n (fun x => f x * g x) = fun x =>
      ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * iteratedDeriv i f x *
        iteratedDeriv (n-i) g x from funext (fun _ =>
        iteratedDeriv_fun_mul (contDiff_infty.mp hs n).contDiffAt (contDiff_infty.mp ht n).contDiffAt)]
  exact InSpan.sum _ fun i => ((hU i).scale _).mul (hV (n-i))

theorem FiniteSpan.diff (hf : FiniteSpan f) : FiniteSpan (deriv f) := by
  obtain ⟨hs,I,hI,U,hU⟩ := hf
  refine ⟨(contDiff_infty_iff_deriv.mp hs).2,I,hI,U,fun n => ?_⟩
  rw [← iteratedDeriv_succ']
  exact hU _

theorem FiniteSpan.primitive (hf : FiniteSpan f) (hd : ∀ x, HasDerivAt g (f x) x) :
    FiniteSpan g := by
  obtain ⟨hs,I,_,U,hU⟩ := hf
  have he : deriv g = f := funext fun x => (hd x).deriv
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,he.symm ▸ hs⟩,
    Option I,inferInstance,fun i => i.elim g U,?_⟩
  rintro (_|n)
  · refine ⟨fun i => i.elim 1 (fun _ => 0),fun x => ?_⟩
    simp [Fintype.sum_option]
  · obtain ⟨a,ha⟩ := hU n
    refine ⟨fun i => i.elim 0 a,fun x => ?_⟩
    simp [Fintype.sum_option,iteratedDeriv_succ',he,ha]

/-- A module over R[X] gives a genuine linear ODE with polynomial coefficients. -/
theorem FiniteSpan.equation (hf : FiniteSpan f) :
    ∃ m, ∃ A : Fin m → Polynomial ℂ, (∃ i, A i ≠ 0) ∧ ∀ x, linearValue A f x = 0 := by
  obtain ⟨_,I,_,U,hU⟩ := hf
  choose a ha using hU
  let v : Fin (Fintype.card I + 1) → I → Polynomial ℝ := fun i => a i.val
  have hn : ¬ LinearIndependent (Polynomial ℝ) v := by
    intro hi
    have h := hi.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at h
    omega
  obtain ⟨b,hb,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨_,fun i => (b i).map Complex.ofRealHom,
    ⟨j,(Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hj⟩,fun x => ?_⟩
  have hz : ∑ i, (b i).eval x * iteratedDeriv i.val f x = 0 := by
    simp_rw [ha,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    have h := congrArg (fun p : I → Polynomial ℝ => (p l).eval x) hb
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,eval_finsetSum,eval_mul,
      Pi.zero_apply,eval_zero] at h
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul,h,zero_mul]
  unfold linearValue
  rw [← Complex.ofReal_zero,← hz,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_map,Complex.ofReal_mul]
  exact congrArg (· * _) (Polynomial.eval₂_at_apply Complex.ofRealHom x)

theorem smooth_poly (P : Polynomial ℝ) : ContDiff ℝ ∞ (fun x => P.eval x) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  fun_prop

theorem FiniteSpan.poly (P : Polynomial ℝ) : FiniteSpan (fun x => P.eval x) := by
  refine ⟨smooth_poly P,Unit,inferInstance,fun _ _ => 1,fun n => ?_⟩
  induction n generalizing P with
  | zero => exact ⟨fun _ => P,fun x => by simp⟩
  | succ n ih =>
    rw [iteratedDeriv_succ',show deriv (fun x => P.eval x) =
      (fun x => (derivative P).eval x) from funext fun _ => P.deriv]
    exact ih _

theorem FiniteSpan.exp_poly (P : Polynomial ℝ) :
    FiniteSpan (fun x => Real.exp (P.eval x)) := by
  refine ⟨(smooth_poly P).exp,Unit,inferInstance,fun _ x => Real.exp (P.eval x),fun n => ?_⟩
  induction n with
  | zero => exact ⟨fun _ => 1,fun x => by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    let R := a ()
    have he : iteratedDeriv n (fun x => Real.exp (P.eval x)) =
        fun x => R.eval x * Real.exp (P.eval x) := funext fun x => by simpa using ha x
    refine ⟨fun _ => derivative R + R * derivative P,fun x => ?_⟩
    rw [iteratedDeriv_succ,he,((R.hasDerivAt x).fun_mul (P.hasDerivAt x).exp).deriv]
    simp only [Fintype.sum_unique,eval_add,eval_mul]
    ring

end
end AmericanPutConvexity.Price
