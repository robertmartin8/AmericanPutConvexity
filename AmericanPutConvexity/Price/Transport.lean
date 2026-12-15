import AmericanPutConvexity.Price.Propagate

/-! # Transporting polynomial coefficients by the pricing equation

A polynomial in x times a spatial derivative can be transported as
(x + (t-s)(2∂ₓ+c))^d applied to the derivative. At each time the result
is a polynomial in x and a finite list of spatial derivatives. Its
evaluation on arbitrary formal data is continuous in time.
-/

namespace AmericanPutConvexity.Price.Transport
open MvPolynomial Set Filter
open scoped Topology
noncomputable section

/-- A polynomial in x and finitely many entries of an infinite sequence. -/
def Expression (F : ℂ → Jets → ℂ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ P : MvPolynomial (Fin (m+1)) ℂ,
    ∀ x v, eval (Fin.cases x (fun i : Fin m => v i.val)) P = F x v

variable {F G : ℂ → Jets → ℂ} {f : ℝ → ℝ}

theorem Expression.const (a : ℂ) : Expression (fun _ _ => a) :=
  Eventually.of_forall fun _ => ⟨C a,fun _ _ => eval_C _⟩

theorem Expression.coord : Expression (fun x _ => x) :=
  Eventually.of_forall fun _ => ⟨MvPolynomial.X 0,fun _ _ => by simp⟩

theorem Expression.jet (j : ℕ) : Expression (fun _ v => v j) := by
  filter_upwards [eventually_gt_atTop j] with m hm
  exact ⟨MvPolynomial.X (Fin.succ (⟨j,hm⟩ : Fin m)),fun _ _ => by simp⟩

theorem Expression.add (hf : Expression F) (hg : Expression G) :
    Expression (fun x v => F x v + G x v) := by
  filter_upwards [hf,hg] with m ⟨P,hp⟩ ⟨Q,hq⟩
  exact ⟨P+Q,fun x v => by rw [map_add,hp,hq]⟩

theorem Expression.mul (hf : Expression F) (hg : Expression G) :
    Expression (fun x v => F x v * G x v) := by
  filter_upwards [hf,hg] with m ⟨P,hp⟩ ⟨Q,hq⟩
  exact ⟨P*Q,fun x v => by rw [map_mul,hp,hq]⟩

theorem Expression.sum {ι : Type} (S : Finset ι) {P : ι → ℂ → Jets → ℂ}
    (h : ∀ i, Expression (P i)) : Expression (fun x v => ∑ i ∈ S, P i x v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Expression.const _
  | @insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Expression.detect (h : Expression F) (hf : HyperOn f univ)
    (hz : ∀ x : ℝ, F x (fun i => Complex.ofReal (iteratedDeriv i f x)) = 0)
    (X₀ : ℂ) (V : Jets) : F X₀ V = 0 := by
  obtain ⟨m,P,hp⟩ := h.exists
  by_cases hn : P = 0
  · rw [← hp,hn,map_zero]
  have hc := hf.2 m P hn (Icc 0 1) isCompact_Icc (subset_univ _)
  apply (Icc_infinite (by norm_num : (0:ℝ) < 1) (hc.subset ?_)).elim
  intro x hx
  exact ⟨hx,(hp x (fun i => Complex.ofReal (iteratedDeriv i f x))).trans (hz x)⟩

variable {m : ℕ} {u : Family} {k c s : ℝ}

def monomial (c s t : ℝ) (x : ℂ) (v : Jets) (j : ℕ) : ℕ → Jets
  | 0 => fun i => v (j+i)
  | d+1 => raise c x (t-s) (monomial c s t x v j d)

def operator (A : Fin m → Polynomial ℂ) (c s t : ℝ) (x : ℂ) (v : Jets) (i : ℕ) :=
  ∑ j, ∑ d ∈ Finset.range ((A j).natDegree+1),
    (A j).coeff d * monomial c s t x v j.val d i

theorem Solution.monomial (hu : Solution k c u) (s : ℝ) (j d : ℕ) :
    Solution k c (fun x t => Transport.monomial c s t x (u x t) j d) := by
  induction d with
  | zero => exact hu.translate j
  | succ d ih => exact ih.raise s

theorem Solution.operator (hu : Solution k c u) (A : Fin m → Polynomial ℂ) (s : ℝ) :
    Solution k c (fun x t => Transport.operator A c s t x (u x t)) := by
  unfold Transport.operator
  exact Solution.sum Finset.univ fun j _ => Solution.sum _ fun d _ =>
    (hu.monomial s j.val d).scale _

theorem monomial_poly (c s t : ℝ) (j d i : ℕ) :
    Expression (fun x v => monomial c s t x v j d i) := by
  induction d generalizing i with
  | zero => exact Expression.jet _
  | succ d ih =>
    exact (((Expression.coord.add (.const _)).mul (ih i)).add
      ((Expression.const _).mul (ih (i+1)))).add ((Expression.const _).mul (ih (i-1)))

theorem operator_poly (A : Fin m → Polynomial ℂ) (c s t : ℝ) :
    Expression (fun x v => operator A c s t x v 0) := by
  unfold operator
  exact Expression.sum Finset.univ fun _ => Expression.sum _ fun _ =>
    (Expression.const _).mul (monomial_poly ..)

theorem monomial_cont (c s : ℝ) (x : ℂ) (v : Jets) (j d i : ℕ) :
    Continuous (fun t => monomial c s t x v j d i) := by
  induction d generalizing i with
  | zero => exact continuous_const
  | succ d ih =>
    simp only [monomial,raise]
    exact ((Continuous.mul (by fun_prop) (ih i)).add
      (Continuous.mul (by fun_prop) (ih (i+1)))).add ((ih (i-1)).const_mul _)

theorem operator_cont (A : Fin m → Polynomial ℂ) (c s : ℝ) (x : ℂ) (v : Jets) :
    Continuous (fun t => operator A c s t x v 0) := by
  unfold operator
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (monomial_cont ..).const_mul _

theorem monomial_start (c s : ℝ) (x : ℂ) (v : Jets) (j d : ℕ) :
    monomial c s s x v j d 0 = x^d * v j := by
  induction d with
  | zero => simp [monomial]
  | succ d ih => simp [monomial,raise,ih,pow_succ];ring

theorem operator_start (A : Fin m → Polynomial ℂ) (c s : ℝ) (x : ℂ) (v : Jets) :
    operator A c s s x v 0 = ∑ j, (A j).eval x * v j.val := by
  unfold operator
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => by rw [monomial_start,mul_assoc]

/-- One-time linear dependence would give polynomial dependence at nearby
times. Test the transported polynomial on formal input as well as on u. -/
theorem Solution.no_linear (hu : Solution k c u) (hs : 0 < s)
    {E : Set ℝ} (he : E.Countable)
    (hg : ∀ t > 0, t ∉ E → ∃ f : ℝ → ℝ, HyperOn f univ ∧ ∀ x i,
      u x t i = Complex.ofReal (iteratedDeriv i f x))
    {A : Fin m → Polynomial ℂ} (hne : ∃ i, A i ≠ 0)
    (hz : ∀ x : ℝ, ∑ j, (A j).eval (x:ℂ) * u x s j.val = 0) : False := by
  obtain ⟨i,hi⟩ := hne
  have ha : ∃ x : ℂ, (A i).eval x ≠ 0 := by
    by_contra! hn
    exact hi (Polynomial.funext (fun x => by rw [hn,Polynomial.eval_zero]))
  obtain ⟨X₀,hX⟩ := ha
  let V : Jets := fun n => if n = i.val then 1 else 0
  have hb : Transport.operator A c s s X₀ V 0 ≠ 0 := by
    rw [operator_start,Finset.sum_eq_single i]
    · simpa [V] using hX
    · intro j _ hj
      simp [V,show j.val ≠ i.val from fun h => hj (Fin.ext h)]
    · simp
  have ho := (isOpen_ne_fun (operator_cont A c s X₀ V) (continuous_const (y := 0))).inter
    (isOpen_Ioi (a := (0:ℝ)))
  obtain ⟨t,ht,ht',ht₀⟩ := (he.dense_compl ℝ).exists_mem_open ho ⟨s,hb,hs⟩
  obtain ⟨f,hf,hv⟩ := hg t ht₀ ht
  apply ht'
  apply (operator_poly A c s t).detect hf
  intro x
  rw [show (fun i => Complex.ofReal (iteratedDeriv i f x)) = u x t from funext (fun i => (hv x i).symm)]
  apply (hu.operator A s).propagate hs _ ht₀
  intro y
  rw [operator_start,hz]

end
end AmericanPutConvexity.Price.Transport
