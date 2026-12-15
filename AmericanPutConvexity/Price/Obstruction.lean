import AmericanPutConvexity.Price.Exceptional

/-! # The local obstruction in spot

One Taylor series with infinitely many independent coefficients anywhere
on a connected analytic extension suffices to exclude every polynomial
differential identity on the original branch. We also handle the change
from stock to log-stock coordinates.
-/

namespace AmericanPutConvexity.Price
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

/-- All Taylor data lie in a single finitely generated field. -/
def FiniteDataAt (v : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ E : IntermediateField ℚ ℂ, E.FG ∧ ∀ i, Complex.ofReal (iteratedDeriv i v s) ∈ E

/-- A finite-zero formulation. The order-zero derivative is the price itself. -/
def HyperOn (v : ℝ → ℝ) (U : Set ℝ) : Prop :=
  AnalyticOnNhd ℝ v U ∧ ∀ (m : ℕ) (P : MvPolynomial (Fin (m+1)) ℂ), P ≠ 0 →
    ∀ C : Set ℝ, IsCompact C → C ⊆ U → {x ∈ C | eval (args m v x) P = 0}.Finite

variable {v f g : ℝ → ℝ} {s k c t : ℝ} {U D : Set ℝ}

theorem hyper_on_of_extension (ho : IsOpen U) (hc : IsPreconnected U)
    (ha : AnalyticOnNhd ℝ f U) (hs : s ∈ U) (hn : ¬ FiniteDataAt f s)
    (he : ∀ x ∈ D, x ∈ U ∧ f =ᶠ[𝓝 x] v) : HyperOn v D := by
  refine ⟨fun x hx => (ha x (he x hx).1).congr (he x hx).2, ?_⟩
  intro m P hp C hC hD
  have hω : AnalyticOnNhd ℝ (fun x => eval (args m f x) P) U :=
    fun x hx => analytic_eval (analytic_args (ha x hx)) P
  rcases hω.eqOn_zero_or_eventually_ne_zero_of_preconnected hc with hz|hz
  · obtain ⟨S,hS⟩ := finite_field_at (ha s hs) hp
      (show ∀ᶠ x in 𝓝 s, eval (args m f x) P = 0 from
        (ho.eventually_mem hs).mono fun _ hx => hz hx)
    exact (hn ⟨_,⟨S,rfl⟩,hS⟩).elim
  · have hu : C ⊆ U := fun _ hx => (he _ (hD hx)).1
    have hh : {x | eval (args m f x) P ≠ 0} ∈ codiscreteWithin C :=
      codiscreteWithin_mono hu hz
    apply (hC.finite_sdiff_of_mem_codiscreteWithin hh).subset
    rintro x ⟨hx,hp'⟩
    have hag : args m f x = args m v x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [args, Fin.cases_zero]
      · simp only [args, Fin.cases_succ, (he x (hD hx)).2.iteratedDeriv_eq]
    exact ⟨hx, fun h => h (by rw [hag]; exact hp')⟩

theorem FiniteDataAt.enlarge (h : FiniteDataAt v s) (T : Finset ℂ) :
    ∃ E : IntermediateField ℚ ℂ, E.FG ∧ (∀ z ∈ T, z ∈ E) ∧
      ∀ i, Complex.ofReal (iteratedDeriv i v s) ∈ E := by
  obtain ⟨K,hK,hk⟩ := h
  have ht : (IntermediateField.adjoin ℚ (T : Set ℂ)).FG := ⟨T,rfl⟩
  refine ⟨_, IntermediateField.fg_sup hK ht, fun z hz => ?_, fun i => ?_⟩
  · exact (show IntermediateField.adjoin ℚ (T : Set ℂ) ≤ _ from le_sup_right)
      (IntermediateField.subset_adjoin ℚ _ (show z ∈ (T : Set ℂ) from hz))
  · exact (show K ≤ _ from le_sup_left) (hk i)

theorem infinite_wall_data (hb : AnalyticAt ℝ g t) (hf : FreeAt g t)
    (hn : wall k c g 2 t - wall k c g 1 t ≠ 0)
    (he : ∀ j, iteratedDeriv j v (g t) = wall k c g j t) :
    ¬ FiniteDataAt v (g t) := by
  classical
  intro hd
  obtain ⟨E,hE,hmem,hj⟩ := hd.enlarge {(k:ℂ),(c:ℂ),Complex.ofReal (g t)}
  have hk : (k:ℂ) ∈ E := hmem _ (by simp)
  have hc : (c:ℂ) ∈ E := hmem _ (by simp)
  have hw (i : ℕ) : Complex.ofReal (wall k c g i t) ∈ E := by rw [← he]; exact hj i
  apply hf.escape hE
  rintro (_|j)
  · exact hmem (Complex.ofReal (g t)) (by simp)
  · exact recover hb hk hc hn hw j

theorem FiniteDataAt.smul (h : FiniteDataAt v s) (c : ℝ) :
    FiniteDataAt (fun x => c * v x) s := by
  obtain ⟨E,hE,hmem,hj⟩ := h.enlarge {(c:ℂ)}
  refine ⟨E,hE,fun i => ?_⟩
  rw [iteratedDeriv_const_mul_field,Complex.ofReal_mul]
  exact E.mul_mem (hmem _ (Finset.mem_singleton_self _)) (hj _)

/-- Composition with K exp(x). All intermediate derivatives are accounted for
by Leibniz and the chain rule. -/
theorem FiniteDataAt.exp (h : FiniteDataAt v (k * Real.exp s))
    (ha : AnalyticAt ℝ v (k * Real.exp s)) :
    FiniteDataAt (fun x => v (k * Real.exp x)) s := by
  let S (x : ℝ) := k * Real.exp x
  have hs : AnalyticAt ℝ S s := analyticAt_const.mul analyticAt_id.rexp
  have hd (x : ℝ) : HasDerivAt S (S x) x := (Real.hasDerivAt_exp x).const_mul _
  obtain ⟨E,hE,hmem,hj⟩ := h.enlarge {Complex.ofReal (S s)}
  have hS (n : ℕ) : InField E s n S := by
    have hh (i : ℕ) : iteratedDeriv i S = S := by
      induction i with
      | zero => rfl
      | succ i ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (hd x).deriv
    intro i _
    rw [hh]
    exact hmem _ (Finset.mem_singleton_self _)
  let F (j : ℕ) (x : ℝ) := iteratedDeriv j v (S x)
  have ha' (j : ℕ) : AnalyticAt ℝ (F j) s := (analytic_jet ha j).comp (f := S) hs
  have he (j : ℕ) : deriv (F j) =ᶠ[𝓝 s] (fun x => F (j+1) x * S x) := by
    filter_upwards [hs.continuousAt.eventually (analytic_jet ha j).eventually_analyticAt]
      with x hx
    unfold F
    rw [iteratedDeriv_succ]
    exact (hx.differentiableAt.hasDerivAt.comp x (hd x)).deriv
  have hall (n : ℕ) : ∀ j, InField E s n (F j) := by
    induction n with
    | zero =>
      intro j i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact hj j
    | succ n ih =>
      intro j i hi
      cases i with
      | zero => exact hj j
      | succ i =>
        rw [iteratedDeriv_succ', (he j).iteratedDeriv_eq]
        exact ((ih (j+1)).mul (hS n) (ha' _) hs) i (Nat.le_of_succ_le_succ hi)
  exact ⟨E,hE,fun i => hall i 0 i le_rfl⟩

theorem infinite_stock_data {K : ℝ} (hK : 0 < K)
    (ha : AnalyticAt ℝ f s) (hn : ¬ FiniteDataAt f s) :
    ¬ FiniteDataAt (fun S => K * f (Real.log (S/K))) (K * Real.exp s) := by
  let V (S : ℝ) := K * f (Real.log (S/K))
  have ht : Real.log (K * Real.exp s / K) = s := by rw [mul_div_cancel_left₀ _ hK.ne',Real.log_exp]
  have hv : AnalyticAt ℝ V (K * Real.exp s) := by
    have hg : AnalyticAt ℝ (fun S => Real.log (S/K)) (K * Real.exp s) :=
      (analyticAt_id.div analyticAt_const hK.ne').log (by change 0 < K * Real.exp s / K; positivity)
    exact analyticAt_const.mul ((show AnalyticAt ℝ f (Real.log (K * Real.exp s / K)) by
      rwa [ht]).comp (f := fun S => Real.log (S/K)) hg)
  intro h
  have he : (fun x => K⁻¹ * V (K * Real.exp x)) = f := by
    funext x
    simp only [V,mul_div_cancel_left₀ _ hK.ne',Real.log_exp,inv_mul_cancel_left₀ hK.ne']
  apply hn
  rw [← he]
  exact (h.exp hv).smul _

end
end AmericanPutConvexity.Price
