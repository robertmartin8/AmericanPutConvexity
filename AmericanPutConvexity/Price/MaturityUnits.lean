import AmericanPutConvexity.Price.Dates

/-! # Finite-zero statements for the value and for spot derivatives -/

namespace AmericanPutConvexity.Price
open StatementCheck Hyper Set Filter Boundary MvPolynomial
open scoped Topology
noncomputable section

variable {K r q σ S : ℝ} {H : Polynomial ℂ} {f g : ℝ → ℂ} {I : Set ℝ}

theorem continued_analytic (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) (K S : ℝ)
    (H : Polynomial ℂ) : AnalyticOnNhd ℝ (continued K r q σ S H) (Ioi 0) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate;positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate;positivity
  intro t ht
  have ha := observed_analytic hk hh (offset K r q σ S) H
  exact analyticAt_const.fun_mul ((ha _ (mul_pos (by positivity : 0 < σ^2/2) ht)).comp
    (f := fun x : ℝ => σ^2/2*x) (analyticAt_const.mul analyticAt_id))

theorem continued_hyper (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (S : ℝ) (hH : H ≠ 0) : LocallyHypertranscendental (continued K r q σ S H) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate;positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate;positivity
  intro m d Q hn
  exact LocallyHypertranscendental.scale (g := continued K r q σ S H) (observed_hyper hk hh (offset K r q σ S) hH)
    (by positivity : 0 < σ^2/2) (Complex.ofReal_ne_zero.mpr hK.ne') (fun _ _ => rfl) Q hn

theorem finite_complex_zeros (hf : LocallyHypertranscendental f)
    (ha : AnalyticOnNhd ℝ f (Ioi 0)) (hi : I ⊆ Ioi 0)
    (he : ∀ t ∈ I, g =ᶠ[𝓝 t] f)
    (m : ℕ) (P : MvPolynomial (Option (Fin m)) ℂ) (hp : P ≠ 0)
    (C : Set ℝ) (hc : IsCompact C) (hd : C ⊆ I) :
    {t ∈ C | eval (complexArguments m g t) P = 0}.Finite := by
  let Q := optionEquivLeft ℂ (Fin m) P
  have hQ := (map_ne_zero_iff _ (optionEquivLeft ℂ (Fin m)).injective).mpr hp
  have hn : ∃ j ≤ Q.natDegree, Q.coeff j ≠ 0 :=
    ⟨_,le_rfl,by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ⟩
  apply (LocallyHypertranscendental.finite_on_compact hf ha Q.coeff hn hc (hd.trans hi)).subset
  rintro t ⟨ht,hz⟩
  have hj : complexArguments m g t = complexArguments m f t := by
    funext i
    cases i with
    | none => rfl
    | some j => exact (he t (hd ht)).iteratedDeriv_eq j.val
  rw [hj] at hz
  unfold complexArguments at hz
  rw [optionEquivLeft_elim_eval,Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range] at hz
  refine ⟨ht,?_⟩
  rw [odeValue_apply]
  exact Eq.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)) hz

theorem observable_on (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (S : ℝ) (hH : H ≠ 0) :
    AnalyticOnNhd ℝ (logSpotObservable K r q σ S H) (continuationTimes K r q σ S) ∧
    ∀ (m : ℕ) (P : MvPolynomial (Option (Fin m)) ℂ), P ≠ 0 →
      ∀ C : Set ℝ, IsCompact C → C ⊆ continuationTimes K r q σ S →
        {t ∈ C | eval (complexArguments m (logSpotObservable K r q σ S H) t) P = 0}.Finite := by
  have he (t) (ht : t ∈ continuationTimes K r q σ S) :
      logSpotObservable K r q σ S H =ᶠ[𝓝 t] continued K r q σ S H :=
    ((open_dates hK hr hq hσ S).eventually_mem ht).mono fun _ hx => observed_eq hK hr hq hσ hx H
  have ha := continued_analytic hr hq hσ K S H
  exact ⟨fun t ht => (ha t ht.1).congr (he t ht).symm,
    finite_complex_zeros (continued_hyper hK hr hq hσ S hH) ha (fun _ hx => hx.1) he⟩

theorem maturity (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) (S : ℝ) :
    HyperOn (value K r q σ S) (continuationTimes K r q σ S) := by
  have he : logSpotObservable K r q σ S 1 = (fun t => (value K r q σ S t:ℂ)) := by
    funext t
    simp [logSpotObservable]
  have h := observable_on hK hr hq hσ S (H := 1) one_ne_zero
  rw [he] at h
  have ha : AnalyticOnNhd ℝ (value K r q σ S) (continuationTimes K r q σ S) :=
    fun t ht => (Complex.reCLM.analyticAt _).comp (h.1 t ht)
  refine ⟨ha,?_⟩
  intro m P hp C hc hi
  let e := _root_.finSuccEquiv m
  have hq' := (map_ne_zero_iff _ (rename_injective e e.injective)).mpr hp
  apply (h.2 m _ hq' C hc hi).subset
  rintro t ⟨ht,hz⟩
  have heq : complexArguments m (fun t => (value K r q σ S t:ℂ)) t ∘ e =
      args m (value K r q σ S) t := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact cast_jet (ha t (hi ht)) j.val
  refine ⟨ht,?_⟩
  rwa [eval_rename,heq]

end
end AmericanPutConvexity.Price
