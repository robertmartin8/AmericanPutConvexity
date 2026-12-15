import AmericanPutConvexity.Price.Exercise

/-! # Distinct maturity shifts of a single price observation

Dilation independence needs only escape of the coefficient field. Thus
the phase argument also yields an obstruction for discretely sampled prices.
-/

namespace AmericanPutConvexity.Price
open Hyper Hyper.Packet Set Filter StatementCheck Boundary
open scoped Topology
noncomputable section

variable {K r q σ S ρ T : ℝ} {H : Polynomial ℂ} {m l d : ℕ} {s : Fin m → ℝ}

theorem regular_shifts (hρ : 0 < ρ) {A : ℂ} {v f : ℝ → ℂ} {b : PowerSeries ℂ}
    (hv : Rep T ρ f v) (hA : A ≠ 0) (h₀ : PowerSeries.coeff 0 b = 0)
    (he : EscapesFiniteFields b) (hm : ∀ n, Modes ρ A v b n)
    (hs : Function.Injective s) (l : ℕ) : Shift.Regular (Shift.jets f s l) := by
  have hl : ∀ᶠ U : ℝ in atTop, ∀ i, T ≤ U+s i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (T-s i)] with U hU using sub_le_iff_le_add.mp hU
  obtain ⟨U,hU,hu⟩ := ((eventually_ge_atTop (max T 0)).and hl).exists
  obtain ⟨W,hW⟩ := windows_exists U hρ hA
  have hu' := hv.later ((le_max_left _ _).trans hU)
  have hr : W.R f b := by rw [hW];exact Or.inr ⟨v,hu',h₀,hm⟩
  have hb : b ≠ 0 := by
    intro hz
    obtain ⟨n,hn⟩ := he ∅
    exact hn (by rw [hz,map_zero]; exact zero_mem _)
  have hY := fun i : Fin m × Fin l =>
    Represents.jets hρ (Shift.shifted hv h₀ hm (hu i.1)) i.2
  exact ⟨Shift.free_of_independent W hr hb h₀ (by rw [hW];exact hY)
    (Shift.independent he hρ hs l),U+1,by linarith [le_max_right T (0:ℝ)],
      fun i => Shift.hardy_of_represents hρ (hY i)⟩

theorem continued_regular (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (S : ℝ) (hH : H ≠ 0) (hs : Function.Injective s) (l : ℕ) :
    Shift.Regular (Shift.jets (continued K r q σ S H) s l) := by
  let k := normalizedRate r σ
  let h := normalizedRate q σ
  let a := σ^2/2
  let D := offset K r q σ S
  have hk : 0 < k := by unfold k normalizedRate;positivity
  have hh : 0 ≤ h := by unfold h normalizedRate;positivity
  have ha : 0 < a := by unfold a;positivity
  have hu : Function.Injective (fun i => a*s i) :=
    fun _ _ he => hs (mul_left_cancel₀ ha.ne' he)
  obtain ⟨_,_,_,_,hv,hA,h₀,he,hm⟩ := observed_modes hk hh D hH
  let f (t : ℝ) := observed k h D H t - stationary k h D H
  have hg : Shift.Regular (Shift.vector (fun _ => f) (fun i => a*s i) l) :=
    regular_shifts (pow_pos (speed_pos hk h) 2) hv hA h₀ he hm hu l
  refine Shift.Regular.units (s := s) (g := fun _ => continued K r q σ S H)
    (c := fun _ => (K:ℂ)) (b := fun _ => (K:ℂ) * stationary k h D H)
    hg ha (fun _ => Complex.ofReal_ne_zero.mpr hK.ne') ?_
  intro i t _
  change (K:ℂ)*observed k h D H (a*t) = (K:ℂ)*f (a*t)+(K:ℂ)*stationary k h D H
  unfold f
  ring

theorem shifted_agree (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (H : Polynomial ℂ) (l d : ℕ) (P : ℕ → MvPolynomial (Fin m × Fin l) ℂ)
    {t : ℝ} (ht : ∀ i, t+s i ∈ continuationTimes K r q σ S) :
    Shift.expr (Shift.jets (logSpotObservable K r q σ S H) s l) d P t =
    Shift.expr (Shift.jets (continued K r q σ S H) s l) d P t := by
  have h : (fun i => Shift.jets (logSpotObservable K r q σ S H) s l i t) =
      fun i => Shift.jets (continued K r q σ S H) s l i t := by
    funext i
    have he : logSpotObservable K r q σ S H =ᶠ[𝓝 (t+s i.1)] continued K r q σ S H :=
      ((open_dates hK hr hq hσ S).eventually_mem (ht i.1)).mono
        fun _ hx => observed_eq hK hr hq hσ hx H
    rw [Shift.jets,Shift.jets,iteratedDeriv_comp_add_const,iteratedDeriv_comp_add_const]
    exact he.iteratedDeriv_eq _
  unfold Shift.expr
  rw [h]

theorem shift_finite (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (hH : H ≠ 0) (hs : Function.Injective s)
    (P : ℕ → MvPolynomial (Fin m × Fin l) ℂ) (hp : ∃ j ≤ d, P j ≠ 0)
    {C : Set ℝ} (hc : IsCompact C) (ht : ∀ t ∈ C, ∀ i, t+s i ∈ continuationTimes K r q σ S) :
    {t ∈ C | Shift.expr (Shift.jets (logSpotObservable K r q σ S H) s l) d P t = 0}.Finite := by
  apply (Shift.finite_zeros (continued_analytic hr hq hσ K S H)
    (continued_regular hK hr hq hσ S hH hs l).1 P hp hc (fun _ hx i => (ht _ hx i).1)).subset
  rintro t ⟨hx,hz⟩
  exact ⟨hx,(shifted_agree hK hr hq hσ H l d P (ht t hx)).symm.trans hz⟩

theorem shift_grid (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (hS : perpetualBoundary K r q σ < S) (hH : H ≠ 0) (hs : Function.Injective s)
    (P : ℕ → MvPolynomial (Fin m × Fin l) ℂ) (hp : ∃ j ≤ d, P j ≠ 0)
    {t : ℕ → ℝ} (hg : Shift.Grid t) :
    ∃ᶠ n in atTop, Shift.expr (Shift.jets (logSpotObservable K r q σ S H) s l) d P (t n) ≠ 0 := by
  have hu : ∀ᶠ n in atTop, ∀ i, t n+s i ∈ continuationTimes K r q σ S := by
    apply eventually_all.mpr
    intro i
    apply (tendsto_atTop_add_const_right _ (s i) hg.far).eventually
    exact (eventually_gt_atTop (0:ℝ)).and
      ((perpetual_limit hK hr hq hσ).eventually (gt_mem_nhds hS))
  have hf := (continued_regular hK hr hq hσ S hH hs l).grid hg P hp
  exact (hf.and_eventually hu).mono fun _ h =>
    (shifted_agree hK hr hq hσ H l d P h.2).trans_ne h.1

end
end AmericanPutConvexity.Price
