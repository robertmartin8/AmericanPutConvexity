import AmericanPutConvexity.Price.AtCenters
import AmericanPutConvexity.Price.Formula

/-! # Hypertranscendence in time of the entire spatial continuation -/

namespace AmericanPutConvexity.Price
open Hyper Hyper.Packet Filter Set
open Hyper.Wall (drift)
open scoped Topology
noncomputable section

variable {k h : ℝ} {H : Polynomial ℂ}

theorem polynomial_symbol (a : ℂ) (H : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun y => -H.eval (y-a)) z := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact (Finset.analyticAt_fun_sum _ (fun i _ =>
    analyticAt_const.fun_mul ((analyticAt_id.fun_sub analyticAt_const).fun_pow i))).neg

theorem observed_modes (hk : 0 < k) (hh : 0 ≤ h) (d : ℝ) (hH : H ≠ 0) :
    ∃ U v A b, Rep U (speed k h^2) (fun t => observed k h d H t - stationary k h d H) v ∧
      A ≠ 0 ∧ PowerSeries.coeff 0 b = 0 ∧ EscapesFiniteFields b ∧
      ∀ n, Modes (speed k h^2) A v b n := by
  have hρ := pow_pos (speed_pos hk h) 2
  obtain ⟨T,w,_,hw⟩ := canonical_spectrum hk hh
  obtain ⟨a,ha,_⟩ := canonicalCutRecurrence (speed k h) (gamma k h) (speed_pos hk h)
  obtain ⟨A,hA,hmode⟩ := canonical_fourier_modes hk hh hw ha
  obtain ⟨U,v,hv,hr⟩ := (observed_readout hk hh hw d H).responds hk hw.toSpectrum
  have hx := hr.modes hρ hw.toSpectrum
    (response_entire k h d (polynomial_symbol (drift k h) H)) ha.zero hmode
  exact ⟨U,v,A,_,hv,hA,mode_zero _ _ _,observed_escapes hk d ha hH,hx⟩

theorem observed_tail (hk : 0 < k) (hh : 0 ≤ h) (d : ℝ) (hH : H ≠ 0) :
    TailHypertranscendental (observed k h d H) := by
  have hρ := pow_pos (speed_pos hk h) 2
  obtain ⟨U,v,A,b,hv,hA,h₀,he,hx⟩ := observed_modes hk hh d hH
  obtain ⟨W,hW⟩ := windows_exists U hρ hA
  apply TailHypertranscendental.of_sub (c := stationary k h d H)
  have hr' : W.R (fun t => observed k h d H t - stationary k h d H) b := by
    rw [hW]
    exact Or.inr ⟨v,hv,h₀,hx⟩
  intro m n Q hQ
  exact W.tail_hyper hr' he
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hρ.ne')) Q hQ

theorem observed_analytic (hk : 0 < k) (hh : 0 ≤ h) (d : ℝ) (H : Polynomial ℂ) :
    AnalyticOnNhd ℝ (observed k h d H) (Ioi 0) := by
  intro t ht
  obtain ⟨_,hb⟩ := canonical_chart hk hh ht
  unfold observed
  refine Finset.analyticAt_fun_sum _ (fun i _ => analyticAt_const.fun_mul ?_)
  exact (Complex.ofRealCLM.analyticAt _).comp
    (hb.time k (k-h-1) i (Real.log (floorPrice k h)+d)).real

/-- No exceptional spatial observation points. Agreement with the stopping
value will only be used locally, inside continuation. -/
theorem observed_hyper (hk : 0 < k) (hh : 0 ≤ h) (d : ℝ) (hH : H ≠ 0) :
    LocallyHypertranscendental (observed k h d H) :=
  TailHypertranscendental.local_of_analytic (observed_tail hk hh d hH) (observed_analytic hk hh d H)

end
end AmericanPutConvexity.Price
