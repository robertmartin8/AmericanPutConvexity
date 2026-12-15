import AmericanPutConvexity.Price.Extension
import AmericanPutConvexity.Price.Obstruction
import AmericanPutConvexity.Hypertranscendence

/-! # Price hypertranscendence in spot in the original financial units -/

namespace AmericanPutConvexity.Price
open Set Filter Stopping Geometry Hyper StatementCheck
open Boundary (normalizedRate)
open scoped Topology
noncomputable section

variable {k h K r q σ τ t S x : ℝ}

def extension (k h t x : ℝ) :=
  branch k (k-h-1) (canonicalLogBoundary k h) 0 x t

theorem extension_analytic (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (x : ℝ) :
    AnalyticAt ℝ (extension k h t) x := by
  obtain ⟨_,hB⟩ := canonical_chart hk hh ht
  exact hB.space k (k-h-1) 0 x

theorem extension_infinite (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    (hf : FreeAt (canonicalLogBoundary k h) t) :
    ¬ FiniteDataAt (extension k h t) (canonicalLogBoundary k h t) := by
  obtain ⟨_,hB⟩ := canonical_chart hk hh ht
  refine infinite_wall_data (k := k) (c := k-h-1) hB.real hf ?_ ?_
  · rw [wall_gamma hB.real,weak_exp_boundary hk hh ht]
    exact (sub_pos.mpr (canonical_carry_strict hk hh ht)).ne'
  · intro j
    unfold extension
    rw [hB.iter k (k-h-1) j]
    exact branch_contact _ _ _ _ _

/-- Every positive strike has the same exceptional set, in original maturity units. -/
def exceptional (r q σ : ℝ) : Set ℝ :=
  {τ | 0 < τ ∧ ¬ FreeAt (canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ))
    (σ^2/2*τ)}

theorem countable_exceptional_dates (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    (exceptional r q σ).Countable := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  apply ((boundary_exceptional hk hh).preimage
    (mul_right_injective₀ (by positivity : σ^2/2 ≠ 0))).mono
  rintro τ ⟨ht,hf⟩
  exact ⟨by change 0 < σ^2/2*τ; positivity,hf⟩

theorem boundary_units (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : 0 < τ) : boundary K r q σ τ =
      K * Real.exp (canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ)) :=
  (boundary_eq hK hr hσ τ ht).trans (physical_normalization hK hr hq hσ ht)

theorem boundary_bounds (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : 0 < τ) : 0 < boundary K r q σ τ ∧ boundary K r q σ τ < K := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  rw [boundary_units hK hr hq hσ ht]
  exact ⟨by positivity,mul_lt_of_lt_one_right hK (Real.exp_lt_one_iff.mpr
    (weak_log_neg hk hh (by positivity)))⟩

theorem continuation_price (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : 0 < τ) (hs : boundary K r q σ τ ≤ S) :
    value K r q σ S τ = K * extension (normalizedRate r σ) (normalizedRate q σ)
      (σ^2/2*τ) (Real.log (S/K)) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have hS := (boundary_bounds hK hr hq hσ ht).1.trans_le hs
  rw [value_eq,brownianUsualAmericanPut_normalization hK hr.le hσ hS,
    Real.coe_toNNReal τ ht.le]
  apply congrArg (K * ·)
  apply (branch_eq_price hk hh (by positivity) _).symm
  rw [Real.le_log_iff_exp_le (div_pos hS hK),le_div_iff₀ hK,mul_comm]
  rwa [boundary_units hK hr hq hσ ht] at hs

theorem spot_analytic (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : 0 < τ) (hs : boundary K r q σ τ < S) :
    AnalyticAt ℝ (fun y => value K r q σ y τ) S := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have hS := (boundary_bounds hK hr hq hσ ht).1.trans hs
  have ha : AnalyticAt ℝ (fun y => Real.log (y/K)) S :=
    (analyticAt_id.div analyticAt_const hK.ne').log (div_pos hS hK)
  apply ((show AnalyticAt ℝ (fun _ => K) S from analyticAt_const).fun_mul ((extension_analytic hk hh
    (by positivity : 0 < σ^2/2*τ) _).comp (f := fun y => Real.log (y/K)) ha)).congr
  exact (eventually_gt_nhds hs).mono fun y hy => (continuation_price hK hr hq hσ ht hy.le).symm

theorem spot (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : 0 < τ) (he : τ ∉ exceptional r q σ) :
    HyperOn (fun S => value K r q σ S τ) (Ioi (boundary K r q σ τ)) := by
  let k := normalizedRate r σ
  let h := normalizedRate q σ
  let t := σ^2/2*τ
  have hk : 0 < k := by unfold k normalizedRate; positivity
  have hh : 0 ≤ h := by unfold h normalizedRate; positivity
  have ht' : 0 < t := by unfold t; positivity
  have hf : FreeAt (canonicalLogBoundary k h) t := by_contra fun hn => he ⟨ht,hn⟩
  have hn := extension_infinite hk hh ht' hf
  have ha := extension_analytic hk hh ht'
  refine hyper_on_of_extension (U := Ioi 0) isOpen_Ioi isPreconnected_Ioi ?_
    (show 0 < K * Real.exp (canonicalLogBoundary k h t) by positivity)
    (infinite_stock_data hK (ha _) hn) ?_
  · intro y hy
    have hl : AnalyticAt ℝ (fun y => Real.log (y/K)) y :=
      (analyticAt_id.div analyticAt_const hK.ne').log (div_pos hy hK)
    exact analyticAt_const.fun_mul ((ha _).comp (f := fun y => Real.log (y/K)) hl)
  · intro y hy
    refine ⟨(boundary_bounds hK hr hq hσ ht).1.trans hy,?_⟩
    filter_upwards [Ioi_mem_nhds (show boundary K r q σ τ < y from hy)] with z hz
    exact (continuation_price hK hr hq hσ ht (le_of_lt hz)).symm

theorem log_spot (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : 0 < τ) (he : τ ∉ exceptional r q σ) :
    HyperOn (fun x => value K r q σ (K * Real.exp x) τ)
      (Ioi (Real.log (boundary K r q σ τ / K))) := by
  let k := normalizedRate r σ
  let h := normalizedRate q σ
  let t := σ^2/2*τ
  have hk : 0 < k := by unfold k normalizedRate; positivity
  have hh : 0 ≤ h := by unfold h normalizedRate; positivity
  have ht' : 0 < t := by unfold t; positivity
  have hf : FreeAt (canonicalLogBoundary k h) t := by_contra fun hn => he ⟨ht,hn⟩
  have hn := extension_infinite hk hh ht' hf
  have hinf : ¬ FiniteDataAt (fun y => K * extension k h t y) (canonicalLogBoundary k h t) := by
    intro hfin
    apply hn
    simpa only [inv_mul_cancel_left₀ hK.ne'] using hfin.smul K⁻¹
  have ha := extension_analytic hk hh ht'
  rw [boundary_units hK hr hq hσ ht,mul_div_cancel_left₀ _ hK.ne',Real.log_exp]
  refine hyper_on_of_extension (U := univ) isOpen_univ isPreconnected_univ
    (fun y _ => analyticAt_const.fun_mul (ha y)) (mem_univ _) hinf ?_
  intro y hy
  refine ⟨mem_univ _,?_⟩
  filter_upwards [Ioi_mem_nhds (show canonicalLogBoundary k h t < y from hy)] with z hz
  have hs : boundary K r q σ τ ≤ K * Real.exp z := by
    rw [boundary_units hK hr hq hσ ht]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt hz)) hK.le
  rw [continuation_price hK hr hq hσ ht hs,mul_div_cancel_left₀ _ hK.ne',Real.log_exp]

end
end AmericanPutConvexity.Price
