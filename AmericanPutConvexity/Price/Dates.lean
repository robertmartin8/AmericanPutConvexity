import AmericanPutConvexity.Price.Maturity

/-! # Physical dates of continuation and spatial observations -/

namespace AmericanPutConvexity
open Set Filter Stopping Geometry Hyper
open Boundary (normalizedRate)
open scoped Topology
noncomputable section

namespace StatementCheck

def continuationTimes (K r q σ S : ℝ) :=
  {τ : ℝ | 0 < τ ∧ boundary K r q σ τ < S}

def perpetualBoundary (K r q σ : ℝ) :=
  K * floorPrice (normalizedRate r σ) (normalizedRate q σ)

/-- Polynomial H in the log-spot derivative, applied before fixing S. -/
def logSpotObservable (K r q σ S : ℝ) (H : Polynomial ℂ) (τ : ℝ) :=
  ∑ i ∈ Finset.range (H.natDegree+1), H.coeff i *
    Complex.ofReal (iteratedDeriv i (fun x => value K r q σ (S * Real.exp x) τ) 0)

def complexArguments (m : ℕ) (f : ℝ → ℂ) (t : ℝ) (i : Option (Fin m)) :=
  Option.elim i (t:ℂ) fun j => iteratedDeriv j.val f t

end StatementCheck

namespace Price
open StatementCheck
variable {K r q σ τ S : ℝ}

theorem open_dates (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) (S : ℝ) :
    IsOpen (continuationTimes K r q σ S) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨ht,hs⟩
  have hc : ContinuousAt (boundary K r q σ) t := by
    have h := (Complex.reCLM.continuous.continuousAt.comp
      ((physical_analytic hK hr hq hσ).2 t ht).continuousAt)
    apply h.congr
    filter_upwards [lt_mem_nhds ht] with u hu
    exact (boundary_eq hK hr hσ u hu).symm
  filter_upwards [lt_mem_nhds ht,hc.eventually (gt_mem_nhds hs)] with s hu hv using ⟨hu,hv⟩

theorem perpetual_limit (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    Tendsto (boundary K r q σ) atTop (𝓝 (perpetualBoundary K r q σ)) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate;positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate;positivity
  have ha := tendsto_id.const_mul_atTop (show 0 < σ^2/2 by positivity)
  apply (((canonical_stock_limit hk hh).comp ha).const_mul K).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with τ ht
  rw [boundary_units hK hr hq hσ ht,weak_exp_boundary hk hh (by positivity)]
  rfl

theorem above_floor (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : 0 < τ) : perpetualBoundary K r q σ ≤ boundary K r q σ τ := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate;positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate;positivity
  rw [boundary_units hK hr hq hσ ht,weak_exp_boundary hk hh (by positivity)]
  exact mul_le_mul_of_nonneg_left (stock_floor hk hh (by positivity)) hK.le

theorem dates_iff (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) (S : ℝ) :
    (continuationTimes K r q σ S).Nonempty ↔ perpetualBoundary K r q σ < S := by
  constructor
  · rintro ⟨t,ht,hs⟩
    exact (above_floor hK hr hq hσ ht).trans_lt hs
  · intro hs
    exact ((eventually_gt_atTop (0:ℝ)).and
      ((perpetual_limit hK hr hq hσ).eventually (gt_mem_nhds hs))).exists

def offset (K r q σ S : ℝ) :=
  Real.log (S/K) - Real.log (floorPrice (normalizedRate r σ) (normalizedRate q σ))

def continued (K r q σ S : ℝ) (H : Polynomial ℂ) (τ : ℝ) :=
  (K:ℂ) * observed (normalizedRate r σ) (normalizedRate q σ) (offset K r q σ S) H (σ^2/2*τ)

theorem price_jet (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : τ ∈ continuationTimes K r q σ S) (i : ℕ) :
    let k := normalizedRate r σ
    let h := normalizedRate q σ
    iteratedDeriv i (fun x => value K r q σ (S * Real.exp x) τ) 0 =
      K * branch k (k-h-1) (canonicalLogBoundary k h) i (Real.log (S/K)) (σ^2/2*τ) := by
  intro k h
  have hk : 0 < k := by unfold k normalizedRate;positivity
  have hh : 0 ≤ h := by unfold h normalizedRate;positivity
  have hs := (boundary_bounds hK hr hq hσ ht.1).1.trans ht.2
  have hh' : ContinuousAt (fun x => S * Real.exp x) 0 := by fun_prop
  have he : (fun x => value K r q σ (S * Real.exp x) τ) =ᶠ[𝓝 0]
      (fun x => K * extension k h (σ^2/2*τ) (Real.log (S/K) + x)) := by
    have hu : boundary K r q σ τ < S * Real.exp 0 := by simpa using ht.2
    filter_upwards [hh'.eventually (lt_mem_nhds hu)] with x hx
    rw [continuation_price hK hr hq hσ ht.1 (le_of_lt hx),
      show S * Real.exp x / K = S/K * Real.exp x by ring,
      Real.log_mul (div_pos hs hK).ne' (Real.exp_pos _).ne',Real.log_exp]
  obtain ⟨_,hb⟩ := canonical_chart hk hh (show 0 < σ^2/2*τ from mul_pos (by positivity) ht.1)
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_add]
  simp only [add_zero]
  unfold extension
  rw [hb.iter]

theorem observed_eq (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : τ ∈ continuationTimes K r q σ S) (H : Polynomial ℂ) :
    logSpotObservable K r q σ S H τ = continued K r q σ S H τ := by
  rw [logSpotObservable,continued,observed,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [price_jet hK hr hq hσ ht i,offset,add_sub_cancel,Complex.ofReal_mul,mul_left_comm]

end Price
end
end AmericanPutConvexity
