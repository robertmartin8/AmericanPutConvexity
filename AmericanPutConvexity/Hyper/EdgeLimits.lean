import AmericanPutConvexity.Hyper.EdgeAverage
import AmericanPutConvexity.Hyper.EdgePut
import AmericanPutConvexity.Geometry.MixedTail

/-! # Pointwise sharp tails and eventual signs for the stopping boundary -/
namespace AmericanPutConvexity.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff ComplexOrder
noncomputable section

open Geometry Stopping
variable {k h : ℝ}

/-- Amplitude extracted from the first sheet, in normalized time. -/
def putEdge (k h : ℝ) : ℝ :=
  (edgeCoefficient (firstSheet k h (balanceEntire k h))).re

theorem edge_put_fourier (hk : 0 < k) (hh : 0 ≤ h) :
    EdgeBranch (edgeSignal (speed k h ^ 2) (realLogGap k h))
      (firstSheet k h (balanceEntire k h)) := by
  obtain ⟨hm,_,_,⟨_,hb⟩,hi⟩ := edge_put_bounds hk hh
  refine edge_transfer ?_ hi hb ?_ (pow_pos (speed_pos hk h) 2)
    (edge_put_analytic hk hh) (edge_put_match hk hh)
  · unfold edgeSignal
    apply Measurable.ite measurableSet_Ioi _ measurable_const
    exact Complex.measurable_ofReal.comp
      (((measurable_const.mul measurable_id').exp).mul hm)
  · intro t ht
    simp [edgeSignal,not_lt.mpr ht]

theorem canonical_log_edge (hk : 0 < k) (hh : 0 ≤ h) :
    Tendsto (fun t => tailWeight (speed k h ^ 2) t * realLogGap k h t)
      atTop (𝓝 (putEdge k h)) := by
  obtain ⟨hm,hf,hp,⟨_,hb⟩,hi⟩ := edge_put_bounds hk hh
  have hu := edge_tauberian (pow_pos (speed_pos hk h) 2) hf hm hp hb hi
    (edge_put_fourier hk hh)
  have hratio := (rayWeight_ratio (3/2) 1).inv₀ one_ne_zero
  rw [inv_one] at hratio
  rw [putEdge]
  have hlim := hratio.mul hu
  rw [one_mul] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp' : 0 < t := zero_lt_one.trans ht
  have he : rayWeight (3/2) (t-1) = t * Real.sqrt t := by
    rw [rayWeight, max_eq_left (sub_nonneg.mpr ht.le),
      show 1+(t-1) = t by ring, show (3/2:ℝ) = 1 + 1/2 by ring,
      Real.rpow_add hp',Real.rpow_one,Real.sqrt_eq_rpow]
  have hn : rayWeight (3/2) t ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith [le_max_right t (0:ℝ)] : 0 < 1 + max t 0) _).ne'
  rw [he,edgeSignal,if_pos hp',Complex.ofReal_re,edgeWeight,tailWeight,inv_div]
  field_simp

theorem putEdge_pos (hk : 0 < k) (hh : 0 ≤ h) : 0 < putEdge k h := by
  obtain ⟨c,hc,hl⟩ := canonical_weighted_floor hk hh
  refine hc.trans_le (ge_of_tendsto (canonical_log_edge hk hh) ?_)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  exact hl t ht (zero_lt_one.trans_le ht)

theorem canonical_stock_edge (hk : 0 < k) (hh : 0 ≤ h) :
    Tendsto (fun t => tailWeight (speed k h ^ 2) t * realStockGap k h t)
      atTop (𝓝 (putEdge k h * floorPrice k h)) := by
  apply ((canonical_log_edge hk hh).mul (canonical_gap_ratio hk hh)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hn := (sub_pos.mpr (log_floor_strict hk hh ht)).ne'
  unfold realLogGap realStockGap
  field_simp

/-- Every fixed mixed difference eventually has the expected sign, with
its exact asymptotic ratio, simultaneously for both gaps. No regularity,
heat law or spectral assumption is imposed on the exercise boundary. -/
theorem canonical_stencil_limit (hk : 0 < k) (hh : 0 ≤ h) (ds : List ℝ)
    (hd : ∀ x ∈ ds, 0 < x) :
    let u := realLogGap k h
    let v := realStockGap k h
    let C := stencilFactor (speed k h ^ 2) ds
    Tendsto (fun t => mixedDiff ds u t / u t) atTop (𝓝 C) ∧
    Tendsto (fun t => mixedDiff ds v t / v t) atTop (𝓝 C) ∧
    ∀ᶠ t in atTop, 0 < mixedDiff ds u t ∧ 0 < mixedDiff ds v t := by
  have hr := pow_pos (speed_pos hk h) 2
  have ha := putEdge_pos hk hh
  obtain ⟨hu,hp⟩ := mixedDiff_tail hr ha (canonical_log_edge hk hh) ds hd
  obtain ⟨hv,hq⟩ := mixedDiff_tail hr (mul_pos ha (floor_pos hk h))
    (canonical_stock_edge hk hh) ds hd
  exact ⟨hu,hv,hp.and hq⟩

end
end AmericanPutConvexity.Hyper
