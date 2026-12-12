import AmericanPutConvexity.Hyper.PacketPhysical
import AmericanPutConvexity.Hyper.WallLaw
import AmericanPutConvexity.Hyper.WallContinuation

/-! # Hypertranscendence of the optimal exercise boundary -/

namespace AmericanPutConvexity.Hyper
open Filter Set MeasureTheory PowerSeries Packet
open scoped Topology ContDiff
noncomputable section

open Wall
variable {k h : ℝ}

/-- The entire continuation of the normalized carrying cost. -/
private def wallCost (k h : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((Wall.drift k h:ℂ)*z) *
    ((k:ℂ) - (h:ℂ) * floorPrice k h * Complex.exp z) / beta k h

theorem Wall.Market.model {D : Wall.Data} (hd : Wall.Market D k h)
    (hk : 0 < k) (hh : 0 ≤ h) : ∃ Q, D.Model Q := by
  refine ⟨wallCost k h,hd.exterior hk hh,hd.lip hk hh,?_,?_⟩
  · intro y
    rw [hd.cost,carry,wallCost]
    push_cast
    rfl
  · unfold wallCost
    fun_prop

theorem canonical_gap_analytic (hk : 0 < k) (hh : 0 ≤ h) :
    AnalyticOnNhd ℝ (logGap k h) (Ioi 0) := by
  obtain ⟨D,hd⟩ := market_exists hk hh
  obtain ⟨Q,hm⟩ := hd.model hk hh
  simpa only [hd.gap, realLogGap, Complex.ofReal_sub] using!
    Wall.Data.analytic hm

/-- A holomorphic extension on a full half-plane with a uniform vertical majorant. -/
theorem canonical_gap_half_plane (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ T G g, 0 < T ∧ HalfPlaneBound G g T (speed k h ^ 2) ∧
      ∀ t : ℝ, T < t → logGap k h t = G t := by
  obtain ⟨D,hd⟩ := market_exists hk hh
  obtain ⟨Q,hm⟩ := hd.model hk hh
  obtain ⟨T,G,g,ht,hb,hg⟩ := Wall.Data.spectrum_bound hm
  refine ⟨T,G,g,ht,hd.rate ▸ hb,?_⟩
  intro t hu
  rw [hg t hu,hd.gap,realLogGap,Complex.ofReal_sub]
  rfl

theorem canonical_spectrum (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ T w, 0 < T ∧ Rep T (speed k h ^ 2) (logGap k h) w := by
  obtain ⟨T,G,g,ht,hb,hf⟩ := canonical_gap_half_plane hk hh
  exact ⟨T,_,ht,hb.packet_rep ((eventually_gt_atTop T).mono hf)⟩

/-- Neither the optimal stock price for exercise nor its logarithm solves
a nonzero algebraic differential equation over ℂ(t) on any open interval
of positive remaining maturities. The boundaries use Brownian optimal stopping
with strike 1, volatility √2, rate k and dividend yield h. -/
theorem canonical_hypertranscendence (hk : 0 < k) (hh : 0 ≤ h) :
    LocallyHypertranscendental (logPrice k h) ∧
      LocallyHypertranscendental (stockPrice k h) := by
  obtain ⟨T,w,_,hw⟩ := canonical_spectrum hk hh
  exact canonical_hyper_of_spectrum hk hh (canonical_gap_analytic hk hh) hw

theorem canonical_signed_density (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ (T : ℝ) (w : ℝ → ℝ), 0 < T ∧ Continuous w ∧ (∀ x < speed k h ^ 2, w x = 0) ∧
      ∀ t : ℝ, T < t → Integrable (fun x => Real.exp (-t*x) * w x) ∧
        realLogGap k h t = ∫ x, Real.exp (-t*x) * w x := by
  obtain ⟨T,G,g,ht,hb,hf⟩ := canonical_gap_half_plane hk hh
  obtain ⟨w,hc,hs,hw⟩ := hb.signed_laplace
  refine ⟨T,w,ht,hc,hs,?_⟩
  intro t hu
  refine ⟨(hw t hu).1,?_⟩
  rw [(hw t hu).2,← hf t hu]
  simp [realLogGap,logGap,logPrice]

theorem canonical_analytic (hk : 0 < k) (hh : 0 ≤ h) :
    AnalyticOnNhd ℝ (logPrice k h) (Ioi 0) ∧ AnalyticOnNhd ℝ (stockPrice k h) (Ioi 0) := by
  have ha := canonical_gap_analytic hk hh
  constructor
  · intro t ht
    have hr := (ha t ht).add (analyticAt_const (v:=(Real.log (floorPrice k h):ℂ)))
    simpa only [Pi.add_def,logGap,sub_add_cancel] using hr
  · intro t ht
    have hex : AnalyticAt ℝ Complex.exp (logGap k h t) := analyticAt_cexp.restrictScalars
    apply ((analyticAt_const (v := (floorPrice k h : ℂ))).mul (hex.comp (ha t ht))).congr
    filter_upwards [lt_mem_nhds (show 0<t from ht)] with x hx
    have hxg := stock_gap_eq hk hh hx
    unfold stockGap at hxg
    change (floorPrice k h : ℂ) * Complex.exp (logGap k h x) = _
    linear_combination -hxg

end
end AmericanPutConvexity.Hyper
