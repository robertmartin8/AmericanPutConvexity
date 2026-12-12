import AmericanPutConvexity.Hyper.Regular
import AmericanPutConvexity.Hyper.ExpDecay

/-! # The exercise boundary of the canonical Brownian stopping problem

The price is normalized to strike 1 and volatility √2. The public results
in this file distinguish the unconditional maturity limit from the
conditional differential-transcendence results. In particular, the
construction of LogTransform is a separate analytic problem.
-/

namespace AmericanPutConvexity.Hyper
open Filter Stopping
open scoped Topology

variable {k h : ℝ}

theorem canonical_log_limit (hk : 0 < k) (hh : 0 ≤ h) :
    Tendsto (canonicalLogBoundary k h) atTop (𝓝 (Real.log (floorPrice k h))) := by
  have ht : Tendsto (logGap k h) atTop (𝓝 0) :=
    (log_gap_decay hk hh).trans_tendsto (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (pow_pos (speed_pos hk h) 2))))
  have hr := (Complex.continuous_re.tendsto _).comp ht
  simpa [Function.comp_def, logGap, logPrice] using hr.add_const (Real.log (floorPrice k h))

theorem canonical_stock_limit (hk : 0 < k) (hh : 0 ≤ h) :
    Tendsto (canonicalStockBoundary k h) atTop (𝓝 (floorPrice k h)) := by
  have ht := (canonical_log_limit hk hh).rexp
  rw [Real.exp_log (floor_pos hk h)] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact Real.exp_log ((floor_pos hk h).trans_le (stock_floor hk hh ht))

theorem canonical_regular_of_bounds (hk : 0 < k) (hh : 0 ≤ h)
    (ha : AnalyticOnNhd ℝ (logGap k h) (Set.Ioi 0))
    (hb : ∀ j : ℕ, ∃ A : ℝ, ∀ᶠ t in atTop, ‖iteratedDeriv j (logGap k h) t‖ ≤ A) :
    LateRegularity (logGap k h) :=
  ⟨ha,hb,_,pow_pos (speed_pos hk h) 2,log_gap_decay hk hh⟩

/-- Conditional result on the logarithm of the actual exercise boundary.
No leading coefficient sequence or formal transcendence premise occurs. -/
theorem canonical_log_hyper_of_transform (hk : 0 < k)
    (ha : AnalyticOnNhd ℝ (logGap k h) (Set.Ioi 0))
    (d : LogTransform (logGap k h) (speed k h) (gamma k h)) :
    LocallyHypertranscendental (logPrice k h) :=
  LocallyHypertranscendental.of_sub (c := (Real.log (floorPrice k h) : ℂ))
    (d.hyper (speed_pos hk h) ha)

/-- Conditional result for both observables. Locality and the additional
product rules are used only for the stock observable. -/
theorem canonical_hyper_of_transform (hk : 0 < k) (hh : 0 ≤ h)
    (ha : AnalyticOnNhd ℝ (logGap k h) (Set.Ioi 0))
    (d : LogTransform (logGap k h) (speed k h) (gamma k h))
    (hl : d.respects_regular) (hj : CompatibleJets d.base (stockGap k h)) :
    LocallyHypertranscendental (logPrice k h) ∧ LocallyHypertranscendental (stockPrice k h) := by
  refine ⟨canonical_log_hyper_of_transform hk ha d, ?_⟩
  have he : ∀ t : ℝ, 0 < t → stockGap k h t =
      (floorPrice k h : ℂ) * (Complex.exp (logGap k h t) - 1) :=
    fun _ ht => stock_gap_eq hk hh ht
  have hs : AnalyticOnNhd ℝ (stockGap k h) (Set.Ioi 0) := by
    intro t ht
    have hex : AnalyticAt ℝ Complex.exp (logGap k h t) := analyticAt_cexp.restrictScalars
    have hloc : stockGap k h =ᶠ[𝓝 t]
        (fun x => (floorPrice k h : ℂ) * (Complex.exp (logGap k h x) - 1)) :=
      (lt_mem_nhds (show 0 < t from ht) : ∀ᶠ x in 𝓝 t, 0 < x).mono he
    apply AnalyticAt.congr _ hloc.symm
    exact (analyticAt_const (v := (floorPrice k h : ℂ))).mul
      ((hex.comp (ha t ht)).sub (analyticAt_const (v := 1)))
  have h0 : Tendsto (logGap k h) atTop (𝓝 0) := by
    unfold logGap logPrice
    simpa using (canonical_log_limit hk hh).ofReal.sub_const
      (Real.log (floorPrice k h) : ℂ)
  have hg : LocallyHypertranscendental (stockGap k h) :=
    d.stock_hyper (speed_pos hk h) (Complex.ofReal_ne_zero.mpr (floor_pos hk h).ne')
      (canonical_locality hk hh hl) (measurable_log_gap hk h) (measurable_stock_gap hk h)
      h0 ((eventually_gt_atTop (0 : ℝ)).mono he) hs hj
  apply LocallyHypertranscendental.of_sub (c := (floorPrice k h : ℂ))
  exact @hg

end AmericanPutConvexity.Hyper
