import AmericanPutConvexity.Stopping.ActualComparisonIntervals
import AmericanPutConvexity.Hyper.WeakCarry
import AmericanPutConvexity.Hyper.WeakContact
import AmericanPutConvexity.Hyper.Barrier

/-! # Positive-time exercise with dividends above the interest rate -/
namespace AmericanPutConvexity.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

def expiryWall (k h : ℝ) : ℝ := Real.log (k/h)

/-- Replace only the value at zero by the right limit. -/
def rightBoundary (k h t : ℝ) : ℝ :=
  if t = 0 then expiryWall k h else canonicalLogBoundary k h t

theorem rightBoundary_eq {k h t : ℝ} (ht : 0 < t) :
    rightBoundary k h t = canonicalLogBoundary k h t := if_neg ht.ne'

def chordCap (k h : ℝ) : ℝ :=
  min (expiryWall k h) (Real.log (Hyper.floorPrice k h +
    Real.exp (Hyper.gamma k h * Real.log (Hyper.floorPrice k h)) / (1+Hyper.beta k h)))

theorem cap_le_wall (k h : ℝ) : chordCap k h ≤ expiryWall k h := min_le_left _ _

theorem wall_exp {k h : ℝ} (hk : 0 < k) (hkh : k < h) :
    Real.exp (expiryWall k h) = k/h := Real.exp_log (div_pos hk (hk.trans hkh))

theorem wall_neg {k h : ℝ} (hk : 0 < k) (hkh : k < h) :
    expiryWall k h < 0 :=
  Real.log_neg (div_pos hk (hk.trans hkh)) ((div_lt_one (hk.trans hkh)).mpr hkh)

structure TailSolution (k h : ℝ) (p : ℝ → ℝ → ℝ) (b : ℝ → ℝ) : Prop where
  rate_pos : 0 < k
  dividend_nonneg : 0 ≤ h
  dividend_gt_rate : k < h
  boundary_initial : b 0 = expiryWall k h
  wall_bound : ∀ t, 0 ≤ t → b t ≤ expiryWall k h
  boundary_continuous : ContinuousOn b (Ici 0)
  price_continuous : ContinuousOn (fun z : ℝ × ℝ => p z.1 z.2) {z | 0 ≤ z.2}
  price_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => p z.1 z.2) (continuationRegion b)
  initial : ∀ x, p x 0 = putPayoff x
  dominates : ∀ x t, 0 ≤ t → putPayoff x ≤ p x t
  bounded : ∀ x t, 0 ≤ t → p x t ≤ 1
  exercise : ∀ x t, 0 < t → x ≤ b t → p x t = 1-Real.exp x
  continuation : ∀ x t, 0 < t → b t < x → putPayoff x < p x t
  equation : ∀ x t, 0 < t → b t < x →
    deriv (p x) t = dividendSpatialOperator k h (fun y => p y t) x
  smooth_fit : ∀ t, 0 < t → HasDerivWithinAt (fun x => p x t)
    (-Real.exp (b t)) (Ici (b t)) (b t)
  gradient_trace : ∀ t, 0 < t → Tendsto (fun x => deriv (fun y => p y t) x)
    (𝓝[>] (b t)) (𝓝 (-Real.exp (b t)))
  decay : ∀ t, 0 ≤ t → Tendsto (fun x => p x t) atTop (𝓝 0)

namespace TailSolution
variable {k h : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

theorem boundary_nonpos (hp : TailSolution k h p b) {t : ℝ} (ht : 0 < t) :
    b t ≤ 0 := by
  have hv := (putPayoff_nonneg (b t)).trans (hp.dominates (b t) t ht.le)
  rw [hp.exercise (b t) t ht le_rfl] at hv
  exact Real.exp_le_one_iff.mp (by linarith)

theorem price_contDiffAt (hp : TailSolution k h p b)
    {x t : ℝ} (ht : 0 < t) (hx : b t < x) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => p z.1 z.2) (x,t) := by
  have hb : ContinuousAt b t := hp.boundary_continuous.continuousAt (Ici_mem_nhds ht)
  have hbt : ContinuousAt (fun z : ℝ × ℝ => b z.2) (x,t) := hb.comp continuousAt_snd
  have ht' : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,t), 0 < z.2 :=
    continuousAt_const.eventually_lt continuousAt_snd ht
  have hx' : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,t), b z.2 < z.1 :=
    hbt.eventually_lt continuousAt_fst hx
  exact hp.price_smooth.contDiffAt (ht'.and hx')

end TailSolution

end
end AmericanPutConvexity.Geometry
