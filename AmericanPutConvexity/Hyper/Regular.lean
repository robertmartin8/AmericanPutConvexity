import AmericanPutConvexity.Hyper.Rate
import AmericanPutConvexity.Hyper.Observable

/-! # No contribution from a Taylor remainder in the initial half-plane

For any measurable error bounded in the tail by a multiple of the
(n+1)-st power of the log gap, the integral converges and is holomorphic
through the nth threshold. It suffices that the jump operation annihilate
functions holomorphic there.
-/

namespace AmericanPutConvexity.Hyper
open Filter Stopping MeasureTheory
open scoped Topology

variable {k h : ℝ}

theorem measurable_stock_gap (hk : 0 < k) (h : ℝ) : Measurable (stockGap k h) := by
  have hm : Measurable (canonicalStockBoundary k h) :=
    (canonicalStockBoundary_antitone hk.le).measurable
  unfold stockGap stockPrice
  fun_prop

def RegularPast (n : ℕ) (v : ℝ) (e : ℝ → ℂ) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ (∀ z : ℂ, z.re < ((n:ℝ)+1)*v^2 →
    IntegrableOn (rateKernel e z) (Set.Ioi T)) ∧
    AnalyticOnNhd ℂ (rateTransform T e) {z | z.re < ((n:ℝ)+1)*v^2}

theorem regular_past_of_bound (hk : 0 < k) (hh : 0 ≤ h) (n : ℕ) (e : ℝ → ℂ)
    (hm : Measurable e) (he : ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖e t‖ ≤ C * ‖logGap k h t‖ ^ (n+1)) :
    RegularPast n (speed k h) e := by
  obtain ⟨C,hC⟩ := he
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hC.and (eventually_ge_atTop (0 : ℝ)))
  obtain ⟨B,hB,hb⟩ := power_decay hk hh (n+1)
  have hT0 := (hT T le_rfl).2
  have hb' : ∀ t > T, ‖e t‖ ≤ |C| * B * Real.exp (-(((n:ℝ)+1)*speed k h ^ 2)*t) := by
    intro t ht
    have hp := hb t (hT0.trans_lt ht)
    rw [Pi.pow_apply,norm_pow,Nat.cast_add,Nat.cast_one] at hp
    rw [mul_assoc]
    exact (hT t ht.le).1.trans
      (mul_le_mul (le_abs_self C) hp (by positivity) (abs_nonneg C))
  refine ⟨T,hT0,fun _ hz => rate_integrable hm hb' hz,?_⟩
  exact rate_analytic hm hT0 (mul_nonneg (abs_nonneg _) hB) hb'

/-- Compatibility required of the abstract jump operation with honest
Laplace integrals on the whole half-plane of interest. -/
def LogTransform.respects_regular {f : ℝ → ℂ} {v γ : ℝ} (d : LogTransform f v γ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ e : ℝ → ℂ, RegularPast n v e →
    ∀ᶠ t in 𝓝[>] (0 : ℝ), d.base.J n (Real.sqrt t) e = 0

theorem canonical_locality (hk : 0 < k) (hh : 0 ≤ h)
    {d : LogTransform (logGap k h) (speed k h) (gamma k h)}
    (hr : d.respects_regular) : d.Locality := by
  intro n hn e hm he
  exact hr n hn e (regular_past_of_bound hk hh n e hm he)

end AmericanPutConvexity.Hyper
