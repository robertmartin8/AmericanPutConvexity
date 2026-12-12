import AmericanPutConvexity.Hyper.BalanceData
import AmericanPutConvexity.Hyper.WeakContact

/-! # Uniform decay of the right-hand trace in the spatial balance -/

namespace AmericanPutConvexity.Hyper

open Filter Stopping
open scoped Topology

/-- For a weight exponent above one, both the premium and its derivative
contribute at most a constant times exp(-(l-1)L), uniformly in maturity. -/
theorem balance_flux {k h l : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hl : 1 < l) :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ L : ℝ, 0 < L → ∀ t : ℝ, 0 < t → |balanceFlux k h l L t| ≤ g L := by
  have hd (r : ℝ) (hr : 0 < r) :
      Tendsto (fun L : ℝ => Real.exp (-r*L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  have h₁ := hd l (zero_lt_one.trans hl)
  have h₂ := hd (l-1) (sub_pos.mpr hl)
  have hs : Tendsto (balanceSource k h l) atTop (𝓝 0) := by
    have hz := (h₁.const_mul (k/l)).sub (h₂.const_mul (h/(l-1)))
    rw [mul_zero, mul_zero, sub_zero] at hz
    exact hz
  refine ⟨fun L => (1 + |l+k-h-1|) * Real.exp (-(l-1)*L) + |balanceSource k h l L|, ?_, ?_⟩
  · simpa only [mul_zero, abs_zero, add_zero] using ((h₂.const_mul (1 + |l+k-h-1|)).add hs.abs)
  intro L _ t ht
  have hgrad := weak_gradient_bounds (x := L) hk hh ht
  have hval := canonicalIntrinsicPremium_le_exp (h := h) hk.le L t
  unfold balanceFlux
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-l*L) * (Real.exp L + |l+k-h-1| * Real.exp L) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg hgrad.1, abs_mul,
        abs_of_nonneg (canonicalIntrinsicPremium_nonneg (h := h) hk.le L t)]
      exact add_le_add hgrad.2 (mul_le_mul_of_nonneg_left hval (abs_nonneg _))
    _ = _ := by
      rw [show -(l-1)*L = -l*L + L by ring, Real.exp_add]
      ring

end AmericanPutConvexity.Hyper
