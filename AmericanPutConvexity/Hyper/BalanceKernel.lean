import AmericanPutConvexity.Hyper.BalanceData
import AmericanPutConvexity.Hyper.YanKernel

/-!
# Exponential representation of the balance kernel

Two shifted unit-gamma series encode the two exponential terms in the
spatial balance law. Keeping the factorial series in the definition of
the source removes both apparent poles.
-/

namespace AmericanPutConvexity.Hyper
noncomputable section

def balanceEntire (k h : ℝ) (r : ℂ) : ℂ :=
  Complex.exp ((r + gamma k h) * (Real.log (floorPrice k h) : ℂ)) / (beta k h : ℂ) -
    qKernel (gamma k h) r (-(Real.log (floorPrice k h) : ℂ))

theorem balanceEntire_analytic (k h : ℝ) :
    AnalyticOnNhd ℂ (balanceEntire k h) Set.univ := by
  have hq : AnalyticOnNhd ℂ
      (fun r => qKernel (gamma k h) r (-(Real.log (floorPrice k h) : ℂ))) Set.univ := by
    simpa [qRem] using qRem_analytic (gamma k h) (-(Real.log (floorPrice k h) : ℂ)) 0
  intro r hr
  have he : AnalyticAt ℂ
      (fun z => Complex.exp ((z + gamma k h) * (Real.log (floorPrice k h) : ℂ))) r :=
    ((analyticAt_id.add analyticAt_const).mul analyticAt_const).cexp
  exact he.div_const.sub (hq r hr)

/-- The split into unit-gamma series is valid even at both apparent poles. -/
theorem balance_kernel_split (g r f : ℂ) :
    qKernel g r f = g * qKernel 1 (r+g-1) f - (g-1) * qKernel 1 (r+g-1-1) f := by
  unfold qKernel
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub
    ((qKernel_summable 1 (r+g-1) f).mul_left g)
    ((qKernel_summable 1 (r+g-1-1) f).mul_left (g-1))]
  apply tsum_congr
  intro n
  simp only [q, weight, Nat.add_sub_cancel, sub_add_cancel, sub_self,
    one_mul, zero_mul, sub_zero]
  ring

theorem balance_kernel (g r f : ℂ) (h0 : r+g ≠ 0) (h1 : r+g-1 ≠ 0) :
    qKernel g r f = g/(r+g)*(1-Complex.exp (-(r+g)*f)) -
      (g-1)/(r+g-1)*(1-Complex.exp (-(r+g-1)*f)) := by
  rw [balance_kernel_split, yan_kernel _ _ h0, yan_kernel _ _ h1]
  ring

variable {k h l : ℝ}

theorem balance_beta_gamma (hk : 0 < k) (h : ℝ) :
    beta k h * gamma k h = k := by
  have he := beta_eq hk h
  rw [show gamma k h = beta k h - (k-h-1) by unfold gamma beta; ring]
  linarith

theorem balance_floor_gamma (hk : 0 < k) (h : ℝ) :
    h * floorPrice k h = beta k h * (gamma k h - 1) := by
  have hb := beta_pos hk h
  have he : h = (gamma k h - 1) * (1 + beta k h) := by
    have hs : beta k h - gamma k h = k-h-1 := by unfold beta gamma; ring
    linarith [balance_beta_gamma hk h]
  rw [floorPrice, ← mul_div_assoc, div_eq_iff (by positivity)]
  linear_combination beta k h * he

/-- In coordinates relative to the perpetual floor, the two coefficients
are gamma and gamma minus one. -/
theorem balance_source_shift (hk : 0 < k) (h l x : ℝ) :
    Real.exp (l*Real.log (floorPrice k h)) / beta k h * balanceSource k h l x =
      gamma k h / l * Real.exp (-l * (x - Real.log (floorPrice k h))) -
      (gamma k h - 1) / (l - 1) * Real.exp (-(l-1) * (x - Real.log (floorPrice k h))) := by
  have hb := (beta_pos hk h).ne'
  let d := Real.log (floorPrice k h)
  have h₀ : Real.exp (l*d) * Real.exp (-l*x) = Real.exp (-l*(x-d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₁ : Real.exp (l*d) * Real.exp (-(l-1)*x) =
      floorPrice k h * Real.exp (-(l-1)*(x-d)) := by
    rw [← Real.exp_add, show l*d + -(l-1)*x = d + -(l-1)*(x-d) by ring,
      Real.exp_add, show Real.exp d = floorPrice k h from Real.exp_log (floor_pos hk h)]
  calc
    _ = (k / beta k h) / l * (Real.exp (l*d) * Real.exp (-l*x)) -
        h / beta k h / (l-1) * (Real.exp (l*d) * Real.exp (-(l-1)*x)) := by
          unfold balanceSource d
          ring
    _ = (k / beta k h) / l * Real.exp (-l*(x-d)) -
        (h * floorPrice k h / beta k h) / (l-1) * Real.exp (-(l-1)*(x-d)) := by
          rw [h₀,h₁]
          ring
    _ = _ := by
      rw [balance_floor_gamma hk h, mul_div_cancel_left₀ _ hb,
        show k / beta k h = gamma k h by
          rw [div_eq_iff hb, mul_comm, balance_beta_gamma hk h]]

theorem balance_kernel_gap (hk : 0 < k) (hh : 0 ≤ h) (hl : 1 < l) (x : ℝ) :
    qKernel (gamma k h) ((l : ℂ) - (gamma k h : ℂ))
      ((x - Real.log (floorPrice k h) : ℝ) : ℂ) =
      ((Real.exp (l*Real.log (floorPrice k h)) / beta k h *
        (balanceSource k h l (Real.log (floorPrice k h)) - balanceSource k h l x) : ℝ) : ℂ) := by
  -- The algebraic identity extends beyond nonnegative dividends.
  have _ := hh
  have h0 : (l : ℂ) - gamma k h + gamma k h ≠ 0 := by
    rw [sub_add_cancel]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h1 : (l : ℂ) - gamma k h + gamma k h - 1 ≠ 0 := by
    rw [sub_add_cancel, sub_ne_zero]
    exact_mod_cast hl.ne'
  rw [mul_sub, balance_kernel _ _ _ h0 h1, sub_add_cancel,
    balance_source_shift hk h l, balance_source_shift hk h l]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  push_cast
  ring

end
end AmericanPutConvexity.Hyper
