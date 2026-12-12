import AmericanPutConvexity.Stopping.PositiveExerciseBoundary
import AmericanPutConvexity.Hyper.Perpetual
import Mathlib.Analysis.Asymptotics.Defs

/-! # Bounds at large maturities

A quadratic separation at the tangent point converts an exponentially
small value error into a bound on the location of the exercise boundary.
-/

namespace AmericanPutConvexity.Hyper
open Stopping Boundary Filter Asymptotics
noncomputable section

def speed (k h : ℝ) := Real.sqrt ((k-h-1)^2 + 4*k) / 2
def beta (k h : ℝ) := speed k h + (k-h-1)/2
def gamma (k h : ℝ) := speed k h - (k-h-1)/2
def floorPrice (k h : ℝ) := beta k h / (1 + beta k h)
def logPrice (k h : ℝ) : ℝ → ℂ := fun t => canonicalLogBoundary k h t
def stockPrice (k h : ℝ) : ℝ → ℂ := fun t => canonicalStockBoundary k h t
def logGap (k h : ℝ) : ℝ → ℂ := fun t => logPrice k h t - (Real.log (floorPrice k h) : ℂ)
def stockGap (k h : ℝ) : ℝ → ℂ := fun t => stockPrice k h t - (floorPrice k h : ℂ)

variable {k h m d x t : ℝ}

theorem speed_pos (hk : 0 < k) (h : ℝ) : 0 < speed k h := by
  unfold speed
  positivity

theorem beta_pos (hk : 0 < k) (h : ℝ) : 0 < beta k h := by
  have h₁ : (k-h-1)^2 + 4*k > 0 := by positivity
  have h₂ := Real.sq_sqrt h₁.le
  have h₃ := Real.sqrt_pos.mpr h₁
  unfold beta speed
  nlinarith

theorem beta_eq (hk : 0 < k) (h : ℝ) :
    k + (k-h-1)*beta k h - (beta k h)^2 = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ (k-h-1)^2 + 4*k by positivity)
  unfold beta speed
  nlinarith

theorem floor_pos (hk : 0 < k) (h : ℝ) : 0 < floorPrice k h :=
  div_pos (beta_pos hk h) (add_pos one_pos (beta_pos hk h))

theorem stock_floor (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    floorPrice k h ≤ canonicalStockBoundary k h t :=
  perpetual_floor hk hh (beta_pos hk h) (beta_eq hk h) ht

theorem stock_gap_eq (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    stockGap k h t = (floorPrice k h : ℂ) * (Complex.exp (logGap k h t) - 1) := by
  have hs := floor_pos hk h
  have hS := hs.trans_le (stock_floor hk hh ht)
  have he : Real.exp (canonicalLogBoundary k h t) = canonicalStockBoundary k h t :=
    Real.exp_log hS
  rw [stockGap, stockPrice, logGap, logPrice, ← Complex.ofReal_sub (canonicalLogBoundary k h t), ← Complex.ofReal_exp,
    Real.exp_sub, he, Real.exp_log hs, Complex.ofReal_div, mul_sub, mul_one,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]

private theorem exp_quadratic (hx : 0 ≤ x) :
    1 + x + x^2/4 ≤ Real.exp x := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ x/2+1 by linarith)
    (Real.add_one_le_exp (x/2)) 2
  rw [sq (Real.exp _), ← Real.exp_add, add_halves] at hsq
  nlinarith

theorem tail_gap (hm : 0 < m) (hd : Real.exp d = m/(1+m)) (hx : d ≤ x) :
    Real.exp d * (x-d)^2 / 4 ≤ stationaryPutTail m d x - (1-Real.exp x) := by
  have hs : (1 - Real.exp d) * m = Real.exp d := by
    rw [hd]
    field_simp
    ring
  have hs' : 0 ≤ 1 - Real.exp d := by
    rw [hd]
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-m*(x-d))) hs'
  have h₂ := mul_le_mul_of_nonneg_left (exp_quadratic (sub_nonneg.mpr hx)) (Real.exp_pos d).le
  rw [← Real.exp_add, add_sub_cancel] at h₂
  unfold stationaryPutTail
  linarith only [h₁,h₂,congrArg (fun y => y*(x-d)) hs]

theorem gap_estimate (hk : 0 < k) (ht : 0 < t)
    (hf : floorPrice k h ≤ canonicalStockBoundary k h t)
    (hl : stationaryPutTail (beta k h) (Real.log (floorPrice k h))
      (canonicalLogBoundary k h t) - Real.exp (-k*t) ≤
        canonicalPrice k h (canonicalLogBoundary k h t) t) :
    ‖logGap k h t‖ ≤ (2 / Real.sqrt (floorPrice k h)) * Real.exp (-(k/2)*t) := by
  have hs := floor_pos hk h
  have hS := hs.trans_le hf
  have he : Real.exp (canonicalLogBoundary k h t) = canonicalStockBoundary k h t :=
    Real.exp_log hS
  have hx : Real.log (floorPrice k h) ≤ canonicalLogBoundary k h t := Real.log_le_log hs hf
  have hc := (canonicalPrice_contact_iff hk.le _ ht).mpr he.le
  rw [putPayoff, max_eq_left (sub_nonneg.mpr (he.le.trans
    (canonicalStockBoundary_lt_one hk.le ht).le))] at hc
  have hquad := tail_gap (d := Real.log (floorPrice k h)) (beta_pos hk h) (Real.exp_log hs) hx
  rw [Real.exp_log hs] at hquad
  have hb : floorPrice k h * (canonicalLogBoundary k h t - Real.log (floorPrice k h))^2
      ≤ 4 * Real.exp (-k*t) := by linarith only [hc,hl,hquad]
  rw [logGap,logPrice,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hx),div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr hs)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hs.le,mul_pow,sq (Real.exp _),← Real.exp_add,
    show -(k/2)*t + -(k/2)*t = -k*t by ring]
  linarith

end
end AmericanPutConvexity.Hyper
