import AmericanPutConvexity.Price.Profiles
import AmericanPutConvexity.Price.PricingSeries

/-! # The perpetual price minus the finite-maturity continuation -/

namespace AmericanPutConvexity.Price
open Hyper Stopping Set Metric Filter
open scoped Topology
noncomputable section

/-- jth log-spot derivative of the continuing perpetual value, in coordinates
centered at the perpetual contact. -/
def steady (k h : ℝ) (j : ℕ) (y : ℂ) :=
  (-(beta k h : ℂ))^j * (1-(floorPrice k h:ℂ)) * Complex.exp (-(beta k h:ℂ)*y)

def contact (k h : ℝ) (y : ℂ) :=
  steady k h 0 y - (1 - (floorPrice k h:ℂ)*Complex.exp y)

def slope (k h : ℝ) (y : ℂ) :=
  steady k h 1 y + (floorPrice k h:ℂ)*Complex.exp y

def deficit (k h : ℝ) (j : ℕ) (y t : ℝ) :=
  steady k h j y - (branch k (k-h-1) (canonicalLogBoundary k h) j
    (Real.log (floorPrice k h) + y) t : ℂ)

def rows (k h : ℝ) (G : ℂ → ℂ) :=
  cauchy (k:ℂ) (fun z => ((k-h-1:ℝ):ℂ) + deriv G z)
    (fun z => contact k h (G z)) (fun z => slope k h (G z))

def surface (k h : ℝ) (G : ℂ → ℂ) (j : ℕ) := rowSum (rows k h G) G j

variable {k h t : ℝ} {G : ℂ → ℂ} {z : ℂ}

theorem steady_step (hk : 0 < k) (h : ℝ) (j : ℕ) (y : ℂ) :
    steady k h (j+2) y + ((k-h-1:ℝ):ℂ)*steady k h (j+1) y = (k:ℂ)*steady k h j y := by
  have he := congrArg Complex.ofReal (beta_eq hk h)
  push_cast at he ⊢
  unfold steady
  rw [pow_add,pow_succ]
  linear_combination - (-(beta k h:ℂ))^j * (1-(floorPrice k h:ℂ)) *
    Complex.exp (-(beta k h:ℂ)*y) * he

theorem steady_deriv (k h : ℝ) (j : ℕ) (z : ℂ) :
    HasDerivAt (steady k h j) (steady k h (j+1) z) z := by
  unfold steady
  convert! (((hasDerivAt_id' z).const_mul (-(beta k h:ℂ))).cexp.const_mul
    ((-(beta k h:ℂ))^j * (1-(floorPrice k h:ℂ)))) using 1
  rw [pow_succ]
  ring

theorem contact_zero (k h : ℝ) : contact k h 0 = 0 := by simp [contact,steady]

theorem slope_zero (hk : 0 < k) (h : ℝ) : slope k h 0 = 0 := by
  have he : beta k h * (1-floorPrice k h) = floorPrice k h := by
    have hb := beta_pos hk h
    unfold floorPrice
    field_simp
    ring
  have he' := congrArg Complex.ofReal he
  push_cast at he'
  simp only [slope,steady,pow_one,mul_zero,Complex.exp_zero,mul_one,neg_mul,he',neg_add_cancel]

theorem profile_surface (hk : 0 < k) (h : ℝ) {ρ : ℝ} (hg : Tame ρ G) (j : ℕ) :
    Profile ρ (surface k h G j) := by
  have hs (i : ℕ) (z : ℂ) : AnalyticAt ℂ (steady k h i) z :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp
  have hf := hg.comp (G := contact k h)
    (fun z => (hs 0 z).sub (analyticAt_const.sub (analyticAt_const.mul analyticAt_cexp)))
    (contact_zero k h)
  have hd := hg.comp (G := slope k h)
    (fun z => (hs 1 z).add (analyticAt_const.mul analyticAt_cexp)) (slope_zero hk h)
  obtain ⟨_,hm⟩ := moving_majorant hf hd hg k ((k-h-1:ℝ):ℂ) j
  exact hm.profile

def shifted (k h : ℝ) (G : ℂ → ℂ) (z : ℂ) := (Real.log (floorPrice k h):ℂ) + G z

theorem rows_eq (hk : 0 < k) (h : ℝ) (hg : AnalyticAt ℂ G z) (j : ℕ) :
    rows k h G j z = steady k h j (G z) - lifted k (k-h-1) (shifted k h G) j z := by
  have he : Complex.exp (shifted k h G z) = (floorPrice k h:ℂ)*Complex.exp (G z) := by
    rw [shifted,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (floor_pos hk h)]
  induction j using Nat.twoStepInduction generalizing z with
  | zero => simp only [rows,cauchy,contact,lifted,he]
  | one => simp only [rows,cauchy,slope,lifted,he,sub_neg_eq_add]
  | more j h₀ h₁ =>
    let U := lifted k (k-h-1) (shifted k h G)
    have hu : AnalyticAt ℂ (U j) z :=
      lifted_analytic (analyticAt_const.add hg) _ _ _
    have hd : HasDerivAt (rows k h G j) (steady k h (j+1) (G z) * deriv G z - deriv (U j) z) z := by
      apply ((steady_deriv k h j (G z) |>.comp z hg.differentiableAt.hasDerivAt).sub
        hu.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      filter_upwards [hg.eventually_analyticAt] with w hw
      exact h₀ hw (by rw [shifted,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (floor_pos hk h)])
    have hs : deriv (shifted k h G) z = deriv G z :=
      (hg.differentiableAt.hasDerivAt.const_add _).deriv
    change deriv (rows k h G j) z - (((k-h-1:ℝ):ℂ)+deriv G z) * rows k h G (j+1) z +
      (k:ℂ)*rows k h G j z = steady k h (j+2) (G z) -
      (deriv (U j) z - (((k-h-1:ℝ):ℂ)+deriv (shifted k h G) z) * U (j+1) z + (k:ℂ)*U j z)
    rw [hd.deriv,hs,h₀ hg he,h₁ hg he]
    unfold U
    linear_combination - steady_step hk h j (G z)

end
end AmericanPutConvexity.Price
