import AmericanPutConvexity.Price.GreenIntegral

/-! # Fluxes at a fixed time and the primitive of the carrying cost -/

namespace AmericanPutConvexity.Price
open Hyper
open Hyper.Wall (drift)
noncomputable section

def spectral (k h : ℝ) (z : ℂ) := ((speed k h ^ 2 : ℝ):ℂ) - z^2

def flux (k h : ℝ) (z : ℂ) (y : ℝ) (u v : ℂ) :=
  multiplier k h z y * (v + ((drift k h:ℂ)+z)*u)

def inc (c y : ℂ) := c⁻¹ * (Complex.exp (c*y)-1)
def source (k h : ℝ) (z y : ℂ) :=
  (gamma k h:ℂ) * inc ((drift k h:ℂ)-z) y -
    ((gamma k h:ℂ)-1) * inc ((drift k h:ℂ)-z+1) y

def Regular (k h : ℝ) (z : ℂ) :=
  (drift k h:ℂ)-z ≠ 0 ∧ (drift k h:ℂ)-z+1 ≠ 0

variable {k h t y : ℝ} {z : ℂ}

theorem flux_deriv (hk : 0 < k) (h : ℝ) (z : ℂ)
    {u v : ℝ → ℂ} {w : ℂ} (hu : HasDerivAt u (v y) y) (hv : HasDerivAt v w y) :
    HasDerivAt (fun x => flux k h z x (u x) (v x))
      (multiplier k h z y * (w + ((k-h-1:ℝ):ℂ) * v y - (k:ℂ) * u y) +
        spectral k h z * (multiplier k h z y * u y)) y := by
  have hd : HasDerivAt (fun x : ℝ => multiplier k h z x)
      (multiplier k h z y * ((drift k h:ℂ)-z)) y := by
    have hg := (((hasDerivAt_id' (y:ℂ)).const_mul ((drift k h:ℂ)-z)).cexp).comp_ofReal
    rw [mul_one] at hg
    exact hg
  convert! hd.mul (hv.add (hu.const_mul ((drift k h:ℂ)+z))) using 1
  rw [Pi.add_apply,spectral,speed_sq hk h]
  unfold drift
  push_cast
  ring

theorem flux_time (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (z : ℂ) (y : ℝ) :
    HasDerivAt (fun x => flux k h z x (deficit k h 0 x t) (deficit k h 1 x t))
      (changeRate k h z y t + spectral k h z * field k h z y t) y :=
  flux_deriv hk h z (v := fun x => deficit k h 1 x t) (deficit_dx hk hh ht 0 y)
    (deficit_dx hk hh ht 1 y)

theorem inc_deriv {c : ℂ} (hc : c ≠ 0) (y : ℝ) :
    HasDerivAt (fun x : ℝ => inc c x) (Complex.exp (c*y)) y := by
  convert! (((((hasDerivAt_id' (y:ℂ)).const_mul c).cexp.sub_const 1).const_mul c⁻¹).comp_ofReal)
    using 1
  field_simp

def load (k h : ℝ) (y : ℂ) :=
  (gamma k h:ℂ) - ((gamma k h:ℂ)-1)*Complex.exp y

theorem source_deriv (hz : Regular k h z) (y : ℝ) :
    HasDerivAt (fun x : ℝ => source k h z x) (multiplier k h z y * load k h y) y := by
  convert! ((inc_deriv hz.1 y).const_mul (gamma k h:ℂ)).sub
    ((inc_deriv hz.2 y).const_mul ((gamma k h:ℂ)-1)) using 1
  rw [add_mul,one_mul,Complex.exp_add]
  unfold multiplier load
  ring

theorem load_eq (hk : 0 < k) (h : ℝ) (y : ℂ) :
    (steady k h 2 y + (floorPrice k h:ℂ)*Complex.exp y) +
      ((k-h-1:ℝ):ℂ)*slope k h y - (k:ℂ)*contact k h y =
        (beta k h:ℂ) * load k h y := by
  have he := steady_step hk h 0 y
  have hb := congrArg Complex.ofReal (balance_beta_gamma hk h)
  have hf := congrArg Complex.ofReal (balance_floor_gamma hk h)
  unfold contact slope load
  push_cast at he hb hf ⊢
  linear_combination he - hb - Complex.exp y * hf

theorem flux_slab (hk : 0 < k) (hz : Regular k h z) (y : ℝ) :
    HasDerivAt (fun x : ℝ => flux k h z x (contact k h x) (slope k h x) -
      (beta k h:ℂ)*source k h z x) (spectral k h z * slab k h z y) y := by
  have he := (Complex.hasDerivAt_exp (y:ℂ)).comp_ofReal.const_mul (floorPrice k h:ℂ)
  have hu : HasDerivAt (fun x : ℝ => contact k h x) (slope k h y) y := by
    simpa only [sub_neg_eq_add] using!
      (steady_deriv k h 0 y).comp_ofReal.sub (he.const_sub 1)
  have hv := (steady_deriv k h 1 y).comp_ofReal.add he
  have ht := flux_deriv hk h z (v := fun x : ℝ => slope k h x) hu hv
  rw [load_eq hk] at ht
  convert! ht.sub ((source_deriv hz y).const_mul (beta k h:ℂ)) using 1
  unfold slab
  ring

end
end AmericanPutConvexity.Price
