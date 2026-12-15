import AmericanPutConvexity.Price.Readout

/-! # A locally finite response to the convolution powers of the free boundary -/

namespace AmericanPutConvexity.Price
open Hyper Hyper.Packet Set Filter
open Hyper.Wall (drift)
open scoped Topology
noncomputable section

def kernel (k h d : ℝ) (φ : ℂ → ℂ) (m : ℕ) (z : ℂ) :=
  φ z * ((beta k h:ℂ)*Complex.exp ((z-(drift k h:ℂ))*d)) *
    q (gamma k h) (-(speed k h:ℂ)+z) m

def response (k h d : ℝ) (φ : ℂ → ℂ) (m : ℕ) (x : ℂ) :=
  divided (kernel k h d φ m) (((speed k h^2:ℝ):ℂ)-x)

def Responds (ρ : ℝ) (w v : ℝ → ℂ) (P : ℕ → ℂ → ℂ) :=
  ∀ (n : ℕ) (x : ℝ), x < n*ρ+ρ →
    v x = ∑ m ∈ Finset.Icc 1 n, P m x * convolutionPower w m x

variable {ρ k h d x T : ℝ} {w f : ℝ → ℂ} {φ : ℂ → ℂ} {z : ℂ}

theorem response_entire (k h d : ℝ) (hf : ∀ z, AnalyticAt ℂ φ z) (m : ℕ) (x : ℂ) :
    AnalyticAt ℂ (response k h d φ m) x := by
  have hg (z : ℂ) : AnalyticAt ℂ (kernel k h d φ m) z := by
    unfold kernel q Hyper.weight
    have := hf z
    fun_prop
  exact (divided_entire hg _).comp (f := fun y : ℂ => ((speed k h^2:ℝ):ℂ)-y)
    (analyticAt_const.sub analyticAt_id)

theorem cutoff_zero (hw : Spectrum T ρ w) (hx : x ≤ ρ) : w x = 0 := by
  have he : EqOn w (fun _ => 0) (Iio ρ) := hw.below
  have hc := he.closure hw.cont continuous_const
  rw [closure_Iio] at hc
  exact hc hx

theorem transfer_sum (d : ℝ) (hw : Spectrum T (speed k h^2) w)
    (hk : 0 < k) (hz : Regular k h z) (φ : ℂ → ℂ)
    (n : ℕ) (hx : x < n*speed k h^2+speed k h^2) :
    φ z * transfer k h d w x z =
      ∑ m ∈ Finset.Icc 1 n, kernel k h d φ m z * convolutionPower w m x := by
  rw [transfer,source_sum (pow_pos (speed_pos hk h) 2) hw hz n hx,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold kernel
  ring

theorem Readout.responds (hr : Readout k h d w f φ) (hk : 0 < k)
    (hw : Spectrum T (speed k h^2) w) :
    ∃ U v, Rep U (speed k h^2) f v ∧ Responds (speed k h^2) w v (response k h d φ) := by
  obtain ⟨U,v,hv,he⟩ := hr
  refine ⟨U,v,hv,?_⟩
  intro n x hx
  by_cases hb : x ≤ speed k h^2
  · rw [cutoff_zero hv.toSpectrum hb]
    symm
    exact Finset.sum_eq_zero fun m _ => by
      rw [cutoff_zero (hw.stockPower (pow_pos (speed_pos hk h) 2) m) hb,mul_zero]
  have ha := lt_of_not_ge hb
  have hi : (ray k h x).im ≠ 0 := (ray_positive ha).ne'
  have hi' : (-ray k h x).im ≠ 0 := by rw [Complex.neg_im];exact neg_ne_zero.mpr hi
  rw [he x ha]
  rw [transfer_sum d hw hk (regular_of_im k h hi) φ n hx,
    transfer_sum d hw hk (regular_of_im k h hi') φ n hx,
    ← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [response,divided_formula _ (ray_sq ha) (ray_ne ha)]
  ring

end
end AmericanPutConvexity.Price
