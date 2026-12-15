import AmericanPutConvexity.Price.ThirdRow

/-! # A nonvanishing cross term after conjugation -/

namespace AmericanPutConvexity.Price.Reduction
open Hyper PowerSeries
noncomputable section
variable {v γ : ℂ} {u w : ℕ → ℂ} {a : PowerSeries ℂ} {p : ℕ}
  {P : PrimePlace v γ u p}


local notation "σ" => starRingEnd ℂ

theorem conjugate_cut (h : CutRecurrence v γ w a) :
    CutRecurrence v γ (σ ∘ w) (PowerSeries.map σ a) := by
  have hv : σ v = v := h.rv
  have hg : σ γ = γ := h.rg
  refine ⟨by rw [coeff_map,h.zero,map_zero],by rw [coeff_map,h.one,map_one],?_,
    h.pos,h.rv,h.rg,?_⟩
  · intro n
    rw [Function.comp_apply,← map_pow,h.root,map_sub,map_one,map_natCast]
  · intro n hn
    have he := congrArg σ (h.step n hn)
    simp only [q,weight,map_add,map_sum,map_mul,map_div₀,map_natCast,map_pow,
      map_sub,map_neg,map_one,hv,hg,← coeff_map,map_zero] at he
    simp only [q,weight,Function.comp_apply]
    exact he

theorem conjugate_amplitude (h : CutRecurrence v γ w a) (n : ℕ) :
    σ (amplitudeDifference v γ w a n) =
      amplitudeDifference v γ (σ ∘ w) (PowerSeries.map σ a) n := by
  have hv : σ v = v := h.rv
  have hg : σ γ = γ := h.rg
  simp only [amplitudeDifference,q,weight,map_sum,map_mul,map_div₀,map_natCast,map_pow,
    map_add,map_sub,map_neg,map_one,hv,hg,Function.comp_apply]
  simp only [← map_pow (PowerSeries.map σ),coeff_map]

theorem conjugate_divided (h : CutRecurrence v γ w a) (n : ℕ) :
    σ (divided v γ w a n) = divided v γ (σ ∘ w) (PowerSeries.map σ a) n := by
  have hv : σ v = v := h.rv
  have hg : σ γ = γ := h.rg
  simp only [divided,oddWeight,weight,map_sum,map_mul,map_div₀,map_natCast,map_pow,
    map_add,map_sub,map_neg,map_one,map_ofNat,hv,hg,Function.comp_apply]
  simp only [← map_pow (PowerSeries.map σ),coeff_map]

namespace Frame
variable (H : Frame P w a)
include H
local notation "V" => P.f (Subtype.mk v P.hv)
local notation "G" => P.f (Subtype.mk γ P.hg)

theorem conjugate : Frame P (σ ∘ w) (PowerSeries.map σ a) :=
  ⟨H.prime,H.large,H.three,H.split,H.roots,conjugate_cut H.cut⟩

theorem flip (n : ℕ) (hn : 1 < n) : H.conjugate.W n = -H.W n := by
  unfold W
  rw [← map_neg]
  exact congrArg P.f (Subtype.ext (imaginary hn (H.cut.root n)))

/-- Multiplication by the factorials changes no zero test in characteristic
zero. At the chosen place both products have the same nonzero residue. -/
theorem cross (x : ℂ) (hx : x ∈ P.S) :
    divided v γ w a (p+1) * σ (amplitudeDifference v γ w a (p+2)) +
      σ (divided v γ w a (p+1)) * amplitudeDifference v γ w a (p+2) +
      x * w (p+1) * divided v γ w a (p+1) * σ (divided v γ w a (p+1)) ≠ 0 := by
  have hp := H.large
  have ht := H.conjugate.red_amplitude
  rw [H.flip (p+2) (by omega),H.flip 2 (by decide)] at ht
  have hr₀ := (H.red_divided.mul ht).add (H.conjugate.red_divided.mul H.red_amplitude)
  have hr₁ := H.red (p+1)
  rw [H.double_node] at hr₁
  have hr := hr₀.add (hr₁.mul_mem_zero (P.S.mul_mem (P.S.mul_mem
    (natCast_mem _ (p+2)) hx) (P.S.mul_mem H.red_divided.mem H.conjugate.red_divided.mem)))
  rw [add_zero] at hr
  have hz : (-1:P.F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hs : H.W (p+2) ≠ 0 := fun he => hz (by rw [← H.square_next,he];norm_num)
  have hi : H.W 2 ≠ 0 := fun he => hz (by rw [← H.square_two,he];norm_num)
  have hn : (2:P.F) ≠ 0 := by
    simpa using (show ((2:ℕ):P.F) ≠ 0 from fun he =>
      Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff P.F p 2).mp he))
  rw [conjugate_amplitude H.cut,conjugate_divided H.cut]
  intro he
  apply hr.nonzero
  · rw [show 1*(-4*(V*(-H.W (p+2)))*(V*(-H.W 2)))+1*(-4*(V*H.W (p+2))*(V*H.W 2)) =
      -(2*2*2)*(V*H.W (p+2))*(V*H.W 2) by ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hn hn) hn))
      (mul_ne_zero H.V_ne hs)) (mul_ne_zero H.V_ne hi)
  · rw [Nat.factorial_succ (p+1),Nat.cast_mul]
    linear_combination ((p+1).factorial:ℂ) * (↑(p+2:ℕ):ℂ) * ((p+1).factorial:ℂ) * he

end Frame
end
end AmericanPutConvexity.Price.Reduction
