import AmericanPutConvexity.Price.Cross

/-! # The squared modulus still detects the fresh radical

The computation applies to complex conjugation in characteristic zero.
No assumption about a lift of conjugation to a residue field is needed.
-/

namespace AmericanPutConvexity.Price.Reduction
open Hyper PowerSeries
noncomputable section
variable {v γ : ℂ} {u w : ℕ → ℂ} {a : PowerSeries ℂ} {p : ℕ}
  {P : PrimePlace v γ u p}


local notation "σ" => starRingEnd ℂ

private theorem odd_mem (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    {z : ℂ} (hz : z^2 ∈ K) (hv₀ : v ≠ 0) (hz₀ : z ≠ 0) (m : ℕ) :
    oddWeight γ v z m ∈ K := by
  have h (x : ℂ) (hx : x ∈ K) :
      ((x+v*z)^(m-1)-(x-v*z)^(m-1))/(2*v*z) ∈ K := by
    obtain ⟨r,_,s,hs,h₁,h₂⟩ := amplitude_power_pair K hv hz x hx (m-1)
    rw [h₁,h₂]
    convert! K.div_mem hs hv using 1
    field_simp
    ring
  have h₁ := K.mul_mem hg (h (γ-v) (K.sub_mem hg hv))
  have h₂ := K.mul_mem (K.sub_mem hg K.one_mem) (h (γ-v-1)
    (K.sub_mem (K.sub_mem hg hv) K.one_mem))
  convert! K.mul_mem (pow_mem (K.neg_mem K.one_mem) (m-1:ℕ)) (K.sub_mem h₁ h₂) using 1
  unfold oddWeight weight
  ring

theorem divided_mem (h : CutRecurrence v γ w a) (hp : 2 ≤ p)
    (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (hw : ∀ n ∈ Set.Icc 1 p, w n ∈ K) : divided v γ w a (p+1) ∈ K := by
  have hz : w (p+1)^2 ∈ K := by rw [h.root]; exact K.sub_mem K.one_mem (K.natCast_mem _)
  have hz₀ : w (p+1) ≠ 0 := by
    intro he
    have hh := h.root (p+1)
    rw [he,zero_pow (by decide : 2 ≠ 0),Nat.cast_succ] at hh
    exact (by omega : p ≠ 0) (Nat.cast_eq_zero.mp (show (p:ℂ) = 0 by linear_combination hh))
  apply K.sum_mem
  intro m hm
  obtain ⟨h₂,hm'⟩ := Finset.mem_Icc.mp hm
  exact K.mul_mem (K.div_mem (odd_mem K hv hg hz h.pos hz₀ m) (K.natCast_mem _))
    (coeff_pow_mem K.toSubfield.toSubring h.zero (by omega) hm'
      (fun j hj => h.coeff_mem_of_roots K hv hg hw j (by omega)))

theorem lower (h : CutRecurrence v γ w a) (hp : 2 ≤ p)
    (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (hw : ∀ n ∈ Set.Icc 1 p, w n ∈ K) (hs : w (p+2) ∈ K) :
    amplitudeDifference v γ w a (p+2) + (2*v*v*w (p+2)) * w (p+1) *
      divided v γ w a (p+1) ∈ K := by
  have h₁ := h.amplitude_sub_twice_coeff_mem (by omega : 1 ≤ p) K hv hg hw
  rw [amp_divided h (by omega : 1 < p+1)] at h₁
  have h₂ := h.amplitude_next_remainder_mem hp K hv hg hw hs
  convert! K.sub_mem h₂ (K.mul_mem (K.mul_mem hv hs) h₁) using 1
  ring

private theorem odd_product {K : IntermediateField ℚ ℂ} {A B D E z c : ℂ}
    (hz : z^2 ∈ K) (hc : c ∈ K) (hcn : c ≠ 0) (hd : D ∈ K) (he : E ∈ K)
    (ha : A + c*z*D ∈ K) (hb : B + c*z*E ∈ K)
    (hne : D*B + E*A + (2*c)*z*D*E ≠ 0) (hp : A*B ∈ K) : z ∈ K := by
  let U := A+c*z*D
  let W := B+c*z*E
  let t := D*W+E*U
  have ht : t ∈ K := K.add_mem (K.mul_mem hd hb) (K.mul_mem he ha)
  have hn : t ≠ 0 := by
    rw [show t = D*B+E*A+(2*c)*z*D*E by unfold t W U;ring]
    exact hne
  have hl : z*(c*t) = U*W + c^2*z^2*D*E - A*B := by unfold t W U;ring
  have hm : z*(c*t) ∈ K := by
    rw [hl]
    exact K.sub_mem (K.add_mem (K.mul_mem ha hb)
      (K.mul_mem (K.mul_mem (K.mul_mem (K.pow_mem hc 2) hz) hd) he)) hp
  exact (mul_div_cancel_right₀ z (mul_ne_zero hcn hn)) ▸ K.div_mem hm (K.mul_mem hc ht)

namespace Frame
variable (H : Frame P w a)
include H

theorem squared_outside (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (hw : ∀ n ∈ Set.Icc 1 p, w n ∈ K) (hfresh : w (p+1) ∉ K) :
    amplitudeDifference v γ w a (p+2) * σ (amplitudeDifference v γ w a (p+2)) ∉ K := by
  have hp := H.large
  have h₁ := H.cut
  have h₂ := conjugate_cut h₁
  have hw' (n : ℕ) (hn : n ∈ Set.Icc 1 p) : (σ ∘ w) n ∈ K := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((h₂.root n).trans (h₁.root n).symm) with he|he
    · rw [he];exact hw n hn
    · rw [he];exact K.neg_mem (hw n hn)
  have hs := h₁.next_root_mem_of_odd (by omega : 3 ≤ p)
    (H.prime.odd_of_ne_two (by omega)) K hw
  have hi : (σ ∘ w) (p+2) = -w (p+2) := imaginary (by omega) (h₁.root _)
  have hj : (σ ∘ w) (p+1) = -w (p+1) := imaginary (by omega) (h₁.root _)
  have h₀ : 2 ≤ p := by omega
  have hb := lower h₂ h₀ K hv hg hw' (hi.symm ▸ K.neg_mem hs)
  rw [← conjugate_amplitude h₁,← conjugate_divided h₁,hi,hj,mul_neg (2*v*v),neg_mul_neg] at hb
  have ht := divided_mem h₂ h₀ K hv hg hw'
  rw [← conjugate_divided h₁] at ht
  let c := 2*v*v*w (p+2)
  have hc : c ∈ K := K.mul_mem (K.mul_mem (K.mul_mem (by norm_num) hv) hv) hs
  have hs₀ : w (p+2) ≠ 0 := (H.red (p+2)).nonzero fun he =>
    (neg_ne_zero.mpr one_ne_zero : (-1:P.F) ≠ 0) (by rw [← H.square_next,he];norm_num)
  have hcn : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h₁.pos) h₁.pos) hs₀
  have hcs : 2*c ∈ P.S := P.S.mul_mem P.red_two.mem (P.S.mul_mem
    (P.S.mul_mem (P.S.mul_mem P.red_two.mem P.hv) P.hv) (H.mem _))
  have hz : w (p+1)^2 ∈ K := by rw [h₁.root];exact K.sub_mem K.one_mem (K.natCast_mem _)
  intro h
  exact hfresh (odd_product hz hc hcn (divided_mem h₁ h₀ K hv hg hw) ht
    (lower h₁ h₀ K hv hg hw hs) hb (H.cross _ hcs) h)

end Frame
end
end AmericanPutConvexity.Price.Reduction
