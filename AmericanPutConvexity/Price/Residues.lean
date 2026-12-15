import AmericanPutConvexity.Price.RadicalPlace
import AmericanPutConvexity.Hyper.AmplitudeNext

/-! # The two choices of all the radical signs at the same prime

The reduction is fixed. The series may be the cut series or its conjugate.
This distinction matters at the prime index itself.
-/

namespace AmericanPutConvexity
open Hyper PowerSeries
noncomputable section

namespace Hyper.PrimePlace
variable {v γ : ℂ} {u : ℕ → ℂ} {p : ℕ} {P : PrimePlace v γ u p}
  {a b : ℂ} {x y : P.F}

theorem Red.sub (ha : P.Red a x) (hb : P.Red b y) : P.Red (a-b) (x-y) := by
  simp only [sub_eq_add_neg]; exact ha.add hb.neg

theorem Red.pow (ha : P.Red a x) (n : ℕ) : P.Red (a^n) (x^n) := by
  obtain ⟨z,rfl,rfl⟩ := ha
  exact ⟨z^n,rfl,map_pow ..⟩

theorem Red.mem (ha : P.Red a x) : a ∈ P.S := by
  obtain ⟨z,rfl,_⟩ := ha
  exact z.property

theorem Red.nonzero (ha : P.Red a x) (h : x ≠ 0) : a ≠ 0 := by
  obtain ⟨z,rfl,rfl⟩ := ha
  exact fun hz => h ((congrArg P.f (show z = 0 from Subtype.ext hz)).trans (map_zero P.f))

theorem Red.right (ha : P.Red a 0) (hb : b ∈ P.S) : P.Red (b*a) 0 := by
  rw [mul_comm];exact ha.mul_mem_zero hb

theorem Red.of_mul (ha : P.Red a x) (hb : P.Red (a*b) (x*y)) (hne : x ≠ 0)
    (hi : a⁻¹ ∈ P.S) : P.Red b y := by
  obtain ⟨r,hr,hr'⟩ := ha
  obtain ⟨s,hs,hs'⟩ := hb
  have haz : a ≠ 0 := Red.nonzero (P := P) ⟨r,hr,hr'⟩ hne
  let c := (⟨a⁻¹,hi⟩ : P.S) * s
  have hc : (c:ℂ) = b := by
    change a⁻¹ * (s:ℂ) = b
    rw [hs,inv_mul_cancel_left₀ haz]
  have he : r*c = s := Subtype.ext (by rw [Subring.coe_mul,hr,hc,hs])
  exact ⟨c,hc,mul_left_cancel₀ hne (by rw [← hs',← he,map_mul P.f r c,hr'])⟩

variable (P)

theorem red_one : P.Red 1 1 := ⟨1,rfl,map_one ..⟩
theorem red_nat (n : ℕ) : P.Red n n := ⟨n,by simp,map_natCast ..⟩
theorem red_two : P.Red 2 2 := by simpa using P.red_nat 2
theorem red_three : P.Red 3 3 := by simpa using P.red_nat 3
theorem red_v : P.Red v (P.f ⟨v,P.hv⟩) := ⟨_,rfl,rfl⟩
theorem red_gamma : P.Red γ (P.f ⟨γ,P.hg⟩) := ⟨_,rfl,rfl⟩

end Hyper.PrimePlace

namespace Price.Reduction

/-- v is positive and γ is real. The residue formulas use only the
nondegeneracy and the two Frobenius-fixed parameters. -/
structure Frame {v γ : ℂ} {u : ℕ → ℂ} {p : ℕ} (P : PrimePlace v γ u p)
    (w : ℕ → ℂ) (a : PowerSeries ℂ) : Prop where
  prime : p.Prime
  large : 5 < p
  three : p % 4 = 3
  split : Split P
  roots : ∀ n, u n^2 = 1 - (n:ℂ)
  cut : CutRecurrence v γ w a

def lin {F : Type*} [CommRing F] (v γ : F) := v - 2*γ + 1

namespace Frame
variable {v γ : ℂ} {u w : ℕ → ℂ} {a : PowerSeries ℂ} {p : ℕ}
  {P : PrimePlace v γ u p} (H : Frame P w a)

include H
theorem root_sign (j : ℕ) : w j = u j ∨ w j = -u j :=
  sq_eq_sq_iff_eq_or_eq_neg.mp ((H.cut.root j).trans (H.roots j).symm)

theorem mem (j : ℕ) : w j ∈ P.S := by
  rcases H.root_sign j with h|h
  · rw [h];exact P.hu _
  · rw [h];exact P.S.neg_mem (P.hu _)

def W (j : ℕ) : P.F := P.f ⟨w j,H.mem j⟩

theorem red (j : ℕ) : P.Red (w j) (H.W j) := ⟨_,rfl,rfl⟩

theorem sq (j : ℕ) : H.W j ^ 2 = 1 - (j:P.F) := by
  unfold W
  have hh : (⟨w j,H.mem j⟩ : P.S)^2 = 1-(j:P.S) := Subtype.ext (H.cut.root j)
  rw [← map_pow,hh,map_sub,map_one,map_natCast]

theorem sign : H.W p = 1 ∨ H.W p = -1 := by
  apply sq_eq_one_iff.mp
  rw [H.sq,CharP.cast_eq_zero P.F p,sub_zero]

theorem double_node : H.W (p+1) = 0 := by
  apply sq_eq_zero_iff.mp
  rw [H.sq,Nat.cast_succ,CharP.cast_eq_zero P.F p,zero_add,sub_self]

theorem square_next : H.W (p+2)^2 = -1 := by
  rw [H.sq,Nat.cast_add,CharP.cast_eq_zero P.F p]
  push_cast
  ring

theorem square_two : H.W 2 ^ 2 = -1 := by rw [H.sq];push_cast;ring

theorem pow_next : H.W (p+2)^p = -H.W (p+2) := by
  have hh := H.three
  obtain ⟨d,hd⟩ : ∃ d, p = 2*(2*d+1)+1 := ⟨p/4,by omega⟩
  conv_lhs => rhs; rw [hd]
  rw [pow_succ,pow_mul,H.square_next,pow_succ,pow_mul,neg_one_sq,one_pow]
  ring

theorem low (j : ℕ) (hj : j < p) : coeff j a ∈ P.S := by
  induction j using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · rw [H.cut.zero]; exact P.S.zero_mem
    · rw [H.cut.one]; exact P.S.one_mem
    rw [eq_neg_of_add_eq_zero_left (H.cut.step (n+2) (by omega))]
    apply P.S.neg_mem
    apply P.S.sum_mem
    intro m hm
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hm
    rw [q,div_eq_mul_inv]
    exact P.S.mul_mem (P.S.mul_mem
      (P.weight_mem (P.S.add_mem (P.S.neg_mem P.hv) (P.S.mul_mem P.hv (H.mem _))) _)
      (P.inv_fact_mem (by omega))) (coeff_pow_mem _ H.cut.zero (by omega) hhi
        (fun j hj => ih j (by omega) (by omega)))

end Frame
end Price.Reduction
end
end AmericanPutConvexity
