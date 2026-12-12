import AmericanPutConvexity.Hyper.PacketAlgebraJets
import AmericanPutConvexity.Hyper.PacketProduct

/-! # Multiplication of represented functions -/
namespace AmericanPutConvexity.Hyper.Packet
open PowerSeries

variable {T ρ : ℝ} {A : ℂ}

/-- Multiplication is convolution on the nonconstant densities. The unit
is handled separately since it has an atom at rate zero. -/
theorem Represents.product (hρ : 0 < ρ)
    {f g : ℝ → ℂ} {a b : PowerSeries ℂ}
    (hf : Represents T ρ A f a) (hg : Represents T ρ A g b) :
    Represents T ρ A (f*g) (a*b) := by
  rcases hf with ⟨rfl,rfl⟩ | ⟨w,hw,ha,hwa⟩
  · simpa only [one_mul] using hg
  rcases hg with ⟨rfl,rfl⟩ | ⟨v,hv,hb,hvb⟩
  · rw [mul_one, mul_one]
    exact Or.inr ⟨w, hw, ha, hwa⟩
  refine Or.inr ⟨conv w v, Rep.conv hρ hw hv, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ha, zero_mul]
  · intro N
    have hm := Modes.product hρ hw.cont hv.cont hw.below hv.below ha hb (hwa N) (hvb N)
    exact ⟨fun n hn hnN => hm.peak n hn (Nat.le_succ_of_le hnN),
      fun n hn hnN => hm.away n hn (Nat.le_succ_of_le hnN)⟩

end AmericanPutConvexity.Hyper.Packet
