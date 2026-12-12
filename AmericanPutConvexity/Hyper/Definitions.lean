import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace AmericanPutConvexity.Hyper
open PowerSeries

/-- A place over a rational prime, on enough of the coefficient ring. -/
structure PrimePlace (v γ : ℂ) (u : ℕ → ℂ) (p : ℕ) where
  S : Subring ℂ
  F : Type
  [fld : Field F]
  [charP : CharP F p]
  f : S →+* F
  hv : v ∈ S
  hg : γ ∈ S
  hu : ∀ j, u j ∈ S
  hinv : ∀ j : ℕ, 0 < j → j < p → (j : ℂ)⁻¹ ∈ S
  hroot : f ⟨u p, hu p⟩ = 1

attribute [instance] PrimePlace.fld PrimePlace.charP

/-- Polynomial part of the coefficients before division by the factorial. -/
noncomputable def weight (γ r : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (m - 1) *
    (γ * (r + γ) ^ (m - 1) - (γ - 1) * (r + γ - 1) ^ (m - 1))

noncomputable def q (γ r : ℂ) (m : ℕ) : ℂ :=
  weight γ r m / (m.factorial : ℂ)

/-- The normalized leading jumps at all the cuts, equation (H1). -/
structure CutRecurrence (v γ : ℂ) (u : ℕ → ℂ) (a : PowerSeries ℂ) : Prop where
  zero : coeff 0 a = 0
  one : coeff 1 a = 1
  root : ∀ n, u n ^ 2 = 1 - (n : ℂ)
  pos : v ≠ 0
  rv : star v = v
  rg : star γ = γ
  step : ∀ n : ℕ, 2 ≤ n →
    coeff n a + ∑ m ∈ Finset.Icc 2 n,
      q γ (-v + v * u n) m * coeff n (a ^ m) = 0

end AmericanPutConvexity.Hyper
