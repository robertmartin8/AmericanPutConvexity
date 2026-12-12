import AmericanPutConvexity.Hyper.WindowLimit
import AmericanPutConvexity.Hyper.CauchyWindow
import AmericanPutConvexity.Hyper.Window

/-! # Fourier data at the integer multiples of a decay rate -/

namespace AmericanPutConvexity.Hyper.Packet
open Filter Set MeasureTheory PowerSeries CauchyWindow
open scoped Topology ContDiff FourierTransform
noncomputable section

/-- A test supported in an open subset of the rate axis. -/
structure Test (s : Set ℝ) (χ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  sub : tsupport χ ⊆ s

def band (ρ : ℝ) (n : ℕ) : Set ℝ := Ioo ((n:ℝ)*ρ-ρ) (n*ρ+ρ)
def gap (ρ : ℝ) (n : ℕ) : Set ℝ := Ioo ((n:ℝ)*ρ) (n*ρ+ρ)

def wave (w χ : ℝ → ℂ) (y : ℝ) := ∫ x, phase y x * χ x * w x

def limit (p u : ℝ) (w χ : ℝ → ℂ) (a : ℂ) : Prop :=
  Tendsto (fun y => (rayWeight p y : ℂ) * phase (-y) u * wave w χ y) atTop (𝓝 a)

def rapid (w χ : ℝ → ℂ) : Prop := ∀ p : ℝ, 0 ≤ p → limit p 0 w χ 0

def order (n : ℕ) : ℝ := 3 * (n:ℝ) / 2

/-- Asymptotics up to the rate (N+1)ρ. The first positive center is ρ. -/
structure Modes (ρ : ℝ) (A : ℂ) (w : ℝ → ℂ) (a : PowerSeries ℂ) (N : ℕ) : Prop where
  peak : ∀ n : ℕ, 0 < n → n ≤ N → ∀ χ, Test (band ρ n) χ →
    limit (order n) (n*ρ) w χ (A^n * coeff n a * χ (n*ρ))
  away : ∀ n : ℕ, 0 < n → n ≤ N → ∀ χ, Test (gap ρ n) χ → rapid w χ

def conv (w v : ℝ → ℂ) (x : ℝ) := ∫ s, w s * v (x-s)

def tilt (t : ℝ) (w : ℝ → ℂ) (x : ℝ) := Complex.exp (-(t:ℂ)*x) * w x

def lap (w : ℝ → ℂ) (z : ℂ) := ∫ x : ℝ, Complex.exp (-z*x) * w x

/-- A continuous density with a lower cutoff and exponential integrability. -/
structure Spectrum (T ρ : ℝ) (w : ℝ → ℂ) : Prop where
  cont : Continuous w
  below : ∀ x < ρ, w x = 0
  int : ∀ t : ℝ, T < t → Integrable (tilt t w)

/-- The density need represent a function only on a tail. -/
structure Rep (T ρ : ℝ) (f w : ℝ → ℂ) : Prop extends Spectrum T ρ w where
  tail : ∀ᶠ t : ℝ in atTop, f t = lap w t

def freq (w : ℝ → ℂ) (x : ℝ) : ℂ := -(x:ℂ) * w x

/-- Product powers start at the first power, indexed by 1. -/
def convolutionPower (w : ℝ → ℂ) : ℕ → (ℝ → ℂ)
  | 0 => 0
  | 1 => w
  | m+2 => conv (convolutionPower w (m+1)) w

end
end AmericanPutConvexity.Hyper.Packet
