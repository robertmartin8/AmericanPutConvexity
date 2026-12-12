import AmericanPutConvexity.Hyper.PacketData

/-! # Laplace representations with prescribed Fourier modes at every positive center -/

namespace AmericanPutConvexity.Hyper.Packet
open Filter Set MeasureTheory PowerSeries CauchyWindow
open scoped Topology ContDiff FourierTransform
noncomputable section

variable {T ρ : ℝ} {A : ℂ}

def Represents (T ρ : ℝ) (A : ℂ) (f : ℝ → ℂ) (a : PowerSeries ℂ) : Prop :=
  (f = 1 ∧ a = 1) ∨
    ∃ w, Rep T ρ f w ∧ coeff 0 a = 0 ∧ ∀ N, Modes ρ A w a N

end
end AmericanPutConvexity.Hyper.Packet
