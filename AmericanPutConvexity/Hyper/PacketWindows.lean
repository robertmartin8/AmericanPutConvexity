import AmericanPutConvexity.Hyper.PacketWindowsBuild
import AmericanPutConvexity.Hyper.PacketAlgebra

/-! # The Fourier windows for an exponentially integrable spectrum -/

namespace AmericanPutConvexity.Hyper.Packet

theorem windows_exists (T : ℝ) {ρ : ℝ} {A : ℂ} (hρ : 0 < ρ) (hA : A ≠ 0) :
    ∃ W : FourierWindows (-(ρ:ℂ)), W.R = Represents T ρ A :=
  windows_of_closure T hρ hA (Represents.product hρ) (Represents.jets hρ)

end AmericanPutConvexity.Hyper.Packet
