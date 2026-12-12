import AmericanPutConvexity.Hyper.PacketData
import AmericanPutConvexity.Hyper.CauchyWindowAngular

/-! # Compact and Cauchy parts of a continued transform -/

namespace AmericanPutConvexity.Hyper.Packet

open Set MeasureTheory CauchyWindow
noncomputable section

def partialM (f : ℝ → ℂ) (D : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioc (0:ℝ) D, Complex.exp (z*t) * f t

def sheetM (f w : ℝ → ℂ) (D : ℝ) (z : ℂ) : ℂ :=
  partialM f D z + Complex.exp ((D:ℂ)*z) *
    ∫ x : ℝ, tilt D w x / ((x:ℂ)-z)

theorem sheetM_cauchy (f w : ℝ → ℂ) (D x e : ℝ) :
    sheetM f w D ((x:ℂ)-e*Complex.I) =
      partialM f D ((x:ℂ)-e*Complex.I) + cauchy volume D w x e := by
  unfold sheetM cauchy
  simp only [sub_sub_eq_add_sub, denom, tilted, tilt]
  congr 2
  apply integral_congr_ae
  filter_upwards with a
  congr 1
  ring

end
end AmericanPutConvexity.Hyper.Packet
