import AmericanPutConvexity.Hyper.Definitions

namespace AmericanPutConvexity.Hyper

/-- Formal Euler derivatives (w d/dw)^i. -/
noncomputable def eulerJet {m : ℕ} (a : PowerSeries ℂ) (i : Fin m) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n : ℂ) ^ (i : ℕ) * PowerSeries.coeff n a

end AmericanPutConvexity.Hyper
