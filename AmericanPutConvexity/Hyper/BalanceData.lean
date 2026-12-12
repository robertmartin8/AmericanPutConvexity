import AmericanPutConvexity.Hyper.Maturity
import AmericanPutConvexity.Stopping.ActualPriceC1
import AmericanPutConvexity.Stopping.ActualContinuousContract

/-!
# Testing the actual premium against an exponential weight

Here l is the exponent in log price and s is the time discount. Integrating
the pricing equation once in space on a finite strip leaves just two traces.
These definitions are independent of boundary derivatives.
-/

namespace AmericanPutConvexity.Hyper
open Stopping MeasureTheory Set
noncomputable section

def balanceRate (k h l : ℝ) : ℝ := l^2 + (k-h-1)*l - k

def balanceSource (k h l x : ℝ) : ℝ :=
  k/l * Real.exp (-l*x) - h/(l-1) * Real.exp (-(l-1)*x)

def balanceMass (k h l d L t : ℝ) : ℝ :=
  ∫ x in d..L, Real.exp (-l*x) * canonicalIntrinsicPremium k h x t

def balanceFlux (k h l x t : ℝ) : ℝ :=
  Real.exp (-l*x) * (deriv (fun y => canonicalIntrinsicPremium k h y t) x +
    (l+k-h-1)*canonicalIntrinsicPremium k h x t) + balanceSource k h l x

def balanceDensity (k h l x t : ℝ) : ℝ :=
  Real.exp (-l*x) * deriv (canonicalPrice k h x) t

def SpatialBalance (k h : ℝ) : Prop :=
  ∀ l : ℝ, 1 < l → 0 < balanceRate k h l →
    (∫ t in Ioi (0:ℝ), Real.exp (-balanceRate k h l * t) *
      balanceSource k h l (canonicalLogBoundary k h t)) = 1 / (l*(l-1))

end
end AmericanPutConvexity.Hyper
