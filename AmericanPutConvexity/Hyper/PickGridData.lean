import AmericanPutConvexity.Hyper.PickData
import AmericanPutConvexity.Geometry.GridOrder
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-! # A finite test on a quadratic number of equally spaced maturities -/

namespace AmericanPutConvexity.Hyper
open Geometry
noncomputable section

def binWeight (N r : ℕ) (p : ℝ) : ℝ :=
  (N.choose r : ℝ) * p^r * (1-p)^(N-r)

def gridWeight (u : ℕ → ℝ) (N j : ℕ) : ℝ :=
  (N.choose j : ℝ) * gridDiff j u (N-j)

def gridValues (f : ℝ → ℝ) (n r : ℕ) : ℝ := f ((r : ℝ)/n)

def gridAverage (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n^2+1),
    binWeight (n^2) r (1-Real.exp (-t/n)) * gridValues f n r

end
end AmericanPutConvexity.Hyper
