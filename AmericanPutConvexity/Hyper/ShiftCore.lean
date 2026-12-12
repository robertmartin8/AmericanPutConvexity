import AmericanPutConvexity.Hyper.PhysicalHyper
import AmericanPutConvexity.Hyper.DilationCanonical

/-! # Polynomial tests of jets at finitely many distinct maturities -/

namespace AmericanPutConvexity.Hyper.Shift
open Filter Set MeasureTheory Packet
open scoped Topology
noncomputable section

/-- Evaluate a polynomial in time and a finite family of observations. -/
def expr {ι : Type} (Y : ι → ℝ → ℂ) (d : ℕ) (P : ℕ → MvPolynomial ι ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (d+1), (t:ℂ)^j * MvPolynomial.eval (fun i => Y i t) (P j)

/-- There is no identity on any tail. -/
def Free {ι : Type} (Y : ι → ℝ → ℂ) : Prop :=
  ∀ {d : ℕ} (P : ℕ → MvPolynomial ι ℂ), (∃ j ≤ d, P j ≠ 0) →
    ¬ ∀ᶠ t : ℝ in atTop, expr Y d P t = 0

def jets {m : ℕ} (f : ℝ → ℂ) (s : Fin m → ℝ) (l : ℕ) : Fin m × Fin l → ℝ → ℂ :=
  fun i => iteratedDeriv i.2.val (fun t => f (t + s i.1))

/-- A grid which need not be regularly spaced or of positive density. -/
structure Grid (t : ℕ → ℝ) : Prop where
  inj : Function.Injective t
  far : Tendsto t atTop atTop
  thick : ¬Summable (fun n => (t n)⁻¹)

/-- Bounded holomorphic continuation on a right half-plane, after a tilt in time. -/
def Hardy (T : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | T < z.re} ∧
    (∃ C : ℝ, ∀ z : ℂ, T < z.re → ‖G z‖ ≤ C) ∧ (∀ᶠ t in atTop, f t = G t)

def scale (ρ : ℝ) (s : ℝ) := Real.exp (-s*ρ)

end
end AmericanPutConvexity.Hyper.Shift
