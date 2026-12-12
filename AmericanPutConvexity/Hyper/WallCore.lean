import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From the stopping transform to the heat equation in layer coordinates

The function τ gives the time when the decreasing gap F first reaches a level.
Levels above the initial gap carry time zero. Their weights can have either sign.
-/

namespace AmericanPutConvexity.Hyper.Wall
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- Time density of the one-sided heat kernel. -/
def ray (d u : ℝ) : ℝ :=
  if 0 < u then d / (2 * Real.sqrt Real.pi * (u * Real.sqrt u)) *
    Real.exp (-(d ^ 2) / (4 * u)) else 0

theorem ray_zero {u : ℝ} (h : u ≤ 0) (d : ℝ) : ray d u = 0 := if_neg (not_lt.mpr h)

theorem ray_eq {u : ℝ} (h : 0 < u) (d : ℝ) :
    ray d u = d / (2 * Real.sqrt Real.pi * (u * Real.sqrt u)) *
      Real.exp (-(d ^ 2) / (4 * u)) := if_pos h

theorem ray_nonneg {d : ℝ} (hd : 0 ≤ d) (u : ℝ) : 0 ≤ ray d u := by
  rcases le_or_gt u 0 with hu|hu
  · rw [ray_zero hu]
  rw [ray_eq hu]
  positivity

@[fun_prop]
theorem ray_measurable : Measurable (fun x : ℝ × ℝ => ray x.1 x.2) := by
  unfold ray
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const

structure Data where
  ρ : ℝ
  L : ℝ
  M : ℝ
  F : ℝ → ℝ
  q : ℝ → ℝ
  τ : ℝ → ℝ
  ρpos : 0 < ρ
  Lpos : 0 < L
  Mpos : 0 < M
  pos : ∀ {t : ℝ}, 0 < t → 0 < F t
  lt : ∀ {t : ℝ}, 0 < t → F t < L
  anti : StrictAntiOn F (Ioi 0)
  cont : ∀ {t : ℝ}, 0 < t → ContinuousAt F t
  vanish : Tendsto F atTop (𝓝 0)
  qc : Continuous q
  q0 : q 0 = 1
  qp : ∀ {t : ℝ}, 0 < t → 0 < q (F t)
  meas : Measurable τ
  nonneg : ∀ y, 0 ≤ τ y
  before : ∀ {y t : ℝ}, 0 < y → 0 < t → (t < τ y ↔ y < F t)
  hit : ∀ {y : ℝ}, 0 < y → 0 < τ y → F (τ y) = y
  moment : IntegrableOn (fun y => Real.exp (ρ * τ y)) (Ioo 0 L)

namespace Data

def mass (D : Data) (y : ℝ) := D.q y * Real.exp (D.ρ * D.τ y)

def Lap (D : Data) : Prop :=
  ∀ᶠ z : ℝ in atTop, D.M * Real.exp (-z * D.L) =
    ∫ y in Ioo 0 D.L, Real.exp (-z * y - z ^ 2 * D.τ y) * D.mass y

def Exterior (D : Data) : Prop :=
  ∀ {t x : ℝ}, 0 < t → x < D.F t →
    D.M * ray (D.L - x) t = ∫ y in Ioo 0 D.L, ray (y - x) (t - D.τ y) * D.mass y

def Holder (D : Data) : Prop :=
  ∀ {a b : ℝ}, 0 < a → a < b → ∃ C : ℝ, 0 < C ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → (D.F s - D.F t)^2 ≤ C * (t-s)

def Lip (D : Data) : Prop :=
  ∀ {a b : ℝ}, 0 < a → a < b → ∃ C : ℝ, 0 < C ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → D.F s - D.F t ≤ C * (t-s)

def regular (D : Data) (e t y : ℝ) : ℝ :=
  (ray (y - D.F t + e) (t - D.τ y) - ray e (t - D.τ y)) * D.mass y

def J (D : Data) (t : ℝ) : ℝ :=
  D.M * ray (D.L - D.F t) t -
    ∫ y in Ioo 0 D.L, ray (y - D.F t) (t - D.τ y) * D.mass y

variable (D : Data) {t y : ℝ}

theorem time (ht : 0 < t) : D.τ (D.F t) = t := by
  have ht' : 0 < t/2 := half_pos ht
  have hp := ht'.trans ((D.before (D.pos ht) ht').mpr
    (D.anti ht' ht (by linarith : t/2 < t)))
  exact D.anti.injOn hp ht (D.hit (D.pos ht) hp)

theorem west (hy : 0 < y) (ht : 0 < t) : D.τ y ≤ t ↔ D.F t ≤ y :=
  le_iff_le_iff_lt_iff_lt.mpr (D.before hy ht)

theorem east (hy : 0 < y) (ht : 0 < t) : D.τ y < t ↔ D.F t < y := by
  refine ⟨fun h => lt_of_le_of_ne ((D.west hy ht).mp h.le) ?_,fun h =>
    lt_of_le_of_ne ((D.west hy ht).mpr h.le) ?_⟩
  · rintro rfl
    exact h.ne (D.time ht)
  · intro he
    exact h.ne (by rw [← he, D.hit hy (he.symm ▸ ht)])

theorem mp (hy : 0 < y) (ht : 0 < D.τ y) : 0 < D.mass y := by
  exact mul_pos (by simpa only [D.hit hy ht] using D.qp ht) (Real.exp_pos _)

theorem mass_meas : Measurable D.mass :=
  D.qc.measurable.mul ((measurable_const.mul D.meas).exp)

theorem int : IntegrableOn D.mass (Ioo 0 D.L) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=D.L)).bddAbove_image (f:=fun y => ‖D.q y‖)
    D.qc.norm.continuousOn
  exact D.moment.bdd_mul D.qc.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun y hy =>
      show ‖D.q y‖ ≤ C from hC ⟨y,Ioo_subset_Icc_self hy,rfl⟩)

end Data
end
end AmericanPutConvexity.Hyper.Wall
