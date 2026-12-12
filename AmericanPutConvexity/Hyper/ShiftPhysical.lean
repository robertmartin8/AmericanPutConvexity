import AmericanPutConvexity.Hyper.ShiftIndependence
import AmericanPutConvexity.Hyper.ShiftUnits
import AmericanPutConvexity.Hyper.ShiftHardy
import AmericanPutConvexity.Hyper.ShiftCompact
import AmericanPutConvexity.Hyper.ShiftZeros

/-! # Shifted observations on compact sets and on arbitrary thick grids -/

namespace AmericanPutConvexity.Hyper.Shift
open Filter Set MeasureTheory Packet
open scoped Topology
noncomputable section

variable {m l d : ℕ} {K r q σ : ℝ}

theorem Regular.units {f g : Fin m → ℝ → ℂ} {s : Fin m → ℝ} {a : ℝ} {c b : Fin m → ℂ}
    (hf : Regular (vector f (fun j => a*s j) l)) (ha : 0 < a) (hc : ∀ i, c i ≠ 0)
    (he : ∀ i t, 0 < t → g i t = c i * f i (a*t) + b i) : Regular (vector g s l) := by
  let u := fun i : Fin m × Fin l => c i.1 * (a:ℂ)^i.2.val
  let v := fun i : Fin m × Fin l => if i.2.val = 0 then b i.1 else 0
  have heu : ∀ᶠ t : ℝ in atTop, ∀ i : Fin m × Fin l,
      vector g s l i t = u i * vector f (fun j => a*s j) l i (a*t) + v i := by
    have hl : ∀ᶠ t : ℝ in atTop, ∀ i, 0 < t+s i := by
      apply eventually_all.mpr
      intro i
      filter_upwards [eventually_gt_atTop (-s i)] with t ht using by linarith
    filter_upwards [hl] with t ht i using units_jet (he i.1) s l ht i
  have hu : ∀ i, u i ≠ 0 :=
    fun i => mul_ne_zero (hc i.1) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne'))
  obtain ⟨hfree,S,_,hh⟩ := hf
  refine ⟨hfree.units ha hu heu, max 1 (S/a), le_max_left _ _,?_⟩
  intro i
  obtain ⟨G,hG,⟨C,hC⟩,h⟩ := hardy_price (hardy_scale (hh i) ha) (u i) (v i)
  refine ⟨G,fun z hz => hG z ((le_max_right 1 (S/a)).trans_lt (show max 1 (S/a) < z.re from hz)),
    ⟨C,fun z hz => hC z ((le_max_right 1 (S/a)).trans_lt (show max 1 (S/a) < z.re from hz))⟩,?_⟩
  filter_upwards [heu,h] with t ht he' using (ht i).trans he'

theorem Regular.grid {ι : Type} {Y : ι → ℝ → ℂ} (hY : Regular Y)
    {t : ℕ → ℝ} (hg : Grid t) (P : ℕ → MvPolynomial ι ℂ) (hp : ∃ j ≤ d, P j ≠ 0) :
    ∃ᶠ n in atTop, expr Y d P (t n) ≠ 0 := by
  obtain ⟨hf,T,ht,h⟩ := hY
  change ¬ ∀ᶠ n in atTop, ¬ expr Y d P (t n) ≠ 0
  simp only [not_not]
  intro he
  have hz := (hardy_expr ht h d P).zeros hg
    (he.mono fun n hn => by simp only [hn, zero_div])
  apply hf P hp
  filter_upwards [hz,eventually_gt_atTop 0] with x hx hx'
  exact (div_eq_zero_iff.mp hx).resolve_right
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx'.ne'))

open Stopping Boundary Geometry

def Choice (K r q σ : ℝ) (v : Fin m → ℝ → ℝ) : Prop :=
  ∀ i, v i = physicalLog K r q σ ∨ v i = physicalStock K r q σ

theorem Choice.regular {v : Fin m → ℝ → ℝ} (hv : Choice K r q σ v)
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {s : Fin m → ℝ} (hs : Function.Injective s) (l : ℕ) :
    Regular (vector (fun i t => (v i t : ℂ)) s l) := by
  let k := normalizedRate r σ
  let h := normalizedRate q σ
  let a := σ^2/2
  have hk : 0 < k := by unfold k normalizedRate; positivity
  have hh : 0 ≤ h := by unfold h normalizedRate; positivity
  have ha : 0 < a := by unfold a; positivity
  have hchoice (i : Fin m) : ∃ (f : ℝ → ℂ) (c b : ℂ),
      (f = logGap k h ∨ f = fun t => Complex.exp (logGap k h t) - 1) ∧ c ≠ 0 ∧
      ∀ t, 0 < t → (v i t : ℂ) = c * f (a*t) + b := by
    rcases hv i with he | he
    · refine ⟨logGap k h, 1, (Real.log (floorPrice k h):ℂ), Or.inl rfl, one_ne_zero,?_⟩
      intro t ht
      rw [he,physicalLog,physical_log_normalization hK hr hq hσ ht,one_mul,logGap,
        sub_add_cancel]
      rfl
    · let c := (K:ℂ) * floorPrice k h
      refine ⟨_,c,c,Or.inr rfl,mul_ne_zero (Complex.ofReal_ne_zero.mpr hK.ne')
        (Complex.ofReal_ne_zero.mpr (floor_pos hk h).ne'),?_⟩
      intro t ht
      rw [he,physicalStock,physical_stock_normalization hK hr hq hσ ht,Complex.ofReal_mul]
      change (K:ℂ) * stockPrice k h (a*t) = _
      have heq := stock_gap_eq hk hh (mul_pos ha ht)
      unfold stockGap at heq
      dsimp [c]
      linear_combination (K:ℂ)*heq
  choose f c b hf hc hb using hchoice
  have hi : Function.Injective (fun j => a*s j) :=
    fun _ _ he => hs (mul_left_cancel₀ ha.ne' he)
  exact (gaps hk hh f hf hi l).units ha hc hb

end
end AmericanPutConvexity.Hyper.Shift
