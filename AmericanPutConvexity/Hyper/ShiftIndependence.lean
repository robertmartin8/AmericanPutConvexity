import AmericanPutConvexity.Hyper.ShiftTransfer
import AmericanPutConvexity.Hyper.ShiftExp
import AmericanPutConvexity.Hyper.ShiftFormal
import AmericanPutConvexity.Hyper.ShiftDensity

/-! # Mixed stock and log observations at distinct shifts -/

namespace AmericanPutConvexity.Hyper.Shift
open Filter Set MeasureTheory Packet
open scoped Topology
noncomputable section

open PowerSeries
variable {k h T ρ : ℝ} {A : ℂ} {a : PowerSeries ℂ} {m : ℕ}

/-- The two forms of the observable after removing constants. -/
private theorem alternative
    {f w g : ℝ → ℂ} (hr : 0 < ρ) (hf : Rep T ρ f w) (ha : coeff 0 a = 0)
    (hw : ∀ n, Modes ρ A w a n)
    (hg : g = f ∨ g = (fun t => Complex.exp (f t) - 1)) :
    ∃ b : PowerSeries ℂ,
      (∀ K : IntermediateField ℚ ℂ, ∀ n, (∀ j < n, coeff j a ∈ K) → coeff n b - coeff n a ∈ K) ∧
      ∀ S s, T ≤ S+s → Represents S ρ A (fun t => g (t+s)) (rescale (scale ρ s : ℂ) b) := by
  rcases hg with rfl|rfl
  · exact ⟨a,fun K _ _ => by simp, fun _ _ hs => shifted hf ha hw hs⟩
  · have he : ∀ᶠ t in atTop, Complex.exp (f t) - 1 = 1 * (Complex.exp (f t) - 1) :=
      Eventually.of_forall fun _ => (one_mul _).symm
    obtain ⟨v,hv,hg⟩ := stock_rep hr hf ha hw he
    have h0 : coeff 0 (stockGapSeries 1 a) = 0 := by
      rw [stockGapSeries,coeff_C_mul,map_sub,stockSeries_coeff_zero ha,coeff_one]
      simp
    exact ⟨_,exp_triangular ha,fun _ _ hs => shifted hv h0 hg hs⟩

def vector (f : Fin m → ℝ → ℂ) (s : Fin m → ℝ) (l : ℕ) :
    Fin m × Fin l → ℝ → ℂ := fun i => jets (f i.1) s l i

/-- A single half-plane works for every observation, and the polynomial
test of those observations cannot vanish on a tail. -/
def Regular {ι : Type} (Y : ι → ℝ → ℂ) : Prop :=
  Free Y ∧ ∃ S : ℝ, 1 ≤ S ∧ ∀ i, Hardy S (Y i)

/-- The log-gap or its exponential minus one may be chosen separately
at every distinct shift. All orders below `l` are allowed. -/
theorem gaps (hk : 0 < k) (hh : 0 ≤ h) (f : Fin m → ℝ → ℂ)
    (hf : ∀ i, f i = logGap k h ∨ f i = (fun t => Complex.exp (logGap k h t) - 1))
    {s : Fin m → ℝ} (hs : Function.Injective s) (l : ℕ) :
    Regular (vector f s l) := by
  obtain ⟨T,w,ht,hw⟩ := canonical_spectrum hk hh
  have hρ := pow_pos (speed_pos hk h) 2
  obtain ⟨a,ha,_⟩ := canonicalCutRecurrence (speed k h) (gamma k h) (speed_pos hk h)
  obtain ⟨A,hA,hm⟩ := canonical_fourier_modes hk hh hw ha
  choose g hg hrep using fun i => alternative hρ hw ha.zero hm (hf i)
  have hl : ∀ᶠ S : ℝ in atTop, ∀ i, T ≤ S+s i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (T - s i)] with S hS
    exact sub_le_iff_le_add.mp hS
  obtain ⟨S,hS,hSs⟩ := ((eventually_ge_atTop T).and hl).exists
  obtain ⟨W,hW⟩ := windows_exists S hρ hA
  have hsrep : Rep S (speed k h ^ 2) (logGap k h) w :=
    ⟨⟨hw.cont,hw.below,fun t hu => hw.int t (hS.trans_lt hu)⟩,hw.tail⟩
  have hlog : W.R (logGap k h) a := by rw [hW]; exact Or.inr ⟨w,hsrep,ha.zero,hm⟩
  have hne : a ≠ 0 := fun he => by simpa [he] using ha.one
  have hY := fun i : Fin m × Fin l => Represents.jets hρ (hrep i.1 S _ (hSs i.1)) i.2
  exact ⟨free_of_independent W hlog hne ha.zero (by rw [hW]; exact hY)
      (mixed_independent ha.escapes hρ hs l g hg),
    S+1, by linarith, fun i => hardy_of_represents hρ (hY i)⟩

end
end AmericanPutConvexity.Hyper.Shift
