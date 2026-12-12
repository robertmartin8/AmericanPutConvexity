import AmericanPutConvexity.Hyper.PacketLower
import AmericanPutConvexity.Hyper.PacketTraceBounds
import AmericanPutConvexity.Hyper.PacketStockRep
import AmericanPutConvexity.Hyper.PacketProduct

/-! # Transfer of the local balance to Fourier coefficients -/

namespace AmericanPutConvexity.Hyper.Packet
open Filter Set MeasureTheory PowerSeries CauchyWindow
open scoped Topology ContDiff FourierTransform
noncomputable section

variable {k h T : ℝ} {n : ℕ} {w : ℝ → ℂ} {A : ℂ} {a : PowerSeries ℂ}

def mult (k h : ℝ) (m : ℕ) (z : ℂ) := q (gamma k h) (lowerRate k h z) m

def weightedTest (k h : ℝ) (m : ℕ) (χ : ℝ → ℂ) (x : ℝ) :=
  χ x * mult k h m x

def fourierSum (k h : ℝ) (n : ℕ) (w χ : ℝ → ℂ) (y : ℝ) : ℂ :=
  wave w χ y + ∑ m ∈ Finset.Icc 2 n, wave (convolutionPower w m) (weightedTest k h m χ) y

/-- Across each higher interval the localized transform equation holds
up to an error decaying faster than every power. -/
def Law (k h : ℝ) (n : ℕ) (w : ℝ → ℂ) : Prop :=
  ∀ χ, Test (band (speed k h ^ 2) n) χ → ∀ p : ℝ, 0 ≤ p →
    Tendsto (fun y => (rayWeight p y : ℂ) * fourierSum k h n w χ y) atTop (𝓝 0)

theorem band_bounds {ρ x : ℝ} (hρ:0<ρ) (hn:2≤n) (hx:x∈band ρ n) :
    ρ < x ∧ x < ((n+1:ℕ):ℝ)*ρ := by
  have hl : (2:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · nlinarith [hx.1]
  · push_cast
    linarith [hx.2]

theorem mult_analytic (k h : ℝ) (m : ℕ) {x : ℝ} (hx : speed k h ^ 2 < x) :
    AnalyticAt ℂ (mult k h m) (x:ℂ) := by
  have hr := lower_analytic k h hx
  unfold mult q weight
  fun_prop

theorem weightedTest_band (hk:0<k) (hn:2≤n) (m:ℕ) {χ:ℝ→ℂ}
    (hc:Test (band (speed k h ^2) n) χ) :
    Test (band (speed k h ^2) n) (weightedTest k h m χ) :=
  hc.mul_analytic (P:=mult k h m) (fun _ hx =>
    mult_analytic k h m (band_bounds (pow_pos (speed_pos hk h) 2) hn hx).1)

theorem phase_decay {g : ℝ → ℂ} (u:ℝ) (hg:Tendsto g atTop (𝓝 0)) :
    Tendsto (fun y => phase (-y) u * g y) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_mul,phase_norm,one_mul] using tendsto_zero_iff_norm_tendsto_zero.mp hg

theorem Modes.trim {ρ:ℝ} (h : Modes ρ A w a (n+1)) : Modes ρ A w a n :=
  ⟨fun j hj hle => h.peak j hj (by omega),fun j hj hle => h.away j hj (by omega)⟩

theorem Modes.raise {ρ : ℝ} (hρ : 0<ρ) (hw : Spectrum T ρ w)
    (ha : coeff 0 a = 0) (h : Modes ρ A w a n) (m : ℕ) (hm : 2 ≤ m) :
    Modes ρ A (convolutionPower w m) (a^m) (n+1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simpa only [convolutionPower,pow_two] using
      (Modes.product hρ hw.cont hw.cont hw.below hw.below ha ha h h)
  | succ m hm ih =>
    have hp := hw.stockPower hρ m
    have hz : coeff 0 (a^m) = 0 := by
      rw [coeff_zero_eq_constantCoeff] at ha ⊢
      rw [map_pow, ha, zero_pow (by omega : m ≠ 0)]
    rw [pow_succ,show convolutionPower w (m+1) = conv (convolutionPower w m) w by
      cases m with
      | zero => omega
      | succ => rfl]
    exact Modes.product hρ hp.cont hw.cont hp.below hw.below hz ha ih.trim h

theorem Modes.next_peak (hk:0<k) (hw:Spectrum T (speed k h ^ 2) w)
    (ha:CutRecurrence (speed k h) (gamma k h) canonicalRoot a)
    (hprev:Modes (speed k h ^ 2) A w a n)
    (hn:2≤n+1) (hl:Law k h (n+1) w) {χ:ℝ→ℂ} (hc:Test (band (speed k h ^ 2) (n+1)) χ) :
    limit (order (n+1)) (((n+1:ℕ):ℝ)*speed k h ^ 2) w χ
      (A^(n+1)*coeff (n+1) a * χ (((n+1:ℕ):ℝ)*speed k h ^ 2)) := by
  let u := ((n+1:ℕ):ℝ)*speed k h ^2
  let p := order (n+1)
  have hρ := pow_pos (speed_pos hk h) 2
  have hs := phase_decay u (hl χ hc p (by unfold p order; positivity))
  have ht := tendsto_finsetSum (Finset.Icc 2 (n+1)) (fun m hm =>
    (hprev.raise hρ hw ha.zero m (Finset.mem_Icc.mp hm).1).peak (n+1) (by omega) le_rfl _
      (weightedTest_band hk hn m hc))
  have hv := hs.sub ht
  have heq : 0 - (∑ m ∈ Finset.Icc 2 (n+1), A^(n+1) * coeff (n+1) (a ^ m) *
        weightedTest k h m χ u) = A^(n+1)*coeff (n+1) a * χ u := by
    have he := ha.step (n+1) hn
    rw [show coeff (n+1) a = _ from eq_neg_of_add_eq_zero_left he, mul_neg, neg_mul,
      Finset.mul_sum, Finset.sum_mul, zero_sub]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    unfold weightedTest mult u
    rw [lower_center hk hn]
    ring
  rw [heq] at hv
  apply hv.congr'
  filter_upwards with y
  simp only [fourierSum, ← Finset.mul_sum, ← mul_assoc]
  ring

theorem gap_test_band {ρ:ℝ} (hρ:0<ρ) {χ:ℝ→ℂ} (hc:Test (gap ρ n) χ) :
    Test (band ρ n) χ := by
  refine ⟨hc.smooth,hc.compact,fun x hx => ?_⟩
  obtain ⟨hl,hr⟩ := hc.sub hx
  exact ⟨(sub_lt_self _ hρ).trans hl,hr⟩

theorem Modes.next_away (hk:0<k) (hw:Spectrum T (speed k h ^ 2) w)
    (ha:CutRecurrence (speed k h) (gamma k h) canonicalRoot a)
    (hprev:Modes (speed k h ^ 2) A w a n)
    (hn:2≤n+1) (hl:Law k h (n+1) w) {χ:ℝ→ℂ} (hc:Test (gap (speed k h ^ 2) (n+1)) χ) :
    rapid w χ := by
  intro p hp
  have hρ := pow_pos (speed_pos hk h) 2
  have hband := gap_test_band hρ hc
  have hs := phase_decay 0 (hl χ hband p hp)
  have htest (m:ℕ) : Test (gap (speed k h ^2) (n+1)) (weightedTest k h m χ) :=
    hc.mul_analytic (P:=mult k h m) (fun _ hx =>
      mult_analytic k h m (band_bounds hρ hn (show _ ∈ band _ _ from
        ⟨(sub_lt_self _ hρ).trans hx.1,hx.2⟩)).1)
  have ht := tendsto_finsetSum (Finset.Icc 2 (n+1)) (fun m hm =>
    (hprev.raise hρ hw ha.zero m (Finset.mem_Icc.mp hm).1).away (n+1) (by omega) le_rfl _
      (htest m) p hp)
  have hv := hs.sub ht
  simp only [Finset.sum_const_zero,sub_zero] at hv
  apply hv.congr'
  filter_upwards with y
  simp only [fourierSum, ← Finset.mul_sum, ← mul_assoc]
  ring

theorem modes_all (hk:0<k) (hw:Spectrum T (speed k h ^ 2) w)
    (ha:CutRecurrence (speed k h) (gamma k h) canonicalRoot a)
    (hinit:Modes (speed k h ^ 2) A w a 1)
    (hl:∀ n:ℕ,2≤n → Law k h n w) :
    ∀ n, Modes (speed k h ^ 2) A w a n := by
  intro n
  induction n with
  | zero => exact hinit.trim
  | succ n ih =>
    by_cases h : 2 ≤ n+1
    · constructor
      · intro j hj he
        rcases he.eq_or_lt with rfl | hle
        · exact fun _ hc => ih.next_peak hk hw ha h (hl _ h) hc
        · exact ih.peak _ hj (by omega)
      · intro j hj he
        rcases he.eq_or_lt with rfl | hle
        · exact fun _ hc => ih.next_away hk hw ha h (hl _ h) hc
        · exact ih.away _ hj (by omega)
    · rw [show n = 0 by omega]
      exact hinit

end
end AmericanPutConvexity.Hyper.Packet
