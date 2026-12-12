import AmericanPutConvexity.Geometry.TailGauge
import AmericanPutConvexity.Boundary.ComparisonTail
import AmericanPutConvexity.Boundary.ParabolicMaximum

/-!
# Comparison on a moving strip when the dividend exceeds the rate

The forcing has the required sign on the half-line ending at the expiry
wall. Both the comparison line and the exercise boundary stay in this
half-line. At expiry the boundary uses its right limit.
-/

namespace AmericanPutConvexity.Geometry

open Set Filter Boundary Boundary.Comparison
open scoped Topology ContDiff

theorem straightDifference_tail_estimate {k h c d : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : TailSolution k h p b) (hc : 0 < c) (hd : d ≤ 0) :
    ∃ C lam δ : ℝ, 0 < C ∧ 0 < lam ∧ 0 < δ ∧
      ∀ x, 0 ≤ x → ∀ t, 0 ≤ t →
        |straightDifference p k h c d x t + 1| ≤
          C * (Real.exp (-lam * x) + Real.exp (-δ * x)) := by
  let lam := positiveRoot (k - h - 1 - c) k
  let μ := growthRate (k - h - 1 + 2 - c) h
  let A := leadingWeight (k - h - 1 - c) k
  have hlam : 0 < lam := (roots_signs (β := k - h - 1 - c) hp.rate_pos).1
  have hA : 0 < A := leadingWeight_pos hp.rate_pos
  have hgap : μ + 1 < lam := positive_root_gap rfl hp.rate_pos hc
    (growthRate_nonneg hp.dividend_nonneg) (growthRate_equation hp.dividend_nonneg)
  refine ⟨A⁻¹, lam, lam - μ - 1, inv_pos.mpr hA, hlam, by linarith, ?_⟩
  intro x hx t ht
  exact normalizedDifference_exp_bound hA hlam hgap (profile_exp_lower hp.rate_pos)
    (fun z => (profile_data hp.dividend_nonneg).pos z |>.le)
    (fun _ hz => profile_exp_upper hp.dividend_nonneg hz) hc.le hd hx ht
    ((putPayoff_nonneg x).trans (hp.dominates x t ht)) (hp.bounded x t ht)

/-- Uniform-in-time version of (17), expressed without an interchange of limits. -/
theorem straightDifference_uniform_tail {k h c d : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : TailSolution k h p b) (hc : 0 < c) (hd : d ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 0 < X ∧ ∀ x, X ≤ x → ∀ t, 0 ≤ t →
      |straightDifference p k h c d x t + 1| < ε := by
  obtain ⟨C, lam, δ, _, hlam, hδ, hbound⟩ := straightDifference_tail_estimate hp hc hd
  have hL : Tendsto (fun x : ℝ => Real.exp (-lam * x)) atTop (nhds 0) := by
    simpa only [Function.comp_def, neg_mul, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)
  have hD : Tendsto (fun x : ℝ => Real.exp (-δ * x)) atTop (nhds 0) := by
    simpa only [Function.comp_def, neg_mul, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
  have hT : Tendsto (fun x : ℝ => C * (Real.exp (-lam * x) + Real.exp (-δ * x)))
      atTop (nhds 0) := by simpa using (hL.add hD).const_mul C
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hT.eventually (Iio_mem_nhds hε))
  refine ⟨max 1 X, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx t ht
  have hx0 : 0 ≤ x := (zero_le_one.trans (le_max_left _ _)).trans hx
  exact (hbound x hx0 t ht).trans_lt (hX x ((le_max_right _ _).trans hx))

/-- A single positive right endpoint works for every nonnegative time, even
before any epsilon shift is applied. -/
theorem straightDifference_right_negative {k h c d : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : TailSolution k h p b) (hc : 0 < c) (hd : d ≤ 0) :
    ∃ X : ℝ, 0 < X ∧ ∀ x, X ≤ x → ∀ t, 0 ≤ t → straightDifference p k h c d x t < 0 := by
  obtain ⟨X, hX, htail⟩ := straightDifference_uniform_tail hp hc hd (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨X, hX, ?_⟩
  intro x hx t ht
  have hb := (abs_lt.mp (htail x hx t ht)).2
  linarith


private theorem tail_excess_nonneg {k h c ℓ z : ℝ} {f g : ℝ → ℝ}
    (hk : 0 < k) (hkh : k < h)
    (hf : ProfileData (k - h - 1 - c) k f)
    (hg : ProfileData (k - h - 1 + 2 - c) h g)
    (hc : 0 ≤ c) (hℓ : ℓ ≤ expiryWall k h) (hx : ℓ + z ≤ expiryWall k h) :
    0 ≤ excess f g ℓ z := by
  have hfs := hf.smooth
  have hgs := hg.smooth
  have hH : ContDiff ℝ ∞ (excess f g ℓ) := by unfold excess; fun_prop
  obtain ⟨hsum, hprod⟩ := roots_sum_product (β := k - h - 1 - c) hk.le
  obtain ⟨hzero, hslope⟩ := excess_initial hf hg ℓ
  apply ode_nonneg_of_factored_forcing (u := positiveRoot (k - h - 1 - c) k)
    (v := negativeRoot (k - h - 1 - c) k) hH (min_le_left 0 z) (le_max_left 0 z)
      hzero hslope ?_ ⟨min_le_right 0 z, le_max_right 0 z⟩
  intro y hy
  have hxy : ℓ + y ≤ expiryWall k h := by
    have hm : max 0 z ≤ expiryWall k h - ℓ := max_le (by linarith) (by linarith)
    linarith [hy.2.trans hm]
  have hw := Real.exp_le_exp.mpr hxy
  rw [wall_exp hk hkh] at hw
  have hforce := (le_div_iff₀ (hk.trans hkh)).mp hw
  have hpos := mul_nonneg (mul_nonneg hc (Real.exp_pos (ℓ + y)).le)
    (sub_nonneg.mpr (hg.ge_one y))
  rw [hsum, hprod]
  linarith [excess_equation rfl hf hg ℓ y]

/-- Both points used by the two-sided ODE comparison lie below the expiry wall. -/
theorem straightPrice_dominates {k h c d x t : ℝ}
    (hk : 0 < k) (hkh : k < h) (hc : 0 ≤ c) (hd : d ≤ expiryWall k h)
    (ht : 0 ≤ t) (hx : x ≤ expiryWall k h) :
    1 - Real.exp x ≤ straightPrice k h c d x t := by
  have hℓ : d - c * t ≤ expiryWall k h := (sub_le_self d (mul_nonneg hc ht)).trans hd
  have hcoord : d - c * t + (x + c * t - d) = x := by ring
  have hH := tail_excess_nonneg hk hkh (profile_data hk.le)
    (profile_data (hk.trans hkh).le) hc hℓ (show
      d - c * t + (x + c * t - d) ≤ expiryWall k h by rwa [hcoord])
  dsimp [excess] at hH
  rw [hcoord] at hH
  dsimp [straightPrice, price]
  linarith

variable {k h c d : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

theorem straightDifference_boundary_nonpos (hp : TailSolution k h p b)
    (hc : 0 ≤ c) (hd : d ≤ expiryWall k h) {t : ℝ} (ht : 0 ≤ t) :
    straightDifference p k h c d (b t) t ≤ 0 := by
  have hb := hp.wall_bound t ht
  have hpfit : p (b t) t = 1 - Real.exp (b t) := by
    rcases eq_or_lt_of_le ht with he | he
    · rw [← he, hp.initial, putPayoff_of_nonpos]
      exact (hp.wall_bound 0 le_rfl).trans (wall_neg hp.rate_pos hp.dividend_gt_rate).le
    · exact hp.exercise (b t) t he le_rfl
  have hbound := straightPrice_dominates hp.rate_pos hp.dividend_gt_rate hc hd ht hb
  apply div_nonpos_of_nonpos_of_nonneg _ ((profile_data hp.rate_pos.le).pos _).le
  change p (b t) t - straightPrice k h c d (b t) t ≤ 0
  exact sub_nonpos.mpr (hpfit.trans_le hbound)

/-- All nonnegative upper levels are preserved if they bound an entire time
slice. This is the no-positive-data branch of Step 4, including `a=0`. -/
theorem straightDifference_le_of_initial_le (hp : TailSolution k h p b)
    (hc : 0 < c) (hd : d ≤ expiryWall k h) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hinit : ∀ x, b a ≤ x → straightDifference p k h c d x a ≤ ε)
    {x T : ℝ} (haT : a ≤ T) (hx : b T ≤ x) :
    straightDifference p k h c d x T ≤ ε := by
  obtain ⟨X, hX, htail⟩ := straightDifference_right_negative hp hc
    (hd.trans (wall_neg hp.rate_pos hp.dividend_gt_rate).le)
  let R := max X x
  let v := straightDifference p k h c d
  let f := profile (k - h - 1 - c) k
  let g := profile (k - h - 1 + 2 - c) h
  have hf : ProfileData (k - h - 1 - c) k f := profile_data hp.rate_pos.le
  have hg : ProfileData (k - h - 1 + 2 - c) h g := profile_data hp.dividend_nonneg
  have hRpos : 0 < R := hX.trans_le (le_max_left _ _)
  have hb : ContinuousOn b (Icc a T) := hp.boundary_continuous.mono (fun _ ht => ha.trans ht.1)
  have hR : ∀ t ∈ Icc a T, b t ≤ R := by
    intro t ht
    have ht0 : 0 ≤ t := ha.trans ht.1
    exact ((hp.wall_bound t ht0).trans (wall_neg hp.rate_pos hp.dividend_gt_rate).le).trans
      hRpos.le
  have hv : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2 - ε) (movingStrip b R a T) :=
    ((normalizedDifference_continuousOn (d := d) hp hf hg).mono
      (show movingStrip b R a T ⊆ {z | 0 ≤ z.2} from fun _ ht => ha.trans ht.1)).sub continuousOn_const
  have hdt (y t : ℝ) (hat : a < t) (_ : t ≤ T) (hby : b t < y) (_ : y < R) :
      DifferentiableAt ℝ (fun s => v y s - ε) t := by
    have hs : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => v z.1 z.2) (y,t) :=
      (normalizedDifference_contDiffAt hp hf hg (ha.trans_lt hat) hby).of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact ((hs.comp t (show ContDiffAt ℝ 2 (fun s : ℝ => (y,s)) t by fun_prop)).differentiableAt
      (by norm_num)).sub_const ε
  have hresult := parabolic_maximum (u := fun y t => v y t - ε)
    (D := fun y t => k - h - 1 + 2 * deriv f (y + c * t - d) / f (y + c * t - d))
    hb hR hv hdt
    (fun y t hat _ hby _ => (normalizedDifference_shifted_equation (ε := ε)
      hp hf hg (ha.trans_lt hat) hby).le)
    (fun y hby _ => sub_nonpos.mpr (hinit y hby))
    (fun t hat _ => sub_nonpos.mpr
      ((straightDifference_boundary_nonpos hp hc.le hd (ha.trans hat)).trans hε))
    (fun t hat _ => sub_nonpos.mpr
      ((htail R (le_max_left _ _) t (ha.trans hat)).le.trans hε))
    (x,T) ⟨haT, le_rfl, hx, le_max_right _ _⟩
  exact sub_nonpos.mp hresult

/-- The positive point required in Step 5 exists at every earlier time slice
if a positive continuation value exists later. No zero-count premise is used. -/
theorem straightDifference_positive_at_earlier_time (hp : TailSolution k h p b)
    (hc : 0 < c) (hd : d ≤ expiryWall k h) {a T x : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (hx : b T ≤ x) (hpos : 0 < straightDifference p k h c d x T) :
    ∃ y, b a < y ∧ 0 < straightDifference p k h c d y a := by
  by_contra hn
  push Not at hn
  have hinit (y : ℝ) (hy : b a ≤ y) : straightDifference p k h c d y a ≤ 0 := by
    rcases eq_or_lt_of_le hy with he | he
    · rw [← he]
      exact straightDifference_boundary_nonpos hp hc.le hd ha
    · exact hn y he
  have := straightDifference_le_of_initial_le hp hc hd ha le_rfl hinit haT hx
  linarith

end AmericanPutConvexity.Geometry
