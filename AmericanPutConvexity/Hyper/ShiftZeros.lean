import AmericanPutConvexity.Hyper.ShiftCore
import AmericanPutConvexity.Hyper.ShiftSchwarz

/-! # Uniqueness of bounded half-plane extensions on a thick grid -/

namespace AmericanPutConvexity.Hyper.Shift
open Filter Set
noncomputable section

private theorem loss_factor {T x y : ℝ} (hx : T < x) (hy : 0 < y)
    (hxy : x < y) (hden : x - 2*T ≤ y) :
    Real.exp ((x-T)*y⁻¹) * |(x-y)/(x+y-2*T)| ≤ 1 := by
  have hpos : 0 < x+y-2*T := by linarith
  have hsum : |(x-y)/(x+y-2*T)| ≤ Real.exp (-((x-T)*y⁻¹)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le), ← neg_div,
      ← div_eq_mul_inv, ← neg_div, div_add_one hy.ne', div_le_div_iff₀ hpos hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hden)]
  apply (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem finite_cost {T x M : ℝ} (hx : T < x) (hM : 0 < M)
    {u : ℕ → ℝ} (hinj : Function.Injective u)
    (hu : ∀ n, 0 < u n ∧ x < u n ∧ x - 2*T ≤ u n)
    (s : Finset ℕ) {G : ℂ → ℂ} (ha : AnalyticOnNhd ℂ G {z | T < z.re})
    (hb : ∀ z : ℂ, T < z.re → ‖G z‖ ≤ M) (hz : ∀ n ∈ s, G (u n) = 0) :
    Real.exp ((x-T) * ∑ n ∈ s, (u n)⁻¹) * ‖G x‖ ≤ M := by
  induction s using Finset.induction_on generalizing G with
  | empty =>
    simpa using hb x (by simpa using hx)
  | @insert n s hn ih =>
    obtain ⟨hy,hxy,hden⟩ := hu n
    obtain ⟨H,hH,hB,hEq⟩ := schwarz_half ha hM hb (hx.trans hxy)
      (hz n (Finset.mem_insert_self _ _))
    have hZ : ∀ m ∈ s, H (u m) = 0 := by
      intro m hm
      have hne : u m ≠ u n := fun h => hn (hinj h ▸ hm)
      have hpos := hx.trans (hu m).2.1
      have hnon : 0 < u m + u n - 2*T := by linarith
      have h := hz m (Finset.mem_insert_of_mem hm)
      rw [hEq (u m) hpos] at h
      exact (mul_eq_zero.mp h).resolve_left
        (Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hne) hnon.ne'))
    rw [Finset.sum_insert hn, mul_add, Real.exp_add, hEq x hx, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_mul_mul_comm]
    exact (mul_le_of_le_one_left (by positivity) (loss_factor hx hy hxy hden)).trans
      (ih hH hB hZ)

/-- Every zero with sufficiently large real part costs at least a constant
    times its reciprocal in the logarithmic bound at a fixed earlier point.
    Hence vanishing on a thick grid forces vanishing on a whole tail. -/
theorem Hardy.zeros {T : ℝ} {f : ℝ → ℂ} (hf : Hardy T f) {t : ℕ → ℝ} (hg : Grid t)
    (hz : ∀ᶠ n in atTop, f (t n) = 0) : ∀ᶠ x in atTop, f x = 0 := by
  obtain ⟨G,ha,⟨C,hC⟩,he⟩ := hf
  let M := max C 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hb : ∀ z : ℂ, T < z.re → ‖G z‖ ≤ M :=
    fun z h => (hC z h).trans (le_max_left _ _)
  filter_upwards [he, eventually_gt_atTop T] with x hex hx
  rw [hex]
  by_contra hne
  have htail : ∀ᶠ n in atTop, (0 < t n ∧ x < t n ∧ x - 2*T ≤ t n) ∧ G (t n) = 0 := by
    filter_upwards [hg.far.eventually (eventually_gt_atTop 0),
      hg.far.eventually (eventually_gt_atTop x), hg.far.eventually (eventually_ge_atTop (x-2*T)),
      hg.far.eventually he, hz] with n h₁ h₂ h₃ h₄ h₅
    exact ⟨⟨h₁,h₂,h₃⟩, h₄.symm.trans h₅⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp htail
  let u := fun n => t (n+N)
  have hinj : Function.Injective u := fun _ _ h => Nat.add_right_cancel (hg.inj h)
  have hu : ∀ n, 0 < u n ∧ x < u n ∧ x - 2*T ≤ u n :=
    fun n => (hN (n+N) (Nat.le_add_left _ _)).1
  have hz' : ∀ n, G (u n) = 0 := fun n => (hN (n+N) (Nat.le_add_left _ _)).2
  apply hg.thick
  apply (summable_nat_add_iff N).mp
  change Summable (fun n => (u n)⁻¹)
  have hn := norm_pos_iff.mpr hne
  apply summable_of_sum_le (c := M / ‖G x‖ / (x-T)) (fun n => inv_nonneg.mpr (hu n).1.le)
  intro s
  rw [le_div_iff₀ (sub_pos.mpr hx), mul_comm, le_div_iff₀ hn]
  have h := finite_cost hx hM hinj hu s ha hb (fun n _ => hz' n)
  exact (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) hn.le).trans h

end
end AmericanPutConvexity.Hyper.Shift
