import AmericanPutConvexity.Hyper.JetTransfer
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Recovering common jump limits from analytic germs

At the nth threshold write the displacement as z = w² to remove the
half-integer powers. We take as input a jump germ on products of jets,
together with the time multiplication rule from the rate transform.
We prove that differentiation lowers the leading exponent in w by
two steps, compute its multiplier and prove that it cannot vanish for
large n. This gives the input to the ordinary-to-Euler jet transfer.
-/

namespace AmericanPutConvexity.Hyper

open Filter MvPolynomial
open scoped Topology
noncomputable section

variable {m n d : ℕ} {f : ℝ → ℂ} {a : PowerSeries ℂ} {r : ℂ}

/-- The exponent of w after differentiating the base jump l times
in the rate coordinate z = w². Used where the integer difference
is nonnegative. -/
def cutExponent (n l : ℕ) : ℕ := 3*n - 2 - 2*l

/-- Recursively multiply the leading term by the successive falling
factors (3n/2 - 1 - l). -/
def cutAmplitude (n : ℕ) (A : ℂ) : ℕ → ℂ
  | 0 => A
  | l+1 => (cutExponent n l : ℂ) / 2 * cutAmplitude n A l

theorem cutAmplitude_ne {A : ℂ} (hA : A ≠ 0) (h : 2*d+2 ≤ 3*n) :
    cutAmplitude n A d ≠ 0 := by
  induction d with
  | zero => exact hA
  | succ l ih =>
    rw [cutAmplitude]
    have hp : cutExponent n l ≠ 0 := by unfold cutExponent; omega
    exact mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hp) (by norm_num)) (ih (by omega))

/-- One unnormalized jump at rate n times the first threshold.
J is represented on functions modulo changes on a bounded time interval.
The identities are only required as germs, so distinct monomials can
have different radii. No regularity is required of J on unrelated functions.
A is the shared amplitude, D^n / Γ(3n/2) in the put application. -/
structure CutGermAt (m : ℕ) (f : ℝ → ℂ) (a : PowerSeries ℂ) (r : ℂ) (n : ℕ) where
  J : ℂ → ((ℝ → ℂ) →ₗ[ℂ] ℂ)
  A : ℂ
  amp_ne : A ≠ 0
  tail_zero : ∀ g : ℝ → ℂ, (∀ᶠ t in atTop, g t = 0) → ∀ w, J w g = 0
  base : ∀ u : Fin m →₀ ℕ, ∃ H : ℂ → ℂ,
    AnalyticAt ℂ H 0 ∧
    H 0 = A * PowerSeries.coeff n
      (aeval (fun i : Fin m => (r ^ i.val) • eulerJet a i) (monomial u (1 : ℂ))) ∧
    (fun w => J w (jetTerm 0 f (monomial u 1))) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun w => w ^ cutExponent n 0 * H w)
  time_deriv : ∀ (l : ℕ) (u : Fin m →₀ ℕ), ∀ᶠ w in 𝓝[≠] (0 : ℂ),
    HasDerivAt (fun z => J z (jetTerm l f (monomial u 1)))
      (2 * w * J w (jetTerm (l+1) f (monomial u 1))) w

/-- The analytic hypothesis concerns the leading jumps before
multiplication by time. In particular it is independent of d. -/
def CutGermData (m : ℕ) (f : ℝ → ℂ) (a : PowerSeries ℂ) (r : ℂ) : Prop :=
  ∀ᶠ n in atTop, Nonempty (CutGermAt m f a r n)

private theorem lower_germ {F G H : ℂ → ℂ} {b : ℕ}
    (hH : AnalyticAt ℂ H 0)
    (hf : F =ᶠ[𝓝[≠] (0 : ℂ)] (fun w => w ^ (b+2) * H w))
    (hg : ∀ᶠ w in 𝓝[≠] (0 : ℂ), HasDerivAt F (2 * w * G w) w) :
    ∃ H' : ℂ → ℂ, AnalyticAt ℂ H' 0 ∧
      H' 0 = ((↑(b+2 : ℕ) : ℂ) / 2) * H 0 ∧
      G =ᶠ[𝓝[≠] (0 : ℂ)] (fun w => w ^ b * H' w) := by
  let H' : ℂ → ℂ := fun w => ((↑(b+2 : ℕ) : ℂ) / 2) * H w + w / 2 * deriv H w
  refine ⟨H', ?_, ?_, ?_⟩
  · have hid : AnalyticAt ℂ (fun w : ℂ => w) 0 := analyticAt_id
    exact (analyticAt_const.mul hH).add
      ((hid.div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)).mul hH.deriv)
  · simp [H']
  · have hn : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hf.nhdsNE_deriv, hg, hH.eventually_analyticAt.filter_mono
      nhdsWithin_le_nhds, hn] with w hw hd ha hne
    have hp := ((hasDerivAt_pow (b+2) w).mul ha.differentiableAt.hasDerivAt).deriv
    have h := hd.deriv.symm.trans (hw.trans hp)
    apply mul_left_cancel₀ (show (2 : ℂ) * w ≠ 0 from mul_ne_zero (by norm_num) hne)
    rw [h]
    dsimp [H']
    rw [pow_succ, pow_succ, pow_succ]
    ring

theorem CutGermAt.expansion (c : CutGermAt m f a r n) (l : ℕ) (hl : 2*l+2 ≤ 3*n)
    (u : Fin m →₀ ℕ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
    H 0 = cutAmplitude n c.A l * PowerSeries.coeff n
      (aeval (fun i : Fin m => (r ^ i.val) • eulerJet a i) (monomial u (1 : ℂ))) ∧
    (fun w => c.J w (jetTerm l f (monomial u 1))) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun w => w ^ cutExponent n l * H w) := by
  induction l with
  | zero => exact c.base u
  | succ l ih =>
    obtain ⟨H, hH, h0, he⟩ := ih (by omega)
    have heq : cutExponent n l = cutExponent n (l+1) + 2 := by
      unfold cutExponent
      omega
    rw [heq] at he
    obtain ⟨K, hK, hk0, hke⟩ := lower_germ hH he (c.time_deriv l u)
    refine ⟨K, hK, ?_, hke⟩
    rw [hk0, h0, cutAmplitude, heq, mul_assoc]

/-- A common displacement sequence w→0 for all monomials. -/
private def rootRadius (k : ℕ) : ℂ := 1 / ((k : ℂ) + 1)

private theorem rootRadius_ne (k : ℕ) : rootRadius k ≠ 0 :=
  div_ne_zero one_ne_zero (Nat.cast_add_one_ne_zero k)

private theorem rootRadius_lim : Tendsto rootRadius atTop (𝓝 (0 : ℂ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Divide the jump along a sequence approaching the threshold by the
top-degree power of w. The remaining order for time degree l is d−l
in the rate displacement z. -/
def CutGermAt.normalize (c : CutGermAt m f a r n) (d : ℕ) (hd : 2*d+2 ≤ 3*n) :
    JumpAt m d f a r n where
  J k := (rootRadius k ^ cutExponent n d)⁻¹ • c.J (rootRadius k)
  z k := rootRadius k ^ 2
  z_ne k := pow_ne_zero _ (rootRadius_ne k)
  z_lim := by simpa using rootRadius_lim.pow 2
  amp := cutAmplitude n c.A
  top_ne := cutAmplitude_ne c.amp_ne hd
  tail_zero g hg k := by rw [LinearMap.smul_apply, c.tail_zero _ hg, smul_zero]
  monomial_lim l hl u := by
    obtain ⟨H, hH, h0, he⟩ := c.expansion l (by omega) u
    have ht : Tendsto rootRadius atTop (𝓝[≠] (0 : ℂ)) := by
      exact tendsto_nhdsWithin_iff.mpr ⟨rootRadius_lim, Eventually.of_forall rootRadius_ne⟩
    rw [← h0]
    apply (hH.continuousAt.tendsto.comp rootRadius_lim).congr'
    filter_upwards [ht.eventually he] with k hk
    dsimp only [Function.comp_apply]
    rw [LinearMap.smul_apply, smul_eq_mul, hk]
    have heq : cutExponent n l = cutExponent n d + 2*(d-l) := by
      unfold cutExponent
      omega
    rw [heq, pow_add, pow_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀
      (pow_ne_zero _ (rootRadius_ne k)), one_mul, mul_comm]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ (rootRadius_ne k)))).symm

theorem CutGermData.leading (h : CutGermData m f a r) (d : ℕ) :
    LeadingJumpData m d f a r := by
  filter_upwards [h, eventually_ge_atTop (2*d+2)] with n hn hd
  exact hn.elim (fun c => ⟨c.normalize d (by omega)⟩)

/-- Variant fixing the normalization across thresholds, e.g.
A n = D^n / Γ(3n/2). -/
def CutGermDataWith (m : ℕ) (f : ℝ → ℂ) (a : PowerSeries ℂ) (r : ℂ)
    (A : ℕ → ℂ) : Prop :=
  ∀ᶠ n in atTop, ∃ c : CutGermAt m f a r n, c.A = A n

theorem CutGermDataWith.toCutGermData {A : ℕ → ℂ} (h : CutGermDataWith m f a r A) :
    CutGermData m f a r :=
  h.mono fun _ hc => hc.elim fun c _ => ⟨c⟩

end
end AmericanPutConvexity.Hyper

