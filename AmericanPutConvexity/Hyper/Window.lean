import AmericanPutConvexity.Hyper.Transfer

/-! # Local Fourier tests for the differential-algebra transfer

For a fixed positive lattice index n use a test equal to one near nρ.
J n j k pairs the spectral distribution with the jth derivative of
the cutoff times the oscillation, after normalizing the leading mode.
Only the time-zero limits are needed. Integration by parts transports
the higher time powers. See research/geometry/representation/LOCAL_FOURIER.md.
-/

namespace AmericanPutConvexity.Hyper
open Filter PowerSeries
open scoped Topology
noncomputable section

/-- Analytic inputs on the rate measures. The relation R records that the
function has a density or measure with the given local Fourier coefficients.
J may be extended linearly from the span of the spectral germs modulo
functions vanishing on a tail. z is the reciprocal of the time multiplier. -/
structure FourierWindows (r : ℂ) where
  R : (ℝ → ℂ) → PowerSeries ℂ → Prop
  unit : R 1 1
  product : ∀ {f g a b}, R f a → R g b → R (f*g) (a*b)
  jets : ∀ {f a}, R f a → ∀ {m : ℕ} (i : Fin m),
    R (iteratedDeriv i.val f) ((r ^ i.val) • eulerJet a i)
  J : ℕ → ℕ → ℕ → ((ℝ → ℂ) →ₗ[ℂ] ℂ)
  z : ℕ → ℂ
  nz : ∀ k, z k ≠ 0
  small : Tendsto z atTop (𝓝 0)
  tail : ∀ n, 0 < n → ∀ g : ℝ → ℂ, (∀ᶠ t in atTop, g t = 0) → ∀ k, J n 0 k g = 0
  base : ∀ {f a}, R f a → ∀ n, 0 < n → ∀ j : ℕ,
    Tendsto (fun k => J n j k f) atTop (𝓝 (if j = 0 then coeff n a else 0))
  parts : ∀ {f a}, R f a → ∀ n, 0 < n → ∀ j k l : ℕ,
    z k * J n j k (fun t => (t : ℂ)^(l+1) * f t) =
      J n j k (fun t => (t : ℂ)^l * f t) -
      z k * J n (j+1) k (fun t => (t : ℂ)^l * f t)

namespace FourierWindows

variable {r : ℂ} (W : FourierWindows r) {a : PowerSeries ℂ} {f : ℝ → ℂ}
  {m n : ℕ}

theorem powers (h : W.R f a) (l : ℕ) : W.R (f^l) (a^l) := by
  induction l with
  | zero => simpa using W.unit
  | succ l ih => simpa only [pow_succ] using W.product ih h

theorem time_limit (h : W.R f a) (hn : 0 < n) (l j : ℕ) :
    Tendsto (fun k => W.z k ^ l * W.J n j k (fun t => (t : ℂ)^l * f t))
      atTop (𝓝 (if j = 0 then coeff n a else 0)) := by
  induction l generalizing j with
  | zero => simpa using W.base h n hn j
  | succ l ih =>
    have ht := (ih j).sub (W.small.mul (ih (j+1)))
    rw [zero_mul,sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [pow_succ, mul_assoc, W.parts h n hn j k l]
    ring

open MvPolynomial in
theorem monomial (h : W.R f a) (u : Fin m →₀ ℕ) :
    W.R (jetTerm 0 f (monomial u 1))
      (aeval (fun i : Fin m => (r ^ i.val) • eulerJet a i) (monomial u (1 : ℂ))) := by
  induction u using Finsupp.induction₂ with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    rw [show jetTerm 0 f (1 : MvPolynomial (Fin m) ℂ) = 1 by funext t; simp [jetTerm]]
    exact W.unit
  | add_single i b u _ hb ih =>
    clear hb
    induction b with
    | zero => simpa using ih
    | succ b ib =>
      rw [Finsupp.single_add, ← add_assoc]
      have he : MvPolynomial.monomial (u + Finsupp.single i b + Finsupp.single i 1) (1 : ℂ) =
          MvPolynomial.monomial (u + Finsupp.single i b) (1 : ℂ) * MvPolynomial.X i := by
        rw [MvPolynomial.X, monomial_mul, one_mul]
      rw [he, map_mul, aeval_X]
      have hmul (Q : MvPolynomial (Fin m) ℂ) :
          jetTerm 0 f (Q * MvPolynomial.X i) = jetTerm 0 f Q * iteratedDeriv i.val f := by
        funext t
        simp [jetTerm]
      rw [hmul]
      exact W.product ib (W.jets h i)

/-- No analytic germ of a continued jump is required for this route. -/
def jump (h : W.R f a) (hn : 0 < n) (m d : ℕ) : JumpAt m d f a r n where
  J k := W.z k ^ d • W.J n 0 k
  z := W.z
  z_ne := W.nz
  z_lim := W.small
  amp _ := 1
  top_ne := one_ne_zero
  tail_zero g hg k := by simp [W.tail n hn g hg k]
  monomial_lim l hl u := by
    have ht := W.time_limit (W.monomial h u) hn l 0
    simp only [if_true, one_mul] at ht ⊢
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    simp only [LinearMap.smul_apply, smul_eq_mul, jetTerm, pow_zero, one_mul]
    rw [eq_div_iff (pow_ne_zero _ (W.nz k))]
    conv_rhs => rw [← Nat.add_sub_of_le hl, pow_add]
    unfold jetTerm
    ring

theorem hyper (h : W.R f a) (he : EscapesFiniteFields a) (hr : r ≠ 0)
    (hf : AnalyticOnNhd ℝ f (Set.Ioi 0)) : LocallyHypertranscendental f := by
  intro m d Q hQ l b hl hb hz
  obtain ⟨e,P,heQ,hz'⟩ := ode_multiply hf hQ hl hb hz
  have hj : LeadingJumpData (m+1) e f a r := by
    filter_upwards [eventually_gt_atTop 0] with n hn using ⟨W.jump h hn (m+1) e⟩
  obtain ⟨R,hR,hrz⟩ := jet_transfer hj hr P heQ hz'
  obtain ⟨S,hS⟩ := finite_coeff_field R a hR hrz
  obtain ⟨j,hj⟩ := he S
  exact hj (hS j)

end FourierWindows
end
end AmericanPutConvexity.Hyper
