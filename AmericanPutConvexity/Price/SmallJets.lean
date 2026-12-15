import AmericanPutConvexity.Price.Coincidences

/-! # Closure under finite arithmetic, composition and differentiation -/

namespace AmericanPutConvexity.Price
open Filter Set
open scoped Topology ContDiff
noncomputable section

variable {f g : ℝ → ℝ} {x : ℝ} {E : IntermediateField ℚ ℂ} {n : ℕ}

theorem smooth_deriv (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x :=
  hf.derivWithin (by simp)

theorem smooth_near (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [(contDiffAt_infty.mp hf 1).eventually (by simp)] with _ h
  exact h.differentiableAt (by simp)

theorem InField.down (hf : InField E x (n+1) f) : InField E x n f :=
  fun i hi => hf i (by omega)

theorem InField.next (hf : InField E x (n+1) f) : InField E x n (deriv f) := by
  intro i hi
  rw [← iteratedDeriv_succ']
  exact hf _ (by omega)

theorem InField.comp (hf : InField E (g x) n f) (hg : InField E x n g)
    (ha : ContDiffAt ℝ ∞ f (g x)) (hb : ContDiffAt ℝ ∞ g x) :
    InField E x n (fun u => f (g u)) := by
  induction n generalizing f with
  | zero =>
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hf 0 le_rfl
  | succ n ih =>
    have hd : (fun u => deriv f (g u) * deriv g u) =ᶠ[𝓝 x] deriv (fun u => f (g u)) := by
      filter_upwards [hb.continuousAt.eventually (smooth_near ha),smooth_near hb] with y h₁ h₂
      exact (h₁.hasDerivAt.comp y h₂.hasDerivAt).deriv.symm
    have hs := ((ih hf.next hg.down (smooth_deriv ha)).mul_smooth hg.next
      ((smooth_deriv ha).comp _ hb) (smooth_deriv hb)).congr hd
    intro i hi
    cases i with
    | zero => exact hf 0 (Nat.zero_le _)
    | succ i =>
      rw [iteratedDeriv_succ']
      exact hs i (by omega)

theorem SmallAt.common {y : ℝ} (hf : SmallAt f x) (hg : SmallAt g y) :
    ∃ E : IntermediateField ℚ ℂ, E.FG ∧ (∀ n, InField E x n f) ∧ ∀ n, InField E y n g := by
  obtain ⟨K,hK,hf'⟩ := hf.2
  obtain ⟨L,hL,hg'⟩ := hg.2
  exact ⟨K ⊔ L,IntermediateField.fg_sup hK hL,
    fun _ i _ => (show K ≤ K ⊔ L from le_sup_left) (hf' i),
    fun _ i _ => (show L ≤ K ⊔ L from le_sup_right) (hg' i)⟩

theorem SmallAt.congr (hf : SmallAt f x) (he : f =ᶠ[𝓝 x] g) : SmallAt g x := by
  obtain ⟨ha,E,hE,h⟩ := hf
  refine ⟨ha.congr_of_eventuallyEq he.symm,E,hE,?_⟩
  intro i
  rw [← he.iteratedDeriv_eq]
  exact h i

theorem SmallAt.const (c x : ℝ) : SmallAt (fun _ => c) x := by
  let S : Finset ℂ := {(c:ℂ)}
  let E := IntermediateField.adjoin ℚ (S:Set ℂ)
  have hc : (c:ℂ) ∈ E := IntermediateField.subset_adjoin ℚ _ (by simp [S])
  exact ⟨contDiffAt_const,E,⟨S,rfl⟩,fun j => InField.const hc j le_rfl⟩

theorem SmallAt.var (x : ℝ) : SmallAt id x := by
  let S : Finset ℂ := {(x:ℂ)}
  let E := IntermediateField.adjoin ℚ (S:Set ℂ)
  refine ⟨contDiffAt_id,E,⟨S,rfl⟩,?_⟩
  intro i
  cases i with
  | zero => exact IntermediateField.subset_adjoin ℚ _ (show (x:ℂ) ∈ (S:Set ℂ) by simp [S])
  | succ i =>
    rw [iteratedDeriv_succ',deriv_id']
    exact InField.const (K := E) (k := 1) (by simp) i le_rfl

theorem SmallAt.add (hf : SmallAt f x) (hg : SmallAt g x) : SmallAt (fun t => f t + g t) x := by
  obtain ⟨E,hE,h,k⟩ := hf.common hg
  exact ⟨hf.1.add hg.1,E,hE,fun i => (h i).add_smooth (k i) hf.1 hg.1 i le_rfl⟩

theorem SmallAt.sub (hf : SmallAt f x) (hg : SmallAt g x) : SmallAt (fun t => f t - g t) x := by
  obtain ⟨E,hE,h,k⟩ := hf.common hg
  exact ⟨hf.1.sub hg.1,E,hE,fun i => (h i).sub_smooth (k i) hf.1 hg.1 i le_rfl⟩

theorem SmallAt.mul (hf : SmallAt f x) (hg : SmallAt g x) : SmallAt (fun t => f t * g t) x := by
  obtain ⟨E,hE,h,k⟩ := hf.common hg
  exact ⟨hf.1.mul hg.1,E,hE,fun i => (h i).mul_smooth (k i) hf.1 hg.1 i le_rfl⟩

theorem SmallAt.div (hf : SmallAt f x) (hg : SmallAt g x) (hn : g x ≠ 0) :
    SmallAt (fun t => f t / g t) x := by
  obtain ⟨E,hE,h,k⟩ := hf.common hg
  have ha : ContDiffAt ℝ ∞ (fun t => f t / g t) x := hf.1.div hg.1 hn
  have he : f =ᶠ[𝓝 x] (fun t => f t / g t * g t) :=
    (hg.1.continuousAt.eventually_ne hn).mono fun _ h => (div_mul_cancel₀ _ h).symm
  exact ⟨ha,E,hE,fun i => ((h i).congr he).of_mul_smooth (k i) ha hg.1 hn i le_rfl⟩

theorem SmallAt.comp (hf : SmallAt f (g x)) (hg : SmallAt g x) :
    SmallAt (fun t => f (g t)) x := by
  obtain ⟨E,hE,h,k⟩ := hf.common hg
  exact ⟨hf.1.comp x hg.1,E,hE,fun i => (h i).comp (k i) hf.1 hg.1 i le_rfl⟩

theorem SmallAt.diff (hf : SmallAt f x) : SmallAt (deriv f) x := by
  obtain ⟨ha,E,hE,h⟩ := hf
  exact ⟨smooth_deriv ha,E,hE,fun i => by rw [← iteratedDeriv_succ'];exact h _⟩

end
end AmericanPutConvexity.Price
