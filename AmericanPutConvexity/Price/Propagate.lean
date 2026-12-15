import AmericanPutConvexity.Price.Spot

/-! # Propagation of a linear equation from a single time slice

A solution and all its spatial derivatives solve the same pricing PDE.
If the solution vanishes at one positive time, analyticity in time and
the PDE force it to vanish at all times. The operator x + (t-s)(2∂ₓ+c)
preserves this class of solutions and acts as multiplication by x at s.
-/

namespace AmericanPutConvexity.Price.Transport
open Set Filter
open scoped Topology
noncomputable section

abbrev Jets := ℕ → ℂ
abbrev Family := ℝ → ℝ → Jets

structure Solution (k c : ℝ) (u : Family) : Prop where
  time : ∀ i x t, 0 < t → AnalyticAt ℝ (fun s => u x s i) t
  dx : ∀ i x t, 0 < t → HasDerivAt (fun y => u y t i) (u x t (i+1)) x
  dt : ∀ i x t, 0 < t → HasDerivAt (fun s => u x s i)
    (u x t (i+2) + c * u x t (i+1) - k * u x t i) t

variable {u : Family} {k c s : ℝ}

theorem Solution.translate (hu : Solution k c u) (j : ℕ) :
    Solution k c (fun x t i => u x t (j+i)) :=
  ⟨fun i => hu.time (j+i),fun i => hu.dx (j+i),fun i => hu.dt (j+i)⟩

theorem Solution.scale (hu : Solution k c u) (a : ℂ) :
    Solution k c (fun x t i => a * u x t i) := by
  refine ⟨fun i x t ht => analyticAt_const.fun_mul (hu.time i x t ht),
    fun i x t ht => (hu.dx i x t ht).const_mul a,?_⟩
  intro i x t ht
  convert (hu.dt i x t ht).const_mul a using 1 <;> try rfl
  ring

theorem Solution.sum {α : Type} {v : α → Family} (S : Finset α)
    (hv : ∀ i ∈ S, Solution k c (v i)) :
    Solution k c (fun x t j => ∑ i ∈ S, v i x t j) := by
  refine ⟨fun j x t ht => S.analyticAt_fun_sum fun i hi => (hv i hi).time j x t ht,
    fun j x t ht => HasDerivAt.fun_sum fun i hi => (hv i hi).dx j x t ht,?_⟩
  intro j x t ht
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact HasDerivAt.fun_sum fun i hi => (hv i hi).dt j x t ht

private theorem Solution.flat (hu : Solution k c u) (hs : 0 < s)
    (hz : ∀ x, u x s 0 = 0) (n i : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t => u x t i) s = 0 := by
  induction n generalizing i with
  | zero =>
    rw [iteratedDeriv_zero]
    induction i generalizing x with
    | zero => exact hz x
    | succ i ih =>
      rw [← (hu.dx i x s hs).deriv,show (fun y => u y s i) = (fun _ => 0) from funext ih]
      simp
  | succ n ih =>
    have he : deriv (fun t => u x t i) =ᶠ[𝓝 s]
        (fun t => u x t (i+2) + c * u x t (i+1) - k * u x t i) :=
      (eventually_gt_nhds hs).mono fun t ht => (hu.dt i x t ht).deriv
    have ha (j) := hu.time j x s hs
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq]
    rw [iteratedDeriv_fun_sub ((ha _).fun_add
      (analyticAt_const.fun_mul (ha _))).contDiffAt (analyticAt_const.fun_mul (ha _)).contDiffAt,
      iteratedDeriv_fun_add (ha _).contDiffAt (analyticAt_const.fun_mul (ha _)).contDiffAt,
      iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,ih,ih,ih]
    ring

theorem Solution.propagate (hu : Solution k c u) (hs : 0 < s)
    (hz : ∀ x, u x s 0 = 0) {t : ℝ} (ht : 0 < t) (x : ℝ) : u x t 0 = 0 := by
  have ha : AnalyticOnNhd ℝ (fun τ => u x τ 0) (Ioi 0) := hu.time 0 x
  apply ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
    (show s ∈ Ioi 0 from hs) _ (show t ∈ Ioi 0 from ht)
  have hh := hu.time 0 x s hs
  change ∀ᶠ τ in 𝓝 s, u x τ 0 = 0
  by_contra hn
  obtain ⟨m,f,hf,hf',he⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hh (n := m)).mp
    (hh.analyticOrderAt_eq_natCast.mpr ⟨f,hf,hf',he⟩)).2 (hu.flat hs hz m 0 x)

def raise (c x d : ℂ) (v : Jets) (i : ℕ) :=
  (x + c*d) * v i + (2*d) * v (i+1) + (i:ℂ) * v (i-1)

theorem Solution.raise (hu : Solution k c u) (s : ℝ) :
    Solution k c (fun x t => Transport.raise c x (t-s) (u x t)) := by
  constructor
  · intro i x t ht
    have hd : AnalyticAt ℝ (fun y : ℝ => (y:ℂ) - (s:ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).fun_sub analyticAt_const
    exact ((analyticAt_const.fun_add (analyticAt_const.fun_mul hd)).fun_mul
      (hu.time i x t ht) |>.fun_add ((analyticAt_const.fun_mul hd).fun_mul
        (hu.time (i+1) x t ht))).fun_add (analyticAt_const.fun_mul (hu.time (i-1) x t ht))
  · intro i x t ht
    have hx := (hasDerivAt_id' x).ofReal_comp.add_const ((c:ℂ)*(t-s))
    convert ((hx.mul (hu.dx i x t ht)).add
      ((hu.dx (i+1) x t ht).const_mul (2*((t:ℂ)-s)))).add
      ((hu.dx (i-1) x t ht).const_mul (i:ℂ)) using 1 <;> try rfl
    cases i <;> simp [Transport.raise] <;> ring
  · intro i x t ht
    have hd := (hasDerivAt_id' t).ofReal_comp.sub_const (s:ℂ)
    convert ((((hd.const_mul (c:ℂ)).const_add (x:ℂ)).mul (hu.dt i x t ht)).add
      ((hd.const_mul 2).mul (hu.dt (i+1) x t ht))).add
      ((hu.dt (i-1) x t ht).const_mul (i:ℂ)) using 1 <;> try rfl
    cases i <;> simp [Transport.raise] <;> ring

end
end AmericanPutConvexity.Price.Transport
