import AmericanPutConvexity.Price.Gradient
import Mathlib.Analysis.Calculus.Taylor

/-! # Uniqueness of the spatial Taylor data for a local heat solution -/

namespace AmericanPutConvexity.Price
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section

variable {u : Plane} {U : Set (ℝ × ℝ)} {x t y R M δ : ℝ}

private theorem cyl_add {r d s e : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ cyl x t r d) : cyl p.1 p.2 s e ⊆ cyl x t (r+s) (d+e) := by
  rintro ⟨v,w⟩ ⟨⟨hv,hv'⟩,hw,hw'⟩
  obtain ⟨⟨hl,hr⟩,ha,hb⟩ := hp
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem Caloric.iter_bound (hc : Caloric u U) (hd : 0 < δ) (hm : 0 < M) (n : ℕ)
    (hU : cyl x t (n*δ) (n*δ^2) ⊆ U)
    (hM : ∀ z ∈ cyl x t (n*δ) (n*δ^2), |u z| ≤ M) :
    |X^[n] u (x,t)| ≤ M * (3/δ)^n := by
  induction n generalizing u M with
  | zero =>
    simpa using hM (x,t) (by simp [cyl])
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hbox {z : ℝ × ℝ} (hz : z ∈ cyl x t (n*δ) (n*δ^2)) :
        cyl z.1 z.2 δ (δ^2) ⊆ cyl x t ((↑(n+1:ℕ):ℝ)*δ) ((↑(n+1:ℕ):ℝ)*δ^2) := by
      rw [Nat.cast_add_one,add_mul,add_mul,one_mul,one_mul]
      exact cyl_add hz
    have hsmall : cyl x t (n*δ) (n*δ^2) ⊆ U :=
      fun z hz => hU (hbox hz ⟨⟨sub_le_self _ hd.le,le_add_of_nonneg_right hd.le⟩,
        sub_le_self _ (sq_nonneg _),le_rfl⟩)
    have hdx (z : ℝ × ℝ) (hz : z ∈ cyl x t (n*δ) (n*δ^2)) : |X u z| ≤ 3*M/δ :=
      hc.gradient hd hm ((hbox hz).trans hU) (fun p hp => hM p (hbox hz hp))
    apply le_trans (ih hc.next (by positivity) hsmall hdx)
    rw [pow_succ]
    exact le_of_eq (by ring)

private theorem small_cyl (hr : 0 < R) (hr' : R ≤ 1) (hy : y ∈ Icc (x-R) (x+R))
    (n : ℕ) (hn : 0 < (n:ℝ)) :
    cyl y t (n*(R/n)) (n*(R/n)^2) ⊆ cyl x t (2*R) R := by
  have he := mul_div_cancel₀ R hn.ne'
  have hle : R/(n:ℝ) ≤ 1 := (div_le_one hn).mpr
    (hr'.trans (by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)))
  have hd : (n:ℝ)*(R/n)^2 ≤ R := by
    rw [sq,← mul_assoc,he]
    exact mul_le_of_le_one_right hr.le hle
  rw [he]
  rintro z ⟨⟨hz,hz'⟩,hs,hs'⟩
  exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,by linarith,hs'⟩

private theorem Caloric.remainder_bound (hc : Caloric u U) (hr : 0 < R) (hr' : R ≤ 1)
    (hm : 0 < M) (hU : cyl x t (2*R) R ⊆ U) (hM : ∀ z ∈ cyl x t (2*R) R, |u z| ≤ M)
    (hy : y ∈ Icc (x-R) (x+R)) (n : ℕ) (hn : 0 < (n:ℝ)) (d : ℝ) :
    |iteratedDeriv n (fun y => u (y,t)) y * d^n / (n.factorial:ℝ)| ≤
      M * (3 * Real.exp 1 * |d| / R)^n := by
  have hz : (y,t) ∈ U := hU ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,
    sub_le_self _ hr.le,le_rfl⟩
  have hh := small_cyl (t := t) hr hr' hy n hn
  have h := hc.iter_bound (by positivity : 0 < R/n) hm n (hh.trans hU)
    (fun p hp => hM p (hh hp))
  rw [hc.jet n hz,abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ))]
  have hp := Real.pow_div_factorial_le_exp (n:ℝ) hn.le n
  rw [← mul_one (n:ℝ)] at hp
  rw [Real.exp_nat_mul, mul_one] at hp
  calc
    _ ≤ M * (3/(R/n))^n * |d|^n / n.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = M * (3*|d|/R)^n * ((n:ℝ)^n/n.factorial) := by
      rw [div_div_eq_mul_div]
      simp only [div_pow,mul_pow]
      ring
    _ ≤ M * (3*|d|/R)^n * (Real.exp 1)^n := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [mul_assoc,← mul_pow]; congr 2; ring

def Flat (f : ℝ → ℝ) (x : ℝ) : Prop := ∀ n, iteratedDeriv n f x = 0

theorem Flat.zero {f : ℝ → ℝ} (h : Flat f x) : f x = 0 := h 0

theorem flat_of_zero {f : ℝ → ℝ} (he : ∀ᶠ y in 𝓝 x, f y = 0) : Flat f x := by
  intro n
  rw [(show f =ᶠ[𝓝 x] (fun _ => 0) from he).iteratedDeriv_eq]
  simp

private theorem Flat.taylor {f : ℝ → ℝ} (h : Flat f x) (hy : x ≠ y)
    (hc : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    taylorWithinEval f n (uIcc x y) x y = 0 := by
  have hun : UniqueDiffOn ℝ (uIcc x y) := uniqueDiffOn_Icc (min_lt_max.mpr hy)
  have hd (i : ℕ) : iteratedDerivWithin i f (uIcc x y) x = 0 :=
    (iteratedDerivWithin_eq_iteratedDeriv hun
      (hc.of_le (WithTop.coe_le_coe.mpr le_top)) left_mem_uIcc).trans (h i)
  induction n with
  | zero => rw [taylor_within_zero_eval,h.zero]
  | succ n ih => rw [taylorWithinEval_succ f n,ih,hd]; simp


theorem Caloric.spatial (hc : Caloric u U) (hz : (x,t) ∈ U) :
    ContDiffAt ℝ ∞ (fun y => u (y,t)) x :=
  (hc.smooth _ hz).comp x (show ContDiffAt ℝ ∞ (fun y => (y,t)) x by fun_prop)

private theorem Caloric.zero_of_flat (hc : Caloric u U) (hz : (x,t) ∈ U)
    (hf : Flat (fun y => u (y,t)) x) : ∀ᶠ y in 𝓝 x, u (y,t) = 0 := by
  let M := |u (x,t)| + 1
  have hm : 0 < M := by unfold M; positivity
  have hb := (hc.smooth _ hz).continuousAt.abs.eventually
    (gt_mem_nhds (show |u (x,t)| < M from lt_add_one _))
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hc.isOpen.eventually_mem hz).and hb)
  let R := min 1 (δ/2)
  have hr : 0 < R := lt_min zero_lt_one (half_pos hδ)
  have hr' : R ≤ 1 := min_le_left _ _
  have hr'' : R ≤ δ/2 := min_le_right _ _
  have hh : cyl x t (2*R) R ⊆ closedBall (x,t) δ := by
    rintro ⟨y,s⟩ ⟨⟨hy,hy'⟩,hs,hs'⟩
    simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le]
    dsimp at *
    constructor <;> constructor <;> linarith
  have hu : cyl x t (2*R) R ⊆ U := fun _ h => (hd (hh h)).1
  have hM : ∀ z ∈ cyl x t (2*R) R, |u z| ≤ M := fun _ h => le_of_lt (hd (hh h)).2
  have hI : ∀ y ∈ Icc (x-R) (x+R), (y,t) ∈ U :=
    fun y h => hu ⟨⟨by linarith [h.1],by linarith [h.2]⟩,sub_le_self _ hr.le,le_rfl⟩
  have ht : ContinuousAt (fun y => 3 * Real.exp 1 * |y-x| / R) x := by fun_prop
  filter_upwards [Icc_mem_nhds (sub_lt_self x hr) (lt_add_of_pos_right x hr),
    ht.eventually (gt_mem_nhds (show 3 * Real.exp 1 * |x-x| / R < 1 by simp))]
    with y hy hq
  by_cases he : x = y
  · exact he ▸ hf.zero
  let q := 3 * Real.exp 1 * |y-x| / R
  have hq' : q < 1 := hq
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hi : uIcc x y ⊆ Icc (x-R) (x+R) :=
    uIcc_subset_Icc ⟨sub_le_self _ hr.le,le_add_of_nonneg_right hr.le⟩ hy
  by_contra hn
  obtain ⟨n,hpow⟩ := exists_pow_lt_of_lt_one (div_pos (abs_pos.mpr hn) hm) hq'
  have hsmall : M * q^(n+1) < |u (y,t)| := by
    rw [mul_comm]
    exact (lt_div_iff₀ hm).mp ((pow_le_pow_of_le_one hq₀ hq'.le (Nat.le_succ n)).trans_lt hpow)
  have hcont : ContDiffOn ℝ (↑n+1) (fun y => u (y,t)) (uIcc x y) :=
    fun w hw => ((hc.spatial (hI w (hi hw))).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  obtain ⟨w,hw,hw'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv he hcont
  rw [hf.taylor he (hc.spatial hz) n,sub_zero] at hw'
  apply hsmall.not_ge
  rw [hw']
  exact hc.remainder_bound hr hr' hm hu hM (hi (uIoo_subset_uIcc_self hw))
    (n+1) (by positivity) _

/-- At a fixed interior time, vanishing on an open subinterval propagates
through the whole connected spatial section. -/
theorem Caloric.unique {I : Set ℝ} (hc : Caloric u U) (ho : IsOpen I)
    (hi : IsPreconnected I) (hU : ∀ z ∈ I, (z,t) ∈ U) (hx : x ∈ I)
    (he : ∀ᶠ y in 𝓝 x, u (y,t) = 0) : ∀ z ∈ I, u (z,t) = 0 := by
  let f (y : ℝ) := u (y,t)
  let A := {z ∈ I | Flat f z}
  let B := {z ∈ I | ¬ Flat f z}
  have ha : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,hf⟩
    have hw := hc.zero_of_flat (hU _ hz) hf
    filter_upwards [ho.eventually_mem hz,eventually_eventually_nhds.mpr hw] with w hi he'
    exact ⟨hi,flat_of_zero he'⟩
  have hb : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,hf⟩
    obtain ⟨n,hn⟩ := not_forall.mp hf
    rw [hc.jet n (hU _ hz)] at hn
    have hw := ((hc.iter n).spatial (hU _ hz)).continuousAt.eventually (eventually_ne_nhds hn)
    filter_upwards [ho.eventually_mem hz,hw] with w hi he'
    exact ⟨hi,fun h => he' ((hc.jet n (hU _ hi)).symm.trans (h n))⟩
  have hh : I ⊆ A ∪ B := fun z hz => (em (Flat f z)).imp (And.intro hz) (And.intro hz)
  intro z hz
  suffices Flat f z from this.zero
  by_contra hn
  obtain ⟨_,_,⟨_,h⟩,_,h'⟩ := hi A B ha hb hh ⟨x,hx,hx,flat_of_zero he⟩ ⟨z,hz,hz,hn⟩
  exact h' h

end
end AmericanPutConvexity.Price
