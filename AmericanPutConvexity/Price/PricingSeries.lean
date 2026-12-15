import AmericanPutConvexity.Price.Series

/-! # The Cauchy series solves the Black–Scholes equation -/

namespace AmericanPutConvexity.Price
open Filter
open scoped Topology
noncomputable section

variable {b : ℝ → ℝ} {t : ℝ} {B : ℂ → ℂ}

theorem Chart.hasSum (hb : Chart b t B) (k c : ℝ) (j : ℕ) (x : ℝ) :
    HasSum (fun n => term k c b j n x t) (branch k c b j x t) :=
  (hb.normal k c j x).summable.hasSum

theorem term_space (k c : ℝ) (b : ℝ → ℝ) (j n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => term k c b j n y t)
      (shift (fun l => term k c b (j+1) l x t) n) x := by
  unfold term
  cases n with
  | zero => simpa [shift] using hasDerivAt_const x (wall k c b j t)
  | succ n =>
    have hd := ((((hasDerivAt_id' x).sub_const (b t)).pow (n+1)).const_mul
      (wall k c b (j+(n+1)) t)).div_const ((n+1).factorial:ℝ)
    convert hd using 1 <;> try rfl
    simp only [shift,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,
      show j+1+n=j+(n+1) by omega]
    field_simp

theorem Chart.dx (hb : Chart b t B) (k c : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y => branch k c b j y t) (branch k c b (j+1) x t) x := by
  have hc : ContinuousAt (fun y => (y,t)) x := by fun_prop
  exact normal_deriv (F := fun n y => term k c b j n y t)
    (hb.hasSum k c j x).summable ((hb.normal k c (j+1) x).comp hc.tendsto).shifted
    (Eventually.of_forall fun y n => term_space k c b j n y t)
    (hasSum_shift (hb.hasSum k c (j+1) x))

theorem Chart.iter (hb : Chart b t B) (k c : ℝ) (j : ℕ) :
    iteratedDeriv j (fun y => branch k c b 0 y t) = fun y => branch k c b j y t := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iteratedDeriv_succ,ih]; exact funext fun x => (hb.dx k c j x).deriv

theorem term_time (hb : AnalyticAt ℝ b t) (k c : ℝ) (j n : ℕ) (x : ℝ) :
    HasDerivAt (term k c b j n x)
      (term k c b (j+2) n x t + (c + deriv b t) * term k c b (j+1) n x t -
        k * term k c b j n x t -
        deriv b t * shift (fun l => term k c b (j+1) l x t) n) t := by
  have hw := (wall_analytic hb k c (j+n)).differentiableAt.hasDerivAt
  have hd := (hw.mul ((hb.differentiableAt.hasDerivAt.const_sub x).pow n)).div_const
    (n.factorial:ℝ)
  convert hd using 1 <;> try rfl
  unfold term
  rw [show j+2+n=j+n+2 by omega, show j+1+n=j+n+1 by omega, wall]
  cases n with
  | zero => simp only [shift,Nat.cast_zero,pow_zero,Pi.one_apply]; ring
  | succ n =>
    simp only [shift,Pi.pow_apply,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,
      show j+1+n=j+(n+1) by omega]
    field_simp
    ring

theorem Chart.dt (hb : Chart b t B) (k c : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (branch k c b j x)
      (branch k c b (j+2) x t + c * branch k c b (j+1) x t -
        k * branch k c b j x t) t := by
  have hc : ContinuousAt (fun s => (x,s)) t := by fun_prop
  have hn (i : ℕ) : NormalAt (fun n => term k c b i n x) t :=
    (hb.normal k c i x).comp hc.tendsto
  have hd : ContinuousAt (fun u => c + deriv b u) t :=
    continuousAt_const.add hb.real.deriv.continuousAt
  have hg := (((hn (j+2)).add ((hn (j+1)).mul hd)).sub
    ((hn j).mul (continuousAt_const (y := k)))).sub
    ((hn (j+1)).shifted.mul hb.real.deriv.continuousAt)
  apply normal_deriv (F := fun n => term k c b j n x) (hb.hasSum k c j x).summable hg
  · exact hb.near.mono fun _ h n => term_time h.real k c j n x
  · have hs (i : ℕ) := hb.hasSum k c i x
    convert (((hs (j+2)).add ((hs (j+1)).mul_left (c+deriv b t))).sub
      ((hs j).mul_left k)).sub ((hasSum_shift (hs (j+1))).mul_left (deriv b t)) using 1 <;> try rfl
    ring

end
end AmericanPutConvexity.Price
