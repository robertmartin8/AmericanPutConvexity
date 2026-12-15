import AmericanPutConvexity.Price.LocalModes
import AmericanPutConvexity.Price.Phases

/-! # At each higher mode the incoming contribution cancels -/

namespace AmericanPutConvexity.Price
open Hyper Hyper.Packet PowerSeries
open Hyper.Wall (drift)
noncomputable section

def aggregate (v γ : ℂ) (a : PowerSeries ℂ) (n : ℕ) (z : ℂ) :=
  ∑ m ∈ Finset.Icc 1 n, q γ (-v+z) m * coeff n (a^m)

variable {v γ : ℂ} {a : PowerSeries ℂ} {n : ℕ} {k h : ℝ}

theorem aggregate_eq (v γ : ℂ) (a : PowerSeries ℂ) (hn : 2 ≤ n) (z : ℂ) :
    aggregate v γ a n z = coeff n a +
      ∑ m ∈ Finset.Icc 2 n, q γ (-v+z) m * coeff n (a^m) := by
  have he : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext m
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  have hq : q γ (-v+z) 1 = 1 := by simp [q,Hyper.weight]
  rw [aggregate,he,Finset.sum_insert (by simp),pow_one,hq,one_mul]

theorem aggregate_pair (ha : CutRecurrence v γ canonicalRoot a) (hn : 2 ≤ n) :
    aggregate v γ a n (v*canonicalRoot n) = 0 ∧
    aggregate v γ a n (-(v*canonicalRoot n)) = amplitudeDifference v γ canonicalRoot a n := by
  rw [aggregate_eq v γ a hn,aggregate_eq v γ a hn]
  refine ⟨ha.step n hn,?_⟩
  unfold amplitudeDifference
  simp_rw [mul_neg,sub_mul]
  rw [Finset.sum_sub_distrib]
  have he := ha.step n hn
  rw [eq_neg_of_add_eq_zero_left he]
  ring

theorem response_coeff (hk : 0 < k) (d : ℝ)
    (ha : CutRecurrence (speed k h) (gamma k h) canonicalRoot a)
    (φ : ℂ → ℂ) (hn : 2 ≤ n) :
    let z := (speed k h:ℂ)*canonicalRoot n
    coeff n (modeSeries (speed k h^2) (response k h d φ) a) =
      -(φ (-z) * ((beta k h:ℂ)*Complex.exp ((-z-(drift k h:ℂ))*d))) *
        amplitudeDifference (speed k h) (gamma k h) canonicalRoot a n / (2*z) := by
  intro z
  have hr : speed k h^2 < n * speed k h^2 :=
    lt_mul_of_one_lt_left (pow_pos (speed_pos hk h) 2) (by exact_mod_cast (by omega : 1 < n))
  have hz : z^2 = ((speed k h^2:ℝ):ℂ) - ((n*speed k h^2:ℝ):ℂ) := by
    rw [← show ray k h (n*speed k h^2) = z from ray_center hk h hn]
    exact ray_sq hr
  have hnz : z ≠ 0 := by
    rw [← show ray k h (n*speed k h^2) = z from ray_center hk h hn]
    exact ray_ne hr
  let A (u : ℂ) := φ u * ((beta k h:ℂ)*Complex.exp ((u-(drift k h:ℂ))*d))
  have he : coeff n (modeSeries (speed k h^2) (response k h d φ) a) =
      (A z * aggregate (speed k h) (gamma k h) a n z -
        A (-z) * aggregate (speed k h) (gamma k h) a n (-z))/(2*z) := by
    rw [modeSeries,coeff_mk,aggregate,aggregate,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [response,divided_formula _ hz hnz]
    unfold kernel A
    ring
  obtain ⟨h₁,h₂⟩ := aggregate_pair ha hn
  rw [he,h₁,h₂,mul_zero,zero_sub,neg_mul]

theorem market_denominator (hk : 0 < k) (h : ℝ) :
    Reduction.denominator (speed k h:ℂ) (gamma k h:ℂ) ≠ 0 := by
  have he : 2*speed k h-gamma k h = beta k h := by unfold beta gamma;ring
  have hs := speed_pos hk h
  have hb := beta_pos hk h
  have hh : Reduction.denominator (speed k h) (gamma k h) ≠ 0 := by
    rw [Reduction.denominator,he]
    positivity
  unfold Reduction.denominator at hh ⊢
  exact_mod_cast hh

open Polynomial in
theorem reflect_ne {H : Polynomial ℂ} (hh : H ≠ 0) (b : ℂ) :
    H.comp (-Polynomial.X-Polynomial.C b) ≠ 0 := by
  intro he
  have ht := congrArg (fun P : Polynomial ℂ => P.comp (-Polynomial.X-Polynomial.C b)) he
  simp only [comp_assoc,sub_comp,neg_comp,X_comp,C_comp,neg_sub,zero_comp] at ht
  apply hh
  simpa using ht

theorem observed_escapes (hk : 0 < k) (d : ℝ)
    (ha : CutRecurrence (speed k h) (gamma k h) canonicalRoot a)
    {H : Polynomial ℂ} (hH : H ≠ 0) :
    EscapesFiniteFields (modeSeries (speed k h^2)
      (response k h d (fun z => -H.eval (z-(drift k h:ℂ)))) a) := by
  let b : ℂ := drift k h
  let a₀ := (beta k h:ℂ) * Complex.exp (-b*d)
  have h₀ : a₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (beta_pos hk h).ne')
    (Complex.exp_ne_zero _)
  have hc := mul_ne_zero (Polynomial.C_ne_zero.mpr h₀) (reflect_ne hH b)
  apply phase_escapes (d := d) ha (market_denominator hk h) hc
  intro n hn
  rw [response_coeff hk d ha _ hn]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
    Polynomial.eval_sub,Polynomial.eval_neg,Polynomial.eval_X]
  unfold a₀ b
  rw [show (-((speed k h:ℂ) * canonicalRoot n) - (drift k h:ℂ))*d =
    -((speed k h:ℂ) * canonicalRoot n) * d + -(drift k h:ℂ)*d by ring,Complex.exp_add]
  ring

end
end AmericanPutConvexity.Price
