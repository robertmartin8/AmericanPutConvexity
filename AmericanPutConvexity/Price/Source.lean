import AmericanPutConvexity.Price.Green
import AmericanPutConvexity.Price.Laplace

/-! # Spectral form of the primitive of the carrying cost -/

namespace AmericanPutConvexity.Price
open Hyper Hyper.Packet Filter MeasureTheory
open Hyper.Wall (drift)
noncomputable section

variable {T ρ k h x : ℝ} {v w f : ℝ → ℂ} {z : ℂ}

theorem power_scale (w : ℝ → ℂ) (c : ℂ) (m : ℕ) (x : ℝ) :
    convolutionPower (fun s => c*w s) m x = c^m * convolutionPower w m x := by
  match m with
  | 0 => simp [convolutionPower]
  | 1 => simp [convolutionPower]
  | m+2 =>
    rw [convolutionPower,convolutionPower,conv,conv,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    rw [power_scale w c (m+1) s,pow_succ c (m+1)]
    ring

def incDensity (c : ℂ) (w : ℝ → ℂ) := stockDensity c⁻¹ (fun y => c*w y)

def sourceDensity (k h : ℝ) (z : ℂ) (w : ℝ → ℂ) (x : ℝ) :=
  (gamma k h:ℂ) * incDensity ((drift k h:ℂ)-z) w x -
    ((gamma k h:ℂ)-1) * incDensity ((drift k h:ℂ)-z+1) w x

theorem inc_rep (hρ : 0 < ρ) (hw : Rep T ρ f w) (c : ℂ) :
    Rep T ρ (fun t => inc c (f t)) (incDensity c w) :=
  stockDensity_rep hρ (hw.scale c) (Eventually.of_forall fun _ => rfl)

theorem source_rep (hρ : 0 < ρ) (hw : Rep T ρ f w) (k h : ℝ) (z : ℂ) :
    Rep (max T T) ρ (fun t => source k h z (f t)) (sourceDensity k h z w) :=
  ((inc_rep hρ hw _).scale _).minus ((inc_rep hρ hw _).scale _)

theorem inc_sum (hρ : 0 < ρ) (hw : Spectrum T ρ w) {c : ℂ} (hc : c ≠ 0)
    (n : ℕ) (hx : x < n*ρ+ρ) :
    incDensity c w x =
      ∑ m ∈ Finset.Icc 1 n, c^(m-1) / (m.factorial:ℂ) * convolutionPower w m x := by
  rw [incDensity,stockDensity_eq_sum hρ (fun y hy => by rw [hw.below y hy,mul_zero]) _ n hx,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (Finset.mem_Icc.mp hm).1
  rw [power_scale,show c^m = c^(m-1)*c by rw [← pow_succ,Nat.sub_add_cancel hm']]
  field_simp

theorem q_eq (k h : ℝ) (z : ℂ) (m : ℕ) :
    q (gamma k h) (-(speed k h:ℂ)+z) m =
      ((gamma k h:ℂ)*((drift k h:ℂ)-z)^(m-1) -
        ((gamma k h:ℂ)-1)*((drift k h:ℂ)-z+1)^(m-1)) / (m.factorial:ℂ) := by
  unfold q Hyper.weight
  rw [mul_sub,mul_left_comm _ (gamma k h:ℂ),mul_left_comm _ ((gamma k h:ℂ)-1),
    ← mul_pow,← mul_pow]
  have he : -(speed k h:ℂ)+z+(gamma k h:ℂ) = z-(drift k h:ℂ) := by
    unfold gamma drift
    push_cast
    ring
  rw [he,show (-1:ℂ)*(z-(drift k h:ℂ)) = (drift k h:ℂ)-z by ring,
    show (-1:ℂ)*(z-(drift k h:ℂ)-1) = (drift k h:ℂ)-z+1 by ring]

theorem source_sum (hρ : 0 < ρ) (hw : Spectrum T ρ w) (hz : Regular k h z)
    (n : ℕ) (hx : x < n*ρ+ρ) :
    sourceDensity k h z w x = ∑ m ∈ Finset.Icc 1 n,
      q (gamma k h) (-(speed k h:ℂ)+z) m * convolutionPower w m x := by
  rw [sourceDensity,inc_sum hρ hw hz.1 n hx,inc_sum hρ hw hz.2 n hx,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [q_eq]
  ring

end
end AmericanPutConvexity.Price
