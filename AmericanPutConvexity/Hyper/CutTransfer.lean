import AmericanPutConvexity.Hyper.Definitions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Normalized jumps give the scalar recurrence at each threshold

The local coordinate is the positive distance along a chosen slit. Two traces
of the truncated transform identity (26) agree in their holomorphic part.
Subtracting eliminates that part. After applying the common normalization, the
power jumps can be computed recursively by averaging on the unit interval.
This file does not construct the analytic continuations or place their cuts.
-/

namespace AmericanPutConvexity.Hyper

open Filter MeasureTheory PowerSeries
open scoped Topology

noncomputable section

/-- Two traces of equation (26) at truncation index n, with common analytic
part. The arguments of a trace are the cut index, power and displacement. -/
structure CutTraces (v γ : ℂ) (u : ℕ → ℂ) (a : PowerSeries ℂ) where
  zero : coeff 0 a = 0
  one : coeff 1 a = 1
  root : ∀ n, u n ^ 2 = 1 - (n : ℂ)
  pos : v ≠ 0
  rv : star v = v
  rg : star γ = γ
  r : ℕ → ℝ → ℂ
  left : ℕ → ℕ → ℝ → ℂ
  right : ℕ → ℕ → ℝ → ℂ
  regular : ℕ → ℝ → ℂ
  scale : ℕ → ℝ → ℂ
  rate : ∀ n, 2 ≤ n → Tendsto (r n) (𝓝[>] 0) (𝓝 (-v + v * u n))
  left_eq : ∀ n, 2 ≤ n → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    left n 1 t + ∑ m ∈ Finset.Icc 2 n, q γ (r n t) m * left n m t = regular n t
  right_eq : ∀ n, 2 ≤ n → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    right n 1 t + ∑ m ∈ Finset.Icc 2 n, q γ (r n t) m * right n m t = regular n t

variable {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ}

/-- The scale absorbs both the jump convention and the common factor
Γ(3n/2) z^(1−3n/2) / D^n. -/
def CutTraces.jump (d : CutTraces v γ u a) (n m : ℕ) (t : ℝ) : ℂ :=
  d.scale n t * (d.left n m t - d.right n m t)

/-- Analytic input on normalized powers. -/
structure CutTransferData (v γ : ℂ) (u : ℕ → ℂ) (a : PowerSeries ℂ)
    extends CutTraces v γ u a where
  power_lim : ∀ n m : ℕ, 1 ≤ m →
    Tendsto (toCutTraces.jump n m) (𝓝[>] 0) (𝓝 (coeff n (a ^ m)))

theorem CutTraces.jump_eq (d : CutTraces v γ u a) (n : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), d.jump n 1 t +
      ∑ m ∈ Finset.Icc 2 n, q γ (d.r n t) m * d.jump n m t = 0 := by
  filter_upwards [d.left_eq n hn, d.right_eq n hn] with t hl hr
  have h : ∀ m, q γ (d.r n t) m * d.jump n m t =
      d.scale n t * (q γ (d.r n t) m * d.left n m t -
        q γ (d.r n t) m * d.right n m t) := by
    intro m
    rw [jump, mul_left_comm, mul_sub (q ..)]
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [jump, ← mul_add, sub_add_sub_comm, hl, hr, sub_self, mul_zero]

private theorem q_lim {r : ℝ → ℂ} {s : ℂ}
    (h : Tendsto r (𝓝[>] 0) (𝓝 s)) (m : ℕ) :
    Tendsto (fun t => q γ (r t) m) (𝓝[>] 0) (𝓝 (q γ s m)) := by
  unfold q weight
  exact (tendsto_const_nhds.mul
    ((tendsto_const_nhds.mul ((h.add_const γ).pow _)).sub
      (tendsto_const_nhds.mul (((h.add_const γ).sub_const 1).pow _)))).div_const _

/-- Take the normalized jump limit in (26). The analytic part cancels
exactly before any limits need be interchanged. -/
theorem CutTransferData.recurrence (d : CutTransferData v γ u a) :
    CutRecurrence v γ u a := by
  refine ⟨d.zero, d.one, d.root, d.pos, d.rv, d.rg, ?_⟩
  intro n hn
  have hone := d.power_lim n 1 le_rfl
  rw [pow_one] at hone
  have hs : Tendsto (fun t => ∑ m ∈ Finset.Icc 2 n, q γ (d.r n t) m *
      d.toCutTraces.jump n m t) (𝓝[>] 0)
      (𝓝 (∑ m ∈ Finset.Icc 2 n, q γ (-v + v * u n) m * coeff n (a ^ m))) := by
    apply tendsto_finsetSum
    intro m hm
    exact (q_lim (d.rate n hn) m).mul
      (d.power_lim n m (le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hm).1))
  exact tendsto_nhds_unique_of_eventuallyEq (hone.add hs) tendsto_const_nhds
    (d.toCutTraces.jump_eq n hn)

/-- After removing the leading powers, a pair of cut integrals
convolves against a probability law on the open unit interval. -/
def normalizedConvolution (μ : Measure ℝ) (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s, f (t*s) * g (t*(1-s)) ∂μ

private theorem scale_tends {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ => t * s) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa only [zero_mul, id_eq] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).mul_const s)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos ht hs

/-- At the endpoint, each normalized convolution has the product of the
endpoint values. Local boundedness needed for integration follows from
the two limits, without any uniform estimate across cut indices. -/
theorem normalizedConvolution_lim {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, s ∈ Set.Ioo (0 : ℝ) 1)
    {f g : ℝ → ℂ} {x y : ℂ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 x)) (hg : Tendsto g (𝓝[>] 0) (𝓝 y))
    (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun s => f (t*s) * g (t*(1-s))) μ) :
    Tendsto (normalizedConvolution μ f g) (𝓝[>] 0) (𝓝 (x*y)) := by
  let H : ℝ → ℝ → ℂ := fun t s => f (t*s) * g (t*(1-s))
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun t => H t s) (𝓝[>] 0) (𝓝 (x*y)) := by
    filter_upwards [hμ] with s hs
    exact (hf.comp (scale_tends hs.1)).mul (hg.comp (scale_tends (sub_pos.mpr hs.2)))
  let K := (‖x‖ + 1) * (‖y‖ + 1)
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ s ∂μ, ‖H t s‖ ≤ K := by
    have basis := nhdsGT_basis_of_exists_gt (show ∃ b : ℝ, 0 < b from ⟨1, one_pos⟩)
    obtain ⟨a,ha,ha'⟩ := basis.eventually_iff.mp (hf.norm.eventually_lt_const
      (lt_add_one _))
    obtain ⟨b,hb,hb'⟩ := basis.eventually_iff.mp (hg.norm.eventually_lt_const
      (lt_add_one _))
    filter_upwards [basis.mem_of_mem ha, basis.mem_of_mem hb] with t ht hu
    filter_upwards [hμ] with s hs
    have hx := ha' (show t*s ∈ Set.Ioo (0 : ℝ) a from
      ⟨mul_pos ht.1 hs.1, lt_trans (mul_lt_of_lt_one_right ht.1 hs.2) ht.2⟩)
    have hy := hb' (show t*(1-s) ∈ Set.Ioo (0 : ℝ) b from
      ⟨mul_pos hu.1 (sub_pos.mpr hs.2), lt_trans
        (mul_lt_of_lt_one_right hu.1 (sub_lt_self _ hs.1)) hu.2⟩)
    unfold H
    rw [norm_mul]
    exact mul_le_mul hx.le hy.le (norm_nonneg _) ((norm_nonneg _).trans hx.le)
  have h := tendsto_integral_filter_of_dominated_convergence (F := H) (f := fun _ => x*y)
    (fun _ => K) hm hb (integrable_const _) hlim
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

/-- Multiplication of two power traces is a sum of convolutions on the
single common ray. Here μ i j is the normalized beta measure when i,j
are positive. At zero indices one may use any probability measure on the
open unit interval since the zeroth trace is zero. -/
structure CutConvolutionData (v γ : ℂ) (u : ℕ → ℂ) (a : PowerSeries ℂ)
    extends CutTraces v γ u a where
  single : ∀ n, Tendsto (toCutTraces.jump n 1) (𝓝[>] 0) (𝓝 (coeff n a))
  μ : ℕ → ℕ → Measure ℝ
  prob : ∀ i j, IsProbabilityMeasure (μ i j)
  support : ∀ i j, ∀ᵐ s ∂(μ i j), s ∈ Set.Ioo (0 : ℝ) 1
  measurable : ∀ i j m, 1 ≤ m → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    AEStronglyMeasurable
      (fun s => toCutTraces.jump i m (t*s) * toCutTraces.jump j 1 (t*(1-s))) (μ i j)
  product : ∀ n m, 1 ≤ m → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    toCutTraces.jump n (m+1) t =
      ∑ ij ∈ Finset.antidiagonal n, normalizedConvolution (μ ij.1 ij.2)
        (toCutTraces.jump ij.1 m) (toCutTraces.jump ij.2 1) t

theorem CutConvolutionData.power_lim (d : CutConvolutionData v γ u a)
    (n m : ℕ) (hm : 1 ≤ m) :
    Tendsto (d.toCutTraces.jump n m) (𝓝[>] 0) (𝓝 (coeff n (a ^ m))) := by
  induction m, hm using Nat.le_induction generalizing n with
  | base =>
    rw [pow_one]
    exact d.single n
  | succ m hm ih =>
    rw [pow_succ, coeff_mul]
    refine Tendsto.congr' (Filter.EventuallyEq.symm (d.product n m hm)) ?_
    apply tendsto_finsetSum
    intro ij _
    letI := d.prob ij.1 ij.2
    exact normalizedConvolution_lim (d.support ij.1 ij.2) (ih ij.1) (d.single ij.2)
      (d.measurable ij.1 ij.2 m hm)

def CutConvolutionData.transfer (d : CutConvolutionData v γ u a) :
    CutTransferData v γ u a := ⟨d.toCutTraces, d.power_lim⟩

theorem CutConvolutionData.recurrence (d : CutConvolutionData v γ u a) :
    CutRecurrence v γ u a := d.transfer.recurrence

end

end AmericanPutConvexity.Hyper

