import AmericanPutConvexity.Hyper.Continuation
import AmericanPutConvexity.Hyper.QSplit
import AmericanPutConvexity.Hyper.Identification
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Continuation from the original integral identity

Only the germ at the base of a sheet refers to the defining integrals of the
power transforms. The bound on the real part allows the nonlinear remainder
to be integrated on the whole sheet. Analytic uniqueness then determines the
weighted sum, even when its individual terms have continued to different values.
-/

namespace AmericanPutConvexity.Hyper

open Filter Set
open scoped Topology
noncomputable section

def principalRate (k h : ℝ) (z : ℂ) : ℂ :=
  -(speed k h : ℂ) + Complex.sqrt ((speed k h : ℂ)^2 - z)

/-- A single equation on the original left half-plane. -/
structure MasterIdentity (k h : ℝ) (source : ℂ → ℂ) : Prop where
  entire : AnalyticOnNhd ℂ source univ
  identity : ∀ z : ℂ, z.re < 0 →
    rateTransform 0 (fun t => qKernel (gamma k h) (principalRate k h z) (logGap k h t)) z =
      source (principalRate k h z) / z

/-- A connected region carrying one choice of the continued power transforms
and rate parameter. Different sheets may start at different base points. -/
structure RateSheet (k h : ℝ) (n : ℕ) where
  U : Set ℂ
  connected : IsPreconnected U
  z : ℂ
  mem : z ∈ U
  neg : z.re < 0
  bound : ∀ x ∈ U, x.re < ((n+1 : ℕ) : ℝ) * speed k h ^ 2
  ne : ∀ x ∈ U, x ≠ 0
  r : ℂ → ℂ
  r_analytic : AnalyticOnNhd ℂ r U
  r_germ : r =ᶠ[𝓝 z] principalRate k h
  P : ℕ → ℂ → ℂ
  P_analytic : ∀ m, 1 ≤ m → m ≤ n → AnalyticOnNhd ℂ (P m) U
  P_germ : ∀ m, 1 ≤ m → m ≤ n →
    P m =ᶠ[𝓝 z] rateTransform 0 (logGap k h ^ m)

variable {k h : ℝ} {n : ℕ} {source : ℂ → ℂ}

namespace RateSheet

variable (d : RateSheet k h n)

/-- The algebraic relation of the rate parameter continues automatically. -/
theorem rate_sq {x : ℂ} (hx : x ∈ d.U) :
    (d.r x + speed k h)^2 = (speed k h : ℂ)^2 - x := by
  have hg : (fun w => (d.r w + speed k h)^2) =ᶠ[𝓝 d.z]
      fun w => (speed k h : ℂ)^2 - w := by
    filter_upwards [d.r_germ] with w hw
    simp only [hw, principalRate, neg_add_cancel_comm, Complex.sqrt, Complex.cpow_ofNat_inv_pow]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun w hw => ((d.r_analytic w hw).add analyticAt_const).pow 2)
    (fun _ _ => analyticAt_const.sub analyticAt_id) d.connected d.mem hg hx

private theorem initial_eq (hk : 0 < k) (hh : 0 ≤ h) (hn : 1 ≤ n)
    (hm : MasterIdentity k h source) :
    (fun x => d.P 1 x + ∑ m ∈ Finset.Icc 2 n, q (gamma k h) (d.r x) m * d.P m x)
      =ᶠ[𝓝 d.z] fun x => source (d.r x) / x -
        remainderTransform k h (gamma k h) n (d.r x) x := by
  have hP : ∀ᶠ x in 𝓝 d.z, ∀ m ∈ Finset.Icc 1 n,
      d.P m x = rateTransform 0 (logGap k h ^ m) x :=
    (eventually_all_finset _).mpr fun m hm =>
      d.P_germ m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  filter_upwards [d.r_germ, hP,
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds d.neg)] with x hr hp hx
  have hx' : x.re < 0 := hx
  rw [hr, ← hm.identity x hx', qKernel_rate_split hk hh (hx'.trans_le (sq_nonneg _)) _ _ hn,
    hp 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩), pow_one]
  unfold remainderTransform
  rw [add_sub_cancel_right]
  congr 1
  apply Finset.sum_congr rfl
  intro m hmem
  obtain ⟨h₂,hn'⟩ := Finset.mem_Icc.mp hmem
  rw [hp m (Finset.mem_Icc.mpr ⟨by omega,hn'⟩)]

theorem trace_eq (hk : 0 < k) (hh : 0 ≤ h) (hn : 1 ≤ n) (hm : MasterIdentity k h source)
    {x : ℂ} (hx : x ∈ d.U) :
    d.P 1 x + ∑ m ∈ Finset.Icc 2 n, q (gamma k h) (d.r x) m * d.P m x =
      source (d.r x) / x - remainderTransform k h (gamma k h) n (d.r x) x := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) ?_ ?_ d.connected d.mem
    (d.initial_eq hk hh hn hm) hx
  · intro w hw
    apply (d.P_analytic 1 le_rfl hn w hw).add
    apply Finset.analyticAt_fun_sum
    intro m hmem
    obtain ⟨h₂,hn'⟩ := Finset.mem_Icc.mp hmem
    have hq : AnalyticAt ℂ (fun y => q (gamma k h) (d.r y) m) w := by
      have hr := d.r_analytic w hw
      unfold q weight
      fun_prop
    exact hq.mul (d.P_analytic m (by omega) hn' w hw)
  · intro w hw
    have hr := d.r_analytic w hw
    exact (((hm.entire _ (mem_univ _)).comp hr).div analyticAt_id (d.ne w hw)).sub
      (canonical_remainder_analytic (x := id) hk hh _ n analyticAt_id hr (d.bound w hw))

/-- No agreement of the individual continued power transforms is required. -/
theorem trace_eq_of_rate_eq (e : RateSheet k h n) (hk : 0 < k) (hh : 0 ≤ h) (hn : 1 ≤ n)
    (hm : MasterIdentity k h source) {x : ℂ} (hx : x ∈ d.U) (hy : x ∈ e.U)
    (hr : d.r x = e.r x) :
    d.P 1 x + ∑ m ∈ Finset.Icc 2 n, q (gamma k h) (d.r x) m * d.P m x =
      e.P 1 x + ∑ m ∈ Finset.Icc 2 n, q (gamma k h) (e.r x) m * e.P m x := by
  rw [d.trace_eq hk hh hn hm hx, e.trace_eq hk hh hn hm hy, hr]

/-- A trace represented by the first `n` power transforms on a sheet.
The common parameter values are recorded separately so that the two
sides may use different continuations. -/
def Represents (k h : ℝ) (n : ℕ) (x r : ℂ) (p : ℕ → ℂ) : Prop :=
  ∃ D : RateSheet k h n, x ∈ D.U ∧ D.r x = r ∧
    ∀ m, 1 ≤ m → m ≤ n → D.P m x = p m

theorem Represents.eq {x r : ℂ} {p : ℕ → ℂ} (hd : Represents k h n x r p)
    (hk : 0 < k) (hh : 0 ≤ h) (hn : 1 ≤ n) (hm : MasterIdentity k h source) :
    p 1 + ∑ m ∈ Finset.Icc 2 n, q (gamma k h) r m * p m =
      source r / x - remainderTransform k h (gamma k h) n r x := by
  obtain ⟨D,hx,hr,hp⟩ := hd
  rw [← hr, ← D.trace_eq hk hh hn hm hx, hp 1 le_rfl hn]
  congr 1
  apply Finset.sum_congr rfl
  intro m hmem
  obtain ⟨h₂,hn'⟩ := Finset.mem_Icc.mp hmem
  rw [hp m (by omega) hn']

end RateSheet

/-- Data before analytic continuation of the integral equation. For each
displacement the two sides are represented by actual continuations of the
power transforms. Their weighted equations are consequences of the master
identity, so no equality of weighted traces is assumed. -/
structure ContinuationData (k h : ℝ) where
  base : ProductRules 1 (logGap k h) (-((speed k h : ℂ)^2))
  jets : CompatibleJets base (logGap k h)
  x : ℕ → ℝ → ℂ
  rate : ℕ → ℝ → ℂ
  left : ℕ → ℕ → ℝ → ℂ
  right : ℕ → ℕ → ℝ → ℂ
  scale : ℕ → ℝ → ℂ
  endpoint : ∀ n, 2 ≤ n →
    Tendsto (rate n) (𝓝[>] 0) (𝓝 (-(speed k h : ℂ) + speed k h * canonicalRoot n))
  sheets : ∀ n, 2 ≤ n → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    RateSheet.Represents k h n (x n t) (rate n t) (fun m => left n m t) ∧
    RateSheet.Represents k h n (x n t) (rate n t) (fun m => right n m t)
  jump : ∀ n, 2 ≤ n → ∀ m, 1 ≤ m → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    scale n t * (left n m t - right n m t) = rayJump base.J base.A n (logGap k h ^ m) t

/-- The real pricing equation and the continuation data can be proved separately. -/
structure CutData (k h : ℝ) extends ContinuationData k h where
  source : ℂ → ℂ
  master : MasterIdentity k h source

/-- The normalized first jump can also be supplied by the heat identities. -/
structure TraceLaw (k h : ℝ) extends CutData k h where
  first : Tendsto (rayJump base.J base.A 1 (logGap k h)) (𝓝[>] 0) (𝓝 1)

/-- The shared argument necessarily approaches the nth threshold. -/
theorem TraceLaw.x_endpoint (d : TraceLaw k h) (hn : 2 ≤ n) :
    Tendsto (d.x n) (𝓝[>] 0) (𝓝 ((n : ℂ) * (speed k h : ℂ)^2)) := by
  let v : ℂ := speed k h
  have hlim := tendsto_const_nhds (x := v^2) |>.sub
    (((d.endpoint n hn).add_const v).pow 2)
  have heq : v^2 - (-(speed k h : ℂ) + speed k h * canonicalRoot n + v)^2 =
      (n : ℂ) * (speed k h : ℂ)^2 := by
    unfold v
    rw [neg_add_cancel_comm, mul_pow, canonicalRoot_sq]
    ring
  rw [heq] at hlim
  apply hlim.congr'
  filter_upwards [d.sheets n hn] with t ht
  obtain ⟨D,hx,hr,_⟩ := ht.1
  change (speed k h : ℂ)^2 - (d.rate n t + speed k h)^2 = d.x n t
  rw [← hr, D.rate_sq hx, sub_sub_cancel]

/-- The trace identities at cuts `n ≥ 2` follow by uniqueness on each sheet.
The lower indices have no trace equation and use the normalized jump directly. -/
def TraceLaw.toLogTransform (d : TraceLaw k h) (hk : 0 < k) (hh : 0 ≤ h) :
    LogTransform (logGap k h) (speed k h) (gamma k h) where
  base := d.base
  jets := d.jets
  first := d.first
  rate := d.rate
  left n m t := if 2 ≤ n then d.left n m t else
    rayJump d.base.J d.base.A n (logGap k h ^ m) t
  right n m t := if 2 ≤ n then d.right n m t else 0
  scale n t := if 2 ≤ n then d.scale n t else 1
  regular n t := d.source (d.rate n t) / d.x n t -
    remainderTransform k h (gamma k h) n (d.rate n t) (d.x n t)
  endpoint := d.endpoint
  left_eq := by
    intro n hn
    filter_upwards [d.sheets n hn] with t ht
    simp only [if_pos hn]
    exact ht.1.eq hk hh (by omega) d.master
  right_eq := by
    intro n hn
    filter_upwards [d.sheets n hn] with t ht
    simp only [if_pos hn]
    exact ht.2.eq hk hh (by omega) d.master
  jump := by
    intro n m hm
    by_cases hn : 2 ≤ n
    · simpa only [if_pos hn] using d.jump n hn m hm
    · simp [hn]

end
end AmericanPutConvexity.Hyper
