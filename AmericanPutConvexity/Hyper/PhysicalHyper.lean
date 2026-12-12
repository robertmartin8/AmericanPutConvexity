import Mathlib.Analysis.Analytic.IsolatedZeros
import AmericanPutConvexity.Hyper.Brownian
import AmericanPutConvexity.Geometry.TailUsual

/-! # Hypertranscendence in physical time and stock units -/

namespace AmericanPutConvexity.Hyper
open Filter Set MeasureTheory Packet
open scoped Topology ContDiff
noncomputable section

open MvPolynomial
variable {a : ℝ} {c : ℂ} {f g : ℝ → ℂ} {m d : ℕ}

private theorem scaled_deriv (a : ℝ) (f : ℝ → ℂ) (i : ℕ) (t : ℝ) :
    iteratedDeriv i (fun x => f (a*x)) t = (a:ℂ)^i * iteratedDeriv i f (a*t) := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',
      show deriv (fun x => f (a*x)) = fun x => (a:ℂ) * deriv f (a*x) by
        funext x; rw [deriv_comp_mul_left,Complex.real_smul],
      iteratedDeriv_const_mul_field,ih,pow_succ]
    ring

private def rescaleJet (a : ℝ) (c : ℂ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval (fun i : Fin m => C (c * (a:ℂ)^i.val) * X i)

private theorem scale_injective (ha : 0 < a) (hc : c ≠ 0) (P : MvPolynomial (Fin m) ℂ) :
    rescaleJet a⁻¹ c⁻¹ (rescaleJet a c P) = P := by
  unfold rescaleJet
  rw [comp_aeval_apply]
  refine Eq.trans ?_ (aeval_X_left_apply P)
  congr 2
  funext i
  rw [map_mul,aeval_X,aeval_C,Complex.ofReal_inv]
  change C (c * (a:ℂ)^i.val) * (C (c⁻¹ * (a:ℂ)⁻¹^i.val) * X i) = X i
  have h : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [← mul_assoc,← map_mul, inv_pow,← mul_inv, mul_inv_cancel₀ (mul_ne_zero hc (pow_ne_zero _ h)),
    map_one,one_mul]

private theorem scale_eval {t : ℝ} (he : g =ᶠ[𝓝 t] (fun x => c*f (a*x)))
    (P : MvPolynomial (Fin m) ℂ) :
    eval (fun i : Fin m => iteratedDeriv i.val f (a*t)) (rescaleJet a c P) =
    eval (fun i : Fin m => iteratedDeriv i.val g t) P := by
  rw [← aeval_eq_eval,← aeval_eq_eval,rescaleJet,comp_aeval_apply]
  congr 2
  funext i
  rw [map_mul,aeval_X,aeval_C,he.iteratedDeriv_eq,iteratedDeriv_const_mul_field,scaled_deriv]
  exact mul_assoc _ _ _

theorem LocallyHypertranscendental.scale (hf : LocallyHypertranscendental f)
    (ha : 0 < a) (hc : c ≠ 0) (he : ∀ t, 0 < t → g t = c*f (a*t)) :
    LocallyHypertranscendental g := by
  intro m d Q hQ l b hl hb hz
  let P (j : ℕ) := C ((a:ℂ)⁻¹ ^ j) * rescaleJet a c (Q j)
  have hP : ∃ j ≤ d, P j ≠ 0 := by
    obtain ⟨j,hj,hne⟩ := hQ
    refine ⟨j,hj,mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')))) ?_⟩
    intro he'
    apply hne
    rw [← scale_injective ha hc (Q j),he',map_zero]
  apply hf P hP (mul_nonneg ha.le hl) (mul_lt_mul_of_pos_left hb ha)
  intro u hu
  obtain ⟨t,ht,rfl⟩ : ∃ t ∈ Ioo l b, a*t = u :=
    ⟨u/a, ⟨(lt_div_iff₀ ha).mpr (by linarith [hu.1]),
      (div_lt_iff₀ ha).mpr (by linarith [hu.2])⟩,mul_div_cancel₀ _ ha.ne'⟩
  have hloc : g =ᶠ[𝓝 t] (fun x => c*f (a*x)) := by
    filter_upwards [lt_mem_nhds (hl.trans_lt ht.1)] with x hx using he x hx
  apply Eq.trans _ (hz t ht)
  rw [odeValue_apply,odeValue_apply]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [P]
  rw [Complex.ofReal_mul,mul_pow,map_mul,eval_C,scale_eval hloc,inv_pow]
  have hi := pow_ne_zero i (Complex.ofReal_ne_zero.mpr ha.ne')
  rw [← mul_assoc,mul_right_comm ((a:ℂ)^i),mul_inv_cancel₀ hi,one_mul]

open Stopping Boundary Geometry

/-- The Brownian American put with the usual filtration, in the original
market units. The two dependent variables are log(B/K) and B. -/
theorem physical_hypertranscendence {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    LocallyHypertranscendental (fun τ => (physicalLog K r q σ τ : ℂ)) ∧
      LocallyHypertranscendental (fun τ => (physicalStock K r q σ τ : ℂ)) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have ha : 0 < σ^2/2 := by positivity
  obtain ⟨hl,hs⟩ := canonical_hypertranscendence hk hh
  constructor
  · apply hl.scale ha one_ne_zero
    intro t ht
    rw [physicalLog,physical_log_normalization hK hr hq hσ ht,one_mul]
    rfl
  · apply hs.scale ha (Complex.ofReal_ne_zero.mpr hK.ne')
    intro t ht
    rw [physicalStock,physical_stock_normalization hK hr hq hσ ht,Complex.ofReal_mul]
    rfl

private theorem analytic_scale (hf : AnalyticOnNhd ℝ f (Ioi 0))
    (ha : 0 < a) (he : ∀ t, 0 < t → g t = c*f (a*t)) :
    AnalyticOnNhd ℝ g (Ioi 0) := by
  intro t ht
  have hx : AnalyticAt ℝ (fun t => a*t) t := analyticAt_const.mul analyticAt_id
  have hu := (hf _ (mul_pos ha ht)).comp (f := fun t => a*t) hx
  apply ((analyticAt_const (v:=c)).mul hu).congr
  filter_upwards [lt_mem_nhds (show 0<t from ht)] with x h using (he x h).symm

theorem physical_analytic {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    AnalyticOnNhd ℝ (fun τ => (physicalLog K r q σ τ : ℂ)) (Ioi 0) ∧
      AnalyticOnNhd ℝ (fun τ => (physicalStock K r q σ τ : ℂ)) (Ioi 0) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have ha : 0 < σ^2/2 := by positivity
  obtain ⟨hl,hs⟩ := canonical_analytic hk hh
  constructor
  · apply analytic_scale (c:=1) hl ha
    intro t ht
    rw [physicalLog,physical_log_normalization hK hr hq hσ ht,one_mul]
    rfl
  · apply analytic_scale (c:=(K:ℂ)) hs ha
    intro t ht
    rw [physicalStock,physical_stock_normalization hK hr hq hσ ht,Complex.ofReal_mul]
    rfl

private theorem real_jet (i : ℕ) (v : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv i (fun t => (v t:ℂ)) t = Complex.ofReal (iteratedDeriv i v t) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,funext ih]
    by_cases hh : DifferentiableAt ℝ (iteratedDeriv i v) t
    · exact hh.hasDerivAt.ofReal_comp.deriv
    · have hn : ¬DifferentiableAt ℝ (fun t => Complex.ofReal (iteratedDeriv i v t)) t :=
        fun hd => hh ((Complex.differentiable_re _).comp t hd)
      rw [deriv_zero_of_not_differentiableAt hn,deriv_zero_of_not_differentiableAt hh,
        Complex.ofReal_zero]

theorem LocallyHypertranscendental.finite_on_compact
    (hf : LocallyHypertranscendental f) (ha : AnalyticOnNhd ℝ f (Ioi 0))
    (Q : ℕ → MvPolynomial (Fin m) ℂ) (hn : ∃ j ≤ d, Q j ≠ 0)
    {S : Set ℝ} (hs : IsCompact S) (hS : S ⊆ Ioi 0) :
    {t ∈ S | odeValue d f Q t = 0}.Finite := by
  rcases (analytic_odeValue ha d Q).eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_Ioi with h|h
  · exact (hf Q hn (le_refl 0) zero_lt_one (fun _ ht => h ht.1)).elim
  · have hu : {x | odeValue d f Q x ≠ 0} ∈ codiscreteWithin S :=
      Filter.codiscreteWithin_mono hS h
    exact (hs.finite_sdiff_of_mem_codiscreteWithin hu).subset fun _ hx =>
      ⟨hx.1,fun hn => hn hx.2⟩

/-- A direct statement with real derivatives of the exercise boundary.
On any compact subset of positive maturities, a fixed nontrivial differential
polynomial has only finitely many zeros, with arbitrary complex coefficients. -/
theorem physical_finite_zeros {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) (hn : ∃ j ≤ d, Q j ≠ 0)
    {S : Set ℝ} (hs : IsCompact S) (hS : S ⊆ Ioi 0)
    (v : ℝ → ℝ) (hv : v = physicalLog K r q σ ∨ v = physicalStock K r q σ) :
    {τ ∈ S | (∑ j ∈ Finset.range (d+1), (τ:ℂ)^j *
      eval (fun i : Fin m => Complex.ofReal (iteratedDeriv i.val v τ)) (Q j)) = 0}.Finite := by
  have hp := physical_hypertranscendence hK hr hq hσ
  have ha := physical_analytic hK hr hq hσ
  have hf : {τ ∈ S | odeValue d (fun x => (v x:ℂ)) Q τ = 0}.Finite := by
    rcases hv with rfl|rfl
    · exact LocallyHypertranscendental.finite_on_compact hp.1 ha.1 Q hn hs hS
    · exact LocallyHypertranscendental.finite_on_compact hp.2 ha.2 Q hn hs hS
  simpa only [odeValue_apply,real_jet] using hf

end
end AmericanPutConvexity.Hyper
