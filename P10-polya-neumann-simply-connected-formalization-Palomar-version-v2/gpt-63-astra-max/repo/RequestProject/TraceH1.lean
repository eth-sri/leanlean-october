module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import RequestProject.NeumannSobolev
public import RequestProject.TraceIneq

/-!
# The actual continuous boundary trace of H¹

The boundary space below uses ordinary coordinate measure `dθ` on `(0, 2π]`.
Thus its squared norm is the boundary integral, without a factor `1 / (2π)`.
In the orthonormal boundary Fourier basis `(2π)^(-1/2) exp(i n θ)`, the
coefficients are `sqrt (2π)` times the averaged `fourierCoeffOn` coefficients.

The trace is constructed from smooth compactly supported functions on the
whole plane. Their restrictions are dense in the genuine weak-gradient H¹
space, and the established trace inequality bounds their boundary values.
No fractional Sobolev trace theorem is assumed here.
-/

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Filter Topology Metric
open scoped Real InnerProductSpace ComplexConjugate

lemma TestFunction.mul {f g : ℂ → ℂ} (hf : TestFunction univ f) (hg : TestFunction univ g) :
    TestFunction univ (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, hf.2.1.mul_right, subset_univ _⟩

/-- Boundary L² for ordinary parameter measure, rather than normalized Haar
measure. The choice of an open left endpoint is irrelevant to its integrals. -/
abbrev BoundaryL2 := Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) (2 * π)))

lemma smoothTraceBoundary_memLp {Ω : Set ℂ} {γ : ℝ → ℂ}
    (hγ : IsBoundaryParam Ω γ) (f : smoothTraceTests) :
    MemLp (fun θ => f (γ θ)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  obtain ⟨B, hB⟩ := f.property.2.1.exists_bound_of_continuous f.property.1.continuous
  exact MemLp.of_bound (f.property.1.continuous.comp hK.continuous).aestronglyMeasurable
    B (Eventually.of_forall fun θ => hB (γ θ))

/-- The actual boundary values of a smooth test function, with measure `dθ`. -/
def smoothTraceBoundaryLin {Ω : Set ℂ} {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) :
    smoothTraceTests →ₗ[ℂ] BoundaryL2 where
  toFun f := (smoothTraceBoundary_memLp hγ f).toLp (fun θ => f (γ θ))
  map_add' f g := by
    exact MemLp.toLp_add (smoothTraceBoundary_memLp hγ f) (smoothTraceBoundary_memLp hγ g)
  map_smul' c f := by
    exact MemLp.toLp_const_smul c (smoothTraceBoundary_memLp hγ f)

/-- The squared gradient `|∂ₓf|² + |∂ᵧf|²`. -/
def gradSq (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2

theorem norm_sq_smoothTraceH1 (Ω : Set ℂ) (f : smoothTraceTests) :
    ‖smoothTraceH1 Ω f‖ ^ 2 =
      (∫ z in Ω, ‖f z‖ ^ 2) + ∫ z in Ω, gradSq (f : ℂ → ℂ) z := by
  rw [h1_norm_sq, h1Value_smoothTraceH1, norm_sq_toLp_eq_integral]
  simp only [Fin.sum_univ_two, h1Gradient_smoothTraceH1, norm_sq_toLp_eq_integral]
  have h0 := (smoothTraceTests_memLp_deriv Ω f 0).integrable_norm_pow (by decide : 2 ≠ 0)
  have h1 := (smoothTraceTests_memLp_deriv Ω f 1).integrable_norm_pow (by decide : 2 ≠ 0)
  rw [← integral_add h0 h1]
  rfl

/-- Boundary norms use ordinary coordinate measure exactly. -/
theorem norm_sq_smoothTraceBoundary {Ω : Set ℂ} {γ : ℝ → ℂ}
    (hγ : IsBoundaryParam Ω γ) (f : smoothTraceTests) :
    ‖smoothTraceBoundaryLin hγ f‖ ^ 2 =
      ∫ θ in (0 : ℝ)..(2 * π), ‖f (γ θ)‖ ^ 2 := by
  change ‖(smoothTraceBoundary_memLp hγ f).toLp (fun θ => f (γ θ))‖ ^ 2 = _
  rw [norm_sq_toLp_eq_integral, intervalIntegral.integral_of_le (by positivity)]

lemma h1_component_le {Ω : Set ℂ} (u : NeumannH1 Ω) :
    ‖h1Value Ω u‖ ≤ ‖u‖ ∧ ∀ i, ‖h1Gradient Ω i u‖ ≤ ‖u‖ := by
  exact ⟨PiLp.norm_apply_le (u : H1Jet Ω) 0,fun i => PiLp.norm_apply_le (u : H1Jet Ω) i.succ⟩

private lemma trace_interior_bound {f Y : ℂ → ℂ} {LX : NNReal} {M : ℝ} (hYL : LipschitzWith LX Y)
    (hYM : ∀ z, ‖Y z‖ ≤ M) {Kf : NNReal} (hf : LipschitzWith Kf f)
    {Ω : Set ℂ} (hfv : MemLp f 2 (volume.restrict Ω))
    (hfd : ∀ i, MemLp (fun z => fderiv ℝ f z (coordDir i)) 2 (volume.restrict Ω))
    {B : ℝ}
    (hv : ‖hfv.toLp _‖ ≤ B) (hd : ∀ i, ‖(hfd i).toLp _‖ ≤ B) :
    ‖∫ z in Ω, dbar (fun x => f x * conj (f x) * Y x) z‖ ≤
      (LX + 2 * M) * (‖hfv.toLp _‖ * B) := by
  have hM0 := (norm_nonneg _).trans (hYM 0)
  let G := fun z => (LX:ℝ) * ‖f z‖ + M * (‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z Complex.I‖)
  have hG : MemLp G 2 (volume.restrict Ω) :=
    (hfv.norm.const_smul (LX:ℝ)).add (((hfd 0).norm.add (hfd 1).norm).const_smul M)
  have hle : ‖hG.toLp _‖ ≤ (LX + 2 * M) * B := by
    have eq : hG.toLp _ = (LX:ℝ) • hfv.norm.toLp _ + M •
        ((hfd 0).norm.toLp _ + (hfd 1).norm.toLp _) := by
      rw [← MemLp.toLp_add, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
        ← MemLp.toLp_add]; rfl
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hM0,
      Real.norm_of_nonneg LX.coe_nonneg]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le _ _) hM0)).trans ?_
    simp only [Lp.norm_toLp, eLpNorm_norm _ hfv.aestronglyMeasurable,
      eLpNorm_norm _ (hfd 0).aestronglyMeasurable, eLpNorm_norm _ (hfd 1).aestronglyMeasurable]
    simp only [Lp.norm_toLp] at hv hd
    rw [add_mul, mul_assoc, two_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hv LX.coe_nonneg) (by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (add_le_add (hd 0) (hd 1)) hM0)
  have hc : (∫ z in Ω, ‖f z‖ * G z) = ⟪hG.toLp _, hfv.norm.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp, hfv.norm.coeFn_toLp] with z h1 h2
    rw [h1, h2]; simp
  refine (norm_integral_le_of_norm_le (show IntegrableOn (fun z => ‖f z‖ * G z) Ω volume from
    hfv.norm.integrable_mul hG) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume)),
      ae_restrict_of_ae (hYL.ae_differentiableAt (μ := volume))] with z h1 h2
    simpa only [G, mul_comm (LX:ℝ)] using norm_dbar_normSq_mul_le h1 h2 hYL (hYM z)
  rw [hc]
  refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq ?_)
  rw [Lp.norm_toLp, eLpNorm_norm f hfv.aestronglyMeasurable, Lp.norm_toLp]; ring

/-- The multiplicative trace bound. In particular the trace is compact on any
subspace on which the bulk inclusion is compact. -/
theorem trace_sq_le {Ω : Set ℂ} {γ : ℝ → ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : smoothTraceTests, ‖smoothTraceBoundaryLin hγ f‖ ^ 2 ≤
      C * (‖h1Value Ω (smoothTraceH1 Ω f)‖ * ‖smoothTraceH1 Ω f‖) := by
  obtain ⟨Y,hY⟩ := positive_field hb hL hγ
  obtain ⟨K,hK⟩ := Y.property.lipschitz
  obtain ⟨M,hM⟩ := Y.property.2.1.exists_bound_of_continuous Y.property.1.continuous
  have hM0 := (norm_nonneg _).trans (hM 0)
  refine ⟨2*(K + 2*M),by positivity,fun f => ?_⟩
  let P := fun z => f z * conj (f z) * Y z
  have hp := (f.property.mul f.property.conj).mul Y.property
  obtain ⟨_,hc⟩ := hp.lipschitz
  obtain ⟨_,hkg⟩ := hγ.lipschitz
  have hi := intervalIntegrable_comp_mul_deriv hkg hc.continuous
  have hi' : IntervalIntegrable (fun t => Complex.reCLM (P (γ t) * deriv γ t)) volume 0 (2*π) :=
    ⟨Complex.reCLM.integrable_comp hi.1,Complex.reCLM.integrable_comp hi.2⟩
  rw [norm_sq_smoothTraceBoundary]
  have hi0 := ((f.property.1.continuous.comp hkg.continuous).norm.pow 2).intervalIntegrable (μ := volume) 0 (2*π)
  refine (intervalIntegral.integral_mono_ae_restrict Real.two_pi_pos.le hi0 hi' ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae hY] with t ht
    simp only [P,Complex.reCLM_apply,Complex.mul_conj',← Complex.ofReal_pow,mul_assoc,Complex.re_ofReal_mul]
    exact le_mul_of_one_le_right (sq_nonneg ‖f (γ t)‖) ht
  rw [Complex.reCLM.intervalIntegral_comp_comm hi,integral_boundary_eq_dbar hL hγ hp,
    Complex.reCLM_apply,mul_assoc (2:ℝ)]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one]
  obtain ⟨hv,hd⟩ := h1_component_le (smoothTraceH1 Ω f)
  exact mul_le_mul_of_nonneg_left (trace_interior_bound hK hM f.property.lipschitz.choose_spec
    (smoothTraceTests_memLp Ω f) (smoothTraceTests_memLp_deriv Ω f) hv hd) (by norm_num)

/-- The already proved geometric trace inequality supplies the bound required
to extend the smooth trace; boundedness is not an extra hypothesis. -/
theorem exists_bound_smoothTraceBoundary {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : smoothTraceTests,
      ‖smoothTraceBoundaryLin hγ f‖ ≤ C * ‖smoothTraceH1 Ω f‖ := by
  obtain ⟨C, hC, hbound⟩ := trace_sq_le hb hL hγ
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun f => ?_⟩
  have h := (hbound f).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h1_component_le _).1 (norm_nonneg _)) hC)
  rw [← sq, ← Real.sq_sqrt hC, ← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

/-- The true boundary trace, constructed by bounded extension from the dense
smooth restrictions in H¹. -/
def h1BoundaryTrace {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) :
    NeumannH1 Ω →L[ℂ] BoundaryL2 :=
  (smoothTraceBoundaryLin hγ).extendOfNorm (smoothTraceH1 Ω)

/-- The constructed trace agrees with the actual pointwise boundary values
on every smooth compactly supported test function on the plane. -/
theorem h1BoundaryTrace_smooth {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ)
    (f : smoothTraceTests) :
    h1BoundaryTrace hb hL hγ (smoothTraceH1 Ω f) = smoothTraceBoundaryLin hγ f := by
  obtain ⟨C, _, hC⟩ := exists_bound_smoothTraceBoundary hb hL hγ
  exact LinearMap.extendOfNorm_eq (dense_smooth Ω) ⟨C, hC⟩ f

theorem h1BoundaryTrace_smooth_ae {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ)
    (f : smoothTraceTests) :
    (h1BoundaryTrace hb hL hγ (smoothTraceH1 Ω f) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * π))] fun θ => f (γ θ) := by
  rw [h1BoundaryTrace_smooth hb hL hγ f]
  exact (smoothTraceBoundary_memLp hγ f).coeFn_toLp

end PolyaNeumann
end
