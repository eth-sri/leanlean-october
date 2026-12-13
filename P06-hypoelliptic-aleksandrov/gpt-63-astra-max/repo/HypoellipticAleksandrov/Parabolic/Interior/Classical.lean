module

public import HypoellipticAleksandrov.Parabolic.ContDiffOnTwoToScalarC12
public import HypoellipticAleksandrov.Parabolic.HarnackUnitCylinder.ClassicalWeakEquation
public import HypoellipticAleksandrov.Parabolic.Interior.Fields

/-! # Passing between the classical and distributional parabolic equations -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.Parabolic.Interior

open MeasureTheory Set Filter
open scoped MatrixOrder Matrix.Norms.Elementwise

variable {d : ℕ} {U : Set (TimeVelocity d)} {u φ ψ : TimeVelocity d → ℝ}
  {A : CoefficientField d} {b : ℝ → PDE.Vec d → PDE.Vec d}

structure Test (U : Set (TimeVelocity d)) (φ : TimeVelocity d → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  sub : tsupport φ ⊆ U

namespace Test

theorem pair (h : Test U φ) (hu : ContinuousOn u U) :
    IntegrableOn (fun z => u z * φ z) U := by
  apply Integrable.integrableOn
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp
    (((hu.mono h.sub).integrableOn_compact h.compact.isCompact).mul_continuousOn
      h.smooth.continuous.continuousOn h.compact.isCompact)
  exact fun z hz => tsupport_mul_subset_right (subset_closure hz)

theorem mul (h : Test U φ) (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Test U (fun z => φ z * ψ z) :=
  ⟨h.smooth.mul hs, h.compact.mul_right, tsupport_mul_subset_left.trans h.sub⟩

theorem diff (h : Test U φ) (v) : Test U (fun z => fderiv ℝ φ z v) := by
  refine ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
    h.compact.fderiv_apply (𝕜 := ℝ) v, (closure_mono ?_).trans ((tsupport_fderiv_subset ℝ).trans h.sub)⟩
  intro z hz
  aesop

theorem grad (h : Test U φ) (i) : Test U (D i φ) := h.diff _

theorem subTest (h : Test U φ) (h' : Test U ψ) : Test U (fun z => φ z - ψ z) :=
  ⟨h.smooth.sub h'.smooth, h.compact.sub h'.compact,
    (tsupport_sub φ ψ).trans (union_subset h.sub h'.sub)⟩

theorem sum {f : Fin d → TimeVelocity d → ℝ} (h : ∀ i, Test U (f i)) :
    Test U (fun z => ∑ i, f i z) := by
  have hsub : tsupport (fun z => ∑ i, f i z) ⊆ ⋃ i, tsupport (f i) := by
    refine closure_minimal (fun z hz => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
    by_contra! h0
    exact hz (Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport (fun hz => h0 (mem_iUnion.mpr ⟨i, hz⟩)))
  exact ⟨ContDiff.sum fun i _ => (h i).smooth,
    IsCompact.of_isClosed_subset (isCompact_iUnion fun i => (h i).compact.isCompact)
      (isClosed_tsupport _) hsub, hsub.trans (iUnion_subset fun i => (h i).sub)⟩

theorem fluxTest (h : Test U φ) (hA : IsSmoothCoefficient A)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2)) (j) :
    Test U (flux A b φ j) :=
  subTest (sum (fun i => (h.mul (smoothEntry hA i j)).grad i))
    (h.mul ((contDiff_apply ℝ ℝ j).comp hb))

theorem adjTest (h : Test U φ) (hA : IsSmoothCoefficient A)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2)) :
    Test U (adj A b φ) := by
  have he : adj A b φ = fun z => (∑ j, D j (flux A b φ j) z) - timeDerivative φ z := by
    ext; simp [adj, sub_eq_neg_add]
  rw [he]
  exact subTest (sum fun j => (h.fluxTest hA hb j).grad j) (h.diff _)
end Test

private def column (A : CoefficientField d) (b : ℝ → PDE.Vec d → PDE.Vec d)
    (u : TimeVelocity d → ℝ) (j : Fin d) (z : TimeVelocity d) :=
  (∑ i, A z.1 z.2 i j * scalarSpatialHessian u z j i) +
    b z.1 z.2 j * scalarSpatialGradient u z j

section
variable (hU : IsOpen U) (hA : IsSmoothCoefficient A)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (hu : IsScalarC12On u U)

include hA hb hu in
private theorem continuousColumn (j) : ContinuousOn (column A b u j) U := by
  apply ContinuousOn.add
  · apply continuousOn_finsetSum
    intro i _
    exact (smoothEntry hA i j).continuous.continuousOn.mul ((continuous_apply i).comp_continuousOn
      ((continuous_apply j).comp_continuousOn hu.continuousOn_scalarSpatialHessian))
  · exact ((continuous_apply j).comp hb.continuous).continuousOn.mul
      ((continuous_apply j).comp_continuousOn hu.continuousOn_scalarSpatialGradient)

include hu in
private theorem eq_columns (A : CoefficientField d) b {z} (hz : z ∈ U) :
    scalarParabolicOperator A b u z = scalarTimeDerivative u z + ∑ j, column A b u j z := by
  simp only [scalarParabolicOperator, matrixContraction, column, PDE.vecDot,
    Finset.sum_add_distrib, ← add_assoc]
  rw [Finset.sum_comm]
  simp_rw [(scalarSpatialHessian_isSymm_of_c12 hu hz).apply]

include hA hb hu in
theorem continuousOperator : ContinuousOn (scalarParabolicOperator A b u) U :=
  (hu.continuousOn_scalarTimeDerivative.add
    (continuousOn_finsetSum _ fun j _ => continuousColumn hA hb hu j)).congr
      (fun _ hz => eq_columns hu A b hz)

include hU hA hb hu in
private theorem integrateColumn (h : Test U φ) (j : Fin d) :
    (∫ z in U, u z * D j (flux A b φ j) z) = ∫ z in U, column A b u j z * φ z := by
  have H := h.fluxTest hA hb j
  have hg := (continuous_apply j).comp_continuousOn hu.continuousOn_scalarSpatialGradient
  have hm (i) := h.mul (smoothEntry hA i j)
  have hn := h.mul ((contDiff_apply ℝ ℝ j).comp hb)
  have hs (i) := (continuous_apply i).comp_continuousOn
    ((continuous_apply j).comp_continuousOn hu.continuousOn_scalarSpatialHessian)
  have h1 := IsScalarC12On.hasWeakVelocityPartialDerivOn hU hu j
    _ H.smooth H.compact H.sub
  have h2 (i) : (∫ z in U, scalarSpatialGradient u z j *
      D i (fun p => φ p * A p.1 p.2 i j) z) =
      -∫ z in U, scalarSpatialHessian u z j i * (φ z * A z.1 z.2 i j) :=
    IsScalarC12On.hasWeakVelocitySecondPartialDerivOn hU hu j i _
      (hm i).smooth (hm i).compact (hm i).sub
  refine h1.trans ?_
  simp only [flux, mul_sub, Finset.mul_sum]
  erw [integral_sub (integrable_finsetSum _ (fun i _ => ((hm i).grad i).pair hg))
      (hn.pair hg), integral_finsetSum _ (fun i _ => ((hm i).grad i).pair hg)]
  simp only [Function.comp_apply, h2]
  erw [Finset.sum_neg_distrib, neg_sub, sub_neg_eq_add, add_comm,
    ← integral_finsetSum _ (fun i _ => (hm i).pair (hs i)),
    ← integral_add (integrable_finsetSum _ (fun i _ => (hm i).pair (hs i))) (hn.pair hg)]
  apply setIntegral_congr_fun hU.measurableSet
  intro z _
  simp [Function.comp_def, column, mul_add, Finset.mul_sum, mul_assoc, mul_comm]
  rfl

include hU hA hb hu in
theorem integral_adjoint (h : Test U φ) :
    (∫ z in U, u z * adj A b φ z) = ∫ z in U, scalarParabolicOperator A b u z * φ z := by
  have im (j : Fin d) (_ : j ∈ Finset.univ) := ((h.fluxTest hA hb j).grad j).pair hu.continuousOn
  have ic (j : Fin d) (_ : j ∈ Finset.univ) := h.pair (continuousColumn hA hb hu j)
  have it : IntegrableOn (fun z => u z * timeDerivative φ z) U := (h.diff _).pair hu.continuousOn
  simp only [adj, mul_add, mul_neg, Finset.mul_sum]
  erw [integral_add it.neg (integrable_finsetSum _ im), integral_neg,
    IsScalarC12On.hasWeakTimeDerivOn hU hu _ h.smooth h.compact h.sub, neg_neg,
    integral_finsetSum _ im]
  simp_rw [integrateColumn hU hA hb hu h]
  rw [← integral_finsetSum _ ic,
    ← integral_add (h.pair hu.continuousOn_scalarTimeDerivative) (integrable_finsetSum _ ic)]
  apply setIntegral_congr_fun hU.measurableSet
  intro z hz
  dsimp only
  rw [eq_columns hu A b hz, add_mul, Finset.sum_mul]
end

/-- Continuous classical derivatives identify the pointwise source. -/
theorem Weak.equation {F} (h : Weak U A b F u) (hU : IsOpen U)
    (hA : IsSmoothCoefficient A) (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (hF : ContinuousOn F U) (hu : IsScalarC12On u U) :
    EqOn (scalarParabolicOperator A b u) F U := by
  have hc := continuousOperator hA hb hu
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU hc hF
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := volume) ((hc.sub hF).locallyIntegrableOn hU.measurableSet) (by
      intro φ hs hk hφ
      have ht : Test U φ := ⟨hs, hk, hφ⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h)), zero_smul])]
      simp only [smul_eq_mul, mul_comm (φ _), Pi.sub_apply, sub_mul]
      rw [integral_sub (ht.pair hc) (ht.pair hF), ← integral_adjoint hU hA hb hu ht,
        h φ hs hk hφ, sub_self])
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hU.measurableSet] with z hz hzU
  exact sub_eq_zero.mp (hz hzU)

/-- An integrable distributional solution has a classical representative. -/
theorem Weak.classical {F} (h : Weak U A b F u) (hU : IsOpen U)
    {lam} (hl : 0 < lam) (hlo : HasLowerEllipticity lam A)
    (hA : IsSmoothCoefficient A) (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hu : IntegrableOn u U) :
    ∃ w, u =ᵐ[volume.restrict U] w ∧ IsScalarC12On w U ∧
      EqOn (scalarParabolicOperator A b w) F U := by
  obtain ⟨w, hs, he⟩ := smooth_rep hU hl hlo hA hb hF hu h
  have hc := isScalarC12On_of_isOpen_contDiffOn_two hU (hs.of_le (by simp))
  have hw : Weak U A b F w := fun φ hφ hk ht =>
    (integral_congr_ae (he.symm.mul EventuallyEq.rfl)).trans (h φ hφ hk ht)
  exact ⟨w, he, hc, hw.equation hU hA hb hF.continuous.continuousOn hc⟩

end HypoellipticAleksandrov.Parabolic.Interior
