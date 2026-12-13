module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.MassRepresentationCoordinates
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundarySolutionRegularity
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceFutureInterior
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ReflectionCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.UniquenessMeasure
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.MassRepresentationApproximationBounds
import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnTimeMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open Parabolic Set

variable {d : ℕ} {lam Lam : ℝ}

section
open MeasureTheory Evolution SectionTwo TheoremA Occupation
/-- A physical C112 homogeneous solution satisfies the actual packed weak equation. -/
theorem mass_classical_homogeneous_weak
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    {D : Set (KineticPoint d)} (hD : IsOpen D)
    (u : KineticPoint d → ℝ) (hu : IsKineticC112On u D)
    (he : ∀ P ∈ D, forwardKineticOperator (ofTimeVelocityCoefficient B) u P = 0) :
    IsWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d)
      (massPhysicalPoint ⁻¹' D) (u ∘ massPhysicalPoint) (fun _ => 0) := by
  let U := massPhysicalPoint ⁻¹' D
  have hU := hD.preimage continuous_massPhysicalPoint
  have hc {f : KineticPoint d → ℝ} (hf : ContinuousOn f D) :=
    hf.comp continuous_massPhysicalPoint.continuousOn (fun _ hx => hx)
  have hV (i : Fin d) :=
    hc ((continuous_apply i).comp_continuousOn hu.continuousOn_kineticVelocityGradient)
  have hZ (i : Fin d) :=
    hc ((continuous_apply i).comp_continuousOn hu.continuousOn_kineticPositionGradient)
  have hH (i j : Fin d) :=
    hc ((continuous_apply i).comp_continuousOn
      ((continuous_apply j).comp_continuousOn hu.continuousOn_kineticVelocityHessian))
  refine ⟨(hc hu.continuousOn).locallyIntegrableOn hU.measurableSet, ?_⟩
  intro ψ hψ hcompact hs
  have hi := Autonomous.integral_transportedAdjoint_of_anisotropic_jets
    (zIndependentCoefficient B) (identityDrift d) (sectionTwoCoefficient_fullBounds lam Lam B hB).1
    (identityDrift_smooth d) (u ∘ massPhysicalPoint)
    (kineticTimeDerivative u ∘ massPhysicalPoint)
    (fun i x => kineticVelocityGradient u (massPhysicalPoint x) i)
    (fun i x => kineticPositionGradient u (massPhysicalPoint x) i)
    (fun i j x => kineticVelocityHessian u (massPhysicalPoint x) j i)
    (hc hu.continuousOn) (hc hu.continuousOn_kineticTimeDerivative) hV hZ hH
    (fun _ hx => mass_time_hasLineDerivAt hu hx)
    (fun i _ hx => mass_velocity_hasLineDerivAt hu hx i)
    (fun i _ hx => mass_position_hasLineDerivAt hu hx i)
    (fun i j _ hx => mass_hessian_hasLineDerivAt hu hx i j) ψ hψ hcompact hs
  refine hi.trans ((setIntegral_eq_zero_of_forall_eq_zero ?_).trans ?_)
  · intro x hx
    have hsum : (∑ i, ∑ j,
        B (timeCoord d x) (diffusedCoord d x) i j *
          kineticVelocityHessian u (massPhysicalPoint x) j i) =
        matrixContraction (B (timeCoord d x) (diffusedCoord d x))
          (kineticVelocityHessian u (massPhysicalPoint x)) := by
      rw [matrixContraction, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [(hB.2.2.2.1 (timeCoord d x) (diffusedCoord d x)).apply i j]
    have hp := he (massPhysicalPoint x) hx
    rw [forwardKineticOperator_apply] at hp
    simp only [zIndependentCoefficient, identityDrift, Function.comp_apply, id_eq]
    rw [hsum]
    change (kineticTimeDerivative u (massPhysicalPoint x) +
      matrixContraction (B (timeCoord d x) (diffusedCoord d x))
        (kineticVelocityHessian u (massPhysicalPoint x)) +
      vecDot (diffusedCoord d x) (kineticPositionGradient u (massPhysicalPoint x))) * ψ x = 0
    have hp' : kineticTimeDerivative u (massPhysicalPoint x) +
        matrixContraction (B (timeCoord d x) (diffusedCoord d x))
          (kineticVelocityHessian u (massPhysicalPoint x)) +
        vecDot (diffusedCoord d x) (kineticPositionGradient u (massPhysicalPoint x)) = 0 := by
      simpa only [ofTimeVelocityCoefficient, massPhysicalPoint, add_right_comm] using! hp
    rw [hp', zero_mul]
  · simp only [zero_mul, integral_zero]

/-- Hörmander upgrades the exact C112 homogeneous class without a second position premise. -/
theorem mass_classical_homogeneous_smooth
    (hH : HormanderHypoellipticityStatement) {d : ℕ} {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    {D : Set (KineticPoint d)} (hD : IsOpen D)
    (u : KineticPoint d → ℝ) (hu : IsKineticC112On u D)
    (he : ∀ P ∈ D, forwardKineticOperator (ofTimeVelocityCoefficient B) u P = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' D) := by
  have hw := mass_classical_homogeneous_weak B hB hD u hu he
  have hset : massPhysicalPoint ⁻¹' D =
      evolutionHomeomorph d ⁻¹' (sectionTwoPoint '' D) := by
    ext x
    constructor
    · intro hx
      exact ⟨massPhysicalPoint x, hx, rfl⟩
    · rintro ⟨P, hP, hEq⟩
      have hp : massPhysicalPoint x = P := congrArg sectionTwoPoint hEq.symm
      change massPhysicalPoint x ∈ D
      rw [hp]
      exact hP
  have hc :=
    hu.continuousOn.comp continuous_massPhysicalPoint.continuousOn (fun _ hx => hx)
  obtain ⟨f, hf, hae⟩ := exists_smooth_representative_transported_source hH hB.1
    (sectionTwoCoefficient_fullBounds lam Lam B hB).1
    (sectionTwoCoefficient_fullBounds lam Lam B hB).2.2
    (identityDrift_smooth d) zero_lt_one (identityDrift_bounds d).2
    (hD.preimage continuous_massPhysicalPoint) hw contDiffOn_const
  have hEq := Measure.eqOn_open_of_ae_eq hae (hD.preimage continuous_massPhysicalPoint)
    hc hf.continuousOn
  have hs := hf.congr (fun x hx => hEq hx)
  apply boundary_native_smooth_to_physical D u
  rwa [← hset]

section
variable {d : ℕ}

/-- Integration by parts for the classical residual of a smooth coefficient. -/
theorem borelCorrector_classical_weak {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    {D : Set (KineticPoint d)} (hD : IsOpen D)
    (u : KineticPoint d → ℝ) (hu : IsKineticC112On u D)
    : IsWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d)
      (massPhysicalPoint ⁻¹' D) (u ∘ massPhysicalPoint)
      (forwardKineticOperator (ofTimeVelocityCoefficient B) u ∘ massPhysicalPoint) := by
  let U := massPhysicalPoint ⁻¹' D
  have hU := hD.preimage continuous_massPhysicalPoint
  have hc {f : KineticPoint d → ℝ} (hf : ContinuousOn f D) :=
    hf.comp continuous_massPhysicalPoint.continuousOn (fun _ hx => hx)
  have hV (i : Fin d) :=
    hc ((continuous_apply i).comp_continuousOn hu.continuousOn_kineticVelocityGradient)
  have hZ (i : Fin d) :=
    hc ((continuous_apply i).comp_continuousOn hu.continuousOn_kineticPositionGradient)
  have hH (i j : Fin d) :=
    hc ((continuous_apply i).comp_continuousOn
      ((continuous_apply j).comp_continuousOn hu.continuousOn_kineticVelocityHessian))
  refine ⟨(hc hu.continuousOn).locallyIntegrableOn hU.measurableSet, ?_⟩
  intro ψ hψ hcompact hs
  have hi := Autonomous.integral_transportedAdjoint_of_anisotropic_jets
    (zIndependentCoefficient B) (identityDrift d) (sectionTwoCoefficient_fullBounds lam Lam B hB).1
    (identityDrift_smooth d) (u ∘ massPhysicalPoint)
    (kineticTimeDerivative u ∘ massPhysicalPoint)
    (fun i x => kineticVelocityGradient u (massPhysicalPoint x) i)
    (fun i x => kineticPositionGradient u (massPhysicalPoint x) i)
    (fun i j x => kineticVelocityHessian u (massPhysicalPoint x) j i)
    (hc hu.continuousOn) (hc hu.continuousOn_kineticTimeDerivative) hV hZ hH
    (fun _ hx => mass_time_hasLineDerivAt hu hx)
    (fun i _ hx => mass_velocity_hasLineDerivAt hu hx i)
    (fun i _ hx => mass_position_hasLineDerivAt hu hx i)
    (fun i j _ hx => mass_hessian_hasLineDerivAt hu hx i j) ψ hψ hcompact hs
  refine hi.trans (setIntegral_congr_fun hU.measurableSet ?_)
  intro x hx
  have hsum : (∑ i, ∑ j,
      B (timeCoord d x) (diffusedCoord d x) i j *
        kineticVelocityHessian u (massPhysicalPoint x) j i) =
      matrixContraction (B (timeCoord d x) (diffusedCoord d x))
        (kineticVelocityHessian u (massPhysicalPoint x)) := by
    rw [matrixContraction, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(hB.2.2.2.1 (timeCoord d x) (diffusedCoord d x)).apply i j]
  simp only [zIndependentCoefficient, identityDrift, Function.comp_apply, id_eq]
  rw [hsum]
  simp only [forwardKineticOperator_apply, ofTimeVelocityCoefficient, massPhysicalPoint]
  simp only [vecDot]
  ring

/-- The physical whole-space signed potential, with the required coordinate swap. -/
def borelCorrectorPotential
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (T : ℝ) (F : KineticPoint d → ℝ) (P : KineticPoint d) : ℝ :=
  duhamelPotential K T (F ∘ sectionTwoPoint) (sectionTwoPoint P)

/-- Bounded whole-space physical sources satisfy the signed weak equation. -/
theorem borelCorrectorPotential_weak {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
      MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
    (T : ℝ) (F : KineticPoint d → ℝ) (hF : Measurable F)
    (M : ℝ) (hM : 0 ≤ M) (hFb : ∀ P, |F P| ≤ M) :
    IsKineticWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d)
      (evolutionPastOpenCylinder (wholeSpace d) (fun _ => (0 : Vec d)) T)
      (borelCorrectorPotential K T F ∘ sectionTwoPoint)
      (fun Q => -F (sectionTwoPoint Q)) := by
  have heq : borelCorrectorPotential K T F ∘ sectionTwoPoint =
      duhamelPotential K T (F ∘ sectionTwoPoint) := by
    funext Q
    simp only [borelCorrectorPotential, Function.comp_apply]
    rw [sectionTwoPoint_involutive Q]
  rw [heq]
  obtain ⟨hsm, hsym, _⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  exact duhamel_bounded_isKineticWeakTransportedSolution (wholeSpace_admissible d)
    MeasurableSet.univ continuous_const (zIndependentCoefficient B) (identityDrift d)
    S K hreal hsm hsym (identityDrift_smooth d) (F ∘ sectionTwoPoint)
    (hF.comp (continuous_sectionTwoPoint d).measurable) M hM (fun Q => hFb _) T

private theorem corrector_integrable_mul_test {D : Set (EvolutionVec d)}
    {u ψ : EvolutionVec d → ℝ} (hu : LocallyIntegrableOn u D volume)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ D) :
    IntegrableOn (fun x => u x * ψ x) D volume := by
  have hi := hu.integrableOn_compact_subset hs hc.isCompact
  have hm := hi.mul_continuousOn hψ.continuousOn hc.isCompact
  have hg : Integrable (fun x => u x * ψ x) volume := by
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp hm
    intro x hx
    exact tsupport_mul_subset_right (subset_closure hx)
  exact hg.integrableOn

/-- Opposite genuine weak sources cancel; this is internal weak-equation calculus. -/
theorem borelCorrector_weak_cancel
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (hB : IsSmoothFullKineticCoefficient B) (hb : IsSmoothDrift b)
    (D : Set (EvolutionVec d)) (u w f : EvolutionVec d → ℝ)
    (hu : IsWeakTransportedSolution B b D u f)
    (hw : IsWeakTransportedSolution B b D w (fun x => -f x)) :
    IsWeakTransportedSolution B b D (fun x => u x + w x) (fun _ => 0) := by
  refine ⟨hu.1.add hw.1, ?_⟩
  intro ψ hψ hc hs
  have ha := (contDiff_transportedAdjoint hB hb hψ).continuous
  have hac := hasCompactSupport_transportedAdjoint (B := B) (b := b) hc
  have has : tsupport (transportedAdjoint B b ψ) ⊆ D :=
    (fun x hx => hs (boundedSourceAdjoint_support ψ hx))
  have hiu := corrector_integrable_mul_test hu.1 ha hac has
  have hiw := corrector_integrable_mul_test hw.1 ha hac has
  simp only [add_mul]
  rw [integral_add hiu hiw, hu.2 ψ hψ hc hs, hw.2 ψ hψ hc hs]
  simp only [neg_mul, integral_neg, add_neg_cancel, zero_mul, integral_zero]
end

end

section
open MeasureTheory SectionTwo
open scoped Topology Matrix.Norms.Elementwise
section
variable {d : ℕ}

/-- Compact interior sets have a compact collar and a physical smooth cutoff. -/
theorem exists_borelCorrector_cutoff {D K : Set (KineticPoint d)}
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ (O : Set (KineticPoint d)) (χ : KineticPoint d → ℝ),
      IsOpen O ∧ K ⊆ O ∧ closure O ⊆ D ∧ IsCompact (closure O) ∧
      ContDiff ℝ (⊤ : ℕ∞) (χ ∘ (KineticPoint.equivProd d).symm) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ P, 0 ≤ χ P ∧ χ P ≤ 1) ∧ (∀ P ∈ closure O, χ P = 1) := by
  let e := KineticPoint.homeomorphProd d
  obtain ⟨V, hV, hKV, hVD, hVc⟩ := exists_open_between_and_isCompact_closure
    (hK.image e.continuous) (e.isOpenMap _ hD) (image_mono hKD)
  obtain ⟨φ, hφ, hφc, hφD, hφb, hφone⟩ := SectionTwo.exists_smooth_cutoff
    hVc (e.isOpenMap _ hD) hVD
  let O := e ⁻¹' V
  let χ := φ ∘ e
  have hclosure :=
    e.preimage_closure V |>.symm
  refine ⟨O, χ, hV.preimage e.continuous, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    exact hKV (mem_image_of_mem e hP)
  · rw [hclosure]
    intro P hP
    obtain ⟨Q, hQ, hQP⟩ := hVD hP
    exact e.injective hQP ▸ hQ
  · rw [hclosure]
    exact e.isCompact_preimage.mpr hVc
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q => φ (e ((KineticPoint.equivProd d).symm q)))
      at hφ ⊢
    simpa using hφ
  · exact hφc.comp_homeomorph e
  · have hts : tsupport χ = e ⁻¹' tsupport φ := tsupport_comp_eq_preimage φ e
    rw [hts]
    intro P hP
    obtain ⟨Q, hQ, hQP⟩ := hφD hP
    exact e.injective hQP ▸ hQ
  · exact fun P => hφb (e P)
  · intro P hP
    exact hφone (e P) (by rwa [hclosure] at hP)

/-- Multiplication by a cutoff supported in the domain gives a globally continuous function. -/
theorem borelCorrector_cutoff_continuous {D : Set (KineticPoint d)}
    (hD : IsOpen D) (χ f : KineticPoint d → ℝ) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ D) (hf : ContinuousOn f D) :
    Continuous (fun P => χ P * f P) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  by_cases hP : P ∈ D
  · exact (hχ.continuousAt.mul (hf.continuousAt (hD.mem_nhds hP)))
  · have hn : P ∉ tsupport χ := fun h => hP (hs h)
    have hz : (fun Q => χ Q * f Q) =ᶠ[𝓝 P] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with Q hQ
      rw [image_eq_zero_of_notMem_tsupport hQ, zero_mul]
    exact continuousAt_const.congr hz.symm

/-- The actual cutoff source uses the smooth coefficient's classical residual. -/
def borelCorrectorSource (χ : KineticPoint d → ℝ)
    (B : CoefficientField d) (U : KineticPoint d → ℝ) (P : KineticPoint d) : ℝ :=
  χ P * forwardKineticOperator (ofTimeVelocityCoefficient B) U P

/-- C112 jets make each cutoff residual continuous and compactly supported. -/
theorem borelCorrectorSource_continuous_compact {D : Set (KineticPoint d)}
    (hD : IsOpen D) (χ : KineticPoint d → ℝ) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hs : tsupport χ ⊆ D)
    (B : CoefficientField d) (hB : IsSmoothCoefficient B)
    (U : KineticPoint d → ℝ) (hu : IsKineticC112On U D) :
    Continuous (borelCorrectorSource χ B U) ∧
      HasCompactSupport (borelCorrectorSource χ B U) := by
  refine ⟨borelCorrector_cutoff_continuous hD χ _ hχ hs ?_, hχc.mul_right⟩
  exact continuousOn_forwardKineticOperator hu (ofTimeVelocityCoefficient B)
    (hB.continuous.comp (continuous_time.prodMk continuous_velocity)).continuousOn

/-- The forward operator change is exactly the coefficient-Hessian contraction. -/
theorem borelCorrector_operator_sub (B A : CoefficientField d)
    (U : KineticPoint d → ℝ) (P : KineticPoint d) :
    forwardKineticOperator (ofTimeVelocityCoefficient B) U P -
      forwardKineticOperator (ofTimeVelocityCoefficient A) U P =
      matrixContraction (B P.time P.velocity - A P.time P.velocity)
        (kineticVelocityHessian U P) := by
  simp only [forwardKineticOperator_apply, ofTimeVelocityCoefficient, matrixContraction,
    Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring
end

end

section
open MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.Elementwise
/-- The cutoff residual vanishes in each finite Lp norm under coefficient mollification. -/
theorem borelCorrectorSource_norm_tendsto
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : CoefficientField d) (hA : IsBorelCoefficient A)
    (hlo : HasLowerEllipticityAE lam A) (hhi : HasUpperEllipticityAE Lam A)
    (B : ℕ → CoefficientField d)
    (hB : ∀ j, IsSmoothCoefficient (B j) ∧ IsSymmetricCoefficient (B j) ∧
      HasLowerEllipticity lam (B j) ∧ HasUpperEllipticity Lam (B j))
    (hconv : ∀ᵐ z ∂(volume : Measure (ℝ × Vec d)),
      Tendsto (fun j => coefficientAt (B j) z) atTop (𝓝 (coefficientAt A z)))
    {D : Set (KineticPoint d)} (hD : IsOpen D)
    (U : KineticPoint d → ℝ) (hu : IsKineticC112On U D)
    (he : ∀ᵐ P ∂volume.restrict D,
      forwardKineticOperator (ofTimeVelocityCoefficient A) U P = 0)
    (χ : KineticPoint d → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ D) (hχb : ∀ P, 0 ≤ χ P ∧ χ P ≤ 1)
    {p : ℝ} (hp : 0 < p) :
    (∀ j, MemLp (borelCorrectorSource χ (B j) U) (ENNReal.ofReal p) volume) ∧
    Tendsto (fun j => (eLpNorm (borelCorrectorSource χ (B j) U)
      (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0) := by
  let K := tsupport χ
  have hK := hχc
  have hhm :=
    hu.continuousOn_kineticVelocityHessian.mono hs
  obtain ⟨_, hErr, hErr0⟩ := borel_inner_error hlam hLam A hA hlo hhi
    B hB hconv K hK (kineticVelocityHessian U) hhm hp
  have hEq j : K.indicator (borelCorrectorSource χ (B j) U) =
      borelCorrectorSource χ (B j) U := by
    apply indicator_eq_self.mpr
    intro P hP
    exact subset_tsupport χ (by
      intro hz
      apply hP
      simp only [borelCorrectorSource, hz, zero_mul])
  have hnorm j : eLpNorm (borelCorrectorSource χ (B j) U) (ENNReal.ofReal p) volume =
      eLpNorm (borelCorrectorSource χ (B j) U) (ENNReal.ofReal p) (volume.restrict K) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet, hEq j]
  have hb j : ∀ᵐ P ∂volume.restrict K,
      ‖borelCorrectorSource χ (B j) U P‖ ≤ ‖borelCoefficientError (B j) A
        (kineticVelocityHessian U) P‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs he] with P hP
    have hop := borelCorrector_operator_sub (B j) A U P
    rw [hP, sub_zero] at hop
    simp only [borelCorrectorSource, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hχb P).1, hop, borelCoefficientError, abs_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχb P).2
  have hmem j : MemLp (borelCorrectorSource χ (B j) U) (ENNReal.ofReal p)
      (volume.restrict K) := by
    have hc := (borelCorrectorSource_continuous_compact hD χ hχ hχc hs
      (B j) (hB j).1 U hu).1
    exact (hErr j).of_le hc.measurable.aestronglyMeasurable.restrict (hb j)
  have hbound j : (eLpNorm (borelCorrectorSource χ (B j) U)
      (ENNReal.ofReal p) volume).toReal ≤
      (eLpNorm (borelCoefficientError (B j) A (kineticVelocityHessian U))
        (ENNReal.ofReal p) (volume.restrict K)).toReal := by
    rw [hnorm j]
    exact ENNReal.toReal_mono (hErr j).eLpNorm_ne_top
      (eLpNorm_mono_ae (hmem j).aestronglyMeasurable (hb j))
  refine ⟨fun j => ?_, ?_⟩
  · have hm := (memLp_indicator_iff_restrict hK.measurableSet).mpr (hmem j)
    rwa [hEq j] at hm
  · exact squeeze_zero (fun j => ENNReal.toReal_nonneg) hbound hErr0
end

section
open MeasureTheory Evolution SectionTwo TheoremA Occupation
section
variable {d : ℕ}

/-- Integration by parts for the classical residual of a smooth coefficient. -/
theorem localRepresentation_classical_weak {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    {D : Set (KineticPoint d)} (hD : IsOpen D)
    (u : KineticPoint d → ℝ) (hu : IsKineticC112On u D)
    : IsWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d)
      (massPhysicalPoint ⁻¹' D) (u ∘ massPhysicalPoint)
      (forwardKineticOperator (ofTimeVelocityCoefficient B) u ∘ massPhysicalPoint) := by
  let U := massPhysicalPoint ⁻¹' D
  have hU := hD.preimage continuous_massPhysicalPoint
  have hc {f : KineticPoint d → ℝ} (hf : ContinuousOn f D) :=
    hf.comp continuous_massPhysicalPoint.continuousOn (fun _ hx => hx)
  have hV (i : Fin d) :=
    hc ((continuous_apply i).comp_continuousOn hu.continuousOn_kineticVelocityGradient)
  have hZ (i : Fin d) :=
    hc ((continuous_apply i).comp_continuousOn hu.continuousOn_kineticPositionGradient)
  have hH (i j : Fin d) :=
    hc ((continuous_apply i).comp_continuousOn
      ((continuous_apply j).comp_continuousOn hu.continuousOn_kineticVelocityHessian))
  refine ⟨(hc hu.continuousOn).locallyIntegrableOn hU.measurableSet, ?_⟩
  intro ψ hψ hcompact hs
  have hi := Autonomous.integral_transportedAdjoint_of_anisotropic_jets
    (zIndependentCoefficient B) (identityDrift d) (sectionTwoCoefficient_fullBounds lam Lam B hB).1
    (identityDrift_smooth d) (u ∘ massPhysicalPoint)
    (kineticTimeDerivative u ∘ massPhysicalPoint)
    (fun i x => kineticVelocityGradient u (massPhysicalPoint x) i)
    (fun i x => kineticPositionGradient u (massPhysicalPoint x) i)
    (fun i j x => kineticVelocityHessian u (massPhysicalPoint x) j i)
    (hc hu.continuousOn) (hc hu.continuousOn_kineticTimeDerivative) hV hZ hH
    (fun _ hx => mass_time_hasLineDerivAt hu hx)
    (fun i _ hx => mass_velocity_hasLineDerivAt hu hx i)
    (fun i _ hx => mass_position_hasLineDerivAt hu hx i)
    (fun i j _ hx => mass_hessian_hasLineDerivAt hu hx i j) ψ hψ hcompact hs
  refine hi.trans (setIntegral_congr_fun hU.measurableSet ?_)
  intro x hx
  have hsum : (∑ i, ∑ j,
      B (timeCoord d x) (diffusedCoord d x) i j *
        kineticVelocityHessian u (massPhysicalPoint x) j i) =
      matrixContraction (B (timeCoord d x) (diffusedCoord d x))
        (kineticVelocityHessian u (massPhysicalPoint x)) := by
    rw [matrixContraction, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(hB.2.2.2.1 (timeCoord d x) (diffusedCoord d x)).apply i j]
  simp only [zIndependentCoefficient, identityDrift, Function.comp_apply, id_eq]
  rw [hsum]
  simp only [forwardKineticOperator_apply, ofTimeVelocityCoefficient, massPhysicalPoint]
  simp only [vecDot]
  ring

private theorem localRepresentation_integrable_mul_test {D : Set (EvolutionVec d)}
    {u ψ : EvolutionVec d → ℝ} (hu : LocallyIntegrableOn u D volume)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ D) :
    IntegrableOn (fun x => u x * ψ x) D volume := by
  have hi := hu.integrableOn_compact_subset hs hc.isCompact
  have hm := hi.mul_continuousOn hψ.continuousOn hc.isCompact
  have hg : Integrable (fun x => u x * ψ x) volume := by
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp hm
    intro x hx
    exact tsupport_mul_subset_right (subset_closure hx)
  exact hg.integrableOn

/-- Opposite genuine weak sources cancel; this is internal weak-equation calculus. -/
theorem localRepresentation_weak_cancel
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (hB : IsSmoothFullKineticCoefficient B) (hb : IsSmoothDrift b)
    (D : Set (EvolutionVec d)) (u w f : EvolutionVec d → ℝ)
    (hu : IsWeakTransportedSolution B b D u f)
    (hw : IsWeakTransportedSolution B b D w (fun x => -f x)) :
    IsWeakTransportedSolution B b D (fun x => u x + w x) (fun _ => 0) := by
  refine ⟨hu.1.add hw.1, ?_⟩
  intro ψ hψ hc hs
  have ha := (contDiff_transportedAdjoint hB hb hψ).continuous
  have hac := hasCompactSupport_transportedAdjoint (B := B) (b := b) hc
  have has : tsupport (transportedAdjoint B b ψ) ⊆ D :=
    (fun x hx => hs (boundedSourceAdjoint_support ψ hx))
  have hiu := localRepresentation_integrable_mul_test hu.1 ha hac has
  have hiw := localRepresentation_integrable_mul_test hw.1 ha hac has
  simp only [add_mul]
  rw [integral_add hiu hiw, hu.2 ψ hψ hc hs, hw.2 ψ hψ hc hs]
  simp only [neg_mul, integral_neg, add_neg_cancel, zero_mul, integral_zero]
end

end

/-- Absolute weighted trace error bounds the difference of two actual homogeneous solutions. -/
theorem mass_homogeneous_abs_weighted
    (B : CoefficientField d) (hB : SectionTwo.IsSectionTwoCoefficient lam Lam B)
    (a T : ℝ) (haT : a < T) (v₀ : Vec d) (R : ℝ)
    (u v : KineticPoint d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' localStrip a T v₀ R))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' localStrip a T v₀ R))
    (heu : ∀ P ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) u P = 0)
    (hev : ∀ P ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) v P = 0)
    (hcu : ContinuousOn u (localClosedStrip a T v₀ R))
    (hcv : ContinuousOn v (localClosedStrip a T v₀ R))
    (hbu : ∃ M : ℝ, ∀ P ∈ localClosedStrip a T v₀ R, |u P| ≤ M)
    (hbv : ∃ M : ℝ, ∀ P ∈ localClosedStrip a T v₀ R, |v P| ≤ M)
    (ε : ℝ) (hε : 0 ≤ ε)
    (htr : ∀ P ∈ localTrace a T v₀ R, |u P - v P| ≤ ε * massGrowthBarrier Lam T P) :
    ∀ P ∈ localClosedStrip a T v₀ R, |u P - v P| ≤ ε * massGrowthBarrier Lam T P := by
  obtain ⟨M, hM⟩ := hbu
  obtain ⟨N, hN⟩ := hbv
  have hf : ∀ P ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) (fun Q => u Q - v Q) P = 0 := by
    intro P hP
    rw [cone_forward_sub B (isOpen_localStrip a T v₀ R) u v hu hv P hP,
      heu P hP, hev P hP, sub_self]
  have hg : ∀ P ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) (fun Q => v Q - u Q) P = 0 := by
    intro P hP
    rw [cone_forward_sub B (isOpen_localStrip a T v₀ R) v u hv hu P hP,
      hev P hP, heu P hP, sub_self]
  have h₁ := mass_weighted_trace_bound B hB a T haT v₀ R (fun P => u P - v P)
    (hu.sub hv) hf (hcu.sub hcv)
    ⟨M + N, fun P hP => (abs_sub _ _).trans (add_le_add (hM P hP) (hN P hP))⟩
    ε hε (fun P hP => (le_abs_self _).trans (htr P hP))
  have h₂ := mass_weighted_trace_bound B hB a T haT v₀ R (fun P => v P - u P)
    (hv.sub hu) hg (hcv.sub hcu)
    ⟨N + M, fun P hP => (abs_sub _ _).trans (add_le_add (hN P hP) (hM P hP))⟩
    ε hε (fun P hP => by
      have hh := htr P hP
      rw [abs_sub_comm] at hh
      exact (le_abs_self _).trans hh)
  intro P hP
  apply abs_le.mpr
  constructor
  · have hh := h₂ P hP
    linarith only [hh]
  · exact h₁ P hP

section
open MeasureTheory Filter SectionTwo
open scoped Topology
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- The actual exit measure represents bounded physical C112 homogeneous solutions. -/
theorem ballExit_represents (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (u : KineticPoint d → ℝ)
    (hUc : ContinuousOn u (localClosedStrip P.1.time T.1 v₀ R))
    (hUs : IsKineticC112On u (localStrip P.1.time T.1 v₀ R))
    (hUb : ∃ M : ℝ, ∀ Q ∈ localClosedStrip P.1.time T.1 v₀ R, |u Q| ≤ M)
    (hUe : ∀ Q ∈ localStrip P.1.time T.1 v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) u Q = 0) :
    u P.1 = ∫ Q, u Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T := by
  let μ := ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T
  have hp : P.1 ∈ localClosedStrip P.1.time T.1 v₀ R :=
    ⟨le_rfl, T.2.le, subset_closure P.2⟩
  obtain ⟨M, hM⟩ := hUb
  have hMn := (abs_nonneg (u P.1)).trans (hM P.1 hp)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let L (n : ℕ) := (2 * M + 1) * ((n : ℝ) + 1) + 1 + (n : ℝ)
  have hn (n : ℕ) := mass_aperture_size M hMn n
  choose F hFb hFc using fun n => exists_mass_trace_probe P.1.time T.1 v₀ hR u hUc
    M hMn hM (L n) (ε n) (hn n).1
  let φ (n : ℕ) := boundaryProbePhysical (F n)
  let E (n : ℕ) := ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 (φ n)
  have hφs (n : ℕ) := (boundaryProbePhysical_regular (F n)).1
  have hφc (n : ℕ) := (boundaryProbePhysical_regular (F n)).2.2
  have hEs (n : ℕ) := ballBoundarySolution_smooth_traces hH hLE hd hlam hLam B hB v₀ hR
    P.1.time T.1 T.2 (φ n) (hφs n) (hφc n)
  have hus := mass_classical_homogeneous_smooth hH B hB
    (isOpen_localStrip P.1.time T.1 v₀ R) u hUs hUe
  have hweight (n : ℕ) :=
    mass_trace_probe_weighted Lam P.1.time T.1 v₀ R u (φ n) M (L n) (ε n)
      (hn n).1.le hM (hFb n) (hFc n) (hn n).2.2.1 (hn n).2.2.2.2
  have hval (n : ℕ) : |E n P.1 - u P.1| ≤ ε n * massGrowthBarrier Lam T.1 P.1 := by
    have hm := mass_homogeneous_abs_weighted B hB P.1.time T.1 T.2 v₀ R
      u (E n) hus (hEs n).1 hUe (hEs n).2.1 hUc (hEs n).2.2.1
      ⟨M, hM⟩ (ballBoundarySolution_bounded hH hLE hd hlam hLam B hB v₀ hR
        P.1.time T.1 T.2 (φ n) (hφs n) (hφc n)) (ε n) (hn n).1.le
      (fun Q hQ => by
        dsimp only [E]
        rw [(hEs n).2.2.2 hQ, abs_sub_comm]
        exact hweight n Q (localTrace_subset_closed T.2.le v₀ R hQ)) P.1 hp
    simpa only [abs_sub_comm] using hm
  have he0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hvalLim : Tendsto (fun n => E n P.1) atTop (𝓝 (u P.1)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs, abs_abs] using hval n)
      (by simpa only [mul_zero, zero_mul] using he0.mul_const (massGrowthBarrier Lam T.1 P.1))
  have hμ := ballExitRaw_ae_trace hH hLE hd hlam hLam B hB v₀ hR P T
  have hintLim : Tendsto (fun n => ∫ Q, φ n Q ∂μ) atTop (𝓝 (∫ Q, u Q ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M + 1)
    · intro n
      exact (boundaryProbePhysical_regular (F n)).2.1.measurable.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply Eventually.of_forall
      intro Q
      rw [Real.norm_eq_abs]
      exact (hFb n Q).trans (add_le_add_right (hn n).2.1 M)
    · filter_upwards [hμ] with Q hQ
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero_norm' ?_ he0
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖Q.position‖] with n hq
      simp only [Real.norm_eq_abs, abs_abs]
      exact hFc n Q (localTrace_subset_closed T.2.le v₀ R hQ)
        (hq.trans (hn n).2.2.2.1)
  have hid (n : ℕ) :=
    (ballExitRaw_spec hH hLE hd hlam hLam B hB v₀ hR P T).2.2 _ (hφs n) (hφc n)
  exact tendsto_nhds_unique hvalLim (hintLim.congr (fun n => hid n))
end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
