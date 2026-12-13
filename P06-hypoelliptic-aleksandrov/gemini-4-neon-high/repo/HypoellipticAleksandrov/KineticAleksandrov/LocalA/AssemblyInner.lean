module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.MassRepresentation
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceBarrierMeasure
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimate
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Fourier
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateDensity
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundaryFunctional
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ReflectionCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SmoothLocalStatement
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BorelDerivativeLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.OscillationContractionGeometry
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.Assembly
import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.EvolutionConclusionConsumers
import HypoellipticAleksandrov.KineticAleksandrov.Occupation.Occupation
import HypoellipticAleksandrov.KineticAleksandrov.Decay.UnitBlock
import HypoellipticAleksandrov.KineticAleksandrov.Decay.FourierDecay
import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourier
import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE Real
open MeasureTheory Parabolic Set
open scoped Matrix.Norms.Elementwise Topology

section
open SectionTwo TheoremA Evolution Green Filter
open scoped ENNReal
/-- The absolute signed physical potential is bounded by the potential of its absolute source. -/
theorem borelCorrectorPotential_abs_le {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (T : ℝ) (F : KineticPoint d → ℝ) (hF : Measurable F)
    (M : ℝ) (hM : 0 ≤ M) (hFb : ∀ P, |F P| ≤ M) (P : KineticPoint d) :
    |borelCorrectorPotential K T F P| ≤
      borelCorrectorPotential K T (fun Q => |F Q|) P := by
  let g := F ∘ sectionTwoPoint
  have hgm := hF.comp (continuous_sectionTwoPoint d).measurable
  have hgb : ∀ Q, |g Q| ≤ M := fun Q => hFb _
  have hi := integrableOn_duhamelIntegrand_bounded K MeasurableSet.univ continuous_const
    g hgm M hM hgb (sectionTwoPoint P) T
  have hia := integrableOn_duhamelIntegrand_bounded K MeasurableSet.univ continuous_const
    (fun Q => |g Q|) (by simpa only [norm_eq_abs] using hgm.norm) M hM
    (fun Q => by rw [abs_abs]; exact hgb Q) (sectionTwoPoint P) T
  have hb : ∀ r, |duhamelIntegrand K g (sectionTwoPoint P) r| ≤
      duhamelIntegrand K (fun Q => |g Q|) (sectionTwoPoint P) r := by
    intro r
    unfold duhamelIntegrand
    split
    · unfold duhamelSourceIntegral
      simpa using norm_integral_le_integral_norm
        (fun w : EvolutionAmbientState d => g ⟨r, w.1, w.2⟩)
    · simp only [abs_zero, le_refl]
  change |∫ r in Ioc P.time T, duhamelIntegrand K g (sectionTwoPoint P) r| ≤ _
  have hn : |∫ r in Ioc P.time T, duhamelIntegrand K g (sectionTwoPoint P) r| ≤
      ∫ r in Ioc P.time T, |duhamelIntegrand K g (sectionTwoPoint P) r| := by
    simpa using norm_integral_le_integral_norm
      (fun r => duhamelIntegrand K g (sectionTwoPoint P) r)
  exact hn.trans (integral_mono
    (by simpa only [norm_eq_abs, sectionTwoPoint] using hi.norm)
    (by simpa only [IntegrableOn, sectionTwoPoint, g, Function.comp_def] using hia) hb)

/-- The three analytic hypotheses give a coefficient-uniform bound for signed compact sources. -/
theorem borelCorrectorPotential_uniform_bound
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) (lam Lam p : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 2 * (d : ℝ) + 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : CoefficientField d),
      IsSectionTwoCoefficient lam Lam B →
      ∀ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
        (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))),
      RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
        MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K →
      ∀ (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R),
      ∀ (F : KineticPoint d → ℝ), Continuous F → HasCompactSupport F →
        tsupport F ⊆ forwardCylinder Z₀ R hR →
        MemLp F (ENNReal.ofReal p) volume →
      ∀ P ∈ forwardCylinder Z₀ R hR,
        |borelCorrectorPotential K (Z₀.time + R ^ 2) F P| ≤
          C * R ^ (2 - (4 * (d : ℝ) + 2) / p) *
            (eLpNorm F (ENNReal.ofReal p) volume).toReal := by
  have hEv := exists_terminalEvolution_of_classical hLE hH
  have hIter := SectionTwo.iterationEvolutionStatement_of_conclusion hEv
  have hOcc := Occupation.parabolicOccupationFamily_holds
    (SectionTwo.occupationEvolutionStatement_of_conclusion hEv) hH hd lam Lam hlam hLam
  have hBlock := Decay.unit_frequency_block_W hIter d hd lam Lam hlam hLam
  have hDecay := Decay.fourierDecayFamily_of_unitBlock d hd lam Lam hlam hLam hIter hBlock
  obtain ⟨C, hC, hgreen⟩ := green_density_bound_of_slabFourierBounds hd lam Lam p
    hlam hLam hp (Green.slabFourierBounds_of_occupation_decay hd lam Lam hOcc hDecay)
  have hp1 : 1 < p := by have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  let q := p / (p - 1)
  have hq : 1 < q := by
    dsimp only [q]
    rw [lt_div_iff₀ (by linarith : 0 < p - 1)]
    linarith
  have hqp := (HolderConjugate.conjExponent hp1).symm
  refine ⟨C, hC, ?_⟩
  intro B hB S K hreal Z₀ R hR F hF hFc hFs hFLp P hP
  let Q := forwardCylinder Z₀ R hR
  let Γ := cylinderGreenMeasure K Z₀ R hR P
  let a := 2 - (4 * (d : ℝ) + 2) / p
  have ht := hP.2.1
  let GP := greenMeasure K P.time (ENNReal.ofReal (remainingTime Z₀ P R))
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)) (Measure.dirac (kineticStartState d P))
  have hGP := greenMeasure_spec K P.time _
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)) (Measure.dirac (kineticStartState d P))
  let A := kineticReflectedCoefficient B
  have hBs : IsSmoothCoefficient B := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact (hB.2.2.1 i j).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk
        (contDiff_const (c := (0 : Vec d)))))
  have hAs := isSmoothCoefficient_kineticReflectedCoefficient B hBs
  have hAreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
      MeasurableSet.univ (zIndependentCoefficient (kineticReflectedCoefficient A))
      (identityDrift d) S K := by
    have hBB : kineticReflectedCoefficient A = B := by
      funext t v
      simp only [A, kineticReflectedCoefficient, neg_neg]
    rw [hBB]
    exact hreal
  have hgreenB := hgreen (kineticReflection Z₀) R hR A hAs
    (isSymmetricCoefficient_kineticReflectedCoefficient B hB.2.2.2.1)
    (fun t v => hB.2.2.2.2.1 (-t) v) (fun t v => hB.2.2.2.2.2 (-t) v)
    S K hAreal
  rw [kineticReflection_involutive Z₀] at hgreenB
  obtain ⟨G, hG, hden, hn, hscale⟩ := hgreenB P hP GP hGP
  have hnorm : eLpNorm G (ENNReal.ofReal q) (volume.restrict Q) ≤
      ENNReal.ofReal (C * R ^ a) := by
    exact hn.trans (ENNReal.ofReal_le_ofReal hscale)
  have hden' : Γ = (volume.restrict Q).withDensity G := by
    dsimp only [Γ, cylinderGreenMeasure]
    rw [dite_eq_left ht]
    exact hden
  obtain ⟨g, hgm, hgn, hgd, hgb, hgLp⟩ := real_density_of_eLpNorm_bound
    (volume.restrict Q) Γ G hG hden' q (C * R ^ a) (lt_trans zero_lt_one hq)
    (mul_nonneg hC (rpow_nonneg hR.le _)) hnorm
  have habs : MemLp (fun Q => |F Q|) (ENNReal.ofReal p) (volume.restrict Q) := by
    simpa only [norm_eq_abs] using hFLp.norm.restrict Q
  have hpair := abp_potential_holder (volume.restrict Q) Γ g (fun Q => |F Q|) hqp
    hgm hgn (Eventually.of_forall fun Q => abs_nonneg (F Q)) hgd hgLp habs hgb
  have hsabs : tsupport (fun Q => |F Q|) ⊆ forwardCylinder Z₀ R hR := by
    apply Subset.trans _ hFs
    apply closure_mono
    intro P hP
    exact abs_ne_zero.mp hP
  have heq := integral_cylinderGreenMeasure K Z₀ R hR (fun Q => |F Q|)
    (fun Q => abs_nonneg _) hF.abs hFc.abs hsabs P ht
  obtain ⟨M, hM⟩ := hFc.exists_bound_of_continuous hF
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hFb : ∀ Q, |F Q| ≤ max M 0 := fun Q => (hM Q).trans (le_max_left _ _)
  have hfirst := borelCorrectorPotential_abs_le K (Z₀.time + R ^ 2) F hF.measurable
    (max M 0) hM0 hFb P
  have hlast : (eLpNorm (fun Q => |F Q|) (ENNReal.ofReal p)
      (volume.restrict Q)).toReal ≤ (eLpNorm F (ENNReal.ofReal p) volume).toReal := by
    rw [funext fun Q =>
      (norm_eq_abs _).symm, eLpNorm_norm F hFLp.aestronglyMeasurable.restrict]
    exact ENNReal.toReal_mono hFLp.eLpNorm_ne_top (eLpNorm_mono_measure F Measure.restrict_le_self)
  exact hfirst.trans (by
    change borelCorrectorPotential K (Z₀.time + R ^ 2) (fun Q => |F Q|) P ≤ _
    change duhamelPotential K _ _ _ ≤ _
    rw [← heq]
    exact hpair.trans (mul_le_mul_of_nonneg_left hlast
      (mul_nonneg hC (rpow_nonneg hR.le _))))
end

section
open SectionTwo TheoremA Evolution Occupation
/-- Correct the actual classical residual by the signed whole-space source integral. -/
def borelCorrectedFunction {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (T : ℝ) (χ : KineticPoint d → ℝ) (B : CoefficientField d)
    (U : KineticPoint d → ℝ) (P : KineticPoint d) : ℝ :=
  U P + borelCorrectorPotential K T (borelCorrectorSource χ B U) P

/-- The literal correction is smooth and homogeneous where the cutoff equals one. -/
theorem borelCorrectedFunction_smooth_homogeneous
    (hH : HormanderHypoellipticityStatement) {d : ℕ} {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (hBs : IsSmoothCoefficient B)
    (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
      MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
    (T : ℝ) (D O : Set (KineticPoint d)) (hD : IsOpen D) (hO : IsOpen O)
    (hOD : O ⊆ D) (hDt : ∀ P ∈ D, P.time < T)
    (U : KineticPoint d → ℝ) (hu : IsKineticC112On U D)
    (χ : KineticPoint d → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ D) (hχone : ∀ P ∈ O, χ P = 1) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (borelCorrectedFunction K T χ B U ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' O) ∧
      ∀ P ∈ O, forwardKineticOperator (ofTimeVelocityCoefficient B)
        (borelCorrectedFunction K T χ B U) P = 0 := by
  let F := borelCorrectorSource χ B U
  let W := borelCorrectorPotential K T F
  let J := borelCorrectedFunction K T χ B U
  let O' := sectionTwoPoint '' O
  let V := massPhysicalPoint ⁻¹' O
  obtain ⟨hFc, hFcompact⟩ := borelCorrectorSource_continuous_compact
    hD χ hχ hχc hχD B hBs U hu
  obtain ⟨M, hM⟩ := hFcompact.exists_bound_of_continuous hFc
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hFb : ∀ P, |F P| ≤ max M 0 := fun P => (hM P).trans (le_max_left _ _)
  obtain ⟨hfull, hsym, hell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  have hFd : tsupport F ⊆ D := by
    exact (tsupport_mul_subset_left).trans hχD
  have hFpast : ∀ Q, KineticPoint.equivProd d Q ∉
      boundedSourcePast (wholeSpace d) (fun _ => (0 : Vec d)) T →
      (F ∘ sectionTwoPoint) Q = 0 := by
    intro Q hQ
    change F (sectionTwoPoint Q) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    apply hQ
    have ht := hDt (sectionTwoPoint Q) (hFd hs)
    refine ⟨ht, ?_⟩
    simp only [movingDomain_wholeSpace, mem_univ]
  have hWcont := continuousOn_duhamelPotential_bounded_signed hH (wholeSpace_admissible d)
    MeasurableSet.univ continuous_const (zIndependentCoefficient B) (identityDrift d)
    S K hreal hfull hsym (identityDrift_smooth d) lam Lam 1 hB.1 zero_lt_one hell
    (identityDrift_bounds d).2 T (F ∘ sectionTwoPoint)
    (hFc.measurable.comp (continuous_sectionTwoPoint d).measurable) (max M 0) hM0
    (fun Q => hFb _) hFpast
  have hsub : O' ⊆ evolutionPastOpenCylinder (wholeSpace d) (fun _ => (0 : Vec d)) T := by
    rintro Q ⟨P, hP, rfl⟩
    refine ⟨hDt P (hOD hP), ?_⟩
    simp only [movingDomain_wholeSpace, mem_univ]
  have hWweak := borelCorrectorPotential_weak B hB S K hreal T F hFc.measurable
    (max M 0) hM0 hFb
  have hw := boundedSource_weak_restrict hsub (zIndependentCoefficient B) (identityDrift d)
    (W ∘ sectionTwoPoint) (fun Q => -F (sectionTwoPoint Q)) hWweak
  have heqV : V = evolutionHomeomorph d ⁻¹' O' := by
    ext x
    constructor
    · intro hx
      exact ⟨massPhysicalPoint x, hx, rfl⟩
    · rintro ⟨P, hP, hEq⟩
      have hp : massPhysicalPoint x = P := congrArg sectionTwoPoint hEq.symm
      change massPhysicalPoint x ∈ O
      rw [hp]
      exact hP
  have hwNative := (isWeakTransportedSolution_comp_iff _ _ _ _ _).2 hw
  rw [← heqV] at hwNative
  have hwResidual : IsWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d)
      V (W ∘ massPhysicalPoint)
      (fun x => -(forwardKineticOperator (ofTimeVelocityCoefficient B) U
        (massPhysicalPoint x))) := by
    refine ⟨hwNative.1, fun ψ hψ hc hs => ?_⟩
    have h := hwNative.2 ψ hψ hc hs
    refine h.trans (setIntegral_congr_fun (hO.preimage continuous_massPhysicalPoint).measurableSet
      fun x hx => ?_)
    change -F (massPhysicalPoint x) * ψ x = _
    simp only [F, borelCorrectorSource, hχone _ hx, one_mul]
  have huO : IsKineticC112On U O :=
    ⟨hu.continuousOn.mono hOD, fun P hP => hu.timeSlice_differentiableAt (hOD hP),
      fun P hP => hu.positionSlice_contDiffAt (hOD hP),
      fun P hP => hu.velocitySlice_contDiffAt (hOD hP),
      hu.continuousOn_kineticTimeDerivative.mono hOD,
      hu.continuousOn_kineticPositionGradient.mono hOD,
      hu.continuousOn_kineticVelocityGradient.mono hOD,
      hu.continuousOn_kineticVelocityHessian.mono hOD⟩
  have huNative := borelCorrector_classical_weak B hB hO U huO
  have hjWeak :=
    borelCorrector_weak_cancel _ _ hfull (identityDrift_smooth d) V
      (U ∘ massPhysicalPoint) (W ∘ massPhysicalPoint)
      (forwardKineticOperator (ofTimeVelocityCoefficient B) U ∘ massPhysicalPoint)
      huNative hwResidual
  have hWc :=
    hWcont.comp (continuous_sectionTwoPoint d).continuousOn
      (fun P hP => hsub ⟨P, hP, rfl⟩)
  have hJc :=
    ((hu.continuousOn.mono hOD).add hWc).comp
      continuous_massPhysicalPoint.continuousOn (fun _ hx => hx)
  have hV := hO.preimage continuous_massPhysicalPoint
  obtain ⟨f, hf, hae⟩ := exists_smooth_representative_transported_source hH hB.1
    hfull hell (identityDrift_smooth d) zero_lt_one (identityDrift_bounds d).2 hV
    hjWeak contDiffOn_const
  have hEq := Measure.eqOn_open_of_ae_eq hae hV hJc hf.continuousOn
  have hjSmooth := hf.congr (fun x hx => hEq hx)
  have hjOp := duhamel_operator_eq_of_smooth_weak hV hfull hsym
    (identityDrift_smooth d) hjSmooth continuousOn_const hjWeak
  have hjPhysical : ContDiffOn ℝ (⊤ : ℕ∞) (J ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' O) := by
    apply boundary_native_smooth_to_physical O J
    rw [← heqV]
    exact hjSmooth
  refine ⟨hjPhysical, ?_⟩
  intro P hP
  let x := (evolutionHomeomorph d).symm (sectionTwoPoint P)
  have hx : x ∈ V := by
    rw [heqV]
    change evolutionHomeomorph d x ∈ O'
    rw [Homeomorph.apply_symm_apply]
    exact ⟨P, hP, rfl⟩
  have he := hjOp x hx
  have hsm : ContDiffAt ℝ 2 ((J ∘ sectionTwoPoint) ∘ evolutionHomeomorph d) x :=
    (hjSmooth.contDiffAt (hV.mem_nhds hx)).of_le (by simp)
  have hNativeEq : J ∘ massPhysicalPoint =
      (J ∘ sectionTwoPoint) ∘ evolutionHomeomorph d := rfl
  change transportedOperator (zIndependentCoefficient B) (identityDrift d)
    (J ∘ massPhysicalPoint) x = 0 at he
  rw [hNativeEq, transportedOperator_comp hsm] at he
  dsimp only [x] at he
  rw [Homeomorph.apply_symm_apply] at he
  rw [forwardKineticOperator_eq_lop_identity B J]
  exact he
end

section
open SectionTwo TheoremA Filter
open scoped ENNReal
/-- Compact-interior Borel solutions have actual smooth homogeneous correctors. -/
theorem exists_borel_homogeneous_correctors
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : CoefficientField d) (hA : IsBorelCoefficient A)
    (hs : IsSymmetricCoefficient A) (hlo : HasLowerEllipticityAE lam A)
    (hhi : HasUpperEllipticityAE Lam A)
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (U : KineticPoint d → ℝ) (hu : IsKineticC112On U (forwardCylinder Z₀ R hR))
    (he : ∀ᵐ P ∂volume.restrict (forwardCylinder Z₀ R hR),
      forwardKineticOperator (ofTimeVelocityCoefficient A) U P = 0)
    (K₀ : Set (KineticPoint d)) (hK : IsCompact K₀)
    (hKU : K₀ ⊆ forwardCylinder Z₀ R hR) :
    ∃ (A_j : ℕ → CoefficientField d) (U_j : ℕ → KineticPoint d → ℝ)
      (O : Set (KineticPoint d)),
      IsOpen O ∧ K₀ ⊆ O ∧ closure O ⊆ forwardCylinder Z₀ R hR ∧
      (∀ j, IsSectionTwoCoefficient lam Lam (A_j j)) ∧
      (∀ j, ContDiffOn ℝ (⊤ : ℕ∞)
        (U_j j ∘ (KineticPoint.equivProd d).symm) ((KineticPoint.equivProd d) '' O)) ∧
      (∀ j, ∀ P ∈ O,
        forwardKineticOperator (ofTimeVelocityCoefficient (A_j j)) (U_j j) P = 0) ∧
      TendstoUniformlyOn U_j U atTop K₀ := by
  let D := forwardCylinder Z₀ R hR
  have hD := isOpen_forwardCylinder Z₀ R hR
  obtain ⟨O, χ, hO, hKO, hOD, _, hχs, hχc, hχD, hχb, hχone⟩ :=
    exists_borelCorrector_cutoff hD hK hKU
  have hχ : Continuous χ := boundary_probe_continuous χ hχs
  obtain ⟨B, hB, hconv⟩ := borel_coefficient_approximation lam Lam hlam hLam A hA hs hlo hhi
  have hCoeff j : IsSectionTwoCoefficient lam Lam (B j) :=
    ⟨hlam, hLam, isSmoothFullKineticCoefficient_zIndependent (hB j).1,
      (hB j).2.1, (hB j).2.2.1, (hB j).2.2.2⟩
  have hEv := exists_terminalEvolution_of_classical hLE hH
  have hwhole := SectionTwo.taAssemblyEvolution_of_conclusion hEv d hd lam Lam hlam hLam
  choose S K hreal _ _ _ using (fun j => hwhole (B j) (hCoeff j))
  let T := Z₀.time + R ^ 2
  let J := fun j => borelCorrectedFunction (K j) T χ (B j) U
  have hDt : ∀ P ∈ D, P.time < T := fun P hP => hP.2.1
  have hOD' := subset_closure.trans hOD
  have hJ j := borelCorrectedFunction_smooth_homogeneous hH (B j) (hCoeff j) (hB j).1
    (S j) (K j) (hreal j) T D O hD hO hOD' hDt U hu χ hχ hχc hχD
    (fun P hP => hχone P (subset_closure hP))
  let p := 2 * (d : ℝ) + 2
  have hp : 2 * (d : ℝ) + 1 < p := by dsimp [p]; linarith
  have hp0 : 0 < p := by dsimp [p]; positivity
  obtain ⟨hmem, hnorm⟩ := borelCorrectorSource_norm_tendsto hlam hLam A hA hlo hhi
    B hB hconv hD U hu he χ hχ hχc hχD hχb hp0
  obtain ⟨C, _, hbound⟩ := borelCorrectorPotential_uniform_bound hH hLE hd lam Lam p
    hlam hLam hp
  let e := fun j => C * R ^ (2 - (4 * (d : ℝ) + 2) / p) *
    (eLpNorm (borelCorrectorSource χ (B j) U) (ENNReal.ofReal p) volume).toReal
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using hnorm.const_mul (C * R ^ (2 - (4 * (d : ℝ) + 2) / p))
  refine ⟨B, J, O, hO, hKO, hOD, hCoeff, fun j => (hJ j).1, fun j => (hJ j).2, ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp he0).2 ε hε] with j hj
  intro P hP
  have hFc := borelCorrectorSource_continuous_compact hD χ hχ hχc hχD (B j) (hB j).1 U hu
  have hFs : tsupport (borelCorrectorSource χ (B j) U) ⊆ D :=
    tsupport_mul_subset_left.trans hχD
  have hb := hbound (B j) (hCoeff j) (S j) (K j) (hreal j) Z₀ R hR
    (borelCorrectorSource χ (B j) U) hFc.1 hFc.2 hFs (hmem j) P (hKU hP)
  have hd : dist (U P) (J j P) =
      |borelCorrectorPotential (K j) T (borelCorrectorSource χ (B j) U) P| := by
    rw [dist_eq]
    dsimp only [J, borelCorrectedFunction]
    rw [show U P - (U P + borelCorrectorPotential (K j) T
      (borelCorrectorSource χ (B j) U) P) =
      -borelCorrectorPotential (K j) T (borelCorrectorSource χ (B j) U) P by ring, abs_neg]
  rw [hd]
  exact hb.trans_lt hj
end

section
open SectionTwo TheoremA Filter
/-- Reflection gives actual backward correctors on every compact interior set. -/
theorem exists_backward_homogeneous_correctors
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : CoefficientField d) (hA : IsBorelCoefficient A)
    (hs : IsSymmetricCoefficient A) (hlo : HasLowerEllipticityAE lam A)
    (hhi : HasUpperEllipticityAE Lam A)
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (u : KineticPoint d → ℝ) (hu : IsKineticC112On u (backwardCylinder P₀ R))
    (he : ∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
      backwardOperatorOfTimeVelocityCoefficient A u P = 0)
    (L : Set (KineticPoint d)) (hL : IsCompact L) (hLD : L ⊆ backwardCylinder P₀ R) :
    ∃ (B : ℕ → CoefficientField d) (w : ℕ → KineticPoint d → ℝ)
      (O : Set (KineticPoint d)), IsOpen O ∧ L ⊆ O ∧
      (∀ j, IsSmoothCoefficient (B j) ∧ IsSymmetricCoefficient (B j) ∧
        HasLowerEllipticityAE lam (B j) ∧ HasUpperEllipticityAE Lam (B j)) ∧
      (∀ j, IsKineticC112On (w j) O) ∧
      (∀ j, ∀ P ∈ O, backwardOperatorOfTimeVelocityCoefficient (B j) (w j) P = 0) ∧
      TendstoUniformlyOn w u atTop L := by
  let Z := kineticReflection P₀
  let D := forwardCylinder Z R hR
  have hmap : MapsTo (kineticReflection (d := d)) D (backwardCylinder P₀ R) := by
    intro P hP
    have hi := kineticReflection_image_backwardCylinder P₀ R hR
    dsimp only [D, Z] at hP
    rw [← hi] at hP
    rcases hP with ⟨Q, hQ, rfl⟩
    simpa only [kineticReflection_involutive Q] using hQ
  have hreg := comparison_regular_mono (isKineticC112On_kineticReflection u _ hu) hmap
  have hμ := (measurePreserving_kineticReflection d).quasiMeasurePreserving.restrict hmap
  have he' : ∀ᵐ P ∂volume.restrict D,
      forwardKineticOperator (ofTimeVelocityCoefficient (kineticReflectedCoefficient A))
        (u ∘ kineticReflection) P = 0 := by
    filter_upwards [hμ.ae he] with P hP
    rw [reflectedKineticOperator_reflection, hP, neg_zero]
  have hKL : kineticReflection '' L ⊆ D := by
    dsimp only [D, Z]
    rw [← kineticReflection_image_backwardCylinder P₀ R hR]
    exact image_mono hLD
  obtain ⟨B, W, V, hV, hKV, _, hB, hW, heW, ht⟩ :=
    exists_borel_homogeneous_correctors hH hLE hd lam Lam hlam hLam
      (kineticReflectedCoefficient A) (isBorelCoefficient_kineticReflectedCoefficient A hA)
      (isSymmetricCoefficient_kineticReflectedCoefficient A hs)
      (ellipticityAE_kineticReflectedCoefficient A lam Lam hlo hhi).1
      (ellipticityAE_kineticReflectedCoefficient A lam Lam hlo hhi).2 Z R hR
      (u ∘ kineticReflection) hreg he' (kineticReflection '' L)
      (hL.image (continuous_kineticReflection d)) hKL
  let O := kineticReflection ⁻¹' V
  have hO := hV.preimage (continuous_kineticReflection d)
  have hWs j := isKineticC112On_of_contDiffOn hV
    (boundary_physical_smooth_to_native (hW j))
  have hBs j : IsSmoothCoefficient (B j) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro k
    exact (hB j).2.2.1 i k |>.comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const (c := (0 : Vec d)))))
  refine ⟨fun j => kineticReflectedCoefficient (B j), fun j => W j ∘ kineticReflection,
    O, hO, fun P hP => hKV (mem_image_of_mem _ hP), ?_, ?_, ?_, ?_⟩
  · intro j
    have hlo' : HasLowerEllipticityAE lam (B j) :=
      Eventually.of_forall (fun x => (hB j).2.2.2.2.1 x.1 x.2)
    have hhi' : HasUpperEllipticityAE Lam (B j) :=
      Eventually.of_forall (fun x => (hB j).2.2.2.2.2 x.1 x.2)
    exact ⟨isSmoothCoefficient_kineticReflectedCoefficient _ (hBs j),
      isSymmetricCoefficient_kineticReflectedCoefficient _ (hB j).2.2.2.1,
      (ellipticityAE_kineticReflectedCoefficient _ lam Lam hlo' hhi').1,
      (ellipticityAE_kineticReflectedCoefficient _ lam Lam hlo' hhi').2⟩
  · intro j
    exact isKineticC112On_kineticReflection _ _ (hWs j)
  · intro j P hP
    have hh := reflectedKineticOperator_reflection (kineticReflectedCoefficient (B j))
      (W j ∘ kineticReflection) (kineticReflection P)
    have hc : kineticReflectedCoefficient (kineticReflectedCoefficient (B j)) = B j := by
      funext s v
      simp only [kineticReflectedCoefficient, neg_neg]
    have hw : (W j ∘ kineticReflection) ∘ kineticReflection = W j := by
      funext Q
      simp only [Function.comp_apply, kineticReflection_involutive Q]
    rw [hc, hw, kineticReflection_involutive P, heW j _ hP] at hh
    linarith
  · have hh := ht.comp (kineticReflection (d := d))
    have hsubset : L ⊆ kineticReflection ⁻¹' (kineticReflection '' L) :=
      fun _ h => mem_image_of_mem _ h
    have hu' : (u ∘ kineticReflection) ∘ kineticReflection = u := by
      funext P
      simp only [Function.comp_apply, kineticReflection_involutive P]
    simpa only [hu'] using hh.mono hsubset
end

section
open Filter Metric Holder
/-- The data-dependent part of the authorized smooth joint estimate. -/
def SmoothEstimateFor {d : ℕ} (lam Lam : ℝ) (C_m : ℕ → ℝ) (C α : ℝ) : Prop :=
  ∀ A : CoefficientField d, IsSmoothCoefficient A → IsSymmetricCoefficient A →
    HasLowerEllipticityAE lam A → HasUpperEllipticityAE Lam A →
  ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R → ∀ u : KineticPoint d → ℝ,
    ContinuousOn u (closure (backwardCylinder P₀ R)) →
    IsKineticC112On u (backwardCylinder P₀ R) →
    (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
      backwardOperatorOfTimeVelocityCoefficient A u P = 0) →
    (∀ P ∈ backwardCylinder P₀ R,
      ContDiffAt ℝ (⊤ : ℕ∞) (physicalPositionSlice u P) P.position) ∧
    (∀ m, 1 ≤ m → ∀ P ∈ backwardCylinder P₀ (3 * R / 4),
      R ^ (3 * m) * ‖iteratedFDeriv ℝ m (physicalPositionSlice u P) P.position‖ ≤
        C_m m * Holder.oscillationOn u (backwardCylinder P₀ R)) ∧
    (∀ P ∈ backwardCylinder P₀ (R / 2), ∀ Q ∈ backwardCylinder P₀ (R / 2),
      |u P - u Q| ≤ C * Holder.oscillationOn u (backwardCylinder P₀ R) *
        (kineticIncrement P₀ P Q / R) ^ α)

/-- Correctors recover smoothness and quantitative estimates on a fixed inner cylinder. -/
theorem borel_inner_joint_estimates
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (C_m : ℕ → ℝ) (hCm : ∀ m, 0 ≤ C_m m) (C α : ℝ)
    (hest : SmoothEstimateFor (d := d) lam Lam C_m C α)
    (A : CoefficientField d) (hA : IsBorelCoefficient A)
    (hs : IsSymmetricCoefficient A) (hlo : HasLowerEllipticityAE lam A)
    (hhi : HasUpperEllipticityAE Lam A)
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (u : KineticPoint d → ℝ) (hu : IsKineticC112On u (backwardCylinder P₀ R))
    (he : ∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
      backwardOperatorOfTimeVelocityCoefficient A u P = 0)
    (P₁ : KineticPoint d) (r : ℝ) (hr : 0 < r)
    (hKD : closure (backwardCylinder P₁ r) ⊆ backwardCylinder P₀ R) :
    (∀ P ∈ backwardCylinder P₁ (3 * r / 4),
      ContDiffAt ℝ (⊤ : ℕ∞) (physicalPositionSlice u P) P.position ∧
      ∀ m, 1 ≤ m → r ^ (3 * m) *
        ‖iteratedFDeriv ℝ m (physicalPositionSlice u P) P.position‖ ≤
          C_m m * Holder.oscillationOn u (backwardCylinder P₁ r)) ∧
    (∀ P ∈ backwardCylinder P₁ (r / 2), ∀ Q ∈ backwardCylinder P₁ (r / 2),
      |u P - u Q| ≤ C * Holder.oscillationOn u (backwardCylinder P₁ r) *
        (kineticIncrement P₁ P Q / r) ^ α) := by
  let E := backwardCylinder P₁ r
  have hK := isCompact_closure_backwardCylinder P₁ r hr
  have huc := hu.continuousOn.mono hKD
  obtain ⟨B, w, O, hO, hKO, hB, hw, hew, ht⟩ :=
    exists_backward_homogeneous_correctors hH hLE hd lam Lam hlam hLam A hA hs hlo hhi
      P₀ R hR u hu he (closure E) hK hKD
  have hEO := subset_closure.trans hKO
  have heQ j : ∀ᵐ P ∂volume.restrict E,
      backwardOperatorOfTimeVelocityCoefficient (B j) (w j) P = 0 := by
    filter_upwards [ae_restrict_mem (isOpen_backwardCylinder P₁ r hr).measurableSet]
      with P hP
    exact hew j P (hEO hP)
  have hestj j := hest (B j) (hB j).1 (hB j).2.1 (hB j).2.2.1 (hB j).2.2.2
    P₁ r hr (w j) ((hw j).continuousOn.mono hKO)
    (comparison_regular_mono (hw j) hEO)
    (heQ j)
  have hne := backwardCylinder_nonempty P₁ hr
  have hab := (hK.bddAbove_image huc).mono (image_mono subset_closure)
  have hbb := (hK.bddBelow_image huc).mono (image_mono subset_closure)
  have hos := corrector_oscillation_tendsto hne hab hbb (ht.mono subset_closure)
  have hos0 := Holder.oscillationOn_nonneg hne hab hbb
  have h34 : backwardCylinder P₁ (3 * r / 4) ⊆ E :=
    Holder.backwardCylinder_radius_mono P₁ (by positivity) (by linarith)
  have h12 : backwardCylinder P₁ (r / 2) ⊆ E :=
    Holder.backwardCylinder_radius_mono P₁ (by positivity) (by linarith)
  refine ⟨?_, ?_⟩
  · intro P hP
    let s := fun x : Vec d => (⟨P.time, x, P.velocity⟩ : KineticPoint d)
    have hsc : Continuous s := KineticPoint.continuous_mk continuous_const continuous_id
      continuous_const
    have hpre := (isOpen_backwardCylinder P₁ (3 * r / 4) (by positivity)).preimage hsc
    have hPin := hP
    obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hpre.mem_nhds hPin)
    have hsq : closedBall P.position ρ ⊆ s ⁻¹' closure E :=
      fun x hx => subset_closure (h34 (hball hx))
    have hfs j x hx := (hestj j).1 (s x) (h34 (hball hx))
    have hconv := (ht.comp s).mono hsq
    have hcont :=
      huc.comp hsc.continuousOn hsq
    let b := fun m => C_m m / r ^ (3 * m)
    have hb m : 0 ≤ b m := div_nonneg (hCm m) (pow_pos hr _).le
    have hbounds : ∀ j m, 1 ≤ m → ∀ x ∈ closedBall P.position ρ,
        ‖iteratedFDeriv ℝ m (physicalPositionSlice (w j) P) x‖ ≤
          b m * Holder.oscillationOn (w j) E := by
      intro j m hm x hx
      have hh := (hestj j).2.1 m hm (s x) (hball hx)
      have hp : 0 < r ^ (3 * m) := pow_pos hr _
      change r ^ (3 * m) * ‖iteratedFDeriv ℝ m
        (physicalPositionSlice (w j) P) x‖ ≤ C_m m * Holder.oscillationOn (w j) E at hh
      have hh' : ‖iteratedFDeriv ℝ m (physicalPositionSlice (w j) P) x‖ ≤
          (C_m m * Holder.oscillationOn (w j) E) / r ^ (3 * m) :=
        (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hh)
      convert hh' using 1; dsimp only [b]; ring
    obtain ⟨hsp, hbd⟩ := corrector_derivative_estimates
      (fun j => physicalPositionSlice (w j) P) (physicalPositionSlice u P)
      P.position ρ hρ hfs hconv hcont b hb
      (fun j => Holder.oscillationOn (w j) E) (Holder.oscillationOn u E) hos0 hos hbounds
    refine ⟨hsp, fun m hm => ?_⟩
    have hh := hbd m hm
    have hp : 0 < r ^ (3 * m) := pow_pos hr _
    have hh' := mul_le_mul_of_nonneg_left hh hp.le
    convert hh' using 1
    dsimp only [b, E]
    field_simp
  · apply corrector_holder_limit ((ht.mono subset_closure).mono h12) hos P₁
    intro j P hP Q hQ
    exact (hestj j).2.2 P hP Q hQ
end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
