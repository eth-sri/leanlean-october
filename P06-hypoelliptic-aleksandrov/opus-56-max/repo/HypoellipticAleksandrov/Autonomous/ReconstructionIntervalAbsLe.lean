module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Occupation.PotentialEqIntegralIoi
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Green.GreenPotentials
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.SpecificLimits.Basic
public import HypoellipticAleksandrov.Evolution.MeasurableMeasureFamilyOfSmoothTests
public import HypoellipticAleksandrov.Holder.CovarianceDet

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal ProbabilityTheory Topology BigOperators Pointwise ContDiff MatrixOrder Matrix.Norms.Elementwise CompactlySupported

namespace KineticAleksandrovChallenge

/-- The transported adjoint's support is contained in the support of its test. -/
theorem boundedSourceAdjoint_support {d : ℕ} {B : FullKineticCoefficient d}
    {b : Vec d → Vec d} (ψ : EvolutionVec d → ℝ) :
    tsupport (transportedAdjoint B b ψ) ⊆ tsupport ψ := by
  apply closure_minimal
  · intro x hx
    by_contra hnot
    exact hx (transportedAdjoint_eq_zero_of_notMem_tsupport ψ hnot)
  · exact isClosed_tsupport ψ

/-- Bounded Borel sources give the existing kinetic weak-solution carrier. -/
theorem duhamel_bounded_isKineticWeakTransportedSolution {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M) (T : ℝ) :
    IsKineticWeakTransportedSolution B b (evolutionPastOpenCylinder Ω γ T)
      (duhamelPotential K T g) (fun p => -g p) := by
  have hbound : Continuous (fun q : EvolutionVec d =>
      |T - (evolutionHomeomorph d q).time| * M) :=
    (continuous_const.sub (continuous_time.comp
      (evolutionHomeomorph d).continuous)).abs.mul continuous_const
  have hloc := hbound.continuousOn.locallyIntegrableOn
    (μ := (volume : Measure (EvolutionVec d))) ((isOpen_duhamelCylinder
    (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T).preimage
      (evolutionHomeomorph d).continuous).measurableSet
  apply (isWeakTransportedSolution_comp_iff B b _ _ _).1
  refine ⟨hloc.mono ((measurable_duhamelPotential K hΩ hγ T g hg).comp
    (evolutionHomeomorph d).continuous.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) hM)]
      exact abs_duhamelPotential_le_abs_time K g M hM hgb _ T), fun ψ hψ hc hs => ?_⟩
  -- The signed bounded Borel identity in the existing transported coordinates.
  have duhamel_bounded_weak_identity : (∫ q, transportedAdjoint B b ψ q *
        duhamelPotential K T g (evolutionHomeomorph d q)) =
        -(∫ q, ψ q * g (evolutionHomeomorph d q)) := by
    rw [integral_evolution_eq_prod, integral_evolution_eq_prod]
    simp
    -- The bounded-source weak identity in product coordinates.
    let Λ := fun q => transportedAdjoint B b ψ (packQ d q)
    let Ψ := fun q => ψ (packQ d q)
    have hΛ :=
      (contDiff_transportedAdjoint hB hb hψ).continuous.comp continuous_packQ
    have hΛc : HasCompactSupport Λ :=
      hasCompactSupport_comp_packQ (hasCompactSupport_transportedAdjoint hc)
    have hΨ := hψ.continuous.comp continuous_packQ
    have hΨc := hasCompactSupport_comp_packQ hc
    have hpreΨ : tsupport Ψ = (packQ d) ⁻¹' tsupport ψ := by
      change tsupport (ψ ∘ (evolutionProdCLE d).symm.toHomeomorph) = _
      rw [tsupport_comp_eq_preimage]
      rfl
    have hpreΛ : tsupport Λ = (packQ d) ⁻¹' tsupport (transportedAdjoint B b ψ) := by
      change tsupport (transportedAdjoint B b ψ ∘ (evolutionProdCLE d).symm.toHomeomorph) = _
      rw [tsupport_comp_eq_preimage]
      rfl
    have hΨU : tsupport Ψ ⊆ boundedSourcePast Ω γ T := by
      rw [hpreΨ]
      intro q hq
      have hp := hs hq
      aesop
    have hΛU : tsupport Λ ⊆ boundedSourcePast Ω γ T := by
      rw [hpreΛ]
      intro q hq
      apply hΨU
      rw [hpreΨ]
      exact boundedSourceAdjoint_support ψ hq
    -- Compact weak tests have a uniform lower time bound in product coordinates.
    obtain ⟨a, haT, hfloor⟩ : ∃ a , a < T ∧ ∀ q, Λ q ≠ 0 → a ≤ q.1 := by
      obtain ⟨lower, hLower⟩ := (hΛc.image continuous_fst).bddBelow
      refine ⟨min lower (T - 1), ?_, ?_⟩
      · simp
      · intro q hq
        exact (min_le_left lower (T - 1)).trans (hLower ⟨q, subset_tsupport Λ hq, rfl⟩)
    have hΛstart := sourcePositiveStartMeasure_isFinite Λ hΛ hΛc
    have hΛnstart := sourcePositiveStartMeasure_isFinite (fun q => -Λ q) hΛ.neg hΛc.neg
    have hΨfin := sourcePositiveMeasure_isFinite Ψ hΨ hΨc
    have hΨnfin := sourcePositiveMeasure_isFinite (fun q => -Ψ q) hΨ.neg hΨc.neg
    let μ := boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T
    let μn := boundedSourceActionMeasure K (sourcePositiveStartMeasure (fun q => -Λ q)) a T
    let f : ℝ × EvolutionAmbientState d → ℝ := fun q => g ⟨q.1, q.2.1, q.2.2⟩
    have hf := hg.comp (KineticPoint.measurable_equivProd_symm d)
    have hfb : ∀ q, |f q| ≤ M := fun q => hgb _
    -- The smooth Duhamel theorem gives the exact product-coordinate test identity.
    have hint : (∫ q, f q ∂(μ + sourcePositiveMeasure Ψ)) =
        ∫ q, f q ∂(μn + sourcePositiveMeasure (fun q => -Ψ q)) :=
      congrArg (fun ν => ∫ q, f q ∂ν) (weakSourceMeasures_eq_of_smooth_identity K (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ Λ Ψ hΛ hΛc hΨ hΨc
      a T hfloor hΛU hΨU (fun φ hφ hφc hφU hφr =>
        by
            let g := φ ∘ KineticPoint.equivProd d
            have hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T := by
              intro p hp
              rw [boundedSourceTest_support] at hp
              exact hφU hp
            have h := duhamel_weak_identity hΩa hΩ hγ B b S K hreal hB hBs hb g (fun p => (hφr _).1)
              (hφ.continuous.comp (KineticPoint.homeomorphProd d).continuous) (hφc.comp_homeomorph (KineticPoint.homeomorphProd d)) hφ T hgU hψ hc hs
            rw [integral_evolution_eq_prod, integral_evolution_eq_prod] at h
            simp at h
            have hleft : (∫ q, transportedAdjoint B b ψ (packQ d q) *
                duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩) =
                ∫ q, duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩ *
                  transportedAdjoint B b ψ (packQ d q) := by
              grind
            have hright : (∫ q, φ q * ψ (packQ d q)) = ∫ q, ψ (packQ d q) * φ q := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun q => mul_comm _ _
            exact hleft.trans (h.trans (congrArg Neg.neg hright))))
    rw [integral_add_measure (integrable_bounded_real μ f hf M hfb) (integrable_bounded_real (sourcePositiveMeasure Ψ) f hf M hfb), integral_add_measure (integrable_bounded_real μn f hf M hfb) (integrable_bounded_real (sourcePositiveMeasure (fun q => -Ψ q)) f hf M hfb)] at hint
    rw [integral_boundedSourceAction_positive_potential K hΩ hγ
      Λ hΛ hΛc a T hfloor g hg M hM hgb, integral_boundedSourceAction_positive_potential K hΩ hγ
      (fun q => -Λ q) hΛ.neg hΛc.neg a T (fun q hq => hfloor q (neg_ne_zero.mp hq)) g hg M hM hgb, integral_sourcePositiveMeasure Ψ hΨ.measurable f, integral_sourcePositiveMeasure (fun q => -Ψ q) hΨ.neg.measurable f] at hint
    let W : ℝ × EvolutionAmbientState d → ℝ :=
      fun q => duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩
    have hsub := integral_positive_negative_weight_sub Λ hΛ hΛc W ((measurable_duhamelPotential K hΩ hγ T g hg).comp
        (KineticPoint.measurable_equivProd_symm d))
      ((T - a) * M) (fun q hq => (abs_duhamelPotential_le K g M hM hgb ⟨q.1, q.2.1, q.2.2⟩ T (hΛU (subset_tsupport Λ hq)).1.le).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (hfloor q hq) T) hM))
    have hsubbase := integral_positive_negative_weight_sub Ψ hΨ hΨc f hf M
      (fun q _ => hfb q)
    linarith
  have hfull := duhamel_bounded_weak_identity
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp [integral_neg]
    grind
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  · intro x hx
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun h => hx (hs h)), mul_zero]

/-- Weak transported equations restrict to any smaller domain. -/
theorem weak_solution_restrict {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    {U D : Set (EvolutionVec 1)} (hDU : D ⊆ U) {u g : EvolutionVec 1 → ℝ}
    (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u g) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) D u g := by
  refine ⟨hu.1.mono_set hDU, ?_⟩
  intro ψ hψ hc hs
  have hl : ∀ x ∉ D,
      u x * transportedAdjoint (evolutionCoefficient A.a) (identityDrift 1) ψ x = 0 := by
    intro x hx
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun h => hx (hs h)), mul_zero]
  have hr : ∀ x ∉ D, g x * ψ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  have heq := hu.2 ψ hψ hc (hs.trans hDU)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hl x (fun h => hx (hDU h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hr x (fun h => hx (hDU h)))] at heq
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr]
  exact heq

/-- The fixed-position-and-velocity time slice has its kinetic time derivative. -/
theorem IsKineticC112On.timeSlice_hasDerivAt {d : ℕ} {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (h : IsKineticC112On u D) {z : KineticPoint d}
    (hz : z ∈ D) :
    HasDerivAt (fun r => u ⟨r, z.position, z.velocity⟩) (kineticTimeDerivative u z)
      z.time := (h.timeSlice_differentiableAt hz).hasDerivAt

theorem physical_time_line (x : EvolutionVec 1) (t : ℝ) :
    reconstructionPhysicalPoint (x + t • basisT) =
      ⟨evolutionTimeCoord 1 x + t, transportedCoord 1 x, diffusedCoord 1 x⟩ := by
  simp [reconstructionPhysicalPoint, basisT]

/-- The physical time slice supplies the packed time line derivative. -/
theorem reconstruction_time_hasLineDerivAt {phi : Point → ℝ} {D : Set Point}
    (hphi : IsKineticC112On phi D) {x : EvolutionVec 1}
    (hx : reconstructionPhysicalPoint x ∈ D) :
    HasLineDerivAt ℝ (phi ∘ reconstructionPhysicalPoint)
      (kineticTimeDerivative phi (reconstructionPhysicalPoint x)) x basisT := by
  have h := (hphi.timeSlice_hasDerivAt hx).comp_of_eq
     0
    ((hasDerivAt_id 0).const_add (evolutionTimeCoord 1 x))
    (by simp [reconstructionPhysicalPoint])
  unfold HasLineDerivAt
  simp [Function.comp_def, physical_time_line]
  aesop

theorem physical_velocity_line (x : EvolutionVec 1) (i : Fin 1) (t : ℝ) :
    reconstructionPhysicalPoint (x + t • basisV i) =
      ⟨evolutionTimeCoord 1 x, transportedCoord 1 x,
        diffusedCoord 1 x + t • basisVec i⟩ := by
  simp [reconstructionPhysicalPoint, basisV, basisVec]

theorem physical_position_line (x : EvolutionVec 1) (i : Fin 1) (t : ℝ) :
    reconstructionPhysicalPoint (x + t • basisZ i) =
      ⟨evolutionTimeCoord 1 x, transportedCoord 1 x + t • basisVec i,
        diffusedCoord 1 x⟩ := by
  simp [reconstructionPhysicalPoint, basisZ, basisVec]

/-- Differentiating a physical velocity gradient entry gives the actual Hessian entry. -/
theorem reconstruction_hessian_hasLineDerivAt {phi : Point → ℝ} {D : Set Point}
    (hphi : IsKineticC112On phi D) {x : EvolutionVec 1}
    (hx : reconstructionPhysicalPoint x ∈ D) (i j : Fin 1) :
    HasLineDerivAt ℝ
      (fun y => kineticVelocityGradient phi (reconstructionPhysicalPoint y) i)
      (kineticVelocityHessian phi (reconstructionPhysicalPoint x) j i) x (basisV j) := by
  let p := reconstructionPhysicalPoint x
  let f := fun v => phi ⟨p.time, p.position, v⟩
  have hg : DifferentiableAt ℝ (classicalGradient f) p.velocity := by
    apply differentiableAt_pi.mpr
    intro k
    exact (((hphi.velocitySlice_contDiffAt hx).fderiv_right (m := 1) (by norm_num))
      |>.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (basisVec k))
  unfold HasLineDerivAt
  simp [physical_velocity_line]
  exact (hasFDerivAt_pi'.mp hg.hasFDerivAt i).hasLineDerivAt (basisVec j)

theorem source_congr {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    {U : Set (EvolutionVec 1)} (hU : IsOpen U) {u g f : EvolutionVec 1 → ℝ}
    (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u g)
    (hg : EqOn g f U) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u f := by
  refine ⟨hu.1, ?_⟩
  intro ψ hψ hc hs
  refine (hu.2 ψ hψ hc hs).trans (setIntegral_congr_fun hU.measurableSet ?_)
  tauto

/-- The literal reconstruction candidate has a homogeneous smooth AE representative.
The bounded Borel source is constructed from the test, rather than assumed. -/
theorem exists_reconstruction_smooth_ae {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (sMinus T : ℝ) (phi : Point → ℝ) (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T)) (hb : ∃ M , ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M):
    ∃ (g : BoundedBorel Point) (f : EvolutionVec 1 → ℝ),
      (∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T) ∧
      (stripReconstructionCandidate H E.2 T phi g ∘ reconstructionPhysicalPoint)
        =ᵐ[volume.restrict
          (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T)] f ∧
      ∀ x ∈ reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T,
        transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f x = 0 := by
  obtain ⟨g, hg, hg0⟩ := exists_bounded_reconstruction_source A H sMinus T phi hphi hb
  have candidate_weak : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1)
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T)
        (stripReconstructionCandidate H E.2 T phi g ∘ reconstructionPhysicalPoint)
        (fun _ => 0) := by
    let U := reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T
    have hsub : U ⊆ evolutionHomeomorph 1 ⁻¹'
        evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T := by
      intro x hx
      refine ⟨hx.2.1, ?_⟩
      rw [movingDomain, mem_translateSet_iff_sub_mem, sub_zero, intervalDomain,
        mem_oneDimensionalAxisBox_iff]
      exact hx.2.2
    have hsource : EqOn
        ((fun p => -nativeStripSource g p) ∘ evolutionHomeomorph 1)
        (forwardScalarOperator A.a phi ∘ reconstructionPhysicalPoint) U := by
      intro x hx
      change -g (reconstructionPhysicalPoint x) = _
      grind
    -- Exchanging physical coordinates converts the actual source potential to native weak forcing.
    have stripSourcePotential_weak : IsKineticWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1)
          (evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T)
          (stripSourcePotential H E.2 T g ∘ sectionTwoPoint)
          (fun p => -nativeStripSource g p) := by
      have heq : (stripSourcePotential H E.2 T g ∘ sectionTwoPoint) =
          duhamelPotential E.2 T (nativeStripSource g) := by
        rfl
      rw [heq]
      -- Every bounded Borel source has the actual weak Duhamel forcing equation on the strip.
      obtain ⟨C, hC, hg⟩ := (nativeStripSource g).exists_bound
      exact duhamel_bounded_isKineticWeakTransportedSolution (intervalDomain_admissible H)
        (intervalDomain_measurable H) continuous_const (evolutionCoefficient A.a)
        (identityDrift 1) E.1 E.2 hE (evolutionCoefficient_smooth A)
        (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1)
        (nativeStripSource g) (nativeStripSource g).measurable C hC hg T
    -- A physical C112 test satisfies its actual weak equation in packed coordinates.
    exact weak_same_source_sub A (by
        have hc {f : Point → ℝ} (hf : ContinuousOn f (reconstructionStrip H sMinus T)) :=
          hf.comp continuous_reconstructionPhysicalPoint.continuousOn (fun _ hx => hx)
        have hV (i : Fin 1) :=
          hc ((continuous_apply i).comp_continuousOn hphi.continuousOn_kineticVelocityGradient)
        have hZ (i : Fin 1) :=
          hc ((continuous_apply i).comp_continuousOn hphi.continuousOn_kineticPositionGradient)
        have hH (i j : Fin 1) :=
          hc ((continuous_apply i).comp_continuousOn
            ((continuous_apply j).comp_continuousOn hphi.continuousOn_kineticVelocityHessian))
        refine ⟨(hc hphi.continuousOn).locallyIntegrableOn ((isOpen_reconstructionStrip H sMinus T).preimage continuous_reconstructionPhysicalPoint).measurableSet, ?_⟩
        intro ψ hψ hcompact hs
        -- The physical velocity slice supplies each packed diffused line derivative.
        -- The physical position slice supplies each packed transported line derivative.
        refine (integral_transportedAdjoint_of_anisotropic_jets
          (evolutionCoefficient A.a) (identityDrift 1) (evolutionCoefficient_smooth A)
          (identityDrift_smooth 1) (phi ∘ reconstructionPhysicalPoint)
          (kineticTimeDerivative phi ∘ reconstructionPhysicalPoint)
          (fun i x => kineticVelocityGradient phi (reconstructionPhysicalPoint x) i)
          (fun i x => kineticPositionGradient phi (reconstructionPhysicalPoint x) i)
          (fun i j x => kineticVelocityHessian phi (reconstructionPhysicalPoint x) j i)
          (hc hphi.continuousOn) (hc hphi.continuousOn_kineticTimeDerivative)
          hV hZ hH
          (fun _ hx => reconstruction_time_hasLineDerivAt hphi hx)
          (fun i _ hx => by
              unfold HasLineDerivAt
              simp [Function.comp_def, physical_velocity_line]
              exact ((hphi.velocitySlice_contDiffAt hx).differentiableAt (by norm_num)).hasFDerivAt
                |>.hasLineDerivAt (basisVec i))
          (fun i _ hx => by
              unfold HasLineDerivAt
              simp [Function.comp_def, physical_position_line]
              exact ((hphi.positionSlice_contDiffAt hx).differentiableAt (by norm_num)).hasFDerivAt
                |>.hasLineDerivAt (basisVec i))
          (fun i j _ hx => reconstruction_hessian_hasLineDerivAt hphi hx i j)
          ψ hψ hcompact hs).trans (integral_congr_ae (Filter.Eventually.of_forall ?_))
        intro x
        simp only [Fin.sum_univ_one, evolutionCoefficient, identityDrift,
          Function.comp_def, forwardScalarOperator, reconstructionPhysicalPoint, id_eq]
        ring) (source_congr A ((isOpen_reconstructionStrip H sMinus T).preimage
      continuous_reconstructionPhysicalPoint) (weak_solution_restrict A hsub ((isWeakTransportedSolution_comp_iff (evolutionCoefficient A.a)
      (identityDrift 1) _ _ _).mpr (stripSourcePotential_weak))) hsource)
  obtain ⟨f, hf, hae, heq⟩ := homogeneous_weak_smooth_solution A
    ((isOpen_reconstructionStrip H sMinus T).preimage continuous_reconstructionPhysicalPoint)
    (candidate_weak)
  grind

/-- A proper scalar spatial weight. -/
def reconstructionSpatialWeight (x : ℝ) : ℝ := Real.exp x + Real.exp (-x)

/-- Native spatial supersolution with a backward exponential time factor. -/
def reconstructionSpatialBarrier (B T : ℝ) (p : Point) : ℝ :=
  Real.exp (B * (T - p.time)) * reconstructionSpatialWeight (p.velocity 0)

/-- Interior source domain in native product coordinates. -/
def reconstructionSourceDomain (H : Interval) (sMinus T : ℝ) :
    Set (ℝ × Vec 1 × Vec 1) :=
  {x | sMinus < x.1 ∧ x.1 < T ∧ x.2.1 0 ∈ H.carrier}

/-- Positive exponential weights at the two velocity faces. -/
def reconstructionCollarWeight (H : Interval) (δ v : ℝ) : ℝ :=
  Real.exp ((H.lo - v) / δ) + Real.exp ((v - H.hi) / δ)

/-- The localization error weight, including terminal, velocity, and spatial collars. -/
def reconstructionErrorWeight (H : Interval) (T δ R : ℝ)
    (x : ℝ × Vec 1 × Vec 1) : ℝ :=
  Real.exp 1 * reconstructionCollarWeight H δ (x.2.1 0) +
    (if T - δ < x.1 then 1 else 0) + reconstructionSpatialWeight (x.2.2 0) / R

/-- Both exponential weights are strictly positive. -/
theorem reconstructionCollarWeight_nonneg (H : Interval) (δ v : ℝ) :
    0 ≤ reconstructionCollarWeight H δ v :=
  add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- Closed scalar truncation, embedded in native product coordinates. -/
def reconstructionTrim (H : Interval) (a T δ R : ℝ) :
    Set (ℝ × Vec 1 × Vec 1) :=
  (fun q => (q.1, (fun _ => q.2.1),
    (fun _ => q.2.2))) ''
      (Icc a (T - δ) ×ˢ (Icc (H.lo + δ) (H.hi - δ) ×ˢ Icc (-R) R))

/-- Membership in the trimmed box is exactly its scalar coordinate inequalities. -/
theorem mem_reconstructionTrim (H : Interval) (a T δ R : ℝ)
    (x : ℝ × Vec 1 × Vec 1) :
    x ∈ reconstructionTrim H a T δ R ↔
      a ≤ x.1 ∧ x.1 ≤ T - δ ∧ H.lo + δ ≤ x.2.1 0 ∧
        x.2.1 0 ≤ H.hi - δ ∧ |x.2.2 0| ≤ R := by
  constructor
  · rintro ⟨q, ⟨ht, hv, hx⟩, rfl⟩
    grind
  · rintro ⟨htl, htu, hvl, hvu, hx⟩
    refine ⟨(x.1, x.2.1 0, x.2.2 0), ⟨⟨htl, htu⟩, ⟨hvl, hvu⟩, abs_le.mp hx⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (funext i; fin_cases i; rfl)

/-- A continuous compact interior function admits a smooth compact interior approximation. -/
theorem reconstruction_smooth_compact_close
    {V : Set (ℝ × Vec 1 × Vec 1)} (hV : IsOpen V)
    (g : (ℝ × Vec 1 × Vec 1) → ℝ) (hg : Continuous g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ V ∧
      ∀ x, |f x - g x| ≤ ε := by
  obtain ⟨ψ, hψ, hψc, hψs, hb, hone⟩ :=
    exists_smooth_bump_of_isCompact_subset_isOpen hc.isCompact hV hs
  let G : C_c(ℝ × Vec 1 × Vec 1, ℝ) := ⟨⟨g, hg⟩, hc⟩
  obtain ⟨f, hf, hclose⟩ := exists_smooth_compact_probe_close G ε hε
  refine ⟨fun x => ψ x * f x, hψ.mul hf, hψc.mul_right,
    tsupport_mul_subset_left.trans hψs, fun x => ?_⟩
  have hpg : ψ x * g x = g x := by
    by_cases hx : g x = 0
    · grind
    · rw [hone x (subset_tsupport _ hx), one_mul]
  have heq : ψ x * f x - g x = ψ x * (f x - g x) := by linarith
  rw [heq, abs_mul, abs_of_nonneg (hb x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb x).2).trans (hclose x)

/-- The proper exponential weight bounds the absolute spatial coordinate. -/
theorem abs_le_reconstructionSpatialWeight (x : ℝ) :
    |x| ≤ reconstructionSpatialWeight x := by
  have hp := Real.add_one_le_exp x
  have hm := Real.add_one_le_exp (-x)
  have hxp := (Real.exp_pos x).le
  have hxm := (Real.exp_pos (-x)).le
  unfold reconstructionSpatialWeight
  grind

/-- Bounded continuous strip sources have actual smooth compact approximants with an
explicit pointwise collar error. -/
theorem exists_reconstruction_compact_source_approx
    (H : Interval) (sMinus a T : ℝ) (ha : sMinus < a) {δ R ε : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hε : 0 < ε)
    (g : (ℝ × Vec 1 × Vec 1) → ℝ)
    (hg : ContinuousOn g (reconstructionSourceDomain H sMinus T))
    (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ x, |g x| ≤ C) :
    ∃ f ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ reconstructionSourceDomain H sMinus T ∧
      ∀ x, a ≤ x.1 →
        |f x - g x| ≤ ε + C * reconstructionErrorWeight H T δ R x := by
  -- The native source domain is open.
  have isOpen_reconstructionSourceDomain : IsOpen (reconstructionSourceDomain H sMinus T) := by
    have heq : reconstructionSourceDomain H sMinus T =
        (Prod.fst ⁻¹' Ioo sMinus T) ∩
          ((fun x => x.2.1 0) ⁻¹' H.carrier) := by
      ext x
      simp [reconstructionSourceDomain, mem_Ioo, and_assoc]
    rw [heq]
    exact (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_snd.fst))
  have hU := isOpen_reconstructionSourceDomain
  have hKU : reconstructionTrim H a T δ R ⊆ reconstructionSourceDomain H sMinus T := by
    intro x hx
    obtain ⟨htl, htu, hvl, hvu, _⟩ := (mem_reconstructionTrim H a T δ R x).mp hx
    exact ⟨ha.trans_le htl, by linarith,
      by constructor <;> linarith only [hvl, hvu, hδ]⟩
  -- The trimmed coordinate box is compact.
  obtain ⟨χ, hχ, hc, hs, hb, hone⟩ := exists_smooth_bump_of_isCompact_subset_isOpen
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
          (continuous_fst.prodMk ((continuous_pi fun _ => continuous_snd.fst).prodMk
            (continuous_pi fun _ => continuous_snd.snd)))) hU hKU
  -- Multiplying a locally continuous source by an interior compact cutoff is continuous.
  obtain ⟨f, hf, hfc, hfs, hclose⟩ := reconstruction_smooth_compact_close hU
    (fun x => χ x * g x) (by
        apply continuous_iff_continuousAt.mpr
        intro x
        by_cases hx : x ∈ (reconstructionSourceDomain H sMinus T)
        · exact hχ.continuous.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
        · apply (show ContinuousAt (fun _ : ℝ × Vec 1 × Vec 1 => (0 : ℝ)) x
            from continuousAt_const).congr
          filter_upwards [(isClosed_tsupport χ |>.isOpen_compl.mem_nhds (fun hh => hx (hs hh)))] with y hy
          have hz : χ y = 0 := by
            by_contra hh
            exact hy (subset_tsupport χ hh)
          grind) hc.mul_right (tsupport_mul_subset_left.trans hs) hε
  refine ⟨f, hf, hfc, hfs, fun x hax => ?_⟩
  have hweight : 0 ≤ reconstructionErrorWeight H T δ R x := add_nonneg (add_nonneg
      (mul_nonneg (Real.exp_pos _).le (reconstructionCollarWeight_nonneg _ _ _))
      (by positivity))
      (div_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hR.le)
  have herror : |χ x * g x - g x| ≤ C * reconstructionErrorWeight H T δ R x := by
    by_cases hx : x ∈ reconstructionTrim H a T δ R
    · rw [hone _ hx, one_mul, sub_self, abs_zero]
      positivity
    · have he : χ x * g x - g x = -(1 - χ x) * g x := by ring
      rw [he, abs_mul]
      -- Outside the trimmed box at future times, the localization error weight is at least one.
      exact ((mul_le_of_le_one_left (abs_nonneg _) (by grind)).trans (hgb x)).trans (le_mul_of_one_le_right hC
        (by
            classical
            have hcol : 0 ≤ Real.exp 1 * reconstructionCollarWeight H δ (x.2.1 0) :=
              mul_nonneg (Real.exp_pos _).le (reconstructionCollarWeight_nonneg _ _ _)
            have hsp : 0 ≤ reconstructionSpatialWeight (x.2.2 0) / R :=
              div_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hR.le
            unfold reconstructionErrorWeight
            by_cases ht : T - δ < x.1
            · grind
            · rw [ite_eq_right ht, add_zero]
              by_cases hl : H.lo + δ ≤ x.2.1 0
              · by_cases hh : x.2.1 0 ≤ H.hi - δ
                · have hd : 1 ≤ reconstructionSpatialWeight (x.2.2 0) / R :=
                    (le_div_iff₀ hR).mpr (by
                      simpa using (lt_of_not_ge
                    (fun hs => hx ((mem_reconstructionTrim H a T δ R x).mpr ⟨hax, le_of_not_gt ht, hl, hh, hs⟩))).le.trans (abs_le_reconstructionSpatialWeight _))
                  linarith
                · have hd : -1 ≤ (x.2.1 0 - H.hi) / δ :=
                    (le_div_iff₀ hδ).mpr (by linarith)
                  have he : 1 ≤ Real.exp 1 * Real.exp ((x.2.1 0 - H.hi) / δ) := by
                    rw [← Real.exp_add]
                    exact Real.one_le_exp_iff.mpr (by linarith)
                  have hn := mul_nonneg (Real.exp_pos 1).le
                    (Real.exp_pos ((H.lo - x.2.1 0) / δ)).le
                  unfold reconstructionCollarWeight
                  linarith
              · have hd : -1 ≤ (H.lo - x.2.1 0) / δ :=
                  (le_div_iff₀ hδ).mpr (by linarith)
                have he : 1 ≤ Real.exp 1 * Real.exp ((H.lo - x.2.1 0) / δ) := by
                  rw [← Real.exp_add]
                  exact Real.one_le_exp_iff.mpr (by linarith)
                have hn := mul_nonneg (Real.exp_pos 1).le
                  (Real.exp_pos ((x.2.1 0 - H.hi) / δ)).le
                unfold reconstructionCollarWeight
                linarith))
  grind

/-- The spatial weight is globally smooth. -/
theorem reconstructionSpatialWeight_smooth :
    ContDiff ℝ (⊤ : ℕ∞) reconstructionSpatialWeight :=
  contDiff_id.exp.add contDiff_id.neg.exp

/-- The spatial barrier is globally smooth in native product coordinates. -/
theorem reconstructionSpatialBarrier_smooth (B T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (reconstructionSpatialBarrier B T)) :=
  (contDiff_const.mul (contDiff_const.sub contDiff_fst)).exp.mul
    (reconstructionSpatialWeight_smooth.comp
      ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.snd))

/-- The spatial barrier has the required slice regularity. -/
theorem reconstructionSpatialBarrier_regular (B T : ℝ) (p : Point) :
    IsSliceRegularAt (reconstructionSpatialBarrier B T) p :=
  IsSliceRegularAt.of_contDiffAt
    ((reconstructionSpatialBarrier_smooth B T).of_le (by simp)).contDiffAt

/-- The spatial barrier is continuous. -/
theorem reconstructionSpatialBarrier_continuous (B T : ℝ) :
    Continuous (reconstructionSpatialBarrier B T) :=
  (reconstructionSpatialBarrier_smooth B T).continuous.comp
    (KineticPoint.homeomorphProd 1).continuous

theorem spatial_weight_deriv (x : ℝ) :
    HasDerivAt reconstructionSpatialWeight (Real.exp x - Real.exp (-x)) x := by
  simpa using!
    (hasDerivAt_id x).exp.add ((hasDerivAt_id x).neg.exp)

/-- The operator of the spatial barrier uses only bounded transport speed. -/
theorem reconstructionSpatialBarrier_operator (a : ℝ → ℝ → ℝ) (B T : ℝ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (reconstructionSpatialBarrier B T) p =
        Real.exp (B * (T - p.time)) *
          (-B * reconstructionSpatialWeight (p.velocity 0) +
            p.position 0 * (Real.exp (p.velocity 0) - Real.exp (-p.velocity 0))) := by
  have ht : kineticTimeDerivative (reconstructionSpatialBarrier B T) p =
      (-B * Real.exp (B * (T - p.time))) * reconstructionSpatialWeight (p.velocity 0) := by
    have hh := (((hasDerivAt_const p.time T).sub (hasDerivAt_id p.time)).const_mul B).exp.mul_const (reconstructionSpatialWeight (p.velocity 0))
    change HasDerivAt (fun t => reconstructionSpatialBarrier B T
      ⟨t, p.position, p.velocity⟩) _ p.time at hh
    rw [kineticTimeDerivative, hh.deriv]
    simp only [Pi.sub_apply, id_eq, zero_sub]
    ring
  have hg : kineticVelocityGradient (reconstructionSpatialBarrier B T) p =
      fun _ => Real.exp (B * (T - p.time)) *
        (Real.exp (p.velocity 0) - Real.exp (-p.velocity 0)) := by
    ext i
    change fderiv ℝ (fun z => reconstructionSpatialBarrier B T
      ⟨p.time, p.position, z⟩) p.velocity (basisVec i) = _
    have hd : fderiv ℝ (fun z => reconstructionSpatialBarrier B T
        ⟨p.time, p.position, z⟩) p.velocity =
        (Real.exp (B * (T - p.time)) *
          (Real.exp (p.velocity 0) - Real.exp (-p.velocity 0))) •
            ContinuousLinearMap.proj 0 := by
      simpa only using! (((spatial_weight_deriv (p.velocity 0)).const_mul
      (Real.exp (B * (T - p.time)))).comp_hasFDerivAt p.velocity
        (hasFDerivAt_apply (𝕜 := ℝ) 0 p.velocity)).fderiv
    rw [hd]
    fin_cases i
    simp
  have hh : diffusedHessian (reconstructionSpatialBarrier B T) p = 0 := by
    rw [diffusedHessian_eq_sliceHessian]
    change sliceHessian (fun _ =>
      Real.exp (B * (T - p.time)) * reconstructionSpatialWeight (p.velocity 0)) p.position = 0
    exact sliceHessian_const _ p.position
  rw [transportedForwardOperator_apply, ht, hg, hh]
  simp [vecDot, identityDrift, id_eq]
  ring

/-- The absolute endpoint maximum bounds every velocity in the closed interval. -/
theorem reconstruction_interval_abs_le (H : Interval) {v : ℝ}
    (hv : H.lo ≤ v ∧ v ≤ H.hi) : |v| ≤ max |H.lo| |H.hi| := by
  grind

end KineticAleksandrovChallenge
