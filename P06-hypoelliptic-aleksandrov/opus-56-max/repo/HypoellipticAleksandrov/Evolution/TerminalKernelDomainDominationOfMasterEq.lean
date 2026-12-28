module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.Evolution.ContDiffMovingExp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Tactic.Positivity
public import HypoellipticAleksandrov.Evolution.TerminalValue
public import HypoellipticAleksandrov.Evolution.MeasurableOfIntegralMeasurable
public import HypoellipticAleksandrov.Evolution.MeasurableMeasureFamilyOfSmoothTests
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped MatrixOrder Matrix Topology CompactlySupported ProbabilityTheory ENNReal NNReal ContDiff

namespace KineticAleksandrovChallenge

/-- The kinetic-side weak equation for `L_ε = Lop + ε Δ_z`. -/
def IsKineticWeakRegularizedSolution {n : ℕ} (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (ε : ℝ) (Ω : Set (KineticPoint n)) (u g : KineticPoint n → ℝ) :
    Prop :=
  LocallyIntegrableOn u Ω volume ∧
    ∀ ψ , ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ evolutionHomeomorph n ⁻¹' Ω →
      (∫ z in Ω, u z * regularizedAdjoint B b ε ψ ((evolutionHomeomorph n).symm z)) =
        ∫ z in Ω, g z * ψ ((evolutionHomeomorph n).symm z)

/-- A classical viscous terminal solution satisfies the literal weak adjoint equation. -/
theorem classical_viscous_terminalSolution_isWeak {n : ℕ} {Ω : Set (Vec n)}
    (hΩ : IsOpen Ω) {γ : ℝ → Vec n} (hγ : Continuous γ)
    {B : FullKineticCoefficient n} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B) {b : Vec n → Vec n}
    (hb : IsSmoothDrift b) {ε τ : ℝ} {F : BoundedBorel (EvolutionAmbientState n)}
    {u : KineticPoint n → ℝ}
    (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) :
    IsKineticWeakRegularizedSolution B b ε (evolutionPastOpenCylinder Ω γ τ) u
      (fun _ => 0) := by
  let U := evolutionPastOpenCylinder Ω γ τ
  have hP := (evolutionHomeomorph n).continuous.isOpen_preimage U (isOpen_evolutionPastOpenCylinder hΩ hγ τ)
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' U) := by
    apply contDiffOn_comp_evolutionHomeomorph_iff.mpr
    rw [← evolutionPastInteriorRaw_eq_image]
    exact hu.2.2.1
  apply (isDistributionalSolution_comp_iff (regularizedAdjoint B b ε) U u (fun x => 0)).mp
  refine ⟨hs.continuousOn.locallyIntegrableOn hP.measurableSet, ?_⟩
  intro ψ hψ hc hsupport
  rw [integral_regularizedAdjoint_contDiffOn hP hB hBs hb ε (hs.of_le (by simp)) ψ hψ hc hsupport]
  have heq : (∫ x in evolutionHomeomorph n ⁻¹' U,
      regularizedOperator B b ε (u ∘ evolutionHomeomorph n) x * ψ x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [regularizedOperator_comp ε ((hs.contDiffAt (hP.mem_nhds hx)).of_le (by simp))]
    change viscousTransportedOperator B b ε u (evolutionHomeomorph n x) * ψ x = 0
    rw [hu.2.2.2.1 _ hx, zero_mul]
  simp_all

/-- Bounded weak convergence removes the regularizing viscosity term. -/
theorem weak_transport_equation_of_vanishing_viscosity (n : ℕ) (lam Lam m L_b : ℝ) (Ω : Set (Vec n)) (γ : ℝ → Vec n) (B : FullKineticCoefficient n) (b : Vec n → Vec n) (hB_smooth : IsSmoothFullKineticCoefficient B) (hb_smooth : IsSmoothDrift b) (τ : ℝ) (ε : ℕ → ℝ) (hεlim : Tendsto ε atTop (nhds 0)) (v : ℕ → KineticPoint n → ℝ) (u : KineticPoint n → ℝ) (C : ℝ) (hv : ∀ j, IsKineticWeakRegularizedSolution B b (ε j)
      (evolutionPastOpenCylinder Ω γ τ) (v j) (fun _ => 0)) (hb : ∀ j, ∀ᵐ p ∂volume.restrict (evolutionPastOpenCylinder Ω γ τ),
      |v j p| ≤ C) (hu : AEStronglyMeasurable u
      (volume.restrict (evolutionPastOpenCylinder Ω γ τ))) (hub : ∀ᵐ p ∂volume.restrict (evolutionPastOpenCylinder Ω γ τ), |u p| ≤ C) (hlim : ∀ ψ ,
      IntegrableOn ψ (evolutionPastOpenCylinder Ω γ τ) volume →
        Tendsto (fun j => ∫ p in evolutionPastOpenCylinder Ω γ τ, v j p * ψ p)
          atTop (nhds (∫ p in evolutionPastOpenCylinder Ω γ τ, u p * ψ p))):
    IsKineticWeakTransportedSolution B b
      (evolutionPastOpenCylinder Ω γ τ) u (fun _ => 0) := by
        let :=
          (KineticPoint.homeomorphProd n).isEmbedding.secondCountableTopology
        have hub' : ∀ᵐ p ∂volume.restrict (evolutionPastOpenCylinder Ω γ τ), ‖u p‖ ≤ C := by
          assumption
        refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
          ((memLp_top_of_bound hu C hub').locallyIntegrable le_top), ?_⟩
        intro ψ hψ hc hs
        let A := fun p =>
          regularizedAdjoint B b 0 ψ ((evolutionHomeomorph n).symm p)
        let D := fun p =>
          regularizedAdjoint B b 1 ψ ((evolutionHomeomorph n).symm p) - A p
        -- The regularized adjoint of a smooth compact test is smooth.
        -- The regularized adjoint vanishes outside the original test support.
        have htest (e : ℝ) : IntegrableOn (fun p =>
            regularizedAdjoint B b e ψ ((evolutionHomeomorph n).symm p)) (evolutionPastOpenCylinder Ω γ τ) volume := (((by
                unfold regularizedAdjoint
                exact (contDiff_transportedAdjoint hB_smooth hb_smooth hψ).add
                  (contDiff_const.mul (ContDiff.sum fun l _ =>
                    contDiff_fderiv_apply (contDiff_fderiv_apply hψ (basisZ l)) (basisZ l))) : ContDiff ℝ (⊤ : ℕ∞) (regularizedAdjoint B b e ψ))).continuous.comp
            (evolutionHomeomorph n).symm.continuous).integrable_of_hasCompactSupport
            ((HasCompactSupport.intro hc fun x hx => by
                have hzero (l : Fin n) :
                    fderiv ℝ (fun y => fderiv ℝ ψ y (basisZ l)) x (basisZ l) = 0 := by
                  apply image_eq_zero_of_notMem_tsupport
                    (f := fun y => fderiv ℝ (fun z => fderiv ℝ ψ z (basisZ l)) y (basisZ l))
                  intro h
                  exact hx (tsupport_evolution_fderiv_apply ψ (basisZ l)
                    (tsupport_evolution_fderiv_apply _ (basisZ l) h))
                simp only [regularizedAdjoint,
                  transportedAdjoint_eq_zero_of_notMem_tsupport ψ hx, hzero,
                  Finset.sum_const_zero, mul_zero, add_zero]).comp_homeomorph (evolutionHomeomorph n).symm) |>.integrableOn
        have hA := htest 0
        have hD := (htest 1).sub hA
        have hprod (j : ℕ) (f : KineticPoint n → ℝ) (hf : IntegrableOn f (evolutionPastOpenCylinder Ω γ τ) volume) :
            IntegrableOn (fun p => v j p * f p) (evolutionPastOpenCylinder Ω γ τ) volume := by
          apply hf.bdd_mul (hv j).1.aestronglyMeasurable
          simpa using hb j
        have hsplit (j : ℕ) :
            (∫ p in (evolutionPastOpenCylinder Ω γ τ), v j p * A p) + ε j * (∫ p in (evolutionPastOpenCylinder Ω γ τ), v j p * D p) = 0 := by
          have heq := (hv j).2 ψ hψ hc hs
          simp at heq
          have hid : (fun p => v j p * regularizedAdjoint B b (ε j) ψ
              ((evolutionHomeomorph n).symm p)) =
              (fun p => v j p * A p + ε j * (v j p * D p)) := by
            funext p
            dsimp [A, D, regularizedAdjoint]
            ring
          rwa [hid, integral_add (hprod j A hA) ((hprod j D hD).const_mul (ε j)),
            integral_const_mul] at heq
        have hz : Tendsto (fun j => (∫ p in (evolutionPastOpenCylinder Ω γ τ), v j p * A p) +
            ε j * (∫ p in (evolutionPastOpenCylinder Ω γ τ), v j p * D p)) atTop (𝓝 0) := by
          simp_all
        have heq := tendsto_nhds_unique ((hlim A hA).add (hεlim.mul (hlim D hD))) hz
        simp at heq
        simpa [A, regularizedAdjoint, add_zero] using heq

/-- A smooth representative of the zero-source weak equation satisfies the equation
pointwise in the original kinetic coordinates. -/
theorem transportedForwardOperator_eq_zero_of_smooth_weak {n : ℕ}
    {B : FullKineticCoefficient n} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B) {b : Vec n → Vec n}
    (hb : IsSmoothDrift b) {U : Set (KineticPoint n)} (hU : IsOpen U)
    {u V : KineticPoint n → ℝ}
    (hu : IsKineticWeakTransportedSolution B b U u (fun _ => 0))
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (V ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' U)) (hrep : u =ᵐ[volume.restrict U] V) :
    ∀ p ∈ U, transportedForwardOperator B b V p = 0 := by
  have hw : IsKineticWeakTransportedSolution B b U V (fun _ => 0) := by
    refine ⟨(locallyIntegrableOn_congr hrep).mp hu.1, ?_⟩
    intro ψ hψ hc hs
    rw [← hu.2 ψ hψ hc hs]
    apply integral_congr_ae
    filter_upwards [hrep] with p hp
    grind
  have hP := (evolutionHomeomorph n).continuous.isOpen_preimage U hU
  have hreg : IsWeakRegularizedSolution B b 0 (evolutionHomeomorph n ⁻¹' U)
      (V ∘ evolutionHomeomorph n) (fun _ => 0) := by
    simpa [IsWeakRegularizedSolution, IsWeakTransportedSolution,
      IsDistributionalSolution, regularizedAdjoint, sub_zero] using (isWeakTransportedSolution_comp_iff B b U V (fun _ => 0)).mpr hw
  intro p hpin
  let x := (evolutionHomeomorph n).symm p
  have hx : x ∈ evolutionHomeomorph n ⁻¹' U := by aesop
  have heq := (regularizedOperator_eq_zero_of_smooth_weak hP hB hBs hb 0 hV hreg) x hx
  rw [regularizedOperator_comp 0 ((hV.contDiffAt (hP.mem_nhds hx)).of_le (by simp)),
    zero_mul, add_zero] at heq
  simpa [x] using heq

theorem tendsto_quadratic_tail (K : ℝ) :
    Tendsto (fun N : ℕ => K / (N + 1) ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))

/-- A sequence with the quadratic tail bound `|a M - a N| ≤ K / (N+1)²` (`M ≥ N`) is Cauchy. -/
theorem cauchySeq_of_quadratic_tail {a : ℕ → ℝ} {K : ℝ}
    (h : ∀ N M , N ≤ M → |a M - a N| ≤ K / (N + 1) ^ 2) : CauchySeq a := by
  refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (K / (N + 1) ^ 2)) ?_ ?_
  · intro n m N hn hm
    rw [Real.dist_eq]
    grind
  · simpa using (tendsto_quadratic_tail K).const_mul 2

/-- A large transported coordinate has large Euclidean norm square. -/
theorem sq_lt_vecNormSq_of_lt_norm {n : ℕ} {z : Vec n} {r : ℝ} (hr : 0 ≤ r) (hz : r < ‖z‖) :
    r ^ 2 < vecNormSq z := by
  by_contra hcon
  push Not at hcon
  have : ‖z‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hr]
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (by linarith [sq_apply_le_vecNormSq z i]) hr
  linarith

/-- The smooth cutoff of both phase-space coordinates at scale `N + 1`. -/
def conservationDatum {n : ℕ} (N : ℕ) : BoundedBorel (EvolutionAmbientState n) :=
  ⟨fun x => zCutoffN n N x.1 * zCutoffN n N x.2,
    ((contDiff_zCutoffN n N).continuous.measurable.comp measurable_fst).mul
      ((contDiff_zCutoffN n N).continuous.measurable.comp measurable_snd),
    1, zero_le_one, fun x => by
      rw [abs_of_nonneg (mul_nonneg (zCutoffN_mem_Icc n N x.1).1 (zCutoffN_mem_Icc n N x.2).1)]
      exact mul_le_one₀ (zCutoffN_mem_Icc n N x.1).2 (zCutoffN_mem_Icc n N x.2).1
        (zCutoffN_mem_Icc n N x.2).2⟩

/-- The cutoffs take values in the unit interval. -/
theorem conservationDatum_bounds {n : ℕ} (N : ℕ) (x : EvolutionAmbientState n) :
    0 ≤ conservationDatum N x ∧ conservationDatum N x ≤ 1 :=
  ⟨mul_nonneg (zCutoffN_mem_Icc n N x.1).1 (zCutoffN_mem_Icc n N x.2).1,
    mul_le_one₀ (zCutoffN_mem_Icc n N x.1).2 (zCutoffN_mem_Icc n N x.2).1
      (zCutoffN_mem_Icc n N x.2).2⟩

/-- The cutoffs are smooth with compact support. -/
theorem conservationDatum_smooth {n : ℕ} (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (conservationDatum (n := n) N) ∧
      HasCompactSupport (conservationDatum (n := n) N) :=
  ⟨((contDiff_zCutoffN n N).comp contDiff_fst).mul ((contDiff_zCutoffN n N).comp contDiff_snd),
    .of_support_subset_isCompact ((hasCompactSupport_zCutoffN n N).prod (hasCompactSupport_zCutoffN n N))
      fun _ hx => ⟨subset_tsupport _ (left_ne_zero_of_mul hx), subset_tsupport _ (right_ne_zero_of_mul hx)⟩⟩

/-- Every fixed state eventually lies in the unit region of the cutoffs. -/
theorem conservationDatum_eventually_one {n : ℕ} (x : EvolutionAmbientState n) :
    ∀ᶠ N in atTop, conservationDatum N x = 1 := by
  filter_upwards [eventually_ge_atTop ⌈max ‖x.1‖ ‖x.2‖⌉₊] with N hN
  have h := Nat.ceil_le.mp hN
  change zCutoffN n N x.1 * zCutoffN n N x.2 = 1
  rw [zCutoffN_eq_one (by linarith [le_max_left ‖x.1‖ ‖x.2‖]),
    zCutoffN_eq_one (by linarith [le_max_right ‖x.1‖ ‖x.2‖]), mul_one]

/-- The cutoff deficit has a vanishing quadratic-tail bound. -/
theorem conservationDatum_deficit {n : ℕ} (N : ℕ) (x : EvolutionAmbientState n) :
    1 - conservationDatum N x ≤ (1 + vecNormSq x.1 + vecNormSq x.2) / (N + 1) ^ 2 := by
  have hR : 0 < (N : ℝ) + 1 := by positivity
  have hx1 := vecNormSq_nonneg x.1
  have hx2 := vecNormSq_nonneg x.2
  rw [le_div_iff₀ (by positivity)]
  by_cases h : ‖x.1‖ ≤ N + 1 ∧ ‖x.2‖ ≤ N + 1
  · change (1 - zCutoffN n N x.1 * zCutoffN n N x.2) * _ ≤ _
    rw [zCutoffN_eq_one h.1, zCutoffN_eq_one h.2]
    linarith
  · have hs : ((N : ℝ) + 1) ^ 2 ≤ vecNormSq x.1 + vecNormSq x.2 := by
      rcases not_and_or.mp h with h | h <;> linarith [sq_lt_vecNormSq_of_lt_norm hR.le (lt_of_not_ge h)]
    nlinarith [mul_nonneg (conservationDatum_bounds N x).1 (sq_nonneg ((N : ℝ) + 1))]

/-- Multiply a bounded datum by the compact cutoff in both physical coordinates. -/
def boundedConservationDatum {n : ℕ} (F : BoundedBorel (EvolutionAmbientState n)) (N : ℕ) :
    BoundedBorel (EvolutionAmbientState n) :=
  ⟨fun x => F x * conservationDatum N x, F.measurable.mul (conservationDatum N).measurable, by
    obtain ⟨C, hC0, hC⟩ := F.exists_bound
    refine ⟨C, hC0, fun x => ?_⟩
    rw [abs_mul, abs_of_nonneg (conservationDatum_bounds N x).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (conservationDatum_bounds N x).2).trans (hC x)⟩

/-- The compact approximation has the same absolute bound as its terminal datum. -/
theorem boundedConservationDatum_bound {n : ℕ} (F : BoundedBorel (EvolutionAmbientState n))
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) (N : ℕ) (x : EvolutionAmbientState n) :
    |boundedConservationDatum F N x| ≤ C := by
  change |F x * conservationDatum N x| ≤ C
  rw [abs_mul, abs_of_nonneg (conservationDatum_bounds N x).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (conservationDatum_bounds N x).2).trans (hC x)

/-- The compact approximations converge at a quadratic rate relative to the growth weight. -/
theorem boundedConservationDatum_sub {n : ℕ} (F : BoundedBorel (EvolutionAmbientState n))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |F x| ≤ C)
    {N M : ℕ} (hNM : N ≤ M) (x : EvolutionAmbientState n) :
    |boundedConservationDatum F M x - boundedConservationDatum F N x| ≤
      C / (N + 1) ^ 2 * (1 + vecNormSq x.1 + vecNormSq x.2) := by
  have hR : 0 ≤ 1 + vecNormSq x.1 + vecNormSq x.2 := by
    linarith [vecNormSq_nonneg x.1, vecNormSq_nonneg x.2]
  have hM : 1 - conservationDatum M x ≤ (1 + vecNormSq x.1 + vecNormSq x.2) / (N + 1) ^ 2 :=
    (conservationDatum_deficit M x).trans (by gcongr)
  change |F x * conservationDatum M x - F x * conservationDatum N x| ≤ _
  rw [← mul_sub, abs_mul, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul (hC x) (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _) hC0 <;>
    linarith [conservationDatum_deficit N x, (conservationDatum_bounds N x).2,
      (conservationDatum_bounds M x).2]

/-- A bounded smooth datum supported in the terminal states has a classical solution, represented by
the terminal measures. -/
theorem exists_bounded_terminalSolution {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) {τ : ℝ}
    (F : BoundedBorel (EvolutionAmbientState n)) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFs : tsupport F ⊆ evolutionStateSet Ω γ τ) :
    ∃ V, IsClassicalTerminalSolution Ω γ B b τ F V ∧
      ∀ σ (hστ : σ ≤ τ) (s : EvolutionState Ω γ σ), V ⟨σ, s.1.1, s.1.2⟩ =
        ∫ x, F x ∂terminalMeasure hev (evolutionQueryOfState Ω γ σ τ hστ s) := by
  obtain ⟨C, hC0, hC⟩ := F.exists_bound
  have hcut (N : ℕ) : IsSmoothCompactTerminalDatum Ω γ τ (boundedConservationDatum F N) :=
    ⟨hF.mul (conservationDatum_smooth N).1, (conservationDatum_smooth N).2.mul_left,
      tsupport_mul_subset_left.trans hFs⟩
  choose u hu hub _ using fun N => hev.hEx τ _ (hcut N)
  replace hub := fun N => hub N C hC0 (boundedConservationDatum_bound F hC N)
  let :=
    (KineticPoint.homeomorphProd n).isEmbedding.secondCountableTopology
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hev.hΩ
  let S := evolutionPastClosedCylinder Ω γ τ
  let U := evolutionPastOpenCylinder Ω γ τ
  have hU := isOpen_evolutionPastOpenCylinder hΩo hev.hγ.1 τ
  have hUS : U ⊆ S := fun p hp => ⟨hp.1.le, subset_closure hp.2⟩
  obtain ⟨Ct, hCt⟩ := classical_sub_le_growthBarrier hΩo hev.hγ.1 hev.hlam hev.hB_ell hev.hb_lipschitz
  -- tail bound
  have hTail : ∀ N M , N ≤ M → ∀ p ∈ S,
      |u M p - u N p| ≤ C / (N + 1) ^ 2 * growthBarrier Ct τ p := by
    intro N M hNM p hp
    have hc : 0 ≤ C / (N + 1) ^ 2 := by positivity
    have h1 := hCt τ (boundedConservationDatum F M) (boundedConservationDatum F N) (u M) (u N) _ hc (hu M) (hu N)
      (fun x _ => (le_abs_self _).trans (boundedConservationDatum_sub F hC0 hC hNM x)) p hp
    have h2 := hCt τ (boundedConservationDatum F N) (boundedConservationDatum F M) (u N) (u M) _ hc (hu N) (hu M)
      (fun x _ => (le_abs_self _).trans (by
          rw [abs_sub_comm]
          exact boundedConservationDatum_sub F hC0 hC hNM x)) p hp
    rw [abs_le]
    constructor <;> linarith
  have hlimex := fun p hp =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_quadratic_tail
       (fun N M hNM => by
        have := hTail N M hNM p hp
        rwa [div_mul_eq_mul_div] at this))
  let V := fun p => limUnder atTop (fun N => u N p)
  have hV := fun p hp =>
    tendsto_nhds_limUnder (hlimex p hp)
  -- the limit is bounded and satisfies the tail bound
  have hVbd := fun p hp =>
    le_of_tendsto' ((hV p hp).abs) (fun N => hub N p hp)
  have hVtail : ∀ N , ∀ p ∈ S,
      |V p - u N p| ≤ C / (N + 1) ^ 2 * growthBarrier Ct τ p := by
    intro N p hp
    refine le_of_tendsto ((hV p hp).sub_const (u N p) |>.abs) ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact hTail N M hM p hp
  -- continuity on the closed cylinder
  have hcont : ContinuousOn V S := by
    have hloc : TendstoLocallyUniformlyOn (u) V atTop S := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      refine ⟨S ∩ {q | growthBarrier Ct τ q < growthBarrier Ct τ x + 1}, ?_, ?_⟩
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((continuous_growthBarrier Ct τ).continuousAt.eventually_lt continuousAt_const
            (lt_add_one _) |>.mono fun q hq => hq))
      · have hlim := tendsto_quadratic_tail (C * (growthBarrier Ct τ x + 1))
        filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN y hy
        rw [Real.dist_eq]
        have h1 := hVtail N y hy.1
        have h2 : C / (N + 1) ^ 2 * growthBarrier Ct τ y ≤
            C * (growthBarrier Ct τ x + 1) / (N + 1) ^ 2 := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hy.2.le hC0
        linarith
    exact hloc.continuousOn (Eventually.of_forall fun N => (hu N).2.1).frequently
  -- terminal and lateral values
  have hdat (x : EvolutionAmbientState n) :
      (fun _ => F x) =ᶠ[atTop] fun N => boundedConservationDatum F N x := by
    filter_upwards [conservationDatum_eventually_one x] with N hN
    change F x = F x * conservationDatum N x
    rw [hN, mul_one]
  have hterm : ∀ p ∈ evolutionTerminalClosure Ω γ τ, V p = F (p.position, p.velocity) := by
    intro p hp
    refine tendsto_nhds_unique (hV p ⟨hp.1.le, hp.1 ▸ hp.2⟩) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hdat (p.position, p.velocity)] with N hN
    rw [(hu N).2.2.2.2.1 p hp, ← hN]
  have hlat : ∀ p ∈ evolutionLateralFrontier Ω γ τ, V p = 0 := by
    intro p hp
    have hpS : p ∈ S := ⟨hp.1, frontier_subset_closure hp.2⟩
    refine tendsto_nhds_unique (hV p hpS) ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
    exact ((hu N).2.2.2.2.2 p hp).symm
  -- weak equation, Hörmander, pointwise equation
  have hweak : IsKineticWeakTransportedSolution B b U V (fun _ => 0) := by
    refine weak_transport_equation_of_vanishing_viscosity n lam Lam m L_b
      Ω γ B b hev.hB_smooth hev.hb_smooth τ
      (fun _ => 0) tendsto_const_nhds u V C ?_ ?_ ?_ ?_ ?_
    · intro N
      exact classical_viscous_terminalSolution_isWeak hΩo hev.hγ.1 hev.hB_smooth hev.hB_symm hev.hb_smooth
        ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ _ _).2 (hu N))
    · intro N
      filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      exact hub N p (hUS hp)
    · exact (hcont.mono hUS).aestronglyMeasurable hU.measurableSet
    · filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      exact hVbd p (hUS hp)
    · intro ψ hψ
      refine tendsto_integral_of_dominated_convergence (fun p => C * |ψ p|) ?_ ?_ ?_ ?_
      · intro N
        exact (((hu N).2.1.mono hUS).aestronglyMeasurable hU.measurableSet).mul
          hψ.aestronglyMeasurable
      · exact hψ.norm.const_mul C
      · intro N
        filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hub N p (hUS hp)) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
        exact (hV p (hUS hp)).mul_const _
  obtain ⟨V', hV', hrep⟩ := exists_smooth_kinetic_representative hev.hlam hev.hB_smooth hev.hB_ell
    hev.hb_smooth hev.hm hev.hb_coercive U hU V hweak
  have hcontP :=
    (hcont.mono hUS).comp (evolutionHomeomorph n).continuous.continuousOn (fun x hx => hx)
  have hEq := eqOn_of_ae_eq_of_continuousOn_kinetic hU hcontP hV'.continuousOn hrep
  have hVsmooth := hV'.congr fun x hx => hEq hx
  refine ⟨V, ⟨⟨C, hC0, hVbd⟩, hcont, ?_, ?_, hterm, hlat⟩, fun σ hστ s => ?_⟩
  · rw [evolutionPastInteriorRaw_eq_image]
    exact contDiffOn_comp_evolutionHomeomorph_iff.mp hVsmooth
  · exact transportedForwardOperator_eq_zero_of_smooth_weak hev.hB_smooth hev.hB_symm hev.hb_smooth hU
      hweak hVsmooth (Filter.EventuallyEq.refl _ _)
  · have hspec := terminalMeasure_spec hev (evolutionQueryOfState Ω γ σ τ hστ s)
    have : IsFiniteMeasure (terminalMeasure hev (evolutionQueryOfState Ω γ σ τ hστ s)) :=
      ⟨hspec.1.trans_lt ENNReal.one_lt_top⟩
    refine tendsto_nhds_unique ((hV _ (mk_mem_evolutionPastClosedCylinder hστ s)).congr fun N =>
      ((hspec.2.2 _ (hcut N)).trans
        (terminalValue_eq_of_solution hev σ τ hστ s _ (hcut N) (u N) (hu N))).symm) ?_
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun N => (boundedConservationDatum F N).measurable.aestronglyMeasurable) (integrable_const C)
      (fun N => Eventually.of_forall (boundedConservationDatum_bound F hC N))
      (Eventually.of_forall fun x => tendsto_const_nhds.congr' (hdat x))

/-- The fiber kernel of a moving fiber kernel with master measures `μ q` is `κ`. -/
theorem fiberKernel_eq_terminalFiberKernel_of_master_eq {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = terminalMeasure hev q) (σ τ : ℝ) (hστ : σ ≤ τ) :
    K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ τ hστ = terminalFiberKernel hev σ τ hστ := by
  refine ProbabilityTheory.Kernel.ext fun p => ?_
  rw [MovingFiberKernel.fiberKernel_apply, hK]
  rfl

/-- Endpoint identity of the scalar marginal kernel (clause 8). -/
theorem parabolicMarginalKernel_self_of_master_eq {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = terminalMeasure hev q) (σ : ℝ) :
    parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ σ le_rfl =
      ProbabilityTheory.Kernel.id := by
  refine ProbabilityTheory.Kernel.ext fun y => ?_
  -- Endpoint identity of the fiber kernel for a kernel with master measures `μ q`.
  have hasEndpoint_of_master_eq : K.HasEndpoint (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) := fun σ => by
    rw [fiberKernel_eq_terminalFiberKernel_of_master_eq hev K hK]
    exact terminalFiberKernel_self hev σ
  rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ σ), hasEndpoint_of_master_eq,
    ProbabilityTheory.Kernel.id_apply]
  exact Measure.map_dirac' (MovingFiberKernel.measurable_firstPosition Ω γ σ)
    (positionStateZero Ω γ σ y)

/-- Chapman-Kolmogorov for the scalar marginal kernels (clause 9), from the Chapman-Kolmogorov
identity `hComp` of the fiber kernel and the marginal independence. -/
theorem parabolicMarginalKernel_comp_of_master_eq {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = terminalMeasure hev q)
    (hBz : ∀ σ y z z', B σ y z = B σ y z')
    (hComp : K.HasComposition (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ))
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) :
    parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ)
        σ τ (hσr.trans hrτ) =
      parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) r τ hrτ ∘ₖ
        parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ r hσr := by
  refine ProbabilityTheory.Kernel.ext fun y => Measure.ext fun s hs => ?_
  have hfirst :=
    MovingFiberKernel.measurable_firstPosition Ω γ
  have hind : ∀ x ,
      parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) r τ hrτ
          (MovingFiberKernel.firstPosition Ω γ r x) =
        K.fiberFirstMarginal (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) r τ hrτ x := by
    intro x
    have := parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq hev K hK hBz r τ hrτ (MovingFiberKernel.firstPosition Ω γ r x) x.1.2
    exact this
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hs]
  rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (hfirst τ), Measure.map_apply (hfirst τ) hs,
    hComp σ r τ hσr hrτ, ProbabilityTheory.Kernel.comp_apply' _ _ _ (hfirst τ hs)]
  have hmarg : parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ)
      σ r hσr y =
      Measure.map (MovingFiberKernel.firstPosition Ω γ r)
        (K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ r hσr
          (positionStateZero Ω γ σ y)) := by
    rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
      ProbabilityTheory.Kernel.map_apply _ (hfirst r)]
  rw [hmarg, lintegral_map ((parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ)
      r τ hrτ).measurable_coe hs) (hfirst r)]
  refine lintegral_congr fun x => ?_
  rw [hind x, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (hfirst τ), Measure.map_apply (hfirst τ) hs]

/-- The full parabolic marginal package of the terminal evolution (companion paper,
Proposition 2.1), for every moving fiber kernel `K` whose master measures are the terminal
measures `μ q`, with ONE shared operator family `Q₀ = marginalOperators K`. The
Chapman-Kolmogorov identity `hComp` of the fiber kernel (Proposition 2.1, composition) is
used for the two Chapman-Kolmogorov clauses; Hörmander enters only through `hH`. -/
theorem terminalMarginal_properties_of_master_eq {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = terminalMeasure hev q)
    (hComp : K.HasComposition (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ)) :
    HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) B K := by
  intro hBz
  have hCK := parabolicMarginalKernel_comp_of_master_eq hev K hK hBz hComp
  have hQ := marginalOperators_apply K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ)
  refine ⟨marginalOperators K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun σ τ hστ y z =>
      parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq hev K
        hK hBz σ τ hστ y z
  · intro σ
    refine LinearMap.ext fun f => BoundedBorel.ext fun y => ?_
    rw [hQ, parabolicMarginalKernel_self_of_master_eq hev K hK,
      ProbabilityTheory.Kernel.id_apply, integral_dirac' _ _ f.measurable.stronglyMeasurable]
    rfl
  · exact fun σ τ hστ f hf =>
      marginalOperators_nonneg K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ τ hστ f hf
  · exact fun σ τ hστ =>
      marginalOperators_one_le K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ τ hστ
  · intro σ r τ hσr hrτ
    refine LinearMap.ext fun f => BoundedBorel.ext fun y => ?_
    have h1 := isFiniteKernel_parabolicMarginalKernel K
      (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ r hσr
    have h2 := isFiniteKernel_parabolicMarginalKernel K
      (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) r τ hrτ
    rw [LinearMap.comp_apply, hQ, hCK σ r τ hσr hrτ,
      ProbabilityTheory.Kernel.integral_comp (integrable_boundedBorel f _)]
    grind
  · grind
  · exact fun E hE => measurable_parabolicMarginalAmbientMeasure K
      (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) E hE
  · exact parabolicMarginalKernel_self_of_master_eq hev K hK
  · assumption
  · intro τ F hF
    -- **Scalar marginal solution** (Proposition 2.1, scalar clause), for
    -- every moving fiber kernel `K` whose master measures are the terminal measures `μ q`. If `B` does
    -- not depend on the transported coordinate, the canonical marginal integral
    -- `V(σ, y) = ∫ F(y') dK_{σ,τ}` is the unique classical scalar terminal solution with datum
    -- `F` and zero lateral trace. The Hörmander input `hH` is used for the interior smoothness
    -- of the cutoff limit.
    obtain ⟨V, hV1, hV2, hV3⟩ : ∃ V ,
          IsClassicalScalarTerminalSolution Ω γ B τ F V ∧
          (∀ σ hστ y,
            V (σ, y.1) = ∫ y', F y'.1 ∂(parabolicMarginalKernel K
              (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ τ hστ y)) ∧
          (∀ W ,
            IsClassicalScalarTerminalSolution Ω γ B τ F W →
              EqOn W V (scalarPastClosedCylinder Ω γ τ)) := by
      have hΩo := isOpen_of_isAdmissibleEvolutionDomain hev.hΩ
      obtain ⟨V, hVcl, hint⟩ := exists_bounded_terminalSolution hev (lowerDatum F)
        (hF.1.comp contDiff_fst) fun x hx =>
          ⟨hF.2.2 (tsupport_comp_subset_preimage F continuous_fst hx), mem_univ _⟩
      have hshift : ∀ σ (hστ : σ ≤ τ) (s : EvolutionState Ω γ σ) h,
          V ⟨σ, s.1.1, s.1.2 + h⟩ = V ⟨σ, s.1.1, s.1.2⟩ := by
        intro σ hστ s h
        have e1 := hint σ hστ (evolutionStateShift Ω γ σ h s)
        rw [← terminalMeasure_shift hev hBz σ τ hστ h s,
          integral_map (measurable_ambientShift h).aemeasurable
            (lowerDatum F).measurable.aestronglyMeasurable] at e1
        exact e1.trans (hint σ hστ s).symm
      have hzind : ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, V p = V ⟨p.time, p.position, 0⟩ := by
        intro p hp
        by_cases hy : p.position ∈ movingDomain Ω γ p.time
        · have := hshift p.time hp.1 ⟨(p.position, 0), ⟨hy, mem_univ _⟩⟩ p.velocity
          simpa using this
        · have hf : p.position ∈ frontier (movingDomain Ω γ p.time) := by
            rw [(isOpen_movingDomain hΩo p.time).frontier_eq]
            exact ⟨hp.2, hy⟩
          rw [hVcl.2.2.2.2.2 p ⟨hp.1, hf⟩, hVcl.2.2.2.2.2 ⟨p.time, p.position, 0⟩ ⟨hp.1, hf⟩]
      refine ⟨fun q => V ⟨q.1, q.2, 0⟩, hVcl.toScalar hzind, ?_, ?_⟩
      · intro σ hστ y
        have hrhs : ∫ y', F y'.1 ∂(parabolicMarginalKernel K
            (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ τ hστ y) =
            ∫ x, lowerDatum F x ∂(terminalMeasure hev (evolutionQueryOfState Ω γ σ τ hστ
              (positionStateZero Ω γ σ y))) := by
          rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
            ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
            integral_map (MovingFiberKernel.measurable_firstPosition Ω γ τ).aemeasurable
              (f := fun y' : EvolutionPosition Ω γ τ => (F : Vec n → ℝ) y'.1)
              (F.measurable.comp measurable_subtype_coe).aestronglyMeasurable, ← hK,
            ← MovingFiberKernel.map_fiberKernel_eq_master K
              (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ τ hστ (positionStateZero Ω γ σ y),
            integral_map measurable_subtype_coe.aemeasurable
              (lowerDatum F).measurable.aestronglyMeasurable]
          rfl
        rw [hrhs]
        exact hint σ hστ (positionStateZero Ω γ σ y)
      · intro W hW q hq
        exact (IsClassicalTerminalSolution.eqOn_of_lam hΩo hev.hγ.1 hev.hlam hev.hB_ell hev.hb_lipschitz
          (hW.toKinetic hBz) hVcl) (show (⟨q.1, q.2, 0⟩ : KineticPoint n) ∈ evolutionPastClosedCylinder Ω γ τ from hq)
    exact ⟨V, hV1, fun σ hστ y =>
      (hV2 σ hστ y).trans (hQ σ τ hστ (terminalPositionDatum F) y).symm, hV3⟩

open Metric in
/-- Domination criterion: a finite measure `ν` supported on the open set `U` is dominated by the
finite measure `μ` if the integral inequality holds for all smooth compactly supported
nonnegative `f` with `tsupport f ⊆ U`. -/
theorem measure_le_of_smooth_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E} (hU : IsOpen U) {ν μ : Measure E}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hν : ν.restrict U = ν)
    (h : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ) :
    ν ≤ μ := by
  have hopen : ∀ V , IsOpen V → V ⊆ U → ν V ≤ μ V := by
    intro V hV hVU
    rw [hV.measure_eq_iSup_isCompact ν]
    refine iSup_le fun K => iSup_le fun hKV => iSup_le fun hK => ?_
    obtain ⟨f, hfs, hfc, hfV, hf01, hfK⟩ := exists_smooth_bump_of_isCompact_subset_isOpen hK hV hKV
    have hcont := hfs.continuous
    have hnn := fun x => (hf01 x).1
    calc ν K = ∫⁻ x, K.indicator 1 x ∂ν := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ K
        · simp_all
        simp_all
      _ = _ :=
        (ofReal_integral_eq_lintegral_ofReal (hcont.integrable_of_hasCompactSupport hfc) (Filter.Eventually.of_forall hnn)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (h f hfs hfc (hfV.trans hVU) hnn)
      _ = _ :=
        ofReal_integral_eq_lintegral_ofReal (hcont.integrable_of_hasCompactSupport hfc) (Filter.Eventually.of_forall hnn)
      _ ≤ ∫⁻ x, V.indicator 1 x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ V
        · simp_all
        · have := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hfV hx'))
          simp_all
      _ = _ := lintegral_indicator_one hV.measurableSet
  rw [Measure.le_iff]
  intro A hA
  have hνA : ν A = ν (A ∩ U) := by
    conv_lhs => rw [← hν]
    rw [Measure.restrict_apply hA]
  have hmain : ν (A ∩ U) ≤ μ (A ∩ U) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨W, hAW, hW, hμW⟩ := Set.exists_isOpen_lt_of_lt (A ∩ U) _ hlt
    have h1 : ν (A ∩ U) ≤ ν (W ∩ U) := measure_mono (subset_inter hAW inter_subset_right)
    have h2 := hopen _ (hW.inter hU) inter_subset_right
    have h3 : μ (W ∩ U) ≤ μ W := measure_mono inter_subset_left
    grind
  rw [hνA]
  exact hmain.trans (measure_mono inter_subset_left)

/-- A classical terminal solution with nonnegative datum is nonnegative on the past closed
cylinder. -/
theorem IsClassicalTerminalSolution.nonneg_of_nonneg {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (hΩ : IsOpen Ω) (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ}
    {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b) {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hF : ∀ q, 0 ≤ F q) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, 0 ≤ u p := by
  intro p hp
  simpa using IsClassicalTerminalSolution.le_of_le hΩ hγ hlam hB hb (IsClassicalTerminalSolution.smul hΩ hγ 0 hu) hu
    (fun y z _ => by simp_all) p hp

/-- A solution on a moving subdomain is dominated by the solution on the large domain with the
same nonnegative datum. -/
theorem classical_le_of_subdomain {n : ℕ} {Ω Ω' : Set (Vec n)} {γ γ' : ℝ → Vec n}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hγ : Continuous γ) (hγ' : Continuous γ')
    (hsub : ∀ σ, movingDomain Ω' γ' σ ⊆ movingDomain Ω γ σ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ}
    {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b) {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u u' : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hu' : IsClassicalTerminalSolution Ω' γ' B b τ F u') (hF : ∀ q, 0 ≤ F q) :
    ∀ p ∈ evolutionPastClosedCylinder Ω' γ' τ, u' p ≤ u p := by
  have hnn := hu.nonneg_of_nonneg hΩ hγ hlam hB hb hF
  have hcl :=
    fun t => closure_mono (hsub t)
  have hu0 := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu
  have hu0' := (isClassicalViscousTerminalSolution_zero_iff Ω' γ' B b τ F u').2 hu'
  have hslab' : ∀ a, movingClosedSlab Ω' γ' a τ ⊆ evolutionPastClosedCylinder Ω' γ' τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hslab : ∀ a, movingClosedSlab Ω' γ' a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hcl _ hp.2.2⟩
  have hact' : ∀ a, movingActiveSlab Ω' γ' a τ ⊆ evolutionPastOpenCylinder Ω' γ' τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω' γ' a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hsub _ hp.2.2⟩
  obtain ⟨C', -, hC'⟩ := hu'.1
  obtain ⟨C, -, hC⟩ := hu.1
  intro p₀ hp₀
  have hres := growth_comparison (u := fun q => u' q - u q) hΩ' hγ'
    hlam hB hb le_rfl zero_le_one ?_ ?_ ?_ ?_ ?_ ?_ p₀ ⟨le_rfl, hp₀.1, hp₀.2⟩
  · linarith
  · refine ⟨C' + C, fun p hp => ?_⟩
    grind
  · exact (hu0'.2.1.mono (hslab' _)).sub (hu0.2.1.mono (hslab _))
  · intro p hp
    exact (hu0'.isSliceRegularAt hΩ' hγ' (hact' _ hp)).sub
      (hu0.isSliceRegularAt hΩ hγ (hact _ hp))
  · intro p hp
    rw [viscousTransportedOperator_sub (hu0'.isSliceRegularAt hΩ' hγ' (hact' _ hp)) (hu0.isSliceRegularAt hΩ hγ (hact _ hp)), hu0'.2.2.2.1 p (hact' _ hp),
      hu0.2.2.2.1 p (hact _ hp)]
    simp
  · intro p hp hpT
    show u' p - u p ≤ 0
    rw [hu0'.2.2.2.2.1 p ⟨hpT, hpT ▸ hp.2.2⟩, hu0.2.2.2.2.1 p ⟨hpT, hcl _ (hpT ▸ hp.2.2)⟩]
    simp
  · intro p hp hfr
    show u' p - u p ≤ 0
    rw [hu0'.2.2.2.2.2 p ⟨hp.2.1, hfr⟩]
    grind

/-- Domain domination for every moving fiber kernel `K` whose master measures are the
terminal measures `μ q` (the master kernel `K₀` is such a kernel by definition): ANY
smaller admissible problem `(Ω', γ', P', K')` satisfying the complete eight-clause antecedent of
the fourteenth conjunct is zero-extension dominated by `K`. -/
theorem terminalKernel_domain_domination_of_master_eq {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = terminalMeasure hev q) :
    ∀ Ω' γ'
            hΩ'
            (hγ' : IsContinuousPiecewiseC1 γ')
            hsub
            (P' : TerminalOperatorFamily Ω' γ')
            K',
          ((∀ τ F,
              IsSmoothCompactTerminalDatum Ω' γ' τ F →
                ∃ u ,
                  IsClassicalTerminalSolution Ω' γ' B b τ F u ∧
                  (∀ σ hστ
                      p,
                    u ⟨σ, p.1.1, p.1.2⟩ =
                      P' σ τ hστ (terminalStateDatum F) p) ∧
                  (∀ v ,
                    IsClassicalTerminalSolution Ω' γ' B b τ F v →
                      EqOn v u (evolutionPastClosedCylinder Ω' γ' τ)))) ∧
           (∀ σ,
             P' σ σ le_rfl =
               LinearMap.id) ∧
           (∀ σ τ hστ
               f,
             0 ≤ f → 0 ≤ P' σ τ hστ f) ∧
           (∀ σ τ hστ,
             P' σ τ hστ 1 ≤
               1) ∧
           (∀ σ r τ hσr hrτ,
             P' σ τ (hσr.trans hrτ) =
               (P' σ r hσr).comp (P' r τ hrτ)) ∧
           (∀ σ τ hστ
               p
               f,
             P' σ τ hστ f p =
               ∫ q, f q ∂(K'.fiberKernel
                 (measurableSet_of_isAdmissibleEvolutionDomain hΩ')
                 σ τ hστ p)) ∧
           MovingFiberKernel.HasEndpoint K'
             (measurableSet_of_isAdmissibleEvolutionDomain hΩ') ∧
           MovingFiberKernel.HasComposition K'
             (measurableSet_of_isAdmissibleEvolutionDomain hΩ') →
          MovingFiberKernel.IsZeroExtensionDominatedBy K' K hsub := by
  rintro Ω' γ' hΩ' hγ' hsub P' K' ⟨h1, -, -, -, -, h6, -, -⟩ q'
  rw [hK]
  -- Domain domination at the level of master measures, from clauses 1 and 6 of the antecedent only:
  -- the master measure of ANY small kernel `K'` with the clause-1 solution representation and the
  -- clause-6 operator integral is dominated by the terminal measure of the corresponding large query.
  obtain ⟨⟨σ, τ, w⟩, hστ, hw⟩ := q'
  have hΩo' := isOpen_of_isAdmissibleEvolutionDomain hΩ'
  have hspec := terminalMeasure_spec hev
    (largeQueryOfSmall hsub ⟨(σ, τ, w), hστ, hw⟩)
  have hfinν : IsFiniteMeasure (K'.master ⟨(σ, τ, w), hστ, hw⟩) :=
    ⟨(K'.mass_le_one ⟨(σ, τ, w), hστ, hw⟩).trans_lt ENNReal.one_lt_top⟩
  have hfinμ : IsFiniteMeasure (terminalMeasure hev (largeQueryOfSmall hsub ⟨(σ, τ, w), hστ, hw⟩)) :=
    ⟨hspec.1.trans_lt ENNReal.one_lt_top⟩
  refine measure_le_of_smooth_integral_le ((isOpen_movingDomain hΩo' τ).prod isOpen_univ) (K'.terminal_support ⟨(σ, τ, w), hστ, hw⟩) ?_
  intro f hfs hfc hfU hfnn
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hfs.continuous
  let F : BoundedBorel (EvolutionAmbientState n) :=
    ⟨f, hfs.continuous.measurable, ⟨max C 0, le_max_right _ _,
      fun x => (hC x).trans (le_max_left _ _)⟩⟩
  have hF : IsSmoothCompactTerminalDatum Ω γ τ F :=
    ⟨hfs, hfc, hfU.trans fun x hx => ⟨hsub τ hx.1, mem_univ _⟩⟩
  obtain ⟨u', hu', hrep, -⟩ := h1 τ F ⟨hfs, hfc, hfU⟩
  obtain ⟨u, hu, -, -⟩ := hev.hEx τ F hF
  have hcmp := classical_le_of_subdomain (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) hΩo' hev.hγ.1 hγ'.1 hsub hev.hlam hev.hB_ell hev.hb_lipschitz
    hu hu' hfnn ⟨σ, w.1, w.2⟩ ⟨hστ, subset_closure hw.1⟩
  -- Clause 6 of the antecedent identifies the integral of a terminal datum against the master
  -- measure of a query with the `P'` value of the restricted datum.
  have integral_master_eq_operator : P' σ ((σ, τ, w).2.1) hστ (terminalStateDatum F) ⟨w, hw⟩ =
        ∫ x, F x ∂(K'.master (evolutionQueryOfState Ω' γ' σ ((σ, τ, w).2.1) hστ ⟨w, hw⟩)) := by
    rw [h6 σ ((σ, τ, w).2.1) hστ ⟨w, hw⟩ (terminalStateDatum F),
      ← MovingFiberKernel.map_fiberKernel_eq_master K'
        (measurableSet_of_isAdmissibleEvolutionDomain hΩ') σ ((σ, τ, w).2.1) hστ ⟨w, hw⟩,
      integral_map measurable_subtype_coe.aemeasurable F.measurable.aestronglyMeasurable]
    rfl
  have hlhs : ∫ x, f x ∂(K'.master ⟨(σ, τ, w), hστ, hw⟩) = u' ⟨σ, w.1, w.2⟩ :=
    ((hrep σ hστ ⟨w, hw⟩).trans (integral_master_eq_operator)).symm
  have hrhs := (hspec.2.2 F hF).trans (terminalValue_eq_of_solution hev σ τ hστ
    ⟨w, ⟨hsub σ hw.1, hw.2⟩⟩ F hF u hu)
  linarith

end KineticAleksandrovChallenge
