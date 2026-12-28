module

public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GFFStructure.GaussianClosure
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Moments.InversionMixedCovariance
public import DOZZ.GFF.RadialEnergy
public import DOZZ.GFFStructure.AnnularWeakLimit
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GFF.Potential
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GMC.Moments.GaussianFDD
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {U : Set ℂ}
  {X : Ω → Distr} {P' : Measure Ω'} {X' : Ω' → Distr} {Xc : Ω → ℂ → ℝ → ℝ} {M : Ω → Measure ℂ}
  {Xc' : Ω' → ℂ → ℝ → ℝ} (γ : ℝ) {M' : Ω' → Measure ℂ} {k m : ℕ} (r : ℝ) (tests : Fin k → TestFn)
  (f : Fin m → BoundedContinuousFunction ℂ ℝ)

/-- Finite families of test evaluations and circle averages have the same joint law for any two
equator GFF models. The mixed covariances are fixed by the test and circle kernel identities. -/
theorem equatorGFF_test_circle_fdd_law (hX : IsEquatorGFF P X) (hX' : IsEquatorGFF P' X') (hXc : IsCircleAverage P X Xc) (hXc' : IsCircleAverage P' X' Xc') (f : Fin k → TestFn) (z : Fin m → ℂ) (r : Fin m → ℝ) :
    Measure.map (fun ω => (fun i => X ω (f i), fun j => Xc ω (z j) (r j))) P =
      Measure.map (fun ω => (fun i => X' ω (f i), fun j => Xc' ω (z j) (r j))) P' := by
  classical
  let T := Fin k ⊕ Fin m
  let q (i : T) := match i with
                   | Sum.inl i => Sum.inr (f i)
                   | Sum.inr j => Sum.inl (z j, r j)
  let U : Ω → T → ℝ := fun ω i =>
    match i with
    | Sum.inl i => X ω (f i)
    | Sum.inr j => Xc ω (z j) (r j)
  let U' : Ω' → T → ℝ := fun ω i =>
    match i with
    | Sum.inl i => X' ω (f i)
    | Sum.inr j => Xc' ω (z j) (r j)
  have hUX  :=
    centeredJointlyGaussian_of_isGaussianProcess  (fun i ω => U ..) (by
      rw [show (fun i  => fun ω => U ω i) =
          (Sum.elim (fun p => fun ω => Xc ω p.1 p.2) fun g => fun ω => X ω g) ∘ q by grind]
      exact (circleAverage_tests_isGaussianProcess X Xc hX hXc).comp_right q) (by
      intro i
      cases i with
      | inl i => apply equatorGFF_test_integral <;> assumption
      | inr j => exact (circleAverage_isGaussianProcess P X Xc hX hXc).2 _ _)
  have hUY  :=
    centeredJointlyGaussian_of_isGaussianProcess  (fun i ω => U' ω i) (by
      rw [show (fun i  => fun ω => U' ..) =
          (Sum.elim (fun p => fun ω => Xc' ω p.1 p.2) fun g => fun ω => X' ω g) ∘ q by grind]
      exact (circleAverage_tests_isGaussianProcess X' Xc' hX' hXc').comp_right q) (by
      intro i
      cases i with
      | inl i => apply equatorGFF_test_integral <;> assumption
      | inr j => exact (circleAverage_isGaussianProcess P' X' Xc' hX' hXc').2 _ _)
  have hUlaw  := map_eq_of_centeredJointlyGaussian_of_covariance_eq hUX hUY (by
      have hsymX A B : gaussianCovariance P A B = gaussianCovariance P B A := by
        unfold gaussianCovariance
        grind
      have hsymY A B : gaussianCovariance P' A B = gaussianCovariance P' B A := by
        unfold gaussianCovariance
        grind
      intro i j
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          simp only [U, U']
          have hXcov g h :
              gaussianCovariance P (fun ω => X ω g) (fun ω => X ω h) = gffCov g h := by
            unfold gaussianCovariance
            exact Eq.trans (by simp [ProbabilityTheory.covariance, equatorGFF_test_integral X hX g, equatorGFF_test_integral X hX h]) (equatorGFF_test_covariance X hX g h)
          have hYcov g h :
              gaussianCovariance P' (fun ω => X' ω g) (fun ω => X' ω h) = gffCov g h := by
            unfold gaussianCovariance
            exact Eq.trans (by simp [ProbabilityTheory.covariance, equatorGFF_test_integral X' hX' g, equatorGFF_test_integral X' hX' h]) (equatorGFF_test_covariance X' hX' g h)
          simp_all
        | inr j =>
          have hx := isCircleAverage_cross_covariance hX (f i) hXc (z j) (r j)
          grind [isCircleAverage_cross_covariance]
      | inr i =>
        cases j with
        | inl j =>
          have hx := isCircleAverage_cross_covariance hX (f j) hXc (z i) (r i)
          grind [isCircleAverage_cross_covariance]
        | inr j =>
          rw [(fun x y r => isCircleAverage_covariance hX x hXc r y),
            (fun x y r => isCircleAverage_covariance hX' x hXc' r y)])
  let π (w : T → ℝ) := (fun i => w (Sum.inl i), fun j => w (Sum.inr j))
  have hπ : Measurable π := by
    apply Measurable.prodMk
    · exact measurable_pi_iff.2 fun i => (measurable_pi_apply (Sum.inl i))
    · exact measurable_pi_iff.2 fun j => (measurable_pi_apply (Sum.inr j))
  have hXmap : Measure.map (fun ω => (fun i => X ω _, fun j => Xc ..)) P =
      (Measure.map U P).map π := (AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable (by
      apply AEMeasurable.of_eval
      intro i
      exact hUX.2.1 i)).symm
  have hYmap : Measure.map (fun ω => (fun i => X' ω _, fun j => Xc' ..)) P' =
      (Measure.map U' P').map π := (AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable (by
      apply AEMeasurable.of_eval
      intro i
      exact hUY.2.1 i)).symm
  grind

/-- Cutoff test integrals are the Wick integrals against the finite GMC reference measure. -/
theorem regularizedGMC_test_integral_eq_reference_wick (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) (f : BoundedContinuousFunction ℂ ℝ) (ω : Ω) :
     ∫ x, f x ∂regularizedGMC P Xc γ r ω  =
      ∫ x, f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
        gaussianVariance P  fun ω' => Xc ω' x r ) ∂gmcReferenceMeasure := by
  let V (x : ℂ) := ∫ ω', Xc ω' x r ^ 2 ∂P
  let D : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ))
  let G (x : ℂ) := ENNReal.ofReal (normPlus x ^ (-4 : ℝ))
  have hVmeas : Measurable V := by
    convert  @circleAverage_variance_measurable Ω _ P hX.1 Xc hXc.1 r  using 1
    funext x
    grind [gaussianVariance, gaussianCovariance]
  have hfield : Measurable  fun x : ℂ => Xc ω x r  :=
    (hXc.1 r).comp (measurable_const.prodMk measurable_id)
  have hnorm : Measurable  normPlus  := by
    unfold normPlus
    fun_prop
  have hnormpos x : 0 < normPlus x :=
    lt_of_lt_of_le one_pos (le_max_left ..)
  have hfactor x :
      (D x).toReal * f x = (G x).toReal * (f x *
        Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * gaussianVariance P
          fun ω' => Xc ω' x r)) := by
    simp only [D, G]
    rw [show V x = gaussianVariance P  fun ω' => Xc ω' x r  by grind [gaussianVariance, gaussianCovariance]]
    grind [Real.rpow_pos_of_pos, ENNReal.toReal_ofReal, mul_nonneg, Real.exp_pos]
  calc
    _ =
        ∫ x, (D x).toReal * f x ∂volume := by
      rw [regularizedGMC, show
          (fun x => ENNReal.ofReal _) = D by
            rfl, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by
          filter_upwards [] with x
          exact ENNReal.ofReal_lt_top)]
      rfl
    _ = ∫ x, (G x).toReal * (f x *
        Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * gaussianVariance P
          fun ω' => Xc ω' x r)) ∂volume := by
      grind
    _ = _ := by
      rw [gmcReferenceMeasure, show
          (fun x => ENNReal.ofReal _) = G by rfl, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by
          filter_upwards [] with x
          exact ENNReal.ofReal_lt_top)]
      rfl

/-- Any finite vector of cutoff test masses has the same law jointly with finitely many field
tests for two equator GFF models. Signed tests are split into their positive and negative parts;
the Wick laws are transferred by `ChaosLawFDD`. -/
theorem equatorGFF_regularized_test_vector_law (hX : IsEquatorGFF P X) (hX' : IsEquatorGFF P' X') (hXc : IsCircleAverage P X Xc) (hXc' : IsCircleAverage P' X' Xc') :
    Measure.map (fun ω => (fun i => X ω (tests i), fun j =>
      ∫ x, f j x ∂regularizedGMC P Xc γ r ω)) P =
    Measure.map (fun ω => (fun i => X' ω (tests i), fun j =>
      ∫ x, f j x ∂regularizedGMC P' Xc' γ r ω)) P' := by
  classical
  let  := hX.1
  let  := hX'.1
  let ν : FiniteMeasure ℂ := ⟨gmcReferenceMeasure,
    ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩⟩
  let N := m + m
  let V : Ω → Fin k → ℝ := fun ω i => X ω (tests i)
  let V' : Ω' → Fin k → ℝ := fun ω i => X' ω (tests i)
  let FX : Ω → ℂ → ℝ := fun ω x => Xc ω x r
  let FY : Ω' → ℂ → ℝ := fun ω x => Xc' ω x r
  let variance (x : ℂ) := (gaussianVariance P fun ω => Xc ω x r).toNNReal
  let wPos (j : Fin m) := max (f j) 0
  let wNeg (j : Fin m) := max (-(f j)) 0
  let weightBCF : Fin N → BoundedContinuousFunction ℂ ℝ := Fin.addCases wPos wNeg
  let weight : Fin N → ℂ → ℝ := fun i => weightBCF i
  let WickX : Ω → Fin N → ℝ := fun ω i =>
    ∫ x, weight i x * Real.exp (γ * FX ω x - γ ^ 2 / 2 * (variance x)) ∂ν
  let WickY : Ω' → Fin N → ℝ := fun ω i =>
    ∫ x, weight i x * Real.exp (γ * FY ω x - γ ^ 2 / 2 * (variance x)) ∂ν
  let LX (ω : Ω) := (V ω, WickX ω)
  let LY (ω : Ω') := (V' ω, WickY ω)
  let A (p : (Fin k → ℝ) × (Fin N → ℝ)) := (p.1, fun j => p.2 (Fin.castAdd m j) - p.2 (Fin.natAdd m j))
  let TargetX (ω : Ω) := (V ω, fun j => ∫ x, f j x ∂regularizedGMC P Xc γ r ω)
  let TargetY (ω : Ω') := (V' ω, fun j => ∫ x, f j x ∂regularizedGMC P' Xc' γ r ω)
  have hV : Measurable V := by
    apply measurable_pi_iff.2
    intro i
    exact (hX.2 (tests i)).1
  have hV' : Measurable V' := by
    apply measurable_pi_iff.2
    intro i
    exact (hX'.2 (tests i)).1
  have hFX : Measurable (fun p : Ω × ℂ => FX p.1 p.2) := hXc.1 r
  have hFY : Measurable (fun p : Ω' × ℂ => FY p.1 p.2) := hXc'.1 r
  have hvariance : Measurable variance := measurable_real_toNNReal.comp
                                      (@circleAverage_variance_measurable Ω _ P hX.1 Xc hXc.1 r)
  have hvariance_nonneg (x : ℂ)  :=
    (circleAverage_gaussian_law_and_variance_nonneg r x hX hXc).2
  have hvariance_real (x : ℂ) : (variance x) =
      gaussianVariance P (fun ω => Xc ω x r) := by
    dsimp [variance]
    simp_all
  have hvariance_eq (x : ℂ) :
      gaussianVariance P (fun ω => Xc ω x r) =
        gaussianVariance P' (fun ω => Xc' ω x r) := by
    have hleft := isCircleAverage_covariance hX x hXc r x r
    have hright := isCircleAverage_covariance hX' x hXc' r x r
    grind [gaussianVariance]
  have hvarianceY_real (x : ℂ) : (variance x) =
      gaussianVariance P' (fun ω => Xc' ω x r) := by
    simp_all
  have hweightCast j : weight (Fin.castAdd m j) = wPos j := by
    grind
  have hweightNat j : weight (Fin.natAdd m j) = wNeg j := by
    grind
  have hweight_meas : ∀ i, Measurable (weight i) := by
    fun_prop
  have hweight_nonneg : ∀ i x, 0 ≤ weight i x := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j x
      rw [hweightCast]
      exact le_max_right _ _
    · intro j x
      rw [hweightNat]
      exact le_max_right _ _
  have hweight_bdd : ∀ i, ∃ C , 0 ≤ C ∧ ∀ x, weight i x ≤ C := by
    have hbound (g : BoundedContinuousFunction ℂ ℝ) (hg : ∀ x, 0 ≤ g x) :
        ∃ C , 0 ≤ C ∧ ∀ x, g x ≤ C := by
      obtain ⟨C, hC⟩ := g.map_bounded'
      have hC0 : 0 ≤ C := by simpa using hC 0 0
      refine ⟨|g 0| + C, by positivity, ?_⟩
      intro x
      have hd : |g x - g 0| ≤ C := by bound
      grind
    tauto
  have hweight_int : ∀ i, Integrable (weight i) ν.normalize := by
    intro i
    obtain ⟨C, hC0, hC⟩ := hweight_bdd i
    refine (integrable_const C).mono' (by fun_prop) ?_
    filter_upwards [] with x
    grind [Real.norm_eq_abs]
  have hXlaw : ∀ x, HasLaw (fun ω => FX ω x) (gaussianReal 0 (variance x)) P := by
    intro x
    simpa [FX, variance] using
      (circleAverage_gaussian_law_and_variance_nonneg r x hX hXc).1
  have hYlaw : ∀ x, HasLaw (fun ω => FY ω x) (gaussianReal 0 (variance x)) P' := by
    intro x
    have h := (circleAverage_gaussian_law_and_variance_nonneg r x hX' hXc').1
    have hv : (gaussianVariance P' fun ω => Xc' ω x r).toNNReal = variance x := by
      rw [← hvariance_eq]
    simpa [FY, hv] using h
  have hFDD : ∀ (s : ℕ) (xs : Fin s → ℂ),
      Measure.map (fun ω => (V ω, fun i => FX ω (xs i))) P =
        Measure.map (fun ω => (V' ω, fun i => FY ω (xs i))) P' := by
    intro s xs
    simpa [V, V', FX, FY] using
      (equatorGFF_test_circle_fdd_law hX hX' hXc hXc' tests xs fun _ => r)
  have hWickXmeas i : Measurable
      (fun ω => ∫ x, weight i x * Real.exp
        (γ * FX ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure ℂ)) := by
    have hG : Measurable (fun p : Ω × ℂ => weight i p.2 * Real.exp
        (γ * FX p.1 p.2 - γ ^ 2 / 2 * (variance p.2 : ℝ))) := by
      fun_prop
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  have hWickYmeas i : Measurable
      (fun ω => ∫ x, weight i x * Real.exp
        (γ * FY ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure ℂ)) := by
    have hG : Measurable (fun p : Ω' × ℂ => weight i p.2 * Real.exp
        (γ * FY p.1 p.2 - γ ^ 2 / 2 * (variance p.2 : ℝ))) := by
      fun_prop
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  have hLXmeas : Measurable LX := by
    apply Measurable.prodMk hV
    exact measurable_pi_iff.2 hWickXmeas
  have hLYmeas : Measurable LY := by
    apply Measurable.prodMk hV'
    exact measurable_pi_iff.2 hWickYmeas
  have htest : ∀ φ : BoundedContinuousFunction
      ((Fin k → ℝ) × (Fin N → ℝ)) ℝ,
      (∫ ω, φ (LX ω) ∂P) = ∫ ω, φ (LY ω) ∂P' := by
    intro φ
    apply chaosLawFDD_boundedWeights <;> assumption
  have hA : Measurable A := by
    fun_prop
  have hALaw : Measure.map (A ∘ LX) P = Measure.map (A ∘ LY) P' := ((Measure.map_map hA hLXmeas).symm.trans (congrArg (Measure.map A) (by
                                                                 apply ext_of_forall_integral_eq_of_IsFiniteMeasure
                                                                 intro φ
                                                                 exact (integral_map hLXmeas.aemeasurable φ.continuous.measurable.aestronglyMeasurable).trans ((htest φ).trans (integral_map hLYmeas.aemeasurable φ.continuous.measurable.aestronglyMeasurable).symm)))).trans (Measure.map_map hA hLYmeas)
  have hνeq  := congrArg (fun μ  => μ) ν.self_eq_mass_smul_normalize
  have hWickIntXNorm : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x => weight i x *
      Real.exp (γ * FX ω x - γ ^ 2 / 2 * (variance x))) ν.normalize := by
    intro i
    exact ae_integrable_weighted_wick_sections (ν.normalize : Measure ℂ) γ hFX hvariance (hweight_meas i) hXlaw (hweight_nonneg i) (hweight_int i)
  have hWickIntYNorm : ∀ i, ∀ᵐ ω ∂P', Integrable (fun x => weight i x *
      Real.exp (γ * FY ω x - γ ^ 2 / 2 * (variance x))) ν.normalize := by
    intro i
    exact ae_integrable_weighted_wick_sections (ν.normalize : Measure ℂ) γ hFY hvariance (hweight_meas i) hYlaw (hweight_nonneg i) (hweight_int i)
  have hWickIntX : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x => weight i x *
      Real.exp (γ * FX ω x - γ ^ 2 / 2 * (variance x))) ν := by
    intro i
    filter_upwards [hWickIntXNorm i] with ω hω
    rw [hνeq]
    exact hω.smul_measure_nnreal
  have hWickIntY : ∀ i, ∀ᵐ ω ∂P', Integrable (fun x => weight i x *
      Real.exp (γ * FY ω x - γ ^ 2 / 2 * (variance x))) ν := by
    intro i
    filter_upwards [hWickIntYNorm i] with ω hω
    rw [hνeq]
    exact hω.smul_measure_nnreal
  have hsplit j x : f j x =
      weight (Fin.castAdd m j) x - weight (Fin.natAdd m j) x := by
    rw [hweightCast, hweightNat]
    change f j x = max (f j x) 0 - max (-(f j x)) 0
    grind
  have hmassX ω j
      (hω : ∀ i, Integrable (fun x => weight i x *
        Real.exp (γ * FX ω x - γ ^ 2 / 2 * (variance x))) ν) :
      (∫ x, f j x ∂regularizedGMC P Xc γ r ω) =
        WickX ω (Fin.castAdd m j) - WickX ω (Fin.natAdd m j) := by
    have hpoint x : f j x * Real.exp
        (γ * FX ω x - γ ^ 2 / 2 * gaussianVariance P fun ω' => Xc ω' x r) =
        (weight (Fin.castAdd m j) x * Real.exp
            (γ * FX ω x - γ ^ 2 / 2 * (variance x))) -
          (weight (Fin.natAdd m j) x * Real.exp
            (γ * FX ω x - γ ^ 2 / 2 * (variance x))) := by
      rw [← hvariance_real x, hsplit, sub_mul]
    calc
      (∫ x, f j x ∂regularizedGMC P Xc γ r ω) = ∫ x, (weight (Fin.castAdd m j) x * Real.exp
          (γ * FX ω x - γ ^ 2 / 2 * (variance x))) -
          (weight (Fin.natAdd m j) x * Real.exp
          (γ * FX ω x - γ ^ 2 / 2 * (variance x))) ∂ν := (regularizedGMC_test_integral_eq_reference_wick γ r hX hXc (f j) ω).trans (by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hpoint)
      _ = WickX ω (Fin.castAdd m j) - WickX ω (Fin.natAdd m j) := by
        rw [integral_sub (hω _) (hω _)]
  have hmassY ω j
      (hω : ∀ i, Integrable (fun x => weight i x *
        Real.exp (γ * FY ω x - γ ^ 2 / 2 * (variance x))) ν) :
      (∫ x, f j x ∂regularizedGMC P' Xc' γ r ω) =
        WickY ω (Fin.castAdd m j) - WickY ω (Fin.natAdd m j) := by
    have hpoint x : f j x * Real.exp
        (γ * FY ω x - γ ^ 2 / 2 * gaussianVariance P' fun ω' => Xc' ω' x r) =
        (weight (Fin.castAdd m j) x * Real.exp
            (γ * FY ω x - γ ^ 2 / 2 * (variance x))) -
          (weight (Fin.natAdd m j) x * Real.exp
            (γ * FY ω x - γ ^ 2 / 2 * (variance x))) := by
      rw [← hvarianceY_real x, hsplit, sub_mul]
    calc
      (∫ x, f j x ∂regularizedGMC P' Xc' γ r ω) = ∫ x, (weight (Fin.castAdd m j) x * Real.exp
          (γ * FY ω x - γ ^ 2 / 2 * (variance x))) -
          (weight (Fin.natAdd m j) x * Real.exp
          (γ * FY ω x - γ ^ 2 / 2 * (variance x))) ∂ν := (regularizedGMC_test_integral_eq_reference_wick γ r hX' hXc' (f j) ω).trans (by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hpoint)
      _ = WickY ω (Fin.castAdd m j) - WickY ω (Fin.natAdd m j) := by
        rw [integral_sub (hω _) (hω _)]
  have hTargetX : TargetX =ᵐ[P] A ∘ LX := by
    filter_upwards [ae_all_iff.2 hWickIntX] with ω hω
    dsimp [TargetX, A, LX]
    congr 1
    funext j
    exact hmassX ω j hω
  have hTargetY : TargetY =ᵐ[P'] A ∘ LY := by
    filter_upwards [ae_all_iff.2 hWickIntY] with ω hω
    dsimp [TargetY, A, LY]
    congr 1
    funext j
    exact hmassY ω j hω
  exact (Measure.map_congr hTargetX).trans (hALaw.trans (Measure.map_congr hTargetY).symm)

/-- Test integrals against a GMC version are almost surely measurable, by the cutoff
approximations in its definition. -/
theorem regularizedGMC_test_integral_aemeasurable_EquatorGFFChaosTransport (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) {f : BoundedContinuousFunction ℂ ℝ} :
    AEMeasurable (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) P := by
  let μ  :=  regularizedGMC P Xc γ r 
  have hμ  := regularizedGMC_measurable γ r hX hXc
  let pos (ω : Ω) := ∫⁻ x,  f.nnrealPart x  ∂μ ω
  let neg (ω : Ω) := ∫⁻ x,  (-f).nnrealPart x  ∂μ ω
  exact (show Measurable _ by fun_prop).aemeasurable.congr (show (fun ω => ∫ x, f x ∂μ ω) =ᵐ[P]
      fun ω => (pos ω).toReal - (neg ω).toReal by
      filter_upwards [ regularizedGMC_finite_ae P X hX Xc hXc γ r ] with ω hω
      rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub (μ := μ ω) f, ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral .., ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral ..]).symm

theorem gmc_test_integral_aemeasurable_of_IsGMCOf (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (f : BoundedContinuousFunction ℂ ℝ) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  rcases hM.2 with ⟨Xc, hXc, hconv⟩
  apply (hconv f).aemeasurable
  intro r
  exact regularizedGMC_test_integral_aemeasurable_EquatorGFFChaosTransport γ r hX hXc

/-- Finite test evaluations and finite families of bounded-continuous GMC integrals have the
same joint law for any two equator-GFF GMC versions. -/
theorem equatorGFF_GMC_test_integral_vector_law (hX : IsEquatorGFF P X) (hX' : IsEquatorGFF P' X') (hM : IsGMCOf P X γ M) (hM' : IsGMCOf P' X' γ M') :
    Measure.map (fun ω => (fun i => X ω (tests i), fun j => ∫ x, f j x ∂M ω)) P =
      Measure.map (fun ω => (fun i => X' ω (tests i), fun j => ∫ x, f j x ∂M' ω)) P' := by
  classical
  let  := hX.1
  let  := hX'.1
  rcases hM.2 with ⟨Xc, hXc, hconvX⟩
  rcases hM'.2 with ⟨Xc', hXc', hconvY⟩
  let I := Fin k ⊕ Fin m
  let pairX (ω : Ω) := (fun i => X ω (tests i), fun j => ∫ x, f j x ∂M ω)
  let pairY (ω : Ω') := (fun i => X' ω (tests i), fun j => ∫ x, f j x ∂M' ω)
  let cutoffX (n : ℕ) (ω : Ω) := (fun i => X ω (tests i), fun j =>
                                   ∫ x, f j x ∂regularizedGMC P Xc γ n ω)
  let cutoffY (n : ℕ) (ω : Ω') := (fun i => X' ω (tests i), fun j =>
                                    ∫ x, f j x ∂regularizedGMC P' Xc' γ n ω)
  let pack (q : (Fin k → ℝ) × (Fin m → ℝ)) : I → ℝ := Sum.elim q.1 q.2
  let unpack (q : I → ℝ) := (fun i => q (Sum.inl i), fun j => q (Sum.inr j))
  let UcutX : ℕ → Ω → I → ℝ := fun n => pack ∘ cutoffX n
  let UcutY : ℕ → Ω' → I → ℝ := fun n => pack ∘ cutoffY n
  let UlimX : Ω → I → ℝ := fun ω => pack (pairX ω)
  let UlimY : Ω' → I → ℝ := fun ω => pack (pairY ω)
  have hV : Measurable (fun ω  => fun i => X ω (tests i)) := by
    apply measurable_pi_iff.2
    intro i
    exact (hX.2 _).1
  have hV' : Measurable (fun ω  => fun i => X' ω (tests i)) := by
    apply measurable_pi_iff.2
    intro i
    exact (hX'.2 _).1
  have hpack : Measurable pack := by
    rw [measurable_pi_iff]
    measurability
  have hunpack : Measurable unpack := by
    fun_prop
  have hpairCutX n : AEMeasurable (cutoffX n) P := by
    refine hV.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    exact regularizedGMC_test_integral_aemeasurable_EquatorGFFChaosTransport γ n hX hXc
  have hpairCutY n : AEMeasurable (cutoffY n) P' := by
    refine hV'.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    exact regularizedGMC_test_integral_aemeasurable_EquatorGFFChaosTransport γ n hX' hXc'
  have hpairLimX : AEMeasurable pairX P := by
    refine hV.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    apply gmc_test_integral_aemeasurable_of_IsGMCOf <;> assumption
  have hpairLimY : AEMeasurable pairY P' := by
    refine hV'.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    apply gmc_test_integral_aemeasurable_of_IsGMCOf <;> assumption
  have hUlimX  :=
    hpack.aemeasurable.comp_aemeasurable hpairLimX
  have hUlimY  :=
    hpack.aemeasurable.comp_aemeasurable hpairLimY
  have hcutoffPairLaw n  := equatorGFF_regularized_test_vector_law γ n tests f hX hX' hXc hXc'
  have hcutoffLaw n : Measure.map (UcutX n) P = Measure.map (UcutY n) P' := by
    have hcompX : pack ∘ _ = UcutX n := rfl
    have hcompY : pack ∘ _ = UcutY n := rfl
    rw [← hcompX, ← hcompY]
    exact ((AEMeasurable.map_map_of_aemeasurable hpack.aemeasurable (hpairCutX n)).symm.trans (congrArg _ (hcutoffPairLaw n))).trans (AEMeasurable.map_map_of_aemeasurable hpack.aemeasurable (hpairCutY n))
  have hconvXcoord i : TendstoInMeasure P (fun n ω => UcutX n ω i) atTop
      (fun ω => UlimX ω i) := by
    cases i with
    | inl i =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      simp_rw [show ∀ n : ℕ, {ω | ε ≤ ‖UcutX n ω (Sum.inl i) - UlimX ω (Sum.inl i)‖} = ∅ by
          simp [UcutX, UlimX, pack, cutoffX, pairX, not_le_of_gt hε], measure_empty]
      exact tendsto_const_nhds
    | inr j =>
      exact (hconvX _).comp tendsto_natCast_atTop_atTop
  have hconvYcoord i : TendstoInMeasure P' (fun n ω => UcutY n ω i) atTop
      (fun ω => UlimY ω i) := by
    cases i with
    | inl i =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      simp_rw [show ∀ n : ℕ, {ω | ε ≤ ‖UcutY n ω (Sum.inl i) - UlimY ω (Sum.inl i)‖} = ∅ by
          simp [UcutY, UlimY, pack, cutoffY, pairY, not_le_of_gt hε], measure_empty]
      exact tendsto_const_nhds
    | inr j =>
      exact (hconvY _).comp tendsto_natCast_atTop_atTop
  calc
    _ = Measure.map (unpack ∘ UlimX) P := by rw [show unpack ∘ UlimX = pairX by
                                                                   grind]
    _ = _ := ((AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable hUlimX).symm.trans (congrArg (Measure.map unpack) (map_eq_of_seq_map_eq_of_tendstoInMeasure (by fun_prop) (by fun_prop) hUlimX hUlimY hcutoffLaw (tendstoInMeasure_pi_finite hconvXcoord) (tendstoInMeasure_pi_finite hconvYcoord)))).trans (by
          rw [← show unpack ∘ UlimY = pairY by
              grind]
          exact AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable hUlimY)

/-- Bounded continuous distance cutoffs increasing to the indicator of an open set. -/
def gmcOpenApprox (U : Set ℂ) (hU : IsOpen U) (n : ℕ) :
    BoundedContinuousFunction ℂ ℝ := by
  have _ := hU
  classical
  by_cases h : U = Set.univ
  · exact 1
  · exact BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => min 1 ((n : ℝ) * Metric.infDist x Uᶜ))
      (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _)))
      1 (by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact min_le_left _ _
        · exact le_min (by norm_num) (mul_nonneg (by positivity) Metric.infDist_nonneg))

variable (hU : IsOpen U)

theorem gmcOpenApprox_bounds (n : ℕ) (x : ℂ) :
    0 ≤ gmcOpenApprox U hU n x ∧ gmcOpenApprox U hU n x ≤ 1 := by
  classical
  by_cases h : U = Set.univ
  · simp [gmcOpenApprox, h]
  · constructor
    · simp only [gmcOpenApprox, h]
      exact le_min (by norm_num) (mul_nonneg (by positivity) Metric.infDist_nonneg)
    simp [gmcOpenApprox, h]

theorem gmcOpenApprox_integral_tendsto {μ : Measure ℂ} [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x, gmcOpenApprox U hU n x ∂μ) atTop
      (𝓝  (μ U).toReal ) := by
  let F : ℂ → ℝ := U.indicator 1
  have hbound n : ∀ᵐ x ∂μ, ‖gmcOpenApprox U hU n x‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    grind [Real.norm_eq_abs, gmcOpenApprox_bounds]
  have hDCT := tendsto_integral_of_dominated_convergence
    (bound := fun _ : ℂ => (1 : ℝ))
    (fun n => (gmcOpenApprox U hU n).continuous.aestronglyMeasurable)
    (integrable_const 1) hbound (by
      filter_upwards [] with x
      show Tendsto _ atTop (𝓝 (U.indicator 1 x))
      classical
      by_cases h : U = Set.univ
      · simp [gmcOpenApprox, h]
      · by_cases hx : x ∈ U
        · let d  := Metric.infDist x  Uᶜ 
          have hd : 0 < d := by
            exact (hU.isClosed_compl.notMem_iff_infDist_pos (by
          by_contra hn
          have he  := Set.not_nonempty_iff_eq_empty.mp hn
          simp_all)).1 (by grind)
          obtain ⟨N, hN⟩ := exists_nat_gt  d⁻¹ 
          rw [show U.indicator (1 : ℂ → ℝ) x = 1 by simp [hx]]
          exact tendsto_nhds_of_eventually_eq (by
              filter_upwards [eventually_ge_atTop N] with n hn
              have hn' : _ < (n : ℝ) := lt_of_lt_of_le hN (by gcongr)
              have hmul : 1 ≤ (n : ℝ) * d := by
                have hlt := mul_lt_mul_of_pos_right hn' hd
                grind
              have hmul' : 1 ≤ n * Metric.infDist x Uᶜ := by assumption
              simp [gmcOpenApprox, h, min_eq_left hmul'])
        · have hd : Metric.infDist x  Uᶜ  = 0 := Metric.infDist_zero_of_mem hx
          simp_all [gmcOpenApprox])
  simp_all [integral_indicator_one hU.measurableSet, measureReal_def]

theorem equatorGFF_GMC_open_mass_test_vector_law (hX : IsEquatorGFF P X) (hX' : IsEquatorGFF P' X') (hM : IsGMCOf P X γ M) (hM' : IsGMCOf P' X' γ M') {U : Fin m → Set ℂ} (hU : ∀ j, IsOpen (U j)) :
    Measure.map (fun ω => (fun i => X ω (tests i), fun j => M ω (U j))) P =
      Measure.map (fun ω => (fun i => X' ω (tests i), fun j => M' ω (U j))) P' := by
  classical
  let  := hX.1
  let  := hX'.1
  let I := Fin k ⊕ Fin m
  let cutoffX : ℕ → Ω → (Fin k → ℝ) × (Fin m → ℝ) := fun n ω =>
    (fun i => X ω (tests i), fun j =>
      ∫ x, gmcOpenApprox (U j) (hU j) n x ∂M ω)
  let cutoffY : ℕ → Ω' → (Fin k → ℝ) × (Fin m → ℝ) := fun n ω =>
    (fun i => X' ω (tests i), fun j =>
      ∫ x, gmcOpenApprox (U j) (hU j) n x ∂M' ω)
  let limitX : Ω → (Fin k → ℝ) × (Fin m → ℝ) := fun ω =>
    (fun i => X ω (tests i), fun j => (M ω (U j)).toReal)
  let limitY : Ω' → (Fin k → ℝ) × (Fin m → ℝ) := fun ω =>
    (fun i => X' ω (tests i), fun j => (M' ω (U j)).toReal)
  let pack : ((Fin k → ℝ) × (Fin m → ℝ)) → I → ℝ := fun q i => Sum.elim q.1 q.2 i
  let unpack : (I → ℝ) → (Fin k → ℝ) × (Fin m → ℝ) := fun q =>
    (fun i => q (Sum.inl i), fun j => q (Sum.inr j))
  let FX : ℕ → Ω → I → ℝ := fun n => pack ∘ cutoffX n
  let FY : ℕ → Ω' → I → ℝ := fun n => pack ∘ cutoffY n
  let LX : Ω → I → ℝ := fun ω => pack (limitX ω)
  let LY : Ω' → I → ℝ := fun ω => pack (limitY ω)
  have hV : Measurable (fun ω  => fun i => X ω (tests i)) := by
    apply measurable_pi_iff.2
    intro i
    exact (hX.2 (tests i)).1
  have hV' : Measurable (fun ω  => fun i => X' ω (tests i)) := by
    apply measurable_pi_iff.2
    intro i
    exact (hX'.2 (tests i)).1
  have hpack : Measurable pack := by
    rw [measurable_pi_iff]
    measurability
  have hunpack : Measurable unpack := by
    fun_prop
  have hcutAEX : ∀ n, AEMeasurable (cutoffX n) P := by
    intro n
    refine hV.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    exact gmc_test_integral_aemeasurable_of_IsGMCOf γ hX hM (gmcOpenApprox (U j) (hU j) n)
  have hcutAEY : ∀ n, AEMeasurable (cutoffY n) P' := by
    intro n
    refine hV'.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    exact gmc_test_integral_aemeasurable_of_IsGMCOf γ hX' hM' (gmcOpenApprox (U j) (hU j) n)
  have hlimAEX : AEMeasurable limitX P := by
    refine hV.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    let f : ℕ → Ω → ℝ := fun n ω =>
      ∫ x, gmcOpenApprox (U j) (hU j) n x ∂M ω
    simpa using aemeasurable_of_tendsto_metrizable_ae atTop (fun n =>
                            gmc_test_integral_aemeasurable_of_IsGMCOf γ hX hM (gmcOpenApprox (U j) (hU j) n)) (by
        filter_upwards [] with ω
        let  := hM.1 ω
        exact gmcOpenApprox_integral_tendsto (hU j))
  have hlimAEY : AEMeasurable limitY P' := by
    refine hV'.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    let f : ℕ → Ω' → ℝ := fun n ω =>
      ∫ x, gmcOpenApprox (U j) (hU j) n x ∂M' ω
    simpa using aemeasurable_of_tendsto_metrizable_ae atTop (fun n =>
                           gmc_test_integral_aemeasurable_of_IsGMCOf γ hX' hM' (gmcOpenApprox (U j) (hU j) n)) (by
        filter_upwards [] with ω
        let  := hM'.1 ω
        exact gmcOpenApprox_integral_tendsto (hU j))
  have hLXae  := hpack.aemeasurable.comp_aemeasurable hlimAEX
  have hLYae  := hpack.aemeasurable.comp_aemeasurable hlimAEY
  have hcoordX (i : I) : TendstoInMeasure P (fun n ω => FX n ω i) atTop
      (fun ω => LX ω i) := by
    cases i with
    | inl i =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have he : ∀ n : ℕ, {ω | ε ≤ ‖FX n ω (Sum.inl i) - LX ω (Sum.inl i)‖} = ∅ := by
        aesop
      simp_all
    | inr j =>
      exact tendstoInMeasure_of_tendsto_ae
        (fun n => ((hcutAEX n).snd.eval j).aestronglyMeasurable) (by
          filter_upwards [] with ω
          let  := hM.1 ω
          exact gmcOpenApprox_integral_tendsto (hU j))
  have hcoordY (i : I) : TendstoInMeasure P' (fun n ω => FY n ω i) atTop
      (fun ω => LY ω i) := by
    cases i with
    | inl i =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      simp_rw [show ∀ n : ℕ, {ω | ε ≤ ‖FY n ω (Sum.inl i) - LY ω (Sum.inl i)‖} = ∅ by
          intro n
          ext ω
          simp [FY, LY, pack, cutoffY, limitY, not_le_of_gt hε], measure_empty]
      exact tendsto_const_nhds
    | inr j =>
      exact tendstoInMeasure_of_tendsto_ae
        (fun n => ((hcutAEY n).snd.eval j).aestronglyMeasurable) (by
          filter_upwards [] with ω
          let  := hM'.1 ω
          exact gmcOpenApprox_integral_tendsto (hU j))
  have hlaw  :=
    map_eq_of_seq_map_eq_of_tendstoInMeasure (fun n =>
                 hpack.aemeasurable.comp_aemeasurable (hcutAEX n)) (fun n =>
                      hpack.aemeasurable.comp_aemeasurable (hcutAEY n)) hLXae hLYae (by
      intro n
      calc
        Measure.map (pack ∘ cutoffX n) P = (Measure.map (cutoffX n) P).map pack :=
          (AEMeasurable.map_map_of_aemeasurable hpack.aemeasurable (hcutAEX n)).symm
        _ = (Measure.map (cutoffY n) P').map pack := congrArg (Measure.map pack) (equatorGFF_GMC_test_integral_vector_law γ tests (fun j => gmcOpenApprox (U j) (hU j) n) hX hX' hM hM')
        _ = Measure.map (pack ∘ cutoffY n) P' :=
          AEMeasurable.map_map_of_aemeasurable hpack.aemeasurable (hcutAEY n)) (tendstoInMeasure_pi_finite hcoordX) (tendstoInMeasure_pi_finite hcoordY)
  let toMass : ((Fin k → ℝ) × (Fin m → ℝ)) →
      (Fin k → ℝ) × (Fin m → ℝ≥0∞) := fun q =>
        (q.1, fun j => ENNReal.ofReal (q.2 j))
  have htoMass : Measurable toMass := by fun_prop
  calc
    Measure.map (fun ω => (fun i => X ω (tests i), fun j => M ω (U j))) P =
        Measure.map (toMass ∘ limitX) P := by
          congr 1
          funext ω
          apply Prod.ext
          · rfl
          · funext j
            exact ((show ∀ ω j, ENNReal.ofReal ((M ω (U j)).toReal) = M ω (U j) by
                intro ω j
                let  := hM.1 ω
                exact ENNReal.ofReal_toReal (measure_ne_top (M ω) (U j))) ω j).symm
    _ = Measure.map (toMass ∘ limitY) P' := (by
      calc
        Measure.map (toMass ∘ limitX) P = (Measure.map limitX P).map toMass :=
          (AEMeasurable.map_map_of_aemeasurable htoMass.aemeasurable hlimAEX).symm
        _ = (Measure.map limitY P').map toMass := congrArg (Measure.map toMass) (by
          rw [← show unpack ∘ LX = limitX by
              funext ω
              apply Prod.ext <;> funext i <;> simp [LX, pack, unpack], ← show unpack ∘ LY = limitY by
              funext ω
              apply Prod.ext <;> funext i <;> simp [LY, pack, unpack]]
          calc
            Measure.map (unpack ∘ LX) P = (Measure.map LX P).map unpack :=
              (AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable hLXae).symm
            _ = (Measure.map LY P').map unpack := congrArg (Measure.map unpack) hlaw
            _ = Measure.map (unpack ∘ LY) P' :=
              AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable hLYae)
        _ = Measure.map (toMass ∘ limitY) P' :=
          AEMeasurable.map_map_of_aemeasurable htoMass.aemeasurable hlimAEY)
    _ = Measure.map (fun ω => (fun i => X' ω (tests i), fun j => M' ω (U j))) P' := by
          congr 1
          funext ω
          apply Prod.ext
          · rfl
          · funext j
            exact (show ∀ ω j, ENNReal.ofReal ((M' ω (U j)).toReal) = M' ω (U j) by
                intro ω j
                let  := hM'.1 ω
                exact ENNReal.ofReal_toReal (measure_ne_top (M' ω) (U j))) ω j

end DOZZ.Proofs
