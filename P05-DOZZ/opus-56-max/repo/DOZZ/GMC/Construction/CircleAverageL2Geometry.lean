module

public import DOZZ.GFF.Energy
public import DOZZ.GMC.Construction.CircleAverageL2Limit
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFF.AnnularEnergyConvergence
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
public import DOZZ.GFF.Potential
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import DOZZ.GFF.RadialEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.GFFStructure.DirichletCircleVersion
public import DOZZ.GFFStructure.AnnularWeakLimit
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace DOZZ.Proofs

variable (x : ℂ) (r : ℝ) {a : ℝ}

/-- Expanding the gap after adding a scalar multiple of a test. -/
theorem circleEnergyGap_add_smul (f g : TestFn) :
    circleEnergyGap x r (f + a • g) = circleEnergyGap x r f +
      2 * a * (gffCov f g - circleCross x r g) + a ^ 2 * gffCov g g := by
  rw [circleEnergyGap, circleEnergyGap, gffCov_add_self, gffCov_smul_self,
    circleCross_add, circleCross_smul]
  have hright : gffCov f (a • g) = a * gffCov f g := by
    simp [← inner_equatorKernelLimitMap_eq_gffCov, inner_smul_right]
  grind

/-- The mixed energy error is controlled after any positive scalar rescaling. -/
theorem circleEnergyGap_mixed_error_bound (ha : 0 < a) (f g : TestFn) :
    2 * a * |gffCov f g - circleCross x r g| ≤
      circleEnergyGap x r f + a ^ 2 * gffCov g g := by
  have hplus := circleEnergyGap_nonneg x r (f + a • g)
  have hminus := circleEnergyGap_nonneg x r (f +  -a  • g)
  rw [circleEnergyGap_add_smul] at hplus hminus
  have hlower : -(circleEnergyGap x r f + a ^ 2 * gffCov g g) ≤
      2 * a * (gffCov f g - circleCross x r g) := by nlinarith
  have hupper : 2 * a * (gffCov f g - circleCross x r g) ≤
      circleEnergyGap x r f + a ^ 2 * gffCov g g := by nlinarith
  have habs  := abs_le.mpr ⟨hlower, hupper⟩
  grind

/-- Approximation in vanishing circle gap forces mixed test energies to the circle pairing. -/
theorem tendsto_gffCov_test_circleCross_of_gap {y : ℂ} {s : ℝ} {f g : ℕ → TestFn} (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0)) (hg : Tendsto (fun n => circleEnergyGap y s (g n)) atTop (𝓝 0)) (hcross : Tendsto (fun n => circleCross y s (g n)) atTop
      (𝓝 (circleSelfEnergy y s))) :
    Tendsto (fun n => gffCov (f n) (g n) - circleCross x r (g n)) atTop (𝓝 0) := by
  have henergy : Tendsto (fun n => gffCov (g n) (g n)) atTop (𝓝 (circleSelfEnergy y s)) := by
    have he n : gffCov (g n) (g n) = circleEnergyGap y s (g n) +
        2 * circleCross y s (g n) - circleSelfEnergy y s := by
      rw [circleEnergyGap]
      ring
    have hl := (hg.add (hcross.const_mul 2)).sub_const (circleSelfEnergy y s)
    grind
  have hself  :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds henergy
      fun n => DOZZ.gffCov_self_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A := circleSelfEnergy y s + 1
  have hA : 0 ≤ A := by positivity
  let a := ε / (2 * (A + 1))
  have ha : 0 < a := by positivity
  filter_upwards [(henergy.eventually (Iio_mem_nhds (by linarith)) : ∀ᶠ n in atTop, gffCov .. < circleSelfEnergy .. + 1), (hf.eventually (gt_mem_nhds (by positivity)) : ∀ᶠ n in atTop, circleEnergyGap .. < ε * a)] with n hnE hnq
  have hbound := circleEnergyGap_mixed_error_bound x r ha (f n) (g n)
  simpa using (by
      have hmain : ε * a + a ^ 2 * A < 2 * a * ε := by
        dsimp [a]
        field_simp
        linarith
      nlinarith)

/-- The coordinatewise L² circle limits have their deterministic double-circle covariance. -/
theorem exists_equatorGFF_circle_L2_geometry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) :
    ∃ f : (ℂ × ℝ) → ℕ → TestFn, ∃ W : (ℂ × ℝ) → Lp ℝ 2 P,
    ∃ Y : (ℂ × ℝ) → Ω → ℝ,
      (∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0)) ∧
      (∀ p y s, Tendsto (fun n => circleCross y s (f p n)) atTop
        (𝓝 (∫ z, ∫ w, gffKernel z w ∂circleMeasure y s ∂circleMeasure p.1 p.2))) ∧
      (∀ p, Tendsto (fun n => (equatorGFF_test_memLp X hX (f p n)).toLp
        (fun ω => X ω (f p n))) atTop (𝓝 (W p))) ∧
      (∀ p, Measurable[equatorGFFRawDistributionSigma X] (Y p) ∧
        Measurable (Y p) ∧ MemLp (Y p) 2 P ∧ Y p =ᵐ[P] ⇑(W p) ∧
          Tendsto (fun n => eLpNorm (fun ω => X ω (f p n) - Y p ω) 2 P)
            atTop (𝓝 0)) ∧
      IsGaussianProcess (fun p ω => Y p ω) P ∧
      (∀ p, (∫ ω, Y p ω ∂P) = 0) ∧
      (∀ p q, covariance (Y p) (Y q) P =
        ∫ z, ∫ w, gffKernel z w ∂circleMeasure p.1 p.2 ∂circleMeasure q.1 q.2) := by
  let  := hX.1
  obtain ⟨f, W, Y, hgap, hcross, hW, hY, hproc⟩ := (show ∃ f : (ℂ × ℝ) → ℕ → TestFn, ∃ W : (ℂ × ℝ) → Lp ℝ 2 P, ∃ Y : (ℂ × ℝ) → Ω → ℝ, (∀ p, Tendsto ..) ∧ (∀ p y s, Tendsto (fun n => circleCross y s (f ..)) atTop _) ∧ (∀ p, Tendsto ..) ∧ (∀ p, Measurable[equatorGFFRawDistributionSigma X] _ ∧ Measurable _ ∧ MemLp (Y p) 2 P ∧ Y p =ᵐ[P] ⇑(W p) ∧ Tendsto (fun n => eLpNorm (fun ω => X ω (f ..) - Y ..) 2 P) atTop _) ∧ IsGaussianProcess (fun p ω => Y ..) P by
      let  := hX.1
      have hlim (p : ℂ × ℝ) : ∃ f : ℕ → TestFn, ∃ W : Lp ℝ 2 P, Tendsto (fun n => circleEnergyGap p.1 p.2 (f n)) atTop (𝓝 0) ∧ (∀ y s, Tendsto (fun n => circleCross y s (f n)) atTop (𝓝 (∫ z, ∫ w, gffKernel z w ∂circleMeasure y s ∂circleMeasure p.1 p.2))) ∧ Tendsto (fun n => (equatorGFF_test_memLp X hX ..).toLp fun ω => X ω (f n)) atTop (𝓝 W) := by
          obtain ⟨f, hgap, hcross⟩ := exists_testFn_circleEnergyGap_and_cross_tendsto p.1 p.2
          obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete (equatorGFF_testL2_cauchy_of_circleEnergyGap p.1 _ hX p.2 hgap)
          tauto
      choose f W hgap hcross hW using hlim
      have hrep (p : ℂ × ℝ) :=
        exists_measurable_equatorGFF_circle_L2_limit hX (hW p)
      choose Y hYraw hYm hYmem hYae hYlim using hrep
      refine ⟨f, W, Y, hgap, hcross, hW, ?_, ?_⟩
      · intro p
        exact ⟨hYraw p, hYm p, hYmem p, hYae p, hYlim p⟩
      · apply isGaussianProcess_of_eLpNorm_sub
          _ Y
        · intro n
          apply equatorGFF_test_family_isGaussianProcess <;> assumption
        · intro p
          exact hYmem p
        · intro p
          exact hYlim p)
  refine ⟨f, W, Y, hgap, hcross, hW, hY, hproc, ?_, ?_⟩
  · intro p
    apply integral_eq_zero_of_eLpNorm_sub
      (fun n => equatorGFF_test_memLp X hX _) (hY p).2.2.1
      (fun n => equatorGFF_test_integral X hX _) (hY p).2.2.2.2
  · intro p q
    exact tendsto_nhds_unique ((tendsto_covariance_of_eLpNorm_sub
                   (fun n => equatorGFF_test_memLp X hX _)
                   (fun n => equatorGFF_test_memLp X hX _)
                   (hY p).2.2.1 (hY q).2.2.1 (hY p).2.2.2.2 (hY q).2.2.2.2).congr' (Filter.Eventually.of_forall fun n =>
                equatorGFF_test_covariance X hX ..)) (by
        have h := (tendsto_gffCov_test_circleCross_of_gap p.1 p.2 (hgap p) (hgap q) ((hcross q q.1 q.2))).add (hcross q p.1 p.2)
        grind)

end DOZZ.Proofs
