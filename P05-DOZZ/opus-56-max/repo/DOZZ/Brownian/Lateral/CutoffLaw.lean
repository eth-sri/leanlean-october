module

public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.GMC.Moments.CircleScale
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
public import DOZZ.Brownian.Lateral.CircleProjection
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.Moments.GaussianFDD
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointT

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

variable {F : Measure ℂ} {Ω E : Type*} [MeasurableSpace Ω] {ι : Type*} {X : Ω → Distr} {σ : ℝ}
  {P : Measure Ω} [MeasurableSpace E] {Xc : Ω → ℂ → ℝ → ℝ} (U : Set ℂ) {ρ : ℝ} {π : Ω → E}
  {dens : ℂ → ℝ} {c ε₀ : ℝ} {y : ℂ} {ε : ℝ} {Y : Ω → ℝ → ℂ → ℝ} {s : ℝ} {x : ℂ} {r : ℝ} (n : ℕ)

/-- The scalar radial kernel is integrable on every valid circle. -/
theorem originRadialCovariance_circle_integrable (hσ : 0 < σ) {t : ℝ} (hy : σ ≤ ‖y‖ - Real.exp (-s)) :
    Integrable (fun v => originRadialCovariance t v) (circleMeasure y s) := by
  let f (v : ℂ) := min t (clampedLogRadius σ v) + max 0 (-t) +
max 0 (-clampedLogRadius σ v)
  apply (integrable_continuous_circleMeasure (((continuous_const.min (continuous_clampedLogRadius hσ)).add
                                                continuous_const).add (continuous_const.max (continuous_clampedLogRadius hσ).neg)) y s).congr
  filter_upwards [circle_norm_lower_ae y s hy] with v hv
  dsimp [originRadialCovariance]
  rw [clampedLogRadius_eq v hv, neg_neg]

/-- Exact circle covariance after the radial pin terms have been removed. -/
theorem originCircleLateralL2_covariance_kernel (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hρ : 0 < ρ) (hσ : 0 < σ) (hx : ρ ≤ ‖x‖ - Real.exp (-r)) (hy : σ ≤ ‖y‖ - Real.exp (-s)) :
    covariance (originCircleLateralL2 hc ρ x r) (originCircleLateralL2 hc σ y s) P =
      ∫ w, ∫ v, gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v
        ∂circleMeasure y s ∂circleMeasure x r := by
  rw [originCircleLateralL2_covariance_expansion hX hc hσ x hρ y r s hx hy,
    covariance_congr_ae (circleAverageL2_ae_eq _ hc) (circleAverageL2_ae_eq _ hc),
     fun x y r => circleAverage_covariance_integral x y hX r hc ,
    show covariance .. = ∫ w, ∫ v, originRadialCovariance (-Real.log ‖w‖) v ∂circleMeasure .. ∂circleMeasure .. by
      rw [ fun x r => originCircleRadialL2_covariance hX hc x hρ r ]
      apply integral_congr_ae
      filter_upwards [circle_norm_lower_ae x r hx] with w hw
      rw [covariance_comm,  fun x r => originCircleRadialL2_covariance hX hc x hσ r ]
      apply integral_congr_ae
      filter_upwards [circle_norm_lower_ae y s hy] with v hv
      rw [covariance_comm,
        covariance_congr_ae (circleAverageL2_ae_eq _ hc) (circleAverageL2_ae_eq _ hc),
        clampedLogRadius_eq w hw, clampedLogRadius_eq v hv, origin_circle_radial_covariance X Xc hX hc], ← integral_sub (by
      simp_rw [integral_gffKernel_circleMeasure]
      exact integrable_continuous_circleMeasure (((continuous_const.max (by fun_prop)).log
          fun _ => ne_of_gt (by positivity)).neg.add
            continuous_log_normPlus |>.add continuous_const) x r)
    (by
      let  := hX.1
      let V := originCircleRadialL2 hc σ y s
      apply ((innerSL ℝ V).integrable_comp
    (integrable_clampedRadialCircleL2 hX hc x hρ r)).congr
      filter_upwards [circle_norm_lower_ae x r hx] with w hw
      change inner ℝ V _ = _
      rw [real_inner_comm]
      have he := covariance_L2_eq (circleAverageL2 hc (0, clampedLogRadius ρ w)) V
      rw [ fun p => circleAverageL2_integral_eq_zero p hX hc , zero_mul, sub_zero] at he
      rw [← he, covariance_comm,
         fun x r => originCircleRadialL2_covariance hX hc x hσ r ]
      apply integral_congr_ae
      filter_upwards [circle_norm_lower_ae y s hy] with v hv
      rw [covariance_comm,
        covariance_congr_ae (circleAverageL2_ae_eq _ hc) (circleAverageL2_ae_eq _ hc),
        clampedLogRadius_eq w hw, clampedLogRadius_eq v hv, origin_circle_radial_covariance X Xc hX hc])]
  apply integral_congr_ae
  exact ae_of_all _ fun w => (integral_sub (integrable_gffKernel_circleMeasure y s w)
    (originRadialCovariance_circle_integrable hσ hy)).symm

/-- The distance of a circle from zero scales together with its inactive clamp. -/
theorem originCircleCutoff_dilation_lower (hc : 0 < c) (hx : ρ ≤ ‖x‖ - Real.exp (-r)) :
    c * ρ ≤ ‖c * x‖ - Real.exp (-(r - Real.log c)) := by
  rw [norm_mul, show ‖(c : ℂ)‖ = c by simp [abs_of_pos hc], show Real.exp _ = c * Real.exp (-r) by rw [show -(r - Real.log c) = Real.log c + -r by ring, Real.exp_add, Real.exp_log hc], ← mul_sub]
  gcongr

/-- Dilation of a valid orthogonal circle includes the same dilation of its clamp. -/
def originCircleCutoff_dilation (c : ℝ) (hc : 0 < c)
    (p : OriginCircleCutoff) : OriginCircleCutoff :=
  ⟨(c * p.val.1, (c * p.val.2.1, p.val.2.2 - Real.log c)),
    mul_pos hc p.property.1,
    originCircleCutoff_dilation_lower hc p.property.2⟩

/-- Actual lateral circle covariances are invariant under every positive common dilation. -/
theorem originCircleLateralL2_covariance_dilation (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hpos : 0 < c) (p q : OriginCircleCutoff) :
    covariance
      (originCircleLateralL2 hc (c * p.val.1) (c * p.val.2.1) (p.val.2.2 - Real.log c))
      (originCircleLateralL2 hc (c * q.val.1) (c * q.val.2.1) (q.val.2.2 - Real.log c)) P =
    covariance (originCircleLateralL2 hc p.val.1 p.val.2.1 p.val.2.2)
      (originCircleLateralL2 hc q.val.1 q.val.2.1 q.val.2.2) P := by
  let : IsProbabilityMeasure (circleMeasure q.val.2.1 q.val.2.2) := circleMeasure_isProbability _ _
  let F : ℂ → ℂ → ℝ := fun w v => gffKernel w v -
    originRadialCovariance (-Real.log ‖w‖) v
  have hF : Measurable  fun z : ℂ × ℂ => F z.1 z.2  := by
    dsimp [F, gffKernel, originRadialCovariance, normPlus]
    fun_prop
  have hscale : Measurable  fun z  => (c : ℂ) * z  := by fun_prop
  have hinner w :
       ∫ v, F w v ∂circleMeasure (c * q.val.2.1) (q.val.2.2 - Real.log c)  =
        ∫ v, F w (c * v) ∂circleMeasure q.val.2.1 q.val.2.2 := by
    rw [circleMeasure_scale _ hpos]
    exact integral_map hscale.aemeasurable
       (hF.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable 
  have ho : Measurable  fun w => ∫ v, F w (c * v)
      ∂circleMeasure q.val.2.1 q.val.2.2  := (hF.comp 
                                                (measurable_fst.prodMk (hscale.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  rw [originCircleLateralL2_covariance_kernel hX hc (mul_pos hpos p.property.1) (mul_pos hpos q.property.1) (originCircleCutoff_dilation_lower hpos p.property.2) (originCircleCutoff_dilation_lower hpos q.property.2),
    originCircleLateralL2_covariance_kernel hX hc p.property.1 q.property.1 p.property.2 q.property.2]
  change  ∫ w, ∫ v, F w v ∂circleMeasure _ _
    ∂circleMeasure _ _  = _
  simp_rw [hinner]
  rw [circleMeasure_scale _ hpos, integral_map hscale.aemeasurable ho.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [circle_norm_lower_ae _ _ p.property.2] with w hw
  apply integral_congr_ae
  let : NullSingletonClass (circleMeasure q.val.2.1 q.val.2.2) := circleMeasure_noAtoms _
  filter_upwards [circle_norm_lower_ae _ _ q.property.2,
    (circleMeasure q.val.2.1 q.val.2.2).ae_ne w] with v hv hsep
  exact origin_lateralKernel_dilation c w v (by exact_mod_cast hpos.ne') (norm_pos_iff.mp (p.property.1.trans_le hw))
    (norm_pos_iff.mp (q.property.1.trans_le hv)) hsep.symm

/-- Every finite vector of actual orthogonal circle cutoffs has the dilation-invariant law. -/
theorem originCircleLateralL2_dilation_fdd_law (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hpos : 0 < c) (p : Fin n → OriginCircleCutoff) :
    P.map (fun ω i => originCircleLateralL2 hc (c * (p i).val.1)
      (c * (p i).val.2.1) ((p i).val.2.2 - Real.log c) ω) =
    P.map  fun ω i => originCircleLateralL2 hc (p i).val.1 (p i).val.2.1 (p i).val.2.2 ω  := by
  classical
  apply map_eq_of_centeredJointlyGaussian_of_covariance_eq
  · exact originCircleLateralL2_centeredJointlyGaussian (P := P) (X := X) (Xc := Xc) (p := fun i => originCircleCutoff_dilation c hpos (p i)) hX hc n
  · apply originCircleLateralL2_centeredJointlyGaussian <;> assumption
  · intro i j
    simpa only [gaussianCovariance, covariance,  fun ρ hρ x => originCircleLateralL2_integral_eq_zero (P := P) (X := X) (Xc := Xc) hX hc x hρ ,
      mul_pos hpos ( p i  : OriginCircleCutoff).property.1, mul_pos hpos ( p j  : OriginCircleCutoff).property.1, ( p i  : OriginCircleCutoff).property.1, ( p j  : OriginCircleCutoff).property.1,
      sub_zero] using  originCircleLateralL2_covariance_dilation (P := P) (X := X) (Xc := Xc) (c := c) hX hc hpos ( p i  : OriginCircleCutoff) ( p j  : OriginCircleCutoff)

/-- Dilation invariance for the actual measurable regularizer on a valid spatial chart. -/
theorem originLateralCircleRegularization_dilation_fdd_law (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hρ : 0 < ρ) (hcpos : 0 < c) (hε : 0 < ε) (hερ : ε ≤ ρ) {xs : Fin n → ℂ} (hxs : ∀ i, xs i ∈ originLateralChart ρ) :
    P.map (fun ω i => originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * xs i)) =
      P.map  fun ω i => originLateralCircleRegularization Xc ρ ω ε (xs i)  := (Eq.trans (by
                                                                           apply Measure.map_congr
                                                                           filter_upwards [ae_all_iff.mpr fun i => clampedCircleLateralSample_ae_eq hX hc (c * xs i) (mul_pos hcpos hρ) (Real.log (1 / (c * ε))) hm] with ω hω
                                                                           exact funext fun i => by
                                                                             rw [← show Real.log (1 / (c * ε)) = Real.log _ - Real.log c by
                                                                                 grind [Real.log_inv, Real.log_mul]]
                                                                             exact (hω i).symm) (originCircleLateralL2_dilation_fdd_law n hX hc hcpos fun i =>
                                                                                                                           ⟨(ρ, xs i, Real.log (1 / ε)), hρ,
                                                                                                                             originLateralChart_cutoff_lower ρ (hxs i) hε hερ⟩)).trans (by
                                                                                apply Measure.map_congr
                                                                                filter_upwards [ae_all_iff.mpr fun i => clampedCircleLateralSample_ae_eq hX hc (xs i) hρ (Real.log (1 / ε)) hm] with ω hω
                                                                                exact funext hω)

/-- The finite Wick normalization is preserved by the same chart dilation. -/
theorem originLateralCircleRegularization_dilation_variance (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hρ : 0 < ρ) (hcpos : 0 < c) (hε : 0 < ε) (hερ : ε ≤ ρ) (hx : x ∈ originLateralChart ρ) :
    gaussianVariance P (fun ω => originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * x)) =
      gaussianVariance P  fun ω => originLateralCircleRegularization Xc ρ ω ε x  := by
  have hs := congrArg (fun μ  => ∫ v,  v 0  ^ 2 ∂μ) (originLateralCircleRegularization_dilation_fdd_law 1 hX hc hm hρ hcpos hε hερ fun _ => hx)
  rw [integral_map (show Measurable  fun ω i =>
      originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * x)  by
      apply measurable_pi_iff.mpr
      intro i
      exact (originLateralCircleRegularization_measurableAtScale Xc hm _
        (by positivity) _).comp (measurable_id.prodMk measurable_const)).aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable,
    integral_map (show Measurable  fun ω i => originLateralCircleRegularization Xc ρ ω ε x  by
      apply measurable_pi_iff.mpr
      intro i
      exact (originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ ε).comp
        (measurable_id.prodMk measurable_const)).aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable] at hs
  grind [gaussianVariance, gaussianCovariance]

/-- Radial projection commutes with inversion as reflection of the cylinder. -/
theorem logRadiusProjection_inversion :
    (F.map  fun z  => z⁻¹ ).map (fun z => -Real.log ‖z‖) =
      (F.map  fun z => -Real.log ‖z‖ ).map  fun s  => -s  := by
  rw [Measure.map_map (by fun_prop) measurable_inv,
    Measure.map_map measurable_neg (by fun_prop)]
  congr 1
  funext z
  simp

/-- Radial projection commutes with nonzero dilation as translation of the cylinder;
the zero atom is excluded explicitly because logarithmic radius is defined as zero there. -/
theorem logRadiusProjection_dilation (hF : F {0} = 0) (hc : 0 < c) :
    (F.map  fun z : ℂ => c * z ).map (fun z => -Real.log ‖z‖) =
      (F.map  fun z => -Real.log ‖z‖ ).map  fun s  => s - Real.log c  := by
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  have hzero : ∀ᵐ z ∂F, z ≠ 0 := by
    rw [ae_iff]
    simp_all
  filter_upwards [hzero] with z hz
  dsimp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
    Real.log_mul hc.ne' (norm_ne_zero_iff.mpr hz)]
  ring

/-- Positive dilation carries precisely the chart with the dilated clamp. -/
theorem originLateralChart_dilation_mem (hc : 0 < c) :
    c * x ∈ originLateralChart (c * ρ) ↔ x ∈ originLateralChart ρ := by
  change 2 * _ < ‖_‖ ↔ 2 * ρ < _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have he : 2 * (c * ρ) = c * (2 * ρ) := by ring
  simp_all

/-- Multiplying each coordinate by a deterministic scalar preserves finite centered
joint Gaussianity, including zeroed coordinates outside a local chart. -/
theorem centeredJointlyGaussian_coordinate_mul [Fintype ι] {Z : Ω → ι → ℝ} (hZ : IsCenteredJointlyGaussian P Z) (b : ι → ℝ) :
    IsCenteredJointlyGaussian P  fun ω i => b i * Z ω i  := by
  refine ⟨hZ.1, fun i => (hZ.2.1 i).const_mul _, ?_⟩
  intro a
  rw [show (fun ω => ∑ i, a i * (b i * Z ..)) =
      fun ω => ∑ i,  a i * b i  * Z ω i by grind]
  exact hZ.2.2 _

/-- A finite centered Gaussian family can be read on the image probability space when
its coordinates agree almost everywhere with measurable image coordinates. -/
theorem centeredJointlyGaussian_map_of_ae_eq [Fintype ι] (hπ : Measurable π) {Z : Ω → ι → ℝ} (hZ : IsCenteredJointlyGaussian P Z) {W : E → ι → ℝ} (hW : ∀ i, Measurable  fun ξ => W ξ i ) (heq : ∀ i, (fun ω => Z ω i) =ᵐ[P] fun ω => W (π ω) i) :
    IsCenteredJointlyGaussian (P.map π) W := by
  let _ := hZ.1
  refine ⟨by infer_instance, fun i => (hW i).aemeasurable, ?_⟩
  intro a
  have hm  :=
    Finset.measurable_sum Finset.univ fun i _ => (hW i).const_mul (a i)
  have hsum : (fun ω => ∑ i, a i * Z ω i) =ᵐ[P] fun ω => ∑ i, a i * W (π ω) i := by
    filter_upwards [ae_all_iff.2 heq] with ω hω
    grind
  obtain ⟨hmem, v, hlaw⟩ := hZ.2.2 a
  refine ⟨(memLp_map_measure_iff hm.aestronglyMeasurable hπ.aemeasurable).2
    (MemLp.ae_eq hsum hmem), v, ?_⟩
  rw [Measure.map_map hm hπ]
  change P.map (fun ω => ∑ i, _) = _
  grind [Measure.map_congr]

/-- Restricting the cutoff ceiling preserves every admissibility clause. -/
theorem isAdmissibleLogRegularization_smaller_cutoff {ε₁ : ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₀) :
    IsAdmissibleLogRegularization P U dens ε₁ Y := by
  refine {
    measurableAtScale := hY.measurableAtScale
    openChart := hY.openChart
    densityContinuous := hY.densityContinuous
    densityPositive := hY.densityPositive
    cutoffPositive := hε₁
    gaussian := ?_
    covarianceBound := ?_
    coarseVarianceBound := ?_
    coarseMixedBound := ?_
    offDiagonalLimit := ?_
    fixedCoarseLimit := ?_ }
  · intro n q hq
    apply hY.gaussian <;> grind
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.covarianceBound K hK hKU
    grind
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.coarseVarianceBound K hK hKU
    grind
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.coarseMixedBound K hK hKU
    grind
  · obtain ⟨H, hH, hb⟩ := hY.offDiagonalLimit
    refine ⟨H, hH, fun K hK hKU s hs η hη => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := hb K hK hKU s hs η hη
    exact ⟨δ, hδ, fun ε ε' hεp hεb hε'p hε'b => hδb ε ε' hεp
      (hεb.trans (min_le_min_left δ hε)) hε'p (hε'b.trans (min_le_min_left δ hε))⟩
  · obtain ⟨C, hb⟩ := hY.fixedCoarseLimit
    refine ⟨C, fun K hK hKU k hk η hη => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := hb K hK hKU k (hk.trans hε) η hη
    exact ⟨δ, hδ, fun ε hεp hεb => hδb ε hεp (hεb.trans (min_le_min_left δ hε))⟩

/-- Local mixed second moments are unchanged by reading the field through its image law. -/
theorem gaussianCovariance_map_of_ae_eq (hπ : Measurable π) {Y Z : Ω → ℝ} {F G : E → ℝ} (hF : Measurable F) (hG : Measurable G) (hY : Y =ᵐ[P] F ∘ π) (hZ : Z =ᵐ[P] G ∘ π) :
    gaussianCovariance (P.map π) F G = gaussianCovariance P Y Z := by
  unfold gaussianCovariance
  have hm : Measurable  fun ξ => _ * G ξ  := hF.mul hG
  rw [integral_map hπ.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hY, hZ] with ω hy hz
  grind

/-- Admissibility passes to an image law when the image field agrees with the original
field on the local chart and is extended by zero off that chart. -/
theorem isAdmissibleLogRegularization_map_of_chart_ae_eq (hπ : Measurable π) {F : E → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hF : ∀ ε, Measurable  fun q : E × ℂ => F q.1 ε q.2 ) (hzero : ∀ ξ ε x, x ∉ U → F ξ ε x = 0) (heq : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x ∈ U,
      (fun ω => Y ω ε x) =ᵐ[P] fun ω => F (π ω) ε x) :
    IsAdmissibleLogRegularization (P.map π) U dens ε₀ F := by
  have hm ε x : Measurable  fun ξ => F ξ ε x  :=
    (hF ε).comp (measurable_id.prodMk measurable_const)
  have hcov ε δ hεp hεb hδp hδb
      x y hx hy  :=
    gaussianCovariance_map_of_ae_eq hπ (hm ε x) (hm δ y) (heq ε hεp hεb x hx) (heq δ hδp hδb y hy)
  refine {
    measurableAtScale := hF
    openChart := hY.openChart
    densityContinuous := hY.densityContinuous
    densityPositive := hY.densityPositive
    cutoffPositive := hY.cutoffPositive
    gaussian := ?_
    covarianceBound := ?_
    coarseVarianceBound := ?_
    coarseMixedBound := ?_
    offDiagonalLimit := ?_
    fixedCoarseLimit := ?_ }
  · intro n q hq
    classical
    apply centeredJointlyGaussian_map_of_ae_eq hπ (centeredJointlyGaussian_coordinate_mul (hY.gaussian n q hq) fun i => if (q i).2 ∈ U then 1 else 0) fun i => hm ..
    intro i
    by_cases hi : (q i).2 ∈ U
    · grind
    · apply ae_of_all <;> grind
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.covarianceBound K hK hKU
    grind
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.coarseVarianceBound K hK hKU
    refine ⟨C, hC, ?_⟩
    grind [gaussianVariance, Real.exp_pos]
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.coarseMixedBound K hK hKU
    grind
  · obtain ⟨H, hH, hb⟩ := hY.offDiagonalLimit
    refine ⟨H, hH, fun K hK hKU s hs η hη => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := hb K hK hKU s hs η hη
    refine ⟨δ, hδ, ?_⟩
    grind [min_le_right]
  · obtain ⟨C, hb⟩ := hY.fixedCoarseLimit
    refine ⟨C, fun K hK hKU k hk η hη => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := hb K hK hKU k hk η hη
    refine ⟨δ, hδ, ?_⟩
    grind [Real.exp_pos]

/-- A fixed default center is needed only to extend local evaluation to the whole plane;
the universal regularizer is zero outside the chart. -/
def originLateralChartDefault (ρ : ℝ) (hρ : 0 < ρ) : originLateralChart ρ :=
  ⟨((3 * ρ : ℝ) : ℂ), by
    change 2 * ρ < ‖((3 * ρ : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hρ.le)]
    linarith only [hρ]⟩

/-- A measurable center selector agrees with the actual center throughout the chart. -/
def originLateralChartCenter (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) : originLateralChart ρ := by
  classical
  exact if hx : x ∈ originLateralChart ρ then ⟨x, hx⟩ else originLateralChartDefault ρ hρ

/-- The universal local regularizer evaluates a continuous lateral cutoff path at its
center and logarithmic cutoff time, with zero extension off the chart. -/
def originLateralUniversalRegularization (ρ : ℝ) (hρ : 0 < ρ) :
    C(OriginLateralCutoffDomain ρ, ℝ) → ℝ → ℂ → ℝ := by
  classical
  exact fun f ε x => if x ∈ originLateralChart ρ then
    f (originLateralChartCenter ρ hρ x,
      (Real.log (1 / ε) - originLateralCutoffBaseTime ρ).toNNReal) else 0

/-- Universal evaluation is jointly measurable at every radius. -/
theorem originLateralUniversalRegularization_measurableAtScale (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) :
    Measurable  fun q : C(OriginLateralCutoffDomain ρ, ℝ) × ℂ =>
      originLateralUniversalRegularization ρ hρ q.1 ε q.2  := by
  classical
  exact (continuous_eval.measurable.comp
           (measurable_fst.prodMk ((show Measurable (originLateralChartCenter ρ hρ) by
      classical
      exact (show Measurable  fun x  => (originLateralChartCenter ρ hρ x).val  by
          rw [show (fun x  => (originLateralChartCenter ρ hρ x).val) =
            fun x => if x ∈ originLateralChart ρ then x else (originLateralChartDefault ρ hρ).val by
              funext x
              by_cases hx : x ∈ originLateralChart ρ <;> simp only [originLateralChartCenter, hx,
                dite_true, dite_false, ite_true, ite_false]]
          exact measurable_id.ite (isOpen_originLateralChart ρ).measurableSet measurable_const).subtype_mk).comp
             measurable_snd |>.prodMk measurable_const))).ite ((isOpen_originLateralChart ρ).measurableSet.preimage measurable_snd)
    measurable_const

/-- On the common continuity event the universal path evaluation reproduces every
local circle cutoff below its base ceiling. -/
theorem originLateralUniversalRegularization_comp_ae (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) (hρ : 0 < ρ) {π : Ω → C(OriginLateralCutoffDomain ρ, ℝ)} (hπ : π =ᵐ[P] originLateralCutoffPath Xc ρ) :
    ∀ᵐ ω ∂P, ∀ ε, 0 < ε → ε ≤ Real.exp (-originLateralCutoffBaseTime ρ) →
      ∀ x ∈ originLateralChart ρ,
        originLateralUniversalRegularization ρ hρ (π ω) ε x =
          originLateralCircleRegularization Xc ρ ω ε x := by
  classical
  filter_upwards [hπ, originLateralCutoffPath_eval_ae ρ hcont hρ] with ω hπω hω ε hε hεb x hx
  rw [hπω]
  simp only [originLateralUniversalRegularization, hx, ite_true]
  rw [hω]
  simp only [originLateralChartCenter, hx, dite_true]
  rw [Real.coe_toNNReal _ (by
      have h := Real.log_le_log hε hεb
      grind [Real.log_exp, Real.log_inv]), add_sub_cancel]
  rfl

variable (hπ : Measurable π)

include hπ

/-- Convergence in probability on an image space pulls back to the original space. The
outer-measure bound works even before measurable versions of the scalar limit are chosen. -/
theorem tendstoInMeasure_map_comp {l : Filter ι} {f : ι → E → ℝ} {g : E → ℝ} (hfg : TendstoInMeasure (P.map π) f l g) :
    TendstoInMeasure P (fun i ω => f i (π ω)) l (fun ω => g (π ω)) := by
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfg ε hε)
  · positivity
  · intro i
    exact Measure.le_map_apply hπ.aemeasurable {ξ | ε ≤ edist ..}

/-- Independent random parameters can be inserted into the preceding product-space
limit. The whole independent lateral carrier is retained in this statement. -/
theorem tendstoInMeasure_independent_parameters {A : Type*} [MeasurableSpace A] [IsProbabilityMeasure P] {a : Ω → A} (ha : Measurable a) (hi : IndepFun a π P) {f : ℝ → A → E → ℝ} {g : A → E → ℝ} (hf : ∀ r, Measurable (Function.uncurry (f r))) (hg : Measurable (Function.uncurry g)) (hconv : ∀ v, TendstoInMeasure (P.map π) (fun r ξ => f r v ξ) atTop (g v)) :
    TendstoInMeasure P (fun r ω => f r (a ω) (π ω)) atTop (fun ω => g (a ω) (π ω)) := by
  have ht : TendstoInMeasure ((P.map a).prod ((Measure.map π P) : Measure E)) (fun r p => f r p.1 p.2) atTop (fun p => g p.1 p.2) := by
      intro ε hε
      let B : ℝ → Set (A × E) := fun r => {p | ε ≤ edist (f r p.1 p.2) (g p.1 p.2)}
      have hB r : MeasurableSet (B r) :=
        measurableSet_le measurable_const ((hf r).edist hg)
      let H (r : ℝ) (a : A) := ((Measure.map π P) : Measure E) (Prod.mk a ⁻¹' B r)
      have hHm r : Measurable (H r) := measurable_measure_prodMk_left (hB r)
      have ht := tendsto_lintegral_filter_of_dominated_convergence _
        (Eventually.of_forall hHm) (Eventually.of_forall fun r => ae_of_all _ fun a =>
                              (measure_mono (Set.subset_univ _)).trans_eq (measure_univ : ((Measure.map π P) : Measure E) univ = 1)) (by simp) (ae_of_all (P.map a) fun a => hconv a ε hε)
      have heq : (fun r => ((P.map a).prod ((Measure.map π P) : Measure E)) (B r)) = fun r => ∫⁻ a, H r a ∂(P.map a) := by
        funext r
        exact Measure.prod_apply (hB r)
      change Tendsto (fun r => ((P.map a).prod (_ : Measure E)) (B r)) atTop _
      simp_all
  rw [← hi.map_prod_eq_prod_map_map ha.aemeasurable hπ.aemeasurable] at ht
  exact tendstoInMeasure_map_comp (P := P) (l := atTop) (f := fun r p => f r p.1 p.2) (g := fun p => g p.1 p.2) (ha.prodMk hπ) ht

end DOZZ.Proofs
