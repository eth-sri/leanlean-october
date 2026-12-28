module

public import DOZZ.Brownian.Lateral.CutoffLaw
public import DOZZ.Brownian.Lateral.LocalIntensity
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.Brownian.Lateral.CircleRegularization
import DOZZ.GFF.Potential
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import DOZZ.GFFStructure.CircleVersion
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Calculus
import DOZZ.GFFStructure.CircleCovariance
import DOZZ.GFFStructure.CirclePotential
import DOZZ.GMC.Moments.CircleScale
public import DOZZ.Brownian.Lateral.LocalWickIdentification
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GMC.Assembly.CutoffIntegral
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.GMC.Construction.RootedAllRootFinite
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.Assembly.CircleIntensity
public import DOZZ.GMC.EquatorGFFChaosTransport
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

variable {Ω : Type*} {U : Set ℂ} [MeasurableSpace Ω] {X : Ω → Distr} {P : Measure Ω}
  {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) {c : ℝ} (n : ℕ) (ρ : ℝ)
  (hc : IsCircleAverage P X Xc) (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
  (hU : IsOpen U) {M : Ω → Measure ℂ} (hρ : 0 < ρ) (hM : AEMeasurable M P) {γ : ℝ}
  (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport (f : ℂ → ℝ))

/-- Exact dilation change of variables for the full flat lateral planar reference. -/
theorem lintegral_flatLateralReference_dilation (hc : 0 < c) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
     ∫⁻ x, f (c * x) ∂volume.withDensity
      (fun x => ENNReal.ofReal (originLateralPlaneDensity x))  =
    ∫⁻ x, f x ∂volume.withDensity
       fun x => ENNReal.ofReal (originLateralPlaneDensity x)  := by
  let d (x : ℂ) := ENNReal.ofReal (originLateralPlaneDensity x)
  have hd : Measurable d := by
    fun_prop [originLateralPlaneDensity]
  have hdc x : ENNReal.ofReal (c ^ 2) * d (c * x) = d x := by
    dsimp [d]
    rw [show ∀ (x : ℂ), originLateralPlaneDensity _ = c ^ (-2 : ℝ) * originLateralPlaneDensity x by
        grind [originLateralPlaneDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.mul_rpow],
      Real.rpow_neg hc.le, Real.rpow_two,
      ← ENNReal.ofReal_mul (sq_nonneg c)]
    field_simp
  have hfc : Measurable  fun x : ℂ => f (c * x)  := hf.comp (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hfc,
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  have hprod : Measurable  fun x : ℂ => d (c * x) * _  :=
    (hd.comp (by fun_prop)).mul hfc
  have hdf : Measurable  fun x : ℂ => _ * f x  := hd.mul hf
  calc
     _  =
        ENNReal.ofReal (c ^ 2) * ∫⁻ x , d (c * x) * f (c * x) := by
      simp [← lintegral_const_mul _ hprod, ← mul_assoc, hdc]
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ x , d x * f x
        ∂volume.map  fun x  => (c : ℂ) * x  := by
      rw [lintegral_map hdf (by fun_prop)]
    _ = ∫⁻ x , d x * f x := by
      rw [show volume.map (fun x  => (c : ℂ) * x) =
      ENNReal.ofReal  (c ^ 2)⁻¹  • volume by
          simpa using complexVolume_map_smul hc.ne', lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg c),
        mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- Chart restriction commutes with dilation of the flat reference measure. -/
theorem originLateralReference_dilation (hc : 0 < c) :
    (logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity).map
      (fun x : ℂ => c * x) =
    logRegularizationReference (originLateralChart (c * ρ)) originLateralPlaneDensity := by
  have hs := (isOpen_originLateralChart (c * ρ)).measurableSet
  unfold logRegularizationReference
  rw [← restrict_withDensity (isOpen_originLateralChart ρ).measurableSet,
    ← restrict_withDensity hs]
  calc
    _ = ((volume.withDensity
        fun x => ENNReal.ofReal (originLateralPlaneDensity x)).map
          fun x : ℂ => c * x).restrict (originLateralChart (c * ρ)) := by
      rw [Measure.restrict_map (by fun_prop) hs, show (fun x : ℂ => (c : ℂ) * x) ⁻¹' originLateralChart (c * ρ) =
      originLateralChart ρ by
          grind [originLateralChart_dilation_mem]]
    _ = _ := by rw [show ((volume : Measure ℂ).withDensity fun x => ENNReal.ofReal (originLateralPlaneDensity x)).map (fun x : ℂ => c * x) = (volume : Measure ℂ).withDensity  fun x => ENNReal.ofReal (originLateralPlaneDensity x)  by
                    apply Measure.ext
                    intro S hS
                    have h := lintegral_flatLateralReference_dilation (c := c) (f :=  S.indicator (1 : ℂ → ℝ≥0∞) ) hc (measurable_const.indicator hS)
                    have he := lintegral_map (μ := (volume : Measure ℂ).withDensity
                      fun x => ENNReal.ofReal (originLateralPlaneDensity x))
                      (g := fun x : ℂ => (c : ℂ) * x) (f := S.indicator (1 : ℂ → ℝ≥0∞))
                      (by fun_prop) (by fun_prop)
                    simp_all]

include hX hc hm hρ

/-- Every finite compact test vector of the actual lateral Wick cutoffs has the exact
spatial dilation law, with the transformed cutoff radius kept explicit. -/
theorem originLateralCutoff_dilation_test_vector_law (hcpos : 0 < c) {r : ℝ} (hr : Real.exp (-r) ≤ min ρ 1) (hrc : c * Real.exp (-r) ≤ min (c * ρ) 1) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ) {m : ℕ} {f : Fin m → BoundedContinuousFunction ℂ ℝ} (hzero : ∀ j x, x ∉ K → f j (c * x) = 0) :
    P.map (fun ω j => regularizedLogChaosTestMass P (originLateralChart (c * ρ))
      originLateralPlaneDensity (originLateralCircleRegularization Xc (c * ρ))
      γ (r - Real.log c) ω (f j)) =
    P.map  fun ω j => regularizedLogChaosTestMass P (originLateralChart ρ)
      originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω
      ((f j).compContinuous ⟨fun x  => c * x, by fun_prop⟩)  := by
  classical
  let  := hX.1
  let U := originLateralChart ρ
  let V := originLateralChart (c * ρ)
  let Y := originLateralCircleRegularization Xc ρ
  let Z := originLateralCircleRegularization Xc (c * ρ)
  let ε := Real.exp (-r)
  let ν  := (logRegularizationReference U originLateralPlaneDensity).restrict K
  have hY := originLateralCircleRegularization_admissible  (X := X)  hX ρ hc hm hρ
  have hZ := originLateralCircleRegularization_admissible    hX (c * ρ) hc hm (by positivity)
  let νf : FiniteMeasure ℂ := ⟨ν, by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact (admissible_logRegularization_reference_measure_ne_top   (dens := originLateralPlaneDensity)  (Y := Y) (K := K) hY hK hKU).lt_top⟩
  let variance (x : ℂ) := gaussianVariance P fun ω => Y ω ε x
  have hv  :=
    admissibleLogRegularization_variance_measurable (U := U) (dens := originLateralPlaneDensity) (ε₀ := min ρ 1) (Y := Y) P hY ε
  let W : Ω → ℂ → ℝ := fun ω x => K.indicator (Y ω ε) x
  let W' : Ω → ℂ → ℝ := fun ω x => K.indicator (fun x => Z ω (c * ε) (c * x)) x
  have hZs : Measurable (fun p : Ω × ℂ => Z p.1 (c * ε) (c * p.2)) :=
    (hZ.measurableAtScale (c * ε)).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd))
  let z : Fin m → ℂ → ℝ → ℝ := fun j x t => f j (c * x) *
    Real.exp (γ * t - γ ^ 2 / 2 * variance x)
  have hz j : Measurable (fun p : ℂ × ℝ => z j p.1 p.2) := by
    fun_prop
  have hiW j : ∀ᵐ ω ∂P, Integrable (fun x => z j x (W ω x)) ν := by
    filter_upwards [(Assembly.admissibleCutoff_integrand_integrable_ae (P := P) (U := U) (dens := originLateralPlaneDensity) (ε₀ := min ρ 1) (Y := Y) (f := fun x => f j (c * x)) hY K hK γ hKU r hr ‖f j‖ (by fun_prop) (fun x => by simpa only [← Real.norm_eq_abs] using (f j).norm_coe_le_norm (c * x)) (hzero j))] with ω hω
    apply hω.restrict.congr
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simp [z, W, indicator_of_mem hx, variance, ε, gaussianVariance, gaussianCovariance, pow_two]
  let scale (x : ℂ) := (c : ℂ) * x
  have hscale : Measurable scale := by fun_prop
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have hinj : Function.Injective scale := fun _ _ h => mul_left_cancel₀ hcn h
  have hemb  := hscale.measurableEmbedding hinj
  have hsK : IsCompact (scale '' K) := hK.image (by fun_prop)
  have hsKU : scale '' K ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    exact (originLateralChart_dilation_mem    hcpos).mpr (hKU hy)
  have hzerotarget j x (hx : x ∉ scale '' K) : f j x = 0 := by
    let y  := (c : ℂ)⁻¹ * x
    have hxy : scale y = x := by
      grind
    grind
  have hexp : Real.exp (-(r - Real.log c)) = c * ε := by
    rw [show -(r - Real.log c) = Real.log c + -r by ring, Real.exp_add, Real.exp_log hcpos]
  have hiW' j : ∀ᵐ ω ∂P, Integrable (fun x => z j x (W' ω x)) ν := by
    have hi := Assembly.admissibleCutoff_integrand_integrable_ae       hZ (scale '' K) hsK γ hsKU (r - Real.log c) (by linarith) ‖f j‖ (by fun_prop) (fun x => by simpa only [← Real.norm_eq_abs] using (f j).norm_coe_le_norm x) (hzerotarget j)
    filter_upwards [hi] with ω hω
    rw [hexp, ← originLateralReference_dilation  ρ hcpos] at hω
    have hipull := hemb.integrable_map_iff.mp hω
    apply hipull.restrict.congr
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hvraw : (∫ η, Z η (c * ε) (c * x) ^ 2 ∂P) =
        gaussianVariance P (fun η => Y η ε x) := by
      simpa only [gaussianVariance, gaussianCovariance, pow_two] using (originLateralCircleRegularization_dilation_variance    (ρ := ρ) (c := c) (ε := ε)  hX hc hm hρ hcpos (Real.exp_pos _) (hr.trans (by simp)) (hKU hx))
    grind [indicator_of_mem]
  have hfdd (n : ℕ) (xs : Fin n → ℂ)  :=
    (show P.map (fun ω i => K.indicator (fun x => originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * x)) (xs i)) = P.map (fun ω i => K.indicator (fun x => originLateralCircleRegularization Xc ρ ω ε x) (xs i)) by
      classical
      let x₀ : ℂ := (3 * ρ : ℝ)
      have hx₀ : x₀ ∈ originLateralChart ρ := by
        change 2 * ρ < ‖((3 * ρ : ℝ) : ℂ)‖
        grind [Complex.norm_real, Real.norm_eq_abs]
      let ys (i : Fin n) := if xs i ∈ K then xs i else x₀
      have hys i : ys i ∈ originLateralChart ρ := by
        grind
      let mask : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => if xs i ∈ K then u i else 0
      have hmask : Measurable mask := by
        apply measurable_pi_iff.mpr
        measurability
      have hmy : Measurable (fun ω i =>
          originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * ys i)) :=
        measurable_pi_iff.mpr fun i =>
          (originLateralCircleRegularization_measurableAtScale Xc hm (c * ρ)
            (by positivity) (c * ε)).comp (measurable_id.prodMk measurable_const)
      have hmx : Measurable (fun ω i => originLateralCircleRegularization Xc ρ ω ε (ys i)) :=
        measurable_pi_iff.mpr fun i =>
          (originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ ε).comp
            (measurable_id.prodMk measurable_const)
      have h := congrArg (fun μ => μ.map mask)
        (originLateralCircleRegularization_dilation_fdd_law  (X := X) (Xc := Xc) (ρ := ρ) (c := c) (ε := ε) (xs := ys) n hX hc hm hρ hcpos (by positivity) (LE.le.trans hr (by simp)) hys)
      rw [Measure.map_map hmask hmy, Measure.map_map hmask hmx] at h
      convert h using 1
      · congr 1
        funext ω i
        by_cases hi : xs i ∈ K <;> simp [mask, ys, hi]
      · congr 1
        funext ω i
        by_cases hi : xs i ∈ K <;> simp [mask, ys, hi]).symm
  have hlaw := spatialIntegral_vector_law_of_fdd_finite (ν := νf) (X := W) (Y := W') (z := z) _ ((hY.measurableAtScale ε).indicator (hK.measurableSet.preimage measurable_snd)) (hZs.indicator (hK.measurableSet.preimage measurable_snd)) hz hiW hiW' hfdd
  have hleft ω j : (∫ x, z j x (W ω x) ∂ν) =
      regularizedLogChaosTestMass P U originLateralPlaneDensity Y γ r ω
        ((f j).compContinuous ⟨scale, by fun_prop⟩) := by
    dsimp only [ν]
    rw [← integral_indicator hK.measurableSet]
    unfold regularizedLogChaosTestMass
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ K
      · simp [W, z, variance, ε, scale, hx, gaussianVariance, gaussianCovariance, pow_two]
      simp [hx, hzero j x hx, scale]
  have hright ω j : (∫ x, z j x (W' ω x) ∂ν) =
      regularizedLogChaosTestMass P V originLateralPlaneDensity Z γ (r - Real.log c) ω (f j) := by
    rw [show regularizedLogChaosTestMass P (originLateralChart (c * ρ)) originLateralPlaneDensity (originLateralCircleRegularization Xc (c * ρ)) γ (r - Real.log c) ω (f j) = ∫ x, (f j) (c * x) * Real.exp (γ * originLateralCircleRegularization Xc (c * ρ) ω (c * Real.exp (-r)) (c * x) - γ ^ 2 / 2 * gaussianVariance P fun η => originLateralCircleRegularization Xc (c * ρ) η (c * Real.exp (-r)) (c * x)) ∂logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity by
        unfold regularizedLogChaosTestMass
        rw [show Real.exp (-(r - Real.log c)) = c * Real.exp (-r) by grind]
        have h := ((show MeasurePreserving (fun x : ℂ => (c : ℂ) * x) (logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity) (logRegularizationReference (originLateralChart (c * ρ)) originLateralPlaneDensity) from ⟨by fun_prop, originLateralReference_dilation (c := c) ρ hcpos⟩).integral_comp ((show Measurable  fun x : ℂ => (c : ℂ) * x  by fun_prop).measurableEmbedding fun _ _ => mul_left_cancel₀ (by exact_mod_cast hcpos.ne'))
          fun x => (f j) x * Real.exp (γ * originLateralCircleRegularization Xc (c * ρ) ω
           (c * Real.exp (-r)) x - γ ^ 2 / 2 * gaussianVariance P fun η =>
            originLateralCircleRegularization Xc (c * ρ) η (c * Real.exp (-r)) x)).symm
        grind [gaussianVariance, gaussianCovariance]]
    dsimp only [ν]
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ K
      · grind [indicator_of_mem, originLateralCircleRegularization_dilation_variance, Real.exp_pos]
      simp [z, hzero j x hx]
  change P.map (fun ω j => ∫ x, z j x (W ω x) ∂ν) =
    P.map (fun ω j => ∫ x, z j x (W' ω x) ∂ν) at hlaw
  grind

include hfc

/-- Compact tests of the actual radial-removed measure are limits of its actual lateral Wick
cutoffs. The local independent chaos is used only through its proved identification. -/
theorem originRadialRemovedGMC_test_limit (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) (hfU : tsupport f ⊆ originLateralChart ρ) :
    TendstoInMeasure P
      (fun r ω => regularizedLogChaosTestMass P (originLateralChart ρ) originLateralPlaneDensity
        (originLateralCircleRegularization Xc ρ) γ r ω f) atTop
      (fun ω => ∫ x, f x ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) := by
  obtain ⟨N, hN, _, hid⟩ := exists_originLateralChartGMC_radial_removed_identity P hX hc hm hρ hcont hγ hγ2 hM
  apply TendstoInMeasure.congr_right _ (hN.2.2.2 f hfc hfU)
  filter_upwards [hid] with ω hω
  rw [hω, ← integral_indicator (isOpen_originLateralChart ρ).measurableSet]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ originLateralChart ρ
    · exact indicator_of_mem hx _
    · have hzero  := image_eq_zero_of_notMem_tsupport fun hf => hx (hfU hf)
      simp_all

omit hX hc hm hρ hfc

/-- A bounded open annulus used to exhaust the punctured plane. -/
def lateralLawAnnulus (n : ℕ) : Set ℂ :=
  {x | 1 / ((n : ℝ) + 2) < ‖x‖ ∧ ‖x‖ < (n : ℝ) + 2}

/-- The annular exhaustion consists of open sets. -/
theorem isOpen_lateralLawAnnulus : IsOpen (lateralLawAnnulus n) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

/-- Its closure is compact and stays away from the origin. -/
theorem lateralLawAnnulus_closure :
    IsCompact (closure (lateralLawAnnulus n)) ∧ 0 ∉ closure (lateralLawAnnulus n) := by
  have hs : closure (lateralLawAnnulus n) ⊆
      {x  | 1 / (n + 2) ≤ ‖x‖ ∧ ‖x‖ ≤ n + 2} := by
    apply closure_minimal
    · exact fun _ hx => ⟨hx.1.le, hx.2.le⟩
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
  constructor
  · apply (isCompact_closedBall (0 : ℂ) (n + 2)).of_isClosed_subset isClosed_closure
    intro x hx
    simpa using (hs hx).2
  · intro h
    have hn : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact (not_le_of_gt hn) (by simpa using (hs h).1)

/-- The annuli increase. -/
theorem lateralLawAnnulus_monotone : Monotone lateralLawAnnulus := by
  intro n k hnk x hx
  exact ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hx.1,
    hx.2.trans_le (by gcongr)⟩

abbrev LateralAnnularOpen :=
  {U : Set ℂ // IsOpen U ∧ IsCompact (closure U) ∧ (0 : ℂ) ∉ closure U}

abbrev LateralLocallyFiniteMeasure :=
  {μ : Measure ℂ // μ {0} = 0 ∧ ∀ K : Set ℂ,
    IsCompact K → (0 : ℂ) ∉ K → μ K < ⊤}

def lateralAnnularMeasureCode (μ : LateralLocallyFiniteMeasure) :
    LateralAnnularOpen → ℝ≥0∞ := fun U => μ.1 U.1

/-- Removing the radial factor preserves finiteness on every compact subset of the
punctured plane. Its logarithmic radii lie in a compact interval. -/
theorem originRadialRemovedGMC_compact_lt_top
    (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) [IsFiniteMeasure M]
    (K : Set ℂ) (hK : IsCompact K) (hzero : 0 ∉ K) :
    M.withDensity (lateralRadialWeight γ A) K < ⊤ := by
  have hr  :=
    (continuous_norm.continuousOn.log fun x hx =>
     norm_ne_zero_iff.mpr fun h => hzero (h ▸ hx)).neg
  obtain ⟨a, ha⟩ := (hK.image_of_continuousOn hr).bddBelow
  obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hr).bddAbove
  have hsub : K ⊆ (fun x => -Real.log ‖x‖) ⁻¹' Icc a b := fun x hx =>
    ⟨ha ⟨x, hx, rfl⟩, hb ⟨x, hx, rfl⟩⟩
  exact ((measure_mono hsub).trans_eq (Measure.map_apply (by fun_prop) measurableSet_Icc).symm).trans_lt (lateralProjectedGMC_Icc_ne_top ..)

include hM

/-- Bounded continuous integrals of finite random measures are measurable up to null sets. -/
theorem finiteMeasure_bcf_integral_aemeasurable (hfin : ∀ ω, IsFiniteMeasure (M ω)) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  let  := hfin
  have hp := (Measure.measurable_lintegral
    (BoundedContinuousFunction.measurable_coe_ennreal_comp f.nnrealPart)).comp_aemeasurable hM
  have hn := (Measure.measurable_lintegral
    (BoundedContinuousFunction.measurable_coe_ennreal_comp (-f).nnrealPart)).comp_aemeasurable hM
  have h : AEMeasurable (fun ω =>
      (∫⁻ x, _ ∂_).toReal -
      (∫⁻ x, _ ∂_).toReal) P :=
    hp.ennreal_toReal.sub hn.ennreal_toReal
  simpa only [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub, BoundedContinuousFunction.toReal_lintegral_coe_eq_integral] using h

include hfc

/-- Compactly supported test integrals of a punctured locally finite random measure
are measurable up to a null event. -/
theorem lateral_compact_test_integral_aemeasurable (hzero : 0 ∉ tsupport f) (hfin : ∀ ω K, IsCompact K → 0 ∉ K → M ω K < ⊤) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  let K := tsupport f
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hr := (measurable_measure_restrict hK).comp_aemeasurable hM
  change AEMeasurable (fun ω => (M ω).restrict K) P at hr
  have he ω : _ = ∫ x, _ ∂M ω :=
    integral_restrict_eq_integral_of_zero_on_compl (g := f) _ hK fun x => image_eq_zero_of_notMem_tsupport
  simpa only [he] using finiteMeasure_bcf_integral_aemeasurable hr f fun ω => ⟨by
                   rw [Measure.restrict_apply_univ]; exact hfin ω K hfc hzero⟩

omit hfc hM

/-- Open-set distance approximations vanish outside the open set. -/
theorem gmcOpenApprox_zero_outside {x : ℂ} (hx : x ∉ U) : gmcOpenApprox U hU n x = 0 := by
  classical
  have h : U ≠ univ := fun h => hx (h ▸ mem_univ x)
  simp [gmcOpenApprox, h, Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hx)]

/-- Every distance approximation has support in the closure of the approximated open set. -/
theorem gmcOpenApprox_tsupport_subset :
    tsupport (gmcOpenApprox U hU n) ⊆ closure U := by
  apply closure_mono
  intro x hx
  by_contra h
  exact hx (gmcOpenApprox_zero_outside n hU h)

/-- Distance approximations recover the mass of a relatively compact open set under
any measure finite on its closure. -/
theorem lateral_openApprox_integral_tendsto {μ : Measure ℂ} (hfin : μ (closure U) < ⊤) :
    Tendsto (fun n => ∫ x, gmcOpenApprox U hU n x ∂μ) atTop (𝓝  (μ U).toReal ) := by
  let : IsFiniteMeasure (μ.restrict (closure U)) := ⟨by
    simp_all⟩
  have he n  :=
    integral_restrict_eq_integral_of_zero_on_compl μ isClosed_closure.measurableSet fun x hx => image_eq_zero_of_notMem_tsupport
       fun h => hx (gmcOpenApprox_tsupport_subset n hU h)
  simpa only [he, show μ.restrict _ U = μ U by rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr subset_closure]] using gmcOpenApprox_integral_tendsto (μ := μ.restrict (closure U)) hU

/-- Equality of finite vectors of compact test integrals determines finite vectors of
relatively compact open-set masses, even for measures with infinite total mass. -/
theorem lateral_open_mass_fdd_of_compact_test_fdd
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M N : Ω → Measure ℂ) (hM : AEMeasurable M P) (hN : AEMeasurable N P)
    (hMf : ∀ ω K, IsCompact K → (0 : ℂ) ∉ K → M ω K < ⊤)
    (hNf : ∀ ω K, IsCompact K → (0 : ℂ) ∉ K → N ω K < ⊤)
    (htest : ∀ {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ),
      (∀ j, HasCompactSupport (f j : ℂ → ℝ)) →
      (∀ j, (0 : ℂ) ∉ tsupport (f j : ℂ → ℝ)) →
      P.map (fun ω j => ∫ x, f j x ∂M ω) = P.map (fun ω j => ∫ x, f j x ∂N ω))
    (ι : Type) [Fintype ι] (U : ι → Set ℂ)
    (hU : ∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ 0 ∉ closure (U j)) :
    P.map (fun ω j => M ω (U j)) = P.map (fun ω j => N ω (U j)) := by
  classical
  let e  := (Fintype.equivFin ι).symm
  let q n j := gmcOpenApprox (U (e j)) (hU (e j)).1 n
  have hqc n j : HasCompactSupport (q n j : _) :=
    (hU _).2.1.of_isClosed_subset (isClosed_tsupport _)
      (gmcOpenApprox_tsupport_subset ..)
  have hqzero n j : _ ∉ tsupport (q n j) :=
    fun h => (hU _).2.2 (gmcOpenApprox_tsupport_subset n _ h)
  let A ω j := (M ω (U (e j))).toReal
  let B ω j := (N ω (U (e j))).toReal
  have hA  := AEMeasurable.of_eval fun j =>
    ((Measure.measurable_coe (hU (e j)).1.measurableSet).comp_aemeasurable hM).ennreal_toReal
  have hB  := AEMeasurable.of_eval fun j =>
    ((Measure.measurable_coe (hU (e j)).1.measurableSet).comp_aemeasurable hN).ennreal_toReal
  have hqm n j := lateral_compact_test_integral_aemeasurable hM _ (hqc ..) (hqzero n j) hMf
  have hqn n j := lateral_compact_test_integral_aemeasurable hN _ (hqc ..) (hqzero n j) hNf
  have hlaw : P.map A = P.map B := by
    apply gmc_limit_test_vector_law (fun n ω j => ∫ x, q n j x ∂M ω) fun n ω j => ∫ x, q n j x ∂N ω
    · fun_prop
    · fun_prop
    · assumption
    · assumption
    · simp_all
    · intro j
      apply tendstoInMeasure_of_tendsto_ae fun n => (hqm ..).aestronglyMeasurable
      grind [ae_of_all, lateral_openApprox_integral_tendsto]
    · intro j
      apply tendstoInMeasure_of_tendsto_ae fun n => (hqn ..).aestronglyMeasurable
      grind [ae_of_all, lateral_openApprox_integral_tendsto]
  let post := fun v : Fin (Fintype.card ι) → ℝ =>
    fun j : ι => ENNReal.ofReal (v (e.symm j))
  have hp : Measurable post := by fun_prop
  have heA : post ∘ A = fun ω j => M ω (U j) := by
    funext ω j
    simp only [post, A, Function.comp_apply, Equiv.apply_symm_apply]
    exact ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono subset_closure)
      (hMf ω _ (hU j).2.1 (hU j).2.2)).ne
  have heB : post ∘ B = fun ω j => N ω (U j) := by
    funext ω j
    simp only [post, B, Function.comp_apply, Equiv.apply_symm_apply]
    exact ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono subset_closure)
      (hNf ω _ (hU j).2.1 (hU j).2.2)).ne
  exact Eq.trans (by grind [AEMeasurable.map_map_of_aemeasurable, hp.aemeasurable]) ((congrArg (Measure.map post) hlaw).trans (by grind [AEMeasurable.map_map_of_aemeasurable, hp.aemeasurable]))

include hM in
/-- Compact test-vector laws determine entire punctured locally finite measure laws. -/
theorem lateral_random_measure_law_of_compact_test_fdd [IsProbabilityMeasure P] {N : Ω → Measure ℂ} (hN : AEMeasurable N P) (hMf : ∀ ω, M ω {0} = 0 ∧ ∀ K ,
      IsCompact K → 0 ∉ K → M ω K < ⊤) (hNf : ∀ ω, N ω {0} = 0 ∧ ∀ K ,
      IsCompact K → 0 ∉ K → N ω K < ⊤) (htest : ∀ {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ),
      (∀ j, HasCompactSupport (f j)) →
      (∀ j, 0 ∉ tsupport (f j)) →
      P.map (fun ω j => ∫ x, f j x ∂M ω) = P.map  fun ω j => ∫ x, f j x ∂N ω ) :
    P.map M = P.map N :=
  by
  classical
  let C := measurableCylinders (fun _ : LateralAnnularOpen => ℝ≥0∞)
  let mOutput : MeasurableSpace LateralLocallyFiniteMeasure :=
    MeasurableSpace.pi.comap lateralAnnularMeasureCode
  let : MeasurableSpace LateralLocallyFiniteMeasure := mOutput
  let outM : Ω → LateralLocallyFiniteMeasure := fun ω => ⟨M ω, hMf ω⟩
  let outN : Ω → LateralLocallyFiniteMeasure := fun ω => ⟨N ω, hNf ω⟩
  let Cout := Set.preimage lateralAnnularMeasureCode '' C
  have hgen : mOutput = MeasurableSpace.generateFrom Cout := by
    simp [mOutput, Cout, C, ← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
  have hcode : Measurable lateralAnnularMeasureCode := Measurable.of_comap_le le_rfl
  have hto : @Measurable LateralLocallyFiniteMeasure LateralLocallyFiniteMeasure
      (Subtype.instMeasurableSpace) mOutput id := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_id]
    let : MeasurableSpace LateralLocallyFiniteMeasure := Subtype.instMeasurableSpace
    exact (measurable_pi_iff.mpr fun U =>
(Measure.measurable_coe U.2.1.measurableSet).comp measurable_subtype_coe).comap_le
  have hom : AEMeasurable outM P :=
    @Measurable.comp_aemeasurable Ω LateralLocallyFiniteMeasure LateralLocallyFiniteMeasure
      _ mOutput P Subtype.instMeasurableSpace outM id hto
      (@AEMeasurable.subtype_mk Ω _ _ _ M P hM _ hMf)
  have hon : AEMeasurable outN P :=
    @Measurable.comp_aemeasurable Ω LateralLocallyFiniteMeasure LateralLocallyFiniteMeasure
      _ mOutput P Subtype.instMeasurableSpace outN id hto
      (@AEMeasurable.subtype_mk Ω _ _ _ N P hN _ hNf)
  have hrestrict n : Measurable
      (fun q : LateralLocallyFiniteMeasure => q.1.restrict (lateralLawAnnulus n)) := by
    let : ∀ q : LateralLocallyFiniteMeasure,
        IsFiniteMeasure (q.1.restrict (lateralLawAnnulus n)) := fun q => ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure)
        (q.2.2 _ (lateralLawAnnulus_closure n).1 (lateralLawAnnulus_closure n).2)⟩
    apply Measurable.measure_of_isPiSystem (by rfl) isPiSystem_isOpen
    · intro S hS
      change IsOpen S at hS
      have hcs : closure (S ∩ lateralLawAnnulus n) ⊆ closure _ :=
        closure_mono inter_subset_right
      simpa only [lateralAnnularMeasureCode, Measure.restrict_apply hS.measurableSet] using
        (measurable_pi_iff.mp hcode) ⟨S ∩ lateralLawAnnulus n, ⟨hS.inter (isOpen_lateralLawAnnulus n),
                                                                  (lateralLawAnnulus_closure n).1.of_isClosed_subset isClosed_closure hcs,
                                                                  fun h => (lateralLawAnnulus_closure n).2 (hcs h)⟩⟩
    · simpa only [lateralAnnularMeasureCode, Measure.restrict_apply_univ] using
        (measurable_pi_iff.mp hcode) ⟨lateralLawAnnulus n,
          isOpen_lateralLawAnnulus n, lateralLawAnnulus_closure n⟩
  have hforget : Measurable (fun q : LateralLocallyFiniteMeasure => q.1) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    rw [show (fun q : LateralLocallyFiniteMeasure => q.1 S) =
        fun q => ⨆ n, q.1.restrict (lateralLawAnnulus n) S by
        funext q
        exact (congrArg (fun μ : Measure ℂ => μ S) (show q.1.restrict _ = q.1 by
            rw [show (⋃ n, lateralLawAnnulus n) = ({0} : Set ℂ)ᶜ by
                ext x
                constructor
                · intro hx
                  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
                  have hpos  := lt_trans (by positivity) hn.1
                  simp_all
                · intro hx
                  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ ..)
                  apply mem_iUnion.mpr
                  refine ⟨n, (div_lt_iff₀ (by positivity)).mpr
                         (by simpa only [mul_comm] using (div_lt_iff₀ (norm_pos_iff.mpr hx)).mp ((le_max_right _ _).trans_lt hn |>.trans (by linarith) : 1 / ‖x‖ < (n : ℝ) + 2)), ?_⟩
                  grind]
            exact Measure.restrict_eq_self_of_ae_mem (by
              rw [ae_iff]; simpa using q.2.1)).symm).trans (Measure.restrict_iUnion_apply_eq_iSup lateralLawAnnulus_monotone.directed_le hS)]
    exact Measurable.iSup fun n => (Measure.measurable_coe hS).comp (hrestrict n)
  have hLaw : P.map outM = P.map outN := by
    apply MeasureTheory.ext_of_generate_finite Cout hgen (by
        intro A hA B hB hAB
        rcases hA with ⟨A', hA', rfl⟩
        rcases hB with ⟨B', hB', rfl⟩
        refine ⟨A' ∩ B', isPiSystem_measurableCylinders A' hA' B' hB' ?_, ?_⟩
        · rcases hAB with ⟨q, hq⟩
          exact ⟨lateralAnnularMeasureCode q, hq⟩
        rfl)
    · intro S hS
      rcases hS with ⟨A, hA, rfl⟩
      rcases (mem_measurableCylinders A).1 hA with ⟨s, As, hAs, rfl⟩
      let vm ω (j : s) := M ω j.1.1
      let vn ω (j : s) := N ω j.1.1
      have hm : AEMeasurable vm P := AEMeasurable.of_eval fun j =>
        (Measure.measurable_coe j.1.2.1.measurableSet).comp_aemeasurable hM
      have hn : AEMeasurable vn P := AEMeasurable.of_eval fun j =>
        (Measure.measurable_coe j.1.2.1.measurableSet).comp_aemeasurable hN
      have hp : P (vm ⁻¹' As) = P (vn ⁻¹' As) := by
        have h := congrArg (fun μ => μ As) ((lateral_open_mass_fdd_of_compact_test_fdd P M N hM hN (fun ω => (hMf ω).2) (fun ω => (hNf ω).2) htest) s _ fun j => j.1.2)
        grind [Measure.map_apply_of_aemeasurable]
      have hs : MeasurableSet (lateralAnnularMeasureCode ⁻¹' cylinder s As) := by
        apply hcode
        rw [← generateFrom_measurableCylinders]
        apply MeasurableSpace.measurableSet_generateFrom <;> assumption
      rw [Measure.map_apply_of_aemeasurable hom hs, Measure.map_apply_of_aemeasurable hon hs]
      assumption
    simp_all
  simpa only [AEMeasurable.map_map_of_aemeasurable hforget.aemeasurable hom,
    AEMeasurable.map_map_of_aemeasurable hforget.aemeasurable hon, Function.comp_def] using (congrArg (fun μ => μ.map fun q  => q.1) hLaw)

/-- Translation preserves the law of the entire polar lateral projection
`DOZZ.lateralProjectedGMC`. -/
theorem lateralProjectedGMC_translation_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 )
    (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 )
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (t : ℝ) :
    P.map (fun ω => (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map
       fun s  => s + t ) =
    P.map  fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)  := by
  let F ω := (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))
  let c := Real.exp (-t)
  have hcpos : 0 < c := Real.exp_pos _
  have hr : Measurable (fun x : ℂ => -Real.log ‖x‖) := by fun_prop
  have hF := originRadialRemovedGMC_aemeasurable γ (originRadialPath_aemeasurable hc hcont) (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM) hM.1
  have hN : AEMeasurable (fun ω => (F ω).map fun x : ℂ => (c : ℂ) * x) P :=
    (Measure.measurable_map _ (by fun_prop)).comp_aemeasurable hF
  have hproj := Measure.measurable_map _ hr
  have h := congrArg (fun μ  => μ.map fun ν => ν.map
   fun x  => -Real.log ‖x‖) (show P.map (fun ω => ((M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))).map (fun x : ℂ => (c : ℂ) * x)) = P.map (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) by
      let : IsProbabilityMeasure P := hX.1
      let F ω := (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))
      have hF := originRadialRemovedGMC_aemeasurable γ (originRadialPath_aemeasurable hc hcont) (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM) hM.1
      have hs : Measurable (fun x : ℂ => (c : ℂ) * x) := by fun_prop
      have hN : AEMeasurable (fun ω => (F ω).map (fun x : ℂ => (c : ℂ) * x)) P :=
        (Measure.measurable_map _ hs).comp_aemeasurable hF
      have hfin ω K hK hz := @originRadialRemovedGMC_compact_lt_top γ
        (originRadialPath Xc ω) (M ω) (hM.1 ω) K hK hz
      have hf ω : ((F ω).map (fun x : ℂ => (c : ℂ) * x)) {0} = 0 ∧ ∀ K, IsCompact K → (0 : ℂ) ∉ K → ((F ω).map (fun x : ℂ => (c : ℂ) * x)) K < ⊤ := by
          have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
          constructor
          · rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
            simpa only [preimage, mem_singleton_iff, mul_eq_zero, hc0, false_or,
              ofPred_eq_eq_singleton] using (originRadialRemovedGMC_origin γ (originRadialPath Xc ω) (M ω))
          · intro K hK hz
            rw [Measure.map_apply (by fun_prop) hK.measurableSet]
            exact (hfin ω) _ ((Homeomorph.mulLeft₀ (c : ℂ) hc0).isCompact_preimage.mpr hK)
              (by grind)
      apply lateral_random_measure_law_of_compact_test_fdd hN hF hf (fun ω => ⟨originRadialRemovedGMC_origin γ _ _, hfin ω⟩)
      intro m f hfc hz
      have he ω j : (∫ x, f j x ∂(F ω).map (fun x : ℂ => (c : ℂ) * x)) =
          ∫ x, f j (c * x) ∂F ω :=
        integral_map hs.aemeasurable (by fun_prop)
      simp_rw [he]
      exact (show P.map (fun ω j => ∫ x, f j x ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) = P.map (fun ω j => ∫ x, f j (c * x) ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) by
          let e := Homeomorph.mulLeft₀ (c : ℂ) (by exact_mod_cast hcpos.ne')
          let T := ⋃ j, tsupport (f j : ℂ → ℝ)
          let K := e ⁻¹' T
          have hK : IsCompact K := e.isCompact_preimage.mpr (isCompact_iUnion hfc)
          obtain ⟨ρ, hρ, hKU⟩ := (show ∃ ρ , 0 < ρ ∧ K ⊆ originLateralChart ρ by
              have hzero : (0 : ℂ) ∉ K := (by
simpa only [K, e, Homeomorph.coe_mulLeft₀] using (by intro h; obtain ⟨j, hj⟩ := mem_iUnion.mp h; grind))
              by_cases hn : K.Nonempty
              · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hn continuous_norm.continuousOn
                have hxpos  := norm_pos_iff.mpr fun h => hzero (h ▸ hx)
                refine ⟨‖x‖ / 4, by positivity, ?_⟩
                intro y hy
                have hxy  := (isMinOn_iff.mp hmin) y hy
                change 2 * (‖x‖ / 4) < ‖y‖
                linarith
              · exact ⟨1, zero_lt_one,  not_nonempty_iff_eq_empty.mp hn  ▸ empty_subset _⟩)
          have hgK j : tsupport (fun x : ℂ => f j (c * x)) ⊆ K :=
            (tsupport_comp_subset_preimage (f j) e.continuous).trans
              (preimage_mono (subset_iUnion (fun j => tsupport (f j)) j))
          have hgc j  :=
            (hfc j).comp_homeomorph e
          have hgU j  :=
            (hgK j).trans hKU
          have hfV j : tsupport (f j) ⊆ originLateralChart (c * ρ) := by
            intro x hx
            have h := (originLateralChart_dilation_mem (ρ := ρ) (x := e.symm x) hcpos).mpr (hKU (by
                change e (e.symm x) ∈ T
                rw [e.apply_symm_apply]
                apply mem_iUnion.mpr <;> grind))
            change e (e.symm x) ∈ originLateralChart (c * ρ) at h
            simp_all
          let  := hX.1
          let g (j : Fin m) := (f j).compContinuous ⟨fun x  => c * x, by fun_prop⟩
          let T := fun r ω j => regularizedLogChaosTestMass P (originLateralChart (c * ρ))
            originLateralPlaneDensity (originLateralCircleRegularization Xc (c * ρ)) γ r ω (f j)
          let S := fun r ω j => regularizedLogChaosTestMass P (originLateralChart ρ)
            originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω (g j)
          have hmT r j : Measurable (fun ω => T r ω j) :=
            DOZZ.Assembly.admissibleCutoffIntegral_measurable r (by fun_prop) (originLateralCircleRegularization_admissible hX (c * ρ) hc hm (by positivity)) γ
          have hmS r j : Measurable (fun ω => S r ω j) :=
            DOZZ.Assembly.admissibleCutoffIntegral_measurable r (g j).continuous.measurable (originLateralCircleRegularization_admissible hX ρ hc hm hρ) γ
          have heps : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 (0 : ℝ)) :=
            Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
          obtain ⟨L, hL⟩ := eventually_atTop.mp (heps.eventually (gt_mem_nhds (lt_min (lt_min hρ zero_lt_one) (div_pos (lt_min (mul_pos hcpos hρ) zero_lt_one) hcpos) : 0 < min (min ρ 1) ((min (c * ρ) 1) / c))))
          let t (n : ℕ) := ((L + n : ℕ) : ℝ)
          have ht : Tendsto t atTop atTop := by
            simpa only [Nat.add_comm, Function.comp_def] using
              (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat L)
          have hlimT j := (originRadialRemovedGMC_test_limit hX (c * ρ) hc hm (mul_pos hcpos hρ) (f j) (hfc j) hcont hγ hγ2 hM (hfV j)).comp ((tendsto_atTop_add_const_right atTop (-Real.log c) ht).congr fun _ => by ring : Tendsto (fun n => t n - Real.log c) atTop atTop)
          have hlimS j := (originRadialRemovedGMC_test_limit hX ρ hc hm hρ (g j) (hgc j) hcont hγ hγ2 hM (hgU j)).comp ht
          apply gmc_limit_test_vector_law
            (fun n => T (t n - Real.log c)) fun n => S (t n)
          · fun_prop
          · fun_prop
          · exact AEMeasurable.of_eval fun j =>
              ((hlimT j).aestronglyMeasurable fun n => (hmT _ j).aestronglyMeasurable).aemeasurable
          · exact AEMeasurable.of_eval fun j =>
              ((hlimS j).aestronglyMeasurable fun n => (hmS _ j).aestronglyMeasurable).aemeasurable
          · intro n
            have hb := (hL (L + n) (Nat.le_add_right L n)).le
            have hbc : c * Real.exp (-t n) ≤ min (c * ρ) 1 := by
              simpa only [mul_comm] using
                (le_div_iff₀ hcpos).mp (hb.trans (min_le_right _ _))
            exact originLateralCutoff_dilation_test_vector_law hX ρ hc hm hρ hcpos (hb.trans (min_le_left _ _)) hbc hK hKU (fun j x hx => image_eq_zero_of_notMem_tsupport fun h => hx (mem_iUnion.mpr ⟨j, h⟩))
          · assumption
          assumption).symm)
  rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hN,
    AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hF] at h
  have he ω : ((F ω).map fun x : ℂ => (c : ℂ) * x).map
      (fun x : ℂ => -Real.log ‖x‖) =
      (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map (fun s : ℝ => s + t) := by
    rw [logRadiusProjection_dilation (originRadialRemovedGMC_origin γ _ _) hcpos]
    change (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map _ = _
    simp [c]
  change P.map (fun ω => ((F ω).map fun x : ℂ => (c : ℂ) * x).map
    fun x : ℂ => -Real.log ‖x‖) =
    P.map (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) at h
  grind

end DOZZ.Proofs
