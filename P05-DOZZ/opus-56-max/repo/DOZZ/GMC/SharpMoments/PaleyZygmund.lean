module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.FieldChaosConstantTrickConcave
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.GMC.Moments.CircleScale
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability
public import DOZZ.GFFStructure.GaussianClosure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

variable {Ω : Type*} (z : ℂ) [MeasurableSpace Ω] {a : ℂ} {P : Measure Ω} {c : ℝ} {X : Ω → Distr}
  {Z : Ω → ℝ≥0∞} (R : ℝ) {Xc : Ω → ℂ → ℝ → ℝ} {p : ℝ} (μ : Measure ℂ) (γ : ℝ) (n : ℕ) (r : ℝ)
  {A : Set ℂ} (x : ℂ) [IsFiniteMeasure μ]

/-- A finite-cutoff circle GMC is a measurable random measure. -/
theorem regularizedGMC_measurable (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) :
    Measurable  fun ω => regularizedGMC P Xc γ r ω  := by
  classical
  let _ := hX.1
  let V (x : ℂ) := ∫ ω, Xc ω x r ^ 2 ∂P
  have hVmeas : Measurable V := (show Measurable _ by
                              have hbase  :=
                                (hXc.1 r).comp measurable_swap
                              change Measurable fun p : ℂ × Ω => _ ^ 2
                              rw [show (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
                                  fun p => Xc p.2 p.1 r * Xc p.2 p.1 r by grind]
                              exact hbase.mul hbase).stronglyMeasurable.integral_prod_right.measurable
  have hnormPlus : Measurable  normPlus  := by
    unfold normPlus
    fun_prop
  let density : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let G (p : Ω × ℂ) := if p.2 ∈ A then density p else 0
  have hG : Measurable G :=
    Measurable.ite (hA.preimage measurable_snd) (by
      have hfield  := hXc.1 r
      fun_prop) measurable_const
  have hsection ω :
       ∫⁻ x in A, density (ω, x) ∂volume  = ∫⁻ x, G (ω, x) ∂volume := by
    rw [← lintegral_indicator hA]
    rfl
  rw [show (fun ω => regularizedGMC P Xc γ r ω A) =
      fun ω => ∫⁻ x, G _ ∂volume by
      funext ω
      rw [regularizedGMC, withDensity_apply _ hA]
      exact hsection ω]
  fun_prop

/-- Integrating any nonnegative measurable spatial test against the expected cutoff chaos gives
the same integral as against the GMC reference measure. -/
theorem regularizedGMC_lintegral_test_eq_reference (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) {φ : ℂ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, ∫⁻ x, φ x ∂regularizedGMC P Xc γ r ω ∂P =
      ∫⁻ x, φ x ∂gmcReferenceMeasure := by
  classical
  have hμ  := regularizedGMC_measurable γ r hX hXc
  have hJoin : (P.map (regularizedGMC P Xc γ r)).join = gmcReferenceMeasure := by
    apply Measure.ext
    intro A hA
    rw [Measure.join_apply hA, lintegral_map (Measure.measurable_coe hA) hμ]
    apply regularizedGMC_lintegral_eq_reference <;> assumption
  exact (Eq.trans (by
symm
exact lintegral_map (Measure.measurable_lintegral hφ) hμ) (Measure.lintegral_join hφ.aemeasurable).symm).trans (by grind)

/-- The cutoff measure is finite almost surely, since its expected total mass is finite. -/
theorem regularizedGMC_finite_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) :
    ∀ᵐ ω ∂P, IsFiniteMeasure (regularizedGMC P Xc γ r ω) := by
  let μ  :=  regularizedGMC P Xc γ r 
  have hfinite : ∫⁻ ω, μ ω Set.univ ∂P ≠ ∞ := by
    rw [show ∫⁻ ω, μ ω Set.univ ∂P = gmcReferenceMeasure Set.univ by
        simpa using regularizedGMC_lintegral_test_eq_reference (P := P) (X := X) (Xc := Xc) (φ := fun _ => 1) γ r hX hXc measurable_const]
    exact gmcReferenceMeasure_univ_ne_top
  filter_upwards [ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp (regularizedGMC_measurable    γ r hX hXc)) hfinite] with ω hω
  exact ⟨hω⟩

/-- Under a circle witness, the admissible logarithmic cutoff and the circle GMC
`DOZZ.regularizedGMC` have the same test integral at matching logarithmic scale. -/
theorem circleCutoff_testMass_eq_regularizedGMC
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (ω : Ω) (f : BoundedContinuousFunction ℂ ℝ) :
    regularizedLogChaosTestMass P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
        (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ r ω f =
      ∫ x, f x ∂regularizedGMC P Xc γ r ω := by
  classical
  let V (x : ℂ) := ∫ ω', Xc ω' x r ^ 2 ∂P
  have hVmeas : Measurable V := by
    let _ := hX.1
    change Measurable fun x => ∫ ω', (fun x ω' => Xc ω' x r ^ 2) x ω' ∂P
    exact (show Measurable _ by
        have hbase  :=
          (hXc.1 r).comp measurable_swap
        change Measurable fun p : ℂ × Ω => _ ^ 2
        rw [show (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
            fun p => Xc p.2 p.1 r * Xc p.2 p.1 r by grind]
        exact hbase.mul hbase).stronglyMeasurable.integral_prod_right.measurable
  have hweightMeas : Measurable  fun x : ℂ => normPlus x ^ (-4 : ℝ)  := by
    unfold normPlus
    fun_prop
  let d₀ (x : ℂ) := normPlus x ^ (-4 : ℝ)
  let d₁ (x : ℂ) := Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ)
  let e₀ (x : ℂ) := ENNReal.ofReal (d₀ x)
  let e₁ (x : ℂ) := ENNReal.ofReal (d₁ x)
  have he₀ : Measurable e₀ := ENNReal.measurable_ofReal.comp hweightMeas
  have he₁ : Measurable e₁ := ENNReal.measurable_ofReal.comp (by
      have hfield : Measurable  fun x : ℂ => Xc ω x r  :=
        (hXc.1 r).comp (measurable_const.prodMk measurable_id)
      fun_prop)
  have hd₀nonneg x : 0 ≤ d₀ x := Real.rpow_nonneg (le_of_lt (by simp [normPlus])) _
  have hd₁nonneg x : 0 ≤ d₁ x := mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (le_of_lt (by simp [normPlus])) _)
  have hright :
       ∫ x, f x ∂regularizedGMC P Xc γ r ω  =
        ∫ x, (e₁ x).toReal * f x ∂volume := by
    rw [regularizedGMC, integral_withDensity_eq_integral_toReal_smul he₁ (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    rfl
  exact ((show regularizedLogChaosTestMass P Set.univ d₀
        _ γ r ω f =
        ∫ x, (e₀ x).toReal * (f x * Real.exp
          _) ∂volume by
      rw [regularizedLogChaosTestMass, logRegularizationReference, Measure.restrict_univ, integral_withDensity_eq_integral_toReal_smul he₀ (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [show Real.log _ = r by simp]
      rfl).trans (by
grind [ENNReal.toReal_ofReal])).trans hright.symm

/-- The variance of a circle average is a measurable function of its center. -/
theorem circleAverage_variance_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Xc : Ω → ℂ → ℝ → ℝ) (hmeas : ∀ r, Measurable  fun p : Ω × ℂ => Xc p.1 p.2 r )
    (r : ℝ) :
    Measurable  fun x => gaussianVariance P  fun ω => Xc ω x r   := by
  have hvar : Measurable  fun x  => ∫ ω, Xc ω x r ^ 2 ∂P  :=
    (((hmeas r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  rw [show (fun x  => gaussianVariance ..) =
      fun x => ∫ ω, Xc ω x r ^ 2 ∂P by
      funext x
      grind [gaussianVariance, gaussianCovariance]]
  assumption

/-- A circle average has its centered Gaussian law with the variance computed by the second-moment
definition `DOZZ.gaussianVariance`. The accompanying nonnegativity is useful when converting that
variance to an `NNReal` normalization. -/
theorem circleAverage_gaussian_law_and_variance_nonneg (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) :
    HasLaw (fun ω => Xc ω x r)
        (gaussianReal 0 (gaussianVariance P  fun ω => Xc ω x r ).toNNReal) P ∧
      0 ≤ gaussianVariance P  fun ω => Xc ω x r  := by
  let Z : Ω → Fin 1 → ℝ := fun ω _ => Xc ω x r
  obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance (P := P) (Z := Z) (by
      simpa using circleAverage_finite_family_jointly_gaussian P X hX Xc hXc
        fun _ : Fin 1 => (x, r)) 0
  have hv : 0 ≤ gaussianVariance P  fun ω => Xc ω x r  := by
    rw [show gaussianVariance .. = v by assumption]
    positivity
  have hvEq : v = (gaussianVariance P fun ω => Xc ω x r).toNNReal := by
    apply NNReal.coe_injective
    grind [Real.coe_toNNReal]
  refine ⟨⟨(hXc.1 r).comp (measurable_id.prodMk measurable_const) |>.aemeasurable, ?_⟩, hv⟩
  grind

/-- Finite-cutoff affine scaling for several weighted chaos integrals. The covariance identity for
circle averages supplies the common Gaussian scalar, and `ChaosLawFDD` transfers its finite
dimensional law to the integrals. -/
theorem circleAverage_affine_scaled_wick_integral_law {S : Type*} [MeasurableSpace S] {m : ℕ} (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) (ν : Measure S) [IsProbabilityMeasure ν] (hc : 0 < c) (hc₁ : c ≤ 1) (z : S → ℂ) (hz : Measurable z) (hbase : ∀ x, ‖z x‖ + Real.exp (-r) ≤ 1) (hscaled : ∀ x, ‖a + c * z x‖ + Real.exp (-(r - Real.log c)) ≤ 1) (weight : Fin m → S → ℝ) (hweight : ∀ j, Measurable (weight j)) (hweight_nonneg : ∀ j x, 0 ≤ weight j x) (hweight_int : ∀ j, Integrable (weight j) ν) :
    let σ : ℝ := -Real.log c
    let varianceBase : S → ℝ≥0 := fun x =>
      (gaussianVariance P  fun ω => Xc ω (z x) r ).toNNReal
    let varianceTotal : S → ℝ≥0 := fun x =>
      (gaussianVariance P  fun ω => Xc ω (a + c * z x) (r - Real.log c) ).toNNReal
    let W : Ω × ℝ → ℝ := Prod.snd
    Measure.map (fun ω => fun j => ∫ x, weight j x * Real.exp
        (γ * Xc ω (a + c * z x) (r - Real.log c) - γ ^ 2 / 2 *
           varianceTotal x ) ∂ν) P =
      Measure.map (fun p  => fun j =>
        Real.exp (γ * W p - γ ^ 2 / 2 * σ) *
          ∫ x, weight j x * Real.exp
            (γ * Xc p.1 (z x) r - γ ^ 2 / 2 *  varianceBase x ) ∂ν)
        (P.prod (gaussianReal 0 ⟨-Real.log c,
          neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc₁)⟩)) := by
  classical
  let σ  := -Real.log c
  let varianceBase (x : S) := (gaussianVariance P (fun ω => Xc ω (z x) r)).toNNReal
  let varianceTotal (x : S) := (gaussianVariance P (fun ω => Xc ω (a + c * z x) (r - Real.log c))).toNNReal
  let W : Ω × ℝ → ℝ := Prod.snd
  let G  := gaussianReal 0 ⟨-Real.log c,
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc₁)⟩
  let P'  := P.prod G
  let X' : Ω → S → ℝ := fun ω x => Xc ω (a + c * z x) (r - Real.log c)
  let Y : Ω × ℝ → S → ℝ := fun p x => Xc p.1 (z x) r
  let : IsProbabilityMeasure P := hX.1
  have hG : IsProbabilityMeasure (gaussianReal 0 ⟨-_,
      neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc₁)⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal ..
  let : IsProbabilityMeasure G := by assumption
  have hX' : Measurable (fun p : Ω × S => X' p.1 p.2) := by
    dsimp [X']
    exact (hXc.1 _).comp (by fun_prop :
      Measurable fun p : Ω × S => (p.1, a + c * z p.2))
  have hY : Measurable (fun p : (Ω × ℝ) × S => Y p.1 p.2) := by
    dsimp [Y]
    exact (hXc.1 r).comp (by fun_prop :
      Measurable fun p : (Ω × ℝ) × S => (p.1.1, z p.2))
  have hXlaw x : HasLaw (fun ω => X' ω x)
      (gaussianReal 0 (varianceTotal x)) P := (circleAverage_gaussian_law_and_variance_nonneg _ _ hX hXc).1
  have hYbaseLaw x : HasLaw _
      (gaussianReal 0 (varianceBase x)) P := (circleAverage_gaussian_law_and_variance_nonneg r _ hX hXc).1
  have hYlaw x : HasLaw (fun p : _ => Y p x)
      _ P' := ⟨by fun_prop, by
                                          rw [show Measure.map (fun p : Ω × ℝ => Y p x) P' =
                                            Measure.map (fun ω => Xc ω (z x) r) P by
                                              have hbaseMeas : Measurable (fun ω : Ω => Xc ω (z x) r) := (hXc.1 r).comp (measurable_id.prodMk measurable_const)
                                              rw [show (fun p  => Y p x) =
                                                (fun ω => Xc ω _ r) ∘ Prod.fst by rfl,
                                                ← Measure.map_map hbaseMeas measurable_fst,
                                                measurePreserving_fst.map_eq], (hYbaseLaw x).map_eq]
                                        ⟩
  have hbaseVariance x  :=
    (circleAverage_gaussian_law_and_variance_nonneg r (z x) hX hXc).2
  have htotalVariance x  :=
    (circleAverage_gaussian_law_and_variance_nonneg (r - Real.log c) (a + c * z x) hX hXc).2
  have hVariance x : (varianceBase x) + σ = (varianceTotal x) := by
    have hbaseVar  := Real.coe_toNNReal _ (hbaseVariance x)
    have htotalVar : (varianceTotal x : ℝ) =
        _ := Real.coe_toNNReal _ (htotalVariance x)
    have hmean := (circleAverage_isGaussianProcess P X Xc hX hXc).2
    have hbaseCov : gaussianVariance P (fun ω => Xc ω (z x) r) =
        ProbabilityTheory.covariance (fun ω => Xc ω (z x) r)
          (fun ω => Xc ω (z x) r) P := by
      simp_all [gaussianVariance, gaussianCovariance, ProbabilityTheory.covariance]
    have htotalCov : gaussianVariance P
        (fun ω => Xc ω (a + c * z x) (r - Real.log c)) =
        ProbabilityTheory.covariance (fun ω => Xc ω (a + c * z x) (r - Real.log c))
          (fun ω => Xc ω (a + c * z x) (r - Real.log c)) P := by
      simp_all [gaussianVariance, gaussianCovariance, ProbabilityTheory.covariance]
    have hcov := circleAverage_covariance_affine_scale hX hXc _ hc r (hbase x) (hbase x) (hscaled x) (hscaled x)
    grind
  have hFDD (n : ℕ) (xs : Fin n → S) : Measure.map (fun ω i => X' ω _) P =
        Measure.map (fun p : _ => fun i => Y p (xs i) + W p) P' := (circleAverage_affine_scaled_fdd_law hX hXc hc hc₁ (fun i => hbase _) fun i => hscaled _)
  have hShiftLaw x : HasLaw (fun p : Ω × ℝ => Y p x + W p)
      (gaussianReal 0 (varianceTotal x)) P' := by
    have hvecMeas : Measurable (fun ω : Ω => fun _ : Fin 1 => X' ω x) := by
      fun_prop
    have hvecMeas' : Measurable (fun p : Ω × ℝ => fun _ : Fin 1 => Y p x + W p) := by
      fun_prop
    have hproj : Measurable (fun v : Fin 1 → ℝ => _) := measurable_pi_apply 0
    have hleft : Measure.map (fun ω => X' ω x) P =
        (Measure.map (fun ω => fun _  => X' ω x) P).map
          (fun v : Fin 1 → ℝ => v 0) := by
      change Measure.map ((fun v : _ => v 0) ∘
        (fun ω => fun _ : Fin 1 => X' ..)) P = _
      grind [Measure.map_map]
    have hright : Measure.map (fun p  => Y p x + W p) P' =
        (Measure.map (fun p  => fun _ : Fin 1 => Y p x + W p) P').map
          (fun v : Fin 1 → ℝ => v 0) := by
      change Measure.map ((fun v : _ => v 0) ∘
        (fun p : _ => fun _ : Fin 1 => _)) P' = _
      grind [Measure.map_map]
    exact ⟨by fun_prop,
      (show Measure.map .. =
        Measure.map .. by simp_all).symm.trans (hXlaw x).map_eq⟩
  exact (chaosLawFDD_independent_scalar_shift _ ν γ hweight hX' hY measurable_snd ((measurable_real_toNNReal.comp
                        (circleAverage_variance_measurable  Xc hXc.1 r)).comp
                          hz : Measurable varianceBase) ((measurable_real_toNNReal.comp
                                      (circleAverage_variance_measurable  Xc hXc.1 _)).comp
                                        (by fun_prop)) hweight_nonneg hweight_int hVariance hXlaw hYlaw hShiftLaw hFDD)

/-- A continuous radial cutoff increasing to the indicator of an open ball. -/
def openBallApproxFun (z : ℂ) (R : ℝ) (n : ℕ) (x : ℂ) : ℝ :=
  max 0 (min 1 ((n : ℝ) * (R - ‖x - z‖)))

theorem openBallApproxFun_continuous :
    Continuous (openBallApproxFun z R n) := by
  unfold openBallApproxFun
  fun_prop

theorem openBallApproxFun_bounds :
    0 ≤ openBallApproxFun z R n x ∧ openBallApproxFun z R n x ≤ 1 := by
  unfold openBallApproxFun
  simp

/-- The ball approximants as bounded continuous functions. -/
def openBallApprox (z : ℂ) (R : ℝ) (n : ℕ) :
    BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨openBallApproxFun z R n, openBallApproxFun_continuous z R n⟩ 1 (by
      intro x y
      have hx := openBallApproxFun_bounds z R n x
      have hy := openBallApproxFun_bounds z R n y
      change dist (openBallApproxFun z R n x) (openBallApproxFun z R n y) ≤ 1
      rw [Real.dist_eq]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩)

theorem openBallApproxFun_tendsto :
    Tendsto (fun n : ℕ => openBallApproxFun z R n x) atTop
      (𝓝 ((Metric.ball z R).indicator (fun _ => 1) x)) := by
  by_cases hx : dist x z < R
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (R - ‖x - z‖))
    have hEventually : (fun _  => (1 : ℝ)) =ᶠ[atTop]
        fun n => openBallApproxFun z R n x := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : _ < (n : ℝ) := lt_of_lt_of_le hN (by gcongr)
      have hprod : 1 ≤ (n : ℝ) * (R - ‖x - z‖) := by
        have := (div_lt_iff₀ (by
            grind [dist_eq_norm])).mp hn'
        nlinarith
      grind [openBallApproxFun]
    have hT  :=
      Tendsto.congr' hEventually tendsto_const_nhds
    simp_all
  · have hzero n : openBallApproxFun z R n x = 0 := by
      simp [openBallApproxFun, max_eq_left ((min_le_right ..).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
                                                                        (sub_nonpos.mpr (by simpa [dist_eq_norm] using  le_of_not_gt hx ))))]
    simp_all

/-- The topological support of each cutoff stays inside the closed ball. -/
theorem openBallApprox_tsupport_subset :
    tsupport (openBallApprox z R n) ⊆ Metric.closedBall z R := closure_minimal (by
                                                                     intro x hx
                                                                     by_contra hball
                                                                     have hx' : R < _ := lt_of_not_ge hball
                                                                     have hzero : (openBallApprox z R n) x = 0 := by
                                                                       simp [openBallApprox, openBallApproxFun, max_eq_left ((min_le_right ..).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
                                                                                                                                                         (sub_nonpos.mpr (by simpa [dist_eq_norm] using hx'.le))))]
                                                                     simp_all) Metric.isClosed_closedBall

/-- Integrals of the cutoffs converge to the mass of an open ball for every finite measure. -/
theorem openBallApprox_integral_tendsto :
    Tendsto (fun n  => ∫ x, openBallApprox z R n x ∂μ) atTop
      (𝓝 (μ.real (Metric.ball z R))) := by
  have hs : MeasurableSet (Metric.ball z R) := Metric.isOpen_ball.measurableSet
  have hdomconv := tendsto_integral_of_dominated_convergence
    _
    (fun n => (openBallApprox ..).continuous.measurable.aestronglyMeasurable)
    (integrable_const 1 : Integrable _ μ) (by
      intro n
      filter_upwards [] with x
      have hx := openBallApproxFun_bounds z R n x
      simpa [openBallApprox, abs_of_nonneg hx.1] using hx.2) (ae_of_all _ (openBallApproxFun_tendsto z R))
  simp_all

/-- Pulling back the centered cutoff by an affine map gives a cutoff on the target disk. -/
def openBallAffineApprox (a : ℂ) (c R : ℝ) (n : ℕ) :
    BoundedContinuousFunction ℂ ℝ :=
  (openBallApprox 0 R n).compContinuous
    ⟨fun y => (c : ℂ)⁻¹ • (y - a), by fun_prop⟩

variable (hX : IsEquatorGFF P X) (hZ : AEMeasurable Z P) (hXc : IsCircleAverage P X Xc)
  (hc : 0 < c) (hp0 : 0 ≤ p) (hA : MeasurableSet A) (hp1 : p ≤ 1)

include hc in
/-- The affine pullback cutoff has support inside the target closed ball. -/
theorem openBallAffineApprox_tsupport_subset :
    tsupport (openBallAffineApprox a c R n) ⊆ Metric.closedBall a (c * R) := closure_minimal (by
                                                                                   intro y hy
                                                                                   by_contra hball
                                                                                   have hnorm : R < ‖y - a‖ / c := by
                                                                                     simp_all [lt_div_iff₀ hc, dist_eq_norm, mul_comm]
                                                                                   have hzero : (openBallAffineApprox a c R n) y = 0 := by
                                                                                     have hbase : openBallApproxFun 0 R n ((c : ℂ)⁻¹ • (y - a)) = 0 := by
                                                                                       simp [openBallApproxFun, abs_of_pos hc, max_eq_left ((min_le_right ..).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
                                                                                                                                                                        (sub_nonpos.mpr (show R < c⁻¹ * ‖y - a‖ by grind).le)))]
                                                                                     assumption
                                                                                   simp_all) Metric.isClosed_closedBall

/-- Applying the affine map to the pulled-back cutoff recovers the source cutoff. -/
theorem openBallAffineApprox_comp_affine (hc : c ≠ 0) :
    openBallAffineApprox a c R n (a + c • x) = openBallApprox 0 R n x := by
  have hcancel : (c : ℂ)⁻¹ • (a + c • x - a) = x := by
    simp_all
  change (openBallApprox .. : _) ((c : ℂ)⁻¹ • _) = _
  grind

include hc in
/-- Integrals of affine pullback cutoffs converge to the mass of the target open ball. -/
theorem openBallAffineApprox_integral_tendsto :
    Tendsto (fun n  => ∫ y, openBallAffineApprox a c R n y ∂μ) atTop
      (𝓝 (μ.real (Metric.ball a (c * R)))) := by
  have hlim : ∀ᵐ y ∂μ,
      Tendsto (fun n  => _) atTop
        (𝓝 ((Metric.ball a (c * R)).indicator (fun _ => (1 : ℝ)) y)) := ae_of_all _ fun y => by
                                                                    have hbase := openBallApproxFun_tendsto 0 R ((c : ℂ)⁻¹ • (y - a))
                                                                    have hiff : dist y a < c * R ↔ |c|⁻¹ * ‖y - a‖ < R := by
                                                                      rw [dist_eq_norm]
                                                                      constructor
                                                                      · intro h
                                                                        have h'' : ‖y - a‖ / c < R := by
                                                                          apply (div_lt_iff₀ hc).2
                                                                          linarith
                                                                        grind
                                                                      · intro h
                                                                        have h' : ‖y - a‖ / c < R := by
                                                                          grind [mul_comm]
                                                                        simpa [mul_comm] using (div_lt_iff₀ hc).1 h'
                                                                    have hseq : (fun n : ℕ => openBallAffineApprox a c R n y) =
                                                                        fun n => openBallApproxFun 0 R n ((c : ℂ)⁻¹ • (y - a)) := by
                                                                      rfl
                                                                    rw [hseq]
                                                                    convert hbase using 1
                                                                    simp [Set.indicator, hiff]
  have hs : MeasurableSet (Metric.ball a (c * R)) := Metric.isOpen_ball.measurableSet
  have hdomconv := tendsto_integral_of_dominated_convergence
    _
    (fun n => (openBallAffineApprox ..).continuous.measurable.aestronglyMeasurable)
    (integrable_const 1) (by
      intro n
      have hEq : (openBallAffineApprox a c R n : _) =ᵐ[μ]
          fun y => openBallApprox 0 R n ((c : ℂ)⁻¹ • _) :=
        Filter.Eventually.of_forall fun _ => rfl
      filter_upwards [hEq] with y hy
      rw [hy, Real.norm_eq_abs]
      have hb := openBallApproxFun_bounds 0 R n ((c : ℂ)⁻¹ • (y - a))
      have hcoe : (openBallApprox 0 R n : ℂ → ℝ) _ =
          openBallApproxFun 0 R n ((c : ℂ)⁻¹ • (y - a)) := rfl
      grind) hlim
  simp_all

include hp0 hp1 in
/-- On a probability space, finite first moment implies finite `p`th extended moment for every
`p ∈ [0,1]`, with the explicit bound `1 + E[f]`. -/
theorem lintegral_rpow_le_one_add_of_probability [IsProbabilityMeasure P] (f : Ω → ℝ≥0∞) :
    ∫⁻ ω,  f ω  ^ p ∂P ≤ 1 + ∫⁻ ω, f ω ∂P := by
  calc
    _ ≤ ∫⁻ ω,  1 + f ω  ∂P :=
      lintegral_mono fun ω =>  by
      by_cases hx :  f ω  ≤ 1
      · exact (ENNReal.rpow_le_one hx hp0).trans (by simp)
      · calc
          _ ≤ _ := (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hp1).trans_eq (ENNReal.rpow_one (f ω))
          _ ≤ _ := le_add_of_nonneg_left (by norm_num) 
    _ = 1 + ∫⁻ ω, f ω ∂P := by
      simp

include hX hXc hA

/-- A finite circle-cutoff GMC mass is measurable as a random variable on every Borel set. -/
theorem regularizedGMC_mass_aemeasurable :
    AEMeasurable (fun ω => regularizedGMC P Xc γ r ω A) P := by
  classical
  have  := hX.1
  let V (x : ℂ) := ∫ ω, Xc ω x r ^ 2 ∂P
  have hVmeas : Measurable V := by
    change Measurable fun x => ∫ ω, (fun x ω => Xc ω x r ^ 2) x ω ∂P
    exact (show Measurable _ by
        have hbase  :=
          (hXc.1 r).comp measurable_swap
        change Measurable fun p : ℂ × Ω => _ ^ 2
        rw [show (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
            fun p => Xc p.2 p.1 r * Xc p.2 p.1 r by grind]
        exact hbase.mul hbase).stronglyMeasurable.integral_prod_right.measurable
  have hfield  := hXc.1 r
  have hnormprod : Measurable  fun p : Ω × ℂ => normPlus p.2  :=
    (show Measurable  fun x : ℂ => normPlus x  by
      unfold normPlus
      fun_prop).comp measurable_snd
  let G (p : Ω × ℂ) := if p.2 ∈ A then (fun p => ENNReal.ofReal
            (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))) p else 0
  have hG : Measurable G := Measurable.ite (hA.preimage measurable_snd) (by fun_prop) measurable_const
  have hsection ω : regularizedGMC P Xc γ r ω A =
      ∫⁻ x, G (ω, x) ∂volume := by
    rw [regularizedGMC, withDensity_apply _ hA, ← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    rfl
  measurability

include hp0 hp1 in
/-- On a probability space, a finite-cutoff GMC mass has every subunit positive moment bounded
by one plus its deterministic first moment. The bound is uniform in the cutoff. -/
theorem regularizedGMC_subunit_moment_le :
    ∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ r ω A) p ∂P ≤
      1 + gmcReferenceMeasure A := by
  have  := hX.1
  have hsub := lintegral_rpow_le_one_add_of_probability (P := P) hp0 hp1 fun ω => regularizedGMC P Xc γ r ω A
  rw [regularizedGMC_lintegral_eq_reference γ hX hXc r hA] at hsub
  assumption

omit hX hXc hA

include hZ

/-- Hölder's inequality for the part of `Z` above a level. -/
theorem paleyZygmund_holder {q : ℝ} (hpq : p.HolderConjugate q) (c : ℝ≥0∞) :
    ∫⁻ ω, {ω | c < Z ω}.indicator Z ω ∂P ≤
      (∫⁻ ω, Z ω ^ p ∂P) ^ (1 / p) *  P {ω | c < Z ω}  ^ (1 / q) := by
  have hAm : NullMeasurableSet {ω | c < _} P := nullMeasurableSet_lt aemeasurable_const hZ
  have hg : AEMeasurable ({ω | _}.indicator fun _ => (1 : ℝ≥0∞)) P :=
    aemeasurable_const.indicator₀ hAm
  have hmul : {ω | c < Z ω}.indicator Z = Z * {ω | c < Z ω}.indicator fun _ => (1 : ℝ≥0∞) := by
    funext ω
    by_cases h : c < Z ω <;> simp [h]
  have hpow ω :  {ω | c < Z ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω  ^ q =
      {ω | c < Z ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases h : c < Z ω
    · simp [h]
    simp [h, hpq.symm.pos]
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hZ hg
  simp_all

/-- Paley–Zygmund with a `p`-th moment: a lower bound `m` on the mean and an upper bound `K` on the
`p`-th moment give a quantitative lower bound on the probability of exceeding `θ m`. -/
theorem paley_zygmund_lintegral [IsProbabilityMeasure P] {θ m K : ℝ} (hp : 1 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hm : 0 < m) (hK : 0 < K) (hmZ : ENNReal.ofReal m ≤ ∫⁻ ω, Z ω ∂P) (hKZ : ∫⁻ ω, Z ω ^ p ∂P ≤ ENNReal.ofReal K) :
    ENNReal.ofReal (((1 - θ) * m) ^ (p / (p - 1)) / K ^ (1 / (p - 1))) ≤
      P {ω | ENNReal.ofReal (θ * m) < Z ω} := by
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.div_le_of_le_mul' (by
      have hp1  := sub_pos.2 hp
      have hq  := div_pos (lt_trans zero_lt_one hp) hp1
      have h1 := ENNReal.rpow_le_rpow (LE.le.trans (show ENNReal.ofReal ((1 - θ) * m) ≤  ∫⁻ (ω : Ω), {ω | ENNReal.ofReal _ < Z ω}.indicator Z ω ∂P  by
          have h :=  LE.le.trans hmZ (show ∫⁻ ω, Z ω ∂P ≤  ENNReal.ofReal (θ * m)  + ∫⁻ ω, {ω |  ENNReal.ofReal (θ * m)  < Z ω}.indicator Z ω ∂P from (lintegral_mono (show ∀ (ω : Ω), Z ω ≤  ENNReal.ofReal (θ * m)  + {ω |  ENNReal.ofReal (θ * m)  < Z ω}.indicator Z ω by
              intro ω
              by_cases h :  ENNReal.ofReal (θ * m)  < Z ω
              · simp [h]
              simp_all)).trans_eq (by simp)) 
          rw [show ENNReal.ofReal m =
              ENNReal.ofReal _ + ENNReal.ofReal _ by
              rw [← ENNReal.ofReal_add (mul_nonneg hθ0 hm.le) (mul_nonneg (sub_nonneg.2 hθ1.le) hm.le)]
              ring_nf] at h
          grind [ENNReal.add_le_add_iff_left, ENNReal.ofReal_ne_top]) (LE.le.trans (paleyZygmund_holder hZ ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl) _) (mul_le_mul' (ENNReal.rpow_le_rpow hKZ (le_of_lt (div_pos (Mathlib.Meta.Positivity.pos_of_isNat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one) (Eq.refl _)) (lt_trans (Mathlib.Meta.Positivity.pos_of_isNat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one) (Eq.refl _)) hp)))) (le_refl (P {ω | ENNReal.ofReal (θ * m) < Z ω} ^ (1 / (p / (p - 1)))))))) hq.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show 1 / p * (p / (p - 1)) = 1 / (p - 1) by field_simp, show 1 / (p / (p - 1)) * (p / (p - 1)) = 1 by field_simp,
        ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hK.le (one_div_nonneg.2 hp1.le),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (sub_nonneg.2 hθ1.le) hm.le) hq.le] at h1
      assumption)

end DOZZ.Proofs
