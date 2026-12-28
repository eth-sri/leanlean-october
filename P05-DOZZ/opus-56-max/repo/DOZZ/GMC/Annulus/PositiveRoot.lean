module

public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.Construction.RootedContinuousCutoff
import DOZZ.GMC.Construction.GMCVertexTiltInputs
import DOZZ.GMC.Construction.RootedPairLawBridge
import Mathlib.MeasureTheory.Measure.Prod
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Moments.InversionMixedCovariance
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

/-- The Wick density without the deterministic equator reference density. -/
def gmcCircleWickDensity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (γ r : ℝ) (ω : Ω) (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {R : ℝ} {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (γ : ℝ) {O : Set ℂ} (hR : 0 ≤ R)
  (r p : ℝ) (hr : 0 ≤ r) (hO : MeasurableSet O) (hp : 1 < p) (x : ℂ) (hx : ‖x‖ ≤ R) (ω : Ω)

include hXc

/-- The Wick density is jointly measurable in the sample and spatial coordinate. -/
theorem measurable_gmcCircleWickDensity [SFinite P] :
    Measurable  fun q : Ω × ℂ => gmcCircleWickDensity P Xc γ r q.1 q.2  := by
  have hV : Measurable  fun x  => ∫ ω', Xc ω' x r ^ 2 ∂P  := (((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.mul (hXc.1 r)).sub (measurable_const.mul (hV.comp measurable_snd))))

/-- The actual cutoff measure `DOZZ.regularizedGMC` is the reference measure weighted by the Wick
density. -/
theorem regularizedGMC_eq_reference_withDensity_PositiveRoot [SFinite P] :
    regularizedGMC P Xc γ r ω =
      gmcReferenceMeasure.withDensity (gmcCircleWickDensity P Xc γ r ω) := by
  have hW : Measurable (gmcCircleWickDensity P Xc γ r ω) :=
    (measurable_gmcCircleWickDensity hXc ..).comp (f := fun x : ℂ => (ω, x))
      (measurable_const.prodMk measurable_id)
  have hρ : Measurable  fun x  => ENNReal.ofReal (normPlus x ^ (-4 : ℝ))  := by
    fun_prop [normPlus]
  rw [gmcReferenceMeasure, ← withDensity_mul volume hρ hW, regularizedGMC]
  congr 1
  funext x
  change ENNReal.ofReal (Real.exp (_ - _ / 2 * _) *
      _ ^ (-4 : ℝ)) = ENNReal.ofReal _ *
        _
  rw [gmcCircleWickDensity, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ring

include hO

/-- Cutoff mass on a Borel set is the actual reference integral of its Wick density. -/
theorem regularizedGMC_mass_eq_wick_lintegral [SFinite P] :
    regularizedGMC P Xc γ r ω O = ∫⁻ x in O, gmcCircleWickDensity P Xc γ r ω x ∂gmcReferenceMeasure := by
  grind [regularizedGMC_eq_reference_withDensity_PositiveRoot, withDensity_apply]

include hX hp in
/-- The exact finite-cutoff root-positive identity, for every real order above one. The
inserted mass on the right is still at that same cutoff and source probability space. -/
theorem regularizedGMC_positive_moment_root_identity :
    (∫⁻ ω, (regularizedGMC P Xc γ r ω O) ^ p ∂P) =
      ∫⁻ u in O, ∫⁻ ω,
        (((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r)
            (fun ω' => γ * Xc ω' u r))))) O) ^ (p - 1) ∂P ∂gmcReferenceMeasure := by
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  let W := gmcCircleWickDensity P Xc γ r
  let T (ω : Ω) := regularizedGMC P Xc γ r ω O
  have hpoint ω :  T ω  ^ p =
      ∫⁻ u in O, W ω u *  T ω  ^ (p - 1) ∂gmcReferenceMeasure := by
    have hW : Measurable (W ω) :=
      (measurable_gmcCircleWickDensity (P := P) (X := X) (Xc := Xc) hXc ..).comp (f := fun x : ℂ => (ω, x))
        (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const'' _ hW.aemeasurable, ← regularizedGMC_mass_eq_wick_lintegral (P := P) (X := X) (Xc := Xc) (O := O) hXc γ r hO ω]
    change _ = T ω * _
    calc
      _ =  T ω  ^ (1 + (p - 1)) := by simp
      _ = _ := (ENNReal.rpow_add_of_nonneg 1 (p - 1) (by norm_num) (by linarith)).trans (by simp)
  exact ((lintegral_congr hpoint).trans (lintegral_lintegral_swap ((measurable_gmcCircleWickDensity (P := P) (X := X) (Xc := Xc) hXc γ r).mul
                                                               (ENNReal.continuous_rpow_const.measurable.comp (((Measure.measurable_coe hO).comp (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ r hX hXc)).comp measurable_fst))).aemeasurable)).trans (by
          apply lintegral_congr
          intro u
          have hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => (fun x μ => μ O ^ (p - 1)) q.1 q.2) := (ENNReal.continuous_rpow_const.measurable.comp ((Measure.measurable_coe hO).comp measurable_snd))
          classical
          let L (ω : Ω) := γ * Xc ω u r
          let V (x : ℂ) := ∫ ω', Xc ω' x r ^ 2 ∂P
          let wick : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
            (Real.exp (γ * Xc ω u r - γ ^ 2 / 2 * V u))
          let field : Ω → TestFn → ℝ := fun ω => X ω
          let covCircle (x : ℂ) := gaussianCovariance P (fun ω' => Xc ω' x r) L
          have hL : IsGaussianL2Limit P X L := by
            simpa using (circleAverage_sum_isGaussianL2Limit (P := P) (X := X) (Xc := Xc) (fun _ : Fin 1 => γ) (fun _ => u) r hX hXc)
          have hcovCont : Continuous covCircle := continuous_gaussianCovariance_circle_of_IsGaussianL2Limit (P := P) (X := X) (Xc := Xc) (L := L) hX r hXc hL
          have hVariance : gaussianVariance P L = γ ^ 2 * V u := by
            rw [gaussianVariance, gaussianCovariance]
            calc
              (∫ ω, (γ * Xc ω u r) * (γ * Xc ω u r) ∂P) =
                  ∫ ω, γ ^ 2 * Xc ω u r ^ 2 ∂P := by
                    ring_nf
              _ = γ ^ 2 * V u := (integral_const_mul _ _).trans rfl
          obtain ⟨Z, hZcoord, hZae, hZmeas⟩ :=
            exists_measurable_continuousCircleProfile (P := P) (X := X) (Xc := Xc) hX r hXc
          let Hroot  := ((fun x μ => μ O ^ (p - 1)) : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
          have hTransport := equatorGFF_tilted_test_continuousCircle_cutoff_lintegral (P := P) (X := X) (Xc := Xc) (r := r) (L := L) (Z := Z) (H := Hroot) hX hXc γ 1 hZmeas hZae hL hcovCont hH
          have hTiltMeasureEq : P.withDensity (fun ω => ENNReal.ofReal (Real.exp
              (1 * L ω - 1 ^ 2 / 2 * gaussianVariance P L))) = P.withDensity wick := by
            grind
          have htrans :
              (∫⁻ ω, ((fun x μ => μ O ^ (p - 1)) : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞) (field ω)
                (continuousCircleCutoffMeasure V γ (Z ω)) ∂P.withDensity
                  fun ω => ENNReal.ofReal (Real.exp
                   (1 * L ω - 1 ^ 2 / 2 * gaussianVariance P L))) =
              ∫⁻ ω, Hroot
                (fun f => X ω f + 1 * gaussianCovariance P (fun ω' => X ω' f) L)
                (continuousCircleCutoffMeasure V γ
                (continuousCircleProfileShift Z covCircle hcovCont 1 ω)) ∂P := by
            assumption
          have hwickMeas : Measurable wick := by
            dsimp [wick]
            have hxcu : Measurable (fun ω : Ω => Xc ω u r) :=
              (hXc.1 r).comp (Measurable.prodMk measurable_id measurable_const)
            fun_prop
          have hHrawMeas : Measurable (fun ω => ((fun x μ => μ O ^ (p - 1)) : _) (field ω) (regularizedGMC P Xc γ r ω)) :=
            hH.comp (Measurable.prodMk (by
              rw [measurable_pi_iff]
              exact fun f => (hX.2 f).1) (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ r hX hXc))
          exact (Eq.trans (by
             symm
             rw [lintegral_withDensity_eq_lintegral_mul P hwickMeas hHrawMeas]
             rfl) (show (∫⁻ ω, ((fun x μ => μ O ^ (p - 1)) : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞) (X ω)
           (continuousCircleCutoffMeasure V γ (Z ω)) ∂P.withDensity wick) =
         ∫⁻ ω, ((fun x μ => μ O ^ (p - 1)) : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞) (X ω) _ ∂P.withDensity wick by
         apply lintegral_congr_ae
         filter_upwards [((withDensity_absolutelyContinuous P wick).ae_le (continuousCircleCutoffMeasure_ae_eq_regularizedGMC (P := P) (X := X) (Xc := Xc) (r := r) (Z := Z) hX hXc γ hZmeas hZae))] with ω hω
         grind).symm).trans ((Eq.trans (by grind) htrans).trans (by
         apply lintegral_congr_ae
         filter_upwards [(continuousCircleCutoffMeasure_shift_ae_eq_regularizedGMC_withDensity (P := P) (X := X) (Xc := Xc) (r := r) (Z := Z) (v := covCircle) hX hXc γ 1 hZmeas hZae hcovCont)] with ω hω
         grind)))

omit hXc

/-- The equator reference measure is ordinary planar volume on every Borel unit subchart. -/
theorem gmcReferenceMeasure_restrict_unit_chart (hunit : ∀ x ∈ O, ‖x‖ ≤ 1) :
    gmcReferenceMeasure.restrict O = volume.restrict O := by
  rw [gmcReferenceMeasure, restrict_withDensity hO]
  have he : (fun x : ℂ => ENNReal.ofReal (normPlus x ^ (-4 : ℝ))) =ᵐ[volume.restrict O]
      fun _ => (1 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem hO] with x hx
    have hn : normPlus x = 1 := max_eq_left (hunit x hx)
    simp_all
  rw [withDensity_congr_ae he]
  simp

omit hO

/-- The source's uniform bounded covariance remainder on a compact spatial chart. -/
def gmcCircleChartRemainder (R : ℝ) : ℝ := Real.log 3 + 2 * Real.log (1 + R)

include hR

/-- The remainder is nonnegative on the actual radius domain. -/
theorem gmcCircleChartRemainder_nonneg :
    0 ≤ gmcCircleChartRemainder R := add_nonneg (by positivity)
                                 (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))

include hXc hX hr hx

/-- The tilted cutoff covariance is bounded by the actual clipped singular kernel plus a
constant uniform in the cutoff. This includes same-center values at the clipped scale. -/
theorem gmcCircle_tilt_covariance_upper {u : ℂ} (hu : ‖u‖ ≤ R) :
    γ * gaussianCovariance P (fun ω => Xc ω x r) (fun ω => γ * Xc ω u r) ≤
      γ ^ 2 * (Real.log (1 / max ‖x - u‖ (Real.exp (-r))) + gmcCircleChartRemainder R) := by
  rw [show ∀ (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (x u : ℂ), γ * gaussianCovariance P (fun ω => Xc ω x r) (fun ω => γ * Xc ω u r) = γ ^ 2 * gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω u r) by
      grind [gaussianCovariance, integral_const_mul], isCircleAverage_covariance hX x hXc ..]
  have h := abs_circleKernel_sub_log_le R hR x u hx hu r r hr hr
  grind [circleKernel, gmcCircleChartRemainder, mul_le_mul_of_nonneg_left, sq_nonneg]

omit hx in
include hO hp in
/-- Rooting and the deterministic clipped-kernel bound give the actual cutoff induction
inequality, with order `p-1` on the right. It is valid even before either side is finite. -/
theorem regularizedGMC_positive_moment_le_clipped (hchart : ∀ x ∈ O, ‖x‖ ≤ R) :
     ∫⁻ ω,  regularizedGMC P Xc γ r ω O  ^ p ∂P  ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * (p - 1))) *
        ∫⁻ u in O, ∫⁻ ω,
          (∫⁻ x in O, ENNReal.ofReal ( max ‖x - u‖ (Real.exp (-r))  ^ (-γ ^ 2))
            ∂regularizedGMC P Xc γ r ω) ^ (p - 1) ∂P ∂gmcReferenceMeasure := by
  rw [regularizedGMC_positive_moment_root_identity hX hXc γ r p hO hp]
  have hq : 0 ≤ p - 1 := by linarith
  calc
    _ ≤ ∫⁻ u in O, ∫⁻ ω,
        ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * (p - 1))) *
          (∫⁻ x in O, ENNReal.ofReal ( max ‖x - u‖ (Real.exp (-r))  ^ (-γ ^ 2))
            ∂regularizedGMC P Xc γ r ω) ^ (p - 1) ∂P ∂gmcReferenceMeasure := by
      apply setLIntegral_mono' hO
      intro u hu
      apply lintegral_mono
      intro ω
      have h := ENNReal.rpow_le_rpow
        (show (((regularizedGMC P Xc γ r ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) (fun ω' => γ * Xc ω' u r)))) O) ≤ ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R)) * ∫⁻ x in O, ENNReal.ofReal ((max ‖x - u‖ (Real.exp (-r))) ^ (-γ ^ 2)) ∂regularizedGMC .. by
          rw [withDensity_apply _ hO]
          exact LE.le.trans_eq (by
                  apply setLIntegral_mono' hO
                  intro x hx
                  have h : ENNReal.ofReal _ ≤ ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R) * (max ‖x - u‖ (Real.exp (-r))) ^ (-γ ^ 2)) := (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
                        (gmcCircle_tilt_covariance_upper hX hXc γ hR r hr x (hchart x hx) (hchart u hu)))).trans_eq
                          (congrArg ENNReal.ofReal (by
                          rw [Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv, ← Real.exp_add]
                          ring_nf))
                  grind [ENNReal.ofReal_mul, Real.exp_nonneg]) (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)) hq
      simp_all [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    _ = _ := by
      grind [lintegral_const_mul', ENNReal.ofReal_ne_top]

/-- A bounded cutoff range therefore has one uniform variance bound on the entire chart. -/
theorem gmcCircle_variance_le_coarse_chart {T : ℝ} (hrT : r ≤ T) :
    gaussianVariance P (fun ω => Xc ω x r) ≤ T + gmcCircleChartRemainder R :=
  (show gaussianVariance P _ ≤ r + gmcCircleChartRemainder R by
      simpa only [one_mul, one_pow, sub_self, norm_zero,
        max_eq_right (Real.exp_nonneg _), one_div, Real.log_inv, Real.log_exp,
        neg_neg, gaussianVariance] using  gmcCircle_tilt_covariance_upper hX hXc 1 hR r hr x hx hx).trans
    (by linarith)

omit hR hr hx

/-- Every real power of an actual circle Wick density has the exact Gaussian expectation.
This includes inverse powers, since a finite-cutoff exponential is strictly positive. -/
theorem gmcCircleWickDensity_moment :
     ∫⁻ ω,  gmcCircleWickDensity P Xc γ r ω x  ^ p ∂P  =
      ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 *
        gaussianVariance P  fun ω => Xc ω x r )) := by
  obtain ⟨hLaw, hv⟩ := circleAverage_gaussian_law_and_variance_nonneg r x hX hXc
  let V := gaussianVariance P fun ω => Xc ω x r
  have hmgf := gaussian_exponential_moment_of_hasLaw (t := p * γ) hLaw
  rw [Real.coe_toNNReal _ hv] at hmgf
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp ((γ * Xc ω x r - γ ^ 2 / 2 * V) * p)) ∂P := by
      apply lintegral_congr
      grind [gmcCircleWickDensity, gaussianVariance, gaussianCovariance, ENNReal.ofReal_rpow_of_pos, Real.exp_pos, Real.exp_mul]
    _ = ENNReal.ofReal (Real.exp (-γ ^ 2 / 2 * V * p) *
        ∫ ω, Real.exp ((p * γ) * Xc ω x r) ∂P) := (ofReal_integral_eq_lintegral_ofReal (by
      convert (show Integrable (fun ω => Real.exp ((p * γ) * Xc ω x r)) P by
          have hm : Integrable (fun t  => Real.exp ((p * γ) * t))
              (P.map fun ω => Xc ω x r) := by
            rw [hLaw.map_eq]
            exact integrable_exp_mul_gaussianReal _
          exact (integrable_map_measure hm.aestronglyMeasurable hLaw.aemeasurable).mp hm).const_mul (Real.exp (-γ ^ 2 / 2 * V * p)) using 1
      funext ω
      rw [← Real.exp_add]
      ring_nf) (ae_of_all P fun _ => Real.exp_nonneg _)).symm.trans (by
          congr 1
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact ae_of_all P fun ω => by
           change Real.exp _ =
             _ * _
           rw [← Real.exp_add]
           ring_nf)
    _ = _ := by
      rw [hmgf, ← Real.exp_add]
      grind

end DOZZ.Proofs
