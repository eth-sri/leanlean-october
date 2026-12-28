module

public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.GMC.Construction.RootedAllRootFinite
import DOZZ.GMC.Construction.GMCIntensityAdapter
public import DOZZ.ShiftEquations.Mobius.RepinGMC
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.SharpMoments.ReverseJensen
import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.ShiftEquations.Gluing.CoefficientAlgebra
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.Probability.BrownianMotion.Basic
import DOZZ.Brownian.ReflectionRLimit
import DOZZ.Brownian.Williams.Disintegration
import DOZZ.Brownian.Coupling.RadialTiltDensity
import DOZZ.Brownian.ConditionedFDDUniqueness
import DOZZ.Brownian.ConditionedKernelShiftedRatio
import DOZZ.Brownian.Lateral.LawUniqueness
import DOZZ.Statements.GFFStructure.DiskGreenKernel
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import DOZZ.Brownian.Williams.MaximumGeometry
import DOZZ.Brownian.ReflectionExponentBounds
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.GMC.GmcRootedMeasure
import DOZZ.Hypergeom.ODE.ConnectionEulerTransform
import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
import DOZZ.Hypergeom.ODE.PathLift
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
public import DOZZ.Brownian.Reflection.PositiveFinite
import Mathlib.Analysis.MeanInequalitiesPow

public section

open MeasureTheory Filter ProbabilityTheory Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} {x : ℝ} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ} {a : ℂ} {p : ℝ}
  {P : Measure Ω} (hH : IsGaussHypergeometricFamily H) {γ u : ℝ} (b : ℂ) {v : ℝ}
  {M : Ω → Measure ℂ} {X : Ω → Distr} {z : ℂ} (ha : a ≠ 0) {q : ℝ} (c : ℝ) (hp : 0 < p)
  (hv : 0 < v) {y : ℂ}

/-- A positive finite factor commutes with every real power. -/
theorem inversionMoment_mul_rpow {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) {t : ℝ≥0∞} : (c * t) ^ q = c ^ q * t ^ q := by
  by_cases ht : t = 0
  · subst ht
    rcases lt_trichotomy q 0 with hq | hq | hq
    · simp_all
    · subst hq; simp
    simp_all
  · exact ENNReal.mul_rpow_of_ne_zero hc0 ht q

include ha

/-- The background ratio through the affine map is the exponential of the defect. -/
theorem repinWeight_affine :
    repinWeight a b (a * y + b) = Real.exp (4 * affineDefect a b y) := by
  have hy := normPlus_pos y
  have hψ := normPlus_pos (a * y + b)
  unfold repinWeight affineDefect
  rw [affineInv_affine b ha y,
    show 4 * (Real.log _ - Real.log _ - Real.log _ / 2) =
      Real.log (normPlus (a * y + b) ^ (4 : ℕ) / (normPlus y ^ (4 : ℕ) * ‖a‖ ^ (2 : ℕ))) by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      ring,
    Real.exp_log (by positivity), Real.rpow_neg hy.le, Real.rpow_neg hψ.le]
  norm_cast
  field_simp

/-- **The Coulomb weight through an affine map**, away from the roots. -/
theorem coulombWeight_affine {N : ℕ} (α : Fin N → ℝ) {z : Fin N → ℂ} (hyz : ∀ k, y ≠ z k) :
    coulombWeight γ α (fun k => a * z k + b) 0 (a * y + b) =
      ENNReal.ofReal (Real.exp (γ * (∑ k, α k) * (affineDefect a b y - Real.log ‖a‖ / 2))) *
        coulombWeight γ α z 0 y := by
  have hy := normPlus_pos y
  have hψ := normPlus_pos (a * y + b)
  set t : ℝ := normPlus (a * y + b) / (‖a‖ * normPlus y) with htdef
  have ht : 0 < t := by positivity
  unfold coulombWeight
  simp only [ENNReal.rpow_eq_pow, mul_zero, ENNReal.rpow_zero, mul_one]
  simp_rw [(fun k => by
have hk  := norm_pos_iff.mpr (sub_ne_zero.mpr (hyz k))
rw [show a * y + b - (a * z k + b) = a * (y - z k) by ring, norm_mul, htdef]
field_simp : ∀ k, normPlus (a * y + b) / ‖a * y + b - (a * z k + b)‖ =
      t * (normPlus y / ‖y - z k‖)), ENNReal.ofReal_mul ht.le]
  rw [Finset.prod_congr rfl fun k _ => ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top _, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_congr rfl fun k _ => ENNReal.ofReal_rpow_of_pos ht,
    ← ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.rpow_pos_of_pos ht _).le,
    ← Real.rpow_sum_of_pos ht, ← Finset.mul_sum, Real.rpow_def_of_pos ht, show Real.log t = affineDefect a b y - Real.log ‖a‖ / 2 by
      unfold affineDefect
      rw [htdef, Real.log_div hψ.ne' (by positivity), Real.log_mul (by positivity) hy.ne']
      ring]
  ring_nf

theorem affine_affineInv (x : ℂ) : a * affineInv a b x + b = x := by
  unfold affineInv
  grind

omit ha

/-- Gaussian `L²` limits of test evaluations are closed under scaling. -/
theorem IsGaussianL2Limit.const_mul {L : Ω → ℝ} (hL : IsGaussianL2Limit P X L) :
    IsGaussianL2Limit P X  fun ω => c * L ω  := by
  obtain ⟨hLm, f, hf⟩ := hL
  refine ⟨hLm.const_mul c, fun n => c • f n, ?_⟩
  have h n : (fun ω => c * L ω - X ω (c • f n)) = fun ω => c • (L ω - X ω (f n)) := by
      grind [map_smul, smul_eq_mul]
  simp_rw [h]
  have heq n : eLpNorm (fun ω => c • (_ - X ω _)) 2 P =
‖c‖ₑ * eLpNorm (fun ω => L ω - X ω (f n)) 2 P := eLpNorm_const_smul c _ ..
  simp_rw [heq]
  simpa using ENNReal.Tendsto.const_mul hf (Or.inr enorm_ne_top)

/-- Williams: the post-maximum path of a Brownian path law has the negative conditioned law. -/
theorem map_brownianPostMaximumPath_eq {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) {ν : ℝ} (hν : 0 < ν) {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) :
    P.map (brownianPostMaximumPath ν) = Q := by
  have _ := isProbabilityMeasure_brownianWilliamsPrefixLaw ν hν hB
  have _ := hQ.2.1
  obtain ⟨hM, hPre, hPost, -⟩ :=
    (show (AEMeasurable (driftedBrownianMaximum ν) P) ∧ (AEMeasurable (brownianPreMaximumSegment ν) P) ∧ (AEMeasurable (brownianPostMaximumPath ν) P) ∧ (∀ m : ℝ, 0 < m → AEMeasurable (positiveDriftFirstHitSegment ν m) P) ∧ ∀ (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞), Measurable F → Measurable G → (AEMeasurable (fun m  => ∫⁻ u, F (m, u) ∂P.map (positiveDriftFirstHitSegment ν m)) .. ∧ ∫⁻ p, F (driftedBrownianMaximum .., brownianPreMaximumSegment ..) * G (brownianPostMaximumPath ..) ∂P = ∫⁻ m, (∫⁻ u, F (m, u) ∂P.map (positiveDriftFirstHitSegment ν m)) * (∫⁻ q, G q ∂Q) ∂brownianMaximumReferenceLaw ν) by
      refine ⟨aemeasurable_driftedBrownianMaximum hν hB,
        aemeasurable_brownianPreMaximumSegment hν hB,
        aemeasurable_brownianPostMaximumPath hν hB,
        fun m _ => (measurable_positiveDriftFirstHitSegment ..).aemeasurable,?_⟩
      intro F G hF hG
      exact ⟨by
          let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
          exact (measurable_positiveFirstHit_kernel ν P hF).aemeasurable,
        by
          let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
          let _ := hQ.2.1
          calc
            _ = ∫⁻ z, F z.1*G z.2 ∂P.map  fun p => ((driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p),
                brownianPostMaximumPath ν p)  := (lintegral_map' (by fun_prop) ((aemeasurable_mark ν hν hB).prodMk (aemeasurable_brownianPostMaximumPath hν hB))).symm
            _ = _ := Eq.trans (by rw [brownianPath_williams_joint_map ν hν hB hQ]) ((lintegral_prod_mul hF.aemeasurable hG.aemeasurable).trans (by
             rw [lintegral_brownianWilliamsPrefixLaw ν hF hB]
             have he m :  ∫⁻ u, F _ ∂P.map _  =
                 ∫⁻ p, F (m,_) ∂P :=
               lintegral_map (by fun_prop)
                 (measurable_positiveDriftFirstHitSegment ν m)
             simp_rw [← he]
             rw [lintegral_mul_const _ (measurable_positiveFirstHit_kernel ν P hF)]))⟩)
  have hj := congrArg (fun μ => μ.map Prod.snd)
    (brownianPath_williams_joint_map ν hν hB hQ)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
    (by fun_prop), Measure.map_snd_prod, measure_univ, one_smul] at hj
  assumption

/-- **The reflection witness** (Williams form). A source lateral projection with its lateral law
carries reflection data for every charge below `Q`, all with the same lateral measure. -/
theorem exists_reflectionData_family {Z : Ω → Measure ℝ} (hSLP : IsSourceLateralProjection P X γ M Z) (hZ : IsLateralGMCOf P γ Z) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∀ α , α < Q γ → IsReflectionData P γ α (B α) Z := by
  obtain ⟨-, -, A, -, hAm, -, hBp, hBn, hInd, -, hAL, hZeq⟩ := hSLP
  have hWp : AEMeasurable (fun ω => radialPositiveHalf _) P :=
    continuous_radialPositiveHalf.measurable.comp_aemeasurable hAm
  have hWn : AEMeasurable (fun ω => radialNegativeHalf _) P :=
    continuous_radialNegativeHalf.measurable.comp_aemeasurable hAm
  have hLp := radialPositiveHalf_map_isBrownian hAm hBp
  have key ν : ∃ g , Measurable g ∧
      (0 < ν → IsNegativeConditionedBrownianLaw ν
        ((P.map fun ω => radialPositiveHalf (A ω)).map g)) := by
    by_cases hν : 0 < ν
    · obtain ⟨Qν, hQν, -⟩ := (show ∃! P , IsNegativeConditionedBrownianLaw ν P by
          have hex : ∃ P , _ := (⟨negativeRogersPitmanWienerMeasure ν, negativeRogersPitmanWienerMeasure_isConditioned ν hν.le⟩)
          obtain ⟨P, hP⟩ := hex
          refine ⟨P, hP, ?_⟩
          intro Q hQ
          exact (isNegativeConditionedBrownianLaw_eq ν hP hQ).symm)
      have hae := aemeasurable_brownianPostMaximumPath hν hLp
      refine ⟨hae.mk _, hae.measurable_mk, fun _ => ?_⟩
      rw [Measure.map_congr hae.ae_eq_mk.symm,
        map_brownianPostMaximumPath_eq hLp hν hQν]
      assumption
    · exact ⟨id, measurable_id, fun h => absurd h hν⟩
  choose g hgm hg using key
  refine ⟨fun α ω => (g (Q γ - α) (radialPositiveHalf (A ω)),
    g (Q γ - α) (radialNegativeHalf (A ω))), fun α hα => ?_⟩
  refine ⟨⟨⟨by fun_prop, ?_⟩, ⟨by fun_prop, ?_⟩, (radialHalves_indepFun hInd).comp (hgm _) (hgm _)⟩,
    hZ, (hAL.comp (((hgm _).comp continuous_radialPositiveHalf.measurable).prodMk
                     ((hgm _).comp continuous_radialNegativeHalf.measurable)) measurable_id).congr (ae_of_all _ fun _ => rfl)
    (hZeq.mono fun _ h => h.symm)⟩
  · change IsNegativeConditionedBrownianLaw _
      (P.map (_ ∘ fun ω => radialPositiveHalf _))
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hWp]
    grind
  · change IsNegativeConditionedBrownianLaw _
      (P.map (_ ∘ fun ω => radialNegativeHalf _))
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hWn, brownianPath_measure_unique (radialNegativeHalf_map_isBrownian hAm hBn) hLp]
    grind

/-- The product of a complex number and its conjugate is the cast of its squared norm. -/
theorem diagUnique_mul_star_eq_norm_sq :
    z * star z = (‖z‖ ^ 2 : ℝ) := by
  simp [Complex.mul_conj']

/-- A Hermitian tensor with real diagonal coefficients and zero off-diagonal coefficients is the
cast of the real combination of the squared norms of the two holomorphic factors. -/
theorem diagUnique_tensor_eq_ofReal (f g : ℂ → ℂ) (A D : ℝ) :
    hermitianQuadraticTensor f g A 0 0 D z =
      (A * ‖f z‖ ^ 2 + D * ‖g z‖ ^ 2 : ℝ) := by
  simp only [hermitianQuadraticTensor, zero_mul, add_zero]
  calc
    _
        = A * (f z * star (f z)) + D * (g z * star (g z)) := by ring
    _ = _ := by
      rw [diagUnique_mul_star_eq_norm_sq, diagUnique_mul_star_eq_norm_sq]
      simp

include hH

/-- **Uniqueness of diagonal Gauss representations.** If a real function on the cut plane has two
representations `A |F₋|² + D |F₊|²` in the Gauss basis at zero with `c ∉ ℤ`, the coefficients
agree. -/
theorem diagonal_gauss_coefficients_unique {a b : ℝ} (hc : ∀ n : ℤ, (c : ℂ) ≠ n) {T : ℂ → ℝ} {A₁ D₁ A₂ D₂ : ℝ} (h₁ : ∀ z ∈ gaussCutPlane, T z =
      A₁ * ‖gaussFMinus H a b c z‖ ^ 2 + D₁ * ‖gaussFPlus H a b c z‖ ^ 2) (h₂ : ∀ z ∈ gaussCutPlane, T z =
      A₂ * ‖gaussFMinus H a b c z‖ ^ 2 + D₂ * ‖gaussFPlus H a b c z‖ ^ 2) :
    A₁ = A₂ ∧ D₁ = D₂ := by
  have hcoeff := hermitianTensor_coefficients_eq_of_eqOn gaussCutPlane_isOpen ((gaussFMinus_differentiableOn_cutPlane hH a b c hc).analyticOnNhd
                                                                                 gaussCutPlane_isOpen) ((gaussFPlus_differentiableOn_cutPlane hH a b c hc).analyticOnNhd
                                                                                    gaussCutPlane_isOpen) (by norm_num [gaussCutPlane]) A₁ 0 0 D₁ A₂ 0 0 D₂ (show gaussFMinus .. * deriv .. - deriv .. * gaussFPlus H a b c (1 / 2) ≠ 0 by
      rw [gaussFPlus_wronskian_identity hH a b c hc _ (by norm_num [gaussCutPlane])]
      have h1c : (1 : ℂ) - c ≠ 0 := by
        intro he
        apply hc 1
        grind
      have hmid1 : (1 : ℂ) - 1 / 2 ≠ 0 := by norm_num
      simp_all) (by
      grind [diagUnique_tensor_eq_ofReal])
  simp_all

/-- **The second diagonal coefficient is fixed by the classification.** -/
theorem second_coefficient_of_classification {μ χ α₁ α₂ α₃ K : ℝ} (hc : ∀ n : ℤ, (gaussParameterC γ χ α₁ : ℂ) ≠ n) (h22 : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - χ) α₂ α₃ *
        (‖gaussFMinus H (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
            (gaussParameterC γ χ α₁) z‖ ^ 2 +
          gaussCoefficientRatio (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
              (gaussParameterC γ χ α₁) *
            ‖gaussFPlus H (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
              (gaussParameterC γ χ α₁) z‖ ^ 2)) (hform : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - χ) α₂ α₃ *
          ‖gaussFMinus H (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
            (gaussParameterC γ χ α₁) z‖ ^ 2 +
        K * ‖gaussFPlus H (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
            (gaussParameterC γ χ α₁) z‖ ^ 2) :
    K = gaussCoefficientRatio (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
        (gaussParameterC γ χ α₁) * structureConstant P M γ μ (α₁ - χ) α₂ α₃ := by
  have h := diagonal_gauss_coefficients_unique (A₂ := structureConstant P M γ μ (α₁ - χ) α₂ α₃) (D₁ := K) (D₂ := structureConstant P M γ μ (α₁ - χ) α₂ α₃ *
      gaussCoefficientRatio (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
        (gaussParameterC γ χ α₁)) hH _ hc hform fun z hz => by grind
  grind

omit hH

include hp in
/-- A positive moment bounds a small power with an error proportional to its order. -/
theorem lastone_rpow_le_one_add (hx : 0 ≤ x) (hpu : p ≤ u) :
    x ^ p ≤ 1 +  p / u  * x ^ u := by
  have hu  := hp.trans_le hpu
  have h := rpow_one_add_le_one_add_mul_self
    (s := x ^ u - 1) (p := p / u) (by linarith [Real.rpow_nonneg hx u])
    (by positivity) ((div_le_one hu).mpr hpu)
  rw [add_sub_cancel, ← Real.rpow_mul hx, mul_div_cancel₀ _ hu.ne'] at h
  have hpu0  := (div_pos hp hu).le
  linarith

include hv in
/-- An inverse moment bounds the deficit of a small positive power. -/
theorem lastone_one_le_rpow_add (hx : 0 < x) (hp : 0 ≤ p) :
    1 ≤ x ^ p +  p / v  * x ^ (-v) := by
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-v))
  rw [Real.log_rpow hx] at hlog
  have hexp := Real.add_one_le_exp (Real.log x * p)
  rw [← Real.rpow_def_of_pos hx] at hexp
  have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hp hv.le)
  rw [show  p / v  * (-v * Real.log x) = -(Real.log x * p) by field_simp] at hmul
  have hcoef  := div_nonneg hp hv.le
  linarith

include hp in
/-- Positive and inverse moments of fixed order dominate the complementary-mass error
with a coefficient proportional to the vanishing exponent. -/
theorem lastone_rpow_add_increment_le_moments {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    (a + b) ^ p - a ^ p ≤  p / q  * (1 + 2 * b ^ (2 * q) + a ^ (-2 * q)) := (show (a + b) ^ p - a ^ p ≤  p / q  * b ^ q * a ^ (p - q) by
      have hq  := hp.trans_le hpq
      have hpow  := Eq.trans_le (by rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hq.ne']) (Real.rpow_le_rpow (by positivity)
                                                               (Real.rpow_add_le_add_rpow ha.le hb hq.le hq1) (div_pos hp hq).le)
      have hinc := real_rpow_add_increment_le_subunit (Real.rpow_pos_of_pos ha q) (Real.rpow_nonneg hb q) (div_pos hp hq) ((div_le_one hq).mpr hpq)
      rw [show (a ^ q) ^ (p / q - 1) = a ^ (p - q) by
          rw [← Real.rpow_mul ha.le]
          field_simp, ← Real.rpow_mul ha.le, mul_div_cancel₀ _ hq.ne'] at hinc
      linarith).trans
                                                                        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (by
                                                                                have hmul := mul_le_mul_of_nonneg_left (by
                                                                                    by_cases ha1 : 1 ≤ a
                                                                                    · exact (Real.rpow_le_one_of_one_le_of_nonpos ha1 (sub_nonpos.mpr hpq)).trans
                                                                                        (le_add_of_nonneg_right (Real.rpow_nonneg ha.le (-q)))
                                                                                    · exact (Real.rpow_le_rpow_of_exponent_ge ha (le_of_not_ge ha1)
                                                                                        (by linarith : -q ≤ p - q)).trans
                                                                                        (le_add_of_nonneg_left (by norm_num))) (Real.rpow_nonneg hb q)
                                                                                have hs1 := sq_nonneg (b ^ q - 1)
                                                                                rw [← show (b ^ q) ^ (2 : ℕ) = b ^ (2 * q) by
                                                                                    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
                                                                                    ring_nf, ← show (a ^ (-q)) ^ (2 : ℕ) = a ^ (-2 * q) by
                                                                                    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
                                                                                    ring_nf]
                                                                                nlinarith) (div_pos hp (hp.trans_le hpq)).le)

include hv

/-- Uniform positive and inverse moments force every varying small positive moment to tend
to one. No convergence of the underlying random variables is required. -/
theorem lastone_smallPower_moment_tendsto_one {ι : Type*} [IsProbabilityMeasure P] {f : ι → Ω → ℝ≥0∞} {l : Filter ι} {e : ι → ℝ} (hu : 0 < u) {Cu Cv : ℝ≥0∞} (hCu : Cu < ⊤) (hCv : Cv < ⊤) (he : Tendsto e l (𝓝 0)) (hepos : ∀ᶠ i in l, 0 < e i) (hf : ∀ᶠ i in l, AEMeasurable (f i) P) (hfin : ∀ᶠ i in l, ∀ᵐ ω ∂P, 0 < f i ω ∧ f i ω < ⊤) (huBound : ∀ᶠ i in l, ∫⁻ ω, f i ω ^ u ∂P ≤ Cu) (hvBound : ∀ᶠ i in l, ∫⁻ ω, f i ω ^ (-v) ∂P ≤ Cv) :
    Tendsto (fun i => (∫⁻ ω, f i ω ^ e i ∂P).toReal) l (𝓝 1) := by
  have hbounds : ∀ᶠ i in l,
      1 - e i / v * Cv.toReal ≤ (∫⁻ ω, f i ω ^ e i ∂P).toReal ∧
      (∫⁻ ω, f i ω ^ e i ∂P).toReal ≤ 1 + e i / u * Cu.toReal := by
    filter_upwards [hepos,  he.eventually (eventually_le_nhds hu) , hf, hfin, huBound, hvBound]
      with i hpi hpu hfi hfinite hUi hVi
    have hpow (p : ℝ) : AEMeasurable (fun ω => _ ^ p) P :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hfi
    have hpoint (ω : Ω) (hω : 0 < f i ω ∧ f i ω < ⊤) :
        f i ω ^ e i ≤ 1 + ENNReal.ofReal (e i / u) * f i ω ^ u ∧
        1 ≤ f i ω ^ e i + ENNReal.ofReal (e i / v) * f i ω ^ (-v) := by
      have hx  := ENNReal.toReal_pos hω.1.ne' hω.2.ne
      have hrep (p : ℝ) : ENNReal.ofReal ((f i ω).toReal ^ p) = f i ω ^ p := by
        rw [← ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_toReal hω.2.ne]
      constructor
      · have h := ENNReal.ofReal_le_ofReal (lastone_rpow_le_one_add hpi hx.le hpu)
        rw [hrep, ENNReal.ofReal_add (by norm_num) (by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity), hrep] at h
        assumption
      · have h := ENNReal.ofReal_le_ofReal (lastone_one_le_rpow_add hv hx hpi.le)
        rw [ENNReal.ofReal_one, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), hrep, hrep] at h
        assumption
    have hupper  := ((lintegral_mono_ae (hfinite.mono fun ω hω => (hpoint ω hω).1)).trans_eq (by
                                                                    rw [lintegral_add_left measurable_const, lintegral_const,
                                                                    measure_univ, mul_one, lintegral_const_mul'' _ (hpow u)])).trans (add_le_add le_rfl (mul_le_mul' le_rfl hUi))
    have htop : 1 + ENNReal.ofReal (e i / u) * Cu ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
                                                     (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCu).ne⟩
    have hItop := ne_top_of_le_ne_top htop hupper
    have hlower : 1 ≤  _  + _ * Cv := (Eq.trans_le (by simp) (lintegral_mono_ae (hfinite.mono fun ω hω => (hpoint ω hω).2))).trans (Eq.trans_le (by rw [lintegral_add_left' (by fun_prop), lintegral_const_mul'' _ (by fun_prop)]) (add_le_add le_rfl (mul_le_mul' le_rfl hVi)))
    have hupperR := ENNReal.toReal_mono htop hupper
    have hlowerR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hItop,
                                           (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCv).ne⟩) hlower
    rw [ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCu).ne,
      ENNReal.toReal_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hupperR
    rw [ENNReal.toReal_one, ENNReal.toReal_add hItop
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCv).ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hlowerR
    grind
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    
    
  · simpa using tendsto_const_nhds.sub ((he.div_const v).mul_const Cv.toReal)
  · simpa using tendsto_const_nhds.add ((he.div_const u).mul_const Cu.toReal)
  · simp_all
  simp_all

end DOZZ.Proofs
