module

public import HypoellipticAleksandrov.Parabolic.HarnackChainGeometry
public import HypoellipticAleksandrov.Parabolic.LocalClassical
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Parabolic affine scaling

This file records the exact translation and parabolic-dilation identities for
the forward time--velocity operator.  The affine map itself is defined in
`HarnackGeometry`; this module supplies its differential and the induced local
classical pullback API.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter Set
open scoped MatrixOrder Topology

section
variable {d : ℕ}

/-- The derivative of parabolic affine scaling. -/
def parabolicLinear (r : ℝ) :
    TimeVelocity d →L[ℝ] TimeVelocity d :=
  ((r ^ 2) • ContinuousLinearMap.fst ℝ ℝ (PDE.Vec d)).prod
    (r • ContinuousLinearMap.snd ℝ ℝ (PDE.Vec d))

section
variable (t₀ : ℝ) (v₀ : PDE.Vec d)

/-- The affine parabolic map has its constant linear part as Fréchet derivative. -/
theorem hasFDerivAt_parabolicAffine r
    (z : TimeVelocity d) :
    HasFDerivAt (parabolicAffine t₀ v₀ r) (parabolicLinear r) z := by
  change HasFDerivAt (fun z ↦
    (t₀ + r ^ 2 * z.1, v₀ + r • z.2)) (parabolicLinear r) z
  convert ((hasFDerivAt_const t₀ z).add
    ((hasFDerivAt_const (r ^ 2) z).mul hasFDerivAt_fst)).prodMk
      ((hasFDerivAt_const v₀ z).add
        ((hasFDerivAt_const r z).smul
          (hasFDerivAt_snd (𝕜 := ℝ)))) using 1
  ext <;> simp [parabolicLinear]

/-- Parabolic affine scaling is globally smooth. -/
theorem contDiff_parabolicAffine r :
    ContDiff ℝ 2 (parabolicAffine t₀ v₀ r) := by
  change ContDiff ℝ 2 (fun z : TimeVelocity d ↦
    (t₀ + r ^ 2 * z.1, v₀ + r • z.2))
  fun_prop

/-- Parabolic affine scaling is smooth at every order. -/
theorem contDiff_infty_parabolicAffine
    r : ContDiff ℝ (⊤) (parabolicAffine t₀ v₀ r) := by
  change ContDiff ℝ _ (fun z : TimeVelocity d ↦
    (t₀ + r ^ 2 * z.1, v₀ + r • z.2))
  fun_prop

end

/-- Pulls a scalar function back by parabolic affine scaling. -/
def pullbackScalar (q : TimeVelocity d → ℝ)
    (t₀ : ℝ) (v₀ : PDE.Vec d) (r : ℝ) : TimeVelocity d → ℝ :=
  q ∘ parabolicAffine t₀ v₀ r

/-- Pulls a coefficient field back by parabolic affine scaling. -/
def pullbackCoefficient (B : CoefficientField d)
    (t₀ : ℝ) (v₀ : PDE.Vec d) (r : ℝ) : CoefficientField d :=
  fun t v ↦ B (t₀ + r ^ 2 * t) (v₀ + r • v)

/-- Evaluation of a scalar pullback. -/
@[simp] theorem pullbackScalar_apply q
    t₀ v₀ r (z : TimeVelocity d) :
    pullbackScalar q t₀ v₀ r z = q (parabolicAffine t₀ v₀ r z) :=
  rfl

/-- Evaluation of a coefficient pullback. -/
@[simp] theorem coefficientAt_pullbackCoefficient B
    t₀ v₀ r (z : TimeVelocity d) :
    coefficientAt (pullbackCoefficient B t₀ v₀ r) z =
      coefficientAt B (parabolicAffine t₀ v₀ r z) :=
  rfl

/-- Local coefficient continuity is preserved by parabolic affine pullback. -/
theorem IsContinuousCoefficientOn.pullback {B}
    {U V} {t₀ r} {v₀ : PDE.Vec d}
    (hB : IsContinuousCoefficientOn B U)
    (hmap : MapsTo (parabolicAffine t₀ v₀ r) V U) :
    IsContinuousCoefficientOn (pullbackCoefficient B t₀ v₀ r) V := hB.comp (contDiff_parabolicAffine t₀ v₀ r).continuous.continuousOn hmap

section
variable {q : TimeVelocity d → ℝ} {U V : Set (TimeVelocity d)} {t₀ r : ℝ} {v₀ : PDE.Vec d}

/-- Local `C²` regularity is preserved by parabolic affine pullback. -/
theorem ContDiffOn.pullbackScalar
    (hq : ContDiffOn ℝ 2 q U) (hmap : MapsTo (parabolicAffine t₀ v₀ r) V U) :
    ContDiffOn ℝ 2 (pullbackScalar q t₀ v₀ r) V := hq.comp (contDiff_parabolicAffine t₀ v₀ r).contDiffOn hmap

/-- Local nonnegativity is preserved by parabolic affine pullback. -/
theorem IsNonnegativeOn.pullbackScalar
    (hq : IsNonnegativeOn q U) (hmap : MapsTo (parabolicAffine t₀ v₀ r) V U) :
    IsNonnegativeOn (pullbackScalar q t₀ v₀ r) V :=
  fun z hz => hq (parabolicAffine t₀ v₀ r z) (hmap hz)

end

/-- Local lower ellipticity is preserved by parabolic affine pullback. -/
theorem HasLowerEllipticityOn.pullback {B}
    {U V} {lam t₀ r} {v₀ : PDE.Vec d}
    (hB : HasLowerEllipticityOn lam B U)
    (hmap : MapsTo (parabolicAffine t₀ v₀ r) V U) :
    HasLowerEllipticityOn lam (pullbackCoefficient B t₀ v₀ r) V :=
  fun z hz => hB (parabolicAffine t₀ v₀ r z) (hmap hz)

/-- Local upper ellipticity is preserved by parabolic affine pullback. -/
theorem HasUpperEllipticityOn.pullback {B}
    {U V} {Lam t₀ r} {v₀ : PDE.Vec d}
    (hB : HasUpperEllipticityOn Lam B U)
    (hmap : MapsTo (parabolicAffine t₀ v₀ r) V U) :
    HasUpperEllipticityOn Lam (pullbackCoefficient B t₀ v₀ r) V :=
  fun z hz => hB (parabolicAffine t₀ v₀ r z) (hmap hz)

section
variable {q : TimeVelocity d → ℝ} {z : TimeVelocity d} {t₀ r : ℝ} {v₀ : PDE.Vec d}
  (hq : ContDiffAt ℝ 2 q (parabolicAffine t₀ v₀ r z))
include hq

private theorem fderiv_pullbackScalar_eventually :
    fderiv ℝ (pullbackScalar q t₀ v₀ r) =ᶠ[𝓝 z]
      fun y ↦ (fderiv ℝ q (parabolicAffine t₀ v₀ r y)).comp
        (parabolicLinear (d := d) r) := by
  filter_upwards [(hasFDerivAt_parabolicAffine t₀ v₀ r z).continuousAt.tendsto.eventually
    (hq.eventually (by
      norm_cast))] with y hy
  change fderiv ℝ (q ∘ parabolicAffine t₀ v₀ r) y = _
  rw [fderiv_comp y (hy.differentiableAt (by norm_num))
    (hasFDerivAt_parabolicAffine t₀ v₀ r y).differentiableAt,
    (hasFDerivAt_parabolicAffine t₀ v₀ r y).fderiv]

/-- The velocity Hessian of a scalar pullback has the exact parabolic scale. -/
theorem velocityHessian_pullbackScalar :
    velocityHessian (pullbackScalar q t₀ v₀ r) z =
      r ^ 2 • velocityHessian q (parabolicAffine t₀ v₀ r z) := by
  let a := parabolicAffine t₀ v₀ r
  let L := parabolicLinear (d := d) r
  let c := fun y ↦ fderiv ℝ q (a y)
  have hc :=
    ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp z (hasFDerivAt_parabolicAffine t₀ v₀ r z)
  ext i j
  unfold velocityHessian
  rw [((hc.clm_comp (hasFDerivAt_const L z)).congr_of_eventuallyEq (fderiv_pullbackScalar_eventually hq)).fderiv]
  simp [a, L, c, parabolicLinear, parabolicAffine, ContinuousLinearMap.compL]
  let H := fderiv ℝ (fderiv ℝ q) (t₀ + r ^ 2 * z.1, v₀ + r • z.2)
  change H (0, r • (Pi.single i 1))
      (0, r • (Pi.single j 1)) =
    r ^ 2 * H (0, (Pi.single i 1))
      (0, (Pi.single j 1))
  have hi : ((0 : ℝ), r • (Pi.single i 1)) =
      r • ((0 : ℝ), (Pi.single i 1 : PDE.Vec d)) := by simp
  have hj : ((0 : ℝ), r • (Pi.single j 1)) =
      r • ((0 : ℝ), (Pi.single j 1 : PDE.Vec d)) := by
    ext <;> simp
  rw [hi, H.map_smul]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hj, (H (0, (Pi.single i (1 : ℝ) : PDE.Vec d))).map_smul]
  simp only [smul_eq_mul]
  ring

/-- The time derivative of a scalar pullback has the exact parabolic scale. -/
theorem timeDerivative_pullbackScalar :
    timeDerivative (pullbackScalar q t₀ v₀ r) z =
      r ^ 2 * timeDerivative q (parabolicAffine t₀ v₀ r z) := by
  unfold timeDerivative
  rw [show fderiv ℝ (pullbackScalar q t₀ v₀ r) z =
      (fderiv ℝ q (parabolicAffine t₀ v₀ r z)).comp (parabolicLinear r) by
    exact (hq.differentiableAt (by norm_num)).hasFDerivAt.comp z
      (hasFDerivAt_parabolicAffine t₀ v₀ r z) |>.fderiv]
  simpa [parabolicLinear] using
    (fderiv ℝ q (parabolicAffine t₀ v₀ r z)).map_smul (r ^ 2)
      (1, 0)

end

section
variable {B : CoefficientField d} {q : TimeVelocity d → ℝ} {z : TimeVelocity d} {t₀ r : ℝ}
  {v₀ : PDE.Vec d} (hq : ContDiffAt ℝ 2 q (parabolicAffine t₀ v₀ r z))
include hq

/-- Matrix contraction with a pullback Hessian has the exact parabolic scale. -/
theorem matrixContraction_pullbackScalar :
    matrixContraction (coefficientAt (pullbackCoefficient B t₀ v₀ r) z)
      (velocityHessian (pullbackScalar q t₀ v₀ r) z) =
      r ^ 2 * matrixContraction (coefficientAt B (parabolicAffine t₀ v₀ r z))
        (velocityHessian q (parabolicAffine t₀ v₀ r z)) := by
  rw [coefficientAt_pullbackCoefficient, velocityHessian_pullbackScalar hq,
    HypoellipticAleksandrov.matrixContraction_smul_right]

/-- The forward parabolic operator is covariant under every parabolic affine map. -/
theorem parabolicOperator_pullbackScalar :
    parabolicOperator (pullbackCoefficient B t₀ v₀ r) (pullbackScalar q t₀ v₀ r) z =
      r ^ 2 * parabolicOperator B q (parabolicAffine t₀ v₀ r z) := by
  rw [parabolicOperator_apply, parabolicOperator_apply,
    timeDerivative_pullbackScalar hq, matrixContraction_pullbackScalar hq]
  ring

end

/-- A local supersolution pulls back with its source multiplied by the square scale. -/
theorem IsParabolicSupersolutionOn.pullback {B}
    {f q} {U V} {t₀ r}
    {v₀ : PDE.Vec d} (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    (h : IsParabolicSupersolutionOn B f q U)
    (hmap : MapsTo (parabolicAffine t₀ v₀ r) V U) :
    IsParabolicSupersolutionOn (pullbackCoefficient B t₀ v₀ r)
      (fun z ↦ r ^ 2 * f (parabolicAffine t₀ v₀ r z))
      (pullbackScalar q t₀ v₀ r) V := by
  intro z hz
  rw [parabolicOperator_pullbackScalar
    (contDiffAt_of_contDiffOn_of_isOpen hU hq (hmap hz))]
  bound

end

open MeasureTheory
open scoped ENNReal

/-!
# Measure scaling for parabolic affine maps

This module proves the determinant, Haar-measure, and restricted `L^(d + 1)`
change-of-variables formulas for the affine map which multiplies time by
`r^2` and every velocity coordinate by `r`.  The results are stated for the
literal product Lebesgue measure on `TimeVelocity d`; no density-to-point or
higher-level parabolic estimate is imported here.
-/

private theorem parabolicLinear_eq_prodMap d r :
    (parabolicLinear (d := d) r : TimeVelocity d →ₗ[ℝ] TimeVelocity d) =
      LinearMap.prodMap ((r ^ 2) • LinearMap.id) (r • LinearMap.id) := rfl

/-- The determinant of the parabolic linear scaling is `r^(d + 2)`. -/
theorem parabolicLinear_det d r :
    LinearMap.det (parabolicLinear (d := d) r : TimeVelocity d →ₗ[ℝ]
      TimeVelocity d) = r ^ (d + 2) := by
  rw [parabolicLinear_eq_prodMap, LinearMap.det_prodMap]
  rw [LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
    LinearMap.det_id, mul_one, CommSemiring.finrank_self, Module.finrank_pi,
    Fintype.card_fin, pow_one]
  simp [mul_one]
  rw [← pow_add]
  congr 1
  omega

section
variable {d : ℕ}

/-- A positive-radius parabolic affine map is a measurable embedding. -/
theorem parabolicAffine_measurableEmbedding {t₀ r : ℝ} {v₀ : PDE.Vec d}
    (hr : 0 < r) :
    MeasurableEmbedding (parabolicAffine t₀ v₀ r) :=
  (contDiff_infty_parabolicAffine t₀ v₀ r).continuous.measurableEmbedding
    (by
      intro z w hzw
      apply Prod.ext
      · have htime := congrArg Prod.fst hzw
        change t₀ + r ^ 2 * z.1 = t₀ + r ^ 2 * w.1 at htime
        apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
        linarith
      · ext i
        have hvelocity := congrFun (congrArg Prod.snd hzw) i
        change v₀ i + r * z.2 i = v₀ i + r * w.2 i at hvelocity
        apply mul_left_cancel₀ hr.ne'
        linarith)

theorem parabolicLinear_det_ne_zero {r} (hr : 0 < r) :
    LinearMap.det (parabolicLinear (d := d) r : TimeVelocity d →ₗ[ℝ]
      TimeVelocity d) ≠ 0 := by
  rw [parabolicLinear_det]
  exact (pow_pos hr _).ne'

section
variable (t₀ : ℝ) (v₀ : PDE.Vec d)

variable {r : ℝ} (hr : 0 < r)
include hr

/-- The pushforward of product Lebesgue volume by a positive-radius parabolic
affine map has the inverse determinant factor. -/
theorem map_volume_parabolicAffine :
    Measure.map (parabolicAffine t₀ v₀ r) (volume : Measure (TimeVelocity d)) =
      ENNReal.ofReal ((r ^ (d + 2))⁻¹) • volume := by
  have hL_measurable : Measurable (parabolicLinear (d := d) r) :=
    (parabolicLinear (d := d) r).continuous_of_finiteDimensional.measurable
  have htranslation_measurable : Measurable ((t₀, v₀) + ·) :=
    (continuous_const.add continuous_id).measurable
  let c := ENNReal.ofReal ((r ^ (d + 2))⁻¹)
  have hlinear :
      Measure.map (parabolicLinear (d := d) r) volume =
        c • volume := by
    change Measure.map
        ((parabolicLinear (d := d) r : TimeVelocity d →ₗ[ℝ] TimeVelocity d) :
          TimeVelocity d → TimeVelocity d) volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (parabolicLinear_det_ne_zero hr)]
    rw [parabolicLinear_det, abs_inv, abs_of_pos (pow_pos hr _)]
  calc
    Measure.map (parabolicAffine t₀ v₀ r) (volume : Measure (TimeVelocity d)) =
        Measure.map (fun z : TimeVelocity d ↦ (t₀, v₀) + z)
          (Measure.map (parabolicLinear r) volume) := by
      rw [Measure.map_map htranslation_measurable hL_measurable]
      rfl
    _ = Measure.map (fun z : TimeVelocity d ↦ (t₀, v₀) + z) (c • volume) := by
      rw [hlinear]
    _ = c • Measure.map ((t₀, v₀) + ·) volume := by
      rw [Measure.map_smul _ htranslation_measurable.aemeasurable]
    _ = c • volume := by
      rw [MeasureTheory.map_add_left_eq_self]
    _ = ENNReal.ofReal ((r ^ (d + 2))⁻¹) • volume := rfl

theorem map_restrict_parabolicAffine s :
    Measure.map (parabolicAffine t₀ v₀ r) ((volume : Measure (TimeVelocity d)).restrict s) =
      (Measure.map (parabolicAffine t₀ v₀ r) volume).restrict
        (parabolicAffine t₀ v₀ r '' s) := by
  calc
    Measure.map (parabolicAffine t₀ v₀ r) (volume.restrict s) =
        Measure.map (parabolicAffine t₀ v₀ r)
          (volume.restrict (parabolicAffine t₀ v₀ r ⁻¹' (parabolicAffine t₀ v₀ r '' s))) := by
      rw [preimage_image_eq _ (parabolicAffine_injective hr)]
    _ = (Measure.map (parabolicAffine t₀ v₀ r) volume).restrict
        (parabolicAffine t₀ v₀ r '' s) :=
      ((parabolicAffine_measurableEmbedding hr).restrict_map volume
        (parabolicAffine t₀ v₀ r '' s)).symm

/-- The ENNReal restricted-norm pullback formula before its elementary real
power simplification.  It has no measurability or finiteness premise. -/
theorem parabolicELpNormOn_pullback_raw f s :
    parabolicELpNormOn d
        (fun z ↦ r ^ 2 * f (parabolicAffine t₀ v₀ r z)) s =
      ‖r ^ 2‖ₑ *
        (ENNReal.ofReal ((r ^ (d + 2))⁻¹) ^
          (1 / parabolicExponent d).toReal) *
        parabolicELpNormOn d f (parabolicAffine t₀ v₀ r '' s) := by
  let a := parabolicAffine t₀ v₀ r
  let p := parabolicExponent d
  let c := ENNReal.ofReal ((r ^ (d + 2))⁻¹)
  have hc : c ≠ 0 := by positivity
  change eLpNorm (r ^ 2 • f ∘ a) p (volume.restrict s) =
    ‖r ^ 2‖ₑ * c ^ (1 / p).toReal *
      eLpNorm f p (volume.restrict (a '' s))
  rw [eLpNorm_const_smul, ← (parabolicAffine_measurableEmbedding hr).eLpNorm_map_measure,
    map_restrict_parabolicAffine t₀ v₀ hr s, map_volume_parabolicAffine t₀ v₀ hr,
    Measure.restrict_smul, eLpNorm_smul_measure_of_ne_zero hc]
  simp [a, smul_eq_mul, mul_assoc]

end

end

theorem parabolicExponent_toReal d :
    (parabolicExponent d).toReal = d + 1 := rfl

/-- Exact restricted `L^(d + 1)` scaling under positive-radius parabolic affine
pullback.  The `toReal` norm encoding makes the statement valid also when the
underlying extended norm is infinite. -/
theorem parabolicLpNormOn_pullback {d} t₀ v₀ {r}
    (hr : 0 < r) f s :
    parabolicLpNormOn d
        (fun z ↦ r ^ 2 * f (parabolicAffine t₀ v₀ r z)) s =
      r ^ (d / ((d : ℝ) + 1)) *
        parabolicLpNormOn d f (parabolicAffine t₀ v₀ r '' s) := by
  calc
    (parabolicELpNormOn d
        (fun z ↦ r ^ 2 * f (parabolicAffine t₀ v₀ r z)) s).toReal =
        ‖r ^ 2‖ₑ.toReal *
          (ENNReal.ofReal ((r ^ (d + 2))⁻¹)).toReal ^
            (1 / parabolicExponent d).toReal *
          (parabolicELpNormOn d f (parabolicAffine t₀ v₀ r '' s)).toReal := by
      rw [congrArg ENNReal.toReal (parabolicELpNormOn_pullback_raw t₀ v₀ hr f s), ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
    _ = r ^ (d / ((d : ℝ) + 1)) *
          (parabolicELpNormOn d f (parabolicAffine t₀ v₀ r '' s)).toReal := by
      rw [Real.enorm_of_nonneg (sq_nonneg r), ENNReal.toReal_ofReal (sq_nonneg r),
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_pos hr _).le),
        ENNReal.toReal_div, ENNReal.toReal_one,
        parabolicExponent_toReal, show r ^ 2 * ((r ^ (d + 2))⁻¹) ^ (1 / ((d : ℝ) + 1)) = r ^ (d / ((d : ℝ) + 1)) from by
            have hp : (d : ℝ) + 1 ≠ 0 := by positivity
            rw [← Real.rpow_natCast, ← Real.rpow_natCast]
            rw [← Real.rpow_neg hr.le]
            rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
            congr 1
            push_cast
            field_simp [hp]
            ring]

end HypoellipticAleksandrov.Parabolic
