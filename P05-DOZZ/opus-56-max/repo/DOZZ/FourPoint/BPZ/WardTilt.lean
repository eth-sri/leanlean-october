module

public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.Rooting
public import DOZZ.GMC.SharpMoments.TiltCutoff
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.GMC.SharpMoments.PaleyZygmund
import DOZZ.GFFStructure.CirclePotential
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.FieldGaussianCommonScalar
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The density of the cutoff chaos after rooting at `x`. -/
def bpzCutRootDensity (γ r : ℝ) (x y : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ ^ 2 * (bpzLam r (x - y) + bpzPin r x + bpzPin r y)))

/-- The density of the limit chaos after rooting at `x` by a circle average. -/
def bpzLimRootDensity (γ r : ℝ) (x y : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ ^ 2 * (bpzTruncLog r (x - y) + bpzPin r x +
    Real.log (normPlus y))))

theorem bpz_gaussianCovariance_const_mul_right (P : Measure Ω) (Y Z : Ω → ℝ) (c : ℝ) :
    gaussianCovariance P Y (fun ω => c * Z ω) = c * gaussianCovariance P Y Z := by
  grind [gaussianCovariance, integral_const_mul]

/-- The circle-average tilt of a joint functional of the cutoff and limit chaos. -/
theorem bpz_cutoff_root_tilt (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ) (x : ℂ)
    (H : Measure ℂ → Measure ℂ → ℝ≥0∞)
    (hH : Measurable  fun q : Measure ℂ × Measure ℂ => H q.1 q.2 ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P)) *
        H (regularizedGMC P Xc γ r ω) (M ω) ∂P =
      ∫⁻ ω, H ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
        ((M ω).withDensity (bpzLimRootDensity γ r x)) ∂P := by
  set L : Ω → ℝ := fun ω => ∑ k : Fin 1, ![γ] k * Xc ω (![x] k) r with hLdef
  obtain ⟨c, hcx, hc⟩ := circleAverage_sum_covariance_uniform    ![γ] ![x] r hX hXc
  have htilt := equatorGFF_GMC_tilt_cutoff (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (L := L) (c := c) (r := r) (H := fun _ => H) hX hγ hγ2 hM hXc (circleAverage_sum_isGaussianL2Limit (P := P) (X := X) (Xc := Xc) _ _ r hX hXc) hc (by fun_prop)
  rw [show L = fun ω => γ * Xc ω x r by
      funext ω
      simp [hLdef]] at htilt
  have hvar : gaussianVariance P (fun ω => γ * Xc ω x r) = γ ^ 2 * ∫ ω', Xc ω' x r ^ 2 ∂P := by
    grind [gaussianVariance, gaussianCovariance, integral_const_mul]
  simp_rw [show ∀ ω, Real.exp (γ * Xc ω x r - gaussianVariance P (fun ω => γ * Xc ω x r) / 2) =
      Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) by grind] at htilt
  rw [htilt]
  apply lintegral_congr
  intro ω
  congr 2
  · funext y
    rw [bpzCutRootDensity, bpz_gaussianCovariance_const_mul_right,
      show gaussianCovariance .. = bpzLam .. + bpzPin .. + bpzPin .. by
        let _ := circleMeasure_isProbability y r
        rw [isCircleAverage_covariance    hX y hXc ..]
        simp_rw [bpz_integral_gffKernel_circle ..]
        have h1 : Integrable (fun a => bpzTruncLog r (a - x)) _ := integrable_circleMeasure_of_circleIntegrable y r
                     ((measurable_bpzTruncLog r).comp (measurable_id.sub_const x))
                     ((continuous_bpzTruncLog r).comp (continuous_id.sub continuous_const)).continuousOn.circleIntegrable'
        have h2 := integrable_log_normPlus_circleMeasure y r
        have h3 : Integrable (fun _ : ℂ => bpzPin r x) (circleMeasure y r) := integrable_const _
        have h12 : Integrable (fun a : ℂ => _ + Real.log _)
            _ := h1.add h2
        rw [integral_add h12 h3, integral_add h1 h2,
          bpz_integral_circleMeasure_sub r x y (measurable_bpzTruncLog r), integral_const,
          probReal_univ, one_smul]
        rfl, ← bpzLam_neg .., neg_sub]
    ring_nf
  · funext y
    rw [bpzLimRootDensity, hcx y]
    simp
    rw [show (∫ v, gffKernel .. ∂circleMeasure ..) = ∫ v, gffKernel v y ∂circleMeasure x r by
      simp_rw [gffKernel_comm y], show (∫ a, gffKernel .. ∂circleMeasure ..) = bpzTruncLog .. + bpzPin .. + Real.log (normPlus y) by
        let _ := circleMeasure_isProbability x r
        have h1 : Integrable (fun a : ℂ => -Real.log _) _ :=
          (integrable_log_norm_sub_circleMeasure x r y).neg
        have h2 := integrable_log_normPlus_circleMeasure x r
        have h3 : Integrable (fun _ : ℂ => Real.log (normPlus y)) (circleMeasure x r) :=
          integrable_const _
        have h12 : Integrable (fun a : ℂ => _ + Real.log _)
            _ := h1.add h2
        have hsplit : (fun a => gffKernel a y) =
            fun a => _ + _ := rfl
        rw [hsplit, integral_add h12 h3, integral_add h1 h2, integral_neg,
          integral_log_norm_sub_circleMeasure .., integral_const, probReal_univ, one_smul]
        rfl]
    ring_nf

/-- The pointwise variance of the circle-average field is measurable. -/
theorem measurable_bpz_circle_variance (P : Measure Ω) [SFinite P] (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : ∀ r , Measurable  fun p : Ω × ℂ => Xc p.1 p.2 r ) (r : ℝ) :
    Measurable  fun x  => ∫ ω, Xc ω x r ^ 2 ∂P  := (StronglyMeasurable.integral_prod_right'  (((hXc r).comp measurable_swap).pow_const 2).stronglyMeasurable).measurable

/-- Integrating a joint functional against the cutoff chaos roots it at the integration point.
Only joint measurability along the two random measures and measurability in the measures at each
fixed point are needed. -/
theorem bpz_cutoff_deroot (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ)
    (H : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞)
    (hHm : Measurable  fun p : Ω × ℂ => H p.2 (regularizedGMC P Xc γ r p.1) (M p.1) )
    (hHx : ∀ x, Measurable  fun q : Measure ℂ × Measure ℂ => H x q.1 q.2 ) :
    ∫⁻ ω, ∫⁻ x, H x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω ∂P =
      ∫⁻ x, ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) *
        ∫⁻ ω, H x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
          ((M ω).withDensity (bpzLimRootDensity γ r x)) ∂P := by
  let _  := hX.1
  set V : ℂ → ℝ := fun x => ∫ ω, Xc ω x r ^ 2 ∂P with hV
  set dens : Ω → ℂ → ℝ≥0∞ := fun ω x => ENNReal.ofReal
    (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ)) with hdens
  have hdensm : Measurable  fun p : Ω × ℂ => dens p.1 p.2  := ENNReal.measurable_ofReal.comp (Measurable.mul (Real.measurable_exp.comp (((hXc.1 r).const_mul γ).sub
                                                                                                           (((measurable_bpz_circle_variance P Xc hXc.1 r).comp measurable_snd).const_mul _))) ((bpz_measurable_normPlus.comp measurable_snd).pow_const _))
  simp_rw [show ∀ ω, ∫⁻ x, H x _ _ ∂regularizedGMC P Xc γ r ω =
      ∫⁻ x, dens ω x * H x _ _ by
      intro ω
      have hd : Measurable (dens ω) :=
        hdensm.comp (f := fun x : ℂ => (ω, x)) (measurable_const.prodMk measurable_id)
      have hg : Measurable fun x => H x (regularizedGMC P Xc γ r ω) (M ω) :=
        hHm.comp (f := fun x : ℂ => (ω, x)) (measurable_const.prodMk measurable_id)
      change ∫⁻ x, H x _ _ ∂ volume.withDensity _  = _
      rw [lintegral_withDensity_eq_lintegral_mul _ hd hg]
      rfl]
  rw [lintegral_lintegral_swap  (hdensm.mul hHm).aemeasurable ]
  apply lintegral_congr
  intro x
  simp_rw [show ∀ ω, dens ω x * H .. =
      ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) *
        (ENNReal.ofReal (Real.exp (γ * Xc .. - γ ^ 2 / 2 * ∫ ω', Xc .. ^ 2 ∂P)) *
          H ..) by
      intro ω
      show ENNReal.ofReal _ *
        H x (regularizedGMC P Xc γ r ω) (M ω) = _
      rw [ENNReal.ofReal_mul (by positivity)]
      ring]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact bpz_cutoff_root_tilt P X hX hγ hγ2 M hM Xc hXc r x _ (hHx x)

end DOZZ.Proofs

end
