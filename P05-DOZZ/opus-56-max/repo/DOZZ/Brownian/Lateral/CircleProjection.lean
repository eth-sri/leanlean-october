module

public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GFFStructure.OffCenterDecomposition
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω}
  [NormedSpace ℝ E] {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) {σ ρ : ℝ}
  (hc : IsCircleAverage P X Xc) {F : ℂ → E} (hσ : 0 < σ) (hF : Continuous F) (x : ℂ) (hρ : 0 < ρ)
  (y : ℂ) (r : ℝ) (n : ℕ) (t : ℝ) (hx : ρ ≤ ‖x‖ - Real.exp (-r))

include hF in
/-- Every continuous Banach-valued function is integrable against a fixed circle. -/
theorem integrable_continuous_circleMeasure :
    Integrable F (circleMeasure x r) := (show Integrable F
                                      _ by
                                      rw [integrable_map_measure hF.aestronglyMeasurable
                                        (by fun_prop)]
                                      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
                                        ((hF.comp (by fun_prop)).intervalIntegrable 0 _)).smul_measure (by simp)

/-- Clamp logarithmic radius below a positive distance from the origin. On a circle which
stays above that distance this is exactly the ordinary logarithmic radius. -/
def clampedLogRadius (ρ : ℝ) (z : ℂ) : ℝ :=
  -Real.log (max ρ ‖z‖)

include hρ in
/-- The clamped radius is continuous on the whole plane. -/
theorem continuous_clampedLogRadius :
    Continuous (clampedLogRadius ρ) := ((continuous_const.max continuous_norm).log
                                   fun z => (hρ.trans_le (by simp)).ne').neg

/-- Above the clamping radius, the coordinate is the genuine logarithmic radius. -/
theorem clampedLogRadius_eq (z : ℂ) (hz : ρ ≤ ‖z‖) :
    clampedLogRadius ρ z = -Real.log ‖z‖ := by
  grind [clampedLogRadius]

/-- Circle radii bounded away from the origin also bound every point of the circle away
from the origin. This bound is valid without any angular coordinate choice. -/
theorem circle_norm_lower_ae (hρ : ρ ≤ ‖x‖ - Real.exp (-r)) :
    ∀ᵐ z ∂circleMeasure x r, ρ ≤ ‖z‖ := by
  filter_upwards [ae_norm_sub_center_circleMeasure ..] with z hz
  grind [norm_sub_norm_le, norm_sub_rev]

include hρ hX in
/-- The radial coordinate map is continuous in the original Gaussian L² carrier. -/
theorem continuous_clampedRadialCircleL2 :
    Continuous  fun z  => circleAverageL2 hc (0, clampedLogRadius ρ z)  := (continuous_circleAverageL2 hX hc).comp
                                                                          (continuous_const.prodMk (continuous_clampedLogRadius hρ))

/-- The actual circle average of radial variables in L². The clamp is inactive whenever
the circle lies outside its radius. -/
def originCircleRadialL2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (ρ : ℝ) (x : ℂ) (r : ℝ) : Lp ℝ 2 P :=
  ∫ z : ℂ, circleAverageL2 hc (0, clampedLogRadius ρ z) ∂circleMeasure x r

include hρ hX

/-- Integrability is proved in the Hilbert carrier before choosing scalar representatives. -/
theorem integrable_clampedRadialCircleL2 :
    Integrable (fun z  => circleAverageL2 hc (0, clampedLogRadius ρ z))
      (circleMeasure x r) :=
  integrable_continuous_circleMeasure (continuous_clampedRadialCircleL2 hX hc hρ) x r

/-- Averaging the centered radial variables keeps zero mean. -/
theorem originCircleRadialL2_integral_eq_zero :
     ∫ ω, originCircleRadialL2 hc ρ x r ω ∂P  = 0 := by
  let _ := hX.1
  rw [originCircleRadialL2, integral_mean_L2_integral _ _
    (integrable_clampedRadialCircleL2 hX hc x hρ r)]
  simp_rw [ fun p => circleAverageL2_integral_eq_zero p hX hc ]
  simp

/-- Covariance of the circle radial average is the average of the radial covariances. -/
theorem originCircleRadialL2_covariance (V : Lp ℝ 2 P) :
    covariance (originCircleRadialL2 hc ρ x r) V P =
      ∫ z , covariance (circleAverageL2 hc (0, clampedLogRadius ρ z)) V P
        ∂circleMeasure x r := by
  let _ := hX.1
  exact covariance_L2_integral_left _ _
    (integrable_clampedRadialCircleL2 hX hc x hρ r) V
    fun z => circleAverageL2_integral_eq_zero _ hX hc

/-- The Hilbert average agrees with the literal jointly measurable radial circle integral. -/
theorem originCircleRadialL2_ae_eq (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) :
     ⇑(originCircleRadialL2 hc ρ x r)  =ᵐ[P]
      fun ω => ∫ z , Xc ω 0 (clampedLogRadius ρ z) ∂circleMeasure x r := by
  let _ := hX.1
  let _ := circleMeasure_isProbability x r
  apply L2_integral_ae_eq_integral _ _
    (integrable_clampedRadialCircleL2 hX hc x hρ r)
  · exact (hm.comp (measurable_snd.prodMk (measurable_const.prodMk
      ((continuous_clampedLogRadius hρ).measurable.comp measurable_fst)))).aestronglyMeasurable
  grind [circleAverageL2_ae_eq]

omit hρ hX in
/-- The exact orthogonal lateral part of a circle cutoff, in the Gaussian Hilbert carrier. -/
def originCircleLateralL2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (ρ : ℝ) (x : ℂ) (r : ℝ) : Lp ℝ 2 P :=
  circleAverageL2 hc (x, r) - originCircleRadialL2 hc ρ x r

/-- Subtracting the radial average keeps the cutoff inside the same Gaussian linear space. -/
theorem originCircleLateralL2_mem_gaussianHilbertSpan :
    originCircleLateralL2 hc ρ x r ∈ gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) := Submodule.sub_mem _ (mem_gaussianHilbertSpan _ (Sum.inl (x, r)))
                                                                                          (by
      let _ := circleMeasure_isProbability x r
      exact integral_mem_gaussianHilbertSpan _ _ _
        (integrable_clampedRadialCircleL2 hX hc x hρ r)
        (ae_of_all _ fun z => mem_gaussianHilbertSpan _ (Sum.inl (0, clampedLogRadius ..))))

/-- The orthogonal cutoff is centered. -/
theorem originCircleLateralL2_integral_eq_zero :
     ∫ ω, originCircleLateralL2 hc ρ x r ω ∂P  = 0 := by
  let _ := hX.1
  rw [originCircleLateralL2, integral_congr_ae (Lp.coeFn_sub ..)]
  change  ∫ ω, circleAverageL2 hc _ ω - originCircleRadialL2 hc ρ x r ω ∂P  = 0
  rw [integral_sub ((Lp.memLp _).integrable (by norm_num))
      ((Lp.memLp _).integrable (by norm_num)),
     fun p => circleAverageL2_integral_eq_zero p hX hc ,
    originCircleRadialL2_integral_eq_zero hX hc x hρ r, sub_self]

/-- Orthogonal circle cutoffs have zero covariance with every radial time. -/
theorem originCircleLateralL2_origin_covariance_zero {s : ℝ} (hbound : ρ ≤ ‖x‖ - Real.exp (-r)) :
    covariance (originCircleLateralL2 hc ρ x r) (circleAverageL2 hc (0, s)) P = 0 := by
  let _ := hX.1
  rw [originCircleLateralL2, covariance_congr_ae (Lp.coeFn_sub _ _)
    EventuallyEq.rfl,
    covariance_sub_left (Lp.memLp _) (Lp.memLp _) (Lp.memLp _),
    covariance_congr_ae (circleAverageL2_ae_eq _ hc) (circleAverageL2_ae_eq _ hc),
    show covariance _ _ P = ∫ z , originRadialCovariance s z ∂circleMeasure x r by
      rw [ fun x y r => circleAverage_covariance_integral x y hX r hc ]
      apply integral_congr_ae
      filter_upwards [circle_norm_lower_ae x r hbound] with z hz
      exact origin_circleKernelPotential_eq s z (norm_pos_iff.mp (hρ.trans_le hz)),
    show covariance _ _ P = ∫ z , originRadialCovariance s z ∂circleMeasure x r by
      rw [originCircleRadialL2_covariance hX hc x hρ r]
      apply integral_congr_ae
      filter_upwards [circle_norm_lower_ae x r hbound] with z hz
      rw [clampedLogRadius_eq z hz, covariance_comm,
        covariance_congr_ae (circleAverageL2_ae_eq _ hc) (circleAverageL2_ae_eq _ hc)]
      apply origin_circle_radial_covariance <;> assumption, sub_self]

omit hρ hX

/-- A circle cutoff with a positive lower radius for its distance to the origin. -/
abbrev OriginCircleCutoff := {p : ℝ × (ℂ × ℝ) //
  0 < p.1 ∧ p.1 ≤ ‖p.2.1‖ - Real.exp (-p.2.2)}

/-- Pack the full radial family and every orthogonal circle cutoff into one L² family. -/
def originRadialLateralCircleL2Family
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) : ℝ ⊕ OriginCircleCutoff → Lp ℝ 2 P :=
  Sum.elim (fun s => circleAverageL2 hc (0, s))
    (fun p => originCircleLateralL2 hc p.val.1 p.val.2.1 p.val.2.2)

include hX

/-- The complete radial/circle-cutoff family is jointly Gaussian. -/
theorem originRadialLateralCircleL2Family_isGaussianProcess :
    IsGaussianProcess (fun j => ⇑(originRadialLateralCircleL2Family hc j)) P := by
  let _ := hX.1
  exact isGaussianProcess_of_mem_gaussianHilbertSpan
    (gffStructureL2Family_isGaussianProcess X Xc hX hc) _
    (by
      intro j
      cases j with
      | inl s => exact mem_gaussianHilbertSpan _ (Sum.inl (0, s))
      | inr p =>
        apply originCircleLateralL2_mem_gaussianHilbertSpan <;> grind)

/-- Orthogonal circle cutoffs form a centered Gaussian family at every finite collection. -/
theorem originCircleLateralL2_centeredJointlyGaussian {p : Fin n → OriginCircleCutoff} :
    IsCenteredJointlyGaussian P
       fun ω i => originCircleLateralL2 hc (p i).val.1 (p i).val.2.1 (p i).val.2.2 ω  := centeredJointlyGaussian_of_isGaussianProcess _ ((originRadialLateralCircleL2Family_isGaussianProcess hX hc).comp_right
                                                                                                                               fun i  => Sum.inr (p i)) fun i => originCircleLateralL2_integral_eq_zero hX hc (p i).val.2.1 (p i).property.1 (p i).val.2.2

include hρ hσ hx

/-- Orthogonality to all radial times extends to every averaged radial circle. -/
theorem originCircleLateralL2_radialCircle_covariance_zero :
    covariance (originCircleLateralL2 hc ρ x r) (originCircleRadialL2 hc σ y t) P = 0 := by
  grind [covariance_comm, originCircleRadialL2_covariance, originCircleLateralL2_origin_covariance_zero, integral_zero]

/-- Subtracting the exact radial projection removes its mixed covariance from two circle
cutoffs. This identity is valid before taking any regularization limit. -/
theorem originCircleLateralL2_covariance_expansion (hy : σ ≤ ‖y‖ - Real.exp (-t)) :
    covariance (originCircleLateralL2 hc ρ x r) (originCircleLateralL2 hc σ y t) P =
      covariance (circleAverageL2 hc (x, r)) (circleAverageL2 hc (y, t)) P -
        covariance (originCircleRadialL2 hc ρ x r) (originCircleRadialL2 hc σ y t) P := by
  let _ := hX.1
  let Cx := circleAverageL2 hc (x, r)
  let Cy := circleAverageL2 hc (y, t)
  let Rx := originCircleRadialL2 hc ρ x r
  let Ry := originCircleRadialL2 hc σ y t
  have h1 := originCircleLateralL2_radialCircle_covariance_zero hX hc hσ x hρ y r t hx
  have h2 := originCircleLateralL2_radialCircle_covariance_zero hX hc hρ y hσ x t r hy
  change covariance  ⇑(Cx - Rx)  Ry P = 0 at h1
  change covariance  ⇑(Cy - Ry)  Rx P = 0 at h2
  rw [covariance_congr_ae (Lp.coeFn_sub ..) (EventuallyEq.rfl :  ⇑Ry  =ᵐ[P] _),
    covariance_sub_left (Lp.memLp Cx) (Lp.memLp Rx) (Lp.memLp Ry)] at h1
  rw [covariance_congr_ae (Lp.coeFn_sub ..) (EventuallyEq.rfl :  ⇑Rx  =ᵐ[P] _),
    covariance_sub_left (Lp.memLp Cy) (Lp.memLp Ry) (Lp.memLp Rx),
    covariance_comm Ry Rx, covariance_comm Cy Rx] at h2
  change covariance  ⇑(Cx - Rx)   ⇑(Cy - Ry)  P = _
  rw [covariance_congr_ae (Lp.coeFn_sub ..) (Lp.coeFn_sub ..),
    covariance_sub_sub (Lp.memLp Cx) (Lp.memLp Rx) (Lp.memLp Cy) (Lp.memLp Ry)]
  grind

omit hρ hX hσ hx

/-- The literal orthogonal cutoff on the raw probability space, indexed by circles which
avoid the origin. Its definition uses the actual radial circle integral. -/
def originCircleLateralCutoff
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (p : OriginCircleCutoff) (ω : Ω) : ℝ :=
  Xc ω p.val.2.1 p.val.2.2 -
    ∫ z : ℂ, Xc ω 0 (-Real.log ‖z‖) ∂circleMeasure p.val.2.1 p.val.2.2

include hX in
/-- The scalar cutoff is an almost-everywhere representative of its Hilbert projection. -/
theorem originCircleLateralCutoff_ae_eq (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) {p : OriginCircleCutoff} :
     ⇑(originCircleLateralL2 hc p.val.1 p.val.2.1 p.val.2.2)  =ᵐ[P]
      originCircleLateralCutoff Xc p :=
  by
  show  ⇑(originCircleLateralL2 hc p.val.1 p.val.2.1 p.val.2.2)  =ᵐ[P] fun ω => Xc ω p.val.2.1 p.val.2.2 - ∫ z , Xc ω 0 _ ∂circleMeasure p.val.2.1 p.val.2.2
  filter_upwards [Lp.coeFn_sub (circleAverageL2 hc (p.val.2.1, p.val.2.2)) (originCircleRadialL2 hc p.val.1 p.val.2.1 p.val.2.2),
    circleAverageL2_ae_eq (p.val.2.1, p.val.2.2) hc,
     show  ⇑(originCircleRadialL2 hc p.val.1 p.val.2.1 p.val.2.2)  =ᵐ[P] fun ω => ∫ z , Xc ω 0 (-Real.log ‖z‖) ∂circleMeasure p.val.2.1 p.val.2.2 by
      filter_upwards [originCircleRadialL2_ae_eq hX hc p.val.2.1 p.property.1 p.val.2.2 hm] with ω hω
      rw [hω]
      apply integral_congr_ae
      filter_upwards [circle_norm_lower_ae p.val.2.1 p.val.2.2 p.property.2] with z hz
      rw [clampedLogRadius_eq z hz] ]
    with ω hsub hcircle hrad
  rw [originCircleLateralL2, hsub]
  simp_all

/-- The clamped radial circle integral is defined at every center and cutoff parameter,
including circles outside a particular punctured-plane chart. -/
def clampedCircleRadialSample
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (ω : Ω) (x : ℂ) (r : ℝ) : ℝ :=
  ∫ z : ℂ, Xc ω 0 (clampedLogRadius ρ z) ∂circleMeasure x r

/-- Subtract the clamped radial projection on the whole plane. On charts where the circles
avoid the clamping disk, this is the actual lateral cutoff. -/
def clampedCircleLateralSample
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (ω : Ω) (x : ℂ) (r : ℝ) : ℝ :=
  Xc ω x r - clampedCircleRadialSample Xc ρ ω x r

include hρ hX hc

/-- The globally defined scalar regularizer represents its exact L² projection. -/
theorem clampedCircleLateralSample_ae_eq (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) :
     ⇑(originCircleLateralL2 hc ρ x r)  =ᵐ[P]
      fun ω => clampedCircleLateralSample Xc ρ ω x r := by
  filter_upwards [Lp.coeFn_sub (circleAverageL2 hc (x, r)) (originCircleRadialL2 hc ρ x r),
    circleAverageL2_ae_eq (x, r) hc,
    originCircleRadialL2_ae_eq hX hc x hρ r hm]
    with ω hsub hcircle hrad
  rw [originCircleLateralL2, hsub]
  change circleAverageL2 hc _ ω - originCircleRadialL2 hc ρ x r ω = _
  rw [hcircle, hrad]
  rfl

/-- The global scalar regularizer is a centered jointly Gaussian family at arbitrary
finitely many centers and cutoffs, including centers outside the eventual local chart. -/
theorem clampedCircleLateralSample_centeredJointlyGaussian (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) {p : Fin n → ℂ × ℝ} :
    IsCenteredJointlyGaussian P
       fun ω i => clampedCircleLateralSample Xc ρ ω (p i).1 (p i).2  := by
  let _ := hX.1
  apply centeredJointlyGaussian_of_isGaussianProcess _ ((isGaussianProcess_of_mem_gaussianHilbertSpan
                                                             (gffStructureL2Family_isGaussianProcess X Xc hX hc) _
                                                             fun i => originCircleLateralL2_mem_gaussianHilbertSpan hX hc _ hρ _).congr fun i => clampedCircleLateralSample_ae_eq hX hc _ hρ _ hm)
  intro i
  rw [← integral_congr_ae (clampedCircleLateralSample_ae_eq hX hc _ hρ _ hm)]
  apply originCircleLateralL2_integral_eq_zero <;> assumption

omit hX hc

/-- The globally defined lateral regularizer is jointly measurable in sample, center and
logarithmic radius, as required by the admissible-GMC construction. -/
theorem measurable_clampedCircleLateralSample (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) :
    Measurable  fun p : Ω ×  ℂ × ℝ  => clampedCircleLateralSample Xc ρ p.1 p.2.1 p.2.2  :=
  hm.sub (by
      let f (q : (Ω ×  ℂ × ℝ ) × ℝ) := Xc q.1.1 0 (clampedLogRadius ρ (circleMap q.1.2.1 (Real.exp (-q.1.2.2)) q.2))
      have hFi := (show Measurable f by
          fun_prop [clampedLogRadius, circleMap]).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * Real.pi))) |>.measurable
      rw [show (fun p  => clampedCircleRadialSample Xc ρ p.1 p.2.1 p.2.2) =
          fun p => (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 _, f (p, θ) by
          funext p
          rw [clampedCircleRadialSample, integral_circleMeasure_eq_circleAverage]
          · rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
            rfl
          · exact  hm.comp (measurable_const.prodMk (measurable_const.prodMk
              (continuous_clampedLogRadius hρ).measurable)) ]
      fun_prop)

omit hρ

/-- A continuous scalar function has a continuous circle integral jointly in center and
logarithmic radius. The fixed angular integral supplies the common compact parameter domain. -/
theorem continuous_circleIntegral_of_continuous {F : ℂ → ℝ} (hF : Continuous F) :
    Continuous  fun p : ℂ × ℝ => ∫ z, F z ∂circleMeasure p.1 p.2  := by
  have hi : Continuous  fun p : ℂ × ℝ =>
      ∫ θ in (0 : ℝ).. 2 * Real.pi , F (circleMap p.1 (Real.exp (-p.2)) θ)  := by
    fun_prop [circleMap]
  rw [show (fun p : ℂ × ℝ => ∫ z, F z ∂circleMeasure p.1 p.2) =
      fun p => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ).. 2 * Real.pi , F (circleMap p.1 (Real.exp (-p.2)) θ) by
      funext p
      simp [integral_circleMeasure_eq_circleAverage p.1 p.2 hF.measurable, Real.circleAverage_def]]
  fun_prop

include hF

/-- Shrinking circles recover a continuous Banach-valued function uniformly on a compact
set of centers. This is the uniform estimate needed for the local covariance limits. -/
theorem integral_circleMeasure_uniform_approx [CompleteSpace E] {K : Set ℂ} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ , 0 < δ ∧ ∀ r , Real.exp (-r) ≤ δ → ∀ x ∈ K,
      ‖ ∫ z, F z ∂circleMeasure x r  - F x‖ < η := by
  obtain ⟨S, hS⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let R := max S 0 + 1
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous
                                                     hF.continuousOn) (η / 2) (half_pos hη)
  refine ⟨min (δ / 2) 1, by positivity, ?_⟩
  intro r hr x hx
  let _ := circleMeasure_isProbability x r
  have hxS : ‖x‖ ≤ max S 0 := (hS (mem_image_of_mem _ hx)).trans (by simp)
  have hxR : x ∈ Metric.closedBall 0 R := by
    grind [Metric.mem_closedBall, dist_zero_right]
  have hb : ∀ᵐ z ∂circleMeasure x r, ‖F z - F x‖ ≤ η / 2 := by
    filter_upwards [ae_norm_sub_center_circleMeasure ..] with z hz
    have hzR : z ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc _ ≤ ‖z - x‖ + ‖x‖ := Eq.trans_le (by simp) (norm_add_le _ _)
           _ ≤ max S 0 + 1 := Eq.trans_le (by grind) (add_le_add hxS (hr.trans (by simp)))
    rw [← dist_eq_norm]
    apply (hclose z hzR x hxR ?_).le
    grind [dist_eq_norm]
  have hnorm := norm_integral_le_of_norm_le_const hb
  rw [probReal_univ, mul_one] at hnorm
  have heq :  ∫ z, F z ∂circleMeasure x r  - F x =
      ∫ z, F z - F x ∂circleMeasure x r := by
    rw [integral_sub (integrable_continuous_circleMeasure hF ..) (by fun_prop),
      integral_const]
    simp
  grind

end DOZZ.Proofs
