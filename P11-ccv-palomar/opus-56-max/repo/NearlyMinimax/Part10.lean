module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part02
public import NearlyMinimax.Part03
public import NearlyMinimax.Part04
public import NearlyMinimax.Part08
public import NearlyMinimax.Part09

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
def finiteOrthantCutoff (A) (s : Fin q → ℝ) :=
  if ∑ j, s j ≤ A then Real.exp (∑ j, s j) else 0

def orthantSumCutoff [Fintype ι] (A) (z : ℝ × (ι → ℝ)) :=
  if z.1 + ∑ j, z.2 j ≤ A then Real.exp (z.1 + ∑ j, z.2 j) else 0

theorem finite_orthant_cutoff_integrable (hA : 0 ≤ A) :
    Integrable (finiteOrthantCutoff A) (exponentialOrthantMeasure (Fin q)) := by
  have hm : Measurable (finiteOrthantCutoff A : (Fin q → ℝ) → ℝ) := by
    exact Measurable.ite (by measurability)
      (by fun_prop) measurable_const
  apply (orthant_cube_indicator_integrable A _).mono' hm.aestronglyMeasurable
  rw [exponential_orthant_measure_eq_restrict]
  filter_upwards [ae_restrict_mem (by simp)] with s hs
  unfold finiteOrthantCutoff
  by_cases hsum : ∑ j, s j ≤ A
  · rw [ite_eq_left hsum, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    have hcube : s ∈ Icc 0 fun _ => A := by
      use hs
      intro j
      exact (Finset.single_le_sum (fun l _ => hs l) (Finset.mem_univ j)).trans hsum
    rw [Set.indicator_of_mem hcube]
    exact Real.exp_le_exp.mpr hsum
  · rw [ite_eq_right hsum, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _

def logScaleCutoff [Fintype ι] (A : ℝ) (t : ι → ℝ) : ℝ :=
  if ∑ j, Real.log (1 + t j) ≤ A then 1 else 0

theorem finite_log_scale_cutoff_integral (A) :
    ∫ t : Fin q → ℝ in Ici 0, logScaleCutoff A t =
      ∫ s : Fin q → ℝ, finiteOrthantCutoff A s ∂exponentialOrthantMeasure _ := by
  rw [integral_exponential_scale_change, exponential_orthant_measure_eq_restrict]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => (by
    classical
    have he : ∀ j : (Fin q), 1 + exponentialScaleMap s j = Real.exp (s j) := by
      intro j
      unfold exponentialScaleMap
      ring
    unfold logScaleCutoff
    simp_rw [he, Real.log_exp]
    split_ifs
    · rw [mul_one, ← Real.exp_sum]
    simp : (∏ j, Real.exp (s j)) * logScaleCutoff A (exponentialScaleMap s) =
    if ∑ j, s j ≤ A then Real.exp (∑ j, s j) else 0)

theorem log_scale_cutoff_integral_reindex [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (A) :
    ∫ t : ι → ℝ in Ici 0, logScaleCutoff A t =
      ∫ s : κ → ℝ in Ici 0, logScaleCutoff A s := by
  classical
  rw [← exponential_orthant_measure_eq_restrict, ← exponential_orthant_measure_eq_restrict]
  unfold exponentialOrthantMeasure
  rw [← (measurePreserving_piCongrLeft (fun _ => volume.restrict (Ici (0 : ℝ))) e).integral_comp']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    have hs := e.sum_comp fun j => Real.log (1 + MeasurableEquiv.piCongrLeft (fun _ => ℝ) e s j)
    simp [MeasurableEquiv.piCongrLeft_apply_apply] at hs
    grind [logScaleCutoff]

theorem log_scale_cutoff_integral_le_of_card [Fintype ι]
     (hcard : Fintype.card ι = m + 1) (hA : 0 ≤ A) :
    ∫ t : ι → ℝ in Ici 0, logScaleCutoff A t ≤ Real.exp A * A ^ m := by
  rw [log_scale_cutoff_integral_reindex (Fintype.equivFinOfCardEq hcard).symm,
    finite_log_scale_cutoff_integral]
  have orthant_cutoff_pair_integrable : Integrable (orthantSumCutoff A)
    ((volume.restrict (Ici 0)).prod (exponentialOrthantMeasure (Fin m))) := by
    have hp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => volume.restrict (Ici (0 : ℝ))) 0).symm
    convert (hp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding).mpr
      (finite_orthant_cutoff_integrable hA) using 1
    · funext z
      simp [finiteOrthantCutoff, orthantSumCutoff]
    rfl
  rw [(by
    unfold exponentialOrthantMeasure
    rw [← (measurePreserving_piFinSuccAbove
      (fun _ => volume.restrict _) 0).symm.integral_comp']
    simp [finiteOrthantCutoff, orthantSumCutoff] : ∫ s : Fin _ → ℝ, finiteOrthantCutoff A s ∂exponentialOrthantMeasure (Fin (m + 1)) =
    ∫ z : ℝ × (Fin m → ℝ), orthantSumCutoff A z
    ∂(volume.restrict (Ici 0)).prod (exponentialOrthantMeasure _)), integral_prod_symm _ (orthant_cutoff_pair_integrable)]
  have hdom : (fun s => ∫ v : ℝ in Ici 0, orthantSumCutoff A (v, s)) ≤ᵐ[
      exponentialOrthantMeasure _]
      (Icc (0 : Fin m → ℝ) fun _ => A).indicator fun _ => Real.exp A := by
    rw [exponential_orthant_measure_eq_restrict]
    filter_upwards [ae_restrict_mem (by simp)] with s hs
    change (∫ v : ℝ in Ici 0, if v + ∑ j, s j ≤ A then Real.exp _ else 0) ≤ _
    have orthant_cutoff_scalar_integral (S) : (∫ v : ℝ in Ici 0, if v + S ≤ A then Real.exp (v + S) else 0) =
      if S ≤ A then Real.exp A - Real.exp S else 0 := by
      have he : (fun v => if v + S ≤ A then Real.exp (v + S) else 0) =
          (Iic (A - S)).indicator fun v => Real.exp (v + S) := by
        grind [Set.indicator]
      rw [he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hs : Iic (A - S) ∩ Ici 0 = Icc 0 (A - S) := by grind
      rw [hs]
      by_cases h : S ≤ A
      · rw [ite_eq_left h]
        have hf : (fun v => Real.exp (v + S)) = fun v => Real.exp S * Real.exp v := by
          funext v
          rw [Real.exp_add]
          ring
        rw [hf, integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_exp, Real.exp_zero, mul_sub, ← Real.exp_add, mul_one]
        simp
      simp_all
    rw [orthant_cutoff_scalar_integral]
    by_cases hcube : s ∈ Icc 0 fun _ => A
    · rw [Set.indicator_of_mem hcube]
      split_ifs
      · linarith [Real.exp_nonneg (∑ j, s j)]
      positivity
    · rw [ite_eq_right (by
        intro hsum
        apply hcube
        use hs
        intro j
        exact (Finset.single_le_sum (fun l _ => hs l) (Finset.mem_univ j)).trans hsum), Set.indicator_of_notMem hcube]
  have h := integral_mono_ae (orthant_cutoff_pair_integrable).integral_prod_right
    (orthant_cube_indicator_integrable A _) hdom
  rw [orthant_cube_indicator_integral hA] at h
  simpa [mul_comm] using h

section
open MvPolynomial
abbrev GaussianPrimitiveIndex (d) := (Fin d × Fin d) × (Bool × Bool) × Bool
abbrev GaussianPrimitiveMark (d) := Covariate d × GaussianPrimitiveIndex d

def gaussianPrimitiveMeasure (d) : Measure (GaussianPrimitiveMark d) :=
  (standardGaussianPi d).prod Measure.count

def gaussianTrig (lam t) (Z x : Covariate d) (s : Bool) :=
  if s then Real.sin (gaussianPhase (fun l => Real.sqrt (2 * lam * t) * x l) Z)
  else Real.cos (gaussianPhase (fun l => Real.sqrt (2 * lam * t) * x l) Z)

theorem gaussianTrig_abs_le_one (lam t) (Z x : Covariate d) (s) :
    |gaussianTrig lam t Z x s| ≤ 1 := by
  cases s <;> simp [gaussianTrig]
  · exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

def gaussianAffinePolynomial (a : Fin d) (s : Bool) : MvPolynomial (Fin d) ℝ :=
  if s then C (-8) * X a else C 2

def gaussianAffineFactor (a) (s : Bool) (y : Covariate d) :=
  if s then 1 else y a / 2

def gaussianPrimitiveLeft (lam t) (e : GaussianPrimitiveMark d) (x) :=
  gaussianTrig lam t e.1 x e.2.2.2

def gaussianPrimitiveRight (lam t) (e : GaussianPrimitiveMark d) (y) :=
  gaussianTrig lam t e.1 y e.2.2.2 *
    gaussianAffineFactor e.2.1.1 e.2.2.1.1 y * gaussianAffineFactor e.2.1.2 e.2.2.1.2 y

def gaussianPrimitiveAmplitude (lam) (e : GaussianPrimitiveMark d)
    (β β') :=
  lam / 2 * gaussianHermite e.2.1.1 e.2.1.2 e.1 *
    (gaussianAffinePolynomial e.2.1.1 e.2.2.1.1).coeff β *
      (gaussianAffinePolynomial e.2.1.2 e.2.2.1.2).coeff β'

theorem gaussianPrimitiveAmplitude_slice_integrable (lam β β' h) :
    Integrable (fun Z => gaussianPrimitiveAmplitude lam (Z, h) β β') (standardGaussianPi d) := by
  change Integrable (fun Z => lam / 2 * gaussianHermite h.1.1 h.1.2 Z *
    (gaussianAffinePolynomial h.1.1 h.2.1.1).coeff β *
    (gaussianAffinePolynomial h.1.2 h.2.1.2).coeff β') _
  exact (((gaussianHermite_integrable h.1.1 h.1.2).const_mul _).mul_const _).mul_const _

theorem gaussianPrimitive_observable_integrable (lam t x y β β') :
    Integrable (fun e => gaussianPrimitiveLeft lam t e x *
      gaussianPrimitiveRight lam t e y * gaussianPrimitiveAmplitude lam e β β')
      (gaussianPrimitiveMeasure d) := by
  let L := ∑ h : GaussianPrimitiveIndex d,
    |gaussianAffineFactor h.1.1 h.2.1.1 y * gaussianAffineFactor h.1.2 h.2.1.2 y|
  have hm : Measurable fun e =>
      gaussianPrimitiveLeft lam t e x * gaussianPrimitiveRight lam t e y :=
    ((by
      apply measurable_from_prod_countable_left
      intro h
      change Measurable fun Z => gaussianTrig lam t Z x h.2.2
      cases h.2.2 <;> simp [gaussianTrig] <;>
        unfold gaussianPhase <;> fun_prop : Measurable fun e : GaussianPrimitiveMark d => gaussianPrimitiveLeft lam t e x)).mul ((by
          apply measurable_from_prod_countable_left
          intro h
          unfold gaussianPrimitiveRight
          dsimp
          have hm : Measurable fun Z => gaussianTrig lam t Z y h.2.2 := by
            cases h.2.2 <;> simp [gaussianTrig] <;>
              unfold gaussianPhase <;> fun_prop
          fun_prop))
  have hb e :
      ‖gaussianPrimitiveLeft lam t e x * gaussianPrimitiveRight lam t e y‖ ≤ L := by
    unfold gaussianPrimitiveLeft gaussianPrimitiveRight
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hl : |gaussianAffineFactor e.2.1.1 e.2.2.1.1 y| *
        |gaussianAffineFactor e.2.1.2 e.2.2.1.2 y| ≤ L := by
      rw [← abs_mul]
      exact Finset.single_le_sum (fun h _ => abs_nonneg
        (gaussianAffineFactor h.1.1 h.2.1.1 y * gaussianAffineFactor h.1.2 h.2.1.2 y))
        (Finset.mem_univ e.2)
    calc
      _ = |gaussianTrig lam t e.1 x e.2.2.2| * |gaussianTrig lam t e.1 y e.2.2.2| *
          (|gaussianAffineFactor e.2.1.1 e.2.2.1.1 y| * |gaussianAffineFactor e.2.1.2 e.2.2.1.2 y|) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul (gaussianTrig_abs_le_one lam t e.1 x e.2.2.2)
      (gaussianTrig_abs_le_one lam t e.1 y e.2.2.2) (abs_nonneg _) (by norm_num)) (by positivity)).trans
        (by linarith)
  have gaussianPrimitiveAmplitude_integrable : Integrable (fun e => gaussianPrimitiveAmplitude lam e β β')
    (gaussianPrimitiveMeasure d) := joint_finite_integrable _ _
      (fun h => ((by
        apply measurable_from_prod_countable_left
        intro h
        unfold gaussianPrimitiveAmplitude
        dsimp
        have hm : Measurable fun Z => gaussianHermite h.1.1 h.1.2 Z :=
          measurable_const.sub (by fun_prop)
        fun_prop : Measurable fun e : GaussianPrimitiveMark d => gaussianPrimitiveAmplitude lam e β β')).comp
        (measurable_id.prodMk measurable_const))
      (gaussianPrimitiveAmplitude_slice_integrable lam β β')
  have hi := (gaussianPrimitiveAmplitude_integrable).mul_bdd hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  grind

/-- Exact coefficientwise positive separated representation of the original
G_t affine covariance. All Fourier, Fubini, and coefficient identities are
derived from the actual Gaussian product law. -/
theorem gaussianPrimitive_separated_exact (lam t) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (x y β β') :
    t * lam ^ 2 * Real.exp (-(t * lam * spatialSquaredDistance x y)) *
      (spatialCardinalAffine x y).coeff β * (spatialCardinalAffine x y).coeff β' =
      ∫ e, gaussianPrimitiveLeft lam t e x * gaussianPrimitiveRight lam t e y *
        gaussianPrimitiveAmplitude lam e β β' ∂gaussianPrimitiveMeasure d := by
  rw [gaussianPrimitiveMeasure, integral_prod _ (gaussianPrimitive_observable_integrable lam t x y β β')]
  have gaussianPrimitive_finite_action (Z) : ∑ h : GaussianPrimitiveIndex d,
    gaussianPrimitiveLeft lam t (Z, h) x * gaussianPrimitiveRight lam t (Z, h) y *
      gaussianPrimitiveAmplitude lam (Z, h) β β' =
    lam / 2 * ∑ a : Fin d, ∑ b : Fin d,
      gaussianHermite a b Z *
        (∑ s : Bool, gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β) *
        (∑ s : Bool, gaussianAffineFactor b s y * (gaussianAffinePolynomial b s).coeff β') *
        Real.cos (gaussianPhase (gaussianSpatialFrequency lam t x y) Z) := by
    classical
    simp only [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hphase s s' :
        ∑ p : Bool, gaussianPrimitiveLeft lam t (Z, ((a, b), ((s, s'), p))) x *
          gaussianPrimitiveRight lam t (Z, ((a, b), ((s, s'), p))) y *
            gaussianPrimitiveAmplitude lam (Z, ((a, b), ((s, s'), p))) β β' =
        lam / 2 * gaussianHermite a b Z * Real.cos
          (gaussianPhase (gaussianSpatialFrequency lam t x y) Z) *
            gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β *
            gaussianAffineFactor b s' y * (gaussianAffinePolynomial b s').coeff β' := by
      rw [(by
        have he : gaussianPhase (gaussianSpatialFrequency lam t x y) Z =
            gaussianPhase (fun l => Real.sqrt (2 * lam * t) * y l) Z -
            gaussianPhase (fun l => Real.sqrt (2 * lam * t) * x l) Z := by
          simp [gaussianPhase, gaussianSpatialFrequency]
          rw [← Finset.sum_sub_distrib]
          grind
        rw [he, Real.cos_sub]
        simp [gaussianTrig]
        ring : Real.cos (gaussianPhase (gaussianSpatialFrequency lam t x y) Z) =
        ∑ s : Bool, gaussianTrig lam t Z x s * gaussianTrig lam t Z y s)]
      simp only [Finset.mul_sum, Finset.sum_mul]
      grind [gaussianPrimitiveLeft, gaussianPrimitiveRight, gaussianPrimitiveAmplitude]
    simp_rw [hphase]
    have he := Fintype.sum_mul_sum
      (fun s => gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β)
      fun s' => gaussianAffineFactor b s' y * (gaussianAffinePolynomial b s').coeff β'
    calc
      _ = (lam / 2 * gaussianHermite a b Z * Real.cos
          (gaussianPhase (gaussianSpatialFrequency lam t x y) Z)) *
          (∑ s : Bool, ∑ s' : Bool,
            (gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β) *
            (gaussianAffineFactor b s' y * (gaussianAffinePolynomial b s').coeff β')) := by
        simp only [Finset.mul_sum]
        ring
      _ = _ := by grind
  simp only [integral_count, gaussianPrimitive_finite_action]
  let va := fun a => ∑ s : Bool, gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β
  let vb := fun b => ∑ s : Bool, gaussianAffineFactor b s y * (gaussianAffinePolynomial b s).coeff β'
  have hi a b : Integrable (fun Z => gaussianHermite a b Z * va a * vb b *
      Real.cos (gaussianPhase (gaussianSpatialFrequency lam t x y) Z)) (standardGaussianPi d) := by
    have hm : Measurable fun Z => Real.cos
        (gaussianPhase (gaussianSpatialFrequency lam t x y) Z) := by
      unfold gaussianPhase
      fun_prop
    exact (((gaussianHermite_integrable a b).mul_const _).mul_const _).mul_bdd
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun Z => by
        simpa using abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  change _ = ∫ Z, lam / 2 * ∑ a : Fin d, ∑ b : Fin d,
    gaussianHermite a b Z * va a * vb b * Real.cos
      _ ∂standardGaussianPi d
  rw [integral_const_mul, integral_finsetSum _ (by fun_prop)]
  simp_rw [integral_finsetSum _ fun b _ => hi _ b]
  have spatialCardinalAffine_gaussian_coeff (β) : (spatialCardinalAffine x y).coeff β =
    ∑ a : Fin d, (y a - x a) *
      ∑ s : Bool, gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β := by
    rw [(by
      unfold spatialCardinalAffine
      simp only [Fintype.sum_bool, gaussianAffineFactor, gaussianAffinePolynomial,
        Bool.false_eq_true, ite_false, ite_true]
      grind : spatialCardinalAffine x y =
      ∑ a : Fin d, C (y a - x a) *
        ∑ s : Bool, C (gaussianAffineFactor a s y) * gaussianAffinePolynomial a s)]
    simp only [coeff_sum, coeff_C_mul]
  rw [spatialCardinalAffine_gaussian_coeff, spatialCardinalAffine_gaussian_coeff]
  have gaussianAffine_coefficient_bilinear : t * lam ^ 2 * Real.exp (-(t * lam * spatialSquaredDistance x y)) *
    (∑ a, (y a - x a) * va a) * ∑ b, (y b - x b) * vb b =
    lam / 2 * ∑ a : Fin d, ∑ b : Fin d,
      ∫ Z, gaussianHermite a b Z * va a * vb b *
        Real.cos (gaussianPhase (gaussianSpatialFrequency lam t x y) Z) ∂standardGaussianPi d := by
    simp_rw [standardGaussian_hermite_cos_integral_const,
      (by
        unfold gaussianSpatialFrequency spatialSquaredDistance
        simp_rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * t)]
        rw [Finset.mul_sum] : ∑ l, gaussianSpatialFrequency lam t x y l ^ 2 =
        2 * lam * t * spatialSquaredDistance x y)]
    unfold gaussianSpatialFrequency
    simp [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * t)
    grind
  exact gaussianAffine_coefficient_bilinear

end

section
open MvPolynomial
def gaussianAffineExponent (a : Fin d) (s : Bool) :=
  if s then Finsupp.single a 1 else 0

def gaussianAffineCoefficient (s : Bool) : ℝ := if s then -8 else 2

theorem gaussianAffinePolynomial_monomial (a : Fin d) (s) :
    gaussianAffinePolynomial a s =
      monomial (gaussianAffineExponent a s) (gaussianAffineCoefficient s) := by
  cases s <;> simp only [gaussianAffinePolynomial, gaussianAffineExponent, gaussianAffineCoefficient,
    Bool.false_eq_true, ite_false, ite_true, C_apply, X, monomial_mul_monomial,
    zero_add, mul_one]

def gaussianPolynomialProduct [Fintype κ]
    (a : κ → Fin d) (s : κ → Bool) := ∏ i, gaussianAffinePolynomial (a i) (s i)

theorem gaussianAffineCoefficient_abs_le_eight (s) : |gaussianAffineCoefficient s| ≤ 8 := by
  cases s <;> norm_num [gaussianAffineCoefficient]

theorem gaussianPolynomialProduct_frame_cost [Fintype κ]
    (a) (s : κ → Bool) :
    ∑ β : HighFrameIndex d D, |highFrameCoefficients (gaussianPolynomialProduct a s) β| ≤
      8 ^ Fintype.card κ := by
  classical
  have hinj : Function.Injective fun β : HighFrameIndex d D => polynomialBoxExponent β.val := fun β β' h => Subtype.ext (polynomial_box_exponent_injective h)
  rw [(by
    unfold gaussianPolynomialProduct
    simp_rw [gaussianAffinePolynomial_monomial]
    exact (monomial_sum_prod _ _ _).symm : gaussianPolynomialProduct a s =
    monomial (∑ i, gaussianAffineExponent (a i) (s i)) (∏ i, gaussianAffineCoefficient (s i)))]
  have he (β : HighFrameIndex d D) :
      |highFrameCoefficients (monomial (∑ i, gaussianAffineExponent (a i) (s i))
        (∏ i, gaussianAffineCoefficient (s i))) β| =
      |∏ i, gaussianAffineCoefficient (s i)| *
        if ∑ i, gaussianAffineExponent (a i) (s i) = polynomialBoxExponent β.val then 1 else 0 := by
    simp only [highFrameCoefficients, coeff_monomial]
    grind
  simp_rw [he]
  rw [← Finset.mul_sum]
  have finite_injective_indicator_sum_le_one (f : (HighFrameIndex d D) → (Fin d →₀ ℕ)) (hf : Function.Injective f) (x) : (∑ i, if x = f i then (1 : ℝ) else 0) ≤ 1 := by
    classical
    by_cases hx : ∃ i, f i = x
    · obtain ⟨i, hi⟩ := hx
      have he j : x = f j ↔ j = i := by
        grind
      simp_rw [he]
      simp
    · have he j : x ≠ f j := by grind
      simp_all
  have h := finite_injective_indicator_sum_le_one _ hinj (∑ i, gaussianAffineExponent (a i) (s i))
  calc
    _ ≤ |∏ i, gaussianAffineCoefficient _| * 1 := by gcongr
    _ ≤ _ := by simpa using (by
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _i : κ, (8 : ℝ) := Finset.prod_le_prod₀ (by simp)
          (by simp [gaussianAffineCoefficient_abs_le_eight])
        _ = _ := by simp)

end

section
open MvPolynomial
instance gaussianPrimitiveMeasure_isFinite (d : ℕ) : IsFiniteMeasure (gaussianPrimitiveMeasure d) :=
  by
  unfold gaussianPrimitiveMeasure
  infer_instance

def gaussianPrimitiveScalar (d lam) (e : GaussianPrimitiveMark d) :=
  lam / 2 * gaussianHermite e.2.1.1 e.2.1.2 e.1

theorem gaussianPrimitiveScalar_measurable (d lam) :
    Measurable (gaussianPrimitiveScalar d lam) := by
  apply measurable_from_prod_countable_left
  intro h
  change Measurable fun Z => lam / 2 * gaussianHermite h.1.1 h.1.2 Z
  have hm : Measurable fun Z => gaussianHermite h.1.1 h.1.2 Z :=
    measurable_const.sub (by fun_prop)
  fun_prop

theorem gaussianPrimitiveScalar_slice_integrable (d lam h) :
    Integrable (fun Z => gaussianPrimitiveScalar d lam (Z, h)) (standardGaussianPi d) := (gaussianHermite_integrable h.1.1 h.1.2).const_mul _

abbrev GaussianTensorMark (κ : Type*) (d) := κ → GaussianPrimitiveMark d

def gaussianTensorMeasure (κ) [Fintype κ] (d) : Measure (GaussianTensorMark κ d) :=
  Measure.pi fun _ => gaussianPrimitiveMeasure d

def gaussianTensorScalar [Fintype κ] (lam) (e : GaussianTensorMark κ d) :=
  ∏ i, gaussianPrimitiveScalar d lam (e i)

def gaussianTensorLeftPolynomial [Fintype κ] (e : GaussianTensorMark κ d) :=
  gaussianPolynomialProduct (fun i => (e i).2.1.1) fun i => (e i).2.2.1.1

def gaussianTensorRightPolynomial [Fintype κ] (e : GaussianTensorMark κ d) :=
  gaussianPolynomialProduct (fun i => (e i).2.1.2) fun i => (e i).2.2.1.2

def gaussianTensorFrameAmplitude [Fintype κ] (lam)
    (e : GaussianTensorMark κ d) (β β' : HighFrameIndex d D) :=
  gaussianTensorScalar lam e * highFrameCoefficients (gaussianTensorLeftPolynomial e) β *
    highFrameCoefficients (gaussianTensorRightPolynomial e) β'

theorem gaussianTensorMeasure_finite (κ) [Fintype κ] (d) :
    IsFiniteMeasure (gaussianTensorMeasure κ d) := by
  unfold gaussianTensorMeasure
  infer_instance

theorem gaussianPrimitiveScalar_integrable (d lam) :
    Integrable (gaussianPrimitiveScalar d lam) (gaussianPrimitiveMeasure d) :=
  joint_finite_integrable _ _
    (fun h => (gaussianPrimitiveScalar_measurable d lam).comp (measurable_id.prodMk measurable_const))
    (gaussianPrimitiveScalar_slice_integrable d lam)

theorem gaussianTensorScalar_integrable [Fintype κ] (lam) :
    Integrable (gaussianTensorScalar lam) (gaussianTensorMeasure κ d) :=
  Integrable.fintype_prod (by simp [gaussianPrimitiveScalar_integrable])

theorem gaussianTensorPolynomial_coeff_measurable [Fintype κ]
    (a : GaussianPrimitiveIndex d → Fin d) (s : GaussianPrimitiveIndex d → Bool) (β) :
    Measurable fun e : GaussianTensorMark κ d =>
      (gaussianPolynomialProduct (fun i => a (e i).2) fun i => s (e i).2).coeff β := by
  have hf : Measurable fun h : κ → GaussianPrimitiveIndex d =>
      (gaussianPolynomialProduct (fun i => a (h i)) fun i => s (h i)).coeff β := measurable_of_countable _
  exact hf.comp (by fun_prop)

theorem gaussianTensorFrameAmplitude_measurable [Fintype κ] (lam)
    (β β' : HighFrameIndex d D) :
    Measurable fun e : GaussianTensorMark κ d => gaussianTensorFrameAmplitude lam e β β' := (((Finset.measurable_fun_prod _ fun i _ =>
        (gaussianPrimitiveScalar_measurable d lam).comp (measurable_pi_apply i))).mul (gaussianTensorPolynomial_coeff_measurable (κ := κ)
    (fun h => h.1.1) (fun h => h.2.1.1) (polynomialBoxExponent β.val))).mul (gaussianTensorPolynomial_coeff_measurable (κ := κ)
    (fun h => h.1.2) (fun h => h.2.1.2) (polynomialBoxExponent β'.val))

theorem gaussianTensorFrameAmplitude_cost_bound [Fintype κ] (lam)
    (e : GaussianTensorMark κ d) :
    separatedMatrixCost (gaussianTensorFrameAmplitude (D := D) lam) e ≤
      |gaussianTensorScalar lam e| * 8 ^ (2 * Fintype.card κ) := by
  have gaussianPolynomialProduct_rankone_cost (a) (s : κ → Bool) (b) (s' : κ → Bool) (c) : ∑ β : HighFrameIndex d D, ∑ β' : HighFrameIndex d D,
    |c * highFrameCoefficients (gaussianPolynomialProduct a s) β *
      highFrameCoefficients (gaussianPolynomialProduct b s') β'| ≤
    |c| * 8 ^ (Fintype.card κ + Fintype.card κ) := by
    have he : ∑ β : HighFrameIndex d D, ∑ β' : HighFrameIndex d D,
        |c * highFrameCoefficients (gaussianPolynomialProduct a s) β *
          highFrameCoefficients (gaussianPolynomialProduct b s') β'| =
        |c| * (∑ β : HighFrameIndex d D, |highFrameCoefficients (gaussianPolynomialProduct a s) β|) *
        ∑ β' : HighFrameIndex d D, |highFrameCoefficients (gaussianPolynomialProduct b s') β'| := by
      simp [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [he, pow_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    exact mul_le_mul (gaussianPolynomialProduct_frame_cost a s)
      (gaussianPolynomialProduct_frame_cost b s')
      (by positivity) (by positivity)
  have h := gaussianPolynomialProduct_rankone_cost
    (fun i => (e i).2.1.1) (fun i => (e i).2.2.1.1)
    (fun i => (e i).2.1.2) (fun i => (e i).2.2.1.2) (gaussianTensorScalar lam e)
  grind [separatedMatrixCost, gaussianTensorFrameAmplitude, gaussianTensorLeftPolynomial, gaussianTensorRightPolynomial]

theorem gaussianTensorFrameAmplitude_cost_integrable [Fintype κ] (lam) :
    Integrable (separatedMatrixCost (gaussianTensorFrameAmplitude (D := D) lam))
      (gaussianTensorMeasure κ d) := by
  apply ((gaussianTensorScalar_integrable lam).abs.mul_const
    _).mono'
    ((Finset.measurable_fun_sum _ fun β _ => Finset.measurable_fun_sum _
        fun β' _ => (gaussianTensorFrameAmplitude_measurable lam β β').abs)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro e
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg
    (fun β _ => by positivity))]
  exact gaussianTensorFrameAmplitude_cost_bound lam e

def gaussianTensorAmplitude [Fintype κ] (lam)
    (e : GaussianTensorMark κ d) (β β') :=
  gaussianTensorScalar lam e * (gaussianTensorLeftPolynomial e).coeff β *
    (gaussianTensorRightPolynomial e).coeff β'

def gaussianTensorObservable [Fintype κ] (lam) (t : κ → ℝ)
    (x y : κ → Covariate d) (e : GaussianTensorMark κ d) :=
  ∏ i, gaussianPrimitiveLeft lam (t i) (e i) (x i) * gaussianPrimitiveRight lam (t i) (e i) (y i)

def realMatrixSymmetrize {I : Type*} (A : I → I → ℝ) (i j) := (A i j + A j i) / 2

theorem separatedMatrixCost_symmetrize_le {E I } [Fintype I] [DecidableEq I]
    (A : E → I → I → ℝ) (e) :
    separatedMatrixCost (fun e => realMatrixSymmetrize (A e)) e ≤ separatedMatrixCost A e := by
  have hp i j : |realMatrixSymmetrize (A e) i j| ≤ (|A e i j| + |A e j i|) / 2 := by
    grind [realMatrixSymmetrize]
  calc
    _ ≤ ∑ i : I, ∑ j : I, (|A e i j| + |A e j i|) / 2 := Finset.sum_le_sum
      fun i _ => Finset.sum_le_sum (by grind)
    _ = _ := by
      simp [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => |A e j i|)]
      unfold separatedMatrixCost
      ring

def gaussianTensorSymmetricAmplitude [Fintype κ] (lam : ℝ)
    (e : GaussianTensorMark κ d) : HighFrameIndex d D → HighFrameIndex d D → ℝ :=
  realMatrixSymmetrize (gaussianTensorFrameAmplitude lam e)

theorem gaussianTensorSymmetricAmplitude_measurable [Fintype κ] (lam)
    (β β' : HighFrameIndex d D) :
    Measurable fun e : GaussianTensorMark κ d => gaussianTensorSymmetricAmplitude lam e β β' :=
  ((gaussianTensorFrameAmplitude_measurable lam β β').add
    (gaussianTensorFrameAmplitude_measurable lam β' β)).div_const 2

theorem gaussianTensorSymmetricAmplitude_cost_integrable [Fintype κ] (lam) :
    Integrable (separatedMatrixCost (gaussianTensorSymmetricAmplitude (D := D) lam))
      (gaussianTensorMeasure κ d) := by
  apply (gaussianTensorFrameAmplitude_cost_integrable lam).mono'
    (Finset.measurable_fun_sum _ fun β _ => Finset.measurable_fun_sum _
      fun β' _ => (gaussianTensorSymmetricAmplitude_measurable lam β β').abs).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro e
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg
    (fun β _ => by positivity))]
  exact separatedMatrixCost_symmetrize_le _ e

end

section
open MvPolynomial
variable {σ E F : Type*} [DecidableEq σ] [MeasurableSpace E] [MeasurableSpace F]

def polynomialPairMoment (w : E → ℝ) (P P' : E → MvPolynomial σ ℝ)
    (β β' e) := w e * (P e).coeff β * (P' e).coeff β'

theorem polynomialPairMoment_mul_expansion
    (w v P P' Q Q') (β β' : σ →₀ ℕ) (z) :
    polynomialPairMoment (fun z : E × F => w z.1 * v z.2)
      (fun z => P z.1 * Q z.2) (fun z => P' z.1 * Q' z.2) β β' z =
      ∑ b ∈ _root_.Finset.HasAntidiagonal.antidiagonal β,
        ∑ b' ∈ _root_.Finset.HasAntidiagonal.antidiagonal β',
        polynomialPairMoment w P P' b.1 b'.1 z.1 *
          polynomialPairMoment v Q Q' b.2 b'.2 z.2 := by
  unfold polynomialPairMoment
  rw [coeff_mul, coeff_mul]
  simp [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  grind

theorem polynomialPairMoment_product_integrable
    (μ ν) [SigmaFinite μ] [SigmaFinite ν]
    (w v P P' Q Q')
    (hP : ∀ β β', Integrable (polynomialPairMoment w P P' β β') μ)
    (hQ : ∀ β β', Integrable (polynomialPairMoment v Q Q' β β') ν)
    (β β' : σ →₀ ℕ) :
    Integrable (polynomialPairMoment (fun z : E × F => w z.1 * v z.2)
      (fun z => P z.1 * Q z.2) (fun z => P' z.1 * Q' z.2) β β') (μ.prod ν) := by
  change Integrable (fun z => polynomialPairMoment
    (fun z : E × F => w z.1 * v z.2) _
    _ β β' z) _
  simp_rw [polynomialPairMoment_mul_expansion]
  fun_prop

theorem polynomialPairMoment_product_integral
    (μ ν) [SigmaFinite μ] [SigmaFinite ν]
    (w v) (P P' : E → MvPolynomial σ ℝ)
    (Q Q')
    (hP : ∀ β β', Integrable (polynomialPairMoment w P P' β β') μ)
    (hQ : ∀ β β', Integrable (polynomialPairMoment v Q Q' β β') ν)
    (p p' q q' : MvPolynomial σ ℝ) (a b)
    (hEP : ∀ β β', ∫ e, polynomialPairMoment w P P' β β' e ∂μ =
      a * p.coeff β * p'.coeff β')
    (hEQ : ∀ β β', ∫ e, polynomialPairMoment v Q Q' β β' e ∂ν =
      b * q.coeff β * q'.coeff β') (β β') :
    ∫ z, polynomialPairMoment (fun z : E × F => w z.1 * v z.2)
      (fun z => P z.1 * Q z.2) (fun z => P' z.1 * Q' z.2) β β' z ∂μ.prod ν =
      a * b * (p * q).coeff β * (p' * q').coeff β' := by
  simp_rw [polynomialPairMoment_mul_expansion]
  rw [integral_finsetSum _ (by fun_prop)]
  simp_rw [integral_finsetSum _ fun (c' : (σ →₀ ℕ) × (σ →₀ ℕ)) _ =>
    (hP _ c'.1).mul_prod (hQ _ c'.2), integral_prod_mul, hEP, hEQ]
  rw [coeff_mul, coeff_mul]
  simp [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  grind

def tensorPolynomialPairMoment (w : Fin n → E → ℝ)
    (P P' : Fin n → E → MvPolynomial σ ℝ) (β β')
    (e : Fin n → E) :=
  (∏ j, w j (e j)) * (∏ j, P j (e j)).coeff β * (∏ j, P' j (e j)).coeff β'

theorem tensorPolynomialPairMoment_fin
    (μ) [SigmaFinite μ] (n w) (P P' : Fin n → E → MvPolynomial σ ℝ)
    (p p' : Fin n → MvPolynomial σ ℝ) (a : Fin n → ℝ)
    (hi : ∀ j β β', Integrable (polynomialPairMoment (w j) (P j) (P' j) β β') μ)
    (he : ∀ j β β', ∫ e, polynomialPairMoment (w j) (P j) (P' j) β β' e ∂μ =
      a j * (p j).coeff β * (p' j).coeff β') :
    ∀ β β', Integrable (tensorPolynomialPairMoment w P P' β β') (Measure.pi fun _ => μ) ∧
      ∫ e, tensorPolynomialPairMoment w P P' β β' e ∂Measure.pi (fun _ => μ) =
        (∏ j, a j) * (∏ j, p j).coeff β * (∏ j, p' j).coeff β' := by
  induction n with
  | zero =>
    have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μ) := by
      constructor
      simp
    simp [tensorPolynomialPairMoment]
  | succ n ih =>
    intro β β'
    let W (x : Fin n → E) := ∏ j, w j.succ (x j)
    let Q (x : Fin n → E) := ∏ j, P j.succ (x j)
    let Q' (x : Fin n → E) := ∏ j, P' j.succ (x j)
    have htail := ih _ _ (fun j => P' j.succ)
      (fun j => p j.succ) (fun j => p' j.succ) (fun j => a j.succ)
      (by fun_prop) (by grind)
    have hiTail := fun b b' => (htail b b').1
    have heTail := fun b b' => (htail b b').2
    let G := polynomialPairMoment (fun z : E × (Fin n → E) => w 0 z.1 * W z.2)
      (fun z => P 0 z.1 * Q z.2) (fun z => P' 0 z.1 * Q' z.2) β β'
    have hGi :=
      polynomialPairMoment_product_integrable μ _ _ W _ _ Q Q'
        (hi 0) hiTail β β'
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hcomp : tensorPolynomialPairMoment w P P' β β' ∘
        (MeasurableEquiv.piFinSuccAbove _ 0).symm = G := by
      funext z
      simp [tensorPolynomialPairMoment, Fin.prod_univ_succ, G, W, Q, Q', polynomialPairMoment]
    constructor
    · rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      measurability
    · rw [← hmp.integral_comp']
      change ∫ x, (tensorPolynomialPairMoment w P P' β β' ∘
        (MeasurableEquiv.piFinSuccAbove _ 0).symm) x
        ∂μ.prod _ = _
      rw [hcomp, polynomialPairMoment_product_integral μ _ _ W _ _ Q Q'
        (hi 0) hiTail _ _ _ _
        _ _ (he 0) heTail β β']
      simp [Fin.prod_univ_succ]

def tensorPolynomialPairMoment_fintype [Fintype κ]
    (w : κ → E → ℝ) (P P' : κ → E → MvPolynomial σ ℝ)
    (β β') (e : κ → E) :=
  (∏ j, w j (e j)) * (∏ j, P j (e j)).coeff β * (∏ j, P' j (e j)).coeff β'

theorem tensorPolynomialPairMoment_fintype_integral [Fintype κ]
    (μ) [SigmaFinite μ]
    (w) (P P' : κ → E → MvPolynomial σ ℝ)
    (p p' : κ → MvPolynomial σ ℝ) (a : κ → ℝ)
    (hi : ∀ j β β', Integrable (polynomialPairMoment (w j) (P j) (P' j) β β') μ)
    (he : ∀ j β β', ∫ e, polynomialPairMoment (w j) (P j) (P' j) β β' e ∂μ =
      a j * (p j).coeff β * (p' j).coeff β') (β β') :
    Integrable (tensorPolynomialPairMoment_fintype w P P' β β') (Measure.pi fun _ => μ) ∧
      ∫ e, tensorPolynomialPairMoment_fintype w P P' β β' e ∂Measure.pi (fun _ => μ) =
        (∏ j, a j) * (∏ j, p j).coeff β * (∏ j, p' j).coeff β' := by
  classical
  let e := (Fintype.equivFin κ).symm
  have h := tensorPolynomialPairMoment_fin μ _
    _ _ (fun j => P' (e j))
    (fun j => p (e j)) (fun j => p' (e j)) (fun j => a (e j))
    (by fun_prop) (by grind) β β'
  have hmp := measurePreserving_piCongrLeft (fun _ => μ) e
  have hcomp : tensorPolynomialPairMoment_fintype w P P' β β' ∘
      MeasurableEquiv.piCongrLeft _ e =
      tensorPolynomialPairMoment (fun j => w (e j)) (fun j => P (e j))
        (fun j => P' (e j)) β β' := by
    funext x
    simp only [Function.comp_def, tensorPolynomialPairMoment_fintype,
      tensorPolynomialPairMoment, ← e.prod_comp, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply]
  constructor
  · rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), hcomp]
    measurability
  · rw [← hmp.integral_comp']
    change ∫ x, (tensorPolynomialPairMoment_fintype w P P' β β' ∘
      MeasurableEquiv.piCongrLeft _ e) x
      ∂Measure.pi _ = _
    rw [hcomp, h.2]
    simp only [e.prod_comp]
end

section
open MvPolynomial

theorem spatial_cardinal_scale_product (i lam)
    (U : Fin n → Covariate d) (t) :
    spatialCardinalScale lam (spatialScaleExtend i t) U i =
      ∏ j : SpatialScaleIndex i, t j * lam ^ 2 *
        Real.exp (-(t j * lam * spatialSquaredDistance (U i) (U j.val))) := by
  unfold spatialCardinalScale
  rw [Finset.prod_subtype (p := fun j => j ≠ i) _
    (by simp) _]
  apply Finset.prod_congr rfl
  grind [spatialScaleExtend]

/-- Tensorization of the actual primitive Gaussian coefficient moments. -/
theorem gaussian_tensor_cardinal_moments [Fintype κ]
    (lam) (hlam : 0 ≤ lam) (t) (ht : ∀ j, 0 ≤ t j)
    (x y β β') :
    Integrable (fun e => gaussianTensorObservable lam t x y e *
      gaussianTensorAmplitude lam e β β') (gaussianTensorMeasure κ d) ∧
      ∫ e, gaussianTensorObservable lam t x y e * gaussianTensorAmplitude lam e β β'
        ∂gaussianTensorMeasure κ d =
        (∏ j, t j * lam ^ 2 * Real.exp (-(t j * lam * spatialSquaredDistance (x j) (y j)))) *
          (∏ j, spatialCardinalAffine (x j) (y j)).coeff β *
          (∏ j, spatialCardinalAffine (x j) (y j)).coeff β' := by
  let w := fun j e =>
    gaussianPrimitiveLeft lam (t j) e (x j) * gaussianPrimitiveRight lam (t j) e (y j) *
      gaussianPrimitiveScalar d lam e
  let P := fun (_j : κ) (e : GaussianPrimitiveMark d) => gaussianAffinePolynomial e.2.1.1 e.2.2.1.1
  let P' := fun (_j : κ) (e : GaussianPrimitiveMark d) => gaussianAffinePolynomial e.2.1.2 e.2.2.1.2
  let p := fun j => spatialCardinalAffine (x j) (y j)
  let a := fun j => t j * lam ^ 2 * Real.exp (-(t j * lam * spatialSquaredDistance (x j) (y j)))
  have hpair j b b' :
      polynomialPairMoment (w j) (P j) (P' j) b b' =
        fun e => gaussianPrimitiveLeft lam (t j) e (x j) * gaussianPrimitiveRight lam (t j) e (y j) *
          gaussianPrimitiveAmplitude lam e b b' := by
    grind [polynomialPairMoment, gaussianPrimitiveAmplitude, gaussianPrimitiveScalar]
  have hi j b b' :
      Integrable (polynomialPairMoment (w j) (P j) (P' j) b b') (gaussianPrimitiveMeasure d) := by
    rw [hpair]
    exact gaussianPrimitive_observable_integrable lam _ _ _ b b'
  have he j b b' :
      ∫ e, polynomialPairMoment (w j) (P j) (P' j) b b' e ∂gaussianPrimitiveMeasure d =
        a j * (p j).coeff b * (p j).coeff b' := by
    rw [hpair]
    exact (gaussianPrimitive_separated_exact lam _ hlam (ht j) _ _ b b').symm
  have h := tensorPolynomialPairMoment_fintype_integral _
    w P P' p p a hi he β β'
  have hfun : tensorPolynomialPairMoment_fintype w P P' β β' =
      fun e => gaussianTensorObservable lam t x y e *
        gaussianTensorAmplitude lam e β β' := by
    funext e
    unfold tensorPolynomialPairMoment_fintype gaussianTensorObservable gaussianTensorAmplitude
      gaussianTensorScalar gaussianTensorLeftPolynomial gaussianTensorRightPolynomial gaussianPolynomialProduct
    rw [Finset.prod_mul_distrib]
    ring
  aesop

/-- Genuine scale-and-Gaussian mark space for a fixed cardinal center. -/
abbrev CenteredCardinalMark (d n) (i : Fin n) :=
  SpatialScaleVector i × GaussianTensorMark (SpatialScaleIndex i) d

def centeredCardinalMeasure (i d) (T : ℝ) :
    Measure (CenteredCardinalMark d n i) :=
  (spatialScaleMeasure i T).prod (gaussianTensorMeasure _ d)

def centeredCardinalAmplitude (i) (lam : ℝ)
    (z : CenteredCardinalMark d n i) : HighFrameIndex d D → HighFrameIndex d D → ℝ :=
  gaussianTensorSymmetricAmplitude lam z.2

/-- Each observation receives one bounded spatial factor. The distinguished
observation receives the product of the left factors. -/
def centeredCardinalFactor (i lam)
    (z : CenteredCardinalMark d n i) (l x) :=
  if h : l ≠ i then gaussianPrimitiveRight lam (z.1 ⟨l, h⟩) (z.2 ⟨l, h⟩) x
    else ∏ j : SpatialScaleIndex i, gaussianPrimitiveLeft lam (z.1 j) (z.2 j) x

theorem centered_cardinal_factor_abs_le_one (i lam z) (l : Fin n) (x : Covariate d) (hx : ∀ r, |x r| ≤ 2) :
    |centeredCardinalFactor i lam z l x| ≤ 1 := by
  unfold centeredCardinalFactor
  split_ifs
  · have gaussianPrimitiveRight_bound (t e) : |gaussianPrimitiveRight lam t e x| ≤ 1 := by
      unfold gaussianPrimitiveRight
      rw [abs_mul, abs_mul]
      have gaussianAffineFactor_abs_le_one (a s) (hx : |x a| ≤ 2) : |gaussianAffineFactor a s x| ≤ 1 := by grind [gaussianAffineFactor]
      exact (mul_le_mul (mul_le_mul (gaussianTrig_abs_le_one lam t e.1 x e.2.2.2) (gaussianAffineFactor_abs_le_one e.2.1.1 e.2.2.1.1 (hx _)) (abs_nonneg _) (by norm_num)) (gaussianAffineFactor_abs_le_one e.2.1.2 e.2.2.1.2 (hx _))
        (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact gaussianPrimitiveRight_bound _ _
  · rw [Finset.abs_prod]
    calc
      _ ≤ _ :=
        Finset.prod_le_prod₀ (by simp) fun j _ => (gaussianTrig_abs_le_one _ _ _ _ _)
      _ = _ := by simp

theorem centered_cardinal_amplitude_measurable (i lam)
    (β β' : HighFrameIndex d D) :
    Measurable fun z : CenteredCardinalMark d n i => centeredCardinalAmplitude i lam z β β' :=
  (gaussianTensorSymmetricAmplitude_measurable lam β β').comp measurable_snd

theorem centered_cardinal_cost_integrable (i : Fin n) (lam)
     (hT : 1 ≤ T) :
    Integrable (separatedMatrixCost (centeredCardinalAmplitude (D := D) i lam))
      (centeredCardinalMeasure i d T) := by
  letI := spatial_scale_measure_finite i T hT
  letI := gaussianTensorMeasure_finite (SpatialScaleIndex i) d
  have h := integrable_const 1 (μ := spatialScaleMeasure i T).mul_prod
    (gaussianTensorSymmetricAmplitude_cost_integrable (κ := SpatialScaleIndex i) (d := d) (D := D) lam)
  measurability

theorem gaussianPrimitiveLeft_scale_measurable (lam x) :
    Measurable fun z : ℝ × GaussianPrimitiveMark d => gaussianPrimitiveLeft lam z.1 z.2 x := by
  have hm : Measurable fun z : (ℝ × Covariate d) × GaussianPrimitiveIndex d =>
      gaussianPrimitiveLeft lam z.1.1 (z.1.2, z.2) x := by
    apply measurable_from_prod_countable_left
    intro h
    change Measurable fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 x h.2.2
    cases h.2.2 <;> simp [gaussianTrig] <;>
      unfold gaussianPhase <;> fun_prop
  exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

theorem gaussianPrimitiveRight_scale_measurable (lam y) :
    Measurable fun z : ℝ × GaussianPrimitiveMark d => gaussianPrimitiveRight lam z.1 z.2 y := by
  have hm : Measurable fun z : (ℝ × Covariate d) × GaussianPrimitiveIndex d =>
      gaussianPrimitiveRight lam z.1.1 (z.1.2, z.2) y := by
    apply measurable_from_prod_countable_left
    intro h
    change Measurable fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 y h.2.2 *
      gaussianAffineFactor h.1.1 h.2.1.1 y * gaussianAffineFactor h.1.2 h.2.1.2 y
    have ht : Measurable fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 y h.2.2 := by
      cases h.2.2 <;> simp [gaussianTrig] <;>
        unfold gaussianPhase <;> fun_prop
    fun_prop
  exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

theorem centered_cardinal_factor_measurable (i lam l x) :
    Measurable fun z : CenteredCardinalMark d n i => centeredCardinalFactor i lam z l x := by
  unfold centeredCardinalFactor
  split_ifs with h
  · have hm : Measurable fun z : CenteredCardinalMark d n i => (z.1 ⟨l, h⟩, z.2 ⟨l, h⟩) :=
      by fun_prop
    have hh := (gaussianPrimitiveRight_scale_measurable lam x).comp hm
    fun_prop
  · apply Finset.measurable_fun_prod
    intro j _
    have hm : Measurable fun z : CenteredCardinalMark d n i => (z.1 j, z.2 j) :=
      by fun_prop
    have hh := (gaussianPrimitiveLeft_scale_measurable lam x).comp hm
    fun_prop

theorem centered_cardinal_product_entry_integrable (i lam)
     (hT : 1 ≤ T) (U : Fin n → Covariate d) (hU : ∀ l r, |U l r| ≤ 2)
    (β β' : HighFrameIndex d D) :
    Integrable (fun z => (∏ l, centeredCardinalFactor i lam z l (U l)) *
      centeredCardinalAmplitude i lam z β β') (centeredCardinalMeasure i d T) := by
  have hm : Measurable fun z => ∏ l, centeredCardinalFactor i lam z l (U l) :=
    Finset.measurable_fun_prod _ (by simp [centered_cardinal_factor_measurable])
  have hb : ∀ z : CenteredCardinalMark d n i, |∏ l, centeredCardinalFactor i lam z l (U l)| ≤ 1 := by
    intro z
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _l : Fin n, (1 : ℝ) := Finset.prod_le_prod₀ (by simp)
        (by grind [centered_cardinal_factor_abs_le_one])
      _ = _ := by simp
  have h := ((separatedMatrix_entry_integrable _ _ (centered_cardinal_amplitude_measurable i lam)
      (centered_cardinal_cost_integrable i lam hT) β β')).mul_bdd hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by exact hb z)
  grind

end

section
open MvPolynomial
def spatialScalePermutation (τ : Equiv.Perm _) (i : Fin n) :
    SpatialScaleIndex i ≃ SpatialScaleIndex (τ i) where
  toFun j := ⟨τ j.val, fun h => j.property (τ.injective h)⟩
  invFun j := ⟨τ.symm j.val, fun h => j.property
    ((τ.apply_symm_apply j.val).symm.trans (congrArg τ h))⟩
  left_inv j := Subtype.ext (τ.symm_apply_apply j.val)
  right_inv j := Subtype.ext (τ.apply_symm_apply j.val)

@[simp] theorem spatialScalePermutation_val (τ)
    (i : Fin n) (j) : (spatialScalePermutation τ i j).val = τ j.val := rfl

def spatialScaleReindex (τ : Equiv.Perm _) (i : Fin n) :
    SpatialScaleVector i ≃ᵐ SpatialScaleVector (τ i) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (spatialScalePermutation τ i)

@[simp] theorem spatialScaleReindex_apply (τ)
    (i : Fin n) (t j) :
    spatialScaleReindex τ i t (spatialScalePermutation τ i j) = t j := MeasurableEquiv.piCongrLeft_apply_apply _
      (β := fun _ => ℝ) t j

theorem spatial_scale_log_sum_reindex (τ)
    (i : Fin n) (t) :
    spatialScaleLogSum _ (spatialScaleReindex τ i t) = spatialScaleLogSum i t := by
  have hs := (spatialScalePermutation τ i).sum_comp
    fun j => Real.log (1 + max 0 (spatialScaleReindex τ i t j))
  grind [spatialScaleLogSum, spatialScaleReindex_apply]

/-- The actual integrated cardinal coefficient covariance is invariant under
all observation permutations, with no separation or generic-position premise. -/
theorem integrated_cardinal_matrix_perm (τ : Equiv.Perm _)
    (lam T) (U : Fin n → Covariate d) (β β' : HighFrameIndex d D) :
    integratedCardinalMatrix lam T (U ∘ τ) β β' = integratedCardinalMatrix lam T U β β' := by
  have spatial_centered_cardinal_integral_perm (i : Fin n) : ∫ t, spatialCenteredCardinalMatrix i lam (U ∘ τ) t β β' ∂spatialScaleMeasure i T =
    ∫ t, spatialCenteredCardinalMatrix _ lam U t β β' ∂spatialScaleMeasure (τ i) T := by
    rw [← ((by
      have hp : MeasurePreserving (spatialScaleReindex τ i) volume volume :=
        measurePreserving_piCongrLeft (fun _ => volume)
          _
      have hr := hp.restrict_preimage (spatial_scale_domain_isClosed _ T).measurableSet
      have hpre : spatialScaleReindex τ i ⁻¹' spatialScaleDomain _ T = spatialScaleDomain i T := by
        ext t
        have horthant : spatialScaleReindex τ i t ∈ Ici 0 ↔ t ∈ Ici 0 := by
          constructor
          · intro h j
            have hj := h (spatialScalePermutation τ i j)
            simp_all
          · intro h j
            obtain ⟨j', rfl⟩ := (spatialScalePermutation τ i).surjective j
            simpa using h j'
        grind [spatialScaleDomain, spatial_scale_log_sum_reindex]
      rwa [hpre] at hr : MeasurePreserving (spatialScaleReindex τ i) (spatialScaleMeasure i T) (spatialScaleMeasure _ T))).integral_comp']
    have spatial_centered_cardinal_matrix_perm (t) : spatialCenteredCardinalMatrix i lam (U ∘ τ) t β β' =
      spatialCenteredCardinalMatrix _ lam U (spatialScaleReindex τ i t) β β' := by
      simp [spatialCenteredCardinalMatrix, (by
        have cardinal_polynomial_index_product (U : Fin n → Covariate d) (i) : spatialCardinalPolynomial U i = ∏ j : SpatialScaleIndex i, spatialCardinalAffine (U i) (U j.val) := by
          unfold spatialCardinalPolynomial
          rw [Finset.prod_subtype (p := fun j => j ≠ i) _
            (by simp) _]
        rw [cardinal_polynomial_index_product, cardinal_polynomial_index_product]
        exact (spatialScalePermutation τ i).prod_comp
            fun j => spatialCardinalAffine _ (U j.val) : spatialCardinalPolynomial (U ∘ τ) i = spatialCardinalPolynomial U (τ i)), (by
              have cardinal_scale_index_product (i) (U : Fin n → Covariate d) (t) : spatialCardinalScale lam (spatialScaleExtend i t) U i =
                ∏ j : SpatialScaleIndex i, t j * lam ^ 2 *
                  Real.exp (-(t j * lam * spatialSquaredDistance (U i) (U j.val))) := by
                unfold spatialCardinalScale
                rw [Finset.prod_subtype (p := fun j => j ≠ i) _
                  (by simp) _]
                apply Finset.prod_congr rfl
                grind [spatialScaleExtend]
              rw [cardinal_scale_index_product, cardinal_scale_index_product]
              simpa using
                (spatialScalePermutation τ i).prod_comp fun j => spatialScaleReindex τ i t j * lam ^ 2 *
                  Real.exp (-spatialScaleReindex τ i t j * lam * spatialSquaredDistance _ (U j.val)) : spatialCardinalScale lam (spatialScaleExtend i t) (U ∘ τ) i =
              spatialCardinalScale lam (spatialScaleExtend _ (spatialScaleReindex τ i t)) U (τ i))]
    simp [spatial_centered_cardinal_matrix_perm]
  simpa [integratedCardinalMatrix, spatial_centered_cardinal_integral_perm] using Equiv.sum_comp τ (fun i => ∫ t, spatialCenteredCardinalMatrix i lam U t β β' ∂spatialScaleMeasure i T)
end

abbrev CardinalSeparatedMark (d n) := Σ i, CenteredCardinalMark d n i

def cardinalSeparatedMeasure (d n) (T : ℝ) : Measure (CardinalSeparatedMark d n) :=
  ∑ i : Fin n, Measure.map (Sigma.mk i) (centeredCardinalMeasure i d T)

def cardinalSeparatedAmplitude (lam : ℝ)
    (z : CardinalSeparatedMark d n) : HighFrameIndex d D → HighFrameIndex d D → ℝ :=
  centeredCardinalAmplitude z.1 lam z.2

def cardinalSeparatedFactor (lam) (z : CardinalSeparatedMark d n)
    (l x) :=
  centeredCardinalFactor z.1 lam z.2 l x

theorem cardinal_separated_mark_standardBorel (d n) : StandardBorelSpace (CardinalSeparatedMark d n) :=
  sigma_standardBorel_actual

theorem cardinal_separated_measure_finite (d n) (hT : 1 ≤ T) :
    IsFiniteMeasure (cardinalSeparatedMeasure d n T) := by
  letI : ∀ i : Fin n, IsFiniteMeasure _ :=
    fun i => (by
      letI := spatial_scale_measure_finite i T hT
      letI := gaussianTensorMeasure_finite (SpatialScaleIndex i) d
      unfold centeredCardinalMeasure
      infer_instance : IsFiniteMeasure (centeredCardinalMeasure i d T))
  unfold cardinalSeparatedMeasure
  infer_instance

theorem cardinal_separated_amplitude_measurable (lam)
    (β β' : HighFrameIndex d D) :
    Measurable fun z : CardinalSeparatedMark d n => cardinalSeparatedAmplitude lam z β β' :=
  measurable_sigma_of_fibers _ fun i => centered_cardinal_amplitude_measurable i lam β β'

theorem cardinal_separated_factor_measurable (lam l x) :
    Measurable fun z : CardinalSeparatedMark d n => cardinalSeparatedFactor lam z l x :=
  measurable_sigma_of_fibers _ fun i => (by
    unfold centeredCardinalFactor
    split_ifs with h
    · have hm : Measurable fun z : CenteredCardinalMark d n i => (z.1 ⟨l, h⟩, z.2 ⟨l, h⟩) :=
        by fun_prop
      have hh := ((by
        have hm : Measurable fun z : (ℝ × Covariate d) × GaussianPrimitiveIndex d =>
            gaussianPrimitiveRight lam z.1.1 (z.1.2, z.2) x := by
          apply measurable_from_prod_countable_left
          intro h
          change Measurable fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 x h.2.2 *
            gaussianAffineFactor h.1.1 h.2.1.1 x * gaussianAffineFactor h.1.2 h.2.1.2 x
          have ht : Measurable fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 x h.2.2 := by
            cases h.2.2 <;> simp [gaussianTrig] <;>
              unfold gaussianPhase <;> fun_prop
          fun_prop
        exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)) : Measurable fun z : ℝ × GaussianPrimitiveMark d => gaussianPrimitiveRight lam z.1 z.2 x)).comp hm
      fun_prop
    · apply Finset.measurable_fun_prod
      intro j _
      have hm : Measurable fun z : CenteredCardinalMark d n i => (z.1 j, z.2 j) :=
        by fun_prop
      have hh := ((by
        have hm : Measurable fun z : (ℝ × Covariate d) × GaussianPrimitiveIndex d =>
            gaussianPrimitiveLeft lam z.1.1 (z.1.2, z.2) x := by
          apply measurable_from_prod_countable_left
          intro h
          change Measurable fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 x h.2.2
          cases h.2.2 <;> simp [gaussianTrig] <;>
            unfold gaussianPhase <;> fun_prop
        exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)) : Measurable fun z : ℝ × GaussianPrimitiveMark d => gaussianPrimitiveLeft lam z.1 z.2 x)).comp hm
      fun_prop : Measurable fun z : CenteredCardinalMark d n i => centeredCardinalFactor i lam z l x)

theorem cardinal_separated_factor_abs_le_one (lam z)
    (l : Fin n) (x : Covariate d) (hx : ∀ r, |x r| ≤ 2) :
    |cardinalSeparatedFactor lam z l x| ≤ 1 :=
  centered_cardinal_factor_abs_le_one z.1 lam z.2 l x hx

/-- Generic integration over the actual finite disjoint-center mixture. -/
theorem cardinal_separated_integrable_of_fibers (T)
    (f : CardinalSeparatedMark d n → ℝ) (hf : Measurable f)
    (hi : ∀ i, Integrable (fun z => f ⟨i, z⟩) (centeredCardinalMeasure i d T)) :
    Integrable f (cardinalSeparatedMeasure d n T) := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  apply (integrable_map_measure hf.aestronglyMeasurable (measurable_sigma_mk_actual i).aemeasurable).mpr
  measurability

theorem cardinal_separated_integral_eq_sum (T)
    (f : CardinalSeparatedMark d n → ℝ) (hf : Measurable f)
    (hi : ∀ i, Integrable (fun z => f ⟨i, z⟩) (centeredCardinalMeasure i d T)) :
    ∫ z, f z ∂cardinalSeparatedMeasure d n T =
      ∑ i : Fin n, ∫ z, f ⟨i, z⟩ ∂centeredCardinalMeasure i d T := by
  unfold cardinalSeparatedMeasure
  rw [integral_finsetSum_measure fun i _ =>
    (integrable_map_measure hf.aestronglyMeasurable (measurable_sigma_mk_actual i).aemeasurable).mpr (hi i)]
  congr! with i
  exact integral_map (measurable_sigma_mk_actual i).aemeasurable hf.aestronglyMeasurable

theorem cardinal_separated_cost_measurable (lam) :
    Measurable (separatedMatrixCost (cardinalSeparatedAmplitude (d := d) (n := n) (D := D) lam)) :=
  Finset.measurable_fun_sum _ fun β _ => Finset.measurable_fun_sum _
    fun β' _ => (cardinal_separated_amplitude_measurable lam β β').abs

theorem cardinal_separated_cost_integrable (lam) (hT : 1 ≤ T) :
    Integrable (separatedMatrixCost (cardinalSeparatedAmplitude (D := D) lam)) (cardinalSeparatedMeasure d n T) :=
  cardinal_separated_integrable_of_fibers T _ (cardinal_separated_cost_measurable lam)
    fun i => centered_cardinal_cost_integrable i lam hT

theorem cardinal_separated_cost_integral_le (hn : 2 ≤ n) (lam)
     (hT : 1 ≤ T) :
    ∫ z, separatedMatrixCost (cardinalSeparatedAmplitude (D := D) lam) z ∂cardinalSeparatedMeasure d n T ≤
      n * (1024 * |lam| * d ^ 2) ^ (n - 1) * T ^ 2 * (1 + Real.log T) ^ (n - 2) := by
  rw [cardinal_separated_integral_eq_sum T _ (cardinal_separated_cost_measurable lam)
    fun i => centered_cardinal_cost_integrable i lam hT]
  change ∑ i : Fin n, ∫ z, separatedMatrixCost _ z
    ∂centeredCardinalMeasure i d T ≤ _
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ)
    fun i _ => (by
      rw [(by
        letI := gaussianTensorMeasure_finite (SpatialScaleIndex i) d
        letI : SFinite (spatialScaleMeasure i T) := by unfold spatialScaleMeasure; infer_instance
        have h := integral_prod_mul (μ := spatialScaleMeasure i T)
          (ν := gaussianTensorMeasure _ d) (fun _ => 1)
          (separatedMatrixCost (gaussianTensorSymmetricAmplitude (κ := SpatialScaleIndex i) (D := D) lam))
        simp at h
        simpa only [centeredCardinalMeasure, centeredCardinalAmplitude, separatedMatrixCost,
          spatialScaleMeasure, Measure.real, Measure.restrict_apply_univ] using h : ∫ z, separatedMatrixCost (centeredCardinalAmplitude (D := D) i lam) z ∂centeredCardinalMeasure i d T =
        volume.real (spatialScaleDomain i T) *
          ∫ e, separatedMatrixCost (gaussianTensorSymmetricAmplitude
             (D := D) lam) e ∂gaussianTensorMeasure (SpatialScaleIndex i) d)]
      have hcost : ∫ e, separatedMatrixCost (gaussianTensorSymmetricAmplitude (D := D) lam) e
        ∂gaussianTensorMeasure (SpatialScaleIndex i) d ≤ (512 * |lam| * d ^ 2) ^ Fintype.card (SpatialScaleIndex i) := (integral_mono (gaussianTensorSymmetricAmplitude_cost_integrable lam)
          (gaussianTensorFrameAmplitude_cost_integrable lam)
          (separatedMatrixCost_symmetrize_le _)).trans ((by
            have hm := integral_mono (gaussianTensorFrameAmplitude_cost_integrable (D := D) lam)
              ((gaussianTensorScalar_integrable (κ := (SpatialScaleIndex i)) (d := d) lam).abs.mul_const _)
              (gaussianTensorFrameAmplitude_cost_bound lam)
            rw [integral_mul_const] at hm
            apply hm.trans
            apply (mul_le_mul_of_nonneg_right ((by
              unfold gaussianTensorScalar gaussianTensorMeasure
              simp [Finset.abs_prod]
              rw [integral_fintype_prod_eq_prod fun _ e => |gaussianPrimitiveScalar d lam e|]
              exact (Finset.prod_le_prod₀
                  fun _ _ => by positivity
                  fun _ _ => (by
                    have hs h :
                        ∫ Z, |gaussianPrimitiveScalar d lam (Z, h)| ∂standardGaussianPi d ≤ |lam| := by
                      change ∫ Z, |lam / 2 * gaussianHermite h.1.1 h.1.2 Z| ∂standardGaussianPi d ≤ |lam|
                      simp [integral_const_mul]
                      have hm := mul_le_mul_of_nonneg_left (standardGaussian_hermite_abs_integral_le_two h.1.1 h.1.2)
                        (abs_nonneg (lam / 2))
                      grind
                    rw [gaussianPrimitiveMeasure, integral_prod_symm _ ((joint_finite_integrable _ _
                        (fun h => (gaussianPrimitiveScalar_measurable d lam).comp (measurable_id.prodMk measurable_const))
                        (gaussianPrimitiveScalar_slice_integrable d lam))).abs]
                    convert Finset.sum_le_sum (s := Finset.univ) fun h _ => hs h using 1 <;> simp <;> ring : ∫ e, |gaussianPrimitiveScalar d lam e| ∂gaussianPrimitiveMeasure d ≤
                    8 * |lam| * d ^ 2)).trans_eq (by simp) : ∫ e, |gaussianTensorScalar lam e| ∂gaussianTensorMeasure (SpatialScaleIndex i) d ≤
              (8 * |lam| * d ^ 2) ^ Fintype.card (SpatialScaleIndex i)))
              (by positivity : 0 ≤ (8 : ℝ) ^ (2 * Fintype.card (SpatialScaleIndex i)))).trans_eq
            rw [pow_mul, ← mul_pow]
            ring))
      rw [spatial_scale_index_card] at hcost
      have hvol : volume.real (spatialScaleDomain i T) ≤
        2 ^ (n - 1) * T ^ 2 * (1 + Real.log T) ^ (n - 2) := by
        have hlog := Real.log_nonneg hT
        have h := pow_le_pow_left₀ hlog (by linarith : Real.log T ≤ 1 + Real.log T) (n - 2)
        have ht := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n - 2 ≤ n - 1)
        have hhh := mul_le_mul_of_nonneg_right (mul_le_mul h ht (by simp)
          (by positivity)) (sq_nonneg T)
        exact ((by
          have hcard : Fintype.card (SpatialScaleIndex i) = n - 2 + 1 := by
            simp_all
          rw [(by
            have hlog : Measurable fun t : SpatialScaleVector i => ∑ j, Real.log (1 + t j) :=
              by fun_prop
            have hm : MeasurableSet {t : SpatialScaleVector i | ∑ j, Real.log _ ≤ 2 * Real.log T} :=
              measurableSet_le hlog measurable_const
            have he : logScaleCutoff (2 * Real.log T) =
                {t : SpatialScaleVector i | ∑ j, Real.log (1 + t j) ≤ 2 * Real.log T}.indicator fun _ => 1 := by
              rfl
            have hs : {t : SpatialScaleVector i | ∑ j, Real.log (1 + t j) ≤ 2 * Real.log T} ∩ Ici 0 =
                spatialScaleDomain i T := by rw [(by
                  ext t
                  have he (ht : t ∈ Ici (0 : SpatialScaleVector i)) :
                      spatialScaleLogSum i t = ∑ j, Real.log (1 + t j) := by
                    unfold spatialScaleLogSum
                    congr! with j
                    have htj : 0 ≤ t j := ht j
                    grind
                  constructor
                  · rintro ⟨ht, hlog⟩
                    grind
                  · rintro ⟨ht, hlog⟩
                    use ht
                    grind : spatialScaleDomain i T = Ici 0 ∩
                  {t : SpatialScaleVector i | ∑ j, Real.log (1 + t j) ≤ 2 * Real.log T}), Set.inter_comm]
            simp_all : volume.real (spatialScaleDomain i T) =
            ∫ t : SpatialScaleVector i in Ici 0, logScaleCutoff (2 * Real.log T) t)]
          have h := log_scale_cutoff_integral_le_of_card hcard
            (by linarith [Real.log_nonneg hT] : 0 ≤ 2 * Real.log T)
          have he := by
            have hTpos : 0 < T := by positivity
            simpa [Real.exp_log hTpos] using Real.exp_nat_mul (Real.log T) 2
          grind : volume.real (spatialScaleDomain i T) ≤
          T ^ 2 * (2 * Real.log T) ^ (n - 2))).trans (by rw [mul_pow]; linarith)
      have hlog := Real.log_nonneg hT
      have hnn : 0 ≤ ∫ e, separatedMatrixCost (gaussianTensorSymmetricAmplitude
            (D := D) lam) e ∂gaussianTensorMeasure (SpatialScaleIndex i) d :=
        integral_nonneg fun e => Finset.sum_nonneg fun β _ => by positivity
      convert mul_le_mul hvol hcost hnn (by positivity) using 1
      rw [show 1024 * |lam| * d ^ 2 = 2 * (512 * |lam| * d ^ 2) by ring, mul_pow]
      ring : ∫ z, separatedMatrixCost (centeredCardinalAmplitude (D := D) i lam) z ∂centeredCardinalMeasure i d T ≤
      (1024 * |lam| * d ^ 2) ^ (n - 1) * T ^ 2 * (1 + Real.log T) ^ (n - 2))

theorem cardinal_separated_product_entry_integrable (lam)
     (hT : 1 ≤ T) (U : Fin n → Covariate d) (hU : ∀ l r, |U l r| ≤ 2)
    (β β' : HighFrameIndex d D) :
    Integrable (fun z => (∏ l, cardinalSeparatedFactor lam z l (U l)) * cardinalSeparatedAmplitude lam z β β')
      (cardinalSeparatedMeasure d n T) := cardinal_separated_integrable_of_fibers T _ ((Finset.measurable_fun_prod _ (by simp [cardinal_separated_factor_measurable])).mul
      (cardinal_separated_amplitude_measurable lam β β'))
    fun i => centered_cardinal_product_entry_integrable i lam hT U hU β β'

/-- Symmetrization of the genuine bounded separated factors. -/
def cardinalSeparatedSymmetricFactor (lam z) (U : Fin n → Covariate d) :=
  (∑ τ : Equiv.Perm _, ∏ l, cardinalSeparatedFactor lam z l (U (τ l))) / n.factorial

theorem cardinal_separated_symmetric_entry_integrable (lam)
     (hT : 1 ≤ T) (U) (hU : ∀ l r, |U l r| ≤ 2)
    (β β' : HighFrameIndex d D) :
    Integrable (fun z => cardinalSeparatedSymmetricFactor lam z U * cardinalSeparatedAmplitude lam z β β')
      (cardinalSeparatedMeasure d n T) := by
  simpa only [cardinalSeparatedSymmetricFactor, Function.comp_apply, Finset.sum_mul, div_mul_eq_mul_div] using (integrable_finsetSum Finset.univ fun (τ : Equiv.Perm _) _ =>
    cardinal_separated_product_entry_integrable lam hT (U ∘ τ) (by grind) β β').div_const n.factorial

theorem spatial_cardinal_polynomial_scale_product (i) (U : Fin n → Covariate d) :
    spatialCardinalPolynomial U i = ∏ j : SpatialScaleIndex i, spatialCardinalAffine (U i) (U j.val) := by
  unfold spatialCardinalPolynomial
  rw [Finset.prod_subtype (p := fun j => j ≠ i) _
    (by simp) _]

/-- The permutation average is an exact representation, because the actual
cardinal covariance itself is invariant under coordinate reindexing. -/
theorem integrated_cardinal_symmetric_separated_exact (lam) (hlam : 0 ≤ lam)
     (hT : 1 ≤ T) (U) (hU : ∀ l r, |U l r| ≤ 2)
    (β β' : HighFrameIndex d D) :
    integratedCardinalMatrix lam T U β β' =
      ∫ z, cardinalSeparatedSymmetricFactor lam z U * cardinalSeparatedAmplitude lam z β β'
        ∂cardinalSeparatedMeasure d n T := by
  have he z :
      cardinalSeparatedSymmetricFactor lam z U * cardinalSeparatedAmplitude lam z β β' =
        (∑ τ : Equiv.Perm _,
          (∏ l, cardinalSeparatedFactor lam z l (U (τ l))) * cardinalSeparatedAmplitude lam z β β') / n.factorial := by
    simp [cardinalSeparatedSymmetricFactor, Finset.sum_mul, div_mul_eq_mul_div]
  simp_rw [he]
  have hsum := integral_finsetSum Finset.univ fun (τ : Equiv.Perm _) _ =>
    cardinal_separated_product_entry_integrable lam hT (U ∘ τ) (by grind) β β'
  change ∫ z, ∑ τ : Equiv.Perm _,
    (∏ l, cardinalSeparatedFactor lam z l (U _)) * cardinalSeparatedAmplitude lam z β β'
    ∂cardinalSeparatedMeasure d n T = ∑ τ : Equiv.Perm _,
      ∫ z, (∏ l, cardinalSeparatedFactor lam z l (U _)) * cardinalSeparatedAmplitude lam z β β'
        ∂cardinalSeparatedMeasure d n T at hsum
  rw [integral_div, hsum]
  have integrated_cardinal_separated_exact (U) (hU : ∀ l r, |U l r| ≤ 2) : integratedCardinalMatrix lam T U β β' =
    ∫ z, (∏ l, cardinalSeparatedFactor lam z l (U l)) * cardinalSeparatedAmplitude lam z β β'
      ∂cardinalSeparatedMeasure d n T := by
    have hm : Measurable fun z =>
        (∏ l, cardinalSeparatedFactor lam z l (U l)) * cardinalSeparatedAmplitude lam z β β' :=
      (Finset.measurable_fun_prod _ (by simp [cardinal_separated_factor_measurable])).mul
        (cardinal_separated_amplitude_measurable lam β β')
    rw [cardinal_separated_integral_eq_sum T _ hm
      fun i => centered_cardinal_product_entry_integrable i lam hT U hU β β']
    unfold integratedCardinalMatrix
    congr! with i
    have centered_cardinal_integrated_separated_exact : ∫ t, spatialCenteredCardinalMatrix i lam U t β β' ∂spatialScaleMeasure i T =
      ∫ z, (∏ l, centeredCardinalFactor i lam z l (U l)) * centeredCardinalAmplitude i lam z β β'
        ∂centeredCardinalMeasure i d T := by
      letI := spatial_scale_measure_finite i T hT
      letI := gaussianTensorMeasure_finite (SpatialScaleIndex i) d
      symm
      rw [centeredCardinalMeasure, integral_prod _ (centered_cardinal_product_entry_integrable i lam hT U hU β β')]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (spatial_scale_domain_isClosed i T).measurableSet] with t ht
      have centered_cardinal_factor_product (z) : ∏ l, centeredCardinalFactor i lam z l (U l) =
        gaussianTensorObservable lam z.1 (fun _ => U i) (fun j => U j.val) z.2 := by
        rw [← Finset.mul_prod_erase _
          _ (Finset.mem_univ i)]
        have he : centeredCardinalFactor i lam z i (U i) =
            ∏ j : SpatialScaleIndex i, gaussianPrimitiveLeft lam (z.1 j) (z.2 j) (U i) := by
          simp [centeredCardinalFactor]
        rw [he, Finset.prod_subtype (p := fun l => l ≠ i) _
          (by simp) _]
        have hr : ∏ j : SpatialScaleIndex i, centeredCardinalFactor i lam z j.val (U j.val) =
            ∏ j : SpatialScaleIndex i, gaussianPrimitiveRight lam (z.1 j) (z.2 j) (U j.val) := by
          grind [centeredCardinalFactor]
        rw [hr, ← Finset.prod_mul_distrib]
        rfl
      simp_rw [centered_cardinal_factor_product]
      have centered_cardinal_symmetric_tensor_exact : ∫ e : GaussianTensorMark _ d,
        gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
          gaussianTensorSymmetricAmplitude lam e β β' ∂gaussianTensorMeasure _ d =
        spatialCenteredCardinalMatrix i lam U t β β' := by
        have he : (fun e : GaussianTensorMark (SpatialScaleIndex i) d =>
            gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
              gaussianTensorSymmetricAmplitude lam e β β') =
            fun e => (gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
              gaussianTensorFrameAmplitude lam e β β' +
              gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
              gaussianTensorFrameAmplitude lam e β' β) / 2 := by
          unfold gaussianTensorSymmetricAmplitude realMatrixSymmetrize
          ring
        have centered_cardinal_raw_tensor_integrable (β β' : HighFrameIndex d D) : Integrable (fun e =>
          gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
            gaussianTensorFrameAmplitude lam e β β') (gaussianTensorMeasure _ d) := (gaussian_tensor_cardinal_moments lam hlam t (ht.1)
            _ _ _ _).1
        have centered_cardinal_raw_tensor_exact (β β' : HighFrameIndex d D) : ∫ e : GaussianTensorMark _ d,
          gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
            gaussianTensorFrameAmplitude lam e β β' ∂gaussianTensorMeasure _ d =
          spatialCenteredCardinalMatrix i lam U t β β' := by
          have h := (gaussian_tensor_cardinal_moments lam hlam t (ht.1)
            (fun _ => U i) (fun j => U j.val) (polynomialBoxExponent β.val) (polynomialBoxExponent β'.val)).2
          grind [gaussianTensorFrameAmplitude, gaussianTensorAmplitude, spatialCenteredCardinalMatrix, highFrameCoefficients, spatial_cardinal_scale_product, spatial_cardinal_polynomial_scale_product]
        rw [he, integral_div, integral_add
          (centered_cardinal_raw_tensor_integrable β β')
          (centered_cardinal_raw_tensor_integrable β' β),
          centered_cardinal_raw_tensor_exact β β',
          centered_cardinal_raw_tensor_exact β' β]
        unfold spatialCenteredCardinalMatrix
        ring
      exact centered_cardinal_symmetric_tensor_exact
    exact centered_cardinal_integrated_separated_exact
  have hs (τ : Equiv.Perm _) :
      ∫ z, (∏ l, cardinalSeparatedFactor lam z l (U (τ l))) * cardinalSeparatedAmplitude lam z β β'
        ∂cardinalSeparatedMeasure d n T = integratedCardinalMatrix lam T U β β' := (integrated_cardinal_separated_exact _ (by grind)).symm.trans
        (integrated_cardinal_matrix_perm τ lam T U β β')
  simp_rw [hs]
  simp [Fintype.card_perm]
  field_simp

section
attribute [local instance] Classical.propDecidable
def highCardinalDensityReset (ad bd lam)
    (U : Fin n → Covariate d) (p ζ z ε i) :=
  localDensityReset ad bd n z ε p (fun i l => cardinalSeparatedFactor lam ζ l (U i)) i

theorem cardinalSeparatedSubsetMatrix_univ (lam) (hlam : 0 ≤ lam)
     (hT : 1 ≤ T) (U : Fin n → Covariate d) (hU : ∀ i l, |U i l| ≤ 2) :
    separatedSubsetMatrix (cardinalSeparatedMeasure d n T) n
      (fun ζ i l => cardinalSeparatedFactor lam ζ l (U i))
      (cardinalSeparatedAmplitude (D := F) lam) Finset.univ =
        integratedCardinalMatrix lam T U := by
  funext β β'
  unfold separatedSubsetMatrix
  have cardinal_density_separated_sym_eq (z) : densitySeparatedSym n (fun i l => cardinalSeparatedFactor lam z l (U i)) Finset.univ =
    cardinalSeparatedSymmetricFactor lam z U := by
    classical
    let e : Fin n ≃ Finset.univ :=
      (Equiv.subtypeUnivEquiv (by simp)).symm
    rw [densitySeparatedSym_eq_permutation_average n _ Finset.univ e]
    congr 1
    apply Fintype.sum_equiv (Equiv.inv _)
    intro τ
    simpa [e] using Equiv.prod_comp τ fun l => cardinalSeparatedFactor lam z l (U (τ.symm l))
  simp_rw [cardinal_density_separated_sym_eq]
  exact (integrated_cardinal_symmetric_separated_exact lam hlam hT U hU β β').symm

/-- Exact selector for the genuine cardinal ordinary packet at its selected
count. Both the density selector and the matrix representation are evaluated. -/
theorem high_cardinal_packet_action_exact
    (ad bd lam) (ha : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
     (hT : 1 ≤ T) (m D q) (hn : 1 ≤ n) (hnm : n ≤ m) (hnD : n ≤ D)
    (C U) (hU : ∀ i l, |U i l| ≤ 2)
    (p c) (Φ : (HighFrameIndex d F → ℝ) → ℝ) :
    highSeparatedPacketAction (cardinalSeparatedMeasure d n T) ad bd m n D q C
      (cardinalSeparatedAmplitude lam) c
      (fun ζ z ε => ∏ i, highCardinalDensityReset ad bd lam U p ζ z ε i) Φ =
        (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam T U) c Φ := by
  unfold highCardinalDensityReset at ⊢
  rw [highSeparatedPacketAction_count_selector _ ad bd ha hab
    m n D q hn (hn.trans hnD) Finset.univ (by simp_all)
    (by simp_all) (by simp) p
    _
    (fun i l => cardinal_separated_factor_measurable lam l _)
    (fun ζ i l => cardinal_separated_factor_abs_le_one lam ζ l _ (hU i)) C
    _ (cardinal_separated_amplitude_measurable lam)
    (cardinal_separated_cost_integrable lam hT) c Φ]
  have hpow := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  simp [hpow, cardinalSeparatedSubsetMatrix_univ lam hlam hT U hU]

end

section
open MvPolynomial

def finePairCoordinatePolynomial (l : Fin d) : MvPolynomial (Fin d) ℝ := C 8 * X l

def finePairSquarePolynomial (d) : MvPolynomial (Fin d) ℝ :=
  ∑ l, finePairCoordinatePolynomial l ^ 2

theorem finePairSquarePolynomial_degree (d) :
    (finePairSquarePolynomial d).totalDegree ≤ 2 := by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro l _
  exact (totalDegree_pow _ _).trans (by have finePairCoordinatePolynomial_degree : (finePairCoordinatePolynomial l).totalDegree ≤ 1 := (totalDegree_mul _ _).trans (by simp)
                                        nlinarith [finePairCoordinatePolynomial_degree])

theorem finePairCoordinatePolynomial_eval (l) (x : Covariate d) :
    eval (fun r => x r / 8) (finePairCoordinatePolynomial l) = x l := by
  simp [finePairCoordinatePolynomial]
  ring

def finePairUnitMatrix (d F) (β β' : HighFrameIndex d F) :=
  highFrameCoefficients 1 β * highFrameCoefficients 1 β'

def finePairDistanceMatrix (d F) (β β' : HighFrameIndex d F) :=
  ∑ l : Fin d, 2 * highFrameCoefficients (finePairCoordinatePolynomial l) β *
    highFrameCoefficients (finePairCoordinatePolynomial l) β' -
    highFrameCoefficients (finePairSquarePolynomial d) β * highFrameCoefficients 1 β' -
    highFrameCoefficients 1 β *
      highFrameCoefficients (finePairSquarePolynomial d) β'

theorem finePairUnitMatrix_symmetric (d F β β') :
    finePairUnitMatrix d F β β' = finePairUnitMatrix d F β' β := mul_comm _ _

theorem spatial_frame_covariance_outer [Fintype κ] [DecidableEq κ]
     (u v : κ → ℝ) (φ) (i j : Fin n) :
    spatialFrameCovariance (fun β β' => u β * v β') φ i j =
      (∑ β, φ i β * u β) * ∑ β, φ j β * v β := by
  simp [spatialFrameCovariance, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  grind

theorem finePairUnitMatrix_kernel (U : Fin n → Covariate d) (i j) :
    spatialFrameCovariance (finePairUnitMatrix d F) (fun l => highFrameFeature (U l)) i j = 1 := by
  unfold finePairUnitMatrix
  rw [spatial_frame_covariance_outer]
  have he x : ∑ β : HighFrameIndex d F,
      highFrameFeature x β * highFrameCoefficients 1 β = 1 := by
    simpa using (high_frame_polynomial_evaluation 1
      (by simp) x).symm
  simp_all

theorem finePairCoordinatePolynomial_degree (l : Fin d) :
    (finePairCoordinatePolynomial l).totalDegree ≤ 1 := (totalDegree_mul _ _).trans (by simp)

theorem finePairDistanceMatrix_kernel (hF : 3 ≤ F)
    (U : Fin n → Covariate d) (i j) :
    spatialFrameCovariance (finePairDistanceMatrix d F) (fun l => highFrameFeature (U l)) i j =
      -spatialSquaredDistance (U i) (U j) := by
  have hc x : ∑ β : HighFrameIndex d F,
      highFrameFeature x β * highFrameCoefficients 1 β = 1 := by
    simpa using (high_frame_polynomial_evaluation 1
      (by simp) x).symm
  have hl x l : ∑ β : HighFrameIndex d F,
      highFrameFeature x β * highFrameCoefficients (finePairCoordinatePolynomial l) β = x l := (high_frame_polynomial_evaluation _
      (by grind [finePairCoordinatePolynomial_degree]) x).symm.trans
        (finePairCoordinatePolynomial_eval l x)
  have hs x : ∑ β : HighFrameIndex d F,
      highFrameFeature x β * highFrameCoefficients (finePairSquarePolynomial d) β = ∑ l, x l ^ 2 := (high_frame_polynomial_evaluation _
      (by grind [finePairSquarePolynomial_degree]) x).symm.trans
        ((by simp [finePairSquarePolynomial, finePairCoordinatePolynomial_eval]))
  unfold finePairDistanceMatrix
  have spatial_frame_covariance_sub (A B) (φ : Fin n → (HighFrameIndex d F) → ℝ) : spatialFrameCovariance (fun β β' => A β β' - B β β') φ i j =
    spatialFrameCovariance A φ i j - spatialFrameCovariance B φ i j := by simp [spatialFrameCovariance, mul_sub]
  rw [spatial_frame_covariance_sub, spatial_frame_covariance_sub,
    spatial_frame_covariance_sum]
  simp_rw [spatial_frame_covariance_rank_one, spatial_frame_covariance_outer, hc, hl, hs]
  simp [spatialSquaredDistance, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_neg_distrib]
  grind

def finePairCombinedMatrix (d F W β β') :=
  finePairUnitMatrix d F β β' + W * finePairDistanceMatrix d F β β'

theorem finePairCombinedMatrix_kernel (hF : 3 ≤ F) (W)
    (U : Fin n → Covariate d) (i j) :
    spatialFrameCovariance (finePairCombinedMatrix d F W) (fun l => highFrameFeature (U l)) i j =
      1 - W * spatialSquaredDistance (U i) (U j) := by
  unfold finePairCombinedMatrix
  rw [spatial_frame_covariance_add, (by
    simp [spatialFrameCovariance, Finset.mul_sum]
    grind : spatialFrameCovariance (fun β β' => W * (finePairDistanceMatrix d F) β β') (fun l => highFrameFeature (U l)) i j = W * spatialFrameCovariance (finePairDistanceMatrix d F) (fun l => highFrameFeature (U l)) i j),
    finePairUnitMatrix_kernel, finePairDistanceMatrix_kernel hF]
  ring

/-- Exact two-observation remainder after the single diagonal variance
correction, with the paper's concrete fixed coefficient matrices. -/
theorem finePairResponseCountTwo_numerator (hF : 3 ≤ F)
    (q) (hq : 2 ≤ q) (C a V η W) (hC : C ≠ 0)
    (U : Fin 2 → Covariate d) (p g w : Fin 2 → ℝ)
    (c y) :
    p 0 * p 1 * responseMatrixAction q C (finePairCombinedMatrix d F W) c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
      η ^ 2 * (p 0 * p 1) * ∑ i, w i ^ 2 *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i =
      η ^ 2 * w 0 * w 1 * p 0 * p 1 *
        (1 - W * spatialSquaredDistance (U 0) (U 1)) *
        ternaryMeanDerivative a (coefficientRegression η g w (fun i => highFrameFeature (U i)) c 0) (y 0) *
        ternaryMeanDerivative a (coefficientRegression η g w (fun i => highFrameFeature (U i)) c 1) (y 1) := by
  have high_response_matrix_two_general (A) (hA : ∀ i j, A i j = A j i) (φ) : responseMatrixAction q C A c (fun v => highResponseProduct a V η g w φ v y) =
    η ^ 2 * w 0 ^ 2 * spatialFrameCovariance A φ 0 0 * highResponseVarianceTerm a V η g w φ c y 0 +
    η ^ 2 * w 1 ^ 2 * spatialFrameCovariance A φ 1 1 * highResponseVarianceTerm a V η g w φ c y 1 +
    η ^ 2 * w 0 * w 1 * spatialFrameCovariance A φ 0 1 *
      ternaryMeanDerivative a (coefficientRegression η g w φ c 0) (y 0) *
      ternaryMeanDerivative a (coefficientRegression η g w φ c 1) (y 1) := by
    let δ := coefficientDirection η w φ c
    let f := coefficientRegression η g w φ c
    let m := fun i => ternaryMeanDerivative a (f i) (y i)
    let e := fun i => highResponseVarianceTerm a V η g w φ c y i
    have he1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
    have hs v : finiteProductSecond Finset.univ
        (fun i z => ternaryMass a (f i + z * δ v i) V (y i))
        (fun i z => δ v i * ternaryMeanDerivative a (f i + z * δ v i) (y i))
        (fun i _ => δ v i ^ 2 * ternaryMeanSecondDerivative a (y i)) 0 =
        2 * e 0 * (δ v 0 * δ v 0) + 2 * e 1 * (δ v 1 * δ v 1) +
          2 * m 0 * m 1 * (δ v 0 * δ v 1) := by
      simp [finiteProductSecond, Finset.univ_fin2, he1, e, highResponseVarianceTerm, ternary_heat_identity]
      ring
    rw [high_response_matrix_second q hq C a V η A g w φ c y]
    change 1 / 2 * covarianceAction C A
      (fun v => finiteProductSecond Finset.univ
        (fun i z => ternaryMass a (f i + z * δ v i) V _)
        (fun i z => δ v i * ternaryMeanDerivative a (f i + z * δ v i) _)
        (fun i _ => δ v i ^ 2 * ternaryMeanSecondDerivative a _) 0) = _
    simp_rw [hs]
    rw [covarianceAction_add, covarianceAction_add]
    simp_rw [covarianceAction_mul]
    rw [covariance_direction_product C η A hC hA w φ c 0 0,
      covariance_direction_product C η A hC hA w φ c 1 1,
      covariance_direction_product C η A hC hA w φ c 0 1]
    ring
  have finePairCombinedMatrix_symmetric (β β') : finePairCombinedMatrix d F W β β' = finePairCombinedMatrix d F W β' β := by
    simp [finePairCombinedMatrix, finePairUnitMatrix_symmetric, (by
      unfold finePairDistanceMatrix
      grind : finePairDistanceMatrix d F β' β = finePairDistanceMatrix d F β β')]
  rw [high_response_matrix_two_general _
    (finePairCombinedMatrix_symmetric), Fin.sum_univ_two]
  simp [finePairCombinedMatrix_kernel hF, spatialSquaredDistance]
  ring
end

/-- The exact Euclidean distance in the source's actual coordinate space. -/
def exactEuclideanDistance (x y : Covariate d) :=
  Real.sqrt (spatialSquaredDistance x y)

theorem exactEuclideanDistance_nonneg (x y : Covariate d) :
    0 ≤ exactEuclideanDistance x y := Real.sqrt_nonneg _

theorem exactEuclideanDistance_eq_norm (x y : Covariate d) :
    exactEuclideanDistance x y = ‖WithLp.toLp 2 (y-x)‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [exactEuclideanDistance, spatialSquaredDistance]

theorem exactEuclideanDistance_continuous :
    Continuous fun xy : Covariate d × Covariate d => exactEuclideanDistance xy.1 xy.2 := by
  unfold exactEuclideanDistance spatialSquaredDistance
  fun_prop

/-- A fixed genuine Haar/Gamma constant depending only on dimension. -/
def spatialExponentialConstant (d) :=
  d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * Real.Gamma d

/-- The source coordinate exponential kernel is genuinely integrable at every center. -/
theorem exactEuclideanDistance_exponential_integrable (hd : 0 < d)
     (hN : 0 < N) (x : Covariate d) :
    Integrable (fun y => Real.exp (-(N * exactEuclideanDistance x y))) volume := by
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-(N * ‖x‖))) volume := by
    let := Fin.pos_iff_nonempty.mp hd
    apply integrable_fun_norm_addHaar volume (f := fun r => Real.exp (-(N*r))).2
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (d-1 : ℕ)) (p := 1) (by linarith) (by norm_num) hN
  rw [← (PiLp.volume_preserving_toLp _).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding] at hi
  have hi0 : Integrable (fun z : Covariate d => Real.exp (-(N * ‖WithLp.toLp 2 z‖))) volume := by
    fun_prop
  simpa [exactEuclideanDistance_eq_norm] using hi0.comp_sub_right x

/-- Exact translated source-coordinate integral, using the true Euclidean measure equivalence. -/
theorem exactEuclideanDistance_exponential_integral (hd : 0 < d)
     (hN : 0 < N) (x : Covariate d) :
    ∫ y, Real.exp (-(N * exactEuclideanDistance x y)) = spatialExponentialConstant d / N^d := by
  simp_rw [exactEuclideanDistance_eq_norm]
  rw [integral_sub_right_eq_self fun z => Real.exp (-(N * ‖WithLp.toLp 2 z‖))]
  exact ((PiLp.volume_preserving_toLp _).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    _).trans
      ((by
        let := Fin.pos_iff_nonempty.mp hd
        rw [integral_fun_norm_addHaar volume fun r => Real.exp (-(N*r))]
        simp
        have he (r : ℝ) : r^(d-1) = r^((d : ℝ)-1) := by
          rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
        simp_rw [he]
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hN, Real.rpow_natCast]
        unfold spatialExponentialConstant
        ring : ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(N * ‖x‖)) =
        spatialExponentialConstant d / N^d))

/-- A true exponential-series estimate absorbs the quadratic pair defect. -/
theorem pair_defect_exponential_absorption (t) (ht : 0 ≤ t) :
    (1+t)^2 * Real.exp (-(2*t)) ≤ 6 * Real.exp (-t) := by
  have hp := Real.pow_div_factorial_le_exp t ht 2
  have h1 := Real.one_le_exp_iff.mpr ht
  have hpoly : (1+t)^2 ≤ 6 * Real.exp t := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg (-(2*t)))
  rwa [mul_assoc, ← Real.exp_add, show t + -(2*t) = -t by ring] at hh

theorem spatialExponentialConstant_nonneg (d) : 0 ≤ spatialExponentialConstant d := by
  unfold spatialExponentialConstant
  positivity

theorem spatialPatchBox_volume (d) : volume (spatialPatchBox d) = 2^d := by
  simp [spatialPatchBox, Real.volume_Icc_pi]
  norm_num

theorem spatialPatchBox_real_volume (d) : volume.real (spatialPatchBox d) = 2^d := by
  rw [measureReal_def, spatialPatchBox_volume]
  norm_num

instance spatialPatchBox_isFinite (d : ℕ) :
    IsFiniteMeasure (volume.restrict (spatialPatchBox d)) := by
  constructor
  rw [Measure.restrict_apply_univ, spatialPatchBox_volume]
  finiteness

/-- Actual bounded-domain pair integration loses only the first point's volume. -/
theorem exactEuclideanDistance_pair_exponential_integral_le (hd : 0 < d)
     (hT : 0 < T) (S) (hfinite : volume S < ∞) :
    ∫ xy : Covariate d × Covariate d, Real.exp (-(T * exactEuclideanDistance xy.1 xy.2))
      ∂(volume.restrict S).prod (volume.restrict S) ≤ volume.real S * spatialExponentialConstant d / T^d := by
  let μ := volume.restrict S
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hfinite⟩
  have hm :=
    exactEuclideanDistance_continuous (d := d) |>.const_mul T |>.neg |>.rexp.measurable
  have hi : Integrable (fun xy : Covariate d × Covariate d =>
      Real.exp (-(T * exactEuclideanDistance xy.1 xy.2))) (μ.prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun xy => by
      simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hT.le (exactEuclideanDistance_nonneg _ _))))
  rw [integral_prod _ hi]
  have hb x :
      ∫ y, Real.exp _ ∂μ ≤ spatialExponentialConstant d / T^d :=
    (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => by positivity)
      (exactEuclideanDistance_exponential_integrable hd hT x)).trans_eq
        (exactEuclideanDistance_exponential_integral hd hT x)
  exact (integral_mono hi.integral_prod_left (integrable_const _) hb).trans_eq (by simp only [integral_const, μ, measureReal_def, Measure.restrict_apply_univ]; ring)

/-- The source Q=[-1,1]^d pair integral has a genuine fixed spatial constant. -/
theorem spatialPatchBox_pair_exponential_integral_le (hd : 0 < d)
     (hT : 0 < T) :
    ∫ xy : Covariate d × Covariate d, Real.exp (-(T * exactEuclideanDistance xy.1 xy.2))
      ∂(volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d)) ≤
      2^d * spatialExponentialConstant d / T^d := by
  simpa [spatialPatchBox_real_volume] using exactEuclideanDistance_pair_exponential_integral_le hd hT
    (spatialPatchBox d) (by rw [spatialPatchBox_volume]; finiteness)

end NearlyMinimax
