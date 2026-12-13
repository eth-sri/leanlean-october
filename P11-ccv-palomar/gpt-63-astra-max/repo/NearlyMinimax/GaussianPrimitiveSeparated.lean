module

public import NearlyMinimax.GaussianHyperplaneGeometry

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory MvPolynomial ProbabilityTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! A genuine positive Gaussian separated representation of the exact
two-observation affine covariance building block, with bounded factors and
uniform integrated coefficient cost. -/

section
variable (d : ℕ)

abbrev GaussianPrimitiveIndex := (Fin d × Fin d) × (Bool × Bool) × Bool
abbrev GaussianPrimitiveMark := Covariate d × GaussianPrimitiveIndex d

def gaussianPrimitiveMeasure : Measure (GaussianPrimitiveMark d) :=
  (standardGaussianPi d).prod Measure.count

end

section
variable {d : ℕ} (a : Fin d) (lam t : ℝ) (e : GaussianPrimitiveMark d)
  (Z x y : Covariate d) (β β' : Fin d →₀ ℕ) (s : Bool)

def gaussianTrig : ℝ :=
  if s then Real.sin (gaussianPhase (fun l => Real.sqrt (2 * lam * t) * x l) Z)
  else Real.cos (gaussianPhase (fun l => Real.sqrt (2 * lam * t) * x l) Z)

theorem gaussianTrig_abs_le_one :
    |gaussianTrig lam t Z x s| ≤ 1 := by
  cases s <;> simp only [gaussianTrig, Bool.false_eq_true, ite_false, ite_true]
  · exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

theorem gaussianTrig_cos_difference :
    Real.cos (gaussianPhase (gaussianSpatialFrequency lam t x y) Z) =
      ∑ s : Bool, gaussianTrig lam t Z x s * gaussianTrig lam t Z y s := by
  have he : gaussianPhase (gaussianSpatialFrequency lam t x y) Z =
      gaussianPhase (fun l => Real.sqrt (2 * lam * t) * y l) Z -
      gaussianPhase (fun l => Real.sqrt (2 * lam * t) * x l) Z := by
    simp only [gaussianPhase, gaussianSpatialFrequency, Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
    grind
  rw [he, Real.cos_sub]
  simp only [Fintype.sum_bool, gaussianTrig, Bool.false_eq_true, ite_false, ite_true]
  ring

def gaussianAffinePolynomial : MvPolynomial (Fin d) ℝ :=
  if s then C (-8) * X a else C 2

def gaussianAffineFactor (y : Covariate d) : ℝ :=
  if s then 1 else y a / 2

theorem gaussianAffineFactor_abs_le_one {y : Covariate d}
    (hy : |y a| ≤ 2) : |gaussianAffineFactor a s y| ≤ 1 := by
  cases s
  · simp only [gaussianAffineFactor, Bool.false_eq_true, ite_false, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · simp [gaussianAffineFactor]

theorem spatialCardinalAffine_gaussian_expansion :
    spatialCardinalAffine x y =
      ∑ a : Fin d, C (y a - x a) *
        ∑ s : Bool, C (gaussianAffineFactor a s y) * gaussianAffinePolynomial a s := by
  unfold spatialCardinalAffine
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Fintype.sum_bool, gaussianAffineFactor, gaussianAffinePolynomial,
    Bool.false_eq_true, ite_false, ite_true]
  grind

theorem spatialCardinalAffine_gaussian_coeff :
    (spatialCardinalAffine x y).coeff β =
      ∑ a : Fin d, (y a - x a) *
        ∑ s : Bool, gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β := by
  rw [spatialCardinalAffine_gaussian_expansion]
  simp only [coeff_sum, coeff_C_mul]

def gaussianPrimitiveLeft : ℝ :=
  gaussianTrig lam t e.1 x e.2.2.2

def gaussianPrimitiveRight : ℝ :=
  gaussianTrig lam t e.1 y e.2.2.2 *
    gaussianAffineFactor e.2.1.1 e.2.2.1.1 y * gaussianAffineFactor e.2.1.2 e.2.2.1.2 y

def gaussianPrimitiveAmplitude : ℝ :=
  lam / 2 * gaussianHermite e.2.1.1 e.2.1.2 e.1 *
    (gaussianAffinePolynomial e.2.1.1 e.2.2.1.1).coeff β *
      (gaussianAffinePolynomial e.2.1.2 e.2.2.1.2).coeff β'

theorem gaussianPrimitiveRight_bound
    (hy : ∀ a, |y a| ≤ 2) : |gaussianPrimitiveRight lam t e y| ≤ 1 := by
  unfold gaussianPrimitiveRight
  rw [abs_mul, abs_mul]
  have h1 := gaussianTrig_abs_le_one lam t e.1 y e.2.2.2
  have h2 := gaussianAffineFactor_abs_le_one e.2.1.1 e.2.2.1.1 (hy _)
  have h3 := gaussianAffineFactor_abs_le_one e.2.1.2 e.2.2.1.2 (hy _)
  bound

theorem gaussianPrimitiveAmplitude_measurable :
    Measurable (fun e : GaussianPrimitiveMark d => gaussianPrimitiveAmplitude lam e β β') := by
  apply measurable_from_prod_countable_left
  intro h
  unfold gaussianPrimitiveAmplitude
  dsimp only
  have hm : Measurable (fun Z : Covariate d => gaussianHermite h.1.1 h.1.2 Z) :=
    measurable_const.sub ((measurable_pi_apply _).mul (measurable_pi_apply _))
  fun_prop

theorem gaussianPrimitiveAmplitude_slice_integrable
    (h : GaussianPrimitiveIndex d) :
    Integrable (fun Z => gaussianPrimitiveAmplitude lam (Z, h) β β') (standardGaussianPi d) := by
  change Integrable (fun Z => lam / 2 * gaussianHermite h.1.1 h.1.2 Z *
    (gaussianAffinePolynomial h.1.1 h.2.1.1).coeff β *
    (gaussianAffinePolynomial h.1.2 h.2.1.2).coeff β') (standardGaussianPi d)
  exact (((gaussianHermite_integrable h.1.1 h.1.2).const_mul _).mul_const _).mul_const _

end

theorem finite_injective_indicator_sum_le_one {I X : Type*} [Fintype I] [DecidableEq X]
    {f : I → X} (hf : Function.Injective f) (x : X) :
    (∑ i, if x = f i then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases hx : ∃ i, f i = x
  · obtain ⟨i, hi⟩ := hx
    have he (j : I) : x = f j ↔ j = i := by
      rw [← hi]
      exact ⟨fun h => (hf h).symm, fun h => by rw [h]⟩
    simp [*]
  · have he (j : I) : x ≠ f j := fun h => hx ⟨j, h.symm⟩
    simp [*]

section
variable {d : ℕ} {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (x y Z : Covariate d)
  (β β' : Fin d →₀ ℕ)

theorem gaussianPrimitive_finite_action :
    (∑ h : GaussianPrimitiveIndex d,
      gaussianPrimitiveLeft lam t (Z, h) x * gaussianPrimitiveRight lam t (Z, h) y *
        gaussianPrimitiveAmplitude lam (Z, h) β β') =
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
  have hphase (s s' : Bool) :
      (∑ p : Bool, gaussianPrimitiveLeft lam t (Z, ((a, b), ((s, s'), p))) x *
        gaussianPrimitiveRight lam t (Z, ((a, b), ((s, s'), p))) y *
          gaussianPrimitiveAmplitude lam (Z, ((a, b), ((s, s'), p))) β β') =
      (lam / 2 * gaussianHermite a b Z * Real.cos
        (gaussianPhase (gaussianSpatialFrequency lam t x y) Z)) *
          (gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β) *
          (gaussianAffineFactor b s' y * (gaussianAffinePolynomial b s').coeff β') := by
    rw [gaussianTrig_cos_difference]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    unfold gaussianPrimitiveLeft gaussianPrimitiveRight gaussianPrimitiveAmplitude
    ring
  simp_rw [hphase]
  have he := Fintype.sum_mul_sum
    (fun s : Bool => gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β)
    (fun s' : Bool => gaussianAffineFactor b s' y * (gaussianAffinePolynomial b s').coeff β')
  calc
    _ = (lam / 2 * gaussianHermite a b Z * Real.cos
        (gaussianPhase (gaussianSpatialFrequency lam t x y) Z)) *
        (∑ s : Bool, ∑ s' : Bool,
          (gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β) *
          (gaussianAffineFactor b s' y * (gaussianAffinePolynomial b s').coeff β')) := by
      simp only [Finset.mul_sum]
      ring
    _ = _ := by grind

theorem gaussianPrimitive_observable_integrable :
    Integrable (fun e : GaussianPrimitiveMark d => gaussianPrimitiveLeft lam t e x *
      gaussianPrimitiveRight lam t e y * gaussianPrimitiveAmplitude lam e β β')
      (gaussianPrimitiveMeasure d) := by
  let L := ∑ h : GaussianPrimitiveIndex d,
    |gaussianAffineFactor h.1.1 h.2.1.1 y * gaussianAffineFactor h.1.2 h.2.1.2 y|
  have gaussianPrimitiveLeft_measurable :
      Measurable (fun e : GaussianPrimitiveMark d => gaussianPrimitiveLeft lam t e x) := by
    apply measurable_from_prod_countable_left
    intro h
    change Measurable (fun Z : Covariate d => gaussianTrig lam t Z x h.2.2)
    cases h.2.2 <;> simp only [gaussianTrig, Bool.false_eq_true, ite_false, ite_true] <;>
      unfold gaussianPhase <;> fun_prop
  have hm : Measurable (fun e : GaussianPrimitiveMark d =>
      gaussianPrimitiveLeft lam t e x * gaussianPrimitiveRight lam t e y) :=
    gaussianPrimitiveLeft_measurable.mul (by
        apply measurable_from_prod_countable_left
        intro h
        unfold gaussianPrimitiveRight
        dsimp only
        have hm : Measurable (fun Z : Covariate d => gaussianTrig lam t Z y h.2.2) := by
          cases h.2.2 <;> simp only [gaussianTrig, Bool.false_eq_true, ite_false, ite_true] <;>
            unfold gaussianPhase <;> fun_prop
        fun_prop)
  have hb (e : GaussianPrimitiveMark d) :
      ‖gaussianPrimitiveLeft lam t e x * gaussianPrimitiveRight lam t e y‖ ≤ L := by
    unfold gaussianPrimitiveLeft gaussianPrimitiveRight
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have htrig := mul_le_mul (gaussianTrig_abs_le_one lam t e.1 x e.2.2.2)
      (gaussianTrig_abs_le_one lam t e.1 y e.2.2.2) (abs_nonneg _) (by norm_num)
    have hl : |gaussianAffineFactor e.2.1.1 e.2.2.1.1 y| *
        |gaussianAffineFactor e.2.1.2 e.2.2.1.2 y| ≤ L := by
      dsimp [L]
      rw [← abs_mul]
      exact Finset.single_le_sum (fun h _ => abs_nonneg
        (gaussianAffineFactor h.1.1 h.2.1.1 y * gaussianAffineFactor h.1.2 h.2.1.2 y))
        (Finset.mem_univ e.2)
    refine Eq.trans_le ?_ ((mul_le_mul_of_nonneg_right htrig (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (by simpa using hl))
    ring
  have gaussianPrimitiveAmplitude_integrable :
      Integrable (fun e : GaussianPrimitiveMark d => gaussianPrimitiveAmplitude lam e β β')
        (gaussianPrimitiveMeasure d) :=
    joint_finite_integrable
      (fun h => (gaussianPrimitiveAmplitude_measurable lam β β').comp
        (measurable_id.prodMk measurable_const))
      (gaussianPrimitiveAmplitude_slice_integrable lam β β')
  have hi := gaussianPrimitiveAmplitude_integrable.mul_bdd hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  grind

include hlam ht

/-- Exact coefficientwise positive separated representation of the original
G_t affine covariance. All Fourier, Fubini, and coefficient identities are
derived from the actual Gaussian product law. -/
theorem gaussianPrimitive_separated_exact :
    t * lam ^ 2 * Real.exp (-(t * lam * spatialSquaredDistance x y)) *
      (spatialCardinalAffine x y).coeff β * (spatialCardinalAffine x y).coeff β' =
      ∫ e, gaussianPrimitiveLeft lam t e x * gaussianPrimitiveRight lam t e y *
        gaussianPrimitiveAmplitude lam e β β' ∂gaussianPrimitiveMeasure d := by
  rw [gaussianPrimitiveMeasure, integral_prod _ (gaussianPrimitive_observable_integrable x y β β')]
  simp only [integral_count, gaussianPrimitive_finite_action]
  let va := fun a : Fin d => ∑ s : Bool, gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β
  let vb := fun b : Fin d => ∑ s : Bool, gaussianAffineFactor b s y * (gaussianAffinePolynomial b s).coeff β'
  have hi (a b : Fin d) : Integrable (fun Z : Covariate d => gaussianHermite a b Z * va a * vb b *
      Real.cos (gaussianPhase (gaussianSpatialFrequency lam t x y) Z)) (standardGaussianPi d) := by
    have hm : Measurable (fun Z : Covariate d => Real.cos
        (gaussianPhase (gaussianSpatialFrequency lam t x y) Z)) := by
      unfold gaussianPhase
      fun_prop
    exact (((gaussianHermite_integrable a b).mul_const (va a)).mul_const (vb b)).mul_bdd
      hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun Z => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))
  change _ = ∫ Z, lam / 2 * ∑ a : Fin d, ∑ b : Fin d,
    gaussianHermite a b Z * va a * vb b * Real.cos
      (gaussianPhase (gaussianSpatialFrequency lam t x y) Z) ∂standardGaussianPi d
  rw [integral_const_mul, integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  simp_rw [integral_finsetSum _ (fun b _ => hi _ b)]
  rw [spatialCardinalAffine_gaussian_coeff, spatialCardinalAffine_gaussian_coeff]
  change
    t * lam ^ 2 * Real.exp (-(t * lam * spatialSquaredDistance x y)) *
      (∑ a, (y a - x a) * va a) * (∑ b, (y b - x b) * vb b) =
      lam / 2 * ∑ a : Fin d, ∑ b : Fin d,
        ∫ Z, gaussianHermite a b Z * va a * vb b *
          Real.cos (gaussianPhase (gaussianSpatialFrequency lam t x y) Z) ∂standardGaussianPi d
  simp_rw [standardGaussian_hermite_cos_integral_const,
    gaussianSpatialFrequency_squared lam t hlam ht x y]
  ring
  unfold gaussianSpatialFrequency
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * t)
  grind

omit hlam ht

theorem gaussianPrimitiveMeasure_finite {d : ℕ} : IsFiniteMeasure (gaussianPrimitiveMeasure d) := by
  unfold gaussianPrimitiveMeasure
  infer_instance

theorem gaussianPrimitiveRight_scale_measurable :
    Measurable (fun z : ℝ × GaussianPrimitiveMark d => gaussianPrimitiveRight lam z.1 z.2 y) := by
  have hm : Measurable (fun z : (ℝ × Covariate d) × GaussianPrimitiveIndex d =>
      gaussianPrimitiveRight lam z.1.1 (z.1.2, z.2) y) := by
    apply measurable_from_prod_countable_left
    intro h
    change Measurable (fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 y h.2.2 *
      gaussianAffineFactor h.1.1 h.2.1.1 y * gaussianAffineFactor h.1.2 h.2.1.2 y)
    have ht : Measurable (fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 y h.2.2) := by
      cases h.2.2 <;> simp only [gaussianTrig, Bool.false_eq_true, ite_false, ite_true] <;>
        unfold gaussianPhase <;> fun_prop
    fun_prop
  exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

end

/-! Actual polynomial products in the Gaussian separated marks are single
monomials. Their frame coefficient cost is exponential only in the number
of factors, uniformly in the ambient frame order. -/

section
variable {d : ℕ} (a : Fin d) (s : Bool)

def gaussianAffineExponent : Fin d →₀ ℕ :=
  if s then Finsupp.single a 1 else 0

def gaussianAffineCoefficient : ℝ := if s then -8 else 2

theorem gaussianAffinePolynomial_monomial :
    gaussianAffinePolynomial a s =
      monomial (gaussianAffineExponent a s) (gaussianAffineCoefficient s) := by
  cases s <;> simp only [gaussianAffinePolynomial, gaussianAffineExponent, gaussianAffineCoefficient,
    Bool.false_eq_true, ite_false, ite_true, C_apply, X, monomial_mul_monomial,
    zero_add, mul_one]

end

section
variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] {d D : ℕ} (a : κ → Fin d) (s : κ → Bool)

def gaussianPolynomialProduct : MvPolynomial (Fin d) ℝ := ∏ i, gaussianAffinePolynomial (a i) (s i)

theorem gaussianPolynomialProduct_monomial :
    gaussianPolynomialProduct a s =
      monomial (∑ i, gaussianAffineExponent (a i) (s i)) (∏ i, gaussianAffineCoefficient (s i)) := by
  unfold gaussianPolynomialProduct
  simp_rw [gaussianAffinePolynomial_monomial]
  exact (monomial_sum_prod _ _ _).symm

theorem gaussianPolynomialProduct_coefficient_bound :
    |∏ i, gaussianAffineCoefficient (s i)| ≤ (8 : ℝ) ^ Fintype.card κ := by
  rw [Finset.abs_prod]
  trans ∏ _i : κ, (8 : ℝ)
  · exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => by cases (s i) <;> norm_num [gaussianAffineCoefficient])
  simp

theorem gaussianPolynomialProduct_frame_cost :
    (∑ β : HighFrameIndex d D, |highFrameCoefficients (gaussianPolynomialProduct a s) β|) ≤
      (8 : ℝ) ^ Fintype.card κ := by
  classical
  have hinj : Function.Injective (fun β : HighFrameIndex d D => polynomialBoxExponent β.val) := fun β β' h =>
    Subtype.ext (polynomial_box_exponent_injective h)
  rw [gaussianPolynomialProduct_monomial]
  have he (β : HighFrameIndex d D) :
      |highFrameCoefficients (monomial (∑ i, gaussianAffineExponent (a i) (s i))
        (∏ i, gaussianAffineCoefficient (s i))) β| =
      |∏ i, gaussianAffineCoefficient (s i)| *
        (if (∑ i, gaussianAffineExponent (a i) (s i)) = polynomialBoxExponent β.val then 1 else 0) := by
    simp only [highFrameCoefficients, coeff_monomial]
    split_ifs <;> simp
  simp_rw [he]
  rw [← Finset.mul_sum]
  have h := finite_injective_indicator_sum_le_one hinj (∑ i, gaussianAffineExponent (a i) (s i))
  apply le_trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  simpa only [mul_one] using gaussianPolynomialProduct_coefficient_bound s

end

/-! Genuine product Gaussian mark amplitudes: measurability, integrability,
and exponential coefficient cost, with no prescribed tensor budget. -/

instance gaussianPrimitiveMeasure_isFinite (d : ℕ) : IsFiniteMeasure (gaussianPrimitiveMeasure d) :=
  gaussianPrimitiveMeasure_finite

section
variable (κ : Type*) (d : ℕ) (lam : ℝ)

def gaussianPrimitiveScalar (e : GaussianPrimitiveMark d) : ℝ :=
  lam / 2 * gaussianHermite e.2.1.1 e.2.1.2 e.1

theorem gaussianPrimitiveScalar_measurable :
    Measurable (gaussianPrimitiveScalar d lam) := by
  apply measurable_from_prod_countable_left
  intro h
  change Measurable (fun Z : Covariate d => lam / 2 * gaussianHermite h.1.1 h.1.2 Z)
  have hm : Measurable (fun Z : Covariate d => gaussianHermite h.1.1 h.1.2 Z) :=
    measurable_const.sub ((measurable_pi_apply _).mul (measurable_pi_apply _))
  fun_prop

theorem gaussianPrimitiveScalar_slice_integrable (h : GaussianPrimitiveIndex d) :
    Integrable (fun Z => gaussianPrimitiveScalar d lam (Z, h)) (standardGaussianPi d) := by
  change Integrable (fun Z => lam / 2 * gaussianHermite h.1.1 h.1.2 Z) _
  exact (gaussianHermite_integrable h.1.1 h.1.2).const_mul _

theorem gaussianPrimitiveScalar_integrable :
    Integrable (gaussianPrimitiveScalar d lam) (gaussianPrimitiveMeasure d) :=
  joint_finite_integrable
    (fun h => (gaussianPrimitiveScalar_measurable d lam).comp (measurable_id.prodMk measurable_const))
    (gaussianPrimitiveScalar_slice_integrable d lam)

abbrev GaussianTensorMark := κ → GaussianPrimitiveMark d

def gaussianTensorMeasure [Fintype κ] (d : ℕ) : Measure (GaussianTensorMark κ d) :=
  Measure.pi (fun _ => gaussianPrimitiveMeasure d)

end

section
variable {E I κ : Type*} [Fintype κ] {d D : ℕ} (lam : ℝ) (t : κ → ℝ)
  (x y : κ → Covariate d) (e : GaussianTensorMark κ d) (β β' : HighFrameIndex d D)

def gaussianTensorScalar : ℝ :=
  ∏ i, gaussianPrimitiveScalar d lam (e i)

def gaussianTensorLeftPolynomial :
    MvPolynomial (Fin d) ℝ :=
  gaussianPolynomialProduct (fun i => (e i).2.1.1) (fun i => (e i).2.2.1.1)

def gaussianTensorRightPolynomial :
    MvPolynomial (Fin d) ℝ :=
  gaussianPolynomialProduct (fun i => (e i).2.1.2) (fun i => (e i).2.2.1.2)

def gaussianTensorFrameAmplitude : ℝ :=
  gaussianTensorScalar lam e * highFrameCoefficients (gaussianTensorLeftPolynomial e) β *
    highFrameCoefficients (gaussianTensorRightPolynomial e) β'

theorem gaussianTensorMeasure_finite (κ : Type*) [Fintype κ] (d : ℕ) :
    IsFiniteMeasure (gaussianTensorMeasure κ d) := by
  letI : IsFiniteMeasure (gaussianPrimitiveMeasure d) := gaussianPrimitiveMeasure_finite
  unfold gaussianTensorMeasure
  infer_instance

theorem gaussianTensorScalar_integrable :
    Integrable (gaussianTensorScalar (κ := κ) (d := d) lam) (gaussianTensorMeasure κ d) :=
  Integrable.fintype_prod (fun _ : κ => gaussianPrimitiveScalar_integrable d lam)

theorem gaussianTensorScalar_abs_integral :
    (∫ e, |gaussianTensorScalar (κ := κ) (d := d) lam e| ∂gaussianTensorMeasure κ d) ≤
      (8 * |lam| * (d : ℝ) ^ 2) ^ Fintype.card κ := by
  unfold gaussianTensorScalar gaussianTensorMeasure
  simp only [Finset.abs_prod]
  rw [integral_fintype_prod_eq_prod (fun (_ : κ) e => |gaussianPrimitiveScalar d lam e|)]
  trans ∏ _i : κ, (8 * |lam| * (d : ℝ) ^ 2)
  · exact Finset.prod_le_prod₀
      (fun _ _ => integral_nonneg (fun _ => abs_nonneg _))
      (fun _ _ => by
        have hs (h : GaussianPrimitiveIndex d) :
            (∫ Z, |gaussianPrimitiveScalar d lam (Z, h)| ∂standardGaussianPi d) ≤ |lam| := by
          change (∫ Z, |lam / 2 * gaussianHermite h.1.1 h.1.2 Z| ∂standardGaussianPi d) ≤ |lam|
          simp only [abs_mul, integral_const_mul]
          have hm := mul_le_mul_of_nonneg_left (standardGaussian_hermite_abs_integral_le_two h.1.1 h.1.2)
            (abs_nonneg (lam / 2))
          grind
        rw [gaussianPrimitiveMeasure, integral_prod_symm _ (gaussianPrimitiveScalar_integrable d lam).abs,
          integral_count]
        have hm := Finset.sum_le_sum (s := Finset.univ) (fun h _ => hs h)
        convert hm using 1 <;> simp [GaussianPrimitiveIndex, Fintype.card_prod, pow_two] <;> ring)
  simp

theorem gaussianTensorPolynomial_coeff_measurable
    (a : GaussianPrimitiveIndex d → Fin d) (s : GaussianPrimitiveIndex d → Bool) {β : Fin d →₀ ℕ} :
    Measurable (fun e : GaussianTensorMark κ d =>
      (gaussianPolynomialProduct (fun i => a (e i).2) (fun i => s (e i).2)).coeff β) := by
  have hf : Measurable (fun h : κ → GaussianPrimitiveIndex d =>
      (gaussianPolynomialProduct (fun i => a (h i)) (fun i => s (h i))).coeff β) := measurable_of_countable _
  exact hf.comp (measurable_pi_iff.mpr (fun i => measurable_snd.comp (measurable_pi_apply i)))

theorem gaussianTensorFrameAmplitude_measurable :
    Measurable (fun e : GaussianTensorMark κ d => gaussianTensorFrameAmplitude lam e β β') := by
  exact ((show Measurable (gaussianTensorScalar (κ := κ) (d := d) lam) from Finset.measurable_fun_prod _ (fun i _ =>
      (gaussianPrimitiveScalar_measurable d lam).comp (measurable_pi_apply i))).mul
        (gaussianTensorPolynomial_coeff_measurable (κ := κ) (d := d)
          (fun h => h.1.1) (fun h => h.2.1.1))).mul
        (gaussianTensorPolynomial_coeff_measurable (κ := κ) (d := d)
          (fun h => h.1.2) (fun h => h.2.1.2))

theorem gaussianTensorFrameAmplitude_cost_bound :
    separatedMatrixCost (gaussianTensorFrameAmplitude (D := D) lam) e ≤
      |gaussianTensorScalar lam e| * (8 : ℝ) ^ (2 * Fintype.card κ) := by
  let a := (fun i : κ => (e i).2.1.1)
  let s := fun i => (e i).2.2.1.1
  let b := (fun i : κ => (e i).2.1.2)
  let s' := fun i => (e i).2.2.1.2
  let c := gaussianTensorScalar lam e
  have h :
      (∑ β : HighFrameIndex d D, ∑ β' : HighFrameIndex d D,
        |c * highFrameCoefficients (gaussianPolynomialProduct a s) β *
          highFrameCoefficients (gaussianPolynomialProduct b s') β'|) ≤
        |c| * (8 : ℝ) ^ (Fintype.card κ + Fintype.card κ) := by
    have he : (∑ β : HighFrameIndex d D, ∑ β' : HighFrameIndex d D,
        |c * highFrameCoefficients (gaussianPolynomialProduct a s) β *
          highFrameCoefficients (gaussianPolynomialProduct b s') β'|) =
        |c| * (∑ β : HighFrameIndex d D, |highFrameCoefficients (gaussianPolynomialProduct a s) β|) *
        (∑ β' : HighFrameIndex d D, |highFrameCoefficients (gaussianPolynomialProduct b s') β'|) := by
      simp only [abs_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [he, pow_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    exact mul_le_mul (gaussianPolynomialProduct_frame_cost a s)
      (gaussianPolynomialProduct_frame_cost b s')
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
  simpa only [two_mul, separatedMatrixCost, gaussianTensorFrameAmplitude,
    gaussianTensorLeftPolynomial, gaussianTensorRightPolynomial] using h

theorem gaussianTensorFrameAmplitude_cost_integrable :
    Integrable (separatedMatrixCost (gaussianTensorFrameAmplitude (κ := κ) (d := d) (D := D) lam))
      (gaussianTensorMeasure κ d) := by
  apply ((gaussianTensorScalar_integrable (κ := κ) (d := d) lam).abs.mul_const
    ((8 : ℝ) ^ (2 * Fintype.card κ))).mono'
    (show Measurable (separatedMatrixCost (gaussianTensorFrameAmplitude (κ := κ) (d := d)
  (D := D) lam)) from Finset.measurable_fun_sum _ (fun β _ => Finset.measurable_fun_sum _
    (fun β' _ => (gaussianTensorFrameAmplitude_measurable lam β β').abs))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro e
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg
    (fun β _ => Finset.sum_nonneg (fun β' _ => abs_nonneg _)))]
  exact gaussianTensorFrameAmplitude_cost_bound lam e

theorem gaussianTensorFrameAmplitude_integrated_cost :
    (∫ e, separatedMatrixCost (gaussianTensorFrameAmplitude (κ := κ) (d := d) (D := D) lam) e
      ∂gaussianTensorMeasure κ d) ≤ (512 * |lam| * (d : ℝ) ^ 2) ^ Fintype.card κ := by
  have hm := integral_mono (gaussianTensorFrameAmplitude_cost_integrable (κ := κ) (d := d) (D := D) lam)
    ((gaussianTensorScalar_integrable (κ := κ) (d := d) lam).abs.mul_const ((8 : ℝ) ^ (2 * Fintype.card κ)))
    (gaussianTensorFrameAmplitude_cost_bound lam)
  rw [integral_mul_const] at hm
  apply hm.trans
  apply
    (mul_le_mul_of_nonneg_right (gaussianTensorScalar_abs_integral (κ := κ) (d := d) lam)
      (by positivity : 0 ≤ (8 : ℝ) ^ (2 * Fintype.card κ))).trans_eq
  rw [pow_mul, ← mul_pow]
  ring

def gaussianTensorAmplitude
    (β β' : Fin d →₀ ℕ) : ℝ :=
  gaussianTensorScalar lam e * (gaussianTensorLeftPolynomial e).coeff β *
    (gaussianTensorRightPolynomial e).coeff β'

def gaussianTensorObservable : ℝ :=
  ∏ i, gaussianPrimitiveLeft lam (t i) (e i) (x i) * gaussianPrimitiveRight lam (t i) (e i) (y i)

def realMatrixSymmetrize (A : I → I → ℝ) (i j : I) : ℝ := (A i j + A j i) / 2

theorem separatedMatrixCost_symmetrize_le [Fintype I] [DecidableEq I]
    {A : E → I → I → ℝ} (e : E) :
    separatedMatrixCost (fun e => realMatrixSymmetrize (A e)) e ≤ separatedMatrixCost A e := by
  calc
    _ ≤ ∑ i : I, ∑ j : I, (|A e i j| + |A e j i|) / 2 := Finset.sum_le_sum
      (fun i _ => Finset.sum_le_sum (fun j _ => by
          unfold realMatrixSymmetrize
          grind))
    _ = separatedMatrixCost A e := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j : I => |A e j i|)]
      unfold separatedMatrixCost
      ring

def gaussianTensorSymmetricAmplitude : HighFrameIndex d D → HighFrameIndex d D → ℝ :=
  realMatrixSymmetrize (gaussianTensorFrameAmplitude lam e)

theorem gaussianTensorSymmetricAmplitude_measurable :
    Measurable (fun e : GaussianTensorMark κ d => gaussianTensorSymmetricAmplitude lam e β β') :=
  ((gaussianTensorFrameAmplitude_measurable lam β β').add
    (gaussianTensorFrameAmplitude_measurable lam β' β)).div_const 2

theorem gaussianTensorSymmetricAmplitude_cost_integrable :
    Integrable (separatedMatrixCost (gaussianTensorSymmetricAmplitude (κ := κ) (d := d) (D := D) lam))
      (gaussianTensorMeasure κ d) := by
  apply (gaussianTensorFrameAmplitude_cost_integrable (κ := κ) (d := d) (D := D) lam).mono'

      (Finset.measurable_fun_sum _ (fun β _ => Finset.measurable_fun_sum _
        (fun β' _ => (gaussianTensorSymmetricAmplitude_measurable lam β β').abs))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro e
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg
    (fun β _ => Finset.sum_nonneg (fun β' _ => abs_nonneg _)))]
  exact separatedMatrixCost_symmetrize_le e

theorem gaussianTensorSymmetricAmplitude_integrated_cost :
    (∫ e, separatedMatrixCost (gaussianTensorSymmetricAmplitude (κ := κ) (d := d) (D := D) lam) e
      ∂gaussianTensorMeasure κ d) ≤ (512 * |lam| * (d : ℝ) ^ 2) ^ Fintype.card κ :=
  (integral_mono (gaussianTensorSymmetricAmplitude_cost_integrable lam)
    (gaussianTensorFrameAmplitude_cost_integrable lam)
    (separatedMatrixCost_symmetrize_le)).trans (gaussianTensorFrameAmplitude_integrated_cost lam)

end

section
/-! Coefficient moment tensorization under actual finite product measures.
Only the primitive weighted coefficient pairs need to be integrable. -/

variable {σ E F : Type*} [DecidableEq σ] [MeasurableSpace E] [MeasurableSpace F]

def polynomialPairMoment (w : E → ℝ) (P P' : E → MvPolynomial σ ℝ)
    (β β' : σ →₀ ℕ) (e : E) : ℝ := w e * (P e).coeff β * (P' e).coeff β'

section
variable (μ : Measure E) {ν : Measure F} [SigmaFinite μ] [SigmaFinite ν] {w : E → ℝ}
  {v : F → ℝ} {P P' : E → MvPolynomial σ ℝ} {Q Q' : F → MvPolynomial σ ℝ}
  (hP : ∀ β β', Integrable (polynomialPairMoment w P P' β β') μ)
  (hQ : ∀ β β', Integrable (polynomialPairMoment v Q Q' β β') ν) (β β' : σ →₀ ℕ)

theorem polynomialPairMoment_mul_expansion
    (z : E × F) :
    polynomialPairMoment (fun z : E × F => w z.1 * v z.2)
      (fun z => P z.1 * Q z.2) (fun z => P' z.1 * Q' z.2) β β' z =
      ∑ b ∈ _root_.Finset.HasAntidiagonal.antidiagonal β,
        ∑ b' ∈ _root_.Finset.HasAntidiagonal.antidiagonal β',
        polynomialPairMoment w P P' b.1 b'.1 z.1 *
          polynomialPairMoment v Q Q' b.2 b'.2 z.2 := by
  unfold polynomialPairMoment
  rw [coeff_mul, coeff_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  grind

include hP hQ

theorem polynomialPairMoment_product_integrable :
    Integrable (polynomialPairMoment (fun z : E × F => w z.1 * v z.2)
      (fun z => P z.1 * Q z.2) (fun z => P' z.1 * Q' z.2) β β') (μ.prod ν) := by
  change Integrable (fun z : E × F => polynomialPairMoment
    (fun z : E × F => w z.1 * v z.2) (fun z => P z.1 * Q z.2)
    (fun z => P' z.1 * Q' z.2) β β' z) (μ.prod ν)
  simp_rw [polynomialPairMoment_mul_expansion]
  exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ =>
    (hP b.1 b'.1).mul_prod (hQ b.2 b'.2)

theorem polynomialPairMoment_product_integral
    {p p' q q' : MvPolynomial σ ℝ} {a b : ℝ}
    (hEP : ∀ β β', (∫ e, polynomialPairMoment w P P' β β' e ∂μ) =
      a * p.coeff β * p'.coeff β')
    (hEQ : ∀ β β', (∫ e, polynomialPairMoment v Q Q' β β' e ∂ν) =
      b * q.coeff β * q'.coeff β') {β β' : σ →₀ ℕ} :
    (∫ z, polynomialPairMoment (fun z : E × F => w z.1 * v z.2)
      (fun z => P z.1 * Q z.2) (fun z => P' z.1 * Q' z.2) β β' z ∂μ.prod ν) =
      (a * b) * (p * q).coeff β * (p' * q').coeff β' := by
  simp_rw [polynomialPairMoment_mul_expansion]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun c' _ =>
    (hP c.1 c'.1).mul_prod (hQ c.2 c'.2))]
  simp_rw [integral_finsetSum _ (fun (c' : (σ →₀ ℕ) × (σ →₀ ℕ)) _ =>
    (hP _ c'.1).mul_prod (hQ _ c'.2)), integral_prod_mul, hEP, hEQ]
  rw [coeff_mul, coeff_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  grind

def tensorPolynomialPairMoment {n : ℕ} (w : Fin n → E → ℝ)
    (P P' : Fin n → E → MvPolynomial σ ℝ) (β β' : σ →₀ ℕ)
    (e : Fin n → E) : ℝ :=
  (∏ j, w j (e j)) * (∏ j, P j (e j)).coeff β * (∏ j, P' j (e j)).coeff β'

omit hP hQ

theorem tensorPolynomialPairMoment_fin
    (n : ℕ)
    (w : Fin n → E → ℝ) (P P' : Fin n → E → MvPolynomial σ ℝ)
    (p p' : Fin n → MvPolynomial σ ℝ) (a : Fin n → ℝ)
    (hi : ∀ j β β', Integrable (polynomialPairMoment (w j) (P j) (P' j) β β') μ)
    (he : ∀ j β β', (∫ e, polynomialPairMoment (w j) (P j) (P' j) β β' e ∂μ) =
      a j * (p j).coeff β * (p' j).coeff β') :
    ∀ β β', Integrable (tensorPolynomialPairMoment w P P' β β') (Measure.pi (fun _ => μ)) ∧
      (∫ e, tensorPolynomialPairMoment w P P' β β' e ∂Measure.pi (fun _ => μ)) =
        (∏ j, a j) * (∏ j, p j).coeff β * (∏ j, p' j).coeff β' := by
  induction n with
  | zero =>
    intro β β'
    have hprob : IsProbabilityMeasure (Measure.pi (fun _ : Fin 0 => μ)) := by
      constructor
      rw [Measure.pi_empty_univ]
    let _ := hprob
    constructor
    · simp
    · simp only [tensorPolynomialPairMoment, Finset.univ_eq_empty, Finset.prod_empty,
        integral_const, probReal_univ, one_smul]
  | succ n ih =>
    intro β β'
    let W (x : Fin n → E) := ∏ j, w j.succ (x j)
    let Q (x : Fin n → E) := ∏ j, P j.succ (x j)
    let Q' (x : Fin n → E) := ∏ j, P' j.succ (x j)
    have htail := ih (fun j => w j.succ) (fun j => P j.succ) (fun j => P' j.succ)
      (fun j => p j.succ) (fun j => p' j.succ) (fun j => a j.succ)
      (fun j => hi j.succ) (fun j => he j.succ)
    have hiTail := fun b b' => (htail b b').1
    have heTail := fun b b' => (htail b b').2
    let G := polynomialPairMoment (fun z : E × (Fin n → E) => w 0 z.1 * W z.2)
      (fun z => P 0 z.1 * Q z.2) (fun z => P' 0 z.1 * Q' z.2) β β'
    have hGi :=
      polynomialPairMoment_product_integrable μ
        (hi 0) hiTail β β'
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hcomp : (tensorPolynomialPairMoment w P P' β β') ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm = G := by
      funext z
      simp only [Function.comp_def, tensorPolynomialPairMoment,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove, G, W, Q, Q',
        polynomialPairMoment, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, cast_eq]
    constructor
    · rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      grind
    · rw [← hmp.integral_comp']
      change (∫ x, ((tensorPolynomialPairMoment w P P' β β') ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm) x
        ∂μ.prod (Measure.pi (fun _ : Fin n => μ))) = _
      rw [hcomp, polynomialPairMoment_product_integral μ
          (hi 0) hiTail (he 0) heTail]
      simp only [Fin.prod_univ_succ]

end

variable {κ : Type*} [Fintype κ] {μ : Measure E} [SigmaFinite μ] (w : κ → E → ℝ)
  (P P' : κ → E → MvPolynomial σ ℝ) {p p' : κ → MvPolynomial σ ℝ} {a : κ → ℝ}
  (hi : ∀ j β β', Integrable (polynomialPairMoment (w j) (P j) (P' j) β β') μ)
  (he : ∀ j β β', (∫ e, polynomialPairMoment (w j) (P j) (P' j) β β' e ∂μ) =
      a j * (p j).coeff β * (p' j).coeff β') (β β' : σ →₀ ℕ)

def tensorPolynomialPairMoment_fintype
    (e : κ → E) : ℝ :=
  (∏ j, w j (e j)) * (∏ j, P j (e j)).coeff β * (∏ j, P' j (e j)).coeff β'

include hi he

theorem tensorPolynomialPairMoment_fintype_integral :
    Integrable (tensorPolynomialPairMoment_fintype w P P' β β') (Measure.pi (fun _ => μ)) ∧
      (∫ e, tensorPolynomialPairMoment_fintype w P P' β β' e ∂Measure.pi (fun _ => μ)) =
        (∏ j, a j) * (∏ j, p j).coeff β * (∏ j, p' j).coeff β' := by
  classical
  let e := (Fintype.equivFin κ).symm
  have h := tensorPolynomialPairMoment_fin μ (Fintype.card κ)
    (fun j => w (e j)) (fun j => P (e j)) (fun j => P' (e j))
    (fun j => p (e j)) (fun j => p' (e j)) (fun j => a (e j))
    (fun j => hi (e j)) (fun j => he (e j)) β β'
  have hmp := measurePreserving_piCongrLeft (fun _ : κ => μ) e
  have hcomp : (tensorPolynomialPairMoment_fintype w P P' β β') ∘
      MeasurableEquiv.piCongrLeft (fun _ : κ => E) e =
      tensorPolynomialPairMoment (fun j => w (e j)) (fun j => P (e j))
        (fun j => P' (e j)) β β' := by
    funext x
    simp only [Function.comp_def, tensorPolynomialPairMoment_fintype,
      tensorPolynomialPairMoment, ← e.prod_comp, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply]
  constructor
  · rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), hcomp]
    exact h.1
  · rw [← hmp.integral_comp']
    change (∫ x, ((tensorPolynomialPairMoment_fintype w P P' β β') ∘
      MeasurableEquiv.piCongrLeft (fun _ : κ => E) e) x
      ∂Measure.pi (fun _ : Fin (Fintype.card κ) => μ)) = _
    rw [hcomp, h.2]
    simp only [e.prod_comp]
end

end NearlyMinimax
