module

public import NearlyMinimax.CardinalScaleTail
public import NearlyMinimax.GaussianPrimitiveSeparated

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Actual tensor Gaussian and compact-scale separated representation of the
integrated spatial cardinal covariance. -/

open MvPolynomial

section
variable {κ : Type*} [Fintype κ] {d n : ℕ} (i : Fin n) {lam : ℝ} (U : Fin n → Covariate d)

theorem spatial_cardinal_polynomial_scale_product :
    spatialCardinalPolynomial U i = ∏ j : SpatialScaleIndex i, spatialCardinalAffine (U i) (U j.val) := by
  unfold spatialCardinalPolynomial
  rw [Finset.prod_subtype (p := fun j : Fin n => j ≠ i) ((Finset.univ : Finset (Fin n)).erase i)
    (fun j => by simp) (fun j : Fin n => spatialCardinalAffine (U i) (U j))]

theorem spatial_cardinal_scale_product
    (t : SpatialScaleVector i) :
    spatialCardinalScale lam (spatialScaleExtend i t) U i =
      ∏ j : SpatialScaleIndex i, t j * lam ^ 2 *
        Real.exp (-(t j * lam * spatialSquaredDistance (U i) (U j.val))) := by
  unfold spatialCardinalScale
  rw [Finset.prod_subtype (p := fun j : Fin n => j ≠ i) ((Finset.univ : Finset (Fin n)).erase i)
    (fun j => by simp) (fun j : Fin n => spatialScaleExtend i t j * lam ^ 2 *
      Real.exp (-(spatialScaleExtend i t j * lam * spatialSquaredDistance (U i) (U j))))]
  apply Finset.prod_congr rfl
  intro j _
  simp only [spatialScaleExtend, dite_eq_left j.property]

/-- Tensorization of the actual primitive Gaussian coefficient moments. -/
theorem gaussian_tensor_cardinal_moments
    (hlam : 0 ≤ lam) (t : κ → ℝ) (ht : ∀ j, 0 ≤ t j)
    (x y : κ → Covariate d) (β β' : Fin d →₀ ℕ) :
    Integrable (fun e : GaussianTensorMark κ d => gaussianTensorObservable lam t x y e *
      gaussianTensorAmplitude lam e β β') (gaussianTensorMeasure κ d) ∧
      (∫ e, gaussianTensorObservable lam t x y e * gaussianTensorAmplitude lam e β β'
        ∂gaussianTensorMeasure κ d) =
        (∏ j, t j * lam ^ 2 * Real.exp (-(t j * lam * spatialSquaredDistance (x j) (y j)))) *
          (∏ j, spatialCardinalAffine (x j) (y j)).coeff β *
          (∏ j, spatialCardinalAffine (x j) (y j)).coeff β' := by
  let w := fun (j : κ) (e : GaussianPrimitiveMark d) =>
    gaussianPrimitiveLeft lam (t j) e (x j) * gaussianPrimitiveRight lam (t j) e (y j) *
      gaussianPrimitiveScalar d lam e
  let P := fun (_j : κ) (e : GaussianPrimitiveMark d) => gaussianAffinePolynomial e.2.1.1 e.2.2.1.1
  let P' := fun (_j : κ) (e : GaussianPrimitiveMark d) => gaussianAffinePolynomial e.2.1.2 e.2.2.1.2
  let p := fun j : κ => spatialCardinalAffine (x j) (y j)
  let a := fun j : κ => t j * lam ^ 2 * Real.exp (-(t j * lam * spatialSquaredDistance (x j) (y j)))
  have hpair (j : κ) (b b' : Fin d →₀ ℕ) :
      polynomialPairMoment (w j) (P j) (P' j) b b' =
        fun e => gaussianPrimitiveLeft lam (t j) e (x j) * gaussianPrimitiveRight lam (t j) e (y j) *
          gaussianPrimitiveAmplitude lam e b b' := by
    funext e
    dsimp [w, P, P', polynomialPairMoment, gaussianPrimitiveAmplitude, gaussianPrimitiveScalar]
    ring
  have hi (j : κ) (b b' : Fin d →₀ ℕ) :
      Integrable (polynomialPairMoment (w j) (P j) (P' j) b b') (gaussianPrimitiveMeasure d) := by
    rw [hpair]
    exact gaussianPrimitive_observable_integrable (x j) (y j) b b'
  have he (j : κ) (b b' : Fin d →₀ ℕ) :
      (∫ e, polynomialPairMoment (w j) (P j) (P' j) b b' e ∂gaussianPrimitiveMeasure d) =
        a j * (p j).coeff b * (p j).coeff b' := by
    rw [hpair]
    exact (gaussianPrimitive_separated_exact hlam (ht j) (x j) (y j) b b').symm
  have h := tensorPolynomialPairMoment_fintype_integral
    w P P' hi he β β'
  have hfun : tensorPolynomialPairMoment_fintype w P P' β β' =
      fun e : GaussianTensorMark κ d => gaussianTensorObservable lam t x y e *
        gaussianTensorAmplitude lam e β β' := by
    funext e
    unfold tensorPolynomialPairMoment_fintype gaussianTensorObservable gaussianTensorAmplitude
      gaussianTensorScalar gaussianTensorLeftPolynomial gaussianTensorRightPolynomial gaussianPolynomialProduct
    dsimp [w, P, P']
    rw [Finset.prod_mul_distrib]
    ring
  rw [hfun] at h
  exact h

/-- Genuine scale-and-Gaussian mark space for a fixed cardinal center. -/
abbrev CenteredCardinalMark (d : ℕ) {n : ℕ} (i : Fin n) :=
  SpatialScaleVector i × GaussianTensorMark (SpatialScaleIndex i) d

def centeredCardinalMeasure (d : ℕ) (T : ℝ) :
    Measure (CenteredCardinalMark d i) :=
  (spatialScaleMeasure i T).prod (gaussianTensorMeasure (SpatialScaleIndex i) d)

end

variable {d n D : ℕ} (hn : 2 ≤ n) (i : Fin n) (lam : ℝ) (hlam : 0 ≤ lam)
  {t : SpatialScaleVector i} (ht : t ∈ Ici 0) {T : ℝ} (hT : 1 ≤ T)
  (β β' : HighFrameIndex d D) (z : CenteredCardinalMark d i) {U : Fin n → Covariate d}
  (hU : ∀ l r, |U l r| ≤ 2) (l : Fin n) (x : Covariate d)

def centeredCardinalAmplitude : HighFrameIndex d D → HighFrameIndex d D → ℝ :=
  gaussianTensorSymmetricAmplitude lam z.2

variable {i}

/-- Each observation receives one bounded spatial factor. The distinguished
observation receives the product of the left factors. -/
def centeredCardinalFactor : ℝ :=
  if h : l ≠ i then gaussianPrimitiveRight lam (z.1 ⟨l, h⟩) (z.2 ⟨l, h⟩) x
    else ∏ j : SpatialScaleIndex i, gaussianPrimitiveLeft lam (z.1 j) (z.2 j) x

variable {lam x}

theorem centered_cardinal_factor_abs_le_one
    (hx : ∀ r, |x r| ≤ 2) :
    |centeredCardinalFactor lam z l x| ≤ 1 := by
  unfold centeredCardinalFactor
  split_ifs
  · exact gaussianPrimitiveRight_bound lam _ _ x hx
  · rw [Finset.abs_prod]
    apply LE.le.trans_eq (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun j _ => gaussianTrig_abs_le_one _ _ _ _ _))
    simp

theorem centered_cardinal_factor_measurable :
    Measurable (fun z : CenteredCardinalMark d i => centeredCardinalFactor lam z l x) := by
  unfold centeredCardinalFactor
  split_ifs with h
  · have hm : Measurable (fun z : CenteredCardinalMark d i => (z.1 ⟨l, h⟩, z.2 ⟨l, h⟩)) :=
      (((measurable_pi_apply (⟨l, h⟩ : SpatialScaleIndex i)).comp measurable_fst).prodMk
        ((measurable_pi_apply (⟨l, h⟩ : SpatialScaleIndex i)).comp measurable_snd))
    have hh := (@gaussianPrimitiveRight_scale_measurable _ lam x).comp hm
    fun_prop
  · apply Finset.measurable_fun_prod
    intro j _
    have hm : Measurable (fun z : CenteredCardinalMark d i => (z.1 j, z.2 j)) :=
      (((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
    have gaussianPrimitiveLeft_scale_measurable :
        Measurable (fun z : ℝ × GaussianPrimitiveMark d => gaussianPrimitiveLeft lam z.1 z.2 x) := by
      have hm : Measurable (fun z : (ℝ × Covariate d) × GaussianPrimitiveIndex d =>
          gaussianPrimitiveLeft lam z.1.1 (z.1.2, z.2) x) := by
        apply measurable_from_prod_countable_left
        intro h
        change Measurable (fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 x h.2.2)
        cases h.2.2 <;> simp only [gaussianTrig, Bool.false_eq_true, ite_false, ite_true] <;>
          unfold gaussianPhase <;> fun_prop
      exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    have hh := gaussianPrimitiveLeft_scale_measurable.comp hm
    fun_prop

theorem centered_cardinal_amplitude_measurable :
    Measurable (fun z : CenteredCardinalMark d i => centeredCardinalAmplitude i lam z β β') :=
  (gaussianTensorSymmetricAmplitude_measurable lam β β').comp measurable_snd

include hT

theorem centered_cardinal_cost_integrable :
    Integrable (separatedMatrixCost (centeredCardinalAmplitude (D := D) i lam))
      (centeredCardinalMeasure i d T) := by
  letI := spatial_scale_measure_finite i T hT
  letI := gaussianTensorMeasure_finite (SpatialScaleIndex i) d
  have h := (integrable_const (1 : ℝ) (μ := spatialScaleMeasure i T)).mul_prod
    (gaussianTensorSymmetricAmplitude_cost_integrable (κ := SpatialScaleIndex i) (d := d) (D := D) lam)
  change Integrable (fun z : CenteredCardinalMark d i =>
    separatedMatrixCost (gaussianTensorSymmetricAmplitude lam) z.2)
      ((spatialScaleMeasure i T).prod (gaussianTensorMeasure (SpatialScaleIndex i) d))
  grind

omit hT

theorem centered_cardinal_cost_integral_eq (T : ℝ) :
    (∫ z, separatedMatrixCost (centeredCardinalAmplitude (D := D) i lam) z ∂centeredCardinalMeasure i d T) =
      (volume : Measure (SpatialScaleVector i)).real (spatialScaleDomain i T) *
        (∫ e, separatedMatrixCost (gaussianTensorSymmetricAmplitude (κ := SpatialScaleIndex i)
          (d := d) (D := D) lam) e ∂gaussianTensorMeasure (SpatialScaleIndex i) d) := by
  letI := gaussianTensorMeasure_finite (SpatialScaleIndex i) d
  letI : SFinite (spatialScaleMeasure i T) := by unfold spatialScaleMeasure; infer_instance
  have h := integral_prod_mul (μ := spatialScaleMeasure i T)
    (ν := gaussianTensorMeasure (SpatialScaleIndex i) d) (fun _ => (1 : ℝ))
    (separatedMatrixCost (gaussianTensorSymmetricAmplitude (κ := SpatialScaleIndex i) (d := d) (D := D) lam))
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
  simpa only [centeredCardinalMeasure, centeredCardinalAmplitude, separatedMatrixCost,
    spatialScaleMeasure, Measure.real, Measure.restrict_apply_univ] using h

theorem centered_cardinal_factor_product :
    (∏ l, centeredCardinalFactor lam z l (U l)) =
      gaussianTensorObservable lam z.1 (fun _ : SpatialScaleIndex i => U i) (fun j => U j.val) z.2 := by
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun l => centeredCardinalFactor lam z l (U l)) (Finset.mem_univ i)]
  have he : centeredCardinalFactor lam z i (U i) =
      ∏ j : SpatialScaleIndex i, gaussianPrimitiveLeft lam (z.1 j) (z.2 j) (U i) := by
    simp [centeredCardinalFactor]
  rw [he, Finset.prod_subtype (p := fun l : Fin n => l ≠ i) ((Finset.univ : Finset (Fin n)).erase i)
    (fun l => by simp) (fun l : Fin n => centeredCardinalFactor lam z l (U l))]
  have hr : (∏ j : SpatialScaleIndex i, centeredCardinalFactor lam z j.val (U j.val)) =
      ∏ j : SpatialScaleIndex i, gaussianPrimitiveRight lam (z.1 j) (z.2 j) (U j.val) := by
    apply Finset.prod_congr rfl
    intro j _
    simp only [centeredCardinalFactor, dite_eq_left j.property]
  rw [hr, ← Finset.prod_mul_distrib]
  rfl

include hlam ht

theorem centered_cardinal_raw_tensor_integrable
    {β β' : HighFrameIndex d D} :
    Integrable (fun e : GaussianTensorMark (SpatialScaleIndex i) d =>
      gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
        gaussianTensorFrameAmplitude lam e β β') (gaussianTensorMeasure (SpatialScaleIndex i) d) :=
  (gaussian_tensor_cardinal_moments hlam t (fun j => ht j)
    (fun _ => U i) (fun j => U j.val) _ _).1

theorem centered_cardinal_raw_tensor_exact
    {β β' : HighFrameIndex d D} :
    (∫ e : GaussianTensorMark (SpatialScaleIndex i) d,
      gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
        gaussianTensorFrameAmplitude lam e β β' ∂gaussianTensorMeasure (SpatialScaleIndex i) d) =
      spatialCenteredCardinalMatrix lam U t β β' := by
  simpa only [gaussianTensorFrameAmplitude, gaussianTensorAmplitude, spatialCenteredCardinalMatrix, highFrameCoefficients,
    spatial_cardinal_scale_product, spatial_cardinal_polynomial_scale_product] using (gaussian_tensor_cardinal_moments hlam t (fun j => ht j)
        (fun _ => U i) (fun j => U j.val) (polynomialBoxExponent β.val) (polynomialBoxExponent β'.val)).2

theorem centered_cardinal_symmetric_tensor_exact
    {β β' : HighFrameIndex d D} :
    (∫ e : GaussianTensorMark (SpatialScaleIndex i) d,
      gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
        gaussianTensorSymmetricAmplitude lam e β β' ∂gaussianTensorMeasure (SpatialScaleIndex i) d) =
      spatialCenteredCardinalMatrix lam U t β β' := by
  have he : (fun e : GaussianTensorMark (SpatialScaleIndex i) d =>
      gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
        gaussianTensorSymmetricAmplitude lam e β β') =
      fun e => (gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
        gaussianTensorFrameAmplitude lam e β β' +
        gaussianTensorObservable lam t (fun _ => U i) (fun j => U j.val) e *
        gaussianTensorFrameAmplitude lam e β' β) / 2 := by
    funext e
    unfold gaussianTensorSymmetricAmplitude realMatrixSymmetrize
    ring
  rw [he, integral_div, integral_add
    (centered_cardinal_raw_tensor_integrable hlam ht)
    (centered_cardinal_raw_tensor_integrable hlam ht),
    centered_cardinal_raw_tensor_exact hlam ht,
    centered_cardinal_raw_tensor_exact hlam ht]
  unfold spatialCenteredCardinalMatrix
  ring

omit hlam ht
include hT hU

theorem centered_cardinal_product_entry_integrable
    {β β' : HighFrameIndex d D} :
    Integrable (fun z => (∏ l, centeredCardinalFactor lam z l (U l)) *
      centeredCardinalAmplitude i lam z β β') (centeredCardinalMeasure i d T) := by
  have hb : ∀ z : CenteredCardinalMark d i, |∏ l, centeredCardinalFactor lam z l (U l)| ≤ 1 := by
    intro z
    rw [Finset.abs_prod]
    apply LE.le.trans_eq (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun l _ => centered_cardinal_factor_abs_le_one z l (hU l)))
    simp
  have h := (show Integrable (fun z => centeredCardinalAmplitude i lam z β β') (centeredCardinalMeasure i d T) from
  separatedMatrix_entry_integrable _ _ (centered_cardinal_amplitude_measurable)
      (centered_cardinal_cost_integrable hT) β β').mul_bdd
        (Finset.measurable_fun_prod _ (fun l _ => centered_cardinal_factor_measurable l)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact hb z))
  grind

include hlam

end

/-! One actual finite positive standard Borel mark measure representing the
full integrated cardinal covariance kernel. -/

section
variable (d n : ℕ)

abbrev CardinalSeparatedMark := Σ i : Fin n, CenteredCardinalMark d i

def cardinalSeparatedMeasure (T : ℝ) : Measure (CardinalSeparatedMark d n) :=
  ∑ i : Fin n, Measure.map (Sigma.mk i) (centeredCardinalMeasure i d T)

end

section
variable {d n D : ℕ} (lam : ℝ) (z : CardinalSeparatedMark d n)

def cardinalSeparatedAmplitude : HighFrameIndex d D → HighFrameIndex d D → ℝ :=
  centeredCardinalAmplitude z.1 lam z.2

def cardinalSeparatedFactor
    (l : Fin n) (x : Covariate d) : ℝ :=
  centeredCardinalFactor lam z.2 l x

end

section
variable (d n : ℕ)

theorem cardinal_separated_mark_standardBorel : StandardBorelSpace (CardinalSeparatedMark d n) :=
  sigma_standardBorel_actual

theorem cardinal_separated_measure_finite {T : ℝ} (hT : 1 ≤ T) :
    IsFiniteMeasure (cardinalSeparatedMeasure d n T) := by
  letI : ∀ i : Fin n, IsFiniteMeasure (centeredCardinalMeasure i d T) :=
    fun i => by
      letI := spatial_scale_measure_finite i T hT
      letI := gaussianTensorMeasure_finite (SpatialScaleIndex i) d
      unfold centeredCardinalMeasure
      infer_instance
  unfold cardinalSeparatedMeasure
  infer_instance

end

section
variable {d n : ℕ} {T : ℝ} {f : CardinalSeparatedMark d n → ℝ} (hf : Measurable f)
  (hi : ∀ i : Fin n, Integrable (fun z => f ⟨i, z⟩) (centeredCardinalMeasure i d T))
  {D : ℕ} (lam : ℝ)

theorem cardinal_separated_amplitude_measurable (β β' : HighFrameIndex d D) :
    Measurable (fun z : CardinalSeparatedMark d n => cardinalSeparatedAmplitude lam z β β') :=
  measurable_sigma_of_fibers (fun i => centered_cardinal_amplitude_measurable β β')

theorem cardinal_separated_factor_measurable (l : Fin n) {x : Covariate d} :
    Measurable (fun z : CardinalSeparatedMark d n => cardinalSeparatedFactor lam z l x) :=
  measurable_sigma_of_fibers (fun i => centered_cardinal_factor_measurable l)

theorem cardinal_separated_factor_abs_le_one {z : CardinalSeparatedMark d n}
    {l : Fin n} {x : Covariate d} (hx : ∀ r, |x r| ≤ 2) :
    |cardinalSeparatedFactor lam z l x| ≤ 1 :=
  centered_cardinal_factor_abs_le_one z.2 l hx

include hf hi

/-- Generic integration over the actual finite disjoint-center mixture. -/
theorem cardinal_separated_integrable_of_fibers :
    Integrable f (cardinalSeparatedMeasure d n T) := by
  unfold cardinalSeparatedMeasure
  apply integrable_finsetSum_measure.mpr
  intro i _
  apply (integrable_map_measure hf.aestronglyMeasurable (measurable_sigma_mk_actual i).aemeasurable).mpr
  exact hi i

theorem cardinal_separated_integral_eq_sum :
    (∫ z, f z ∂cardinalSeparatedMeasure d n T) =
      ∑ i : Fin n, ∫ z, f ⟨i, z⟩ ∂centeredCardinalMeasure i d T := by
  unfold cardinalSeparatedMeasure
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_map_measure hf.aestronglyMeasurable (measurable_sigma_mk_actual i).aemeasurable).mpr (hi i))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map (measurable_sigma_mk_actual i).aemeasurable hf.aestronglyMeasurable

end

section
variable {d n D : ℕ} (hn : 2 ≤ n) (lam : ℝ) (hlam : 0 ≤ lam) {T : ℝ} (hT : 1 ≤ T)
  {U : Fin n → Covariate d} (hU : ∀ l r, |U l r| ≤ 2) (β β' : HighFrameIndex d D)

theorem cardinal_separated_cost_measurable :
    Measurable (separatedMatrixCost (cardinalSeparatedAmplitude (d := d) (n := n) (D := D) lam)) :=
  Finset.measurable_fun_sum _ (fun β _ => Finset.measurable_fun_sum _
    (fun β' _ => (cardinal_separated_amplitude_measurable lam β β').abs))

include hT

theorem cardinal_separated_cost_integrable :
    Integrable (separatedMatrixCost (cardinalSeparatedAmplitude (D := D) lam)) (cardinalSeparatedMeasure d n T) :=
  cardinal_separated_integrable_of_fibers (cardinal_separated_cost_measurable lam)
    (fun i => centered_cardinal_cost_integrable hT)

include hn

theorem cardinal_separated_cost_integral_le :
    (∫ z, separatedMatrixCost (cardinalSeparatedAmplitude (D := D) lam) z ∂cardinalSeparatedMeasure d n T) ≤
      (n : ℝ) * (1024 * |lam| * (d : ℝ) ^ 2) ^ (n - 1) * T ^ 2 * (1 + Real.log T) ^ (n - 2) := by
  rw [cardinal_separated_integral_eq_sum (cardinal_separated_cost_measurable lam)
    (fun i => centered_cardinal_cost_integrable hT)]
  change (∑ i : Fin n, ∫ z, separatedMatrixCost (centeredCardinalAmplitude (D := D) i lam) z
    ∂centeredCardinalMeasure i d T) ≤ _
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => show (∫ z, separatedMatrixCost (centeredCardinalAmplitude (D := D) i lam) z ∂centeredCardinalMeasure i d T) ≤
      (1024 * |lam| * (d : ℝ) ^ 2) ^ (n - 1) * T ^ 2 * (1 + Real.log T) ^ (n - 2) by
      rw [centered_cardinal_cost_integral_eq]
      have hcost := gaussianTensorSymmetricAmplitude_integrated_cost
        (κ := SpatialScaleIndex i) (d := d) (D := D) lam
      rw [spatial_scale_index_card] at hcost
      have hlog := Real.log_nonneg hT
      have h := mul_le_mul (spatial_scale_domain_volume_le_uniform hn i hT) hcost
        (integral_nonneg (fun e => Finset.sum_nonneg (fun β _ => Finset.sum_nonneg
          (fun β' _ => abs_nonneg _)))) (by positivity :
        0 ≤ (2 : ℝ) ^ (n - 1) * T ^ 2 * (1 + Real.log T) ^ (n - 2))
      convert h using 1
      rw [show (1024 * |lam| * (d : ℝ) ^ 2) = 2 * (512 * |lam| * (d : ℝ) ^ 2) by ring, mul_pow]
      ring)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using h

omit hn
include hU

theorem cardinal_separated_product_entry_integrable :
    Integrable (fun z => (∏ l, cardinalSeparatedFactor lam z l (U l)) * cardinalSeparatedAmplitude lam z β β')
      (cardinalSeparatedMeasure d n T) := by
  exact cardinal_separated_integrable_of_fibers
    ((Finset.measurable_fun_prod _ (fun l _ => cardinal_separated_factor_measurable lam l)).mul
      (cardinal_separated_amplitude_measurable lam β β'))
    (fun i => centered_cardinal_product_entry_integrable hT hU)

include hlam

/-- Exact one-measure positive separated representation of the full spatial
cardinal covariance, with its actual symmetric matrix marks. -/
theorem integrated_cardinal_separated_exact :
    integratedCardinalMatrix lam T U β β' =
      ∫ z, (∏ l, cardinalSeparatedFactor lam z l (U l)) * cardinalSeparatedAmplitude lam z β β'
        ∂cardinalSeparatedMeasure d n T := by
  have hm : Measurable (fun z : CardinalSeparatedMark d n =>
      (∏ l, cardinalSeparatedFactor lam z l (U l)) * cardinalSeparatedAmplitude lam z β β') :=
    (Finset.measurable_fun_prod _ (fun l _ => cardinal_separated_factor_measurable lam l)).mul
      (cardinal_separated_amplitude_measurable lam β β')
  rw [cardinal_separated_integral_eq_sum hm
    (fun i => centered_cardinal_product_entry_integrable hT hU)]
  unfold integratedCardinalMatrix
  apply Finset.sum_congr rfl
  intro i _
  change
    (∫ t, spatialCenteredCardinalMatrix lam U t β β' ∂spatialScaleMeasure i T) =
      ∫ z, (∏ l, centeredCardinalFactor lam z l (U l)) * centeredCardinalAmplitude i lam z β β'
        ∂centeredCardinalMeasure i d T
  letI := spatial_scale_measure_finite i T hT
  letI := gaussianTensorMeasure_finite (SpatialScaleIndex i) d
  symm
  rw [centeredCardinalMeasure, integral_prod _ (centered_cardinal_product_entry_integrable (i := i) (lam := lam) hT hU)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (spatial_scale_domain_isClosed i T).measurableSet] with t ht
  simp_rw [centered_cardinal_factor_product]
  exact centered_cardinal_symmetric_tensor_exact hlam ht.1

/-- Symmetrization of the genuine bounded separated factors. -/
def cardinalSeparatedSymmetricFactor
    (z : CardinalSeparatedMark d n) (U : Fin n → Covariate d) : ℝ :=
  (∑ τ : Equiv.Perm (Fin n), ∏ l, cardinalSeparatedFactor lam z l (U (τ l))) / (n.factorial : ℝ)

omit hlam in
theorem cardinal_separated_symmetric_entry_integrable :
    Integrable (fun z => cardinalSeparatedSymmetricFactor lam z U * cardinalSeparatedAmplitude lam z β β')
      (cardinalSeparatedMeasure d n T) := by
  simpa only [cardinalSeparatedSymmetricFactor, Function.comp_apply, Finset.sum_mul, div_mul_eq_mul_div] using (integrable_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun (τ : Equiv.Perm (Fin n)) _ =>
      cardinal_separated_product_entry_integrable lam hT (fun l r => hU (τ l) r) β β')).div_const
        (n.factorial : ℝ)

/-- The permutation average is an exact representation, because the actual
cardinal covariance itself is invariant under coordinate reindexing. -/
theorem integrated_cardinal_symmetric_separated_exact :
    integratedCardinalMatrix lam T U β β' =
      ∫ z, cardinalSeparatedSymmetricFactor lam z U * cardinalSeparatedAmplitude lam z β β'
        ∂cardinalSeparatedMeasure d n T := by
  have he (z : CardinalSeparatedMark d n) :
      cardinalSeparatedSymmetricFactor lam z U * cardinalSeparatedAmplitude lam z β β' =
        (∑ τ : Equiv.Perm (Fin n),
          (∏ l, cardinalSeparatedFactor lam z l (U (τ l))) * cardinalSeparatedAmplitude lam z β β') / (n.factorial : ℝ) := by
    simp only [cardinalSeparatedSymmetricFactor, Finset.sum_mul, div_mul_eq_mul_div]
  simp_rw [he]
  have hsum := integral_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun (τ : Equiv.Perm (Fin n)) _ =>
    cardinal_separated_product_entry_integrable lam hT (fun l r => hU (τ l) r) β β')
  change (∫ z, ∑ τ : Equiv.Perm (Fin n),
    (∏ l, cardinalSeparatedFactor lam z l (U (τ l))) * cardinalSeparatedAmplitude lam z β β'
    ∂cardinalSeparatedMeasure d n T) = ∑ τ : Equiv.Perm (Fin n),
      ∫ z, (∏ l, cardinalSeparatedFactor lam z l (U (τ l))) * cardinalSeparatedAmplitude lam z β β'
        ∂cardinalSeparatedMeasure d n T at hsum
  rw [integral_div, hsum]
  have hs (τ : Equiv.Perm (Fin n)) :
      (∫ z, (∏ l, cardinalSeparatedFactor lam z l (U (τ l))) * cardinalSeparatedAmplitude lam z β β'
        ∂cardinalSeparatedMeasure d n T) = integratedCardinalMatrix lam T U β β' := by
    simpa only [Function.comp_apply] using
      (integrated_cardinal_separated_exact lam hlam hT (fun l r => hU (τ l) r) β β').symm.trans
        (integrated_cardinal_matrix_perm)
  simp_rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit hlam hT hU

/-- The exact symmetrization used by the genuine density packet is the
same permutation average as the spatial separated representation. -/
theorem cardinal_density_separated_sym_eq
    (z : CardinalSeparatedMark d n) (U : Fin n → Covariate d) :
    densitySeparatedSym (fun i l => cardinalSeparatedFactor lam z l (U i)) Finset.univ =
      cardinalSeparatedSymmetricFactor lam z U := by
  classical
  let e :=
    (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i)).symm
  rw [densitySeparatedSym_eq_permutation_average e]
  unfold cardinalSeparatedSymmetricFactor
  congr 1
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n)))
  intro τ
  simpa only [e, Equiv.subtypeUnivEquiv_symm_apply, Equiv.symm_apply_apply,
    Equiv.inv_apply, Equiv.Perm.inv_def] using Equiv.prod_comp τ (fun l => cardinalSeparatedFactor lam z l (U (τ.symm l)))

end

/-! Genuine positive separated mark measures for interpolation bands. Two
positive copies with opposite symmetric matrix marks suffice; their cost
is bounded by twice the upper-cutoff cost. -/

section
variable (d n : ℕ)

abbrev CardinalBandMark := Bool × CardinalSeparatedMark d n

def cardinalBandMeasure (L T : ℝ) : Measure (CardinalBandMark d n) :=
  Measure.map (fun z => (false, z)) (cardinalSeparatedMeasure d n T) +
    Measure.map (fun z => (true, z)) (cardinalSeparatedMeasure d n (max 1 L))

end

section
variable {d n D : ℕ} (lam : ℝ) (z : CardinalBandMark d n)

def cardinalBandAmplitude
    (β β' : HighFrameIndex d D) : ℝ :=
  if z.1 then -cardinalSeparatedAmplitude lam z.2 β β' else cardinalSeparatedAmplitude lam z.2 β β'

def cardinalBandFactor
    (l : Fin n) (x : Covariate d) : ℝ := cardinalSeparatedFactor lam z.2 l x

end

section
variable {d n : ℕ}

theorem cardinal_band_mark_standardBorel : StandardBorelSpace (CardinalBandMark d n) := by
  letI := cardinal_separated_mark_standardBorel d n
  infer_instance

end

section
variable {d n : ℕ} {L T : ℝ} {f : CardinalBandMark d n → ℝ} (hf : Measurable f)
  (hT : Integrable (fun z => f (false, z)) (cardinalSeparatedMeasure d n T))
  (hL : Integrable (fun z => f (true, z)) (cardinalSeparatedMeasure d n (max 1 L)))
  {D : ℕ} (lam : ℝ)

theorem cardinal_band_amplitude_measurable (β β' : HighFrameIndex d D) :
    Measurable (fun z : CardinalBandMark d n => cardinalBandAmplitude lam z β β') := by
  unfold cardinalBandAmplitude
  apply Measurable.ite
  · exact measurable_fst (measurableSet_singleton true)
  · exact ((cardinal_separated_amplitude_measurable lam β β').comp measurable_snd).neg
  · exact (cardinal_separated_amplitude_measurable lam β β').comp measurable_snd

include hf hT hL

theorem cardinal_band_integrable_of_copies :
    Integrable f (cardinalBandMeasure d n L T) := by
  unfold cardinalBandMeasure
  apply integrable_add_measure.mpr
  constructor
  · exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_const.prodMk measurable_id).aemeasurable).mpr hT
  · exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_const.prodMk measurable_id).aemeasurable).mpr hL

theorem cardinal_band_integral_eq_copies :
    (∫ z, f z ∂cardinalBandMeasure d n L T) =
      (∫ z, f (false, z) ∂cardinalSeparatedMeasure d n T) +
        (∫ z, f (true, z) ∂cardinalSeparatedMeasure d n (max 1 L)) := by
  have hmF : Measurable (fun z : CardinalSeparatedMark d n => (false, z)) := by fun_prop
  have hmL : Measurable (fun z : CardinalSeparatedMark d n => (true, z)) := by fun_prop
  unfold cardinalBandMeasure
  rw [integral_add_measure ((integrable_map_measure hf.aestronglyMeasurable hmF.aemeasurable).mpr hT) ((integrable_map_measure hf.aestronglyMeasurable hmL.aemeasurable).mpr hL),
    integral_map hmF.aemeasurable hf.aestronglyMeasurable,
    integral_map hmL.aemeasurable hf.aestronglyMeasurable]

end

section
variable {d n D : ℕ} (hn : 2 ≤ n) (lam : ℝ) (hlam : 0 ≤ lam) {L : ℝ} {T : ℝ} (hT : 1 ≤ T)

theorem cardinal_band_cost_eq (z : CardinalBandMark d n) :
    separatedMatrixCost (cardinalBandAmplitude (D := D) lam) z =
      separatedMatrixCost (cardinalSeparatedAmplitude (D := D) lam) z.2 := by
  unfold separatedMatrixCost cardinalBandAmplitude
  grind

include hT

include hn

theorem cardinal_band_cost_integral_le
    (hLT : L ≤ T) :
    (∫ z, separatedMatrixCost (cardinalBandAmplitude (D := D) lam) z ∂cardinalBandMeasure d n L T) ≤
      2 * (n : ℝ) * (1024 * |lam| * (d : ℝ) ^ 2) ^ (n - 1) * T ^ 2 * (1 + Real.log T) ^ (n - 2) := by
  have hm : Measurable (separatedMatrixCost (cardinalBandAmplitude (d := d) (n := n) (D := D) lam)) :=
    Finset.measurable_fun_sum _ (fun β _ => Finset.measurable_fun_sum _
      (fun β' _ => (cardinal_band_amplitude_measurable lam β β').abs))
  rw [cardinal_band_integral_eq_copies hm
    (by simpa only [cardinal_band_cost_eq] using cardinal_separated_cost_integrable (D := D) lam hT)
    (by simpa only [cardinal_band_cost_eq] using cardinal_separated_cost_integrable (D := D) lam (le_max_left 1 L))]
  simp_rw [cardinal_band_cost_eq]
  have hmax := max_le hT hLT
  have hp : 0 < max 1 L := lt_of_lt_of_le (by norm_num) (le_max_left 1 L)
  have hsmall : (n : ℝ) * (1024 * |lam| * (d : ℝ) ^ 2) ^ (n - 1) * (max 1 L) ^ 2 *
      (1 + Real.log (max 1 L)) ^ (n - 2) ≤
      (n : ℝ) * (1024 * |lam| * (d : ℝ) ^ 2) ^ (n - 1) * T ^ 2 * (1 + Real.log T) ^ (n - 2) := by
    have hlogn : 0 ≤ 1 + Real.log (max 1 L) :=
      add_nonneg (by norm_num) (Real.log_nonneg (le_max_left 1 L))
    gcongr
  have h := add_le_add (cardinal_separated_cost_integral_le (d := d) (D := D) hn lam hT)
    ((cardinal_separated_cost_integral_le (d := d) (D := D) hn lam (le_max_left 1 L)).trans hsmall)
  linarith

omit hn hT

theorem cardinal_separated_symmetric_factor_measurable (U : Fin n → Covariate d) :
    Measurable (fun z : CardinalSeparatedMark d n => cardinalSeparatedSymmetricFactor lam z U) := by
  unfold cardinalSeparatedSymmetricFactor
  exact (Finset.measurable_fun_sum _ (fun τ _ => Finset.measurable_fun_prod _
    (fun l _ => cardinal_separated_factor_measurable lam l))).div_const _

include hlam hT

end

variable {d n D : ℕ} (hn : 2 ≤ n) (i : Fin n) {lam t : ℝ} (e : GaussianPrimitiveMark d)
  (hlam : 0 ≤ lam) {L T : ℝ} (hL : 0 < L) (hT : 1 ≤ T) (hL1 : L < 1)
  {U : Fin n → Covariate d} (hU : ∀ l r, |U l r| ≤ 2) (β β' : HighFrameIndex d D)
include i hL hL1

theorem spatial_scale_domain_empty_below_one : spatialScaleDomain i L = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hnn : 0 ≤ spatialScaleLogSum t := by
    unfold spatialScaleLogSum
    apply Finset.sum_nonneg
    intro j hj
    bound
  have hl := Real.log_neg hL hL1
  have hc : spatialScaleLogSum t ≤ 2 * Real.log L := ht.2
  linarith

theorem integrated_cardinal_matrix_below_one_eq_zero :
    integratedCardinalMatrix lam L U β β' = 0 := by
  unfold integratedCardinalMatrix spatialScaleMeasure
  simp_rw [spatial_scale_domain_empty_below_one _ hL hL1, Measure.restrict_empty, integral_zero_measure]
  exact Finset.sum_const_zero

omit i hL1
include hn

theorem integrated_cardinal_matrix_max_one :
    integratedCardinalMatrix lam (max 1 L) U β β' = integratedCardinalMatrix lam L U β β' := by
  by_cases hL1 : 1 ≤ L
  · simp [*]
  · rw [max_eq_left (not_le.mp hL1).le, integrated_cardinal_matrix_one_eq_zero hn,
      integrated_cardinal_matrix_below_one_eq_zero ⟨0, by omega⟩ hL (not_le.mp hL1)]
    rfl

include hlam hT hU

/-- Positive separated representation of every actual band with 0<L≤T,
including the zero convention below scale one. -/
theorem integrated_cardinal_actual_band_separated_exact :
    integratedCardinalMatrix lam T U β β' - integratedCardinalMatrix lam L U β β' =
      ∫ z, cardinalSeparatedSymmetricFactor lam z.2 U * cardinalBandAmplitude lam z β β'
        ∂cardinalBandMeasure d n L T := by
  rw [← integrated_cardinal_matrix_max_one hn hL β β']
  have hm : Measurable (fun z : CardinalBandMark d n =>
      cardinalSeparatedSymmetricFactor lam z.2 U * cardinalBandAmplitude lam z β β') :=
    ((cardinal_separated_symmetric_factor_measurable lam U).comp measurable_snd).mul
      (cardinal_band_amplitude_measurable lam β β')
  rw [cardinal_band_integral_eq_copies hm (by
    simpa only [cardinalBandAmplitude, Bool.false_eq_true, ite_false] using
      cardinal_separated_symmetric_entry_integrable lam hT hU β β') (by
    have hh := (cardinal_separated_symmetric_entry_integrable lam (le_max_left 1 L) hU β β').neg
    change Integrable (fun z => -(cardinalSeparatedSymmetricFactor lam z U *
      cardinalSeparatedAmplitude lam z β β')) (cardinalSeparatedMeasure d n (max 1 L)) at hh
    simpa only [cardinalBandAmplitude, ite_true, mul_neg] using hh)]
  simp only [cardinalBandAmplitude, Bool.false_eq_true, ite_false, ite_true, mul_neg, integral_neg]
  rw [← integrated_cardinal_symmetric_separated_exact lam hlam hT hU β β',
    ← integrated_cardinal_symmetric_separated_exact lam hlam (le_max_left 1 L) hU β β']
  ring

/-! Genuine joint Borel spatial factors of the Gaussian cardinal rows. -/

omit hn hlam hL hT hU

include i in
theorem centered_cardinal_factor_continuous
    {z : CenteredCardinalMark d i} {l : Fin n} : Continuous (centeredCardinalFactor lam z l) := by
  unfold centeredCardinalFactor
  split_ifs
  · unfold gaussianPrimitiveRight gaussianTrig gaussianAffineFactor
    split_ifs <;> unfold gaussianPhase <;> fun_prop
  · exact continuous_finset_prod _ (fun _ _ => by
    unfold gaussianPrimitiveLeft gaussianTrig
    split_ifs <;> unfold gaussianPhase <;> fun_prop)

theorem cardinal_separated_factor_continuous
    {z : CardinalSeparatedMark d n} {l : Fin n} : Continuous (cardinalSeparatedFactor lam z l) :=
  centered_cardinal_factor_continuous z.1

theorem cardinal_band_factor_joint_measurable {l : Fin n} :
    Measurable (fun zx : CardinalBandMark d n × Covariate d =>
      cardinalBandFactor lam zx.1 l zx.2) := by
  exact (measurable_uncurry_of_continuous_of_measurable
    (u := fun (x : Covariate d) (z : CardinalBandMark d n) => cardinalBandFactor lam z l x)
    (fun z => cardinal_separated_factor_continuous)
    (fun x => show Measurable (fun z : CardinalBandMark d n => cardinalBandFactor lam z l x) from
  (cardinal_separated_factor_measurable lam l).comp measurable_snd)).comp measurable_swap

end NearlyMinimax
