module

public import NearlyMinimax.HighResponseRemainder
public import NearlyMinimax.HistoryPriorDensity
public import NearlyMinimax.HighFramePolynomial

@[expose] public section

noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Actual absolute reference laws and bounded centered activation marks for
the high-smoothness signed packets. This concerns the mark law; density-reset
mean-one balancing is a separate reference-law condition. -/

section AbsoluteMark
variable {E : Type*} [MeasurableSpace E]

section
variable (μ : Measure E) (w : E → ℝ) (hw : Integrable w μ)

def signedMarkMass : ℝ := ∫ e, |w e| ∂μ

def absoluteMarkLaw : Measure E :=
  μ.withDensity (fun e => ENNReal.ofReal (|w e| / signedMarkMass μ w))

def absoluteActivation (e : E) : ℝ :=
  signedMarkMass μ w * (w e / |w e|)

variable {μ w}

theorem signedMarkMass_nonneg :
    0 ≤ signedMarkMass μ w := integral_nonneg (fun _ => abs_nonneg _)

include hw

theorem signedMarkMass_eq_variation :
    signedMarkMass μ w = ((μ.withDensityᵥ w).variation univ).toReal := by
  rw [Measure.variation_withDensityᵥ hw, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← integral_norm_eq_lintegral_enorm hw.aestronglyMeasurable]
  rfl

theorem absoluteMarkLaw_probability
    (hpos : 0 < signedMarkMass μ w) :
    IsProbabilityMeasure (absoluteMarkLaw μ w) := by
  constructor
  rw [absoluteMarkLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hw.abs.div_const _)
      (Filter.Eventually.of_forall (fun e => div_nonneg (abs_nonneg (w e)) hpos.le)),
    integral_div]
  change ENNReal.ofReal (signedMarkMass μ w / signedMarkMass μ w) = 1
  simp only [div_self hpos.ne', ENNReal.ofReal_one]

omit hw

theorem absoluteActivation_measurable (hw : Measurable w) :
    Measurable (absoluteActivation μ w) :=
  (hw.div hw.abs).const_mul _

end

variable {μ : Measure E} {w : E → ℝ} (hw : Integrable w μ) (hmw : Measurable w)
  (hpos : 0 < signedMarkMass μ w) (F : E → ℝ)

theorem absoluteActivation_bound {e : E} :
    |absoluteActivation μ w e| ≤ signedMarkMass μ w := by
  rw [absoluteActivation, abs_mul, abs_of_nonneg (signedMarkMass_nonneg)]
  refine (mul_le_mul_of_nonneg_left ?_ (signedMarkMass_nonneg)).trans_eq (mul_one _)
  grind

include hmw hpos

theorem absoluteMarkLaw_activation_integral :
    (∫ e, absoluteActivation μ w e * F e ∂absoluteMarkLaw μ w) =
      ∫ e, w e * F e ∂μ := by
  rw [absoluteMarkLaw, integral_withDensity_eq_integral_toReal_smul
    (hmw.abs.div_const _).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro e
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg (w e)) hpos.le), smul_eq_mul,
    absoluteActivation]
  grind

theorem absoluteActivation_centered
    (hzero : ∫ e, w e ∂μ = 0) :
    (∫ e, absoluteActivation μ w e ∂absoluteMarkLaw μ w) = 0 := by
  have h := absoluteMarkLaw_activation_integral hmw hpos (fun _ => 1)
  grind

include hw

theorem absoluteMarkLaw_signed_action
    (hF : Measurable F) (M : ℝ) (hbound : ∀ e, ‖F e‖ ≤ M) :
    (∫ e, absoluteActivation μ w e * F e ∂absoluteMarkLaw μ w) =
      ∫ᵛ e, F e ∂<•(μ.withDensityᵥ w) := by
  rw [absoluteMarkLaw_activation_integral hmw hpos F,
    signedDensity_integral hw hmw hF hbound]

end AbsoluteMark

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

section
variable (σ : Measure Z) (a b : ℝ) (m r D q : ℕ) (C : ℝ) (A : Z → ι → ι → ℝ)

def highPacketMarkMass : ℝ :=
  signedMarkMass (σ.prod Measure.count) (highPacketMarkWeight a b m r D q C A)

def highPacketAbsoluteLaw : Measure (Z × HighPacketMarkIndex ι m r D q) :=
  absoluteMarkLaw (σ.prod Measure.count) (highPacketMarkWeight a b m r D q C A)

def highPacketActivation : Z × HighPacketMarkIndex ι m r D q → ℝ :=
  absoluteActivation (σ.prod Measure.count) (highPacketMarkWeight a b m r D q C A)

end

section
variable {σ : Measure Z} [IsFiniteMeasure σ] {a b : ℝ} {m r D q : ℕ} {C : ℝ}
  {A : Z → ι → ι → ℝ} (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ)
  (hpos : 0 < highPacketMarkMass σ a b m r D q C A)
include hA hcost

theorem highPacketMarkMass_eq_variation :
    highPacketMarkMass σ a b m r D q C A =
      ((highPacketSignedMeasure σ a b m r D q C A).variation univ).toReal :=
  signedMarkMass_eq_variation (highPacketMarkWeight_integrable a b m r D q C hA hcost)

include hpos

theorem highPacketAbsoluteLaw_probability :
    IsProbabilityMeasure (highPacketAbsoluteLaw σ a b m r D q C A) :=
  absoluteMarkLaw_probability (highPacketMarkWeight_integrable a b m r D q C hA hcost) hpos

theorem highPacketActivation_centered :
    (∫ e, highPacketActivation σ a b m r D q C A e
      ∂highPacketAbsoluteLaw σ a b m r D q C A) = 0 :=
  absoluteActivation_centered (highPacketMarkWeight_measurable D q C hA)
    hpos (by
      have h := highPacketSignedMeasure_zero_mass a b m r (D := D) q C hA hcost
      rw [highPacketSignedMeasure, withDensityᵥ_apply
        (highPacketMarkWeight_integrable a b m r D q C hA hcost) MeasurableSet.univ,
        Measure.restrict_univ] at h
      exact h)

end

theorem highPacketActivation_bound {σ : Measure Z} {a b : ℝ} {m r D q : ℕ} {C : ℝ}
    {A : Z → ι → ι → ℝ} (e : Z × HighPacketMarkIndex ι m r D q) :
    |highPacketActivation σ a b m r D q C A e| ≤ highPacketMarkMass σ a b m r D q C A :=
  absoluteActivation_bound

end Packet
end

section
/-! The paper's actual polynomial frame and cardinal covariance tensor.
The affine products below avoid division by distances, so coincident
observations are included in the exact diagonal identity. -/

open MvPolynomial

/-- Exactly the finite monomial frame of total degree at most D-1. -/
abbrev HighFrameIndex (d D : ℕ) :=
  {γ : PolynomialBox d (D - 1) // (∑ r, (γ r).val) ≤ D - 1}

section
variable {d : ℕ} (lam t : ℝ) {n : ℕ} (U : Fin n → Covariate d) (i : Fin n) {D : ℕ}
  (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree ≤ D - 1) (x y : Covariate d)
  (γ : HighFrameIndex d D)

def highFrameFeature : ℝ :=
  ∏ r, (x r / 8) ^ (γ.val r).val

def highFrameCoefficients : ℝ := P.coeff (polynomialBoxExponent γ.val)

include hP in
/-- Exact frame evaluation is proved from polynomial coefficients; no
cardinal evaluation premise is supplied. -/
theorem high_frame_polynomial_evaluation :
    eval (fun r => x r / 8) P =
      ∑ γ : HighFrameIndex d D, highFrameFeature x γ * highFrameCoefficients P γ := by
  classical
  rw [polynomial_box_evaluation hP]
  have hzero (γ : PolynomialBox d (D - 1))
      (hγ : ¬ (∑ r, (γ r).val) ≤ D - 1) : P.coeff (polynomialBoxExponent γ) = 0 := by
    by_contra hne
    have ht := (le_totalDegree (mem_support_iff.mpr hne)).trans hP
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at ht
    solve_by_elim
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun γ : PolynomialBox d (D - 1) => (∑ r, (γ r).val) ≤ D - 1)
    (fun γ => P.coeff (polynomialBoxExponent γ) * ∏ r, (x r / 8) ^ (γ r).val)
  have hc : (∑ γ : {γ : PolynomialBox d (D - 1) // ¬ (∑ r, (γ r).val) ≤ D - 1},
      P.coeff (polynomialBoxExponent γ.val) * ∏ r, (x r / 8) ^ (γ.val r).val) = 0 := by
    apply Finset.sum_eq_zero
    grind
  rw [hc, add_zero] at hsplit
  rw [← hsplit]
  apply Finset.sum_congr rfl
  intro γ _
  exact mul_comm _ _

def spatialSquaredDistance : ℝ := ∑ r, (y r - x r) ^ 2

/-- The numerator of the actual affine cardinal polynomial, in the
scaled coordinates u/8 of the paper's frame. -/
def spatialCardinalAffine : MvPolynomial (Fin d) ℝ :=
  ∑ r, (C ((y r - x r) * y r) - C (8 * (y r - x r)) * X r)

theorem spatial_cardinal_affine_eval (u : Covariate d) :
    eval (fun r => u r / 8) (spatialCardinalAffine x y) =
      ∑ r, (y r - x r) * (y r - u r) := by
  simp only [spatialCardinalAffine, map_sum, map_sub, map_mul, eval_C, eval_X]
  ring

theorem spatial_cardinal_affine_eval_center :
    eval (fun r => x r / 8) (spatialCardinalAffine x y) = spatialSquaredDistance x y := by
  rw [spatial_cardinal_affine_eval]
  simp only [spatialSquaredDistance, pow_two]

/-- Product over every other observation, including collisions. -/
def spatialCardinalPolynomial :
    MvPolynomial (Fin d) ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, spatialCardinalAffine (U i) (U j)

theorem spatial_cardinal_polynomial_degree :
    (spatialCardinalPolynomial U i).totalDegree ≤ n - 1 := by
  apply (totalDegree_finsetProd _ _).trans
  apply LE.le.trans_eq (Finset.sum_le_sum (fun j _ => by
    unfold spatialCardinalAffine
    apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro r _
    apply (totalDegree_sub _ _).trans
    apply max_le
    · simp only [totalDegree_C]; omega
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])))
  simp

theorem spatial_cardinal_polynomial_eval_neighbor {j : Fin n} (hji : j ≠ i) :
    eval (fun r => U j r / 8) (spatialCardinalPolynomial U i) = 0 := by
  rw [spatialCardinalPolynomial, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    (by
      rw [spatial_cardinal_affine_eval]
      simp)

theorem spatial_cardinal_polynomial_eval_center :
    eval (fun r => U i r / 8) (spatialCardinalPolynomial U i) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, spatialSquaredDistance (U i) (U j) := by
  simp only [spatialCardinalPolynomial, map_prod, spatial_cardinal_affine_eval_center]

/-- Squared-distance unary scale density from Appendix A. -/
def spatialUnaryWeight : ℝ :=
  t * (lam * spatialSquaredDistance x y) ^ 2 *
    Real.exp (-(t * lam * spatialSquaredDistance x y))

end

variable {κ J : Type*} [Fintype κ] [DecidableEq κ] {d n : ℕ} (A B : κ → κ → ℝ) (v : κ → ℝ)
  (S : ℝ) (φ : Fin n → κ → ℝ) (lam : ℝ) (t : Fin n → ℝ) (U : Fin n → Covariate d)
  (i l : Fin n)

def spatialCardinalScale : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
    t j * lam ^ 2 * Real.exp (-(t j * lam * spatialSquaredDistance (U i) (U j)))

def spatialCardinalWeight : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, spatialUnaryWeight lam (t j) (U i) (U j)

theorem spatial_frame_covariance_rank_one :
    spatialFrameCovariance (fun β β' => S * v β * v β') φ i l =
      S * (∑ β, φ i β * v β) * (∑ β, φ l β * v β) := by
  simp only [spatialFrameCovariance, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  grind

theorem spatial_frame_covariance_add :
    spatialFrameCovariance (fun β β' => A β β' + B β β') φ i l =
      spatialFrameCovariance A φ i l + spatialFrameCovariance B φ i l := by
  simp only [spatialFrameCovariance, mul_add, Finset.sum_add_distrib]

theorem spatial_frame_covariance_sum
    (s : Finset J) (A : J → κ → κ → ℝ) (φ : Fin n → κ → ℝ) (i l : Fin n) :
    spatialFrameCovariance (fun β β' => ∑ j ∈ s, A j β β') φ i l =
      ∑ j ∈ s, spatialFrameCovariance (A j) φ i l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spatialFrameCovariance]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [spatial_frame_covariance_add, ih]

theorem spatial_cardinal_weight_product :
    spatialCardinalScale lam t U i *
      (eval (fun r => U i r / 8) (spatialCardinalPolynomial U i)) ^ 2 =
      spatialCardinalWeight lam t U i := by
  rw [spatial_cardinal_polynomial_eval_center, ← Finset.prod_pow]
  unfold spatialCardinalScale spatialCardinalWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold spatialUnaryWeight
  ring
end

section
/-! Exact bridge from the manuscript's finite total-degree coefficient
frame to the genuine polynomial fields used in original-model legality. -/

open MvPolynomial

theorem frameCoefficientL1_sum_monomial_le {d : ℕ} {I : Type*} [Fintype I]
    {e : I → Fin d →₀ ℕ} {c : I → ℝ} :
    frameCoefficientL1 (∑ i, MvPolynomial.monomial (e i) (c i)) ≤ ∑ i, |c i| := by
  classical
  let P := ∑ i, MvPolynomial.monomial (e i) (c i)
  change (∑ β ∈ P.support, |P.coeff β|) ≤ _
  calc
    _ ≤ ∑ β ∈ P.support, ∑ i, |(MvPolynomial.monomial (e i) (c i)).coeff β| := by
      apply Finset.sum_le_sum
      intro β hβ
      change |(∑ i, MvPolynomial.monomial (e i) (c i)).coeff β| ≤ _
      rw [MvPolynomial.coeff_sum]
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ
        (fun i => (MvPolynomial.monomial (e i) (c i)).coeff β)
    _ = _ :=
      Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [MvPolynomial.coeff_monomial, apply_ite abs, abs_zero]
      rw [Finset.sum_ite_eq]
      bound

variable {d D : ℕ} (c : HighFrameIndex d D → ℝ)

def highFramePolynomial :
    MvPolynomial (Fin d) ℝ :=
  ∑ γ, MvPolynomial.monomial (polynomialBoxExponent γ.val) (c γ)

theorem highFramePolynomial_coefficientL1_le :
    frameCoefficientL1 (highFramePolynomial c) ≤ ∑ γ, |c γ| :=
  frameCoefficientL1_sum_monomial_le

end

section
/-! Actual density/coefficient state maps for the high-regime marked prior. -/

open Function

attribute [local instance] Classical.propDecidable

abbrev HighRawState (d k D : ℕ) :=
  (Covariate d → ℝ) × (HighWindowLabels d k → (HighFrameIndex d D → ℝ))
end

/-! Actual positive reference-law balancing by a zero-weight constant reset. -/

section
variable {a b r : ℝ} (W δ q : ℝ) (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ha : a + r ≤ 1)
  (hb : 1 + r ≤ b) (hW : b - a ≤ W) (hδW : δ * W ≤ r / 2) (hq : q ∈ Icc a b) {d : ℕ}
  (C : ModelConstants d)

def highCenterRadius : ℝ :=
  min (1 - C.densityLower) (C.densityUpper - 1) / 2

def highCenterMix : ℝ :=
  highCenterRadius C / (2 * (C.densityUpper - C.densityLower))

theorem highCenterRadius_pos : 0 < highCenterRadius C :=
  div_pos (lt_min (sub_pos.mpr C.densityLower_lt_one) (sub_pos.mpr C.one_lt_densityUpper))
    (by norm_num)

theorem highCenterRadius_le_margins :
    2 * highCenterRadius C ≤ 1 - C.densityLower ∧
      2 * highCenterRadius C ≤ C.densityUpper - 1 := by
  dsimp [highCenterRadius]
  grind

theorem highCenterMix_mem :
    0 < highCenterMix C ∧ highCenterMix C < 1 := by
  have hgap : 0 < C.densityUpper - C.densityLower := by
    linarith [C.densityLower_lt_one, C.one_lt_densityUpper]
  have hm := highCenterRadius_le_margins C
  constructor
  · exact div_pos (highCenterRadius_pos C) (mul_pos (by norm_num) hgap)
  · apply (div_lt_iff₀ (mul_pos (by norm_num) hgap)).mpr
    nlinarith

def balancedResetAnchor : ℝ := (1 - δ * q) / (1 - δ)

variable {δ}

theorem balancedResetAnchor_identity (hδ : δ < 1) :
    δ * q + (1 - δ) * balancedResetAnchor δ q = 1 := by
  unfold balancedResetAnchor
  grind

include hr hδ0 hδ1 ha hb hW hδW hq

theorem balancedResetAnchor_mem :
    balancedResetAnchor δ q ∈ Icc a b := by
  have hm :
      (1 - δ) * (balancedResetAnchor δ q - a) ≥ r / 2 ∧
        (1 - δ) * (b - balancedResetAnchor δ q) ≥ r / 2 := by
    have hi := balancedResetAnchor_identity q hδ1
    have hl : δ * (q - a) ≤ δ * W := mul_le_mul_of_nonneg_left (by grind) hδ0
    have hu : δ * (b - q) ≤ δ * W := mul_le_mul_of_nonneg_left (by grind) hδ0
    constructor <;> nlinarith
  constructor <;> nlinarith

omit hr hδ0 hδ1 ha hb hW hδW hq

/-- The manuscript's mixing constant is uniform in M. -/
theorem sourceBalancedResetAnchor_mem
    {M q : ℝ} (hM : 0 < M) (hmargin : 1 / M ≤ highCenterRadius C)
    (hq : q ∈ Icc (C.densityLower + 1 / M) (C.densityUpper - 1 / M)) :
    balancedResetAnchor (highCenterMix C) q ∈
      Icc (C.densityLower + 1 / M) (C.densityUpper - 1 / M) := by
  have hr := highCenterRadius_pos C
  have hδ := highCenterMix_mem C
  have hm := highCenterRadius_le_margins C
  have hg : C.densityUpper - C.densityLower ≠ 0 := by
    bound
  apply balancedResetAnchor_mem
    (C.densityUpper - C.densityLower) q hr hδ.1.le hδ.2
  · linarith
  · linarith
  · linarith [one_div_pos.mpr hM]
  · dsimp [highCenterMix]
    field_simp
    linarith
  · exact hq

end

section
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) (δ : ℝ) (hδ : 0 < δ)
  (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {F : E ⊕ Unit → ℝ} (hF : Measurable F)
  (hFi : Integrable (fun e => F (Sum.inl e)) μ)

def balancedReferenceLaw :
    Measure (E ⊕ Unit) :=
  ENNReal.ofReal δ • μ.map Sum.inl + ENNReal.ofReal (1 - δ) • Measure.dirac (Sum.inr ())

variable {μ}

theorem balancedReferenceLaw_probability
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsProbabilityMeasure (balancedReferenceLaw μ δ) := by
  constructor
  rw [balancedReferenceLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_inl MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hδ0 (sub_nonneg.mpr hδ1)]
  simp

def balancedIntercept {E : Type*} (B : E → ℝ) (δ q : ℝ) : E ⊕ Unit → ℝ :=
  Sum.elim B (fun _ => balancedResetAnchor δ q)

def balancedSlope {E : Type*} (A : E → ℝ) : E ⊕ Unit → ℝ := Sum.elim A (fun _ => 0)

def balancedActivation {E : Type*} (w : E → ℝ) (δ : ℝ) : E ⊕ Unit → ℝ :=
  Sum.elim (fun e => w e / δ) (fun _ => 0)

include hF hFi

variable {δ}

theorem balancedReferenceLaw_integrable :
    Integrable F (balancedReferenceLaw μ δ) := by
  exact integrable_add_measure.mpr ⟨((integrable_map_measure hF.aestronglyMeasurable measurable_inl.aemeasurable).mpr hFi).smul_measure ENNReal.ofReal_ne_top,
    (integrable_dirac' hF.stronglyMeasurable (by finiteness)).smul_measure ENNReal.ofReal_ne_top⟩

include hδ0 hδ1

theorem balancedReferenceLaw_integral :
    ∫ e, F e ∂balancedReferenceLaw μ δ =
      δ * (∫ e, F (Sum.inl e) ∂μ) + (1 - δ) * F (Sum.inr ()) := by
  rw [balancedReferenceLaw, integral_add_measure
    (((integrable_map_measure hF.aestronglyMeasurable measurable_inl.aemeasurable).mpr hFi).smul_measure ENNReal.ofReal_ne_top) ((integrable_dirac' hF.stronglyMeasurable (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_map measurable_inl.aemeasurable hF.aestronglyMeasurable,
    integral_dirac' _ _ hF.stronglyMeasurable,
    ENNReal.toReal_ofReal hδ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1)]
  rfl

omit hδ0 hδ1 hF hFi

theorem balancedIntercept_measurable
    {B : E → ℝ} (hB : Measurable B) {δ q : ℝ} : Measurable (balancedIntercept B δ q) :=
  hB.sumElim measurable_const

theorem balancedSlope_measurable
    {A : E → ℝ} (hA : Measurable A) : Measurable (balancedSlope A) :=
  hA.sumElim measurable_const

theorem balancedActivation_measurable
    {w : E → ℝ} (hw : Measurable w) (δ : ℝ) : Measurable (balancedActivation w δ) :=
  (hw.div_const δ).sumElim measurable_const

include hδ0

theorem balancedIntercept_integral_one
    (hδ1 : δ < 1)
    {B : E → ℝ} (hB : Measurable B) (hBi : Integrable B μ) :
    ∫ e, balancedIntercept B δ (∫ e, B e ∂μ) e ∂balancedReferenceLaw μ δ = 1 := by
  rw [balancedReferenceLaw_integral hδ0 hδ1.le
    (balancedIntercept_measurable hB) hBi]
  exact balancedResetAnchor_identity _ hδ1

include hδ1

theorem balancedSlope_integral_zero
    {A : E → ℝ} (hA : Measurable A) (hAi : Integrable A μ) (hcenter : ∫ e, A e ∂μ = 0) :
    ∫ e, balancedSlope A e ∂balancedReferenceLaw μ δ = 0 := by
  rw [balancedReferenceLaw_integral hδ0 hδ1 (balancedSlope_measurable hA) hAi]
  simp only [balancedSlope, Sum.elim_inl, Sum.elim_inr, hcenter, mul_zero, add_zero]

omit hδ0 hδ1

theorem balancedActivation_bound {E : Type*} {w : E → ℝ} {δ W : ℝ} (hδ : 0 < δ) (hW0 : 0 ≤ W)
    (hW : ∀ e, |w e| ≤ W) (e : E ⊕ Unit) : |balancedActivation w δ e| ≤ W / δ := by
  cases e with
  | inl e =>
    change |w e / δ| ≤ _
    rw [abs_div, abs_of_pos hδ]
    bound
  | inr e =>
    change |(0 : ℝ)| ≤ _
    simpa only [abs_zero] using div_nonneg hW0 hδ.le

include hδ hδ1

theorem balancedActivation_integral
    {w : E → ℝ} (hw : Measurable w) (F : E ⊕ Unit → ℝ) (hF : Measurable F)
    (hWF : Integrable (fun e => w e * F (Sum.inl e)) μ) :
    ∫ e, balancedActivation w δ e * F e ∂balancedReferenceLaw μ δ =
      ∫ e, w e * F (Sum.inl e) ∂μ := by
  rw [balancedReferenceLaw_integral hδ.le hδ1 (F := fun e => balancedActivation w δ e * F e)
    ((balancedActivation_measurable hw δ).mul hF) (by
        convert hWF.div_const δ using 1
        funext e
        change w e / δ * F (Sum.inl e) = w e * F (Sum.inl e) / δ
        ring)]
  simp only [balancedActivation, Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero, add_zero]
  have he : (fun e => w e / δ * F (Sum.inl e)) =
      (fun e => (w e * F (Sum.inl e)) / δ) := by funext e; ring
  rw [he, integral_div]
  field_simp

omit hδ hδ1

theorem boundedIntercept_integrable
    [IsFiniteMeasure μ] {B : E → ℝ} (hB : Measurable B)
    {a b : ℝ} (hb : ∀ e, B e ∈ Icc a b) : Integrable B μ := by
  apply (integrable_const (max |a| |b|)).mono' hB.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro e
  rw [Real.norm_eq_abs]
  grind

theorem boundedIntercept_mean_mem
    [IsProbabilityMeasure μ] {B : E → ℝ} (hB : Measurable B)
    {a b : ℝ} (hb : ∀ e, B e ∈ Icc a b) : (∫ e, B e ∂μ) ∈ Icc a b := by
  have hBi := @boundedIntercept_integrable _ _ μ _ B hB a b hb
  constructor
  · simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using integral_mono (integrable_const a) hBi (fun e => (hb e).1)
  · simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using integral_mono hBi (integrable_const b) (fun e => (hb e).2)

end

section
/-! Pointwise locality of the actual affine masked history recursion.
Changing all marks at one label cannot affect density outside that label's
patch, even when later overlapping updates are applied. Consequently the
actual integrated raw mass has the source's label-block oscillation bound. -/

open Function

attribute [local instance] Classical.propDecidable

section Recursion
variable {J X E C I : Type*} [DecidableEq J]

section
variable (patch : J → Set X) (slope intercept : J → E → X → ℝ) (response : J → E → C → C)
  (labels : I → J) (indices : List I) (marks : I → E) {a b : ℝ}
  (hlegal : ∀ j e x v, v ∈ Icc a b → slope j e x * v + intercept j e x ∈ Icc a b)
  {marks' : I → E} {j : J} (hm : ∀ i, labels i ≠ j → marks i = marks' i)
  (initial : (X → ℝ) × (J → C))

/-- A full density/coefficient history, allowing the affine density slope
to depend on the entire genuine mark (including its representation mark). -/
def affineRawHistory : (X → ℝ) × (J → C) :=
  indices.foldl (fun state i => rawPatchUpdate (labels i) (patch (labels i))
    (slope (labels i) (marks i)) (intercept (labels i) (marks i))
    (response (labels i) (marks i)) state) initial

include hm

variable {patch slope intercept labels indices}

theorem affineRawHistory_density_eq_outside_label (initial' : (X → ℝ) × (J → C)) {x : X} (hx : x ∉ patch j)
    (hi : initial.1 x = initial'.1 x) :
    (affineRawHistory patch slope intercept response labels indices marks initial).1 x =
      (affineRawHistory patch slope intercept response labels indices marks' initial').1 x := by
  induction indices generalizing initial initial' with
  | nil => exact hi
  | cons i indices ih =>
    apply ih
    dsimp only
    by_cases hlabel : labels i = j
    · simp only [rawPatchUpdate, affinePatchUpdate, hlabel, ite_eq_right hx]
      exact hi
    · rw [hm i hlabel]
      change (if x ∈ patch (labels i) then
        slope (labels i) (marks' i) x * initial.1 x + intercept (labels i) (marks' i) x
        else initial.1 x) = (if x ∈ patch (labels i) then
        slope (labels i) (marks' i) x * initial'.1 x + intercept (labels i) (marks' i) x
        else initial'.1 x)
      rw [hi]

omit hm
include hlegal

theorem affineRawHistory_density_interval
    (hi : ∀ x, initial.1 x ∈ Icc a b) :
    ∀ x, (affineRawHistory patch slope intercept response labels indices marks initial).1 x ∈ Icc a b := by
  induction indices generalizing initial with
  | nil => exact hi
  | cons i indices ih =>
    apply ih
    intro x
    dsimp only
    change (if x ∈ patch (labels i) then slope (labels i) (marks i) x * initial.1 x +
      intercept (labels i) (marks i) x else initial.1 x) ∈ Icc a b
    grind

end

theorem affineRawHistory_density_measurable [MeasurableSpace X]
    {patch : J → Set X} (hpatch : ∀ j, MeasurableSet (patch j))
    {slope intercept : J → E → X → ℝ}
    (hSlope : ∀ j e, Measurable (slope j e)) (hIntercept : ∀ j e, Measurable (intercept j e))
    {response : J → E → C → C} {labels : I → J} {indices : List I} {marks : I → E}
    (initial : (X → ℝ) × (J → C)) (hi : Measurable initial.1) :
    Measurable (affineRawHistory patch slope intercept response labels indices marks initial).1 := by
  induction indices generalizing initial with
  | nil => fun_prop
  | cons i indices ih =>
    apply ih
    dsimp only
    change Measurable (fun x => if x ∈ patch (labels i) then
      slope (labels i) (marks i) x * initial.1 x + intercept (labels i) (marks i) x else initial.1 x)
    exact Measurable.ite (hpatch _) (((hSlope _ _).mul hi).add (hIntercept _ _)) hi

end Recursion

theorem integral_mass_difference_le_patch {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {P : Set X} (hP : MeasurableSet P)
    {p p' : X → ℝ} (hpm : Measurable p) (hp'm : Measurable p')
    {a b : ℝ} (hab : a ≤ b) (hp : ∀ x, p x ∈ Icc a b) (hp' : ∀ x, p' x ∈ Icc a b)
    (hsupport : ∀ x, x ∉ P → p x = p' x) :
    |(∫ x, p x ∂μ) - ∫ x, p' x ∂μ| ≤ μ.real P * (b - a) := by
  let K := max |a| |b|
  have hbound (q : X → ℝ) (hq : ∀ x, q x ∈ Icc a b) (x : X) : ‖q x‖ ≤ K := by
    rw [Real.norm_eq_abs]
    grind
  have hi : Integrable p μ := (integrable_const K).mono' hpm.aestronglyMeasurable
    (Filter.Eventually.of_forall (hbound p hp))
  have hi' : Integrable p' μ := (integrable_const K).mono' hp'm.aestronglyMeasurable
    (Filter.Eventually.of_forall (hbound p' hp'))
  have hdiff (x : X) : |p x - p' x| ≤ P.indicator (fun _ => b-a) x := by
    by_cases hx : x ∈ P
    · rw [Set.indicator_of_mem hx]
      apply abs_le.mpr
      constructor <;> linarith [(hp x).1, (hp x).2, (hp' x).1, (hp' x).2]
    simp [*]
  rw [← integral_sub hi hi']
  calc
    _ ≤ ∫ x, |p x-p' x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => p x-p' x)
    _ ≤ _ :=
      integral_mono (hi.sub hi').abs ((integrable_const (b-a)).indicator hP) hdiff
    _ = _ := by simp [*]

theorem highTorusPatch_real_volume_le {d k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {j : HighWindowLabels d k} :
    (cubeVolume d).real (highTorusPatch d k j) ≤ (2 / (k : ℝ))^d := by
  simpa only [measureReal_def, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 / (k : ℝ))] using ENNReal.toReal_mono (by finiteness)
        (highTorusPatch_volume_le hk)

variable {E C : Type*} {d k : ℕ} [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (hk : 2 ≤ k) {dependent : HighWindowLabels d k → HighWindowLabels d k → Prop}
  (slope intercept : HighWindowLabels d k → E → Covariate d → ℝ)
  (hSlope : ∀ j e, Measurable (slope j e))
  (hIntercept : ∀ j e, Measurable (intercept j e))
  (response : HighWindowLabels d k → E → C → C) {a b : ℝ} (hab : a ≤ b)
  (hlegal : ∀ l e x v, v ∈ Icc a b → slope l e x * v + intercept l e x ∈ Icc a b)
  (initial : (Covariate d → ℝ) × (HighWindowLabels d k → C))

def highAffineMarkedMass
    (h : HistoryMarked dependent E) : ℝ :=
  ∫ x, (historyMarkedRawState dependent
    (fun j e state => rawPatchUpdate j (highTorusPatch d k j) (slope j e) (intercept j e)
      (response j e) state) initial h).1 x ∂cubeVolume d

include hk hSlope hIntercept hab hlegal

variable {intercept}

/-- The actual canonical marked history mass has bounded differences when
an entire label block of independent marks is replaced. -/
theorem highAffineMarkedMass_block_oscillation
    (him : Measurable initial.1) (hi : ∀ x, initial.1 x ∈ Icc a b)
    {g : HistoryShape (fun l j => ¬ dependent l j)}
    {marks marks' : Fin (historyShapeLength dependent g) → E} {j : HighWindowLabels d k}
    (hm : ∀ i, historyShapeCanonicalLabels g i ≠ j → marks i = marks' i) :
    |highAffineMarkedMass slope intercept response initial ⟨g, marks⟩ -
      highAffineMarkedMass slope intercept response initial ⟨g, marks'⟩| ≤
        (2 / (k : ℝ))^d * (b-a) := by
          let labels := historyShapeCanonicalLabels g
          let indices := (List.ofFn (fun i : Fin (historyShapeLength dependent g) => i))
          let _ := cubeVolume_isProbability d
          apply (integral_mass_difference_le_patch (cubeVolume d)
            (highTorusPatch_measurableSet j)
            (affineRawHistory_density_measurable (highTorusPatch_measurableSet) hSlope hIntercept initial him)
            (affineRawHistory_density_measurable (highTorusPatch_measurableSet) hSlope hIntercept initial him) hab
            (affineRawHistory_density_interval response
              marks hlegal initial hi)
            (affineRawHistory_density_interval response
              marks' hlegal initial hi)
            (fun x hx => affineRawHistory_density_eq_outside_label response marks hm initial initial hx rfl)).trans
          exact mul_le_mul_of_nonneg_right (highTorusPatch_real_volume_le hk) (sub_nonneg.mpr hab)
end

end NearlyMinimax
