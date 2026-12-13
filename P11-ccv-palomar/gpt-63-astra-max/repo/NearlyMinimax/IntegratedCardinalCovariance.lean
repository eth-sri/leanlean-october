module

public import NearlyMinimax.HighReferenceBalancing

@[expose] public section

noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory MvPolynomial Set
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! The actual logarithmically truncated scale integral in Appendix A.
Compactness proves genuine integrability before any matrix/response
interchange is used. -/

section
variable {n : ℕ} (i : Fin n) (T : ℝ) (hT : 1 ≤ T)

abbrev SpatialScaleIndex := {j : Fin n // j ≠ i}
abbrev SpatialScaleVector := SpatialScaleIndex i → ℝ

def spatialScaleExtend (t : SpatialScaleVector i) (j : Fin n) : ℝ :=
  if h : j ≠ i then t ⟨j, h⟩ else 0

variable {i}

def spatialScaleLogSum (t : SpatialScaleVector i) : ℝ :=
  ∑ j, Real.log (1 + max 0 (t j))

variable (i)

/-- Equal to S≤2logT in the nonnegative scale orthant. The max only
makes the defining function globally continuous. -/
def spatialScaleDomain : Set (SpatialScaleVector i) :=
  Ici 0 ∩ {t | spatialScaleLogSum t ≤ 2 * Real.log T}

theorem spatial_scale_domain_isClosed :
    IsClosed (spatialScaleDomain i T) :=
  isClosed_Ici.inter (isClosed_le (by
      apply continuous_finsetSum
      intro j _
      exact (continuous_const.add (continuous_const.max (continuous_apply j))).log (by intro t; positivity)) continuous_const)

include hT

theorem spatial_scale_domain_subset_box :
    spatialScaleDomain i T ⊆ Icc 0 (fun _ => T ^ 2 - 1) := by
  intro t ht
  refine ⟨ht.1, fun j => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogj := (Finset.single_le_sum (fun j _ => Real.log_nonneg (by linarith [le_max_left (0 : ℝ) (t j)])) (Finset.mem_univ j)).trans ht.2
  have htj : (0 : ℝ) ≤ t j := ht.1 j
  rw [max_eq_right htj] at hlogj
  have he := Real.exp_le_exp.mpr hlogj
  rw [Real.exp_log (by linarith : 0 < 1 + t j)] at he
  have hpow : Real.exp (2 * Real.log T) = T ^ 2 := by
    simpa only [Nat.cast_ofNat, Real.exp_log hT0] using Real.exp_nat_mul (Real.log T) 2
  bound

theorem spatial_scale_domain_isCompact :
    IsCompact (spatialScaleDomain i T) :=
  isCompact_Icc.of_isClosed_subset (spatial_scale_domain_isClosed i T)
    (spatial_scale_domain_subset_box i T hT)

def spatialScaleMeasure : Measure (SpatialScaleVector i) :=
  volume.restrict (spatialScaleDomain i T)

theorem spatial_scale_measure_finite :
    IsFiniteMeasure (spatialScaleMeasure i T) := by
  apply isFiniteMeasure_restrict.mpr
  exact (spatial_scale_domain_isCompact i T hT).measure_ne_top

end

section
variable {d n D : ℕ} {i : Fin n} (lam T : ℝ) (hT : 1 ≤ T) (U : Fin n → Covariate d)
  (t : SpatialScaleVector i) (β β' : HighFrameIndex d D)

def spatialCenteredCardinalMatrix : ℝ :=
  spatialCardinalScale lam (spatialScaleExtend i t) U i *
    highFrameCoefficients (spatialCardinalPolynomial U i) β *
    highFrameCoefficients (spatialCardinalPolynomial U i) β'

variable (i)

theorem spatial_centered_cardinal_scale_continuous :
    Continuous (fun t : SpatialScaleVector i => spatialCardinalScale lam (spatialScaleExtend i t) U i) := by
  unfold spatialCardinalScale
  apply continuous_finsetProd
  intro j _
  have hj := (continuous_apply j).comp (show Continuous (spatialScaleExtend i) by
      apply continuous_pi
      intro j
      by_cases hji : j ≠ i
      · simpa only [spatialScaleExtend, dite_eq_left hji] using continuous_apply (⟨j, hji⟩ : SpatialScaleIndex i)
      · simp only [spatialScaleExtend, dite_eq_right hji]; fun_prop)
  fun_prop

include hT in
theorem spatial_centered_cardinal_matrix_integrable :
    Integrable (fun t => spatialCenteredCardinalMatrix lam U t β β') (spatialScaleMeasure i T) := by
  apply ContinuousOn.integrableOn_compact (spatial_scale_domain_isCompact i T hT)
  exact (((spatial_centered_cardinal_scale_continuous i lam U).mul continuous_const).mul
    continuous_const).continuousOn

/-- The exact E_(k,T) from the paper, as a genuine coefficientwise
Lebesgue integral of its explicit cardinal products. -/
def integratedCardinalMatrix : ℝ :=
  ∑ i, ∫ t, spatialCenteredCardinalMatrix lam U t β β' ∂spatialScaleMeasure i T

def integratedCardinalWeight (i : Fin n) : ℝ :=
  ∫ t, spatialCardinalWeight lam (spatialScaleExtend i t) U i ∂spatialScaleMeasure i T

end

theorem spatial_frame_covariance_integral {κ α : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace α] {n : ℕ} {μ : Measure α} {A : α → κ → κ → ℝ}
    (hA : ∀ β β', Integrable (fun t => A t β β') μ)
    (φ : Fin n → κ → ℝ) (i l : Fin n) :
    spatialFrameCovariance (fun β β' => ∫ t, A t β β' ∂μ) φ i l =
      ∫ t, spatialFrameCovariance (A t) φ i l ∂μ := by
  unfold spatialFrameCovariance
  rw [integral_finsetSum _ (fun β _ => integrable_finsetSum _
    (fun β' _ => (hA β β').const_mul (φ i β * φ l β')))]
  apply Finset.sum_congr rfl
  intro β _
  rw [integral_finsetSum _ (fun β' _ => (hA β β').const_mul (φ i β * φ l β'))]
  apply Finset.sum_congr rfl
  intro β' _
  rw [integral_const_mul]

section
variable (alpha : ℝ) (ha : 0 ≤ alpha) {d n D : ℕ} (hn : n ≤ D) {q : ℕ} {C a V η : ℝ}
  (j : Fin n) {lam T : ℝ} (hC : C ≠ 0) (hT : 1 ≤ T) {U : Fin n → Covariate d}
  (t : SpatialScaleVector j) (i l : Fin n)
include hn in
theorem spatial_centered_cardinal_matrix_diagonal :
    spatialFrameCovariance (spatialCenteredCardinalMatrix (D := D) lam U t)
      (fun r => highFrameFeature (U r)) i l =
      if j = i ∧ i = l then spatialCardinalWeight lam (spatialScaleExtend j t) U j else 0 := by
  unfold spatialCenteredCardinalMatrix
  rw [spatial_frame_covariance_rank_one]
  have hdegree := (spatial_cardinal_polynomial_degree U j).trans (Nat.sub_le_sub_right hn 1)
  rw [← high_frame_polynomial_evaluation _ hdegree, ← high_frame_polynomial_evaluation _ hdegree]
  by_cases hji : j = i
  · subst j
    by_cases hil : i = l
    · subst l
      rw [ite_eq_left ⟨rfl, rfl⟩, ← spatial_cardinal_weight_product]
      ring
    · rw [ite_eq_right (by tauto), spatial_cardinal_polynomial_eval_neighbor U i (Ne.symm hil), mul_zero]
  · rw [ite_eq_right (by tauto), spatial_cardinal_polynomial_eval_neighbor U j (Ne.symm hji),
      mul_zero, zero_mul]

/-- The integrated covariance matrix is genuinely symmetric. -/
theorem integrated_cardinal_matrix_symmetric
    (β β' : HighFrameIndex d D) :
    integratedCardinalMatrix lam T U β β' = integratedCardinalMatrix lam T U β' β := by
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [] with t
  unfold spatialCenteredCardinalMatrix
  ring

include hn hT

/-- Exact evaluated diagonal of the actual scale integral E_(k,T). -/
theorem integrated_cardinal_matrix_diagonal :
    spatialFrameCovariance (integratedCardinalMatrix (D := D) lam T U)
      (fun j => highFrameFeature (U j)) i l =
      if i = l then integratedCardinalWeight lam T U i else 0 := by
  unfold integratedCardinalMatrix
  rw [spatial_frame_covariance_sum]
  simp_rw [spatial_frame_covariance_integral
    (fun β β' => spatial_centered_cardinal_matrix_integrable _ lam T hT U β β')]
  simp_rw [spatial_centered_cardinal_matrix_diagonal hn]
  rw [Finset.sum_eq_single i]
  · by_cases hil : i = l
    · subst l
      simp only [and_self, ite_true, integratedCardinalWeight]
    simp [*]
  · intro j _ hji
    simp [*]
  · simp

include hC

theorem integrated_cardinal_response_heat
    {g w : Fin n → ℝ} {c : HighFrameIndex d D → ℝ} {y : Fin n → Fin 3} :
    responseMatrixAction q C (integratedCardinalMatrix lam T U) c
      (fun c => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) c y) =
      η ^ 2 * ∑ i, (w i) ^ 2 * integratedCardinalWeight lam T U i *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i +
      highResponseDefect q C a V η (integratedCardinalMatrix lam T U) g w
        (fun i => highFrameFeature (U i)) c y := by
  apply high_response_matrix_heat_with_defect q C a V η _ hC
  · exact integrated_cardinal_matrix_symmetric
  · exact integrated_cardinal_matrix_diagonal hn hT

omit hn hC hT

/-- Coefficients of any finite polynomial product vary continuously
when each factor coefficient does; the antidiagonal convolution is
finite and independent of the parameter. -/
theorem mvpolynomial_product_coefficients_continuous {α κ σ : Type*}
    [TopologicalSpace α] [DecidableEq σ] {s : Finset κ}
    {P : κ → α → MvPolynomial σ ℝ}
    (hP : ∀ k ∈ s, ∀ β, Continuous (fun x => (P k x).coeff β)) :
    ∀ β, Continuous (fun x => (∏ k ∈ s, P k x).coeff β) := by
  classical
  induction s using Finset.induction_on with
  | empty => fun_prop
  | @insert k s hk ih =>
    intro β
    simp only [Finset.prod_insert hk, coeff_mul]
    apply continuous_finsetSum
    intro w _
    exact (hP k (Finset.mem_insert_self _ _) w.1).mul
      (ih (fun j hj => hP j (Finset.mem_insert_of_mem hj)) w.2)

theorem spatial_cardinal_polynomial_coefficients_continuous
    (β : Fin d →₀ ℕ) :
    Continuous (fun U : Fin n → Covariate d => (spatialCardinalPolynomial U i).coeff β) := by
  unfold spatialCardinalPolynomial
  refine mvpolynomial_product_coefficients_continuous
    (α := Fin n → Covariate d) (κ := Fin n) (σ := Fin d)
    (fun j _ δ => ?_) β
  simp only [spatialCardinalAffine, coeff_sum, coeff_sub, coeff_C_mul]
  apply continuous_finsetSum
  intro r _
  apply Continuous.sub
  · by_cases hδ : (0 : Fin d →₀ ℕ) = δ
    · simp only [coeff_C, hδ, ite_true]; fun_prop
    · simp only [coeff_C, hδ, ite_false]; exact continuous_const
  fun_prop

/-! Actual normalization of the unary scale law and probabilistic
range/monotonicity of the integrated cardinal weights. -/

def unaryScaleDensity (t : ℝ) : ℝ := t * alpha ^ 2 * Real.exp (-(alpha * t))

include ha

theorem unary_scale_density_integrable :
    IntegrableOn (unaryScaleDensity alpha) (Ici (0 : ℝ)) := by
  rcases eq_or_lt_of_le ha with hzero | hpos
  · subst alpha
    change Integrable (fun t : ℝ => t * 0 ^ 2 * Real.exp (-(0 * t))) (volume.restrict (Ici 0))
    simp
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    change Integrable (fun t => t * alpha ^ 2 * Real.exp (-(alpha * t))) (volume.restrict (Ioi 0))
    convert (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := alpha)
        (by norm_num) (by norm_num) hpos).const_mul (alpha ^ 2) using 1
    funext t
    simp only [Real.rpow_one]
    ring

theorem unary_scale_density_integral :
    (∫ t in Ici (0 : ℝ), unaryScaleDensity alpha t) = if alpha = 0 then 0 else 1 := by
  by_cases hzero : alpha = 0
  · simp [unaryScaleDensity, hzero]
  · have hGamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := alpha)
      (by norm_num) (lt_of_le_of_ne ha (Ne.symm hzero))
    have he : (unaryScaleDensity alpha) = fun t => alpha ^ 2 * (t * Real.exp (-(alpha * t))) := by
      funext t
      unfold unaryScaleDensity
      ring
    rw [he, integral_Ici_eq_integral_Ioi, integral_const_mul, ite_eq_right hzero]
    norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hGamma
    simp [*]

end

section
variable {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {x y : Covariate d}
include hlam

theorem spatial_unary_scale_integral_le_one :
    (∫ t in Ici (0 : ℝ), spatialUnaryWeight lam t x y) ≤ 1 := by
  have hdist : 0 ≤ spatialSquaredDistance x y := Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have he : (fun t => spatialUnaryWeight lam t x y) = unaryScaleDensity (lam * spatialSquaredDistance x y) := by
    funext t
    unfold spatialUnaryWeight unaryScaleDensity
    ring
  rw [he, unary_scale_density_integral _ (mul_nonneg hlam hdist)]
  split_ifs <;> norm_num

end

section
variable {d n : ℕ} (i : Fin n) {lam : ℝ} (hlam : 0 ≤ lam) (U : Fin n → Covariate d)

theorem spatial_cardinal_weight_scale_product
    (t : SpatialScaleVector i) :
    spatialCardinalWeight lam (spatialScaleExtend i t) U i =
      ∏ j : SpatialScaleIndex i, spatialUnaryWeight lam (t j) (U i) (U j.val) := by
  unfold spatialCardinalWeight
  rw [Finset.prod_subtype (p := fun j : Fin n => j ≠ i) ((Finset.univ : Finset (Fin n)).erase i)
    (fun j => by simp) (fun j : Fin n => spatialUnaryWeight lam (spatialScaleExtend i t j) (U i) (U j))]
  apply Finset.prod_congr rfl
  intro j _
  simp only [spatialScaleExtend, dite_eq_left j.property]

theorem spatial_scale_orthant_measure :
    (volume : Measure (SpatialScaleVector i)).restrict (Ici 0) =
      Measure.pi (fun _j : SpatialScaleIndex i => volume.restrict (Ici (0 : ℝ))) := by
  have hset : Ici (0 : SpatialScaleVector i) = Set.univ.pi (fun _ => Ici (0 : ℝ)) := by
    ext t
    simp only [mem_Ici, mem_pi, mem_univ, forall_true_left]
    rfl
  rw [hset]
  exact Measure.restrict_pi_pi (μ := fun _j : SpatialScaleIndex i => (volume : Measure ℝ)) _

include hlam in
theorem spatial_cardinal_weight_orthant_integrable :
    Integrable (fun t => spatialCardinalWeight lam (spatialScaleExtend i t) U i)
      (volume.restrict (Ici (0 : SpatialScaleVector i))) := by
  simp_rw [spatial_cardinal_weight_scale_product]
  rw [spatial_scale_orthant_measure]
  exact Integrable.fintype_prod (𝕜 := ℝ)
    (f := fun (j : SpatialScaleIndex i) (t : ℝ) => spatialUnaryWeight lam t (U i) (U j.val))
    (μ := fun _j : SpatialScaleIndex i => volume.restrict (Ici (0 : ℝ)))
    (fun j => by
      let x := U i
      let y := U j.val
      have he : (fun t => spatialUnaryWeight lam t x y) = unaryScaleDensity (lam * spatialSquaredDistance x y) := by
        funext t
        unfold spatialUnaryWeight unaryScaleDensity
        ring
      rw [he]
      exact unary_scale_density_integrable _ (mul_nonneg hlam
        (Finset.sum_nonneg (fun r _ => sq_nonneg _))))

theorem spatial_cardinal_weight_orthant_nonnegative :
    0 ≤ᵐ[volume.restrict (Ici (0 : SpatialScaleVector i))]
      (fun t => spatialCardinalWeight lam (spatialScaleExtend i t) U i) := by
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [spatial_cardinal_weight_scale_product]
  apply Finset.prod_nonneg
  intro j _
  have htj : (0 : ℝ) ≤ t j := ht j
  unfold spatialUnaryWeight
  positivity

variable {U}

include hlam in
theorem spatial_cardinal_weight_orthant_integral_le_one :
    (∫ t, spatialCardinalWeight lam (spatialScaleExtend i t) U i
      ∂volume.restrict (Ici (0 : SpatialScaleVector i))) ≤ 1 := by
  simp_rw [spatial_cardinal_weight_scale_product]
  rw [spatial_scale_orthant_measure, integral_fintype_prod_eq_prod
    (μ := fun _j : SpatialScaleIndex i => volume.restrict (Ici (0 : ℝ)))
    (fun (j : SpatialScaleIndex i) (t : ℝ) => spatialUnaryWeight lam t (U i) (U j.val))]
  apply (Finset.prod_le_prod₀ _ (fun j _ => spatial_unary_scale_integral_le_one hlam)).trans_eq
  · exact Finset.prod_const_one
  · intro j _
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    unfold spatialUnaryWeight
    positivity

theorem spatial_scale_measure_le_orthant (T : ℝ) :
    spatialScaleMeasure i T ≤ volume.restrict (Ici (0 : SpatialScaleVector i)) :=
  Measure.restrict_mono_set _ (fun _ ht => ht.1)

/-- The genuine integrated weights belong to [0,1], by the exact
unary Gamma normalization and finite-product Fubini. -/
theorem integrated_cardinal_weight_mem_unit (T : ℝ) (hlam : 0 ≤ lam) (U : Fin n → Covariate d) :
    integratedCardinalWeight lam T U i ∈ Icc (0 : ℝ) 1 := by
  have hnn := @spatial_cardinal_weight_orthant_nonnegative _ _ i lam U
  have hμ := spatial_scale_measure_le_orthant i T
  refine ⟨integral_nonneg_of_ae (hnn.filter_mono (ae_mono hμ)), ?_⟩
  exact (integral_mono_measure hμ hnn (spatial_cardinal_weight_orthant_integrable i hlam U)).trans
    (spatial_cardinal_weight_orthant_integral_le_one i hlam)

end

section
variable {d n D : ℕ} (hn : 2 ≤ n) {i : Fin n} {lam T : ℝ} (hlam : 0 < lam)
  {U : Fin n → Covariate d} (hU : ∀ j, j ≠ i → U i ≠ U j) {x y : Covariate d}
  (hxy : x ≠ y)
include hxy

theorem spatial_squared_distance_pos :
    0 < spatialSquaredDistance x y := by
  have he : ∃ r, x r ≠ y r := by
    grind
  obtain ⟨r, hr⟩ := he
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨r, Finset.mem_univ r, sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hr))⟩

include hlam

omit hxy
include hU

/-- Away from coincident observations the full untruncated scale
measure has exact weight one. -/
theorem spatial_cardinal_weight_orthant_integral_eq_one :
    (∫ t, spatialCardinalWeight lam (spatialScaleExtend i t) U i
      ∂volume.restrict (Ici (0 : SpatialScaleVector i))) = 1 := by
  simp_rw [spatial_cardinal_weight_scale_product]
  rw [spatial_scale_orthant_measure, integral_fintype_prod_eq_prod
    (μ := fun _j : SpatialScaleIndex i => volume.restrict (Ici (0 : ℝ)))
    (fun (j : SpatialScaleIndex i) (t : ℝ) => spatialUnaryWeight lam t (U i) (U j.val))]
  apply Finset.prod_eq_one
  intro j _
  let x := U i
  let y := U j.val
  have ha := mul_pos hlam (spatial_squared_distance_pos (hU j.val j.property))
  have he : (fun t => spatialUnaryWeight lam t x y) = unaryScaleDensity (lam * spatialSquaredDistance x y) := by
    funext t
    unfold spatialUnaryWeight unaryScaleDensity
    ring
  rw [he, unary_scale_density_integral _ ha.le, ite_eq_right ha.ne']

omit hlam hU

theorem spatial_scale_domain_one : spatialScaleDomain i 1 = {0} := by
  ext t
  constructor
  · intro ht
    apply mem_singleton_iff.mpr
    funext j
    have hsub := spatial_scale_domain_subset_box i 1 (by norm_num) ht
    have hhigh := hsub.2 j
    norm_num at hhigh
    exact le_antisymm hhigh (hsub.1 j)
  · rintro rfl
    constructor
    · simp
    · simp [spatialScaleLogSum]

include hn

theorem spatial_scale_measure_one_eq_zero :
    spatialScaleMeasure i 1 = 0 := by
  letI := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hji⟩ := exists_ne i
  letI : Nonempty (SpatialScaleIndex i) := ⟨⟨j, hji⟩⟩
  unfold spatialScaleMeasure
  rw [spatial_scale_domain_one]
  simp

theorem integrated_cardinal_matrix_one_eq_zero : integratedCardinalMatrix (D := D) lam 1 U = 0 := by
  funext β β'
  unfold integratedCardinalMatrix
  simp_rw [spatial_scale_measure_one_eq_zero hn, integral_zero_measure]
  exact Finset.sum_const_zero

omit hn
include hlam hU

end

/-! Exact permutation invariance of the actual truncated cardinal covariance,
including the dependent scale-coordinate change of variables. -/

def spatialScalePermutation {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    SpatialScaleIndex i ≃ SpatialScaleIndex (τ i) where
  toFun j := ⟨τ j.val, fun h => j.property (τ.injective h)⟩
  invFun j := ⟨τ.symm j.val, fun h => j.property
    ((τ.apply_symm_apply j.val).symm.trans (congrArg τ h))⟩
  left_inv j := Subtype.ext (τ.symm_apply_apply j.val)
  right_inv j := Subtype.ext (τ.apply_symm_apply j.val)

section
variable {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) (T : ℝ) (t : SpatialScaleVector i)
  (j : SpatialScaleIndex i)

@[simp] theorem spatialScalePermutation_val : (spatialScalePermutation τ i j).val = τ j.val := rfl

def spatialScaleReindex :
    SpatialScaleVector i ≃ᵐ SpatialScaleVector (τ i) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (spatialScalePermutation τ i)

@[simp] theorem spatialScaleReindex_apply :
    spatialScaleReindex τ i t (spatialScalePermutation τ i j) = t j := by
  simpa only [spatialScaleReindex] using
    MeasurableEquiv.piCongrLeft_apply_apply (spatialScalePermutation τ i)
      (β := fun _ : SpatialScaleIndex (τ i) => ℝ) t j

theorem spatial_scale_log_sum_reindex :
    spatialScaleLogSum (spatialScaleReindex τ i t) = spatialScaleLogSum t := by
  simpa only [spatialScaleLogSum, spatialScaleReindex_apply] using ((spatialScalePermutation τ i).sum_comp
      (fun j => Real.log (1 + max 0 (spatialScaleReindex τ i t j)))).symm

theorem spatial_scale_reindex_measurePreserving :
    MeasurePreserving (spatialScaleReindex τ i) (spatialScaleMeasure i T) (spatialScaleMeasure (τ i) T) := by
  have hp : MeasurePreserving (spatialScaleReindex τ i) volume volume :=
    measurePreserving_piCongrLeft (fun _ : SpatialScaleIndex (τ i) => (volume : Measure ℝ))
      (spatialScalePermutation τ i)
  have hr := hp.restrict_preimage (spatial_scale_domain_isClosed (τ i) T).measurableSet
  have hpre : (spatialScaleReindex τ i) ⁻¹' spatialScaleDomain (τ i) T = spatialScaleDomain i T := by
    ext t
    change spatialScaleReindex τ i t ∈ spatialScaleDomain (τ i) T ↔ t ∈ spatialScaleDomain i T
    have horthant : spatialScaleReindex τ i t ∈ Ici 0 ↔ t ∈ Ici 0 := by
      constructor
      · intro h j
        simpa only [Pi.zero_apply, spatialScaleReindex_apply] using h (spatialScalePermutation τ i j)
      · intro h j
        obtain ⟨j', rfl⟩ := (spatialScalePermutation τ i).surjective j
        simpa only [Pi.zero_apply, spatialScaleReindex_apply] using h j'
    simp only [spatialScaleDomain, mem_inter_iff, mem_setOf_eq,
      spatial_scale_log_sum_reindex, horthant]
  rw [hpre] at hr
  exact hr

end

variable {d n D : ℕ} {τ : Equiv.Perm (Fin n)} (U : Fin n → Covariate d) (i : Fin n)
  {lam T : ℝ} (t : SpatialScaleVector i) (β β' : HighFrameIndex d D)

private theorem cardinal_polynomial_index_product :
    spatialCardinalPolynomial U i = ∏ j : SpatialScaleIndex i, spatialCardinalAffine (U i) (U j.val) := by
  unfold spatialCardinalPolynomial
  rw [Finset.prod_subtype (p := fun j : Fin n => j ≠ i) ((Finset.univ : Finset (Fin n)).erase i)
    (fun j => by simp) (fun j : Fin n => spatialCardinalAffine (U i) (U j))]

private theorem cardinal_scale_index_product
    (U : Fin n → Covariate d) (t : SpatialScaleVector i) :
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

theorem spatial_cardinal_polynomial_perm :
    spatialCardinalPolynomial (U ∘ τ) i = spatialCardinalPolynomial U (τ i) := by
  rw [cardinal_polynomial_index_product, cardinal_polynomial_index_product]
  simpa only [Function.comp_def, spatialScalePermutation_val] using
    (spatialScalePermutation τ i).prod_comp
      (fun j => spatialCardinalAffine (U (τ i)) (U j.val))

theorem spatial_cardinal_scale_perm :
    spatialCardinalScale lam (spatialScaleExtend i t) (U ∘ τ) i =
      spatialCardinalScale lam (spatialScaleExtend (τ i) (spatialScaleReindex τ i t)) U (τ i) := by
  rw [cardinal_scale_index_product, cardinal_scale_index_product]
  simpa only [Function.comp_def, spatialScalePermutation_val, spatialScaleReindex_apply] using
    (spatialScalePermutation τ i).prod_comp (fun j => spatialScaleReindex τ i t j * lam ^ 2 *
      Real.exp (-(spatialScaleReindex τ i t j * lam * spatialSquaredDistance (U (τ i)) (U j.val))))

theorem spatial_centered_cardinal_integral_perm :
    (∫ t, spatialCenteredCardinalMatrix lam (U ∘ τ) t β β' ∂spatialScaleMeasure i T) =
      ∫ t, spatialCenteredCardinalMatrix lam U t β β' ∂spatialScaleMeasure (τ i) T := by
  rw [← (spatial_scale_reindex_measurePreserving τ i T).integral_comp']
  exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
    by
      simp only [spatialCenteredCardinalMatrix, spatial_cardinal_polynomial_perm,
        spatial_cardinal_scale_perm])

/-- The actual integrated cardinal coefficient covariance is invariant under
all observation permutations, with no separation or generic-position premise. -/
theorem integrated_cardinal_matrix_perm
    {U : Fin n → Covariate d} {β β' : HighFrameIndex d D} :
    integratedCardinalMatrix lam T (U ∘ τ) β β' = integratedCardinalMatrix lam T U β β' := by
  simp only [integratedCardinalMatrix, spatial_centered_cardinal_integral_perm]
  exact Equiv.sum_comp τ (fun i => ∫ t, spatialCenteredCardinalMatrix lam U t β β' ∂spatialScaleMeasure i T)

end NearlyMinimax
