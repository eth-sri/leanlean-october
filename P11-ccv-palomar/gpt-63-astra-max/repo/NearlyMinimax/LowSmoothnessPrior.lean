module

public import NearlyMinimax.LowSmoothness
public import NearlyMinimax.Projection

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-! # IID design patch counts

Patch membership is measured under an actual product probability measure
on the design sample. The binomial law is derived by partitioning that
sample space into disjoint membership cells.
-/

attribute [local instance] Classical.propDecidable

section
variable {α : Type*} (n : ℕ) (A : Set α) (s : Finset (Fin n)) (x : Fin n → α)

/-- Number of iid design observations falling in a patch. -/
def designPatchCount : ℕ :=
  (Finset.univ.filter fun i => x i ∈ A).card

variable {n}

/-- The cell with precisely the observation indices in `s` inside the patch. -/
def designMembershipCell : Set (Fin n → α) :=
  Set.pi Set.univ (fun i => if i ∈ s then A else Aᶜ)

theorem design_patch_count_le :
    designPatchCount n A x ≤ n := by
  unfold designPatchCount
  simpa using Finset.card_le_card (Finset.filter_subset (fun i => x i ∈ A) Finset.univ)

theorem design_membership_cell_iff :
    x ∈ designMembershipCell A s ↔ ∀ i, x i ∈ A ↔ i ∈ s := by
  simp only [designMembershipCell, Set.mem_pi, Set.mem_univ, forall_true_left]
  grind

theorem design_membership_cell_measurable [MeasurableSpace α]
    {n : ℕ} {A : Set α} (hA : MeasurableSet A) {s : Finset (Fin n)} :
    MeasurableSet (designMembershipCell A s) := by
  apply MeasurableSet.pi Set.countable_univ
  intro i _
  split_ifs
  · exact hA
  · exact hA.compl

theorem design_membership_cells_disjoint :
    Pairwise (fun s t : Finset (Fin n) => Disjoint (designMembershipCell A s) (designMembershipCell A t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro x hs ht
  apply hst
  ext i
  exact ((design_membership_cell_iff A s x).mp hs i).symm.trans
    ((design_membership_cell_iff A t x).mp ht i)

end

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {n : ℕ}
  {A : Set α} (hA : MeasurableSet A) (C η : ℝ) {e : ℕ → ℝ}

include hA

/-- Exact binomial count law, in real probabilities, for an arbitrary measurable
patch under an arbitrary iid design probability measure. -/
theorem iid_design_patch_count_probability
    {k : ℕ} :
    (Measure.pi (fun _ : Fin n => μ)).real {x : Fin n → α | designPatchCount n A x = k} =
      binomialCountMass n (μ.real A) k := by
  have design_patch_count_fiber :
      {x : Fin n → α | designPatchCount n A x = k} =
        ⋃ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, designMembershipCell A s := by
    ext x
    constructor
    · intro hx
      change designPatchCount n A x = k at hx
      apply Set.mem_iUnion.mpr
      refine ⟨Finset.univ.filter fun i => x i ∈ A, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · apply Finset.mem_powersetCard.mpr
        exact ⟨Finset.subset_univ _, hx⟩
      · rw [design_membership_cell_iff]
        grind
    · intro hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
      have hfilter : (Finset.univ.filter fun i => x i ∈ A) = s := by
        ext i
        simpa using (design_membership_cell_iff A s x).mp hxs i
      change (Finset.univ.filter fun i => x i ∈ A).card = k
      grind
  rw [measureReal_def, design_patch_count_fiber, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun s _ => measure_ne_top _ _)]
    have hcell (s : Finset (Fin n)) (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
        ((Measure.pi (fun _ : Fin n => μ)) (designMembershipCell A s)).toReal =
          (μ.real A) ^ k * (1 - μ.real A) ^ (n - k) := by
      have iid_design_membership_cell_measure :
          (Measure.pi (fun _ : Fin n => μ)) (designMembershipCell A s) =
            (μ A) ^ s.card * (μ Aᶜ) ^ (n - s.card) := by
        rw [designMembershipCell, Measure.pi_pi]
        simp only [apply_ite]
        rw [Finset.prod_ite]
        have hin : (Finset.univ.filter fun i : Fin n => i ∈ s) = s := by simp
        have hout : (Finset.univ.filter fun i : Fin n => i ∉ s) = Finset.univ \ s := by ext i; simp
        rw [hin, hout]
        simp [Finset.card_sdiff_of_subset (Finset.subset_univ s)]
      rw [iid_design_membership_cell_measure, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
          (Finset.mem_powersetCard.mp hs).2]
      have hcompl : μ.real Aᶜ = 1 - μ.real A := by
        simpa using measureReal_compl hA (μ := μ)
      change (μ.real A) ^ k * (μ.real Aᶜ) ^ (n - k) = _
      rw [hcompl]
    rw [Finset.sum_congr rfl hcell]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    unfold binomialCountMass
    ring
  · intro s hs t ht hst
    exact design_membership_cells_disjoint A hst
  · intro s _
    exact design_membership_cell_measurable hA

/-- The patch count is a measurable random variable. -/
theorem design_patch_count_measurable : Measurable (designPatchCount n A) := by
  have heq : designPatchCount n A =
      (fun x : Fin n → α => ∑ i : Fin n, if x i ∈ A then (1 : ℕ) else 0) := by
    funext x
    exact Finset.card_filter _ _
  rw [heq]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (hA.preimage (measurable_pi_apply i)) measurable_const measurable_const

/-- Every finite function of the actual patch count integrates against its
binomial law. This connects the counting estimate to the iid design measure. -/
theorem iid_design_count_integral :
    (∫ x : Fin n → α, e (designPatchCount n A x) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∑ k ∈ Finset.range (n + 1), binomialCountMass n (μ.real A) k * e k := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hm (k : ℕ) : MeasurableSet {x : Fin n → α | designPatchCount n A x = k} :=
    (measurableSet_singleton k).preimage (design_patch_count_measurable hA)
  have hdecomp (x : Fin n → α) : e (designPatchCount n A x) =
      ∑ k ∈ Finset.range (n + 1),
        ({x : Fin n → α | designPatchCount n A x = k}).indicator (fun _ => e k) x := by
    symm
    trans ({x : Fin n → α | designPatchCount n A x = designPatchCount n A x}).indicator
        (fun _ => e (designPatchCount n A x)) x
    · apply Finset.sum_eq_single (designPatchCount n A x)
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hn
        exact False.elim (hn (Finset.mem_range.mpr
          (Nat.lt_succ_iff.mpr (design_patch_count_le A x))))
    simp
  rw [funext hdecomp, integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_indicator_const (e k) (hm k), iid_design_patch_count_probability hA]
    rfl
  · intro k _
    exact (integrable_const (e k)).indicator (hm k)

end

section
/-! # Disjoint-support orthogonality and overlap variance

Product response measures give independence of disjoint coordinate patches.
A graph with bounded closed degree converts this orthogonality into an
energy bound for the sum of the patch scores.
-/

attribute [local instance] Classical.propDecidable

section
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {r : ι → Ω → ℝ}
  {A : ι → ι → Prop} (hsym : ∀ i j, A i j ↔ A j i) {D : ℕ}
include hsym in
private theorem overlap_matrix_sum_bound
    {e : ι → ℝ} {c : ι → ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (hdegree : ∀ i, (Finset.univ.filter (A i)).card ≤ D)
    (hzero : ∀ i j, ¬A i j → c i j = 0)
    (hpair : ∀ i j, c i j ≤ (1 / 2 : ℝ) * (e i + e j)) :
    (∑ i, ∑ j, c i j) ≤ D * ∑ i, e i := by
  have htranspose : (∑ i, ∑ j, if A i j then e j else 0) =
      ∑ i, ∑ j, if A i j then e i else 0 := by
    rw [Finset.sum_comm]
    simp [*]
  have hrow : (∑ i, ∑ j, if A i j then e i else 0) ≤ D * ∑ i, e i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdegree i) (he i)
  calc
    _ ≤ ∑ i, ∑ j, ((1 / 2 : ℝ) * (if A i j then e i else 0) +
        (1 / 2 : ℝ) * (if A i j then e j else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      refine Finset.sum_le_sum (fun j _ => ?_)
      grind
    _ = (1 / 2 : ℝ) * (∑ i, ∑ j, if A i j then e i else 0) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, if A i j then e j else 0) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by linarith

/-- Bounded-degree covariance aggregation for actual finite-measure expectations. -/
theorem finite_overlap_variance_bound
    (hsym : ∀ i j, A i j ↔ A j i) (hdegree : ∀ i, (Finset.univ.filter (A i)).card ≤ D)
    (hzero : ∀ i j, ¬A i j → (∫ x, r i x * r j x ∂μ) = 0) :
    (∫ x, (∑ i, r i x) ^ 2 ∂μ) ≤ D * ∑ i, ∫ x, (r i x) ^ 2 ∂μ := by
  have hpair (i j : ι) : (∫ x, r i x * r j x ∂μ) ≤
      (1 / 2 : ℝ) * ((∫ x, (r i x) ^ 2 ∂μ) + (∫ x, (r j x) ^ 2 ∂μ)) := by
    have h := integral_mono (μ := μ) (f := fun x => r i x * r j x)
      (g := fun x => (1 / 2 : ℝ) * ((r i x) ^ 2 + (r j x) ^ 2))
      Integrable.of_finite Integrable.of_finite (fun x => by nlinarith [sq_nonneg (r i x - r j x)])
    rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite] at h
    order
  calc
    _ = ∫ x, ∑ i, ∑ j, r i x * r j x ∂μ := by
      congr 1
      funext x
      rw [pow_two, Fintype.sum_mul_sum]
    _ = ∑ i, ∑ j, ∫ x, r i x * r j x ∂μ := by
      rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    _ ≤ _ := overlap_matrix_sum_bound hsym (fun i => integral_nonneg (fun x => sq_nonneg _))
      hdegree hzero hpair

end

section
variable {a : ℝ} (f V : ℝ) (ha : a ≠ 0) (hp : ∀ y, 0 ≤ ternaryMass a f V y) {n : ℕ}
  (μ : Fin n → Measure (Fin 3)) [∀ i, IsProbabilityMeasure (μ i)] (S T : Finset (Fin n))
  (hST : Disjoint S T) (R : (S → Fin 3) → ℝ) (Q : (T → Fin 3) → ℝ)
include hST

/-- Centered local scores on disjoint supports are conditionally orthogonal.
Their independence is derived from the product response measure. -/
theorem finite_product_local_scores_orthogonal
    (hR : (∫ y : Fin n → Fin 3, R (fun i : S => y i) ∂Measure.pi μ) = 0) :
    (∫ y : Fin n → Fin 3, R (fun i : S => y i) * Q (fun i : T => y i) ∂Measure.pi μ) = 0 := by
  have hi :
      IndepFun (fun y : Fin n → Fin 3 => R (fun i : S => y i))
        (fun y : Fin n → Fin 3 => Q (fun i : T => y i)) (Measure.pi μ) := by
    have hi : iIndepFun (fun i (y : Fin n → Fin 3) => y i) (Measure.pi μ) :=
      iIndepFun_pi (fun _ => measurable_id.aemeasurable)
    exact (hi.indepFun_finset S T hST (fun i => measurable_pi_apply i)).comp (measurable_of_countable R) (measurable_of_countable Q)
  rw [hi.integral_fun_mul_eq_mul_integral
    (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable, hR, zero_mul]

/-- The ternary response masses as an actual probability mass function on indices. -/
def ternaryIndexPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (ternaryMass a f V y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hp y), ternary_normalized ha]
    norm_num)

/-- The corresponding genuine conditional response probability measure. -/
def ternaryIndexMeasure : Measure (Fin 3) :=
  (ternaryIndexPMF f V ha hp).toMeasure

end

instance ternaryIndexMeasure_isProbability (a f V : ℝ) (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ ternaryMass a f V y) : IsProbabilityMeasure (ternaryIndexMeasure f V ha hp) :=
  PMF.toMeasure.isProbabilityMeasure _

variable (m n : ℕ) (a V : ℝ) (f : Fin n → ℝ) (ha : a ≠ 0)
  (hp : ∀ i y, 0 ≤ ternaryMass a (f i) V y)

/-- The conditional product measure has exactly the finite likelihood masses
used in the score construction. -/
theorem ternary_index_product_singleton
    (y : Fin n → Fin 3) :
    (Measure.pi (fun i => ternaryIndexMeasure (f i) V ha (hp i))).real {y} =
      ∏ i, ternaryMass a (f i) V (y i) := by
  have heq : ({y} : Set (Fin n → Fin 3)) = Set.pi Set.univ (fun i => ({y i} : Set (Fin 3))) := by
    grind
  rw [measureReal_def, heq, Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (ternaryIndexMeasure (f i) V ha (hp i)).real {(y i)} = ternaryMass a (f i) V (y i)
  let y := y i
  rw [measureReal_def, ternaryIndexMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  exact ENNReal.toReal_ofReal (hp i y)

/-- Finite score expectations agree exactly with integrals under the actual
conditional response product measure. -/
theorem ternary_index_product_integral
    (F : (Fin n → Fin 3) → ℝ) :
    (∫ y, F y ∂Measure.pi (fun i => ternaryIndexMeasure (f i) V ha (hp i))) =
      ∑ y, (∏ i, ternaryMass a (f i) V (y i)) * F y := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [ternary_index_product_singleton, smul_eq_mul]

end

section
/-! # Local support of the actual observable scores

The other likelihood factors cancel from a patch score. Consequently its
value depends only on responses inside the window's support, and actual
coordinate scores on disjoint supports are orthogonal.
-/

attribute [local instance] Classical.propDecidable

section
variable (m n : ℕ) (a V η : ℝ) (base : Fin n → ℝ) {z : ℝ} {g w : Fin n → ℝ}
  (S : Finset (Fin n)) (hw : ∀ i, i ∉ S → w i = 0) {y : Fin n → Fin 3} {i : Fin n}
  (hp : ∀ k, 0 < ternaryMass a (g k + η * w k * z) V (y k))
include hp

private theorem patch_variance_ratio :
    patchVarianceTerm a V η g w y z i / patchResponseProduct a V η g w y z =
      ternaryVarianceDerivative a (y i) / ternaryMass a (g i + η * w i * z) V (y i) := by
  unfold patchVarianceTerm patchResponseProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_div_mul_right _ _ (ne_of_gt (Finset.prod_pos (fun k _ => hp k)))

private theorem patch_score_ratio_representation :
    patchObservableScore a V η g w y z =
      symmetricDifference (patchResponseProduct a V η g w y) /
        patchResponseProduct a V η g w y z -
      η ^ 2 * ∑ i, (w i) ^ 2 *
        (ternaryVarianceDerivative a (y i) / ternaryMass a (g i + η * w i * z) V (y i)) := by
  unfold patchObservableScore patchScoreNumerator
  rw [sub_div]
  simp_rw [mul_div_assoc, Finset.sum_div, mul_div_assoc, patch_variance_ratio n a V η hp]

omit hp
include hw

/-- A patch score depends only on response coordinates in the support of its window. -/
theorem patch_score_depends_on_support {y' : Fin n → Fin 3} (hyy : ∀ i ∈ S, y i = y' i)
    (hp : ∀ i b, 0 < ternaryMass a (g i + η * w i * z) V b) :
    patchObservableScore a V η g w y z = patchObservableScore a V η g w y' z := by
  let outside (v : Fin n → Fin 3) :=
    ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, ternaryMass a (g i) V (v i)
  let inside (v : Fin n → Fin 3) (u : ℝ) :=
    ∏ i ∈ S, ternaryMass a (g i + η * w i * u) V (v i)
  have hfactor (v : Fin n → Fin 3) (u : ℝ) :
      patchResponseProduct a V η g w v u = outside v * inside v u := by
    unfold patchResponseProduct
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    dsimp [outside, inside]
    congr 1
    apply Finset.prod_congr rfl
    grind
  have hout (v : Fin n → Fin 3) : outside v ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro i hi
    simpa [hw i (Finset.mem_sdiff.mp hi).2] using hp i (v i)
  have hs (u : ℝ) : inside y u = inside y' u := by
    apply Finset.prod_congr rfl
    solve_by_elim
  have hratio (u : ℝ) : patchResponseProduct a V η g w y u /
      patchResponseProduct a V η g w y z =
      patchResponseProduct a V η g w y' u / patchResponseProduct a V η g w y' z := by
    rw [hfactor, hfactor, hfactor, hfactor, hs, hs]
    field_simp [hout y, hout y', ne_of_gt (Finset.prod_pos (fun i _ => hp i (y' i)))]
  rw [patch_score_ratio_representation n a V η (fun i => hp i (y i)),
    patch_score_ratio_representation n a V η (fun i => hp i (y' i))]
  congr 1
  · unfold symmetricDifference
    grind
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · rw [hyy i hi]
    simp [*]

omit hw

/-- The actual coordinate score agrees with its one-dimensional patch representation. -/
theorem latent_coordinate_score_eq_patch
    (w : Fin n → Fin m → ℝ) (ξ : Fin m → Fin 3)
    (j : Fin m) (y : Fin n → Fin 3) :
    finiteCoordinateScore a V η (latentRegression η base w) w ξ y j =
      patchObservableScore a V η (latentRegressionWithout η base w ξ j)
        (fun i => w i j) y (ternaryValue 1 (ξ j)) := by
  unfold finiteCoordinateScore finiteCoordinateScoreNumerator patchObservableScore patchScoreNumerator
  rw [latent_regression_likelihood_difference]
  simp_rw [latent_regression_variance_term a V η base w ξ j]
  simp [finiteResponseLikelihood, patchResponseProduct,
    latent_regression_decomposition η base w ξ j]

/-- Exact locality of the actual full-field coordinate score. -/
theorem latent_coordinate_score_depends_on_support
    (w : Fin n → Fin m → ℝ) (ξ : Fin m → Fin 3)
    (j : Fin m) (S : Finset (Fin n)) (hw : ∀ i, i ∉ S → w i j = 0)
    (y y' : Fin n → Fin 3) (hyy : ∀ i ∈ S, y i = y' i)
    (hp : ∀ i b, 0 < ternaryMass a (latentRegression η base w ξ i) V b) :
    finiteCoordinateScore a V η (latentRegression η base w) w ξ y j =
      finiteCoordinateScore a V η (latentRegression η base w) w ξ y' j := by
  rw [latent_coordinate_score_eq_patch, latent_coordinate_score_eq_patch]
  apply patch_score_depends_on_support n a V η S hw hyy
  intro i b
  simpa [latent_regression_decomposition η base w ξ j] using hp i b

/-- Extend a local response tuple by the zero response index outside its support. -/
def extendPatchResponses (y : S → Fin 3) : Fin n → Fin 3 :=
  fun i => if hi : i ∈ S then y ⟨i, hi⟩ else 1

/-- Actual coordinate scores on disjoint supports are orthogonal under the
actual conditional ternary response product measure. -/
theorem latent_coordinate_scores_orthogonal
    {w : Fin n → Fin m → ℝ} {ξ : Fin m → Fin 3}
    {j k : Fin m} {S T : Finset (Fin n)} (hST : Disjoint S T)
    (hwS : ∀ i, i ∉ S → w i j = 0) (hwT : ∀ i, i ∉ T → w i k = 0)
    {ha : a ≠ 0} (hp : ∀ i b, 0 < ternaryMass a (@latentRegression m n η base w ξ i) V b) :
    (∫ y : Fin n → Fin 3,
      @finiteCoordinateScore m n a V η (@latentRegression m n η base w) w ξ y j *
        @finiteCoordinateScore m n a V η (@latentRegression m n η base w) w ξ y k
      ∂Measure.pi (fun i => @ternaryIndexMeasure a (@latentRegression m n η base w ξ i) V ha
        (fun b => (hp i b).le))) = 0 := by
  let r :=
    fun j y => @finiteCoordinateScore m n a V η (@latentRegression m n η base w) w ξ y j
  let R := fun y => r j (extendPatchResponses n S y)
  let Q := fun y => r k (extendPatchResponses n T y)
  let μ := fun i =>
    @ternaryIndexMeasure a (@latentRegression m n η base w ξ i) V ha (fun b => (hp i b).le)
  have hR (y : Fin n → Fin 3) : r j y = R (fun i : S => y i) := by
    apply latent_coordinate_score_depends_on_support m n a V η base w ξ j S hwS
      y (extendPatchResponses n S (fun i : S => y i)) _ hp
    intro i hi
    simp [extendPatchResponses, hi]
  have hQ (y : Fin n → Fin 3) : r k y = Q (fun i : T => y i) := by
    apply latent_coordinate_score_depends_on_support m n a V η base w ξ k T hwT
      y (extendPatchResponses n T (fun i : T => y i)) _ hp
    intro i hi
    simp [extendPatchResponses, hi]
  have hL : ∀ y, 0 < @finiteResponseLikelihood m n a V (@latentRegression m n η base w) ξ y := fun y =>
    Finset.prod_pos (fun i _ => hp i (y i))
  have horth := finite_product_local_scores_orthogonal μ S T hST R Q (by
      simp_rw [← hR]
      rw [ternary_index_product_integral]
      exact finite_coordinate_score_centered a V η w ξ j ha hL)
  grind

end

variable {m n : ℕ} {a V η : ℝ} (base : Fin n → ℝ) (w : Fin n → Fin m → ℝ)
  {ξ : Fin m → Fin 3} (S : Fin m → Finset (Fin n)) {D : ℕ}
  (hw : ∀ j i, i ∉ S j → w i j = 0) (hsquares : ∀ i, ∑ j, (w i j) ^ 2 = 1)
  (hdegree : ∀ j, (Finset.univ.filter fun k => ¬Disjoint (S j) (S k)).card ≤ D)
  (ha : a ≠ 0) (hp : ∀ i b, 0 < ternaryMass a (latentRegression η base w ξ i) V b)
include hw hdegree

include hsquares

/-- The full observable score inherits that bounded-overlap conditional energy bound. -/
theorem latent_full_score_variance_bound :
    (∫ y : Fin n → Fin 3,
      (finiteExperimentScore a V η (latentRegression η base w) ξ y) ^ 2
      ∂Measure.pi (fun i => ternaryIndexMeasure (latentRegression η base w ξ i) V ha
        (fun b => (hp i b).le))) ≤
      D * ∑ j, ∫ y : Fin n → Fin 3,
        (finiteCoordinateScore a V η (latentRegression η base w) w ξ y j) ^ 2
        ∂Measure.pi (fun i => ternaryIndexMeasure (latentRegression η base w ξ i) V ha
          (fun b => (hp i b).le)) := by
  simp_rw [finite_experiment_score_decomposition a V η w ξ _ hsquares]
  apply finite_overlap_variance_bound (A := fun j k => ¬Disjoint (S j) (S k))
  · grind
  · intro j
    convert hdegree j using 1
    congr 1
    ext k
    simp
  · intro j k hjk
    exact latent_coordinate_scores_orthogonal m n a V η base
      (not_not.mp hjk) (hw j) (hw k) hp
end

section
/-! # The actual low-smoothness ternary prior

This file connects the finite likelihood construction to the original model.
In the order-zero regime a globally bounded Hölder regression gives an
admissible extension on every extension domain in `ModelConstants`.
-/

theorem ternaryMass_measurable_comp {α : Type*} [MeasurableSpace α]
    {a V : ℝ} {F : α → ℝ} (hF : Measurable F) {y : Fin 3} :
    Measurable (fun x => ternaryMass a (F x) V y) := by
  fin_cases y <;> simp [ternaryMass] <;> fun_prop

/-- The errors have actual values `-a-f(x)`, `-f(x)`, and `a-f(x)`. -/
def ternaryErrorKernel {α : Type*} [MeasurableSpace α]
    (a V : ℝ) {F : α → ℝ} (hF : Measurable F) : Kernel α ℝ where
  toFun x := ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) •
    Measure.dirac (ternaryValue a y - F x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    apply Finset.measurable_sum
    intro y _
    exact (ENNReal.measurable_ofReal.comp (ternaryMass_measurable_comp hF)).mul
      (measurable_const.indicator (((measurable_const.sub hF) hs)))

section
variable {α : Type*} [MeasurableSpace α] {a V : ℝ} {F : α → ℝ} (hF : Measurable F)

theorem ternaryErrorKernel_apply
    (x : α) :
    ternaryErrorKernel a V hF x = ∑ y : Fin 3,
      ENNReal.ofReal (ternaryMass a (F x) V y) •
        Measure.dirac (ternaryValue a y - F x) := rfl

theorem ternaryErrorKernel_markov
    (ha : a ≠ 0)
    (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    IsMarkovKernel (ternaryErrorKernel a V hF) := by
  constructor
  intro x
  constructor
  simp only [ternaryErrorKernel_apply, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hp x y), ternary_normalized ha]
  simp

end

section
variable {α : Type*} [MeasurableSpace α] (a V : ℝ) (F : α → ℝ) (hF : Measurable F) (x : α)
  (ha : a ≠ 0) (hp : ∀ y, 0 ≤ ternaryMass a (F x) V y) (G : ℝ → ℝ)

theorem ternary_error_integrable :
    Integrable G (ternaryErrorKernel a V hF x) := by
  rw [ternaryErrorKernel_apply]
  apply integrable_finsetSum_measure.mpr
  intro y _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

include hp

theorem ternary_error_integral :
    (∫ u, G u ∂ternaryErrorKernel a V hF x) =
      ∑ y, ternaryMass a (F x) V y * G (ternaryValue a y - F x) := by
  rw [ternaryErrorKernel_apply, integral_finsetSum_measure]
  · simp [*]
  · intro y _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

include ha

theorem ternary_error_mean :
    (∫ u, u ∂ternaryErrorKernel a V hF x) = 0 := by
  rw [ternary_error_integral a V F hF x hp]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hm := @ternary_mean a (F x) V ha
  change (∑ y, ternaryMass a (F x) V y * ternaryValue a y) = F x at hm
  rw [hm, ternary_normalized ha]
  ring

theorem ternary_error_variance :
    (∫ u, u ^ 2 ∂ternaryErrorKernel a V hF x) = V := by
  rw [ternary_error_integral a V F hF x hp]
  exact ternary_variance ha

theorem ternary_error_fourth :
    (∫ u, u ^ 4 ∂ternaryErrorKernel a V hF x) =
      a ^ 2 * V + (6 * V - 3 * a ^ 2) * (F x) ^ 2 + 3 * (F x) ^ 4 := by
  rw [ternary_error_integral a V F hF x hp]
  exact ternary_fourth_central_moment ha

end

section
variable {d : ℕ} (C : ModelConstants d) {a V : ℝ} (U : Set (Covariate d))
  {F : Covariate d → ℝ}

/-- Global bounds imply the paper's exact order-zero norm bound on any domain. -/
theorem holderNorm_order_zero_of_global_bounds
    {α M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hsup : ∀ x, |F x| ≤ M)
    (hmod : ∀ x y, |F x - F y| ≤ H * euclideanNorm (x - y) ^ α) :
    holderNorm U F 0 α ≤ ENNReal.ofReal (M + H) := by
  have hs : derivativeSup U F ≤ ENNReal.ofReal M := by
    apply iSup_le
    intro x
    exact ENNReal.ofReal_le_ofReal (hsup x)
  have hh : holderSeminorm U F α ≤ ENNReal.ofReal H := by
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    by_cases hxy : (x : Covariate d) = y
    · simp [hxy]
    · simp only [ite_eq_right_iff.mpr (fun h => False.elim (hxy h))]
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_iff₀ (Real.rpow_pos_of_pos
        (euclideanNorm_pos_of_ne_zero (sub_ne_zero.mpr hxy)) α)).mpr
          (hmod x y)
  rw [holderNorm_order_zero, ENNReal.ofReal_add hM hH]
  gcongr

/-- The genuine original-model parameter with uniform design and ternary errors. -/
def uniformTernaryParameter
    (hF : Measurable F) (ha : a ≠ 0) (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    RegressionParameter d := {
  density := fun _ => 1
  regression := F
  variance := V
  errors := ternaryErrorKernel a V hF
  errors_markov := ternaryErrorKernel_markov hF ha hp }

end

/-- Uniform interior margins for nonzero regression fields and the variance path. -/
structure LowSmoothnessTernaryConstants {d : ℕ} (C : ModelConstants d) where
  a : ℝ
  v : ℝ
  ρ : ℝ
  c : ℝ
  a_pos : 0 < a
  ρ_pos : 0 < ρ
  c_pos : 0 < c
  legal : ∀ f V, |f| ≤ ρ → |V - v| ≤ ρ →
    C.varianceLower < V ∧ V < C.varianceUpper ∧
      (∀ y, c ≤ ternaryMass a f V y) ∧
      ternaryExpectation a f V (fun y => (y - f) ^ 4) ≤ C.fourthBound

theorem lowSmoothnessTernaryConstants_exists {d : ℕ} (C : ModelConstants d) :
    Nonempty (LowSmoothnessTernaryConstants C) := by
  obtain ⟨P⟩ := parametricTernaryConstants_exists C
  let v := (P.l + P.r) / 2
  have hva : v < P.a ^ 2 := by dsimp [v]; linarith [P.variance_lt_square, P.interval]
  have hfourth : P.a ^ 2 * v < C.fourthBound := by
    refine (mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos P.a_pos)).trans_le P.fourth_le
    dsimp [v]; linarith [P.interval]
  obtain ⟨ρ, c, hρ, hc, hlegal⟩ :
      ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧
        ∀ f V : ℝ, |f| ≤ ρ → |V - v| ≤ ρ →
          C.varianceLower < V ∧ V < C.varianceUpper ∧
          (∀ y : Fin 3, c ≤ ternaryMass P.a f V y) ∧
          ternaryExpectation P.a f V (fun y => (y - f) ^ 4) ≤ C.fourthBound := by
    let p := v / (2 * P.a ^ 2)
    let q := 1 - v / P.a ^ 2
    let c := min p q / 2
    have ha2 := sq_pos_of_pos P.a_pos
    have hp : 0 < p := div_pos (by dsimp [v]; linarith [P.l_pos, P.interval]) (by positivity)
    have hq := sub_pos.mpr ((div_lt_one ha2).mpr hva)
    have hcp : c < p := by dsimp [c]; linarith [min_le_left p q]
    have hmass0 : ∀ y : Fin 3, c < ternaryMass P.a 0 v y := by
      intro y
      fin_cases y
      · simpa [ternaryMass, p] using hcp
      · simpa [ternaryMass, q] using by dsimp [c]; linarith [min_le_right p q]
      · simpa [ternaryMass, p] using hcp
    have hmassCont : ∀ y : Fin 3,
        Continuous (fun x : ℝ × ℝ => ternaryMass P.a x.1 x.2 y) := by
      intro y
      fin_cases y <;> simp [ternaryMass] <;> fun_prop
    have hVMinus : ∀ᶠ x : ℝ × ℝ in nhds (0, v), C.varianceLower < x.2 :=
      continuousAt_const.eventually_lt continuous_snd.continuousAt
        (by dsimp [v]; linarith [P.lower_le, P.interval])
    have hVPlus : ∀ᶠ x : ℝ × ℝ in nhds (0, v), x.2 < C.varianceUpper :=
      continuous_snd.continuousAt.eventually_lt continuousAt_const
        (by dsimp [v]; linarith [P.upper_le, P.interval])
    have hfourthCont : Continuous (fun x : ℝ × ℝ =>
        P.a ^ 2 * x.2 + (6 * x.2 - 3 * P.a ^ 2) * x.1 ^ 2 + 3 * x.1 ^ 4) := by
      fun_prop
    have hfourth : ∀ᶠ x : ℝ × ℝ in nhds (0, v),
        P.a ^ 2 * x.2 + (6 * x.2 - 3 * P.a ^ 2) * x.1 ^ 2 + 3 * x.1 ^ 4 < C.fourthBound := by
      apply hfourthCont.continuousAt.eventually_lt continuousAt_const
      simpa using hfourth
    have hevent : ∀ᶠ x : ℝ × ℝ in nhds (0, v),
        C.varianceLower < x.2 ∧ x.2 < C.varianceUpper ∧
        (∀ y : Fin 3, c < ternaryMass P.a x.1 x.2 y) ∧
        P.a ^ 2 * x.2 + (6 * x.2 - 3 * P.a ^ 2) * x.1 ^ 2 + 3 * x.1 ^ 4 < C.fourthBound := by
      filter_upwards [hVMinus, hVPlus, Filter.eventually_all.mpr (fun y =>
        continuousAt_const.eventually_lt (hmassCont y).continuousAt (hmass0 y)), hfourth] with x hm hp hq hf
      exact ⟨hm, hp, hq, hf⟩
    obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp hevent
    refine ⟨ε / 2, c, by positivity, div_pos (lt_min hp hq) (by norm_num), ?_⟩
    intro f V hf hV
    have hdist : dist (f, V) (0, v) < ε := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (by linarith) (by linarith)
    obtain ⟨hm, hp, hq, hfourth⟩ := hbound hdist
    refine ⟨hm, hp, fun y => (hq y).le, ?_⟩
    rw [ternary_fourth_central_moment (ne_of_gt P.a_pos)]
    order
  exact ⟨⟨P.a, v, ρ, c, P.a_pos, hρ, hc, hlegal⟩⟩

namespace LowSmoothnessTernaryConstants

variable {d : ℕ} {C : ModelConstants d} (P : LowSmoothnessTernaryConstants C)

variable (F : Covariate d → ℝ) (hF : Continuous F) (η t f : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
  (hη : η ^ 2 ≤ P.ρ)

def variancePath : ℝ := P.v - η ^ 2 * t

include ht

theorem variance_path_distance :
    |P.variancePath η t - P.v| ≤ η ^ 2 := by
  simp only [variancePath, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg η),
    abs_of_nonneg ht.1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 (sq_nonneg η)

include hη

theorem path_legality
    (hf : |f| ≤ P.ρ) :
    C.varianceLower < P.variancePath η t ∧ P.variancePath η t < C.varianceUpper ∧
      (∀ y, P.c ≤ ternaryMass P.a f (P.variancePath η t) y) ∧
      ternaryExpectation P.a f (P.variancePath η t) (fun y => (y - f) ^ 4) ≤ C.fourthBound :=
  P.legal f (P.variancePath η t) hf ((P.variance_path_distance η t ht).trans hη)

/-- A canonical actual-model parameter along the variance path. -/
def pathParameter
    (hf : ∀ x, |F x| ≤ P.ρ) :
    RegressionParameter d :=
  uniformTernaryParameter hF.measurable P.a_pos.ne'
    (fun x y => P.c_pos.le.trans ((P.path_legality η t (F x) ht hη (hf x)).2.2.1 y))

theorem pathParameter_admissible_order_zero
    (hf : ∀ x, |F x| ≤ P.ρ)
    (horder : C.order = 0) (M H : ℝ) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hbudget : M + H ≤ C.holderBound) (hsup : ∀ x, |F x| ≤ M)
    (hmod : ∀ x y, |F x - F y| ≤ H * euclideanNorm (x - y) ^ C.smoothness) :
    Admissible C (P.pathParameter F hF η t ht hη hf) := by
  have hlegal (x : Covariate d) := P.path_legality η t (F x) ht hη (hf x)
  have uniformTernaryParameter_admissible_order_zero
      (hfourth : ∀ x, P.a ^ 2 * (P.variancePath η t) + (6 * (P.variancePath η t) - 3 * P.a ^ 2) * (F x) ^ 2 + 3 * (F x) ^ 4 ≤ C.fourthBound) :
      Admissible C (uniformTernaryParameter hF.measurable P.a_pos.ne'
        (LowSmoothnessTernaryConstants.pathParameter._proof_3 P F η t ht hη hf)) := by
    let V := P.variancePath η t
    have hp := LowSmoothnessTernaryConstants.pathParameter._proof_3 P F η t ht hη hf
    refine ⟨measurable_const, hF.measurable, ?_, ?_, ?_, (hlegal 0).1.le, (hlegal 0).2.1.le, ?_⟩
    · exact Filter.Eventually.of_forall (fun _ =>
        ⟨C.densityLower_lt_one.le, C.one_lt_densityUpper.le⟩)
    · simp only [uniformTernaryParameter, ENNReal.ofReal_one, lintegral_const, one_mul]
      exact cubeVolume_univ d
    · refine ⟨F, fun _ _ => rfl, ?_, ?_⟩
      · simpa [horder] using
          (contDiffOn_zero.mpr hF.continuousOn : ContDiffOn ℝ 0 F C.domain)
      · have hα : C.alpha = C.smoothness := by simp [ModelConstants.alpha, horder]
        rw [horder, hα]
        exact (holderNorm_order_zero_of_global_bounds C.domain hM hH
          hsup hmod).trans (ENNReal.ofReal_le_ofReal hbudget)
    · apply Filter.Eventually.of_forall
      intro x
      refine ⟨ternary_error_integrable P.a V F hF.measurable x _,
        ternary_error_integrable P.a V F hF.measurable x _,
        ternary_error_integrable P.a V F hF.measurable x _,
        ternary_error_mean P.a V F hF.measurable x P.a_pos.ne' (hp x),
        ternary_error_variance P.a V F hF.measurable x P.a_pos.ne' (hp x), ?_⟩
      exact (ternary_error_fourth P.a V F hF.measurable x P.a_pos.ne' (hp x)).trans_le (hfourth x)
  apply uniformTernaryParameter_admissible_order_zero
  intro x
  have hf4 := (hlegal x).2.2.2
  rw [ternary_fourth_central_moment P.a_pos.ne'] at hf4
  order

end LowSmoothnessTernaryConstants
end

/-! The actual ternary neighborhood lies in the effective original
variance interval, including the fourth-moment cap. -/

theorem LowSmoothnessTernaryConstants.effective_interval {d : ℕ}
    {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C)
    {V : ℝ} (hV : |V-Q.v| ≤ Q.ρ) : V ∈ Icc C.varianceLower (effectiveVarianceUpper C) := by
  have h := Q.legal 0 V (by simpa using Q.ρ_pos.le) hV
  have hp' : 0 < 1 - V / Q.a^2 := by simpa [ternaryMass] using Q.c_pos.trans_le (h.2.2.1 1)
  obtain ⟨θ,hθ,hθV⟩ := uniformZeroParameter_admissible C Q.a_pos h.1.le h.2.1.le
    ((div_lt_one (sq_pos_of_pos Q.a_pos)).mp (by linarith)) (by
      have hf := h.2.2.2
      rw [ternary_fourth_central_moment Q.a_pos.ne'] at hf
      simpa using hf)
  simpa only [hθV,effectiveVarianceUpper] using admissible_variance_effective_interval C hθ

end NearlyMinimax
