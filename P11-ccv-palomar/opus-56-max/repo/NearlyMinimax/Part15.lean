module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part05
public import NearlyMinimax.Part06
public import NearlyMinimax.Part08
public import NearlyMinimax.Part11
public import NearlyMinimax.Part12
public import NearlyMinimax.Part13
public import NearlyMinimax.Part14

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
attribute [local instance] Classical.propDecidable
def cardinalGeometryEnvelope {d n F } (q bd C a ρ η T)
    (U : Fin n → Covariate d) :=
  3^n * (2*cardinalRawAliasCoefficient n bd a η^2 *
    (∑ i, cardinalWeightDefect i (spatialInterpolationLambda d) T U)^2 +
    2*cardinalRawTaylorCoefficient n q bd C a ρ η^2 *
      spatialMatrixL1 (integratedCardinalMatrix (D := F) (spatialInterpolationLambda d) T U)^2)

theorem cardinalGeometryEnvelope_integrable_and_le (hd : 5 ≤ d) (hn : 2 ≤ n)
    (q bd C a ρ η) (hT : 1 ≤ T) :
    Integrable (cardinalGeometryEnvelope (F := F) q bd C a ρ η T)
      (fullSpatialPatchDesign d n) ∧
    ∫ U, cardinalGeometryEnvelope (F := F) q bd C a ρ η T U ∂fullSpatialPatchDesign d n ≤
      3^n * cardinalRawSpatialEnergyBudget d n q bd C a ρ η T := by
  have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  have hZ := by
    simpa [abs_of_nonneg (cardinalWeightDefect_mem_unit _ hlam T _).1] using finite_sum_abs_square_integrable (fullSpatialPatchDesign d n) Finset.univ
      _
      (fun i _ => cardinalWeightDefect_measurable i _ hT)
      fun i _ => cardinalWeightDefect_square_integrable i hlam hT
  have hE : Integrable (fun U => spatialMatrixL1 (integratedCardinalMatrix (D := F)
    (spatialInterpolationLambda d) T U) ^ 2) (fullSpatialPatchDesign d n) := by
    have he (U : Fin n → Covariate d) : globalCardinalBandMatrix (D := F)
        (spatialInterpolationLambda d) 1 T U =
        integratedCardinalMatrix (spatialInterpolationLambda d) T U := by
      unfold globalCardinalBandMatrix
      rw [integrated_cardinal_matrix_one_eq_zero hn]
      simp
    have hi := globalCardinalBandMatrix_square_integrable (D := F) hd hn (le_refl 1) hT hT
    measurability
  refine ⟨((hZ.const_mul _).add (hE.const_mul _)).const_mul _, ?_⟩
  unfold cardinalGeometryEnvelope
  rw [integral_const_mul, integral_add (hZ.const_mul _) (hE.const_mul _), integral_const_mul, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (cardinalWeightDefect_sum_square_integral_le (d := d) (by omega) hn hT)
    (by positivity : 0 ≤ 2*cardinalRawAliasCoefficient n bd a η^2))
    (mul_le_mul_of_nonneg_left ((by
      have he (U : Fin n → Covariate d) : globalCardinalBandMatrix (D := F)
          (spatialInterpolationLambda d) 1 T U =
          integratedCardinalMatrix (spatialInterpolationLambda d) T U := by
        unfold globalCardinalBandMatrix
        rw [integrated_cardinal_matrix_one_eq_zero hn]
        simp
      have hb := globalCardinalBandMatrix_square_integral_le (D := F) hd hn (le_refl 1) hT hT
      simp_rw [he] at hb
      simpa [cardinalBandSquareBudget] using hb))
      (by positivity : 0 ≤ 2*cardinalRawTaylorCoefficient n q bd C a ρ η^2))) (by simp)).trans_eq (by rfl)

theorem highCardinalRawNumerator_sum_square_le_geometry
    (ad bd) (haD : 0 < ad) (hab : ad < bd) (hT : 1 ≤ T)
    (m D q) (hn : 1 ≤ n) (hnm : n ≤ m) (hnD : n ≤ D) (hnF : n ≤ F) (hq : 1 ≤ q)
    (C a V η ρ) (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ/2) (U) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w) (hpD : ∀ i, p i ∈ Icc ad bd)
    (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (c : HighFrameIndex d F → ℝ) (hc : ∑ γ, |c γ| ≤ C⁻¹)
    (hp : ∀ f, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u) :
    ∑ y : Fin n → Fin 3, highCardinalRawNumerator ad bd (spatialInterpolationLambda d) T m D q
      C a V η U p g w c y^2 ≤ cardinalGeometryEnvelope (F := F) q bd C a ρ η T U := by
  have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  exact (Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    highCardinalRawNumerator_square_bound_of_chart ad bd _ haD hab hlam hT m D q hn hnm hnD hnF hq
      C a V η ρ hC ha hη hρ hηρ U hU p g w hpD hg hw c hc hp y).trans_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; rfl)

def fineFieldGeometryEnvelope (ad bd T0 N M q C a ρ η)
    (U : Fin n → Covariate d) :=
  3^n * (finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ*n^2*η^2))^2 *
      (∑ S ∈ Finset.univ.powerset.filter fun S => 4 ≤ S.card ∧ Even S.card,
        |finePairTimeSubsetMoment T0 N U S|)^2

def finePairAliasGeometryEnvelope (ad bd T0 N M q C a ρ η)
    (U : Fin n → Covariate d) :=
  3^n * (finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ*n^2*η^2))^2 *
      (∑ S ∈ Finset.univ.powersetCard 2, |finePairTimeSubsetMoment T0 N U S|)^2

theorem fineFieldGeometryEnvelope_integrable_and_le [NeZero d] (hd : 3 ≤ d)
    (ad bd T0 N) (hT0 : 0 < T0) (M q C a ρ η) :
    Integrable (fineFieldGeometryEnvelope ad bd T0 N M q C a ρ η) (fullSpatialPatchDesign d n) ∧
    ∫ U, fineFieldGeometryEnvelope ad bd T0 N M q C a ρ η U ∂fullSpatialPatchDesign d n ≤
      3^n*finePairEvenActionSpatialBudget d n M q ad bd C a ρ η T0 := by
  let s := (Finset.univ : Finset (Fin n)).powerset.filter fun S => 4 ≤ S.card ∧ Even S.card
  have hs (S) (hS : S ∈ s) : 4 ≤ S.card := by grind
  refine ⟨(finite_sum_abs_square_integrable _ s
    _
    (fun S _ => finePairTimeSubsetMoment_measurable T0 N S)
    fun S hS => finePairTimeSubsetMoment_square_integrable hd hT0 S (by grind)).const_mul _, ?_⟩
  unfold fineFieldGeometryEnvelope
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (finePairTimeSubsetMoment_sum_abs_square_integral_le hd (hi := N) hT0 s hs)
    (by positivity : 0 ≤ 3^n*(finePairDensityCoefficientBudget ad bd M n *
      (finePairResponseActionBudget d q C a ρ*n^2*η^2))^2)).trans_eq (by unfold finePairEvenActionSpatialBudget; ring)

theorem finePairAliasGeometryEnvelope_integrable_and_le [NeZero d] (hd : 4 < d)
    (ad bd T0 N) (hT0 : 0 < T0) (hN : T0 ≤ N) (M q C a ρ η) :
    Integrable (finePairAliasGeometryEnvelope ad bd T0 N M q C a ρ η) (fullSpatialPatchDesign d n) ∧
    ∫ U, finePairAliasGeometryEnvelope ad bd T0 N M q C a ρ η U ∂fullSpatialPatchDesign d n ≤
      3^n*finePairAliasActionSpatialBudget d n M q ad bd C a ρ η T0 := by
  let s := (Finset.univ : Finset (Fin n)).powersetCard 2
  refine ⟨(finite_sum_abs_square_integrable _ s
    _
    (fun S _ => finePairTimeSubsetMoment_measurable T0 N S)
    fun S hS => (finePairTimeSubsetMoment_two_subset_square_integrable_and_le hd hT0 hN S (by grind)).1).const_mul _, ?_⟩
  unfold finePairAliasGeometryEnvelope
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (finite_sum_square_integral_le _ s
    _
    _
    (fun S _ => (finePairTimeSubsetMoment_measurable T0 N S).abs)
    fun S hS => by simpa using (finePairTimeSubsetMoment_two_subset_square_integrable_and_le hd hT0 hN S (by grind)).1
    fun S hS => by simpa using (finePairTimeSubsetMoment_two_subset_square_integrable_and_le hd hT0 hN S (by grind)).2) (by positivity)).trans_eq (by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      unfold finePairAliasActionSpatialBudget
      ring)

theorem finePairPairAliasAction_sum_square_le_geometry
    (ad bd T0 N) (haD : 0 < ad) (hab : ad < bd) (M q) (hn : 1 ≤ n)
    (C a V η ρ) (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ/2) (U) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w) (hpD : ∀ i, p i ∈ Icc ad bd)
    (c : HighFrameIndex d F → ℝ)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) :
    ∑ y : Fin n → Fin 3, finePairPairAliasAction ad bd T0 N M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)^2 ≤
        finePairAliasGeometryEnvelope ad bd T0 N M q C a ρ η U := by
  let s := (Finset.univ : Finset (Fin n)).powersetCard 2
  let Z := ∑ S ∈ s, |finePairTimeSubsetMoment T0 N U S|
  have hy y := by
    have h := finePairPairAliasAction_abs_bound_of_chart ad bd T0 N haD hab M q hn C a V η ρ hC ha hη hρ hηρ
      U hU p g w hpD c y hc hg hw hp
    have he : (∑ S ∈ Finset.univ.powerset,
        if S.card = 2 then |finePairTimeSubsetMoment T0 N U S| else 0) = Z := by
      dsimp [Z, s]
      rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
    rw [he] at h
    change |_| ≤ finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ*n^2*η^2)*Z at h
    simpa [mul_pow] using (sq_le_sq₀ (abs_nonneg _) (by grind)).mpr h
  exact (Finset.sum_le_sum (s := Finset.univ) fun y _ => hy y).trans_eq (by
    simp
    grind [finePairAliasGeometryEnvelope])

theorem finePairEvenFieldAction_sum_square_le_geometry
    (ad bd T0 N) (haD : 0 < ad) (hab : ad < bd) (M q) (hn : 1 ≤ n)
    (C a V η ρ) (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ/2) (U) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w) (hpD : ∀ i, p i ∈ Icc ad bd)
    (c : HighFrameIndex d F → ℝ)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) :
    ∑ y : Fin n → Fin 3, finePairEvenFieldAction ad bd T0 N M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)^2 ≤
        fineFieldGeometryEnvelope ad bd T0 N M q C a ρ η U := by
  let Z := ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter fun S => 4 ≤ S.card ∧ Even S.card, |finePairTimeSubsetMoment T0 N U S|
  have hy y := by
    have h := finePairEvenFieldAction_abs_bound_of_chart ad bd T0 N haD hab M q hn C a V η ρ hC ha hη hρ hηρ
      U hU p g w hpD c y hc hg hw hp
    have he : (∑ S ∈ Finset.univ.powerset,
        if 4 ≤ S.card ∧ Even S.card then |finePairTimeSubsetMoment T0 N U S| else 0) = Z := by
      dsimp [Z]
      rw [Finset.sum_filter]
    rw [he] at h
    change |_| ≤ finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ*n^2*η^2)*Z at h
    simpa [mul_pow] using (sq_le_sq₀ (abs_nonneg _) (by grind)).mpr h
  exact (Finset.sum_le_sum (s := Finset.univ) fun y _ => hy y).trans_eq (by
    simp
    grind [fineFieldGeometryEnvelope])

def finePairCountTwoGeometryEnvelope (bd a ρ η N) (U : Fin 2 → Covariate d) :=
  9*(η^2*bd^2*((2*ρ+a)/a^2)^2)^2*finePairDistanceFactor N (U 0) (U 1)^2

theorem finePairCountTwoGeometryEnvelope_integrable_and_le (hd : 0 < d)
    (bd a ρ η) (hN : 0 < N) :
    Integrable (finePairCountTwoGeometryEnvelope bd a ρ η N) (fullSpatialPatchDesign d 2) ∧
    ∫ U, finePairCountTwoGeometryEnvelope bd a ρ η N U ∂fullSpatialPatchDesign d 2 ≤
      9*finePairCountTwoSpatialBudget d bd a ρ η N := by
  have hp := measurePreserving_finTwoArrow (volume.restrict (spatialPatchBox d))
  refine ⟨(hp.integrable_comp_of_integrable (finePairDistanceFactor_square_integrable hN)).const_mul _, ?_⟩
  unfold finePairCountTwoGeometryEnvelope
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left ((hp.integral_comp MeasurableEquiv.finTwoArrow.measurableEmbedding _).trans_le
      (finePairDistanceFactor_square_integral_le hd hN)) (by positivity)).trans_eq
    (by unfold finePairCountTwoSpatialBudget; ring)
theorem finePairCountTwoRawNumerator_sum_square_le_geometry [NeZero d] (hF : 3 ≤ F)
    (ad bd T0 N) (haD : 0 < ad) (hab : ad < bd) (hT0 : 0 ≤ T0) (hN : T0 ≤ N)
    (D M q) (hD : 2 ≤ D) (hM : 2 ≤ M) (hq : 2 ≤ q)
    (C a V η ρ) (hC : C ≠ 0) (ha : 0 < a) (hρ : 0 ≤ ρ)
    (U) (hU : ∀ i, U i ∈ hyperplaneCube d)
    (p g w) (hp : ∀ i, p i ∈ Icc ad bd) (hw : ∀ i, |w i| ≤ 1)
    (c : HighFrameIndex d F → ℝ)
    (hf : ∀ i, |coefficientRegression η g w (fun i => highFrameFeature (U i)) c i| ≤ ρ) :
    ∑ y : Fin 2 → Fin 3, finePairCountTwoRawNumerator ad bd T0 N D M q C a V η U p g w c y^2 ≤
      finePairCountTwoGeometryEnvelope bd a ρ η N U :=
    finePairCountTwoRawNumerator_sum_square_le hF ad bd T0 N haD hab hT0 hN D M q hD hM hq
      C a V η ρ hC ha hρ U hU p g w hp hw c hf

end

theorem gaussianPrimitiveLeft_continuous (lam t) (e : GaussianPrimitiveMark d) :
    Continuous (gaussianPrimitiveLeft lam t e) := by
  unfold gaussianPrimitiveLeft gaussianTrig
  split_ifs <;> unfold gaussianPhase <;> fun_prop

theorem centered_cardinal_factor_continuous (i lam)
    (z : CenteredCardinalMark d n i) (l) : Continuous (centeredCardinalFactor i lam z l) := by
  unfold centeredCardinalFactor
  split_ifs
  · unfold gaussianPrimitiveRight gaussianTrig gaussianAffineFactor
    split_ifs <;> unfold gaussianPhase <;> fun_prop
  · exact continuous_finset_prod _ (by simp [gaussianPrimitiveLeft_continuous])

theorem cardinal_separated_factor_continuous (lam)
    (z : CardinalSeparatedMark d n) (l) : Continuous (cardinalSeparatedFactor lam z l) :=
  centered_cardinal_factor_continuous z.1 lam z.2 l

section
variable {J : Type*} [Fintype J] [LinearOrder J]

omit [Fintype J] [LinearOrder J] in
/-- Independent-exchange equivalence is preserved by an arbitrary suffix. -/
theorem historyShapeRelation_append {independent : J → J → Prop} {u v : List J}
    (h : Relation.EqvGen (IndependentHistoryExchange independent) u v) (suffix : List J) :
    Relation.EqvGen (IndependentHistoryExchange independent) (u ++ suffix) (v ++ suffix) := by
  induction h with
  | rel u v h =>
    cases h with
    | swap before after x y hxy =>
      simpa using
        by tauto
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Appending an actual local-update label is well-defined on the history shape. -/
def historyShapeAppend (dependent : J → J → Prop) (j : J) :
    HistoryShape (fun a b => ¬ dependent a b) → HistoryShape fun a b => ¬ dependent a b :=
  Quotient.lift _
    fun _ _ h => Quotient.sound (historyShapeRelation_append h [j])

omit [Fintype J] [LinearOrder J] in
@[simp] theorem historyShapeAppend_mk (dependent : J → J → Prop) (j : J) (word : List J) :
    historyShapeAppend dependent j (Quotient.mk _ word) = Quotient.mk _ (word ++ [j]) := rfl

omit [Fintype J] in
/-- The append map cannot merge histories: dependent pair words right-cancel. -/
theorem historyShapeAppend_injective (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) :
    Function.Injective (historyShapeAppend dependent j) := by
  intro g h heq
  induction g using Quotient.inductionOn
  induction h using Quotient.inductionOn
  apply Quotient.sound
  apply historyShapeRelation_of_pair_projections hrefl hsymm
  intro i k hik
  have hc := congrArg (fun shape => historyShapePairCode dependent hrefl hsymm shape ⟨(i, k), hik⟩) heq
  change historyPairProjection i k _ = historyPairProjection i k _ at hc
  unfold historyPairProjection at hc ⊢
  simp_all

omit [Fintype J] in
@[simp] theorem historyShapeMultiplicity_append (dependent : J → J → Prop) (j i : J)
    (g : HistoryShape (fun a b => ¬ dependent a b)) :
    historyShapeMultiplicity dependent i (historyShapeAppend dependent j g) =
      historyShapeMultiplicity dependent i g + if j = i then 1 else 0 := by
  induction g using Quotient.inductionOn
  rename_i word
  change (word ++ [j]).count i = word.count i + if j = i then 1 else 0
  grind

@[simp] theorem historyShapeLength_append (dependent) (j : J)
    (g) :
    historyShapeLength dependent (historyShapeAppend dependent j g) = historyShapeLength dependent g + 1 := by
  induction g using Quotient.inductionOn
  rw [historyShapeAppend_mk, historyShapeLength_mk, historyShapeLength_mk]
  simp

end

section
variable {J : Type*} {n : ℕ}

def historyPositionStep (dependent : J → J → Prop) (labels : Fin n → J)
    (x y) := x < y ∧ dependent (labels x) (labels y)

theorem historyAdjacent_swap_lt (labels) (dependent : J → J → Prop)
    (i j x y : Fin n) (hij : i.val + 1 = j.val)
    (hind : ¬ dependent (labels i) (labels j))
    (hxy : historyPositionStep dependent labels x y) :
    Equiv.swap i j x < Equiv.swap i j y := by
  have hlt : x.val < y.val := hxy.1
  by_cases hxi : x = i
  · subst x
    by_cases hyj : y = j
    · subst y; exact (hind hxy.2).elim
    grind
  grind

theorem historyEquiv_reachable_iff {A B : Type*} (e : A ≃ B)
    (r s)
    (hstep : ∀ x y, r x y ↔ s (e x) (e y)) (x y) :
    Relation.ReflTransGen r x y ↔ Relation.ReflTransGen s (e x) (e y) := by
  constructor
  · exact Relation.ReflTransGen.lift e fun a b h => by grind x y
  · intro h
    have hlift := Relation.ReflTransGen.lift e.symm
       (p := r) fun a b h => by
        grind _ _ h
    grind

/-- The actual word heap relation is its dependency relation on positions. -/
theorem wordHeap_le_iff_position_reachable (word) (dependent : J → J → Prop)
    (x y : WordHeapPiece word dependent) :
    x ≤ y ↔ Relation.ReflTransGen (historyPositionStep dependent word.get) x.position y.position := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail hreach hstep ih => exact ih.tail hstep
  · intro h
    have hlift : ∀ {p q : Fin word.length},
        Relation.ReflTransGen (historyPositionStep dependent word.get) p q →
          Relation.ReflTransGen wordHeapStep (⟨p⟩ : WordHeapPiece word dependent) ⟨q⟩ := by
      intro p q hpq
      induction hpq with
      | refl => rfl
      | tail hreach hstep ih => tauto
    exact hlift h

/-- Actual dependency heaps are isomorphic when their generating positions are. -/
def wordHeapOrderIsoPosition (word word') (dependent : J → J → Prop)
    (e : Fin word.length ≃ Fin word'.length)
    (hstep : ∀ x y, historyPositionStep dependent word.get x y ↔
      historyPositionStep dependent word'.get (e x) (e y)) :
    WordHeapPiece word dependent ≃o WordHeapPiece word' dependent where
  toFun x := ⟨e x.position⟩
  invFun x := ⟨e.symm x.position⟩
  left_inv x := WordHeapPiece.ext (e.symm_apply_apply x.position)
  right_inv x := WordHeapPiece.ext (e.apply_symm_apply x.position)
  map_rel_iff' := by
    grind [wordHeap_le_iff_position_reachable, historyEquiv_reachable_iff]

/-- Tuple positions and their actual finite word positions are canonically identical. -/
def historyTuplePositionEquiv (labels : Fin n → J) : Fin (List.ofFn labels).length ≃ Fin n :=
  finCongr List.length_ofFn

theorem historyTuplePositionEquiv_get (labels : Fin n → J) (i) :
    (List.ofFn labels).get i = labels (historyTuplePositionEquiv labels i) := List.get_ofFn labels i

/-- The actual word-position permutation of an adjacent tuple exchange. -/
def historyTupleSwapPositions (labels : Fin n → J) (i j) :=
  (historyTuplePositionEquiv labels).trans
    ((Equiv.swap i j).trans (historyTuplePositionEquiv (labels ∘ Equiv.swap i j)).symm)

/-- Swapping adjacent independent updates constructs an actual dependency-heap order isomorphism. -/
def historyTupleSwapHeapIso (labels) (dependent : J → J → Prop)
    (hsymm : ∀ ⦃a b⦄, dependent a b → dependent b a)
    (i j : Fin n) (hij : i.val + 1 = j.val) (hind : ¬ dependent (labels i) (labels j)) :
    WordHeapPiece (List.ofFn labels) dependent ≃o
      WordHeapPiece (List.ofFn (labels ∘ Equiv.swap i j)) dependent :=
  wordHeapOrderIsoPosition _ _ dependent (historyTupleSwapPositions labels i j) (by
    intro x y
    unfold historyPositionStep
    simp only [historyTuplePositionEquiv_get]
    have hx : historyTuplePositionEquiv _
        (historyTupleSwapPositions labels i j x) = Equiv.swap i j (historyTuplePositionEquiv labels x) := by
      rfl
    have hy : historyTuplePositionEquiv _
        (historyTupleSwapPositions labels i j y) = Equiv.swap i j (historyTuplePositionEquiv labels y) := by
      rfl
    rw [hx, hy]
    simp only [Function.comp_def, Equiv.swap_apply_self]
    constructor
    · intro h
      have hpos : historyPositionStep dependent labels (historyTuplePositionEquiv labels x)
          (historyTuplePositionEquiv labels y) := by
        tauto
      have he := historyAdjacent_swap_lt labels dependent i j _ _ hij hind hpos
      tauto
    · intro h
      have hnew : historyPositionStep dependent (labels ∘ Equiv.swap i j)
          (Equiv.swap i j (historyTuplePositionEquiv labels x))
          (Equiv.swap i j (historyTuplePositionEquiv labels y)) := by
        constructor
        · exact h.1
        grind
      have hind' : ¬ dependent ((labels ∘ Equiv.swap i j) i) ((labels ∘ Equiv.swap i j) j) := by
        simpa using fun hd => hind (hsymm hd)
      exact ⟨by simpa [historyTuplePositionEquiv] using historyAdjacent_swap_lt _ dependent i j _ _ hij hind' hnew, h.2⟩)
end

section
variable {A B : Type*} [PartialOrder A] [PartialOrder B] [DecidableEq A] [DecidableEq B]

theorem historyMaximalPieces_orderIso_map (e : A ≃o B) (S) :
    historyMaximalPieces (S.map e.toEquiv.toEmbedding) =
      (historyMaximalPieces S).map e.toEquiv.toEmbedding := by
  classical
  have hmem : ∀ (T : Finset A) b, b ∈ T.map e.toEquiv.toEmbedding ↔ e.symm b ∈ T := by
    simp
  ext b
  rw [mem_historyMaximalPieces, hmem, hmem, mem_historyMaximalPieces]
  constructor
  · rintro ⟨hb, hm⟩
    use hb
    intro a ha hba
    apply e.injective
    simpa using
      hm _ (by simp_all) (by simpa using e.monotone hba)
  · rintro ⟨hb, hm⟩
    use hb
    intro c hc hbc
    have hh := hm (e.symm c) (by grind) (e.symm.monotone hbc)
    simp_all

/-- All genuine deletion coefficients are preserved, not just their eventual bounds. -/
theorem historyDeletionCoefficient_orderIso_map (e : A ≃o B) (weight k S) :
    historyDeletionCoefficient weight k (S.map e.toEquiv.toEmbedding) =
      historyDeletionCoefficient (weight ∘ e) k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [historyDeletionCoefficient_succ, historyMaximalPieces_orderIso_map, Finset.sum_map]
    congr with x hx
    rw [← Finset.map_erase, ih]
    rfl

/-- The actual upper-set density inherits invariance from its proved deletion polynomial. -/
theorem historyUpperDensity_orderIso_map (e : A ≃o B) (weight S t) :
    historyUpperDensity weight (S.map e.toEquiv.toEmbedding) t =
      historyUpperDensity (weight ∘ e) S t := by
  rw [historyUpperDensity_eq_deletionPolynomial, historyUpperDensity_eq_deletionPolynomial]
  unfold historyDeletionPolynomial
  rw [Finset.card_map]
  congr! with k hk
  rw [historyDeletionCoefficient_orderIso_map]

end

section
variable {A B : Type*} [PartialOrder A] [PartialOrder B] [DecidableEq A] [DecidableEq B]

theorem historyDeletionCoefficient_orderEmbedding_map (f : A ↪o B) (weight k S) :
    historyDeletionCoefficient weight k (S.map f.toEmbedding) =
      historyDeletionCoefficient (weight ∘ f) k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [historyDeletionCoefficient_succ, (by
      classical
      ext b
      constructor
      · intro hb
        have hb := mem_historyMaximalPieces.1 hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hb.1
        refine Finset.mem_map.2 ⟨x, mem_historyMaximalPieces.2 ⟨hx, ?_⟩, rfl⟩
        intro y hy hxy
        exact f.injective (hb.2 _ (Finset.mem_map.2 (by tauto)) (f.monotone hxy))
      · intro hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hb
        have hx := mem_historyMaximalPieces.1 hx
        refine mem_historyMaximalPieces.2 ⟨by grind, ?_⟩
        simp_all : historyMaximalPieces (S.map f.toEmbedding) = (historyMaximalPieces S).map f.toEmbedding), Finset.sum_map]
    congr with x hx
    rw [← Finset.map_erase, ih]
    rfl

theorem historyUpperDensity_orderEmbedding_map (f : A ↪o B) (weight S t) :
    historyUpperDensity weight (S.map f.toEmbedding) t = historyUpperDensity (weight ∘ f) S t := by
  rw [historyUpperDensity_eq_deletionPolynomial, historyUpperDensity_eq_deletionPolynomial]
  unfold historyDeletionPolynomial
  rw [Finset.card_map]
  congr! with k hk
  rw [historyDeletionCoefficient_orderEmbedding_map]

end

section
variable {A : Type*} {n : ℕ}

theorem historyTuple_swap_take (f : Fin n → A) (i j)
    (hij : i.val + 1 = j.val) :
    (List.ofFn (f ∘ Equiv.swap i j)).take i.val = (List.ofFn f).take i.val := by
  apply List.ext_getElem (by simp)
  grind

theorem historyTuple_swap_drop (f : Fin n → A) (i j)
    (hij : i.val + 1 = j.val) :
    (List.ofFn (f ∘ Equiv.swap i j)).drop (j.val + 1) = (List.ofFn f).drop (j.val + 1) := by
  apply List.ext_getElem (by simp)
  grind

/-- The explicit word decomposition at two adjacent positions. -/
theorem historyTuple_adjacent_decomposition (f : Fin n → A) (i j)
    (hij : i.val + 1 = j.val) :
    List.ofFn f = (List.ofFn f).take i.val ++ f i :: f j :: (List.ofFn f).drop (j.val + 1) := by
  calc
    _ = (List.ofFn f).take i.val ++ (List.ofFn f).drop i.val := by simp
    _ = _ := by
      rw [List.drop_eq_getElem_cons (by simp), hij, List.drop_eq_getElem_cons (by simp)]
      simp
end

section
variable {J : Type*}

/-- The tuple exchange carries each piece's label with its occurrence. -/
theorem historyTupleSwapHeapIso_label (dependent hsymm)
     (labels : Fin n → J) (i j hij hind x) :
    wordHeapLabel (historyTupleSwapHeapIso labels dependent hsymm i j hij hind x) = wordHeapLabel x := by
  simp [wordHeapLabel, historyTupleSwapHeapIso, wordHeapOrderIsoPosition, historyTupleSwapPositions, historyTuplePositionEquiv]
  rfl

/-- Actual equivalent words carry the same labelled dependency heap. -/
theorem historyShapeRelation_heapIso (dependent : J → J → Prop)
    (hsymm : ∀ ⦃a b⦄, dependent a b → dependent b a)
     (h : Relation.EqvGen (IndependentHistoryExchange fun a b => ¬ dependent a b) u v) :
    ∃ e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent,
      ∀ x, wordHeapLabel (e x) = wordHeapLabel x := by
  induction h with
  | rel u v h => cases h with
                 | swap before after a b hind =>
                   let word := before ++ a :: b :: after
                   let i : Fin word.length := ⟨before.length, by grind⟩
                   have hi : word.get i = a := by
                     grind
                   have he : ∃ e : WordHeapPiece _ dependent ≃o
                       WordHeapPiece _ dependent,
                       ∀ x, wordHeapLabel (e x) = wordHeapLabel x :=
                     ⟨historyTupleSwapHeapIso word.get dependent hsymm i ⟨before.length + 1, by grind⟩ (by rfl) (by grind),
                       by simp [historyTupleSwapHeapIso_label]⟩
                   have historyWord_swap_tuple : let word := before ++ a :: b :: after
                   let i := ⟨before.length, by dsimp [word]; simp only [List.length_append, List.length_cons]; omega⟩
                   let j := ⟨before.length + 1, by dsimp [word]; simp only [List.length_append, List.length_cons]; omega⟩
                   List.ofFn (word.get ∘ Equiv.swap i j) = before ++ b :: a :: after := by
                     let word := before ++ a :: b :: after
                     let i : Fin word.length := ⟨before.length, by grind⟩
                     let j : Fin word.length := ⟨before.length + 1, by grind⟩
                     have hi : word.get i = a := by
                       rw [List.get_eq_getElem, List.getElem_append_right (by rfl)]
                       simp [i]
                     have hj : word.get j = b := by
                       rw [List.get_eq_getElem, List.getElem_append_right (by grind)]
                       simp [j]
                     have hc := historyTuple_adjacent_decomposition (word.get ∘ Equiv.swap i j) i j (by rfl)
                     rw [historyTuple_swap_take word.get i j (by rfl),
                       historyTuple_swap_drop word.get i j (by rfl)] at hc
                     simp only [Function.comp_def, Equiv.swap_apply_left, Equiv.swap_apply_right, hi, hj,
                       List.ofFn_get] at hc
                     have ht := by
                       change (before ++ a :: b :: after).take before.length = before
                       simp
                     have hd : word.drop (j.val + 1) = after := by
                       rw [List.drop_append]
                       have hb : before.drop (before.length + 1 + 1) = [] := by
                         rw [List.drop_eq_nil_iff]
                         omega
                       rw [hb, show before.length + 1 + 1 - before.length = 2 by omega]
                       rfl
                     rwa [ht, hd] at hc
                   rwa [List.ofFn_get word, historyWord_swap_tuple] at he
  | refl u => exact ⟨OrderIso.refl _, by simp⟩
  | symm u v h ih =>
    obtain ⟨e, he⟩ := ih
    use e.symm
    intro x
    have hh := he (e.symm x)
    simp_all
  | trans u v w h₁ h₂ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun x => (he₂ _).trans (he₁ x)⟩
end

section
/-- A measurable image of a pulled-back density is the corresponding density tilt. -/
theorem historyMap_withDensity [MeasurableSpace A] [MeasurableSpace B]
    (μ) (f : A → B) (hf : Measurable f) (p) (hp : Measurable p) :
    Measure.map f (μ.withDensity (p ∘ f)) = (Measure.map f μ).withDensity p := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hs.preimage hf), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hp hf]
  rfl

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Thus the actual positive prior path uses precisely dnu_t = Phi_t d tau_0. -/
theorem historyMarkedPrior_eq_withDensity (dependent : J → J → Prop) (Δ t)
     [MeasurableSpace E] (π) (a : E → ℝ) (ha : Measurable a) :
    historyMarkedPrior dependent Δ t π a =
      (historyMarkedReference dependent Δ π).withDensity
        fun h => ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a h) := by
  unfold historyMarkedPrior historyMarkedReference
  rw [withDensity_smul_measure, (by
    let p := fun h =>
      ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a h)
    have hm : ∀ g, Measure.map (fun marks => ⟨g, marks⟩)
        (historyMarkedFiberPrior dependent Δ t π a g) =
          (Measure.map (fun marks => (⟨g, marks⟩ : HistoryMarked dependent E))
            (Measure.pi fun _ => π)).withDensity p := by
      intro g
      exact historyMap_withDensity _ _ (historyMarked_measurable_mk dependent g) p (historyMarkedDensity_measurable dependent _ t a ha).ennreal_ofReal
    unfold historyMarkedPriorRaw historyMarkedReferenceRaw
    rw [withDensity_sum]
    apply congrArg Measure.sum
    funext g
    rw [withDensity_smul_measure]
    grind : historyMarkedPriorRaw dependent Δ t π a =
    (historyMarkedReferenceRaw dependent Δ π).withDensity
      fun h => ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a h))]
end

section
variable {J : Type*}

/-- Actual word occurrences and their mark coordinates. -/
def wordHeapPiecePositionEquiv (word) (dependent : J → J → Prop) :
    WordHeapPiece word dependent ≃ Fin word.length where
  toFun := WordHeapPiece.position
  invFun i := ⟨i⟩
  left_inv x := by rfl
  right_inv _ := rfl

/-- A true heap isomorphism induces a bijection of actual mark coordinates. -/
def historyHeapCoordinateEquiv {dependent : J → J → Prop}
    (e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent) :=
  (wordHeapPiecePositionEquiv u dependent).symm.trans
    (e.toEquiv.trans (wordHeapPiecePositionEquiv v dependent))

@[simp] theorem historyHeapCoordinateEquiv_position {dependent : J → J → Prop}
    (e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent) (x) :
    historyHeapCoordinateEquiv e x.position = (e x).position := by
  rfl

/-- This is the actual measurable coordinate insertion into another word representative. -/
def historyHeapMarkEquiv {dependent : J → J → Prop}
    (e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent) [MeasurableSpace E] :=
  MeasurableEquiv.piCongrLeft (fun _ => E) (historyHeapCoordinateEquiv e)

@[simp] theorem historyHeapMarkEquiv_position {dependent : J → J → Prop}
    (e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent) [MeasurableSpace E]
    (marks : Fin u.length → E) (x) :
    historyHeapMarkEquiv e marks (e x).position = marks x.position := by
  have hh := MeasurableEquiv.piCongrLeft_apply_apply (historyHeapCoordinateEquiv e)
    (β := fun _ => E) marks x.position
  grind [historyHeapMarkEquiv, historyHeapCoordinateEquiv_position]
end

section
variable {J : Type*}

/-- Shape equivalence can be prefixed by any word. -/
theorem historyShapeRelation_prefix (preword : List J)
     (h : Relation.EqvGen (IndependentHistoryExchange independent) u v) :
    Relation.EqvGen (IndependentHistoryExchange independent) (preword ++ u) (preword ++ v) := by
  induction preword with
  | nil => tauto
  | cons a preword ih => exact historyShapeRelation_cons a ih

/-- A piece can be moved to the last position precisely across independent following labels. -/
theorem historyShapeRelation_move_last (a) (after : List J)
    (hafter : ∀ b ∈ after, independent a b) :
    Relation.EqvGen (IndependentHistoryExchange independent) (a :: after) (after ++ [a]) := by
  induction after with
  | nil => exact .refl _
  | cons b after ih =>
    exact .trans _ _ _ (.rel _ _ (IndependentHistoryExchange.swap [] after a b (hafter b List.mem_cons_self)))
      (historyShapeRelation_cons b (ih (by tauto)))

/-- The concrete word obtained by deleting one specified actual occurrence. -/
def historyWordDeletePiece (word) (dependent : J → J → Prop)
    (x : WordHeapPiece word dependent) :=
  word.take x.position.val ++ word.drop (x.position.val + 1)

variable [Fintype J] [LinearOrder J]

omit [Fintype J] [LinearOrder J] in
/-- Deleting a true maximal piece is a genuine preimage of its labelled append map. -/
theorem wordHeap_maximal_delete_append (word : List J) (dependent : J → J → Prop)
    (x : WordHeapPiece word dependent) (hx : x ∈ historyMaximalPieces Finset.univ) :
    historyShapeAppend dependent (wordHeapLabel x) (Quotient.mk _ (historyWordDeletePiece word dependent x)) =
      (Quotient.mk _ word : HistoryShape (fun a b => ¬ dependent a b)) := Quotient.sound ((by
        have hprefix := historyShapeRelation_prefix (word.take x.position.val) (historyShapeRelation_move_last (independent := fun a b => ¬ dependent a b) _
          _ ((by
            intro b hb hdep
            obtain ⟨k, hk, hkb⟩ := List.mem_iff_getElem.1 hb
            have hybound : x.position.val + 1 + k < word.length := by
              grind
            let y : WordHeapPiece word dependent := ⟨⟨x.position.val + 1 + k, hybound⟩⟩
            have hylabel : wordHeapLabel y = b := by
              change word.get ⟨x.position.val + 1 + k, hybound⟩ = b
              grind
            have he := (mem_historyMaximalPieces.1 hx).2 y (Finset.mem_univ y) (wordHeapStep_le ⟨by grind,
              by grind⟩)
            grind : ∀ b ∈ word.drop (x.position.val + 1), ¬ dependent (wordHeapLabel x) b)))
        have hword : word = word.take x.position.val ++ wordHeapLabel x :: word.drop (x.position.val + 1) := by
          change word = word.take x.position.val ++ word.get x.position :: word.drop _
          simp
        grind [historyWordDeletePiece] : Relation.EqvGen (IndependentHistoryExchange fun a b => ¬ dependent a b)
        word (historyWordDeletePiece word dependent x ++ [wordHeapLabel x]))).symm

/-- The concrete last occurrence in a word with an appended label. -/
def wordHeapAppendedPiece (word dependent) (j : J) :
    WordHeapPiece (word ++ [j]) dependent := ⟨⟨word.length, by simp⟩⟩

omit [Fintype J] [LinearOrder J] in
@[simp] theorem wordHeapAppendedPiece_label (word : List J) (dependent : J → J → Prop) (j : J) :
    wordHeapLabel (wordHeapAppendedPiece word dependent j) = j := by
  simp [wordHeapLabel, wordHeapAppendedPiece]

omit [Fintype J] [LinearOrder J] in
theorem wordHeapAppendedPiece_maximal (word : List J) (dependent : J → J → Prop) (j : J) :
    wordHeapAppendedPiece word dependent j ∈ historyMaximalPieces Finset.univ := by
  apply mem_historyMaximalPieces.2
  use Finset.mem_univ _
  intro y hy hxy
  have hlo := wordHeap_reachable_position_le hxy
  have hhi := y.position.isLt
  simp at hhi
  apply WordHeapPiece.ext
  apply Fin.ext
  change word.length ≤ y.position.val at hlo
  change y.position.val = word.length
  omega

omit [Fintype J] [LinearOrder J] in
/-- The terminal-shape range is exactly the genuine maximal-piece label condition. -/
theorem historyShape_terminal_iff_maximal (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    g ∈ Set.range (historyShapeAppend dependent j) ↔
      ∃ x : WordHeapPiece g.out dependent,
        x ∈ historyMaximalPieces Finset.univ ∧ wordHeapLabel x = j := by
  constructor
  · rintro ⟨u, hu⟩
    have hmk : Quotient.mk _ (u.out ++ [j]) = g := by
      calc
        _ = _ := rfl
        _ = _ := congrArg _ (Quotient.out_eq u)
        _ = g := hu
    obtain ⟨e, he⟩ := historyShapeRelation_heapIso dependent hsymm (Quotient.exact (hmk.trans (Quotient.out_eq g).symm))
    have hx := wordHeapAppendedPiece_maximal u.out dependent j
    have hxmap : e (wordHeapAppendedPiece u.out dependent j) ∈ historyMaximalPieces (Finset.univ.map e.toEquiv.toEmbedding) := by
      rw [historyMaximalPieces_orderIso_map]
      exact Finset.mem_map.2 (by tauto)
    rw [Finset.map_univ_equiv e.toEquiv] at hxmap
    grind [wordHeapAppendedPiece_label]
  · rintro ⟨x, hx, hlabel⟩
    have hd := wordHeap_maximal_delete_append g.out dependent x hx
    rw [hlabel] at hd
    exact ⟨Quotient.mk _ _, hd.trans (Quotient.out_eq g)⟩
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

abbrev HistoryMaximalLabelShape (dependent) (j : J) :=
  {g : HistoryShape fun a b => ¬ dependent a b // ∃ x : WordHeapPiece g.out dependent,
    x ∈ historyMaximalPieces Finset.univ ∧ wordHeapLabel x = j}

/-- The actual append bijection onto shapes having a true maximal piece with that label. -/
def historyShapeTerminalEquiv (dependent)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) : HistoryShape (fun a b => ¬ dependent a b) ≃ HistoryMaximalLabelShape dependent j :=
  (Equiv.ofInjective _
    (historyShapeAppend_injective dependent hrefl hsymm j)).trans
      ((Equiv.refl _).subtypeEquiv fun g => historyShape_terminal_iff_maximal dependent hsymm j g)

omit [Fintype J] in
@[simp] theorem historyShapeTerminalEquiv_val (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    (historyShapeTerminalEquiv dependent hrefl hsymm j g).val = historyShapeAppend dependent j g := rfl
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

omit [Fintype J] [LinearOrder J] in
/-- The canonical appended word carries the same actual labelled dependency heap. -/
theorem historyCanonicalAppendHeapIso_exists (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    ∃ e : WordHeapPiece (g.out ++ [j]) dependent ≃o
        WordHeapPiece (historyShapeAppend dependent j g).out dependent,
      ∀ x, wordHeapLabel (e x) = wordHeapLabel x := by
  have hmk := congrArg (historyShapeAppend dependent j) (Quotient.out_eq g)
  exact historyShapeRelation_heapIso dependent hsymm (Quotient.exact (hmk.trans (Quotient.out_eq _).symm))

/-- Choose once an actual representative coordinate transport, not a law or score bound. -/
def historyCanonicalAppendHeapIso (dependent)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g) :
    WordHeapPiece (g.out ++ [j]) dependent ≃o
      WordHeapPiece (historyShapeAppend dependent j g).out dependent :=
  (historyCanonicalAppendHeapIso_exists dependent hsymm j g).choose

omit [Fintype J] [LinearOrder J] in
theorem historyCanonicalAppendHeapIso_label (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) (x : WordHeapPiece (g.out ++ [j]) dependent) :
    wordHeapLabel (historyCanonicalAppendHeapIso dependent hsymm j g x) = wordHeapLabel x :=
  (historyCanonicalAppendHeapIso_exists dependent hsymm j g).choose_spec x

/-- Insert one genuinely independent mark at the last finite coordinate. -/
def historyFiniteMarkAppendEquiv (n) [MeasurableSpace E] :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => E) (Fin.last n)).symm

theorem historyFiniteMarkAppendEquiv_preserving (n) [MeasurableSpace E]
    (π) [IsProbabilityMeasure π] :
    MeasurePreserving (historyFiniteMarkAppendEquiv n (E := E))
      (π.prod (Measure.pi fun _ => π)) (Measure.pi fun _ => π) :=
  (measurePreserving_piFinSuccAbove (fun _ => π) _).symm _

/-- The real position bijection from old coordinates plus a fresh last coordinate to the canonical append. -/
def historyCanonicalAppendCoordinates (dependent)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g) :
    Fin (historyShapeLength dependent g + 1) ≃ Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) :=
  (finCongr (by rw [historyShapeLength_out]; simp)).trans
    ((historyHeapCoordinateEquiv (historyCanonicalAppendHeapIso dependent hsymm j g)).trans
      (finCongr (historyShapeLength_out dependent _).symm))

/-- Actual independent insertion followed by the actual canonical heap-coordinate permutation. -/
def historyCanonicalMarkAppendEquiv (dependent)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g) [MeasurableSpace E] :
    E × (Fin (historyShapeLength dependent g) → E) ≃ᵐ
      (Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) → E) :=
  (historyFiniteMarkAppendEquiv _).trans
    (MeasurableEquiv.piCongrLeft (fun _ => E) (historyCanonicalAppendCoordinates dependent hsymm j g))

/-- The actual maximal piece corresponding to the freshly appended update. -/
def historyCanonicalAppendedPiece (dependent)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g) :
    WordHeapPiece (historyShapeAppend dependent j g).out dependent :=
  historyCanonicalAppendHeapIso dependent hsymm j g (wordHeapAppendedPiece g.out dependent j)

omit [Fintype J] [LinearOrder J] in
theorem historyCanonicalAppendedPiece_maximal (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    historyCanonicalAppendedPiece dependent hsymm j g ∈ historyMaximalPieces Finset.univ := by
  let e := historyCanonicalAppendHeapIso dependent hsymm j g
  have hx : e (wordHeapAppendedPiece g.out dependent j) ∈ historyMaximalPieces
      (Finset.univ.map e.toEquiv.toEmbedding) := by
    rw [historyMaximalPieces_orderIso_map]
    exact Finset.mem_map.2 ⟨_, wordHeapAppendedPiece_maximal g.out dependent j, rfl⟩
  rwa [Finset.map_univ_equiv e.toEquiv] at hx

omit [Fintype J] [LinearOrder J] in
@[simp] theorem historyCanonicalAppendedPiece_label (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    wordHeapLabel (historyCanonicalAppendedPiece dependent hsymm j g) = j :=
  (historyCanonicalAppendHeapIso_label dependent hsymm j g _).trans
    (wordHeapAppendedPiece_label g.out dependent j)

/-- The freshly added coordinate in the canonical marked-history fiber. -/
def historyCanonicalFreshCoordinate (dependent)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g) :
    Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) :=
  Fin.cast (historyShapeLength_out dependent _).symm
    (historyCanonicalAppendedPiece dependent hsymm j g).position

@[simp] theorem historyFiniteMarkAppendEquiv_last (n) [MeasurableSpace E]
    (fresh) (marks : Fin n → E) :
    historyFiniteMarkAppendEquiv n (fresh, marks) (Fin.last n) = fresh := congrArg Prod.fst
    ((MeasurableEquiv.piFinSuccAbove (fun _ => E) (Fin.last n)).apply_symm_apply (fresh, marks))

/-- The canonical maximal-piece mark is exactly the independent fresh mark, including after reordering. -/
@[simp] theorem historyCanonicalMarkAppendEquiv_fresh (dependent hsymm)
    (j : J) (g) [MeasurableSpace E]
    (fresh) (marks : Fin _ → E) :
    historyCanonicalMarkAppendEquiv dependent hsymm j g (fresh, marks)
      (historyCanonicalFreshCoordinate dependent hsymm j g) = fresh := by
  rw [← (by
    let hlen : historyShapeLength dependent g + 1 = (g.out ++ [j]).length := by
      rw [historyShapeLength_out]; simp
    have hl : finCongr hlen (Fin.last _) =
        (wordHeapAppendedPiece g.out dependent j).position := by
      apply Fin.ext
      exact historyShapeLength_out dependent g
    unfold historyCanonicalAppendCoordinates historyCanonicalFreshCoordinate historyCanonicalAppendedPiece
    simp_all : historyCanonicalAppendCoordinates dependent hsymm j g (Fin.last _) =
    historyCanonicalFreshCoordinate dependent hsymm j g)]
  have hh := MeasurableEquiv.piCongrLeft_apply_apply
    (historyCanonicalAppendCoordinates dependent hsymm j g)
    (β := fun _ => E) (historyFiniteMarkAppendEquiv _ (fresh, marks)) (Fin.last _)
  change MeasurableEquiv.piCongrLeft
    (fun _ => E)
    (historyCanonicalAppendCoordinates dependent hsymm j g)
    (historyFiniteMarkAppendEquiv _ _)
    _ = fresh
  simp_all
end

section
variable {J : Type*}

/-- Actual old positions embedded in the word with one appended occurrence. -/
def historyPrefixPosition (word) (j : J) : Fin word.length ↪ Fin (word ++ [j]).length where
  toFun x := ⟨x.val, by simp⟩
  inj' := by
    intro x y h
    grind

@[simp] theorem historyPrefixPosition_val (word) (j : J) (x) :
    (historyPrefixPosition word j x).val = x.val := rfl

/-- All existing labels retain their actual evaluation. -/
theorem historyPrefixPosition_get (word) (j : J) (x) :
    (word ++ [j]).get (historyPrefixPosition word j x) = word.get x := by
  simp

/-- A path whose endpoint is in the prefix cannot have passed through the appended occurrence. -/
theorem historyPrefixPosition_reachable_reflect (word dependent) (j : J)
    {p q } (hp hq)
    (h : Relation.ReflTransGen (historyPositionStep dependent (word ++ [j]).get) p q) :
    Relation.ReflTransGen (historyPositionStep dependent word.get) ⟨p.val, hp⟩ ⟨q.val, hq⟩ := by
  induction h with
  | refl => rfl
  | @tail r q hreach hstep ih =>
    have hlt : r.val < q.val := hstep.1
    have hr := hlt.trans hq
    apply (ih hr).tail
    use hstep.1
    have historyPrefixPosition_get_of_lt (x hx) : (word ++ [j]).get x = word.get ⟨x.val, hx⟩ := by grind
    simpa only [historyPrefixPosition_get_of_lt r hr, historyPrefixPosition_get_of_lt q hq] using hstep.2

/-- The actual prefix dependency heap is an order embedding in the appended heap. -/
def historyPrefixHeapEmbedding (word dependent) (j : J) :
    WordHeapPiece word dependent ↪o WordHeapPiece (word ++ [j]) dependent where
  toFun x := ⟨historyPrefixPosition word j x.position⟩
  inj' := by intro x y h; apply WordHeapPiece.ext; grind
  map_rel_iff' := by
    intro x y
    have wordHeap_le_iff_position_reachable (word) (x y : WordHeapPiece word dependent) : x ≤ y ↔ Relation.ReflTransGen (historyPositionStep dependent word.get) x.position y.position := by
      constructor
      · intro h
        induction h with
        | refl => rfl
        | tail hreach hstep ih => exact ih.tail hstep
      · intro h
        have hlift : ∀ {p q : Fin word.length},
            Relation.ReflTransGen (historyPositionStep dependent word.get) p q →
              Relation.ReflTransGen wordHeapStep (⟨p⟩ : WordHeapPiece word dependent) ⟨q⟩ := by
          intro p q hpq
          induction hpq with
          | refl => rfl
          | tail hreach hstep ih => tauto
        exact hlift h
    rw [wordHeap_le_iff_position_reachable, wordHeap_le_iff_position_reachable]
    exact ((by
      constructor
      · exact Relation.ReflTransGen.lift _
          (fun a b h => (by
            use h.1
            simpa using h.2)) x.position y.position
      · intro h
        have hh := historyPrefixPosition_reachable_reflect word dependent j x.position.isLt y.position.isLt h
        tauto : Relation.ReflTransGen (historyPositionStep dependent word.get) x.position y.position ↔
      Relation.ReflTransGen (historyPositionStep dependent (word ++ [j]).get)
        (historyPrefixPosition word j x.position) (historyPrefixPosition word j y.position))).symm

@[simp] theorem historyPrefixHeapEmbedding_label (word dependent)
    (j : J) (x) :
    wordHeapLabel (historyPrefixHeapEmbedding word dependent j x) = wordHeapLabel x :=
  historyPrefixPosition_get word j x.position

end

section
/-- The sum sigma-algebra makes sectionwise measurable maps measurable. -/
theorem historySigma_measurable_iff {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] (f : Sigma X → Y) :
    Measurable f ↔ ∀ i, Measurable fun x => f ⟨i, x⟩ := by
  constructor
  · intro hf i
    have hi : Measurable fun x => (⟨i, x⟩ : Sigma X) :=
      Measurable.of_le_map (iInf_le _ i)
    fun_prop
  · intro hf s hs
    rw [MeasurableSpace.measurableSet_iInf]
    measurability

/-- Standard Borel fibers let a product and a countable disjoint union interchange measurably. -/
def historySigmaProdMeasurableEquiv {I : Type*} [Countable I] (X : I → Type*) (Y)
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [MeasurableSpace Y] [StandardBorelSpace Y] : Sigma X × Y ≃ᵐ Sigma fun i => X i × Y := by
  let := fun i => upgradeStandardBorel (X i)
  let := upgradeStandardBorel Y
  let : BorelSpace (Sigma X) := historySigma_borelSpace
  let : BorelSpace (Sigma fun i => X i × Y) := historySigma_borelSpace
  exact Homeomorph.sigmaProdDistrib (Y := Y).toMeasurableEquiv

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Apply one independent marked local update and reorder into the genuine canonical append. -/
def historyMarkedAppend (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) [MeasurableSpace E] (h : HistoryMarked dependent E × E) :
    HistoryMarked dependent E :=
  ⟨historyShapeAppend dependent j h.1.1,
    historyCanonicalMarkAppendEquiv dependent hsymm j h.1.1 (h.2, h.1.2)⟩

/-- Both the old history and fresh mark vary measurably in the actual append operation. -/
theorem historyMarkedAppend_measurable (dependent : J → J → Prop)
    (hsymm j) [MeasurableSpace E] [StandardBorelSpace E] :
    Measurable (historyMarkedAppend dependent hsymm j (E := E)) := by
  let X := fun g => Fin (historyShapeLength dependent g) → E
  let f : Sigma (fun g => X g × E) → HistoryMarked dependent E := fun h =>
    ⟨historyShapeAppend dependent j h.1,
      historyCanonicalMarkAppendEquiv dependent hsymm j h.1 (h.2.2, h.2.1)⟩
  have hf : Measurable f := by
    rw [historySigma_measurable_iff]
    intro g
    exact (historyMarked_measurable_mk dependent _).comp
      ((historyCanonicalMarkAppendEquiv dependent hsymm j g).measurable.comp
        MeasurableEquiv.prodComm.measurable)
  exact hf.comp (historySigmaProdMeasurableEquiv X E).measurable
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

@[simp] theorem historyFiniteMarkAppendEquiv_old (n) [MeasurableSpace E]
    (fresh) (marks : Fin n → E) (x) :
    historyFiniteMarkAppendEquiv n (fresh, marks) x.castSucc = marks x := by
  have hh := congrArg (fun p => p.2 x)
    ((MeasurableEquiv.piFinSuccAbove (fun _ => E) (Fin.last n)).apply_symm_apply (fresh, marks))
  change historyFiniteMarkAppendEquiv n _ _ = marks x at hh
  simp_all

/-- The source deleted polynomial equals the original marked density, with no deletion-density premise. -/
theorem historyCanonicalAppend_density_delete (dependent hsymm)
    (j : J) (g) [MeasurableSpace E]
    (fresh marks)
    (a : E → ℝ) (ρ t) :
    historyScaledUpperDensity
      (historyMarkedPieceWeight dependent a
        ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv dependent hsymm j g (fresh, marks)⟩)
      ρ (Finset.univ.erase (historyCanonicalAppendedPiece dependent hsymm j g)) t =
      historyMarkedDensity dependent ρ t a ⟨g, marks⟩ := by
  classical
  let e := historyCanonicalAppendHeapIso dependent hsymm j g
  let w := historyMarkedPieceWeight dependent a
    ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv dependent hsymm j g (fresh, marks)⟩
  have historyScaledUpperDensity_orderIso_map (S) : historyScaledUpperDensity w ρ (S.map e.toEquiv.toEmbedding) t =
    historyScaledUpperDensity (w ∘ e) ρ S t := historyUpperDensity_orderIso_map e _ S t
  have ht := historyScaledUpperDensity_orderIso_map
    (Finset.univ.erase (wordHeapAppendedPiece g.out dependent j))
  rw [Finset.map_erase, Finset.map_univ_equiv] at ht
  have hw : (w ∘ e) ∘ historyPrefixHeapEmbedding g.out dependent j =
      historyMarkedPieceWeight dependent a ⟨g, marks⟩ := by
    funext x
    exact congrArg a ((by
      rw [← (by rfl : historyCanonicalAppendCoordinates dependent hsymm j g
        (Fin.cast (historyShapeLength_out dependent g).symm x.position).castSucc =
        Fin.cast (historyShapeLength_out dependent _).symm
          (historyCanonicalAppendHeapIso dependent hsymm j g
            (historyPrefixHeapEmbedding g.out dependent j x)).position)]
      have hh := MeasurableEquiv.piCongrLeft_apply_apply
        (historyCanonicalAppendCoordinates dependent hsymm j g)
        (β := fun _ => E) (historyFiniteMarkAppendEquiv _ (fresh, marks))
        (Fin.cast (historyShapeLength_out dependent g).symm x.position).castSucc
      change MeasurableEquiv.piCongrLeft
        (fun _ => E)
        (historyCanonicalAppendCoordinates dependent hsymm j g)
        (historyFiniteMarkAppendEquiv _ _)
        _ = _
      simp_all))
  have historyPrefixHeap_density_delete (word) (weight) : historyScaledUpperDensity weight ρ (Finset.univ.erase (wordHeapAppendedPiece word dependent j)) t =
    historyScaledUpperDensity (weight ∘ historyPrefixHeapEmbedding word dependent j) ρ Finset.univ t := by
    rw [← (by
      classical
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
        apply Finset.mem_erase.2
        refine ⟨?_, Finset.mem_univ _⟩
        intro he
        have hv := congrArg (fun z => z.position.val) he
        change x.position.val = word.length at hv
        omega
      · intro hy
        have hbound : y.position.val < word.length := by
          have hlt := y.position.isLt
          simp at hlt
          have hval : y.position.val ≠ word.length := by
            intro hv
            apply (Finset.mem_erase.1 hy).1
            apply WordHeapPiece.ext
            exact Fin.ext hv
          omega
        refine Finset.mem_map.2 ⟨⟨⟨y.position.val, hbound⟩⟩, Finset.mem_univ _, ?_⟩
        rfl : Finset.univ.map (historyPrefixHeapEmbedding word dependent j).toEmbedding =
      Finset.univ.erase (wordHeapAppendedPiece word dependent j))]
    exact historyUpperDensity_orderEmbedding_map (historyPrefixHeapEmbedding word dependent j) _ Finset.univ t
  rwa [historyPrefixHeap_density_delete, hw] at ht
end

def finiteAffineHistory {J E : Type*} (slope offset : J → E → ℝ)
    (n) (labels : Fin n → J) (marks : Fin n → E) :=
  (List.ofFn fun i => i).foldl
    (fun value i => slope (labels i) (marks i) * value + offset (labels i) (marks i)) 1

theorem finiteAffineHistory_succ (slope offset n) (labels : Fin _ → J) (marks : Fin _ → E) :
    finiteAffineHistory slope offset _ labels marks =
      slope (labels (Fin.last n)) (marks (Fin.last n)) *
        finiteAffineHistory slope offset n (fun i => labels i.castSucc) (fun i => marks i.castSucc) +
      offset (labels (Fin.last n)) (marks (Fin.last n)) := by
  unfold finiteAffineHistory
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hh : List.ofFn (fun i => i.castSucc) =
      (List.ofFn fun i : Fin n => i).map Fin.castSucc := by rw [List.map_ofFn]; rfl
  rw [hh, List.foldl_map]

theorem finiteAffineHistory_integrable {J E } [MeasurableSpace E]
    (π) [IsProbabilityMeasure π] (slope offset : J → E → ℝ)
    (hs : ∀ j, Integrable (slope j) π) (ho : ∀ j, Integrable (offset j) π)
    (n labels) :
    Integrable (finiteAffineHistory slope offset n labels) (Measure.pi fun _ => π) := by
  induction n with
  | zero => fun_prop
  | succ n ih =>
    let j := labels (Fin.last n)
    let f := finiteAffineHistory slope offset n fun i => labels i.castSucc
    apply ((historyFiniteMarkAppendEquiv_preserving n π).integrable_comp_emb
      (historyFiniteMarkAppendEquiv n).measurableEmbedding).mp
    convert ((hs j).mul_prod (ih _)).add ((ho j).comp_fst _) using 1
    funext ⟨fresh, marks⟩
    simp [finiteAffineHistory_succ]
    rfl

theorem finiteAffineHistory_integral_one {J E } [MeasurableSpace E]
    (π) [IsProbabilityMeasure π] (slope offset : J → E → ℝ)
    (hs : ∀ j, Integrable (slope j) π) (ho : ∀ j, Integrable (offset j) π)
    (hmean : ∀ j, ∫ e, slope j e ∂π + ∫ e, offset j e ∂π = 1)
    (n labels) :
    ∫ marks, finiteAffineHistory slope offset n labels marks
      ∂Measure.pi (fun _ : Fin n => π) = 1 := by
  induction n with
  | zero => simp [finiteAffineHistory]
  | succ n ih =>
    let j := labels (Fin.last n)
    rw [← (historyFiniteMarkAppendEquiv_preserving n π).integral_comp
      (historyFiniteMarkAppendEquiv n).measurableEmbedding]
    have he : (fun p =>
        finiteAffineHistory slope offset _ labels (historyFiniteMarkAppendEquiv n p)) =
        fun p => slope j p.1 * (finiteAffineHistory slope offset n fun i => labels i.castSucc) p.2 + offset j p.1 := by
      funext ⟨fresh, marks⟩
      simp [finiteAffineHistory_succ]
      rfl
    rw [he, integral_add ((hs j).mul_prod (finiteAffineHistory_integrable π slope offset hs ho n _))
      ((ho j).comp_fst _), integral_prod_mul, integral_fun_fst]
    simp_all

section
attribute [local instance] Classical.propDecidable
section
open Function
section Recursion
variable {J X E C I : Type*} [DecidableEq J]

/-- A full density/coefficient history, allowing the affine density slope
to depend on the entire genuine mark (including its representation mark). -/
def affineRawHistory (patch : J → Set X) (slope intercept : J → E → X → ℝ)
    (response : J → E → C → C) (labels : I → J) (indices : List I)
    (marks : I → E) (initial : (X → ℝ) × (J → C)) : (X → ℝ) × (J → C) :=
  indices.foldl (fun state i => rawPatchUpdate (labels i) (patch (labels i))
    (slope (labels i) (marks i)) (intercept (labels i) (marks i))
    (response (labels i) (marks i)) state) initial

theorem affineRawHistory_density_eq_outside_label
    (patch slope intercept response labels indices)
    (marks marks' : I → E) (j) (hm : ∀ i, labels i ≠ j → marks i = marks' i)
    (initial initial' : (X → ℝ) × (J → C)) (x) (hx : x ∉ patch j)
    (hi : initial.1 x = initial'.1 x) :
    (affineRawHistory patch slope intercept response labels indices marks initial).1 x =
      (affineRawHistory patch slope intercept response labels indices marks' initial').1 x := by
  induction indices generalizing initial initial' with
  | nil => exact hi
  | cons i indices ih =>
    apply ih
    by_cases hlabel : labels i = j
    · simp [rawPatchUpdate, affinePatchUpdate, hlabel, ite_eq_right hx]
      linarith
    · change (if x ∈ patch _ then
        slope _ _ x * initial.1 x + intercept _ _ x
        else initial.1 x) = if x ∈ patch _ then
        slope _ _ x * initial'.1 x + intercept _ _ x
        else initial'.1 x
      grind

theorem affineRawHistory_density_interval (patch slope intercept response labels indices) (marks : I → E)
    (a b)
    (hlegal : ∀ j e x v, v ∈ Icc a b → slope j e x * v + intercept j e x ∈ Icc a b)
    (initial : (X → ℝ) × (J → C)) (hi : ∀ x, initial.1 x ∈ Icc a b) :
    ∀ x, (affineRawHistory patch slope intercept response labels indices marks initial).1 x ∈ Icc a b := by
  induction indices generalizing initial with
  | nil => tauto
  | cons i indices ih =>
    apply ih
    intro x
    change (if x ∈ patch _ then slope _ _ x * initial.1 x +
      intercept _ _ x else initial.1 x) ∈ Icc a b
    grind

theorem affineRawHistory_density_measurable [MeasurableSpace X]
    (patch) (hpatch : ∀ j, MeasurableSet (patch j))
    (slope intercept)
    (hSlope : ∀ j e, Measurable (slope j e)) (hIntercept : ∀ j e, Measurable (intercept j e))
    (response labels indices) (marks : I → E)
    (initial : (X → ℝ) × (J → C)) (hi : Measurable initial.1) :
    Measurable (affineRawHistory patch slope intercept response labels indices marks initial).1 := by
  induction indices generalizing initial with
  | nil => fun_prop
  | cons i indices ih =>
    apply ih
    exact Measurable.ite (hpatch _) (by fun_prop) hi

end Recursion

def highAffineMarkedMass (d k) [NeZero k]
    [LinearOrder (HighWindowLabels d k)] (dependent : HighWindowLabels d k → HighWindowLabels d k → Prop)
    (slope intercept : HighWindowLabels d k → E → Covariate d → ℝ)
    (response : HighWindowLabels d k → E → C → C)
    (initial h) :=
  ∫ x, (historyMarkedRawState dependent
    (fun j e state => rawPatchUpdate j (highTorusPatch d k j) (slope j e) (intercept j e)
      (response j e) state) initial h).1 x ∂cubeVolume d

/-- The actual canonical marked history mass has bounded differences when
an entire label block of independent marks is replaced. -/
theorem highAffineMarkedMass_block_oscillation
    (d k) [NeZero k] [LinearOrder (HighWindowLabels d k)] (hk : 2 ≤ k)
    (dependent slope intercept)
    (hSlope : ∀ j e, Measurable (slope j e)) (hIntercept : ∀ j e, Measurable (intercept j e))
    (response : HighWindowLabels d k → E → C → C)
    (a b) (hab : a ≤ b)
    (hlegal : ∀ l e x v, v ∈ Icc a b → slope l e x * v + intercept l e x ∈ Icc a b)
    (initial)
    (him : Measurable initial.1) (hi : ∀ x, initial.1 x ∈ Icc a b)
    (g marks marks' j)
    (hm : ∀ i, historyShapeCanonicalLabels dependent g i ≠ j → marks i = marks' i) :
    |highAffineMarkedMass d k dependent slope intercept response initial ⟨g, marks⟩ -
      highAffineMarkedMass d k dependent slope intercept response initial ⟨g, marks'⟩| ≤
        (2 / k)^d * (b-a) := by
  let _ := cubeVolume_isProbability d
  have integral_mass_difference_le_patch (P) (hP : MeasurableSet P) (p p') (hpm : Measurable p) (hp'm : Measurable p') (hp : ∀ x, p x ∈ Icc a b) (hp' : ∀ x, p' x ∈ Icc a b) (hsupport : ∀ x, x ∉ P → p x = p' x) : |∫ x, p x ∂(cubeVolume d) - ∫ x, p' x ∂(cubeVolume d)| ≤ (cubeVolume d).real P * (b - a) := by
    let K := max |a| |b|
    have hbound (q : (Covariate d) → ℝ) (hq : ∀ x, q x ∈ Icc a b) x : ‖q x‖ ≤ K := by
      rw [Real.norm_eq_abs]
      grind
    have hi : Integrable p (cubeVolume d) := (integrable_const K).mono' hpm.aestronglyMeasurable
      (by simp_all)
    have hi' : Integrable p' (cubeVolume d) := (integrable_const K).mono' hp'm.aestronglyMeasurable
      (by simp_all)
    have hdiff x : |p x - p' x| ≤ P.indicator (fun _ => b-a) x := by
      by_cases hx : x ∈ P
      · rw [Set.indicator_of_mem hx]
        grind
      simp_all
    rw [← integral_sub hi hi']
    calc
      _ ≤ _ := norm_integral_le_integral_norm fun x => p x-p' x
      _ ≤ _ :=
        integral_mono (by fun_prop) (by fun_prop) hdiff
      _ = _ := by simp_all
  apply (integral_mass_difference_le_patch _
    (highTorusPatch_measurableSet d k j) _ _
    (affineRawHistory_density_measurable _ (highTorusPatch_measurableSet d k)
      slope intercept hSlope hIntercept response (historyShapeCanonicalLabels dependent g) (List.ofFn fun i => i) marks initial him)
    (affineRawHistory_density_measurable _ (highTorusPatch_measurableSet d k)
      slope intercept hSlope hIntercept response (historyShapeCanonicalLabels dependent g) (List.ofFn fun i => i) marks' initial him)
    (by grind [affineRawHistory_density_interval])
    (by grind [affineRawHistory_density_interval])
    fun x hx => affineRawHistory_density_eq_outside_label _ slope intercept response
      (historyShapeCanonicalLabels dependent g) (List.ofFn fun i => i) marks marks' j hm initial initial x hx rfl).trans
  exact mul_le_mul_of_nonneg_right ((by
    simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / (k : ℝ))] using ENNReal.toReal_mono (by finiteness)
      (highTorusPatch_volume_le d k hk j))) (sub_nonneg.mpr hab)
end

section
open Function
theorem affinePatchFold_density_eq {J X E V I : Type*} [DecidableEq J]
    (patch : J → Set X) (slope offset : J → E → X → ℝ)
    (response : J → E → V → V) (labels : I → J) (marks : I → E)
    (indices : List I) (initial x) :
    (indices.foldl (fun θ i => rawPatchUpdate (labels i) (patch (labels i))
      (slope (labels i) (marks i)) (offset (labels i) (marks i))
      (response (labels i) (marks i)) θ) initial).1 x =
      indices.foldl (fun v i =>
        (if x ∈ patch (labels i) then slope (labels i) (marks i) x else 1) * v +
        if x ∈ patch (labels i) then offset (labels i) (marks i) x else 0) (initial.1 x) := by
  induction indices generalizing initial with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hx : x ∈ patch (labels i) <;>
      simp [rawPatchUpdate, affinePatchUpdate, hx]

theorem affinePatchFold_density_joint_measurable {J X E V : Type*} [DecidableEq J]
    [MeasurableSpace X] [MeasurableSpace E]
    (patch : J → Set X) (hpatch : ∀ j, MeasurableSet (patch j))
    (slope offset : J → E → X → ℝ)
    (hs : ∀ j, Measurable fun ex : E × X => slope j ex.1 ex.2)
    (ho : ∀ j, Measurable fun ex : E × X => offset j ex.1 ex.2)
    (response : J → E → V → V) (n) (labels : Fin n → J) (indices : List _)
    (initial : (Fin n → E) → (X → ℝ) × (J → V))
    (hi : Measurable fun mx : (Fin n → E) × X => (initial mx.1).1 mx.2) :
    Measurable fun mx : (Fin n → E) × X =>
      (indices.foldl (fun θ i => rawPatchUpdate (labels i) (patch (labels i))
        (slope (labels i) (mx.1 i)) (offset (labels i) (mx.1 i))
        (response (labels i) (mx.1 i)) θ) (initial mx.1)).1 mx.2 := by
  induction indices generalizing initial with
  | nil => fun_prop
  | cons i indices ih =>
    apply ih fun marks => rawPatchUpdate _ _
      (slope _ (marks i)) (offset _ (marks i))
      (response _ (marks i)) _
    exact Measurable.ite ((hpatch _).preimage measurable_snd)
      (by fun_prop) hi

section Packet
variable {Z : Type*} [MeasurableSpace Z] (d k F m r D q : ℕ)

end Packet
end

end

section Canonical
variable {Z : Type*} [MeasurableSpace Z] (d k F m r D q : ℕ) [NeZero k]
  [LinearOrder (HighWindowLabels d k)]
  (dependent : HighWindowLabels d k → HighWindowLabels d k → Prop)

variable (σ : Measure Z) [IsFiniteMeasure σ] (a b C δ : ℝ)
  (A : Z → HighFrameIndex d F → HighFrameIndex d F → ℝ)
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j)) (hcost : Integrable (separatedMatrixCost A) σ)
  (hpos : 0 < highPacketMarkMass σ a b m r D q C A)
  (ha : 0 < a) (hab : a < b) (hr : 1 ≤ r) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
  (radius width : ℝ) (hR : 0 < radius) (ha1 : a + radius ≤ 1) (hb1 : 1 + radius ≤ b)
  (hW : b - a ≤ width) (hδW : δ * width ≤ radius / 2)
  (B : HighWindowLabels d k → Z → Covariate d → Fin r → ℝ)
  (hmB : ∀ j l, Measurable (fun zx : Z × Covariate d => B j zx.1 zx.2 l))
  (hB : ∀ j ζ x l, |B j ζ x l| ≤ 1)
  (initial : HighRawState d k F) (hinit : ∀ x, initial.1 x = 1)

include hA hcost hpos ha hab hr hδ0 hδ1 hR ha1 hb1 hW hδW hB hinit

end Canonical

section
attribute [local instance] Classical.propDecidable
section
open Function
structure HighUnionRowData (d k F : ℕ) (I : Type*) (E : I → Type*)
    [∀ i, MeasurableSpace (E i)] where
  rowLaw : (i : I) → Measure (E i)
  rowMass : I → ℝ
  rowActivation : (i : I) → E i → ℝ
  rowIntercept : (i : I) → E i → ℝ
  rowSlope : HighWindowLabels d k → (i : I) → E i → Covariate d → ℝ
  rowVector : (i : I) → E i → HighFrameIndex d F → ℝ
  rowTime : (i : I) → E i → ℝ

abbrev HighUnionMark {I : Type*} (E : I → Type*) := Sigma E ⊕ Unit

theorem highUnionMark_standardBorel {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] :
    StandardBorelSpace (HighUnionMark E) := by
  letI : StandardBorelSpace (Sigma E) := by
    letI := fun j => upgradeStandardBorel (E j)
    letI : BorelSpace (Sigma E) := historySigma_borelSpace
    infer_instance
  letI := upgradeStandardBorel (Sigma E)
  letI : BorelSpace (Sigma E ⊕ Unit) := by
    constructor
    apply le_antisymm
    · intro s hs
      have hsec := measurableSet_sum_iff.mp hs
      let := borel ((Sigma E) ⊕ Unit)
      let : BorelSpace ((Sigma E) ⊕ Unit) := ⟨rfl⟩
      have he : s = Sum.inl '' Sum.inl ⁻¹' s ∪ Sum.inr '' Sum.inr ⁻¹' s := by
        grind
      exact he ▸ (Topology.IsClosedEmbedding.inl.measurableEmbedding.measurableSet_image' hsec.1).union (Topology.IsClosedEmbedding.inr.measurableEmbedding.measurableSet_image' hsec.2)
    · apply MeasurableSpace.generateFrom_le
      intro s hs
      exact measurableSet_sum_iff.mpr ⟨(hs.preimage continuous_inl).measurableSet,
        (hs.preimage continuous_inr).measurableSet⟩
  infer_instance

section Reset
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] (R : HighUnionRowData d k F I E)

def highUnionLaw (δ : ℝ) : Measure (HighUnionMark E) :=
  highCenteredRowUnionLaw R.rowLaw R.rowMass δ

def highUnionActivation (δ : ℝ) : HighUnionMark E → ℝ :=
  highCenteredRowUnionActivation R.rowMass R.rowActivation δ

def highUnionIntercept (δ : ℝ) : HighUnionMark E → ℝ :=
  highCenteredRowUnionIntercept R.rowLaw R.rowMass R.rowIntercept δ

def highUnionSlope (j) (e : HighUnionMark E) (x) :=
  highCenteredRowUnionSlope (fun i e => R.rowSlope j i e x) e

def highUnionResponseVector : HighUnionMark E → HighFrameIndex d F → ℝ :=
  Sum.elim (fun e => R.rowVector e.1 e.2) fun _ => 0

def highUnionResponseTime : HighUnionMark E → ℝ :=
  Sum.elim (fun e => R.rowTime e.1 e.2) fun _ => 0

def highUnionResponseReset (e c) :=
  coefficientReset c (highUnionResponseVector R e) (highUnionResponseTime R e)

def highUnionRawUpdate (δ : ℝ) (j : HighWindowLabels d k) (e : HighUnionMark E)
    (θ : HighRawState d k F) : HighRawState d k F :=
  rawPatchUpdate j (highTorusPatch d k j) (highUnionSlope R j e)
    (fun _ => highUnionIntercept R δ e) (highUnionResponseReset R e) θ

theorem highUnionLaw_probability [∀ i, IsProbabilityMeasure (R.rowLaw i)]
    (hMass : ∀ i, 0 ≤ R.rowMass i) (hTotal : 0 < highRowTotalMass R.rowMass)
    (δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : IsProbabilityMeasure (highUnionLaw R δ) :=
  highCenteredRowUnionLaw_probability R.rowLaw R.rowMass hMass hTotal δ hδ0 hδ1

theorem highUnionActivation_measurable (hAct : ∀ i, Measurable (R.rowActivation i)) (δ) :
    Measurable (highUnionActivation R δ) :=
  balancedActivation_measurable _ (highRowUnionActivation_measurable R.rowMass R.rowActivation hAct) δ

theorem highUnionActivation_centered (hMass : ∀ i, 0 ≤ R.rowMass i)
    (hAct : ∀ i, Measurable (R.rowActivation i))
    (hiAct : ∀ i, Integrable (R.rowActivation i) (R.rowLaw i))
    (hcAct : ∀ i, ∫ e, R.rowActivation i e ∂(R.rowLaw i) = 0)
    (δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ e, highUnionActivation R δ e ∂highUnionLaw R δ = 0 :=
  highCenteredRowUnionActivation_centered R.rowLaw R.rowMass hMass R.rowActivation
    hAct hiAct hcAct δ hδ hδ1

theorem highUnionIntercept_measurable (hOffset : ∀ i, Measurable (R.rowIntercept i)) (δ) :
    Measurable (highUnionIntercept R δ) :=
  balancedIntercept_measurable _ (rowSigmaFunction_measurable R.rowIntercept hOffset) δ _

theorem highUnionSlope_joint_measurable [∀ i, StandardBorelSpace (E i)]
    (hSlope : ∀ j i, Measurable fun ex : E i × Covariate d => R.rowSlope j i ex.1 ex.2)
    (j) :
    Measurable fun ex : HighUnionMark E × Covariate d => highUnionSlope R j ex.1 ex.2 := by
  let G : Sigma (fun i => E i × Covariate d) → ℝ := fun ex =>
    R.rowSlope j ex.1 ex.2.1 ex.2.2
  have hSigma :=
    ((historySigma_measurable_iff G).mpr (hSlope j)).comp (historySigmaProdMeasurableEquiv E _).measurable
  convert (hSigma.sumElim (measurable_const (a := 0))).comp
    (MeasurableEquiv.sumProdDistrib _ Unit _).measurable using 1
  funext ⟨e,x⟩
  cases e <;> rfl

theorem highUnionResponseVector_measurable
    (hVector : ∀ i γ, Measurable fun e => R.rowVector i e γ) (γ) :
    Measurable fun e => highUnionResponseVector R e γ :=
  (rowSigmaFunction_measurable (fun i e => R.rowVector i e γ) (by fun_prop)).sumElim
    measurable_const

theorem highUnionResponseTime_measurable (hTime : ∀ i, Measurable (R.rowTime i)) :
    Measurable (highUnionResponseTime R) :=
  (rowSigmaFunction_measurable R.rowTime hTime).sumElim measurable_const

theorem highUnionRawUpdate_measurable [∀ i, StandardBorelSpace (E i)]
    (hSlope : ∀ j i, Measurable fun ex : E i × Covariate d => R.rowSlope j i ex.1 ex.2)
    (hOffset : ∀ i, Measurable (R.rowIntercept i))
    (hVector : ∀ i γ, Measurable fun e => R.rowVector i e γ)
    (hTime : ∀ i, Measurable (R.rowTime i)) (δ j) :
    Measurable fun eθ : HighUnionMark E × HighRawState d k F =>
      highUnionRawUpdate R δ j eθ.1 eθ.2 := by
  have hs x : Measurable fun e => highUnionSlope R j e x :=
    (highUnionSlope_joint_measurable R hSlope j).comp (measurable_id.prodMk measurable_const)
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro x
    by_cases hx : x ∈ highTorusPatch d k j
    · simp [affinePatchUpdate, if_pos hx]
      exact ((hs x).comp measurable_fst).mul
        (by fun_prop) |>.add
        ((highUnionIntercept_measurable R hOffset δ).comp measurable_fst)
    · simp [affinePatchUpdate, if_neg hx]
      fun_prop
  · apply measurable_pi_lambda
    intro l
    apply measurable_pi_lambda
    intro γ
    by_cases hl : l = j
    · subst l
      simp [responseCoordinateUpdate]
      exact ((measurable_const.sub ((highUnionResponseTime_measurable R hTime).comp
          measurable_fst)).mul (by fun_prop)).add
        (((highUnionResponseTime_measurable R hTime).comp measurable_fst).mul
          ((highUnionResponseVector_measurable R hVector γ).comp measurable_fst))
    · simp [responseCoordinateUpdate, Function.update_of_ne hl]
      fun_prop

theorem highUnionResponseReset_ball (Cfr) (hCfr : 0 < Cfr)
    (hVector : ∀ i e, ∑ γ, |R.rowVector i e γ| ≤ Cfr⁻¹)
    (hTime : ∀ i e, R.rowTime i e ∈ Icc 0 1)
    (e c)
    (hc : ∑ γ, |c γ| ≤ Cfr⁻¹) :
    ∑ γ, |highUnionResponseReset R e c γ| ≤ Cfr⁻¹ := coefficientReset_mem_ball Cfr c _ _ (by
    cases e with
    | inl e => tauto
    | inr e => simp [highUnionResponseTime]) hc (by
    cases e with
    | inl e => exact hVector e.1 e.2
    | inr e => simp [highUnionResponseVector, hCfr.le])

end Reset
end

end

def HigherBandCarrier (d r : ℕ) : Bool → Type
  | false => CardinalSeparatedMark d r
  | true => CardinalBandMark d r

instance higherBandCarrier_measurable (d r : ℕ) (fine : Bool) :
    MeasurableSpace (HigherBandCarrier d r fine) := by
  cases fine <;> unfold HigherBandCarrier <;> infer_instance

instance higherBandCarrier_standardBorel (d r : ℕ) (fine : Bool) :
    StandardBorelSpace (HigherBandCarrier d r fine) := by
  cases fine
  · exact cardinal_separated_mark_standardBorel d r
  · have cardinal_band_mark_standardBorel : StandardBorelSpace (CardinalBandMark d r) := by
      letI := cardinal_separated_mark_standardBorel d r
      infer_instance
    exact cardinal_band_mark_standardBorel

def higherBandCarrierMeasure (d r) (L T : ℝ) :
    (fine : Bool) → Measure (HigherBandCarrier d r fine)
  | false => cardinalSeparatedMeasure d r T
  | true => cardinalBandMeasure d r L T

def higherBandCarrierAmplitude (d r D) (lam : ℝ) :
    (fine : Bool) → HigherBandCarrier d r fine → HighFrameIndex d D → HighFrameIndex d D → ℝ
  | false => cardinalSeparatedAmplitude lam
  | true => cardinalBandAmplitude lam

def higherBandCarrierFactor (d r) (lam : ℝ) :
    (fine : Bool) → HigherBandCarrier d r fine → Fin r → Covariate d → ℝ
  | false => cardinalSeparatedFactor lam
  | true => cardinalBandFactor lam

theorem higherBandCarrierMeasure_finite (d r L T) (hT : 1 ≤ T) (fine) :
    IsFiniteMeasure (higherBandCarrierMeasure d r L T fine) := by
  cases fine
  · exact cardinal_separated_measure_finite d r hT
  · have cardinal_band_measure_finite : IsFiniteMeasure (cardinalBandMeasure d r L T) := by
      letI := cardinal_separated_measure_finite d r hT
      letI := cardinal_separated_measure_finite d r (le_max_left 1 L)
      unfold cardinalBandMeasure
      infer_instance
    exact cardinal_band_measure_finite

theorem higherBandCarrierAmplitude_measurable (d r D lam fine i j) : Measurable fun ζ => higherBandCarrierAmplitude d r D lam fine ζ i j := by
  cases fine
  · exact cardinal_separated_amplitude_measurable lam i j
  · exact cardinal_band_amplitude_measurable lam i j

theorem higherBandCarrierAmplitude_cost_integrable (d r D lam L T) (hT : 1 ≤ T)
    (fine) : Integrable (separatedMatrixCost (higherBandCarrierAmplitude d r D lam fine))
      (higherBandCarrierMeasure d r L T fine) := by
  cases fine
  · exact cardinal_separated_cost_integrable lam hT
  · exact cardinal_band_cost_integrable lam L hT

theorem higherBandCarrierFactor_joint_measurable (d r lam fine l) :
    Measurable fun ζx : HigherBandCarrier d r fine × Covariate d =>
      higherBandCarrierFactor d r lam fine ζx.1 l ζx.2 := by
  cases fine
  · exact (measurable_uncurry_of_continuous_of_measurable
      (u := fun x (z : CardinalSeparatedMark d r) => cardinalSeparatedFactor lam z l x)
      (fun z => cardinal_separated_factor_continuous lam z l)
      fun x => cardinal_separated_factor_measurable lam l x).comp measurable_swap
  · exact (measurable_uncurry_of_continuous_of_measurable
      (u := fun x (z : CardinalBandMark d r) => cardinalBandFactor lam z l x)
      (fun z => (cardinal_separated_factor_continuous lam z.2 l))
      fun x => ((cardinal_separated_factor_measurable lam l x).comp measurable_snd)).comp measurable_swap

theorem higherBandCarrierFactor_bound (d r lam fine ζ l x) (hx : ∀ i, |x i| ≤ 2) :
    |higherBandCarrierFactor d r lam fine ζ l x| ≤ 1 := by
  cases fine
  · exact cardinal_separated_factor_abs_le_one lam ζ l x hx
  · exact cardinal_separated_factor_abs_le_one lam ζ.2 l x hx

abbrev HigherBandRowMark (d r m D q fine) :=
  HigherBandCarrier d r fine × HighPacketMarkIndex (HighFrameIndex d D) m r D q

def higherBandSignedRow (d r m D q) (a b C lam L T : ℝ) (fine) :
    SignedMeasure (HigherBandRowMark d r m D q fine) :=
  highPacketSignedMeasure (higherBandCarrierMeasure d r L T fine) a b m r D q C
    (higherBandCarrierAmplitude d r D lam fine)

def higherBandRowMass (d r m D q a b C lam L T fine) :=
  highPacketMarkMass (higherBandCarrierMeasure d r L T fine) a b m r D q C
    (higherBandCarrierAmplitude d r D lam fine)

def higherBandRowLaw (d r m D q) (a b C lam L T : ℝ) (fine) :
    Measure (HigherBandRowMark d r m D q fine) :=
  highPacketAbsoluteLaw (higherBandCarrierMeasure d r L T fine) a b m r D q C
    (higherBandCarrierAmplitude d r D lam fine)

def higherBandRowActivation (d r m D q) (a b C lam L T : ℝ) (fine) :
    HigherBandRowMark d r m D q fine → ℝ :=
  highPacketActivation (higherBandCarrierMeasure d r L T fine) a b m r D q C
    (higherBandCarrierAmplitude d r D lam fine)

def higherBandRowData (d k r m D q) (a b C lam L T : ℝ) (fine) :
    HighUnionRowData d k D Unit fun _ => HigherBandRowMark d r m D q fine where
  rowLaw := fun _ => higherBandRowLaw d r m D q a b C lam L T fine
  rowMass := fun _ => higherBandRowMass d r m D q a b C lam L T fine
  rowActivation := fun _ => higherBandRowActivation d r m D q a b C lam L T fine
  rowIntercept := fun _ => highPacketIntercept a b m r D q
  rowSlope := fun j _ e x => highPacketSlope a b m r D q
    (fun ζ l => higherBandCarrierFactor d r lam fine ζ l (highLocalCoordinates d k j x)) e
  rowVector := fun _ e => (highResponseMarkAtom C q e.2.2).2
  rowTime := fun _ e => (highResponseMarkAtom 0 q e.2.2).1

theorem higherBandRowMass_eq_variation (d r m D q a b C lam L T)
    (hT : 1 ≤ T) (fine) : higherBandRowMass d r m D q a b C lam L T fine =
      ((higherBandSignedRow d r m D q a b C lam L T fine).variation univ).toReal := by
  letI := higherBandCarrierMeasure_finite d r L T hT fine
  exact highPacketMarkMass_eq_variation _ a b m r D q C _
    (higherBandCarrierAmplitude_measurable d r D lam fine)
    (by grind [higherBandCarrierAmplitude_cost_integrable])

theorem higherBandRowMass_nonneg (d r m D q a b C lam L T fine) :
    0 ≤ higherBandRowMass d r m D q a b C lam L T fine := signedMarkMass_nonneg _ _

def higherBandInterpolationCap (d r : ℕ) (lam T) :=
  2 * r * (1024 * |lam| * d^2)^(r-1) * T^2 * (1+Real.log T)^(r-2)

theorem higherBandCarrier_cost_integral_le (d r D) (hr : 2 ≤ r)
    (lam L T) (hT : 1 ≤ T) (hLT : L ≤ T) (fine) :
    ∫ ζ, separatedMatrixCost (higherBandCarrierAmplitude d r D lam fine) ζ
      ∂higherBandCarrierMeasure d r L T fine ≤ higherBandInterpolationCap d r lam T := by
  cases fine
  · have hb : 0 ≤ r * (1024 * |lam| * d^2)^(r-1) * T^2 * (1+Real.log T)^(r-2) := by
      have hlog : 0 ≤ 1 + Real.log T := add_nonneg (by norm_num) (Real.log_nonneg hT)
      positivity
    exact (cardinal_separated_cost_integral_le (d := d) (D := D) hr lam hT).trans (by unfold higherBandInterpolationCap; nlinarith)
  · have cardinal_band_cost_integral_le : ∫ z, separatedMatrixCost (cardinalBandAmplitude (D := D) lam) z ∂cardinalBandMeasure d r L T ≤
      2 * r * (1024 * |lam| * d ^ 2) ^ (r - 1) * T ^ 2 * (1 + Real.log T) ^ (r - 2) := by
      have hm : Measurable (separatedMatrixCost (cardinalBandAmplitude (d := d) (n := r) (D := D) lam)) :=
        Finset.measurable_fun_sum _ fun β _ => Finset.measurable_fun_sum _
          fun β' _ => (cardinal_band_amplitude_measurable lam β β').abs
      rw [cardinal_band_integral_eq_copies L T _ hm
        (cardinal_separated_cost_integrable lam hT)
        (by simpa [cardinal_band_cost_eq] using cardinal_separated_cost_integrable lam (by simp))]
      simp_rw [cardinal_band_cost_eq]
      have hmax : max 1 L ≤ T := max_le hT hLT
      have hlog : 1 + Real.log (max 1 L) ≤ 1 + Real.log T := by
        gcongr
      have hsmall : r * (1024 * |lam| * d ^ 2) ^ (r - 1) * max 1 L ^ 2 *
          (1 + Real.log (max 1 L)) ^ (r - 2) ≤
          r * (1024 * |lam| * d ^ 2) ^ (r - 1) * T ^ 2 * (1 + Real.log T) ^ (r - 2) := by
        have hlogn : 0 ≤ 1 + Real.log (max 1 L) :=
          add_nonneg (by norm_num) (Real.log_nonneg (by simp))
        gcongr
      have h := add_le_add (cardinal_separated_cost_integral_le (d := d) (D := D) hr lam hT)
        ((cardinal_separated_cost_integral_le (D := D) hr lam (le_max_left 1 L)).trans hsmall)
      linarith
    exact cardinal_band_cost_integral_le

def ordinaryDensityActivityBase (a b) :=
  Real.exp (1 + exteriorTau ((a+b)/(b-a))) * |b / densityMargin a b 0|

def higherBandRowActivityCap (d r m D q : ℕ) (a b C lam T) :=
  ordinaryDensityActivityBase a b^r * D^r *
    Real.exp (m * exteriorTau ((a+b)/(b-a))) *
    (∑ h : Fin _, |responseWeight q h|) * (2*C^2) * higherBandInterpolationCap d r lam T

/-- The bound on the actual activation mass follows from actual atom
variation and genuine positive separated-representation cost. -/
theorem higherBandRowMass_le_activityCap (d r m D q) (hr : 2 ≤ r) (hD : 1 ≤ D)
    (a b) (ha : 0 < a) (hab : a < b) (C lam L T)
    (hT : 1 ≤ T) (hLT : L ≤ T) (fine) :
    higherBandRowMass d r m D q a b C lam L T fine ≤ higherBandRowActivityCap d r m D q a b C lam T := by
  letI := higherBandCarrierMeasure_finite d r L T hT fine
  rw [higherBandRowMass_eq_variation d r m D q a b C lam L T hT fine]
  apply (highPacketSignedMeasure_exponential_cost _
    a b ha hab m r D q (by omega) hD C _
    (higherBandCarrierAmplitude_measurable d r D lam fine)
    (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine)).trans
  apply mul_le_mul_of_nonneg_left
  · grind [higherBandCarrier_cost_integral_le]
  positivity

def higherBandTargetScale (d r : ℕ) (N μ) :=
  N * (μ * (1 + Real.log N))^((r-2)/(d : ℝ))

def higherBandFamilyTarget (i : Fin (D-2) × Bool) := i.1.val + 3
def higherBandFamilyGuardDegree (M) (i : Fin (D-2) × Bool) :=
  if i.2 then M else D
def higherBandFamilyUpper (d ℓ N μ) (i : Fin (D-2) × Bool) :=
  if i.2 then higherBandTargetScale d (higherBandFamilyTarget i) N μ
  else min ℓ (higherBandTargetScale d (higherBandFamilyTarget i) N μ)

def HigherBandFamilySelected (d D M q a b C lam ℓ N μ) (i : Fin (D-2) × Bool) :=
  1 ≤ higherBandFamilyUpper d ℓ N μ i ∧
  (i.2 = true → ℓ < higherBandTargetScale d (higherBandFamilyTarget i) N μ) ∧
  higherBandFamilyTarget i ≤ higherBandFamilyGuardDegree M i ∧
  0 < higherBandRowMass d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q
    a b C lam ℓ (higherBandFamilyUpper d ℓ N μ i) i.2

abbrev HigherBandFamilyIndex (d D M q a b C lam ℓ N μ) :=
  {i // HigherBandFamilySelected d D M q a b C lam ℓ N μ i}

instance higherBandFamilyIndex_fintype (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    Fintype (HigherBandFamilyIndex d D M q a b C lam ℓ N μ) := by
  classical
  infer_instance

def HigherBandFamilyMark (d D M q a b C lam ℓ N μ)
    (i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ) :=
  HigherBandRowMark d (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q i.val.2

instance higherBandFamilyMark_measurable (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ) :
    MeasurableSpace (HigherBandFamilyMark d D M q a b C lam ℓ N μ i) := by
  unfold HigherBandFamilyMark
  infer_instance

instance higherBandFamilyMark_standardBorel (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ) :
    StandardBorelSpace (HigherBandFamilyMark d D M q a b C lam ℓ N μ i) := by
  unfold HigherBandFamilyMark higherBandFamilyMark_measurable
  infer_instance

def higherBandFamilyComponent (d k D M q a b C lam ℓ N μ i) :
    HighUnionRowData d k D Unit fun _ => HigherBandFamilyMark d D M q a b C lam ℓ N μ i :=
  higherBandRowData d k _ _ D q
    a b C lam ℓ (higherBandFamilyUpper d ℓ N μ i.val) i.val.2

def higherBandFamilyData (d k D M q a b C lam ℓ N μ) :
    HighUnionRowData d k D _
      (HigherBandFamilyMark d D M q a b C lam ℓ N μ) where
  rowLaw := fun i => (higherBandFamilyComponent d k D M q a b C lam ℓ N μ i).rowLaw ()
  rowMass := fun i => (higherBandFamilyComponent d k D M q a b C lam ℓ N μ i).rowMass ()
  rowActivation := fun i => (higherBandFamilyComponent d k D M q a b C lam ℓ N μ i).rowActivation ()
  rowIntercept := fun i => (higherBandFamilyComponent d k D M q a b C lam ℓ N μ i).rowIntercept ()
  rowSlope := fun j i => (higherBandFamilyComponent d k D M q a b C lam ℓ N μ i).rowSlope j ()
  rowVector := fun i => (higherBandFamilyComponent d k D M q a b C lam ℓ N μ i).rowVector ()
  rowTime := fun i => (higherBandFamilyComponent d k D M q a b C lam ℓ N μ i).rowTime ()

theorem higherBandFamily_target_bounds (d D M q a b C lam ℓ N μ)
    (i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ) :
    3 ≤ higherBandFamilyTarget i.val ∧ higherBandFamilyTarget i.val ≤ D := by
  grind [higherBandFamilyTarget]

theorem higherBandFamily_mass_positive (d k D M q a b C lam ℓ N μ i) :
    0 < (higherBandFamilyData d k D M q a b C lam ℓ N μ).rowMass i := i.property.2.2.2

theorem higherBand_zero_mass_signed_zero (d r m D q a b C lam L T)
    (hT : 1 ≤ T) (fine) (hz : higherBandRowMass d r m D q a b C lam L T fine = 0) :
    higherBandSignedRow d r m D q a b C lam L T fine = 0 := by
  letI := higherBandCarrierMeasure_finite d r L T hT fine
  rw [higherBandRowMass_eq_variation d r m D q a b C lam L T hT fine] at hz
  have hi := highPacketMarkWeight_integrable _ a b m r D q C
    _
    (higherBandCarrierAmplitude_measurable d r D lam fine)
    (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine)
  have hzero :=
    (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (by
    rw [higherBandSignedRow, highPacketSignedMeasure, Measure.variation_withDensityᵥ hi, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ne_of_lt hi.hasFiniteIntegral)
  simp_all

end NearlyMinimax
