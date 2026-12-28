module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part03

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section SignedDensity
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Integration against an actual real weighted signed measure, for a
bounded measurable observable. The signed-density integral identity is
derived from its positive and negative parts. -/
theorem signedDensity_integral (w) (hw : Integrable w μ) (hmw : Measurable w)
    (f : X → ℝ) (hf : Measurable f) (M) (hbound : ∀ x, ‖f x‖ ≤ M) :
    ∫ᵛ x, f x ∂<•μ.withDensityᵥ w = ∫ x, w x * f x ∂μ := by
  let μp := μ.withDensity fun x => ENNReal.ofReal (w x)
  let μn := μ.withDensity fun x => ENNReal.ofReal (-w x)
  letI : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral
  letI : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hw.neg.hasFiniteIntegral
  have hp : Integrable f μp := (integrable_const M).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  have hn : Integrable f μn := (integrable_const M).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hw,
    VectorMeasure.integral_sub_vectorMeasure (by
    simpa [VectorMeasure.Integrable] using hp) (by
    simpa [VectorMeasure.Integrable] using hn), VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  have hmn : Measurable fun x => ENNReal.ofReal (-w x) := hmw.neg.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmw.ennreal_ofReal
    (by simp),
    integral_withDensity_eq_integral_toReal_smul hmn
      (by simp)]
  simp [ENNReal.toReal_ofReal']
  rw [← integral_sub (hw.pos_part.mul_bdd hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound)) (hw.neg_part.mul_bdd hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound))]
  grind

end SignedDensity

section FiniteProduct
variable {Z I : Type*} [MeasurableSpace Z] [MeasurableSpace I]
  [Fintype I] [MeasurableSingletonClass I]

theorem finite_count_integrable (f : I → ℝ) : Integrable f Measure.count := by
  fun_prop

theorem joint_finite_integrable (σ) [IsFiniteMeasure σ] (f : Z × I → ℝ)
    (hf : ∀ i, Measurable fun ζ => f (ζ, i))
    (hi : ∀ i, Integrable (fun ζ => f (ζ, i)) σ) :
    Integrable f (σ.prod Measure.count) := by
  apply (integrable_prod_iff (measurable_from_prod_countable_left hf).aestronglyMeasurable).mpr
  simpa using integrable_finsetSum _ (fun i _ => (hi i).norm)

end FiniteProduct

abbrev HighDensityMarkIndex (m r D) :=
  Fin (m + r + 1) × (Fin r → Fin (derivativeOrder D + 1))

abbrev HighResponseMarkIndex (ι : Type*) (q) := (ι × ι) × (Bool × Bool) × Fin (2 * q + 2)

abbrev HighPacketMarkIndex (ι : Type*) (m r D q) :=
  HighDensityMarkIndex m r D × HighResponseMarkIndex ι q

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

def highResponseMarkAtom (C q) (h : HighResponseMarkIndex ι q) :=
  (responseNode q h.2.2, covarianceAtom C h.1.1 h.1.2 h.2.1.1 h.2.1.2)

def highResponseMarkWeight (C q A)
    (h : HighResponseMarkIndex ι q) :=
  responseWeight q h.2.2 * covarianceWeight C A h.1.1 h.1.2 h.2.1.1 h.2.1.2

def highPacketMarkWeight (a b m r D q C)
    (A : Z → ι → ι → ℝ) (e : Z × HighPacketMarkIndex ι m r D q) :=
  densityPacketWeight a b m r D e.2.1 * highResponseMarkWeight C q (A e.1) e.2.2

theorem highPacketMarkWeight_slice_measurable (a b m r D q C)
    (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (h) :
    Measurable fun ζ => highPacketMarkWeight a b m r D q C A (ζ, h) := by
  dsimp [highPacketMarkWeight, highResponseMarkWeight, covarianceWeight]
  fun_prop

theorem highPacketMarkWeight_measurable (a b m r D q C)
    (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable fun ζ => A ζ i j) :
    Measurable (highPacketMarkWeight a b m r D q C A) :=
  measurable_from_prod_countable_left (highPacketMarkWeight_slice_measurable a b m r D q C A hA)

theorem highPacketMarkWeight_slice_integrable (σ : Measure Z) (a b m r D q C A) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ) (h : HighPacketMarkIndex ι m r D q) :
    Integrable (fun ζ => highPacketMarkWeight a b m r D q C A (ζ, h)) σ := by
  dsimp [highPacketMarkWeight]
  exact (((((separatedMatrix_entry_integrable σ A hA hcost h.2.1.1 h.2.1.2).const_mul
    _).mul_const _).mul_const _).const_mul
      _).const_mul _

theorem highPacketMarkWeight_integrable (σ) [IsFiniteMeasure σ]
    (a b m r D q C) (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ) :
    Integrable (highPacketMarkWeight a b m r D q C A) (σ.prod Measure.count) :=
  joint_finite_integrable σ _ (highPacketMarkWeight_slice_measurable a b m r D q C A hA)
    (highPacketMarkWeight_slice_integrable σ a b m r D q C A hA hcost)

/-- The original joint Xi packet as a genuine signed measure, represented
on the finite atom indices together with the actual positive sigma mark. -/
def highPacketSignedMeasure (σ : Measure Z) (a b : ℝ) (m r D q) (C : ℝ)
    (A : Z → ι → ι → ℝ) : SignedMeasure (Z × HighPacketMarkIndex ι m r D q) :=
  (σ.prod Measure.count).withDensityᵥ (highPacketMarkWeight a b m r D q C A)

theorem highResponseMark_action (q C A c Φ) :
    ∑ h : HighResponseMarkIndex ι q, highResponseMarkWeight C q A h *
      Φ (coefficientReset c (highResponseMarkAtom C q h).2 (highResponseMarkAtom C q h).1) =
      responseMatrixAction q C A c Φ := by
  simp only [Fintype.sum_prod_type, highResponseMarkWeight, highResponseMarkAtom,
    responseMatrixAction, covarianceAction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  grind

def highPacketObservable (a b m r D q C c)
    (G : Z → ℝ → (Fin r → ℝ) → ℝ) (Φ : (ι → ℝ) → ℝ)
    (e : Z × HighPacketMarkIndex ι m r D q) :=
  G e.1 (densityPacketAtom a b m r D e.2.1).1 (densityPacketAtom a b m r D e.2.1).2 *
    Φ (coefficientReset c (highResponseMarkAtom C q e.2.2).2 (highResponseMarkAtom C q e.2.2).1)

theorem highPacketObservable_finite_action (a b m r D q C A c G Φ) (ζ : Z) :
    ∑ h : HighPacketMarkIndex ι m r D q,
      highPacketMarkWeight a b m r D q C A (ζ, h) * highPacketObservable a b m r D q C c G Φ (ζ, h) =
      densityPacketAction a b m r D fun z ε => G ζ z ε * responseMatrixAction q C (A ζ) c Φ := by
  rw [Fintype.sum_prod_type]
  have he h :
      ∑ v : HighResponseMarkIndex ι q,
        highPacketMarkWeight a b m r D q C A (ζ, (h, v)) *
          highPacketObservable a b m r D q C c G Φ (ζ, (h, v)) =
      densityPacketWeight a b m r D h *
        (G ζ (densityPacketAtom a b m r D h).1 (densityPacketAtom a b m r D h).2 *
          responseMatrixAction q C (A ζ) c Φ) := by
    rw [← highResponseMark_action q C _ c Φ]
    simp only [Finset.mul_sum, highPacketMarkWeight, highPacketObservable]
    grind
  simp_rw [he]
  have hi : ∫ᵛ e, (fun z ε => G ζ z ε * responseMatrixAction q C (A ζ) c Φ) e.1 e.2 ∂<•densityPacketSignedRule a b m r D =
    densityPacketAction a b m r D (fun z ε => G ζ z ε * responseMatrixAction q C (A ζ) c Φ) := by
    rw [densityPacketSignedRule, atomicSignedRule_integral]
    simp [Fintype.sum_prod_type, densityPacketWeight, densityPacketAtom,
      densityPacketAction, densityDerivativeAction]
    simp [Finset.mul_sum, mul_assoc]
  rwa [densityPacketSignedRule, atomicSignedRule_integral] at hi

/-- The joint signed integral equals the actual iterated Xi action used
in the local-row theorem. -/
theorem highPacketSignedMeasure_factor_integral (σ) [IsFiniteMeasure σ]
    (a b m r D q C A)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ)
    (c) (G : Z → ℝ → (Fin r → ℝ) → ℝ)
    (hG : ∀ z ε, Measurable fun ζ => G ζ z ε) (L) (hL : 0 ≤ L)
    (hGbound : ∀ (ζ) (h : HighDensityMarkIndex m r D),
      |G ζ (densityPacketAtom a b m r D h).1 (densityPacketAtom a b m r D h).2| ≤ L)
    (Φ M)
    (hΦ : ∀ h : HighResponseMarkIndex ι q,
      |Φ (coefficientReset c (highResponseMarkAtom C q h).2 (highResponseMarkAtom C q h).1)| ≤ M) :
    ∫ᵛ e, highPacketObservable a b m r D q C c G Φ e
      ∂<•highPacketSignedMeasure σ a b m r D q C A =
      highSeparatedPacketAction σ a b m r D q C A c G Φ := by
  have hmF (h : HighPacketMarkIndex ι m r D q) := by
    change Measurable fun ζ => G ζ (densityPacketAtom a b m r D h.1).1
      (densityPacketAtom a b m r D h.1).2 *
        Φ (coefficientReset c (highResponseMarkAtom C q h.2).2 (highResponseMarkAtom C q h.2).1)
    fun_prop
  have highPacketSignedMeasure_integral (F : Z × HighPacketMarkIndex ι m r D q → ℝ) (hF : ∀ h, Measurable fun ζ => F (ζ, h)) (M) (hBound : ∀ ζ h, ‖F (ζ, h)‖ ≤ M) : ∫ᵛ e, F e ∂<•highPacketSignedMeasure σ a b m r D q C A =
    ∫ ζ, ∑ h : HighPacketMarkIndex ι m r D q,
      highPacketMarkWeight a b m r D q C A (ζ, h) * F (ζ, h) ∂σ := by
    have hw := highPacketMarkWeight_integrable σ a b m r D q C A hA hcost
    have hmF := measurable_from_prod_countable_left hF
    have hb : ∀ e : Z × HighPacketMarkIndex ι m r D q, ‖F e‖ ≤ M := by grind
    rw [highPacketSignedMeasure, signedDensity_integral _ _ hw
      (highPacketMarkWeight_measurable a b m r D q C A hA) F hmF M hb,
      integral_prod _ (hw.mul_bdd hmF.aestronglyMeasurable (Filter.Eventually.of_forall hb))]
    simp
  rw [highPacketSignedMeasure_integral _
    hmF _]
  · simp only [highPacketObservable_finite_action, highSeparatedPacketAction]
  · intro ζ h
    simpa [highPacketObservable] using mul_le_mul (hGbound ζ h.1) (hΦ h.2) (abs_nonneg _) hL

theorem highResponseMark_variation (q C A) :
    ∑ h : HighResponseMarkIndex ι q, |highResponseMarkWeight C q A h| =
      (∑ h : Fin _, |responseWeight q h|) * (2 * C ^ 2 * ∑ i, ∑ j, |A i j|) := by
  simp only [highResponseMarkWeight, Fintype.sum_prod_type, abs_mul]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [covariance_weight_variation]

/-- Exact raw-atom variation of Xi: the density packet cost, fixed scalar
response cost and signed covariance cost multiply the actual representation cost. -/
theorem highPacketSignedMeasure_totalVariation (σ) [IsFiniteMeasure σ]
    (a b m r D q C) (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ) :
    ((highPacketSignedMeasure σ a b m r D q C A).variation univ).toReal =
      (∑ h : HighDensityMarkIndex m r D, |densityPacketWeight a b m r D h|) *
        (∑ h : Fin _, |responseWeight q h|) * (2 * C ^ 2) *
          ∫ ζ, separatedMatrixCost A ζ ∂σ := by
  rw [(by
    have hw := highPacketMarkWeight_integrable σ a b m r D q C A hA hcost
    rw [highPacketSignedMeasure, Measure.variation_withDensityᵥ hw,
      withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    rw [← integral_norm_eq_lintegral_enorm hw.aestronglyMeasurable,
      integral_prod _ hw.norm]
    simp : ((highPacketSignedMeasure σ a b m r D q C A).variation univ).toReal =
    ∫ ζ, ∑ h : HighPacketMarkIndex ι m r D q,
      |highPacketMarkWeight a b m r D q C A (ζ, h)| ∂σ)]
  have highPacketMarkWeight_variation (ζ : Z) : ∑ h : HighPacketMarkIndex ι m r D q, |highPacketMarkWeight a b m r D q C A (ζ, h)| =
    (∑ h : HighDensityMarkIndex m r D, |densityPacketWeight a b m r D h|) *
      (∑ h : Fin _, |responseWeight q h|) * (2 * C ^ 2) * separatedMatrixCost A ζ := by
    rw [Fintype.sum_prod_type]
    simp only [highPacketMarkWeight, abs_mul]
    simp_rw [← Finset.mul_sum, highResponseMark_variation]
    rw [← Finset.sum_mul]
    unfold separatedMatrixCost
    ring
  simp only [highPacketMarkWeight_variation]
  rw [integral_const_mul]

theorem densityPacketAtom_injective (a b) (hab : a < b)
    (m r D) (hr : 1 ≤ r) : Function.Injective (densityPacketAtom a b m r D) := by
  intro e f he
  apply Prod.ext
  · exact (exteriorNode_strictAnti a b hab _ (by omega)).injective (congrArg Prod.fst he)
  · funext l
    exact (lobattoNode_strictAnti _ (by unfold derivativeOrder; omega)).injective
      (congrArg (fun e => e.2 l) he)

theorem densityPacketWeight_exponential_cost (a b) (ha : 0 < a) (hab : a < b)
    (m r D) (hr : 1 ≤ r) (hD : 1 ≤ D) :
    ∑ h : HighDensityMarkIndex m r D, |densityPacketWeight a b m r D h| ≤
      (Real.exp (1 + exteriorTau ((a + b) / (b - a))) * |b / densityMargin a b 0|) ^ r *
        D ^ r * Real.exp (m * exteriorTau ((a + b) / (b - a))) := by
  rw [← atomicSignedRule_totalVariation_eq (densityPacketAtom a b m r D)
    (densityPacketWeight a b m r D) (by grind [densityPacketAtom_injective])]
  exact densityPacketSignedRule_exponential_cost a b ha hab m r D hr hD

theorem highPacketSignedMeasure_exponential_cost (σ) [IsFiniteMeasure σ]
    (a b) (ha : 0 < a) (hab : a < b) (m r D q) (hr : 1 ≤ r) (hD : 1 ≤ D)
    (C) (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ) :
    ((highPacketSignedMeasure σ a b m r D q C A).variation univ).toReal ≤
      (Real.exp (1 + exteriorTau ((a + b) / (b - a))) * |b / densityMargin a b 0|) ^ r *
        D ^ r * Real.exp (m * exteriorTau ((a + b) / (b - a))) *
          (∑ h : Fin _, |responseWeight q h|) * (2 * C ^ 2) *
            ∫ ζ, separatedMatrixCost A ζ ∂σ := by
  rw [highPacketSignedMeasure_totalVariation σ a b m r D q C A hA hcost]
  apply mul_le_mul_of_nonneg_right
  · apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right (by grind [densityPacketWeight_exponential_cost])
        (by positivity)
    positivity
  · apply integral_nonneg
    intro ζ
    exact Finset.sum_nonneg fun i _ => by positivity

theorem highPacketSignedMeasure_zero_mass (σ) [IsFiniteMeasure σ]
    (a b m r D q C) (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ) :
    highPacketSignedMeasure σ a b m r D q C A univ = 0 := by
  have hw := highPacketMarkWeight_integrable σ a b m r D q C A hA hcost
  rw [highPacketSignedMeasure, withDensityᵥ_apply hw MeasurableSet.univ, Measure.restrict_univ,
    integral_prod _ hw]
  have hz ζ := by
    simpa only [highPacketObservable, mul_one, mul_zero, responseMatrixAction_zero_mass,
      (by simp [densityPacketAction, densityDerivativeAction] : densityPacketAction a b m r D (fun _ _ => 0) = 0)] using highPacketObservable_finite_action a b m r D q C A (fun _ => 0)
      (fun _ _ _ => 1) (fun _ => 1) ζ
  simp_all

variable {α : Type*} [DecidableEq α]

end Packet

inductive IndependentHistoryExchange {α : Type*} (independent : α → α → Prop) : List α → List α → Prop
  | swap (before after : List α) (x y : α) (hxy : independent x y) :
      IndependentHistoryExchange independent (before ++ x :: y :: after) (before ++ y :: x :: after)

def historyShapeSetoid (independent : α → α → Prop) : Setoid (List α) where
  r := Relation.EqvGen (IndependentHistoryExchange independent)
  iseqv := ⟨Relation.EqvGen.refl, Relation.EqvGen.symm _ _,
    Relation.EqvGen.trans _ _ _⟩

def HistoryShape (independent : α → α → Prop) := Quotient (historyShapeSetoid independent)

def historyWordState (update : α → X → X) (initial) (word : List α) :=
  word.foldl (fun state piece => update piece state) initial

instance historyShape_countable {α : Type*} [Countable α] (independent : α → α → Prop) :
    Countable (HistoryShape independent) := by
  unfold HistoryShape
  infer_instance

def affinePatchUpdate (patch : Set X) (A B state : X → ℝ) : X → ℝ := by
  classical
  exact fun x => if x ∈ patch then A x * state x + B x else state x

def responseCoordinateUpdate {α E : Type*} [DecidableEq α]
    (j) (response : E → E) (state : α → E) := Function.update state j (response (state j))

def rawPatchUpdate {α X E : Type*} [DecidableEq α] (j : α) (patch : Set X)
    (A B : X → ℝ) (response : E → E) (state : (X → ℝ) × (α → E)) : (X → ℝ) × (α → E) :=
  (affinePatchUpdate patch A B state.1, responseCoordinateUpdate j response state.2)

/-- The actual density/response patch updates commute at disjoint, distinct labels. -/
theorem rawPatchUpdate_commute {α X E : Type*} [DecidableEq α] {i j }
    (P Q A B C D f g)
    (hij : i ≠ j) (hPQ : Disjoint P Q) (state : (X → ℝ) × (α → E)) :
    rawPatchUpdate j Q C D g (rawPatchUpdate i P A B f state) =
      rawPatchUpdate i P A B f (rawPatchUpdate j Q C D g state) := Prod.ext ((by grind [affinePatchUpdate] : affinePatchUpdate Q C D (affinePatchUpdate P A B state.1) =
        affinePatchUpdate P A B (affinePatchUpdate Q C D state.1)))
    ((by
      unfold responseCoordinateUpdate
      grind : responseCoordinateUpdate j g (responseCoordinateUpdate i f state.2) =
      responseCoordinateUpdate i f (responseCoordinateUpdate j g state.2)))

section
variable {J : Type*} [DecidableEq J]

def historyPairProjection (i j) (word : List J) :=
  word.filter fun x => decide (x = i ∨ x = j)

omit [DecidableEq J] in
theorem history_dependent_pair_members {dependent : J → J → Prop}
    (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    {i j x y : J} (hij : dependent i j) (hx : x = i ∨ x = j) (hy : y = i ∨ y = j) :
    dependent x y := by
  grind

theorem historyPairProjection_exchange {dependent : J → J → Prop}
    (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
     (hij : dependent i j)
    (h : IndependentHistoryExchange (fun a b => ¬ dependent a b) u v) :
    historyPairProjection i j u = historyPairProjection i j v := by
  cases h with
  | swap before after x y hxy =>
    by_cases hx : x = i ∨ x = j
    · grind [historyPairProjection]
    grind [historyPairProjection]

theorem historyPairProjection_shape_invariant {dependent : J → J → Prop}
    (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
     (hij : dependent i j)
    (h : Relation.EqvGen (IndependentHistoryExchange fun a b => ¬ dependent a b) u v) :
    historyPairProjection i j u = historyPairProjection i j v := by
  induction h with
  | rel _ _ h => exact historyPairProjection_exchange hrefl hsymm hij h
  | refl _ => rfl
  | symm _ _ _ ih => gcongr
  | trans _ _ _ _ _ ih₁ ih₂ => grind

theorem history_first_decomposition {word : List J} (ha : a ∈ word) :
    ∃ before after, word = before ++ a :: after ∧ a ∉ before := by
  induction word with
  | nil => tauto
  | cons b word ih =>
    by_cases hba : b = a
    · subst b; exact ⟨[], word, rfl, by simp⟩
    grind

theorem historyPairProjection_prefix_head {before after : List J}
    (ha : a ∉ before) (hb : b ∈ before) :
    (historyPairProjection a b (before ++ a :: after)).head? = some b := by
  induction before with
  | nil => grind
  | cons c before ih =>
    grind [historyPairProjection]

omit [DecidableEq J] in
theorem historyShapeRelation_cons {independent : J → J → Prop} (a : J) {u v : List J}
    (h : Relation.EqvGen (IndependentHistoryExchange independent) u v) :
    Relation.EqvGen (IndependentHistoryExchange independent) (a :: u) (a :: v) := by
  induction h with
  | rel _ _ h =>
    cases h with
    | swap before after x y hxy =>
      exact .rel _ _ (IndependentHistoryExchange.swap (a :: before) after x y hxy)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

omit [DecidableEq J] in
theorem historyShapeRelation_move_first {independent : J → J → Prop} (a : J) (before after : List J)
    (hbefore : ∀ b ∈ before, independent b a) :
    Relation.EqvGen (IndependentHistoryExchange independent) (before ++ a :: after) (a :: (before ++ after)) := by
  induction before with
  | nil => exact .refl _
  | cons b before ih =>
    exact .trans _ _ _ (historyShapeRelation_cons b (ih (by tauto)))
      (.rel _ _ (IndependentHistoryExchange.swap [] _ b a (hbefore b List.mem_cons_self)))

/-- Equality of the actual dependent pair chains determines the history shape. -/
theorem historyShapeRelation_of_pair_projections {dependent : J → J → Prop}
    (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
     (hproj : ∀ i j, dependent i j → historyPairProjection i j u = historyPairProjection i j v) :
    Relation.EqvGen (IndependentHistoryExchange fun a b => ¬ dependent a b) u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact .refl _
    | cons b v =>
      have hh := congrArg List.head? (hproj b b (hrefl b))
      simp [historyPairProjection] at hh
  | cons a u ih =>
    obtain ⟨before, after, hv, ha⟩ := history_first_decomposition (by
      have hm : a ∈ historyPairProjection a a (a :: u) := by simp [historyPairProjection]
      rw [hproj a a (hrefl a)] at hm
      exact (List.mem_filter.1 hm).1)
    have hmove := historyShapeRelation_move_first (independent := fun b c => ¬ dependent b c) a before after (by
      grind [historyPairProjection_prefix_head, historyPairProjection])
    have hrest : ∀ i j, dependent i j → historyPairProjection i j u = historyPairProjection i j (before ++ after) := by
      intro i j hij
      have hm := by
        exact hv ▸ historyPairProjection_shape_invariant hrefl hsymm hij hmove
      grind [historyPairProjection]
    exact hv ▸ .trans _ _ _ (historyShapeRelation_cons a (ih hrest)) (.symm _ _ hmove)

def historyShapePairCode (dependent : J → J → Prop)
    (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) :
    HistoryShape (fun a b => ¬ dependent a b) → {p : J × J // dependent p.1 p.2} → List J :=
  Quotient.lift (fun word p => historyPairProjection p.val.1 p.val.2 word)
    fun _ _ h => funext fun p => historyPairProjection_shape_invariant hrefl hsymm p.prop h
end

section
variable {J : Type*} [DecidableEq J]

theorem historyWord_count_shape_invariant (independent) (j : J)
    (h : Relation.EqvGen (IndependentHistoryExchange independent) u v) : u.count j = v.count j := by
  induction h with
  | rel _ _ h =>
    cases h with
    | swap before after x y hxy => grind
  | refl _ => rfl
  | symm _ _ _ ih => omega
  | trans _ _ _ _ _ ih₁ ih₂ => omega

def historyShapeMultiplicity (dependent : J → J → Prop) (j : J) :
    HistoryShape (fun a b => ¬ dependent a b) → ℕ :=
  Quotient.lift (List.count j) fun _ _ h => historyWord_count_shape_invariant _ j h

theorem historyShapeMultiplicity_out (dependent : J → J → Prop) (j : J)
    (g : HistoryShape (fun a b => ¬ dependent a b)) :
    (Quotient.out g).count j = historyShapeMultiplicity dependent j g := by
  change historyShapeMultiplicity dependent j (Quotient.mk _ (Quotient.out g)) = _
  exact congrArg (historyShapeMultiplicity dependent j) (Quotient.out_eq g)

abbrev HistoryMultiplicityShape (dependent) (n : J → ℕ) :=
  {g // ∀ j, historyShapeMultiplicity dependent j g = n j}

theorem historyPairProjection_self (j) (word : List J) :
    historyPairProjection j j word = List.replicate (word.count j) j := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    by_cases haj : a = j
    · subst a
      grind [historyPairProjection]
    grind [historyPairProjection]

theorem historyPairProjection_length (hij : i ≠ j) (word : List J) :
    (historyPairProjection i j word).length = word.count i + word.count j := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    grind [historyPairProjection]

def historyPairBits (i j) (word : List J) :=
  (historyPairProjection i j word).map fun x => decide (x = j)

theorem historyPairBits_length (hij : i ≠ j) (word : List J) :
    (historyPairBits i j word).length = word.count i + word.count j := by
  grind [historyPairBits, historyPairProjection_length]

theorem historyPairBits_reconstruct (hij : i ≠ j) (word : List J) :
    (historyPairBits i j word).map (fun b => if b then j else i) = historyPairProjection i j word := by
  unfold historyPairBits
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (historyPairProjection i j word)]
  apply List.map_congr_left
  intro x hx
  have hm := of_decide_eq_true (List.mem_filter.1 hx).2
  grind

theorem historyPairProjection_eq_of_bits_eq (hij : i ≠ j) {u v : List J}
    (h : historyPairBits i j u = historyPairBits i j v) : historyPairProjection i j u = historyPairProjection i j v := by
  grind [historyPairBits_reconstruct]

abbrev HistoryOrderedDependentPair (dependent : J → J → Prop) [LinearOrder J] :=
  {p : J × J // p.1 < p.2 ∧ dependent p.1 p.2}

instance historyOrderedDependentPair_fintype [Fintype J] [LinearOrder J] (dependent : J → J → Prop) :
    Fintype (HistoryOrderedDependentPair dependent) := by
  simpa using Fintype.ofFinite _

def historyMultiplicityPairCode (dependent) [LinearOrder J] (n : J → ℕ)
    (g : HistoryMultiplicityShape dependent n) :
    ∀ p : HistoryOrderedDependentPair dependent, List.Vector Bool (n p.val.1 + n p.val.2) := fun p =>
  ⟨historyPairBits p.val.1 p.val.2 (Quotient.out g.val), by
    grind [historyPairBits_length, historyShapeMultiplicity_out]⟩

theorem historyMultiplicityPairCode_injective (dependent) [LinearOrder J]
    (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (n : J → ℕ) :
    Function.Injective (historyMultiplicityPairCode dependent n) := by
  intro g h hcode
  have hproj : ∀ i j, dependent i j → historyPairProjection i j (Quotient.out g.val) = historyPairProjection i j (Quotient.out h.val) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact historyPairProjection_eq_of_bits_eq hlt.ne (congrArg Subtype.val (congrFun hcode ⟨⟨i, j⟩, hlt, hij⟩))
    · grind [historyPairProjection_self, historyShapeMultiplicity_out]
    · have he := congrArg Subtype.val (congrFun hcode ⟨⟨j, i⟩, hgt, hsymm hij⟩)
      have historyPairProjection_symm (word : List J) : historyPairProjection j i word = historyPairProjection i j word := by grind [historyPairProjection]
      simpa [historyPairProjection_symm] using historyPairProjection_eq_of_bits_eq hgt.ne he
  apply Subtype.ext
  exact (Quotient.out_eq g.val).symm.trans ((Quotient.sound (historyShapeRelation_of_pair_projections hrefl hsymm hproj)).trans (Quotient.out_eq h.val))

end

section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def historyMaximalPieces (S : Finset α) : Finset α := by
  classical
  exact S.filter (fun x => ∀ y ∈ S, x ≤ y → y = x)

theorem mem_historyMaximalPieces {x : α} :
    x ∈ historyMaximalPieces S ↔ x ∈ S ∧ ∀ y ∈ S, x ≤ y → y = x := by
  classical
  simp [historyMaximalPieces]

theorem historyMaximalPieces_subset (S : Finset α) : historyMaximalPieces S ⊆ S := by
  grind [mem_historyMaximalPieces]

def historyDeletionCoefficient (weight : α → ℝ) : ℕ → Finset α → ℝ
  | 0, _ => 1
  | k + 1, S => ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionCoefficient weight k (S.erase x)

@[simp] theorem historyDeletionCoefficient_zero (weight) (S : Finset α) :
    historyDeletionCoefficient weight 0 S = 1 := rfl

@[simp] theorem historyDeletionCoefficient_succ (weight k) (S : Finset α) :
    historyDeletionCoefficient weight (k + 1) S =
      ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionCoefficient weight k (S.erase x) := rfl

def historyDeletionPolynomial (weight) (S : Finset α) (t) :=
  ∑ k ∈ Finset.range (S.card + 1), t ^ k / k.factorial * historyDeletionCoefficient weight k S

@[simp] theorem historyDeletionPolynomial_at_zero (weight) (S : Finset α) :
    historyDeletionPolynomial weight S 0 = 1 := by
  unfold historyDeletionPolynomial
  rw [Finset.sum_eq_single 0]
  all_goals simp_all

end

structure WordHeapPiece {J : Type*} (word : List J) (dependent : J → J → Prop) where
  position : Fin word.length

@[ext] theorem WordHeapPiece.ext {dependent : J → J → Prop}
    {x y : WordHeapPiece word dependent} (h : x.position = y.position) : x = y := by
  cases x
  simp_all

instance wordHeapPiece_decidableEq {J : Type*} (word : List J) (dependent : J → J → Prop) :
    DecidableEq (WordHeapPiece word dependent) := Classical.decEq _

instance wordHeapPiece_fintype {J : Type*} (word : List J) (dependent : J → J → Prop) :
    Fintype (WordHeapPiece word dependent) :=
  Fintype.ofEquiv (Fin word.length) {
    toFun := fun i => ⟨i⟩
    invFun := WordHeapPiece.position
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def wordHeapLabel {dependent : J → J → Prop}
    (x : WordHeapPiece word dependent) := word.get x.position

def wordHeapStep {dependent : J → J → Prop}
    (x y : WordHeapPiece word dependent) :=
  x.position < y.position ∧ dependent (wordHeapLabel x) (wordHeapLabel y)

theorem wordHeap_reachable_position_le {dependent : J → J → Prop}
    {x y : WordHeapPiece word dependent} (h : Relation.ReflTransGen wordHeapStep x y) :
    x.position ≤ y.position := by
  induction h with
  | refl => rfl
  | tail hreach hstep ih => exact ih.trans hstep.1.le

instance wordHeap_partialOrder {J : Type*} (word : List J) (dependent : J → J → Prop) :
    PartialOrder (WordHeapPiece word dependent) where
  le := Relation.ReflTransGen wordHeapStep
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x y hxy hyx := by
    apply WordHeapPiece.ext
    exact le_antisymm (wordHeap_reachable_position_le hxy) (wordHeap_reachable_position_le hyx)

theorem wordHeapStep_le {dependent : J → J → Prop}
    {x y : WordHeapPiece word dependent} (h : wordHeapStep x y) : x ≤ y :=
  Relation.ReflTransGen.single h

theorem wordHeap_cover_dependent {dependent : J → J → Prop}
    {x y : WordHeapPiece word dependent} (hcov : x ⋖ y) :
    dependent (wordHeapLabel x) (wordHeapLabel y) := by
  cases hcov.le with
  | refl => simp_all
  | @tail z y hxz hzy =>
    rcases hcov.eq_or_eq hxz (wordHeapStep_le hzy) with rfl | hzyEq
    · exact hzy.2
    · have hh : z.position < z.position := by simpa [hzyEq] using hzy.1
      grind

theorem wordHeap_dependent_comparable {dependent : J → J → Prop}
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {x y : WordHeapPiece word dependent}
    (hdep : dependent (wordHeapLabel x) (wordHeapLabel y)) : x ≤ y ∨ y ≤ x := by
  rcases lt_trichotomy x.position y.position with hxy | heq | hyx
  · exact Or.inl (wordHeapStep_le (by tauto))
  · grind [WordHeapPiece.ext]
  · exact Or.inr (wordHeapStep_le (by tauto))

theorem wordHeap_equal_labels_comparable {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    {x y : WordHeapPiece word dependent} (hlab : wordHeapLabel x = wordHeapLabel y) :
    x ≤ y ∨ y ≤ x := by
  grind [wordHeap_dependent_comparable]

theorem wordHeap_maximal_label_injective {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (S : Finset (WordHeapPiece word dependent)) :
    Set.InjOn wordHeapLabel (historyMaximalPieces S : Set (WordHeapPiece word dependent)) := by
  intro x hx y hy hlab
  have hxS := mem_historyMaximalPieces.1 hx
  have hyS := mem_historyMaximalPieces.1 hy
  grind [wordHeap_equal_labels_comparable]

theorem wordHeap_maximal_card_le_labels [Fintype J] [DecidableEq J]
     {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (S : Finset (WordHeapPiece word dependent)) :
    (historyMaximalPieces S).card ≤ Fintype.card J := by
  rw [← Finset.card_image_iff.2 (wordHeap_maximal_label_injective hrefl hsymm S)]
  exact Finset.card_le_card (Finset.subset_univ _)

def wordHeapUpperCovers {dependent : J → J → Prop}
    (x : WordHeapPiece word dependent) : Finset (WordHeapPiece word dependent) := by
  classical
  exact Finset.univ.filter (fun y => x ⋖ y)

def wordHeapLowerCovers {dependent : J → J → Prop}
    (x : WordHeapPiece word dependent) : Finset (WordHeapPiece word dependent) := by
  classical
  exact Finset.univ.filter (fun y => y ⋖ x)

def dependentLabelFinset [Fintype J] (dependent : J → J → Prop) (j : J) : Finset J := by
  classical
  exact Finset.univ.filter (fun i => dependent j i)

theorem wordHeap_upper_covers_card [Fintype J] {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (x : WordHeapPiece word dependent) :
    (wordHeapUpperCovers x).card ≤ (dependentLabelFinset dependent (wordHeapLabel x)).card := by
  classical
  apply Finset.card_le_card_of_injOn wordHeapLabel
  · intro y hy
    have hxy : x ⋖ y := (Finset.mem_filter.1 hy).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, wordHeap_cover_dependent hxy⟩
  · intro y hy z hz hlab
    have hxy := (Finset.mem_filter.1 hy).2
    have hxz := (Finset.mem_filter.1 hz).2
    rcases wordHeap_equal_labels_comparable hrefl hsymm hlab with hyz | hzy
    · rcases hxz.eq_or_eq hxy.le hyz with hyx | hyz
      all_goals simp_all
    · rcases hxy.eq_or_eq hxz.le hzy with hzx | hzy
      all_goals simp_all

theorem wordHeap_lower_covers_card [Fintype J] {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (x : WordHeapPiece word dependent) :
    (wordHeapLowerCovers x).card ≤ (dependentLabelFinset dependent (wordHeapLabel x)).card := by
  classical
  apply Finset.card_le_card_of_injOn wordHeapLabel
  · intro y hy
    have hyx : y ⋖ x := (Finset.mem_filter.1 hy).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsymm (wordHeap_cover_dependent hyx)⟩
  · intro y hy z hz hlab
    have hyx := (Finset.mem_filter.1 hy).2
    have hzx := (Finset.mem_filter.1 hz).2
    rcases wordHeap_equal_labels_comparable hrefl hsymm hlab with hyz | hzy
    · rcases hyx.eq_or_eq hyz hzx.le with hzy | hzxEq
      all_goals simp_all
    · rcases hzx.eq_or_eq hzy hyx.le with hyz | hyxEq
      all_goals simp_all

def wordHeapCoverGraph (word) (dependent : J → J → Prop) :
    SimpleGraph (WordHeapPiece word dependent) where
  Adj x y := x ⋖ y ∨ y ⋖ x
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by
    simp_all⟩

instance wordHeapCoverGraph_neighbor_fintype {J : Type*} (word : List J) (dependent : J → J → Prop)
    (x : WordHeapPiece word dependent) : Fintype ((wordHeapCoverGraph word dependent).neighborSet x) :=
  Fintype.ofFinite _

theorem wordHeapCoverGraph_neighbors {dependent : J → J → Prop}
    (x) :
    (wordHeapCoverGraph word dependent).neighborFinset x = wordHeapUpperCovers x ∪ wordHeapLowerCovers x := by
  classical
  ext y
  simp [wordHeapUpperCovers, wordHeapLowerCovers]
  rfl

section
variable {J : Type*} [Fintype J] [LinearOrder J]

def historyIncidentPairs (dependent : J → J → Prop) (j : J) : Finset (HistoryOrderedDependentPair dependent) := by
  classical
  exact Finset.univ.filter fun p => p.val.1 = j ∨ p.val.2 = j

def historyPairOtherLabel (dependent : J → J → Prop) (j)
    (p : HistoryOrderedDependentPair dependent) := if p.val.1 = j then p.val.2 else p.val.1

theorem historyIncidentPair_reconstruct (dependent) (j : J)
    (p) (hp : p ∈ historyIncidentPairs dependent j) :
    p.val = if j < historyPairOtherLabel dependent j p then
      (j, historyPairOtherLabel dependent j p) else (historyPairOtherLabel dependent j p, j) := by
  have hp := Finset.mem_filter.1 hp
  all_goals grind [historyPairOtherLabel]

theorem historyIncidentPairs_card_le (dependent)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) :
    (historyIncidentPairs dependent j).card ≤ (dependentLabelFinset dependent j).card - 1 := by
  classical
  have hj : j ∈ dependentLabelFinset dependent j := Finset.mem_filter.2 ⟨Finset.mem_univ _, hrefl _⟩
  rw [← Finset.card_erase_of_mem hj]
  apply Finset.card_le_card_of_injOn (historyPairOtherLabel dependent j)
  · intro p hp
    obtain ⟨_, hp⟩ := Finset.mem_filter.1 hp
    rcases hp with hp | hp
    · have he : historyPairOtherLabel dependent j p = p.val.2 := by simp [historyPairOtherLabel, hp]
      rw [he]
      apply Finset.mem_erase.2
      refine ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      all_goals grind
    · have hne : p.val.1 ≠ j := by grind
      have he : historyPairOtherLabel dependent j p = p.val.1 := by simp [historyPairOtherLabel, hne]
      rw [he]
      exact Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ _, by grind⟩⟩
  · intro p hp q hq hpq
    grind [historyIncidentPair_reconstruct]

/-- The exact finite-multiplicity shape bound in `lower_heaps`. -/
theorem historyMultiplicityShape_card_le_degree (dependent)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) (n) :
    Nat.card (HistoryMultiplicityShape dependent n) ≤ 2 ^ ((Δ - 1) * ∑ j : J, n j) := by
  calc
    _ ≤ _ :=
      (by
        have hh := Nat.card_le_card_of_injective _
          (historyMultiplicityPairCode_injective dependent hrefl hsymm n)
        simp_all : Nat.card (HistoryMultiplicityShape dependent n) ≤
        ∏ p : HistoryOrderedDependentPair dependent, 2 ^ (n p.val.1 + n p.val.2))
    _ = _ :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ (by simp)
      ((by
        rw [(by
          classical
          have hp : ∀ p : HistoryOrderedDependentPair dependent,
              n p.val.1 + n p.val.2 = ∑ j : J, if p.val.1 = j ∨ p.val.2 = j then n j else 0 := by
            intro p
            have ht : ∀ j : J, (if p.val.1 = j ∨ p.val.2 = j then n j else 0) =
                (if p.val.1 = j then n j else 0) + if p.val.2 = j then n j else 0 := by
              grind
            simp_rw [ht]
            rw [Finset.sum_add_distrib]
            simp
          calc
            _ = _ :=
              Finset.sum_congr rfl fun p _ => hp p
            _ = _ :=
              Finset.sum_comm
            _ = _ := by
              congr! with j hj
              rw [← Finset.sum_filter]
              simp [historyIncidentPairs] : ∑ p : HistoryOrderedDependentPair dependent, (n p.val.1 + n p.val.2) =
          ∑ j : J, (historyIncidentPairs dependent j).card * n j), Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        exact Nat.mul_le_mul_right _ (by grind [historyIncidentPairs_card_le])))
end

section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def IncomparableHistoryParts (P Q : Finset α) :=
  ∀ p ∈ P, ∀ q ∈ Q, ¬ p ≤ q ∧ ¬ q ≤ p

omit [DecidableEq α] in
theorem IncomparableHistoryParts.disjoint {P Q : Finset α} (h : IncomparableHistoryParts P Q) :
    Disjoint P Q := by
  apply Finset.disjoint_left.2
  intro x hxP hxQ
  exact (h x hxP x hxQ).1 le_rfl

omit [DecidableEq α] in
theorem IncomparableHistoryParts.symm {P Q : Finset α} (h : IncomparableHistoryParts P Q) :
    IncomparableHistoryParts Q P := by
  intro q hq p hp
  exact ⟨(h p hp q hq).2, (h p hp q hq).1⟩

def historyOrderCount (S : Finset α) := historyDeletionCoefficient (fun _ => 1) S.card S

def historyOrderVolume (S : Finset α) := historyOrderCount S / S.card.factorial

@[simp] theorem historyOrderCount_empty : historyOrderCount (∅ : Finset α) = 1 := by
  rfl

@[simp] theorem historyOrderVolume_empty : historyOrderVolume (∅ : Finset α) = 1 := by
  simp [historyOrderVolume]

theorem historyOrderCount_recursion (S : Finset α) (hS : S.Nonempty) :
    historyOrderCount S = ∑ x ∈ historyMaximalPieces S, historyOrderCount (S.erase x) := by
  have hpos := Finset.card_pos.2 hS
  have hc : S.card = S.card - 1 + 1 := by omega
  unfold historyOrderCount
  rw [hc, historyDeletionCoefficient_succ]
  congr! with x hx
  have hxS := historyMaximalPieces_subset S hx
  grind

theorem historyOrderVolume_le_one (S : Finset α) : historyOrderVolume S ≤ 1 := (div_le_one (by positivity)).2 ((by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases he : S = ∅
  · simp_all
  · have hS := Finset.nonempty_iff_ne_empty.2 he
    have hn := Finset.card_pos.2 hS
    rw [historyOrderCount_recursion S hS]
    calc
      _ ≤ ∑ x ∈ historyMaximalPieces S, ((S.card - 1).factorial : ℝ) := by
        gcongr with x hx
        have hxS := historyMaximalPieces_subset S hx
        grind
      _ = (historyMaximalPieces S).card * (S.card - 1).factorial := by simp
      _ ≤ S.card * (S.card - 1).factorial := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card (historyMaximalPieces_subset S)
      _ = _ := by
        have hc : S.card = S.card - 1 + 1 := by omega
        conv_rhs => rw [hc, Nat.factorial_succ]
        push_cast
        congr 1
        exact_mod_cast hc))

theorem historyOrderVolume_recursion (S : Finset α) :
    S.card * historyOrderVolume S = ∑ x ∈ historyMaximalPieces S, historyOrderVolume (S.erase x) := by
  classical
  by_cases he : S = ∅
  · subst S
    simp [historyMaximalPieces]
  · have hS := Finset.nonempty_iff_ne_empty.2 he
    have hn := Finset.card_pos.2 hS
    have hc : S.card = S.card - 1 + 1 := by omega
    unfold historyOrderVolume
    rw [historyOrderCount_recursion S hS]
    conv_lhs => arg 2; arg 2; rw [hc, Nat.factorial_succ]
    calc
      _ = (∑ x ∈ historyMaximalPieces S, historyOrderCount (S.erase x)) /
          (S.card - 1).factorial := by
        have hr : S.card = ((S.card - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hc
        grind
      _ = _ := by
        rw [Finset.sum_div]
        congr! with x hx
        rw [Finset.card_erase_of_mem (historyMaximalPieces_subset S hx)]

def historyComponentWeight (weight : α → ℝ) (ρ t P) :=
  (t / ρ) ^ P.card * historyOrderVolume P * ∏ x ∈ P, weight x

/-- The exact signed polynomial component weights multiply on incomparable parts. -/
theorem historyComponentWeight_union (weight : α → ℝ) (ρ t)
    (hinc : IncomparableHistoryParts P Q) :
    historyComponentWeight weight ρ t (P ∪ Q) =
      historyComponentWeight weight ρ t P * historyComponentWeight weight ρ t Q := by
  have hdis := hinc.disjoint
  unfold historyComponentWeight
  rw [Finset.card_union_of_disjoint hdis, (by
    classical
    have hmain : ∀ n : ℕ, ∀ P Q : Finset α, (P ∪ Q).card = n → IncomparableHistoryParts P Q →
        historyOrderVolume (P ∪ Q) = historyOrderVolume P * historyOrderVolume Q := by
      intro n
      induction n using Nat.strong_induction_on
      intro P Q hn hinc
      by_cases he : P ∪ Q = ∅
      · simp_all
      · have hdis := hinc.disjoint
        have hleft : ∑ x ∈ historyMaximalPieces P, historyOrderVolume ((P ∪ Q).erase x) =
            P.card * historyOrderVolume P * historyOrderVolume Q := by
          calc
            _ = _ := by
              congr! with x hx
              have hxP := historyMaximalPieces_subset P hx
              have hxQ : x ∉ Q := Finset.disjoint_left.1 hdis hxP
              have hU : (P ∪ Q).erase x = P.erase x ∪ Q := by
                grind
              have hinc' : IncomparableHistoryParts (P.erase x) Q :=
                fun p hp q hq => hinc p (Finset.mem_of_mem_erase hp) q hq
              grind
            _ = (∑ x ∈ historyMaximalPieces P, historyOrderVolume (P.erase x)) * historyOrderVolume Q :=
              (Finset.sum_mul _ _ _).symm
            _ = _ := by rw [← historyOrderVolume_recursion]
        have hright : ∑ x ∈ historyMaximalPieces Q, historyOrderVolume ((P ∪ Q).erase x) =
            Q.card * historyOrderVolume P * historyOrderVolume Q := by
          calc
            _ = _ := by
              congr! with x hx
              have hxQ := historyMaximalPieces_subset Q hx
              have hxP : x ∉ P := fun hxP => Finset.disjoint_left.1 hdis hxP hxQ
              have hU : (P ∪ Q).erase x = P ∪ Q.erase x := by
                grind
              have hinc' : IncomparableHistoryParts P (Q.erase x) :=
                fun p hp q hq => hinc p hp q (Finset.mem_of_mem_erase hq)
              grind
            _ = historyOrderVolume P * ∑ x ∈ historyMaximalPieces Q, historyOrderVolume (Q.erase x) :=
              (Finset.mul_sum _ _ _).symm
            _ = _ := by rw [← historyOrderVolume_recursion]; ring
        have hrec := historyOrderVolume_recursion (P ∪ Q)
        rw [(by
          classical
          ext x
          rw [mem_historyMaximalPieces, Finset.mem_union]
          constructor
          · rintro ⟨hx, hm⟩
            rcases hx with hxP | hxQ
            · exact Finset.mem_union.2 (Or.inl (mem_historyMaximalPieces.2 (by grind)))
            · exact Finset.mem_union.2 (Or.inr (mem_historyMaximalPieces.2 (by grind)))
          · intro hx
            rcases Finset.mem_union.1 hx with hxP | hxQ
            · have hxP := mem_historyMaximalPieces.1 hxP
              use Or.inl hxP.1
              intro y hy hxy
              rcases Finset.mem_union.1 hy with hyP | hyQ
              · grind
              · exact ((hinc x hxP.1 y hyQ).1 hxy).elim
            · have hxQ := mem_historyMaximalPieces.1 hxQ
              use Or.inr hxQ.1
              intro y hy hxy
              rcases Finset.mem_union.1 hy with hyP | hyQ
              · exact ((hinc y hyP x hxQ.1).2 hxy).elim
              grind : historyMaximalPieces (P ∪ Q) = historyMaximalPieces P ∪ historyMaximalPieces Q), Finset.sum_union (hdis.mono (historyMaximalPieces_subset P) (historyMaximalPieces_subset Q)), hleft, hright] at hrec
        have hpos : 0 < ((P ∪ Q).card : ℝ) := by
          exact_mod_cast by grind
        apply mul_left_cancel₀ hpos.ne'
        rw [hrec, Finset.card_union_of_disjoint hdis]
        grind
    grind : historyOrderVolume (P ∪ Q) = historyOrderVolume P * historyOrderVolume Q), Finset.prod_union hdis]
  ring

/-- The actual finite component coefficient has the source's `epsilon^|P|` bound. -/
theorem historyComponentWeight_abs_le (P : Finset α)
    (hρ : 0 < ρ) (ht : 0 ≤ t) (_hB : 0 ≤ B) (hw : ∀ x ∈ P, |weight x| ≤ B) :
    |historyComponentWeight weight ρ t P| ≤ (t * B / ρ) ^ P.card := by
  have hp := div_nonneg ht hρ.le
  have hprod : ∏ x ∈ P, |weight x| ≤ B ^ P.card := by
    exact (Finset.prod_le_prod₀ (by simp) hw).trans_eq (by simp)
  unfold historyComponentWeight
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg ((div_nonneg ((by
        have hh : ∀ k T, 0 ≤ historyDeletionCoefficient (fun _ : α => 1) k T := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            intro T
            apply Finset.sum_nonneg
            grind
        exact hh P.card P)) (by positivity))), Finset.abs_prod]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (historyOrderVolume_le_one P) (by positivity))
        hprod (by positivity) (by positivity)).trans_eq (by ring)
end

section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def IsHistoryUpper (S U : Finset α) :=
  U ⊆ S ∧ ∀ x ∈ U, ∀ y ∈ S, x ≤ y → y ∈ U

def historyUpperSets (S : Finset α) : Finset (Finset α) := by
  classical
  exact S.powerset.filter (IsHistoryUpper S)

omit [DecidableEq α] in
theorem mem_historyUpperSets {S U : Finset α} :
    U ∈ historyUpperSets S ↔ IsHistoryUpper S U := by
  classical
  simp only [historyUpperSets, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨by simp, fun h => ⟨h.1, h⟩⟩

omit [DecidableEq α] in
@[simp] theorem empty_historyUpper (S : Finset α) : IsHistoryUpper S ∅ := by
  simp [IsHistoryUpper]

omit [DecidableEq α] in
@[simp] theorem empty_mem_historyUpperSets (S : Finset α) : ∅ ∈ historyUpperSets S :=
  mem_historyUpperSets.2 (empty_historyUpper S)

theorem historyUpper_maximal_subset {S U : Finset α} (hU : IsHistoryUpper S U) :
    historyMaximalPieces U ⊆ historyMaximalPieces S := by
  intro x hx
  have hxU := mem_historyMaximalPieces.1 hx
  exact mem_historyMaximalPieces.2 ⟨hU.1 hxU.1, fun y hy hxy => hxU.2 y (hU.2 x hxU.1 y hy hxy) hxy⟩

theorem historyUpper_maximal_eq_inter {S U : Finset α} (hU : IsHistoryUpper S U) :
    historyMaximalPieces U = U ∩ historyMaximalPieces S := by
  ext x
  constructor
  · intro hx
    exact Finset.mem_inter.2 ⟨historyMaximalPieces_subset U hx, historyUpper_maximal_subset hU hx⟩
  · intro hx
    have hxU := Finset.mem_inter.1 hx
    exact mem_historyMaximalPieces.2 ⟨hxU.1, fun y hy hxy =>
      (mem_historyMaximalPieces.1 hxU.2).2 y (hU.1 hy) hxy⟩

theorem historyUpper_insert {x : α}
    (hx : x ∈ historyMaximalPieces S) (hU : IsHistoryUpper (S.erase x) U) :
    IsHistoryUpper S (insert x U) := by
  have hxS := mem_historyMaximalPieces.1 hx
  use Finset.insert_subset hxS.1 (hU.1.trans (by grind))
  intro a ha b hb hab
  rcases Finset.mem_insert.1 ha with rfl | haU
  · grind
  · by_cases hbx : b = x
    · grind
    · exact Finset.mem_insert_of_mem (hU.2 a haU b (by grind) hab)

theorem historyUpper_not_mem_deleted {S U : Finset α}
    (hU : IsHistoryUpper (S.erase x) U) : x ∉ U := by
  intro hxU
  exact Finset.notMem_erase x S (hU.1 hxU)

omit [DecidableEq α] in
theorem historyUpper_disjoint_incomparable {S P Q : Finset α}
    (hP : IsHistoryUpper S P) (hQ : IsHistoryUpper S Q) (hdis : Disjoint P Q) :
    IncomparableHistoryParts P Q := by
  intro p hp q hq
  constructor
  · intro hpq
    exact Finset.disjoint_left.1 hdis (hP.2 p hp q (hQ.1 hq) hpq) hq
  · intro hqp
    exact Finset.disjoint_left.1 hdis hp (hQ.2 q hq p (hP.1 hp) hqp)

theorem historyUpper_disjoint_iff {S P Q : Finset α}
    (hP : IsHistoryUpper S P) (hQ : IsHistoryUpper S Q) :
    Disjoint P Q ↔ Disjoint (historyMaximalPieces P) (historyMaximalPieces Q) := by
  rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.not_nonempty_iff_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  exact not_congr ((by
    constructor
    · rintro ⟨x, hx⟩
      have hxP := Finset.mem_inter.1 hx
      obtain ⟨y, hxy, hyS, hmax⟩ := S.exists_le_maximal (hP.1 hxP.1)
      have hyP := hP.2 x hxP.1 y hyS hxy
      have hyQ := hQ.2 x hxP.2 y hyS hxy
      have hymax : y ∈ historyMaximalPieces S :=
        mem_historyMaximalPieces.2 (by grind)
      refine ⟨y, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
      all_goals grind [historyUpper_maximal_eq_inter]
    · rintro ⟨x, hx⟩
      have hxP := Finset.mem_inter.1 hx
      exact ⟨x, Finset.mem_inter.2 ⟨historyMaximalPieces_subset P hxP.1,
        historyMaximalPieces_subset Q hxP.2⟩⟩))

def historyUpperDensity (weight : α → ℝ) (S t) :=
  ∑ U ∈ historyUpperSets S, t ^ U.card * historyOrderVolume U * ∏ x ∈ U, weight x

@[simp] theorem historyUpperDensity_at_zero (weight) (S : Finset α) :
    historyUpperDensity weight S 0 = 1 := by
  unfold historyUpperDensity
  rw [Finset.sum_eq_single ∅]
  all_goals simp_all

/-- The actual finite upper-set sum satisfies the source deletion derivative. -/
theorem historyUpperDensity_hasDerivAt (weight) (S : Finset α) (t) :
    HasDerivAt (historyUpperDensity weight S)
      (∑ x ∈ historyMaximalPieces S, weight x * historyUpperDensity weight (S.erase x) t) t := by
  have hh : HasDerivAt (historyUpperDensity weight S)
    (∑ U ∈ historyUpperSets S,
      U.card * t ^ (U.card - 1) * historyOrderVolume U * ∏ x ∈ U, weight x) t := by
    apply HasDerivAt.fun_sum
    intro U hU
    simpa using! ((hasDerivAt_id t).pow U.card).mul_const
      _ |>.mul_const (∏ x ∈ U, weight x)
  have historyUpperDensity_term_derivative (U) : U.card * t ^ (U.card - 1) * historyOrderVolume U * ∏ x ∈ U, weight x =
    ∑ x ∈ historyMaximalPieces U,
      weight x * (t ^ (U.erase x).card * historyOrderVolume (U.erase x) *
        ∏ y ∈ U.erase x, weight y) := by
    calc
      _ = t ^ (U.card - 1) * (U.card * historyOrderVolume U) *
          ∏ x ∈ U, weight x := by ring
      _ = _ := by rw [historyOrderVolume_recursion]
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        have hxU := historyMaximalPieces_subset U hx
        rw [Finset.card_erase_of_mem hxU, ← Finset.mul_prod_erase U weight hxU]
        ring
  simp_rw [historyUpperDensity_term_derivative] at hh
  have historyUpper_maximal_sum (F : Finset α → α → ℝ) : ∑ U ∈ historyUpperSets S, ∑ x ∈ historyMaximalPieces U, F U x =
    ∑ x ∈ historyMaximalPieces S, ∑ U ∈ historyUpperSets (S.erase x), F (insert x U) x := by
    classical
    suffices hh :
        ∑ i ∈ (historyUpperSets S).sigma historyMaximalPieces, F i.1 i.2 =
          ∑ i ∈ (historyMaximalPieces S).sigma fun x => historyUpperSets _,
            F (insert i.1 i.2) i.1 by
      simpa [Finset.sum_sigma] using hh
    apply Finset.sum_bij fun i _ => ⟨i.2, i.1.erase i.2⟩
    · intro i hi
      have hiU := Finset.mem_sigma.1 hi
      have hU := mem_historyUpperSets.1 hiU.1
      exact Finset.mem_sigma.2 ⟨historyUpper_maximal_subset hU hiU.2,
        mem_historyUpperSets.2 ((by
          use Finset.erase_subset_erase _ hU.1
          intro a ha b hb hab
          exact Finset.mem_erase.2 ⟨by grind,
            hU.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab⟩))⟩
    · intro i hi j hj heq
      have hiU := Finset.mem_sigma.1 hi
      have hjU := Finset.mem_sigma.1 hj
      have hx : i.2 = j.2 := congrArg Sigma.fst heq
      have hrest : i.1.erase i.2 = j.1.erase j.2 :=
        by grind
      have hwhole : i.1 = j.1 := by
        rw [← Finset.insert_erase (historyMaximalPieces_subset i.1 hiU.2),
          ← Finset.insert_erase (historyMaximalPieces_subset j.1 hjU.2), hrest, hx]
      grind
    · intro i hi
      have hix := Finset.mem_sigma.1 hi
      have hU := mem_historyUpperSets.1 hix.2
      refine ⟨⟨insert i.1 i.2, i.1⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, ?_⟩
      · exact mem_historyUpperSets.2 (historyUpper_insert hix.1 hU)
      · apply mem_historyMaximalPieces.2
        use Finset.mem_insert_self _ _
        intro y hy hxy
        exact (mem_historyMaximalPieces.1 hix.1).2 y ((historyUpper_insert hix.1 hU).1 hy) hxy
      · simp [Finset.erase_insert (historyUpper_not_mem_deleted hU)]
    · intro i hi
      have hx := historyMaximalPieces_subset i.1 (Finset.mem_sigma.1 hi).2
      simp_all
  rw [historyUpper_maximal_sum] at hh
  convert hh using 1
  congr! with x hx
  unfold historyUpperDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.erase_insert (historyUpper_not_mem_deleted (mem_historyUpperSets.1 hU))]

/-- The deletion enumeration is exactly the finite upper-subset volume sum. -/
theorem historyUpperDensity_eq_deletionPolynomial (weight) (S : Finset α) (t) :
    historyUpperDensity weight S t = historyDeletionPolynomial weight S t := by
  induction S using Finset.strongInductionOn generalizing t
  rename_i S ih
  have hd : ∀ u, HasDerivAt (fun v => historyUpperDensity weight S v -
      historyDeletionPolynomial weight S v) 0 u := by
    intro u
    have hh := (historyUpperDensity_hasDerivAt weight S u).sub
      ((by
        have hh : HasDerivAt (historyDeletionPolynomial weight S)
          (∑ k ∈ Finset.range (S.card + 1),
            k * u ^ (k - 1) / k.factorial * historyDeletionCoefficient weight k S) u := by
          apply HasDerivAt.fun_sum
          intro k hk
          simpa using! (((hasDerivAt_id u).pow k).div_const _).mul_const
            _
        rwa [(by
          rw [Finset.sum_range_succ']
          simp
          congr with k hk
          rw [Nat.factorial_succ]
          push_cast
          field_simp : ∑ k ∈ Finset.range (S.card + 1),
          k * u ^ (k - 1) / k.factorial * historyDeletionCoefficient weight k S =
        ∑ k ∈ Finset.range S.card, u ^ k / k.factorial * historyDeletionCoefficient weight (k + 1) S), (by
          simp_rw [historyDeletionCoefficient_succ, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr! with x hx
          have hxS := historyMaximalPieces_subset S hx
          have hc : (S.erase x).card + 1 = S.card := by
            grind
          unfold historyDeletionPolynomial
          rw [hc, Finset.mul_sum]
          grind : ∑ k ∈ Finset.range S.card, u ^ k / k.factorial * historyDeletionCoefficient weight (k + 1) S =
          ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionPolynomial weight (S.erase x) u)] at hh))
    have hsum : ∑ x ∈ historyMaximalPieces S, weight x * historyUpperDensity weight (S.erase x) u =
        ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionPolynomial weight (S.erase x) u := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ih _ (Finset.erase_ssubset (historyMaximalPieces_subset S hx)) u]
    rwa [hsum, sub_self] at hh
  have hh := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  simp at hh
  linarith

def historyScaledUpperDensity (weight : α → ℝ) (ρ S t) :=
  historyUpperDensity (fun x => weight x / ρ) S t

/-- The source's finite density formula with `rho^{-|U|}` component weights. -/
theorem historyScaledUpperDensity_eq_components (weight ρ) (S : Finset α) (t) :
    historyScaledUpperDensity weight ρ S t =
      ∑ U ∈ historyUpperSets S, historyComponentWeight weight ρ t U := by
  unfold historyScaledUpperDensity historyUpperDensity historyComponentWeight
  congr with U hU
  rw [Finset.prod_div_distrib, Finset.prod_const]
  ring

/-- Exact finite source deletion equation, including the reference-weight factor. -/
theorem historyScaledUpperDensity_hasDerivAt (weight ρ) (S : Finset α) (t) :
    HasDerivAt (historyScaledUpperDensity weight ρ S)
      (ρ⁻¹ * ∑ x ∈ historyMaximalPieces S, weight x * historyScaledUpperDensity weight ρ (S.erase x) t) t := by
  unfold historyScaledUpperDensity
  convert historyUpperDensity_hasDerivAt (fun x => weight x / ρ) S t using 1
  rw [Finset.mul_sum]
  ring
end

theorem deletion_comparison [DecidableEq α]
    (F : Finset α → ℝ) (T U) (hUT : U ⊆ T)
    (hstep : ∀ V ⊆ T, ∀ x ∈ V, F (V.erase x) ≤ 2 * F V) :
    F U ≤ 2 ^ (T.card - U.card) * F T := by
  induction T using Finset.strongInductionOn generalizing U
  rename_i T ih
  by_cases heq : U = T
  · simp_all
  · have hnot : ¬ T ⊆ U := by grind
    obtain ⟨x, hxT, hxU⟩ := Finset.not_subset.mp hnot
    have hue : U ⊆ T.erase x := by
      grind
    have hscale : 2 ^ ((T.erase x).card - U.card) * F (T.erase x) ≤
        2 ^ ((T.erase x).card - U.card) * (2 * F T) :=
      by simp_all
    have hcard : T.card - U.card = (T.erase x).card - U.card + 1 := by
      have hle := Finset.card_le_card hue
      grind
    calc
      _ ≤ _ := (ih _ (Finset.erase_ssubset hxT) U hue
      (by grind))
      _ ≤ _ := hscale
      _ = _ := by grind
/-- A signed finite recurrence with sufficiently small weighted local activity
has a positive partition function, uniformly in the number of labels. -/
theorem positive_deletion_recurrence [DecidableEq α]
    (F : Finset α → ℝ) (rows : Finset α → α → Finset β)
    (removed : β → Finset α) (weight : β → ℝ)
    (hempty : F ∅ = 1)
    (hremove : ∀ S x, x ∈ S → ∀ P ∈ rows S x, x ∈ removed P ∧ removed P ⊆ S)
    (hrec : ∀ S x, x ∈ S →
      F S = F (S.erase x) + ∑ P ∈ rows S x, weight P * F (S \ removed P))
    (hactivity : ∀ S x, x ∈ S →
      ∑ P ∈ rows S x, |weight P| * 2 ^ ((removed P).card - 1) ≤ 1 / 2) :
    ∀ S, 0 < F S ∧ ∀ x ∈ S,
      F (S.erase x) / 2 ≤ F S ∧ F S ≤ 3 / 2 * F (S.erase x) := by
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases he : S = ∅
  · grind
  · have hratio : ∀ x ∈ S,
        0 < F (S.erase x) ∧
        F (S.erase x) / 2 ≤ F S ∧ F S ≤ 3 / 2 * F (S.erase x) := by
      intro x hx
      have hterms : ∀ P ∈ rows S x,
          0 ≤ F (S \ removed P) ∧
          F (S \ removed P) ≤ (2 : ℝ) ^ ((removed P).card - 1) * F (S.erase x) := by
        intro P hP
        have hxP := hremove S x hx P hP
        have hproper : S \ removed P ⊂ S :=
          by grind
        have hc : (S.erase x).card - (S \ removed P).card = (removed P).card - 1 := by
          grind
        use by grind
        rw [← hc]
        apply deletion_comparison F _ _ (by
          grind)
        grind
      have herr : |F S - F (S.erase x)| ≤ F (S.erase x) / 2 := by
        rw [hrec S x hx, add_sub_cancel_left]
        calc
          |∑ P ∈ rows S x, weight P * F (S \ removed P)| ≤
              ∑ P ∈ rows S x, |weight P * F (S \ removed P)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ P ∈ rows S x, |weight P| * F (S \ removed P) := by
            apply Finset.sum_congr rfl
            simp_all
          _ ≤ ∑ P ∈ rows S x,
              |weight P| * ((2 : ℝ) ^ ((removed P).card - 1) * F (S.erase x)) := by
            apply Finset.sum_le_sum
            intro P hP
            exact mul_le_mul_of_nonneg_left (by grind) (abs_nonneg _)
          _ = (∑ P ∈ rows S x, |weight P| * (2 : ℝ) ^ ((removed P).card - 1)) *
              F (S.erase x) := by simp_rw [← mul_assoc]; rw [Finset.sum_mul]
          _ ≤ 1 / 2 * F (S.erase x) :=
            mul_le_mul_of_nonneg_right (by grind) (ih _ (Finset.erase_ssubset hx)).1.le
          _ = F (S.erase x) / 2 := by ring
      grind
    grind

/-- Multiplying the deletion ratios gives the history density bounds in
lower_heaps, independently of the total number of pieces. -/
theorem deletion_ratios_global_bounds [DecidableEq α]
    (F : Finset α → ℝ) (hempty : F ∅ = 1)
    (hstep : ∀ S x, x ∈ S →
      F (S.erase x) / 2 ≤ F S ∧ F S ≤ 3 / 2 * F (S.erase x)) :
    ∀ S, (1 / 2) ^ S.card ≤ F S ∧ F S ≤ (3 / 2) ^ S.card := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp_all
  | @insert x S hx ih =>
    have h := hstep (insert x S) x (by simp)
    simp [Finset.erase_insert hx] at h
    rw [Finset.card_insert_of_notMem hx, pow_succ, pow_succ]
    grind

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def CompatibleHistoryFamily (support : β → Finset α) (F : Finset β) :=
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (support p) (support q)

def historyGasFamilies (P : Finset β) (support : β → Finset α) (S : Finset α) : Finset (Finset β) := by
  classical
  exact P.powerset.filter (fun F => CompatibleHistoryFamily support F ∧ ∀ p ∈ F, support p ⊆ S)

def historyGasPartition (P support) (weight : β → ℝ) (S : Finset α) :=
  ∑ F ∈ historyGasFamilies P support S, ∏ p ∈ F, weight p

def historyGasRows (P : Finset β) (support : β → Finset α) (S x) :=
  P.filter fun p => x ∈ support p ∧ support p ⊆ S

omit [DecidableEq β] in
theorem mem_historyGasFamilies {P : Finset β} {support : β → Finset α} {S : Finset α} {F : Finset β} :
    F ∈ historyGasFamilies P support S ↔
      F ⊆ P ∧ CompatibleHistoryFamily support F ∧ ∀ p ∈ F, support p ⊆ S := by
  simp [historyGasFamilies]

omit [DecidableEq β] in
theorem historyGasPartition_empty (P : Finset β) (support : β → Finset α) (weight : β → ℝ)
    (hne : ∀ p ∈ P, (support p).Nonempty) : historyGasPartition P support weight ∅ = 1 := by
  classical
  unfold historyGasPartition
  have hfamilies : historyGasFamilies P support ∅ = {∅} := by
    grind [mem_historyGasFamilies, CompatibleHistoryFamily]
  grind

theorem historyGasFamily_erase_component {S : Finset α}
     {p : β} (hF : F ∈ historyGasFamilies P support S) (hp : p ∈ F) :
    F.erase p ∈ historyGasFamilies P support (S \ support p) := by
  have hFP := mem_historyGasFamilies.1 hF
  rw [mem_historyGasFamilies]
  refine ⟨by grind, ?_, ?_⟩
  · intro q hq r hr hqr
    exact hFP.2.1 q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr) hqr
  · intro q hq x hx
    have hqp := Finset.mem_erase.1 hq
    exact Finset.mem_sdiff.2 ⟨by tauto,
      Finset.disjoint_left.1 (hFP.2.1 q hqp.2 p hp hqp.1) hx⟩

theorem historyGasFamily_insert_component {S : Finset α}
     {p : β} (hF : F ∈ historyGasFamilies P support (S \ support p))
    (hp : p ∈ P) (hps : support p ⊆ S) : insert p F ∈ historyGasFamilies P support S := by
  have hFP := mem_historyGasFamilies.1 hF
  rw [mem_historyGasFamilies]
  refine ⟨Finset.insert_subset hp hFP.1, ?_, ?_⟩
  · intro q hq r hr hqr
    by_cases hqp : q = p
    · apply Finset.disjoint_left.2
      grind
    · by_cases hrp : r = p
      · apply Finset.disjoint_left.2
        grind
      · exact hFP.2.1 q (Finset.mem_of_mem_insert_of_ne hq hqp) r (by grind) hqr
  grind

omit [DecidableEq β] in
theorem historyGasComponent_not_mem {P : Finset β} {support : β → Finset α} {S : Finset α}
    {F : Finset β} {p : β} {x : α} (hF : F ∈ historyGasFamilies P support (S \ support p))
    (hxp : x ∈ support p) : p ∉ F := by
  grind [mem_historyGasFamilies]

def historyGasActiveFamilies (P : Finset β) (support : β → Finset α) (S : Finset α) (x : α) :
    Finset (Finset β) := by
  classical
  exact (historyGasFamilies P support S).filter fun F => ∃ p ∈ F, x ∈ support p

/-- The actual signed finite partition sum satisfies the paper's deletion recurrence. -/
theorem historyGasPartition_deletion (P support) (weight : β → ℝ)
    (S) (x : α) :
    historyGasPartition P support weight S = historyGasPartition P support weight (S.erase x) +
      ∑ p ∈ historyGasRows P support S x, weight p * historyGasPartition P support weight (S \ support p) := by
  classical
  rw [← (by
    classical
    let rows := historyGasRows P support S x
    let families := fun p => historyGasFamilies P support (S \ support p)
    have hsum : (∑ i ∈ rows.sigma families, weight i.1 * ∏ p ∈ i.2, weight p) =
        ∑ F ∈ historyGasActiveFamilies P support S x, ∏ p ∈ F, weight p := by
      apply Finset.sum_bij _
      · intro i hi
        obtain ⟨hip, hiF⟩ := Finset.mem_sigma.1 hi
        obtain ⟨hiP, hix, hiS⟩ := Finset.mem_filter.1 hip
        apply Finset.mem_filter.2
        refine ⟨historyGasFamily_insert_component hiF hiP hiS, i.1, ?_, hix⟩
        exact Finset.mem_insert_self _ _
      · intro i hi j hj heq
        obtain ⟨hip, hiF⟩ := Finset.mem_sigma.1 hi
        obtain ⟨hjp, hjF⟩ := Finset.mem_sigma.1 hj
        obtain ⟨hiP, hix, hiS⟩ := Finset.mem_filter.1 hip
        have hjP := Finset.mem_filter.1 hjp
        have hpq : i.fst = j.fst := by
          by_contra hpq
          exact Finset.disjoint_left.1 ((mem_historyGasFamilies.1 (historyGasFamily_insert_component hiF hiP hiS)).2.1 i.fst (by simp) j.fst (by grind) hpq) hix hjP.2.1
        cases i with | mk p F =>
          cases j with | mk q G =>
            dsimp at hpq heq hix hiF hjF
            subst q
            have hFG := congrArg (fun T => T.erase p) heq
            simp [Finset.erase_insert (historyGasComponent_not_mem hiF hix), Finset.erase_insert (historyGasComponent_not_mem hjF hix)] at hFG
            grind
      · intro F hF
        obtain ⟨hfamily, p, hp, hxp⟩ := Finset.mem_filter.1 hF
        have hFP := mem_historyGasFamilies.1 hfamily
        refine ⟨⟨p, F.erase p⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_filter.2 (by tauto)
        all_goals grind [historyGasFamily_erase_component]
      · intro i hi
        obtain ⟨hip, hiF⟩ := Finset.mem_sigma.1 hi
        have hix := Finset.mem_filter.1 hip
        grind [historyGasComponent_not_mem]
    rw [← hsum, Finset.sum_sigma]
    unfold historyGasPartition
    congr! with p hp
    rw [Finset.mul_sum] : ∑ F ∈ historyGasActiveFamilies P support S x, ∏ p ∈ F, weight p =
    ∑ p ∈ historyGasRows P support S x, weight p * historyGasPartition P support weight (S \ support p)), historyGasPartition, historyGasPartition, (by
    classical
    ext F
    rw [mem_historyGasFamilies, Finset.mem_filter, mem_historyGasFamilies]
    grind : historyGasFamilies P support (S.erase x) =
    (historyGasFamilies P support S).filter (fun F => ¬ ∃ p ∈ F, x ∈ support p))]
  rw [add_comm]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

end

section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def historyComparableEdge (U : Finset α) (a b) :=
  a ∈ U ∧ b ∈ U ∧ (a ≤ b ∨ b ≤ a)

def HistoryConnected (U) (a b : α) :=
  Relation.EqvGen (historyComparableEdge U) a b

def historyComponent (U : Finset α) (a : α) : Finset α := by
  classical
  exact U.filter (HistoryConnected U a)

omit [DecidableEq α] in
theorem mem_historyComponent {a b : α} :
    b ∈ historyComponent U a ↔ b ∈ U ∧ HistoryConnected U a b := by
  classical
  exact Finset.mem_filter

omit [DecidableEq α] in
theorem historyComponent_subset (U) (a : α) : historyComponent U a ⊆ U :=
  fun _ h => (mem_historyComponent.1 h).1

omit [DecidableEq α] in
theorem self_mem_historyComponent {a : α} (ha : a ∈ U) :
    a ∈ historyComponent U a := mem_historyComponent.2 ⟨ha, .refl _⟩

theorem historyComponent_eq_of_inter {a b : α}
    (h : (historyComponent U a ∩ historyComponent U b).Nonempty) :
    historyComponent U a = historyComponent U b := by
  obtain ⟨x, hx⟩ := h
  have hxa := Finset.mem_inter.1 hx
  have historyComponent_eq_of_connected (h : HistoryConnected U a b) : historyComponent U a = historyComponent U b := by
    ext x
    rw [mem_historyComponent, mem_historyComponent]
    constructor
    · rintro ⟨hx, hax⟩
      exact ⟨hx, .trans _ _ _ (.symm _ _ h) hax⟩
    · rintro ⟨hx, hbx⟩
      exact ⟨hx, .trans _ _ _ h hbx⟩
  apply historyComponent_eq_of_connected
  exact .trans _ _ _ (mem_historyComponent.1 hxa.1).2 (.symm _ _ (mem_historyComponent.1 hxa.2).2)

omit [DecidableEq α] in
theorem historyComponent_connected_lift {U : Finset α} {r a b : α}
    (h : HistoryConnected U a b) :
    HistoryConnected U r a → HistoryConnected (historyComponent U r) a b := by
  induction h with
  | rel a b hab =>
    intro hra
    apply Relation.EqvGen.rel
    exact ⟨mem_historyComponent.2 ⟨hab.1, hra⟩,
      mem_historyComponent.2 ⟨hab.2.1, .trans _ _ _ hra (.rel _ _ hab)⟩, hab.2.2⟩
  | refl a => intro _; exact .refl _
  | symm a b hab ih =>
    intro hrb
    exact .symm _ _ (ih (.trans _ _ _ hrb (.symm _ _ hab)))
  | trans a b c hab hbc ihab ihbc =>
    intro hra
    exact .trans _ _ _ (ihab hra) (ihbc (.trans _ _ _ hra hab))

def IsConnectedHistorySubset (U : Finset α) :=
  U.Nonempty ∧ ∀ a ∈ U, ∀ b ∈ U, HistoryConnected U a b

omit [DecidableEq α] in
theorem historyComponent_upper (hU : IsHistoryUpper S U) (r : α) :
    IsHistoryUpper S (historyComponent U r) := by
  use (historyComponent_subset U r).trans hU.1
  intro a ha b hb hab
  have haU := mem_historyComponent.1 ha
  have hbU := hU.2 a haU.1 b hb hab
  exact mem_historyComponent.2 ⟨hbU, .trans _ _ _ haU.2 (.rel _ _ ⟨haU.1, hbU, Or.inl hab⟩)⟩

def historyComponents (U : Finset α) := U.image (historyComponent U)

theorem mem_historyComponents {U P : Finset α} :
    P ∈ historyComponents U ↔ ∃ r ∈ U, historyComponent U r = P := Finset.mem_image

theorem historyComponents_connected {U P : Finset α} (hP : P ∈ historyComponents U) :
    IsConnectedHistorySubset P := by
  obtain ⟨r, hr, rfl⟩ := mem_historyComponents.1 hP
  use ⟨r, self_mem_historyComponent hr⟩
  intro a ha b hb
  have hra := (mem_historyComponent.1 ha).2
  exact historyComponent_connected_lift (.trans _ _ _ (.symm _ _ hra) (mem_historyComponent.1 hb).2) hra

theorem historyComponents_upper {S U P : Finset α} (hU : IsHistoryUpper S U)
    (hP : P ∈ historyComponents U) : IsHistoryUpper S P := by
  obtain ⟨r, _, rfl⟩ := mem_historyComponents.1 hP
  exact historyComponent_upper hU r

theorem historyComponents_pairwise_disjoint (U : Finset α) :
    ∀ P ∈ historyComponents U, ∀ Q ∈ historyComponents U, P ≠ Q → Disjoint P Q := by
  intro P hP Q hQ hpq
  have p := mem_historyComponents.1 hP
  have q := mem_historyComponents.1 hQ
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  grind [historyComponent_eq_of_inter]

theorem historyUpper_biUnion {F : Finset (Finset α)}
    (hF : ∀ P ∈ F, IsHistoryUpper S P) : IsHistoryUpper S (F.biUnion id) := by
  constructor
  · intro x hx
    obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.1 hx
    exact (hF P hP).1 hxP
  · intro x hx y hy hxy
    obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.1 hx
    exact Finset.mem_biUnion.2 ⟨P, hP, (hF P hP).2 x hxP y hy hxy⟩

theorem historyComponentWeight_biUnion (weight ρ t)
     (F : Finset (Finset α)) (hF : ∀ P ∈ F, IsHistoryUpper S P)
    (hdis : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q) :
    historyComponentWeight weight ρ t (F.biUnion id) = ∏ P ∈ F, historyComponentWeight weight ρ t P := by
  induction F using Finset.induction_on with
  | empty => simp [historyComponentWeight]
  | @insert P F hPF ih =>
    have hFin : ∀ Q ∈ F, IsHistoryUpper S Q := by grind
    have hPdis : Disjoint P (F.biUnion id) := by
      apply Finset.disjoint_left.2
      intro x hxP hxF
      obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.1 hxF
      exact Finset.disjoint_left.1 (by grind) hxP hxQ
    rw [Finset.biUnion_insert, id_eq, historyComponentWeight_union weight ρ t (historyUpper_disjoint_incomparable (by grind)
      (historyUpper_biUnion hFin) hPdis),
      Finset.prod_insert hPF, ih hFin (by grind)]

/-- The actual weight of an upper set is the product of its connected weights. -/
theorem historyComponentWeight_eq_component_prod (weight : α → ℝ) (ρ t)
     (hU : IsHistoryUpper S U) :
    historyComponentWeight weight ρ t U =
      ∏ P ∈ historyComponents U, historyComponentWeight weight ρ t P := Eq.trans (by
      rw [(by
        ext x
        rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨P, hP, hx⟩
          have historyComponents_subset : P ⊆ U := by
            obtain ⟨r, _, rfl⟩ := mem_historyComponents.1 hP
            exact historyComponent_subset U r
          exact historyComponents_subset hx
        · intro hx
          exact ⟨historyComponent U x, mem_historyComponents.2 (by tauto), self_mem_historyComponent hx⟩ : (historyComponents U).biUnion id = U)]) (historyComponentWeight_biUnion weight ρ t _
      (fun _ hP => historyComponents_upper hU hP) (historyComponents_pairwise_disjoint U))

def historyUpperPolymers (S : Finset α) : Finset (Finset α) := by
  classical
  exact (historyUpperSets S).filter IsConnectedHistorySubset

omit [DecidableEq α] in
theorem mem_historyUpperPolymers {S P : Finset α} :
    P ∈ historyUpperPolymers S ↔ IsHistoryUpper S P ∧ IsConnectedHistorySubset P := by
  classical
  simp [historyUpperPolymers, mem_historyUpperSets]

theorem historyUpperPolymer_support_nonempty {S P : Finset α} (hP : P ∈ historyUpperPolymers S) :
    (historyMaximalPieces P).Nonempty :=
  by
  obtain ⟨x, hx, hmax⟩ := P.exists_maximal ((mem_historyUpperPolymers.1 hP).2.1)
  refine ⟨x, mem_historyMaximalPieces.2 ⟨hx, ?_⟩⟩
  grind

theorem historyConnected_preserves_incomparable_part
    (hinc : IncomparableHistoryParts P Q) {a b : α} (h : HistoryConnected (P ∪ Q) a b) :
    a ∈ P ↔ b ∈ P := by
  induction h with
  | rel a b hab =>
    constructor
    · intro haP
      rcases Finset.mem_union.1 hab.2.1 with hbP | hbQ
      · tauto
      · exact hab.2.2.elim
          (fun hab => ((hinc a haP b hbQ).1 hab).elim)
          fun hba => ((hinc a haP b hbQ).2 hba).elim
    · intro hbP
      rcases Finset.mem_union.1 hab.1 with haP | haQ
      · tauto
      · exact hab.2.2.elim
          (fun hab => ((hinc b hbP a haQ).2 hab).elim)
          fun hba => ((hinc b hbP a haQ).1 hba).elim
  | refl a => rfl
  | symm a b hab ih => tauto
  | trans a b c hab hbc ihab ihbc => tauto

theorem historyComponent_incomparable_union
    (hinc : IncomparableHistoryParts P Q) (hP : IsConnectedHistorySubset P) {p : α} (hp : p ∈ P) :
    historyComponent (P ∪ Q) p = P := by
  ext x
  constructor
  · grind [historyConnected_preserves_incomparable_part, mem_historyComponent]
  · intro hx
    exact mem_historyComponent.2 ⟨Finset.mem_union_left _ hx,
      (Relation.EqvGen.mono
          (fun _ _ hab => ⟨Finset.subset_union_left hab.1, Finset.subset_union_left hab.2.1, hab.2.2⟩) p x (hP.2 p hp x hx))⟩

theorem historyGasFamily_component_at
    (hF : F ∈ historyGasFamilies (historyUpperPolymers S) historyMaximalPieces R)
     (hP : P ∈ F) {p : α} (hp : p ∈ P) :
    historyComponent (F.biUnion id) p = P := by
  have hupper : ∀ Q ∈ F, IsHistoryUpper S Q :=
    fun _ hQ => (mem_historyUpperPolymers.1 ((mem_historyGasFamilies.1 hF).1 hQ)).1
  have hdis : Disjoint P ((F.erase P).biUnion id) := by
    apply Finset.disjoint_left.2
    intro x hxP hxF
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.1 hxF
    have hQP := Finset.mem_erase.1 hQ
    have historyGasFamily_piece_disjoint : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q := by
      have hFP := mem_historyGasFamilies.1 hF
      intro P hP Q hQ hpq
      exact (historyUpper_disjoint_iff (mem_historyUpperPolymers.1 (hFP.1 hP)).1
        (mem_historyUpperPolymers.1 (hFP.1 hQ)).1).2 (hFP.2.1 P hP Q hQ hpq)
    exact Finset.disjoint_left.1 (historyGasFamily_piece_disjoint P hP Q hQP.2 hQP.1.symm) hxP hxQ
  have hUnion : F.biUnion id = P ∪ (F.erase P).biUnion id := by
    grind
  exact hUnion ▸ historyComponent_incomparable_union (historyUpper_disjoint_incomparable (by tauto)
    (by grind [historyUpper_biUnion]) hdis)
    (mem_historyUpperPolymers.1 ((mem_historyGasFamilies.1 hF).1 hP)).2 hp

def historyRestrictedUpperSets (S R : Finset α) : Finset (Finset α) := by
  classical
  exact (historyUpperSets S).filter (fun U => historyMaximalPieces U ⊆ R)

theorem mem_historyRestrictedUpperSets {S R U : Finset α} :
    U ∈ historyRestrictedUpperSets S R ↔ IsHistoryUpper S U ∧ historyMaximalPieces U ⊆ R := by
  classical
  simp [historyRestrictedUpperSets, mem_historyUpperSets]

def historyRestrictedUpperDensity (weight ρ t) (S R : Finset α) :=
  ∑ U ∈ historyRestrictedUpperSets S R, historyComponentWeight weight ρ t U

theorem historyComponents_subset {U P : Finset α} (hP : P ∈ historyComponents U) : P ⊆ U := by
  obtain ⟨r, _, rfl⟩ := mem_historyComponents.1 hP
  exact historyComponent_subset U r

theorem historyComponents_biUnion (U : Finset α) : (historyComponents U).biUnion id = U := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨P, hP, hx⟩
    exact historyComponents_subset hP hx
  · intro hx
    exact ⟨historyComponent U x, mem_historyComponents.2 (by tauto), self_mem_historyComponent hx⟩

/-- The actual restricted upper-set density equals the concrete finite component gas. -/
theorem historyRestrictedUpperDensity_eq_gas (weight ρ t) (S R : Finset α) :
    historyRestrictedUpperDensity weight ρ t S R =
      historyGasPartition (historyUpperPolymers S) historyMaximalPieces
        (historyComponentWeight weight ρ t) R := by
  apply Finset.sum_bij fun U _ => historyComponents U
  · intro U hU
    obtain ⟨hupper, hmax⟩ := mem_historyRestrictedUpperSets.1 hU
    have hcP := mem_historyGasFamilies.1 ((by
      rw [mem_historyGasFamilies]
      refine ⟨?_, ?_, ?_⟩
      · grind [mem_historyUpperPolymers, historyComponents_upper, historyComponents_connected]
      · intro P hP Q hQ hpq
        exact (historyUpper_disjoint_iff (historyComponents_upper hupper hP)
          (historyComponents_upper hupper hQ)).1 (historyComponents_pairwise_disjoint U P hP Q hQ hpq)
      · intro P hP
        obtain ⟨r, _, rfl⟩ := mem_historyComponents.1 hP
        exact historyUpper_maximal_subset (historyComponent_upper ⟨Finset.Subset.refl _,
          by tauto⟩ r) : historyComponents U ∈ historyGasFamilies (historyUpperPolymers S) historyMaximalPieces (historyMaximalPieces U)))
    exact mem_historyGasFamilies.2 (by tauto)
  · grind [historyComponents_biUnion]
  · intro F hF
    exact ⟨F.biUnion id, (by
      apply mem_historyRestrictedUpperSets.2
      use (historyUpper_biUnion fun _ hP => (mem_historyUpperPolymers.1 ((mem_historyGasFamilies.1 hF).1 hP)).1)
      intro x hx
      have hxU := mem_historyMaximalPieces.1 hx
      obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.1 hxU.1
      exact (mem_historyGasFamilies.1 hF).2.2 P hP (mem_historyMaximalPieces.2 (by grind))), (by
      ext P
      constructor
      · intro hP
        have p := mem_historyComponents.1 hP
        grind [historyGasFamily_component_at]
      · intro hP
        obtain ⟨p, hp⟩ := (mem_historyUpperPolymers.1 ((mem_historyGasFamilies.1 hF).1 hP)).2.1
        exact mem_historyComponents.2 ⟨p, by grind,
          historyGasFamily_component_at hF hP hp⟩)⟩
  grind [historyComponentWeight_eq_component_prod, mem_historyRestrictedUpperSets]

/-- Positivity of the actual upper-set density follows from its explicit connected-set activity sum. -/
theorem historyRestrictedUpperDensity_positive (weight ρ t) (S : Finset α)
    (hactivity : ∀ R x, x ∈ R →
      ∑ P ∈ historyGasRows (historyUpperPolymers S) historyMaximalPieces R x,
        |historyComponentWeight weight ρ t P| * 2 ^ ((historyMaximalPieces P).card - 1) ≤ 1 / 2) :
    ∀ R, 0 < historyRestrictedUpperDensity weight ρ t S R ∧ ∀ x ∈ R,
      historyRestrictedUpperDensity weight ρ t S (R.erase x) / 2 ≤ historyRestrictedUpperDensity weight ρ t S R ∧
      historyRestrictedUpperDensity weight ρ t S R ≤ 3 / 2 * historyRestrictedUpperDensity weight ρ t S (R.erase x) := by
  simp_rw [historyRestrictedUpperDensity_eq_gas]
  apply positive_deletion_recurrence _
    (historyGasRows (historyUpperPolymers S) historyMaximalPieces) historyMaximalPieces (historyComponentWeight weight ρ t) (historyGasPartition_empty (historyUpperPolymers S) historyMaximalPieces (historyComponentWeight weight ρ t) (fun _ hP => historyUpperPolymer_support_nonempty hP))
  · intro S x hx p hp
    exact (Finset.mem_filter.1 hp).2
  all_goals grind [historyGasPartition_deletion]
end

end NearlyMinimax
