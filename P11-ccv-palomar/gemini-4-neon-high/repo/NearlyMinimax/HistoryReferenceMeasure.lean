module

public import NearlyMinimax.HistoryShapes
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section ReferenceAndPrior
variable {J : Type*} [Fintype J] [LinearOrder J]

def historyShapeLength (dependent : J → J → Prop) (g : HistoryShape (fun a b => ¬ dependent a b)) : ℕ :=
  ∑ j : J, historyShapeMultiplicity dependent j g

theorem historyShapeLength_mk (dependent : J → J → Prop) (word : List J) :
    historyShapeLength dependent (Quotient.mk _ word) = word.length := by
  induction word with
  | nil => simp [historyShapeLength, historyShapeMultiplicity]
  | cons a word ih =>
    change (∑ j : J, (a :: word).count j) = word.length + 1
    have hc (j : J) : (a :: word).count j = word.count j + if j = a then 1 else 0 := by
      by_cases hja : j = a
      · subst j; simp
      · simp [hja, Ne.symm hja]
    simp_rw [hc]; rw [Finset.sum_add_distrib, show (∑ j : J, word.count j) = word.length from ih]; simp

def historyReferenceRho (Δ : ℕ) : ℝ := (1 / 2 : ℝ) ^ (Δ + 1)

theorem historyReferenceRho_pos (Δ : ℕ) : 0 < historyReferenceRho Δ := by unfold historyReferenceRho; positivity

def historyShapeReferenceWeight (dependent : J → J → Prop) (Δ : ℕ)
    (g : HistoryShape (fun a b => ¬ dependent a b)) : ℝ :=
  historyReferenceRho Δ ^ historyShapeLength dependent g

private theorem historyShapeReferenceWeight_summable (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) :
    Summable (historyShapeReferenceWeight dependent Δ) := by
  classical
  refine summable_of_sum_le (c := (4 / 3 : ℝ) ^ Fintype.card J) (fun _ => pow_nonneg (historyReferenceRho_pos Δ).le _) fun A => ?_
  let code := fun g => (fun j => historyShapeMultiplicity dependent j g)
  let C := A.image code
  let N := (∑ n ∈ C, ∑ j : J, n j) + 1
  have hrho : historyReferenceRho Δ * (2 : ℝ) ^ (Δ - 1) = 1 / 4 := by
    have hc : Δ + 1 = (Δ - 1) + 2 := by omega
    unfold historyReferenceRho; rw [hc, pow_add]
    calc _ = ((1 / 2 : ℝ) * 2) ^ (Δ - 1) * (1 / 2 : ℝ) ^ 2 := by rw [mul_pow]; ring
      _ = _ := by norm_num
  have hfib (n : J → ℕ) : (∑ g ∈ A.filter (fun g => code g = n), historyShapeReferenceWeight dependent Δ g) ≤ (1 / 4 : ℝ) ^ (∑ j : J, n j) := by
    have heq : (∑ g ∈ A.filter (fun g => code g = n), historyShapeReferenceWeight dependent Δ g) =
        ((A.filter (fun g => code g = n)).card : ℝ) * historyReferenceRho Δ ^ (∑ j : J, n j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun g hg => ?_
      unfold historyShapeReferenceWeight historyShapeLength
      rw [show (fun j => historyShapeMultiplicity dependent j g) = n from (Finset.mem_filter.1 hg).2]
    rw [heq]
    have hcard : (A.filter (fun g => code g = n)).card ≤ 2 ^ ((Δ - 1) * ∑ j : J, n j) := by
      obtain ⟨hfin, hle⟩ := historyMultiplicityShape_card_le_degree dependent hrefl hsymm Δ hlabels n
      let F := A.filter (fun g => code g = n)
      have hh := Nat.card_le_card_of_injective (f := fun g : F => (⟨g.val, fun j => congrFun (Finset.mem_filter.1 g.prop).2 j⟩ : HistoryMultiplicityShape dependent n))
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : HistoryMultiplicityShape dependent n → _) h)
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hh; exact hh.trans hle
    exact (mul_le_mul_of_nonneg_right (show ((A.filter (fun g => code g = n)).card : ℝ) ≤ (2 : ℝ) ^ ((Δ - 1) * ∑ j : J, n j) by exact_mod_cast hcard) (pow_nonneg (historyReferenceRho_pos Δ).le _)).trans_eq
      (by rw [pow_mul, ← mul_pow, mul_comm ((2 : ℝ) ^ (Δ - 1)), hrho])
  have hbox : C ⊆ Fintype.piFinset (fun _ : J => Finset.range N) := fun n hn => Fintype.mem_piFinset.2 fun j => by
    have h1 : n j ≤ ∑ i : J, n i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : (∑ j : J, n j) ≤ ∑ m ∈ C, ∑ j : J, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn
    exact Finset.mem_range.2 (by dsimp [N]; omega)
  calc (∑ g ∈ A, historyShapeReferenceWeight dependent Δ g)
      = ∑ n ∈ C, ∑ g ∈ A.filter (fun g => code g = n), historyShapeReferenceWeight dependent Δ g :=
        (Finset.sum_fiberwise_of_maps_to (fun _ hg => Finset.mem_image_of_mem code hg) _).symm
    _ ≤ ∑ n ∈ C, (1 / 4 : ℝ) ^ (∑ j : J, n j) := Finset.sum_le_sum fun n _ => hfib n
    _ ≤ ∑ n ∈ Fintype.piFinset (fun _ : J => Finset.range N), (1 / 4 : ℝ) ^ (∑ j : J, n j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hbox fun _ _ _ => by positivity
    _ = ∏ _j : J, ∑ r ∈ Finset.range N, (1 / 4 : ℝ) ^ r := by
        simp_rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.sum_prod_piFinset (Finset.range N) (fun _ r => (1 / 4 : ℝ) ^ r)
    _ ≤ ∏ _j : J, (4 / 3 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => by
        have hh := history_finite_geom_sum_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) N
        norm_num at hh ⊢; exact hh
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

instance historyShape_measurableSpace (independent : J → J → Prop) : MeasurableSpace (HistoryShape independent) := ⊤

abbrev HistoryMarked (dependent : J → J → Prop) (E : Type*) :=
  Σ g : HistoryShape (fun a b => ¬ dependent a b), Fin (historyShapeLength dependent g) → E

theorem historyMarked_measurable_mk (dependent : J → J → Prop) {E : Type*} [MeasurableSpace E]
    (g : HistoryShape (fun a b => ¬ dependent a b)) :
    Measurable (fun marks : Fin (historyShapeLength dependent g) → E => (⟨g, marks⟩ : HistoryMarked dependent E)) :=
  Measurable.of_le_map (iInf_le _ g)

theorem historySigma_measurable_iff {I : Type*} {X : I → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] (f : Sigma X → Y) :
    Measurable f ↔ ∀ i, Measurable (fun x => f ⟨i, x⟩) :=
  ⟨fun hf i => hf.comp (Measurable.of_le_map (iInf_le _ i)),
   fun hf _ hs => MeasurableSpace.measurableSet_iInf.2 fun i => hf i hs⟩

theorem historySigma_borelSpace {I : Type*} [Countable I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] :
    BorelSpace (Sigma X) := by
  constructor; apply le_antisymm
  · intro s hs
    have hsec : ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) := MeasurableSpace.measurableSet_iInf.1 hs
    let : MeasurableSpace (Sigma X) := borel (Sigma X); let : BorelSpace (Sigma X) := ⟨rfl⟩
    rw [show s = ⋃ i, Sigma.mk i '' (Sigma.mk i ⁻¹' s) by ext x; exact ⟨fun hx => Set.mem_iUnion.2 ⟨x.1, x.2, hx, rfl⟩,
      fun hx => let ⟨_, _, hy, he⟩ := Set.mem_iUnion.1 hx; he ▸ hy⟩]
    exact MeasurableSet.iUnion fun i => (Topology.IsClosedEmbedding.sigmaMk (i := i)).measurableEmbedding.measurableSet_image' (hsec i)
  · exact MeasurableSpace.generateFrom_le fun s hs => MeasurableSpace.measurableSet_iInf.2 fun i => (hs.preimage continuous_sigmaMk).measurableSet

def historySigmaProdMeasurableEquiv {I : Type*} [Countable I] (X : I → Type*) (Y : Type*)
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [MeasurableSpace Y] [StandardBorelSpace Y] : (Sigma X) × Y ≃ᵐ Sigma (fun i => X i × Y) := by
  let := fun i => upgradeStandardBorel (X i)
  let := upgradeStandardBorel Y
  let : BorelSpace (Sigma X) := historySigma_borelSpace
  let : BorelSpace (Sigma (fun i => X i × Y)) := historySigma_borelSpace
  exact (Homeomorph.sigmaProdDistrib (X := X) (Y := Y)).toMeasurableEquiv

theorem historyShapeLength_out (dependent : J → J → Prop) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    historyShapeLength dependent g = g.out.length := by
  have hh := congrArg (historyShapeLength dependent) (Quotient.out_eq g); rw [historyShapeLength_mk] at hh; exact hh.symm

def historyShapeCanonicalLabels (dependent : J → J → Prop) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    Fin (historyShapeLength dependent g) → J :=
  fun i => g.out.get (Fin.cast (historyShapeLength_out dependent g) i)

def historyMarkedRawState (dependent : J → J → Prop) {E X : Type*} (update : J → E → X → X) (initial : X)
    (h : HistoryMarked dependent E) : X :=
  (List.ofFn (fun i : Fin (historyShapeLength dependent h.1) => i)).foldl
    (fun state i => update (historyShapeCanonicalLabels dependent h.1 i) (h.2 i) state) initial

theorem historyMarkedRawState_measurable (dependent : J → J → Prop) {E X : Type*}
    [MeasurableSpace E] [MeasurableSpace X] (update : J → E → X → X)
    (hu : ∀ j, Measurable (fun ex : E × X => update j ex.1 ex.2)) (initial : X) :
    Measurable (historyMarkedRawState dependent update initial) := by
  have hfold : ∀ {n : ℕ} (labels : Fin n → J) (indices : List (Fin n)) (f : (Fin n → E) → X),
      Measurable f → Measurable (fun marks => indices.foldl (fun state i => update (labels i) (marks i) state) (f marks)) := by
    intro n labels indices; induction indices with
    | nil => intro _ hf; exact hf
    | cons i is ih => intro f hf; exact ih _ ((hu (labels i)).comp ((measurable_pi_apply i).prodMk hf))
  exact (historySigma_measurable_iff _).2 fun g => hfold (historyShapeCanonicalLabels dependent g) (List.ofFn fun i : Fin (historyShapeLength dependent g) => i) (fun _ => initial) measurable_const

def historyMarkedReferenceRaw (dependent : J → J → Prop) (Δ : ℕ) {E : Type*} [MeasurableSpace E]
    (π : Measure E) : Measure (HistoryMarked dependent E) :=
  Measure.sum fun g => ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) •
    Measure.map (Sigma.mk g) (Measure.pi fun _ : Fin (historyShapeLength dependent g) => π)

theorem historyMarkedReferenceRaw_univ (dependent : J → J → Prop) (Δ : ℕ) {E : Type*}
    [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π] :
    historyMarkedReferenceRaw dependent Δ π Set.univ = ∑' g, ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) := by
  unfold historyMarkedReferenceRaw; rw [Measure.sum_apply _ MeasurableSet.univ]; congr 1; funext g
  rw [Measure.smul_apply, Measure.map_apply (historyMarked_measurable_mk dependent g) MeasurableSet.univ]; simp

theorem historyMarkedReferenceRaw_univ_one_le (dependent : J → J → Prop) (Δ : ℕ) {E : Type*}
    [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π] :
    1 ≤ historyMarkedReferenceRaw dependent Δ π Set.univ := by
  rw [historyMarkedReferenceRaw_univ]
  let empty : HistoryShape (fun a b => ¬ dependent a b) := Quotient.mk _ []
  have he : ENNReal.ofReal (historyShapeReferenceWeight dependent Δ empty) = 1 := by simp [empty, historyShapeReferenceWeight, historyShapeLength_mk]
  rw [← he]; exact ENNReal.le_tsum (f := fun g => ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g)) empty

theorem historyMarkedReferenceRaw_finite (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    {E : Type*} [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π] :
    IsFiniteMeasure (historyMarkedReferenceRaw dependent Δ π) :=
  ⟨by rw [historyMarkedReferenceRaw_univ]; exact (historyShapeReferenceWeight_summable dependent hrefl hsymm Δ hΔ hlabels).tsum_ofReal_lt_top⟩

def historyMarkedReference (dependent : J → J → Prop) (Δ : ℕ) {E : Type*} [MeasurableSpace E]
    (π : Measure E) : Measure (HistoryMarked dependent E) :=
  (historyMarkedReferenceRaw dependent Δ π Set.univ)⁻¹ • historyMarkedReferenceRaw dependent Δ π

theorem historyMarkedReference_probability (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    {E : Type*} [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (historyMarkedReference dependent Δ π) := by
  let _ := historyMarkedReferenceRaw_finite dependent hrefl hsymm Δ hΔ hlabels π
  have hpos : historyMarkedReferenceRaw dependent Δ π Set.univ ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (historyMarkedReferenceRaw_univ_one_le dependent Δ π))
  exact ⟨by unfold historyMarkedReference; rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)⟩

theorem historyMarkedReference_integral_le_of_fiber_bound (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    {E : Type*} [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π]
    (F : HistoryMarked dependent E → ℝ) (hF : Measurable F) (R C : ℝ) (hbound : ∀ h, |F h| ≤ R)
    (hconditional : ∀ g, (∫ marks, F ⟨g, marks⟩ ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)) ≤ C) :
    (∫ h, F h ∂historyMarkedReference dependent Δ π) ≤ C := by
  let μ := historyMarkedReferenceRaw dependent Δ π
  let _ := historyMarkedReferenceRaw_finite dependent hrefl hsymm Δ hΔ hlabels π
  let _ := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  have hi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable R (Eventually.of_forall fun h => by simpa only [Real.norm_eq_abs] using hbound h)
  have hc : Integrable (fun _ : HistoryMarked dependent E => C) μ := integrable_const C
  have hr : (∫ h, F h ∂μ) ≤ ∫ _ : HistoryMarked dependent E, C ∂μ := by
    change (∫ h, F h ∂Measure.sum _) ≤ ∫ _ : HistoryMarked dependent E, C ∂Measure.sum _
    rw [integral_sum_measure hi, integral_sum_measure hc]
    refine Summable.tsum_le_tsum (fun g => ?_) (hasSum_integral_measure hi).summable (hasSum_integral_measure hc).summable
    rw [integral_smul_measure, integral_smul_measure,
      integral_map (historyMarked_measurable_mk dependent g).aemeasurable hF.aestronglyMeasurable,
      integral_map (historyMarked_measurable_mk dependent g).aemeasurable measurable_const.aestronglyMeasurable]
    simp only [smul_eq_mul]; simpa using mul_le_mul_of_nonneg_left (hconditional g) ENNReal.toReal_nonneg
  have he : (∫ h, F h ∂historyMarkedReference dependent Δ π) ≤ ∫ _ : HistoryMarked dependent E, C ∂historyMarkedReference dependent Δ π := by
    unfold historyMarkedReference; rw [integral_smul_measure, integral_smul_measure]
    exact mul_le_mul_of_nonneg_left hr ENNReal.toReal_nonneg
  simpa using he

def historyMarkedPieceWeight (dependent : J → J → Prop) {E : Type*} (a : E → ℝ)
    (h : HistoryMarked dependent E) (x : WordHeapPiece h.1.out dependent) : ℝ :=
  a (h.2 (Fin.cast (historyShapeLength_out dependent h.1).symm x.position))

def historyMarkedDensity (dependent : J → J → Prop) (ρ t : ℝ) {E : Type*} (a : E → ℝ)
    (h : HistoryMarked dependent E) : ℝ :=
  historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ Finset.univ t

theorem historyMarkedSubdensity_fiber_measurable (dependent : J → J → Prop) (ρ t : ℝ) {E : Type*}
    [MeasurableSpace E] (a : E → ℝ) (ha : Measurable a)
    (g : HistoryShape (fun i j => ¬ dependent i j)) (S : Finset (WordHeapPiece g.out dependent)) :
    Measurable (fun marks : Fin (historyShapeLength dependent g) → E =>
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ S t) := by
  classical
  simp_rw [historyScaledUpperDensity_eq_components, historyComponentWeight]
  change Measurable (fun marks : Fin (historyShapeLength dependent g) → E =>
    ∑ U ∈ historyUpperSets S, (t / ρ) ^ U.card * historyOrderVolume U * ∏ x ∈ U,
      a (marks (Fin.cast (historyShapeLength_out dependent g).symm x.position)))
  apply Finset.measurable_fun_sum _; intro U _; apply Measurable.const_mul; apply Finset.measurable_fun_prod _; intro x _
  exact ha.comp (measurable_pi_apply _)

theorem historyMarkedDensity_measurable (dependent : J → J → Prop) (ρ t : ℝ) {E : Type*}
    [MeasurableSpace E] (a : E → ℝ) (ha : Measurable a) :
    Measurable (historyMarkedDensity dependent ρ t a) :=
  (historySigma_measurable_iff _).2 fun g => historyMarkedSubdensity_fiber_measurable dependent ρ t a ha g Finset.univ

theorem historyMarkedDensity_bounds (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (ρ t B : ℝ) (hρ : 0 < ρ) (ht : 0 ≤ t) (hB : 0 ≤ B)
    {E : Type*} (a : E → ℝ) (ha : ∀ e, |a e| ≤ B)
    (hsmall : t * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) (h : HistoryMarked dependent E) :
    (1 / 2 : ℝ) ^ Fintype.card J ≤ historyMarkedDensity dependent ρ t a h ∧
      historyMarkedDensity dependent ρ t a h ≤ (3 / 2 : ℝ) ^ Fintype.card J :=
  wordHeap_density_bounds h.1.out dependent hrefl hsymm Δ hlabels (historyMarkedPieceWeight dependent a h) ρ t B hρ ht hB (fun _ => ha _) hsmall

@[simp] theorem historyMarkedDensity_zero (dependent : J → J → Prop) (ρ : ℝ) {E : Type*}
    (a : E → ℝ) (h : HistoryMarked dependent E) : historyMarkedDensity dependent ρ 0 a h = 1 := by
  unfold historyMarkedDensity historyScaledUpperDensity; exact historyUpperDensity_at_zero _ _

def historyMarkedFiberPrior (dependent : J → J → Prop) (Δ : ℕ) (t : ℝ) {E : Type*}
    [MeasurableSpace E] (π : Measure E) (a : E → ℝ) (g : HistoryShape (fun i j => ¬ dependent i j)) :
    Measure (Fin (historyShapeLength dependent g) → E) :=
  (Measure.pi (fun _ => π)).withDensity fun marks => ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a ⟨g, marks⟩)

def historyMarkedPriorRaw (dependent : J → J → Prop) (Δ : ℕ) (t : ℝ) {E : Type*}
    [MeasurableSpace E] (π : Measure E) (a : E → ℝ) : Measure (HistoryMarked dependent E) :=
  Measure.sum fun g => ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) •
    Measure.map (Sigma.mk g) (historyMarkedFiberPrior dependent Δ t π a g)

def historyMarkedPrior (dependent : J → J → Prop) (Δ : ℕ) (t : ℝ) {E : Type*}
    [MeasurableSpace E] (π : Measure E) (a : E → ℝ) : Measure (HistoryMarked dependent E) :=
  (historyMarkedReferenceRaw dependent Δ π Set.univ)⁻¹ • historyMarkedPriorRaw dependent Δ t π a

theorem historyMarkedPrior_probability (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (t B : ℝ) (ht : 0 ≤ t) (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E]
    (π : Measure E) [IsProbabilityMeasure π] (a : E → ℝ) (ha : Integrable a π)
    (hcenter : ∫ e, a e ∂π = 0) (habound : ∀ e, |a e| ≤ B)
    (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) :
    IsProbabilityMeasure (historyMarkedPrior dependent Δ t π a) := by
  classical
  let _ := historyMarkedReferenceRaw_finite dependent hrefl hsymm Δ hΔ hlabels π
  have hfib (g : HistoryShape (fun i j => ¬ dependent i j)) : IsProbabilityMeasure (historyMarkedFiberPrior dependent Δ t π a g) := by
    let idx (x : WordHeapPiece g.out dependent) : Fin (historyShapeLength dependent g) := Fin.cast (historyShapeLength_out dependent g).symm x.position
    have hi_idx : Function.Injective idx := fun _ _ h => WordHeapPiece.ext (Fin.cast_injective _ h)
    have hprod_int (P : Finset (WordHeapPiece g.out dependent)) :
        Integrable (fun marks : Fin (historyShapeLength dependent g) → E => ∏ x ∈ P, a (marks (idx x))) (Measure.pi fun _ => π) := by
      have hp := Integrable.fintype_prod (μ := fun _ : Fin (historyShapeLength dependent g) => π)
        (f := fun i e => if i ∈ P.image idx then a e else 1) fun i => by by_cases h : i ∈ P.image idx <;> simp [h, ha]
      simpa only [Finset.prod_ite_mem_eq, Finset.prod_image hi_idx.injOn] using hp
    have hprod_val (P : Finset (WordHeapPiece g.out dependent)) :
        (∫ marks : Fin (historyShapeLength dependent g) → E, ∏ x ∈ P, a (marks (idx x)) ∂Measure.pi fun _ => π) = ∏ _x ∈ P, ∫ e, a e ∂π := by
      have h1 (marks : Fin (historyShapeLength dependent g) → E) : (∏ x ∈ P, a (marks (idx x))) = ∏ i, if i ∈ P.image idx then a (marks i) else 1 := by
        rw [Finset.prod_ite_mem_eq, Finset.prod_image hi_idx.injOn]
      simp_rw [h1]; rw [integral_fintype_prod_eq_prod (fun (i : Fin (historyShapeLength dependent g)) e => if i ∈ P.image idx then a e else 1)]
      have h2 : (∏ i : Fin (historyShapeLength dependent g), ∫ e, (if i ∈ P.image idx then a e else 1) ∂π) =
          ∏ i : Fin (historyShapeLength dependent g), if i ∈ P.image idx then ∫ e, a e ∂π else 1 :=
        Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ P.image idx <;> simp [h]
      rw [h2, Finset.prod_ite_mem_eq, Finset.prod_image hi_idx.injOn]
    have he : (∫ marks, historyMarkedDensity dependent (historyReferenceRho Δ) t a ⟨g, marks⟩ ∂Measure.pi fun _ => π) = 1 := by
      unfold historyMarkedDensity; simp_rw [historyScaledUpperDensity_eq_components, historyComponentWeight]
      change (∫ marks, ∑ P ∈ historyUpperSets (Finset.univ : Finset (WordHeapPiece g.out dependent)),
        (t / historyReferenceRho Δ) ^ P.card * historyOrderVolume P * ∏ x ∈ P, a (marks (idx x)) ∂Measure.pi fun _ => π) = 1
      rw [integral_finsetSum _ fun P _ => (hprod_int P).const_mul _]
      simp_rw [integral_const_mul, hprod_val, hcenter]
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro P _ hne; rw [Finset.prod_const]; simp [zero_pow (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hne))]
      · intro h; exact (h (mem_historyUpperSets.2 ⟨Finset.empty_subset _, by simp⟩)).elim
    refine ⟨?_⟩; unfold historyMarkedFiberPrior
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one he) (Eventually.of_forall fun marks =>
        (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans (historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels _ t B (historyReferenceRho_pos Δ) ht hB a habound hsmall ⟨g, marks⟩).1), he]
    simp
  have huniv : historyMarkedPriorRaw dependent Δ t π a Set.univ = historyMarkedReferenceRaw dependent Δ π Set.univ := by
    rw [historyMarkedReferenceRaw_univ]; unfold historyMarkedPriorRaw; rw [Measure.sum_apply _ MeasurableSet.univ]
    congr 1; funext g; let _ := hfib g
    rw [Measure.smul_apply, Measure.map_apply (historyMarked_measurable_mk dependent g) MeasurableSet.univ]; simp
  have hn : historyMarkedReferenceRaw dependent Δ π Set.univ ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (historyMarkedReferenceRaw_univ_one_le dependent Δ π))
  exact ⟨by unfold historyMarkedPrior; rw [Measure.smul_apply, huniv, smul_eq_mul]; exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)⟩

theorem historyMarkedPrior_eq_withDensity (dependent : J → J → Prop) (Δ : ℕ) (t : ℝ)
    {E : Type*} [MeasurableSpace E] (π : Measure E) (a : E → ℝ) (ha : Measurable a) :
    historyMarkedPrior dependent Δ t π a =
      (historyMarkedReference dependent Δ π).withDensity
        fun h => ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a h) := by
  let p : HistoryMarked dependent E → ℝ≥0∞ := fun h => ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a h)
  have hp : Measurable p := (historyMarkedDensity_measurable dependent _ t a ha).ennreal_ofReal
  have hmap (g : HistoryShape (fun a b => ¬ dependent a b)) :
      Measure.map (Sigma.mk g) (historyMarkedFiberPrior dependent Δ t π a g) =
        (Measure.map (Sigma.mk g) (Measure.pi fun _ : Fin (historyShapeLength dependent g) => π)).withDensity p := by
    ext s hs
    unfold historyMarkedFiberPrior
    rw [Measure.map_apply (historyMarked_measurable_mk dependent g) hs, withDensity_apply _ (hs.preimage (historyMarked_measurable_mk dependent g)),
      withDensity_apply _ hs, Measure.restrict_map (historyMarked_measurable_mk dependent g) hs,
      lintegral_map hp (historyMarked_measurable_mk dependent g)]
  unfold historyMarkedPrior historyMarkedReference historyMarkedPriorRaw historyMarkedReferenceRaw
  rw [withDensity_smul_measure, withDensity_sum]; congr 1; congr 1; funext g
  rw [withDensity_smul_measure, hmap]

end ReferenceAndPrior

section TransportAndAppend

def historyShapeAppend {J : Type*} (dependent : J → J → Prop) (j : J) :
    HistoryShape (fun a b => ¬ dependent a b) → HistoryShape (fun a b => ¬ dependent a b) :=
  Quotient.lift (fun word => Quotient.mk _ (word ++ [j])) fun _ _ h => Quotient.sound <| by
    induction h with
    | rel _ _ h => cases h with | swap before after x y hxy => simpa only [List.append_assoc, List.cons_append] using .rel _ _ (.swap before (after ++ [j]) x y hxy)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem historyShapeAppend_injective {J : Type*} [DecidableEq J] (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) :
    Function.Injective (historyShapeAppend dependent j) := by
  intro g h heq; induction g using Quotient.inductionOn; rename_i u; induction h using Quotient.inductionOn; rename_i v
  refine Quotient.sound (historyShapeRelation_of_pair_projections hrefl hsymm fun i k hik => ?_)
  have hc := congrArg (fun s => historyShapePairCode dependent hrefl hsymm s ⟨(i, k), hik⟩) heq
  change historyPairProjection i k (u ++ [j]) = historyPairProjection i k (v ++ [j]) at hc
  unfold historyPairProjection at hc ⊢; rw [List.filter_append, List.filter_append] at hc; exact List.append_cancel_right hc

@[simp] theorem historyShapeLength_append {J : Type*} [Fintype J] [LinearOrder J] (dependent : J → J → Prop) (j : J)
    (g : HistoryShape (fun a b => ¬ dependent a b)) :
    historyShapeLength dependent (historyShapeAppend dependent j g) = historyShapeLength dependent g + 1 := by
  induction g using Quotient.inductionOn; rename_i w
  change historyShapeLength dependent (Quotient.mk _ (w ++ [j])) = historyShapeLength dependent (Quotient.mk _ w) + 1
  rw [historyShapeLength_mk, historyShapeLength_mk]; simp

theorem historyShapeReferenceWeight_append {J : Type*} [Fintype J] [LinearOrder J] (dependent : J → J → Prop)
    (Δ : ℕ) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    historyShapeReferenceWeight dependent Δ (historyShapeAppend dependent j g) =
      historyReferenceRho Δ * historyShapeReferenceWeight dependent Δ g := by
  unfold historyShapeReferenceWeight; rw [historyShapeLength_append, pow_succ, mul_comm]

theorem historyMaximalPieces_orderEmbedding_map {A B : Type*} [PartialOrder A] [PartialOrder B] [DecidableEq A] [DecidableEq B]
    (f : A ↪o B) (S : Finset A) :
    historyMaximalPieces (S.map f.toEmbedding) = (historyMaximalPieces S).map f.toEmbedding := by
  classical
  ext b; constructor
  · intro hb; obtain ⟨hb, hm⟩ := mem_historyMaximalPieces.1 hb; obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hb
    exact Finset.mem_map.2 ⟨x, mem_historyMaximalPieces.2 ⟨hx, fun y hy hxy => f.injective (hm (f y) (Finset.mem_map.2 ⟨y, hy, rfl⟩) (f.monotone hxy))⟩, rfl⟩
  · intro hb; obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hb; obtain ⟨hx, hm⟩ := mem_historyMaximalPieces.1 hx
    exact mem_historyMaximalPieces.2 ⟨Finset.mem_map.2 ⟨x, hx, rfl⟩, fun c hc hxc => let ⟨y, hy, hye⟩ := Finset.mem_map.1 hc; hye ▸ congrArg f (hm y hy (f.le_iff_le.1 (hye ▸ hxc)))⟩

theorem historyScaledUpperDensity_orderEmbedding_map {A B : Type*} [PartialOrder A] [PartialOrder B] [DecidableEq A] [DecidableEq B]
    (f : A ↪o B) (weight : B → ℝ) (ρ : ℝ) (S : Finset A) (t : ℝ) :
    historyScaledUpperDensity weight ρ (S.map f.toEmbedding) t = historyScaledUpperDensity (weight ∘ f) ρ S t := by
  have hdel : ∀ (w : B → ℝ) (k : ℕ) (S : Finset A), historyDeletionCoefficient w k (S.map f.toEmbedding) = historyDeletionCoefficient (w ∘ f) k S := by
    intro w k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro S; rw [historyDeletionCoefficient_succ, historyDeletionCoefficient_succ, historyMaximalPieces_orderEmbedding_map, Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ => by rw [← Finset.map_erase, ih]; rfl
  unfold historyScaledUpperDensity
  rw [historyUpperDensity_eq_deletionPolynomial, historyUpperDensity_eq_deletionPolynomial]
  unfold historyDeletionPolynomial; rw [Finset.card_map]
  exact Finset.sum_congr rfl fun k _ => congrArg (fun c => _ * c) (hdel (fun x => weight x / ρ) k S)

private theorem wordHeap_le_iff_pos {J : Type*} (word : List J) (dependent : J → J → Prop) (x y : WordHeapPiece word dependent) :
    x ≤ y ↔ Relation.ReflTransGen (fun p q : Fin word.length => p < q ∧ dependent (word.get p) (word.get q)) x.position y.position := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with | refl => exact .refl | tail _ hstep ih => exact ih.tail hstep
  · have hlift : ∀ {p q : Fin word.length}, Relation.ReflTransGen (fun p q => p < q ∧ dependent (word.get p) (word.get q)) p q →
        (⟨p⟩ : WordHeapPiece word dependent) ≤ ⟨q⟩ := by
      intro p q hpq; induction hpq with | refl => exact .refl | tail _ hstep ih => exact ih.tail hstep
    cases x; cases y; exact hlift h

theorem historyShapeRelation_heapIso' {J : Type*} (dependent : J → J → Prop)
    (hsymm : ∀ ⦃a b⦄, dependent a b → dependent b a)
    {u v : List J} (h : Relation.EqvGen (IndependentHistoryExchange (fun a b => ¬ dependent a b)) u v) :
    ∃ e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent, ∀ x, wordHeapLabel (e x) = wordHeapLabel x := by
  have hswap {n : ℕ} (labels : Fin n → J) (i j : Fin n) (hij : i.val + 1 = j.val)
      (hind : ¬ dependent (labels i) (labels j)) (x y : Fin n) (hxy : x < y ∧ dependent (labels x) (labels y)) :
      Equiv.swap i j x < Equiv.swap i j y := by
    have hlt : x.val < y.val := hxy.1
    by_cases hxi : x = i
    · subst x; by_cases hyj : y = j; · subst y; exact (hind hxy.2).elim
      · have hyi : y ≠ i := fun he => by subst y; simp at hlt
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyi hyj]; change j.val < y.val; have := Fin.val_ne_iff.2 hyj; omega
    · by_cases hxj : x = j
      · subst x; have hyi : y ≠ i := fun he => by subst y; omega
        have hyj : y ≠ j := fun he => by subst y; simp at hlt
        simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyi hyj]; change i.val < y.val; omega
      · by_cases hyi : y = i
        · subst y; simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxi hxj]; change x.val < j.val; omega
        · by_cases hyj : y = j
          · subst y; simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxi hxj]; change x.val < i.val; have := Fin.val_ne_iff.2 hxi; omega
          · simpa only [Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne hyi hyj] using hxy.1
  induction h with
  | rel u v h =>
    cases h with
    | swap before after a b hind =>
      let w := before ++ a :: b :: after; let w' := before ++ b :: a :: after
      have hlen : w.length = w'.length := by simp [w, w']
      let i : Fin w.length := ⟨before.length, by simp [w]⟩
      let j : Fin w.length := ⟨before.length + 1, by simp [w]⟩
      let σ : Fin w.length ≃ Fin w'.length := (Equiv.swap i j).trans (finCongr hlen)
      have hget (p : Fin w.length) : w'.get (σ p) = w.get p := by
        simp only [σ, Equiv.trans_apply, finCongr_apply, List.get_eq_getElem, Fin.val_cast]
        by_cases hpi : p = i
        · subst p; simp only [Equiv.swap_apply_left, w, w', j, i]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]; simp
        · by_cases hpj : p = j
          · subst p; simp only [Equiv.swap_apply_right, w, w', j, i]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hpi hpj]
            have hni : p.val ≠ before.length := fun h => hpi (Fin.ext h)
            have hnj : p.val ≠ before.length + 1 := fun h => hpj (Fin.ext h)
            by_cases hlt : p.val < before.length
            · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hk : p.val - before.length ≥ 2 := by omega
              obtain ⟨k, hk'⟩ : ∃ k, p.val - before.length = k + 2 := ⟨p.val - before.length - 2, by omega⟩
              simp [hk']
      have hind' : ¬ dependent (w.get i) (w.get j) := by
        have hi : w.get i = a := by simp [w, i, List.get_eq_getElem]
        have hj : w.get j = b := by simp [w, j, List.get_eq_getElem, List.getElem_append_right (by omega : before.length ≤ before.length + 1)]
        rwa [hi, hj]
      have hstep (x y : Fin w.length) : (x < y ∧ dependent (w.get x) (w.get y)) ↔ (σ x < σ y ∧ dependent (w'.get (σ x)) (w'.get (σ y))) := by
        rw [hget x, hget y]; refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
        · simpa [σ] using hswap w.get i j rfl hind' x y h
        · have hind'' : ¬ dependent ((w.get ∘ Equiv.swap i j) i) ((w.get ∘ Equiv.swap i j) j) := by
            simp only [Function.comp_def, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact fun hd => hind' (hsymm hd)
          have h1 := hswap (w.get ∘ Equiv.swap i j) i j rfl hind'' (Equiv.swap i j x) (Equiv.swap i j y)
            ⟨by simpa [σ] using h.1, by simpa only [Function.comp_def, Equiv.swap_apply_self] using h.2⟩
          simpa only [Equiv.swap_apply_self] using h1
      refine ⟨⟨⟨fun x => ⟨σ x.position⟩, fun x => ⟨σ.symm x.position⟩,
          fun x => WordHeapPiece.ext (σ.symm_apply_apply _), fun x => WordHeapPiece.ext (σ.apply_symm_apply _)⟩, ?_⟩,
        fun x => hget x.position⟩
      intro x y; rw [wordHeap_le_iff_pos, wordHeap_le_iff_pos]
      refine ⟨fun hr => ?_, fun hr => Relation.ReflTransGen.lift σ (fun a b h => (hstep a b).1 h) _ _ hr⟩
      have hback : ∀ a b : Fin w'.length, (a < b ∧ dependent (w'.get a) (w'.get b)) →
          σ.symm a < σ.symm b ∧ dependent (w.get (σ.symm a)) (w.get (σ.symm b)) :=
        fun a b h => (hstep (σ.symm a) (σ.symm b)).2 (by rw [σ.apply_symm_apply, σ.apply_symm_apply]; exact h)
      have hl : Relation.ReflTransGen (fun p q => p < q ∧ dependent (w.get p) (w.get q)) (σ.symm (σ x.position)) (σ.symm (σ y.position)) :=
        Relation.ReflTransGen.lift σ.symm (fun a b h => hback a b h) _ _ hr
      simpa only [σ.symm_apply_apply] using hl
  | refl _ => exact ⟨OrderIso.refl _, fun _ => rfl⟩
  | symm _ _ _ ih => obtain ⟨e, he⟩ := ih; exact ⟨e.symm, fun x => by simpa only [e.apply_symm_apply] using (he (e.symm x)).symm⟩
  | trans _ _ _ _ _ ih1 ih2 => obtain ⟨e1, h1⟩ := ih1; obtain ⟨e2, h2⟩ := ih2; exact ⟨e1.trans e2, fun x => (h2 (e1 x)).trans (h1 x)⟩

def historyHeapCoordinateEquiv {J : Type*} {u v : List J} {dependent : J → J → Prop}
    (e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent) : Fin u.length ≃ Fin v.length :=
  ⟨fun i => (e ⟨i⟩).position, fun j => (e.symm ⟨j⟩).position,
   fun i => congrArg WordHeapPiece.position (e.symm_apply_apply ⟨i⟩),
   fun j => congrArg WordHeapPiece.position (e.apply_symm_apply ⟨j⟩)⟩

def historyHeapMarkEquiv {J : Type*} {u v : List J} {dependent : J → J → Prop}
    (e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent) {E : Type*} [MeasurableSpace E] :
    (Fin u.length → E) ≃ᵐ (Fin v.length → E) :=
  MeasurableEquiv.piCongrLeft (fun _ => E) (historyHeapCoordinateEquiv e)

@[simp] theorem historyHeapMarkEquiv_position {J : Type*} {u v : List J} {dependent : J → J → Prop}
    (e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent) {E : Type*} [MeasurableSpace E]
    (marks : Fin u.length → E) (x : WordHeapPiece u dependent) :
    historyHeapMarkEquiv e marks (e x).position = marks x.position := by
  cases x with | mk pos =>
  exact MeasurableEquiv.piCongrLeft_apply_apply (historyHeapCoordinateEquiv e) (β := fun _ : Fin v.length => E) marks pos

def wordHeapAppendedPiece {J : Type*} (word : List J) (dependent : J → J → Prop) (j : J) :
    WordHeapPiece (word ++ [j]) dependent := ⟨⟨word.length, by simp⟩⟩

@[simp] theorem wordHeapAppendedPiece_label {J : Type*} (word : List J) (dependent : J → J → Prop) (j : J) :
    wordHeapLabel (wordHeapAppendedPiece word dependent j) = j := by
  unfold wordHeapLabel wordHeapAppendedPiece; rw [List.get_eq_getElem, List.getElem_append_right le_rfl]; simp

theorem wordHeapAppendedPiece_maximal {J : Type*} (word : List J) (dependent : J → J → Prop) (j : J) :
    wordHeapAppendedPiece word dependent j ∈ historyMaximalPieces Finset.univ :=
  mem_historyMaximalPieces.2 ⟨Finset.mem_univ _, fun y _ hxy => by
    have hlo : word.length ≤ y.position.val := Fin.le_iff_val_le_val.1 (wordHeap_reachable_position_le hxy)
    have hhi := y.position.isLt
    simp only [List.length_append, List.length_singleton] at hhi
    exact WordHeapPiece.ext (Fin.ext (show y.position.val = word.length by omega))⟩

theorem historyShape_terminal_iff_maximal {J : Type*} (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    g ∈ Set.range (historyShapeAppend dependent j) ↔
      ∃ x : WordHeapPiece g.out dependent, x ∈ historyMaximalPieces Finset.univ ∧ wordHeapLabel x = j := by
  constructor
  · rintro ⟨u, hu⟩
    have hr := Quotient.exact (((congrArg (historyShapeAppend dependent j) (Quotient.out_eq u)).trans hu).trans (Quotient.out_eq g).symm)
    obtain ⟨e, he⟩ := historyShapeRelation_heapIso' dependent hsymm hr
    have hxm : e (wordHeapAppendedPiece u.out dependent j) ∈ historyMaximalPieces ((Finset.univ : Finset (WordHeapPiece (u.out ++ [j]) dependent)).map e.toOrderEmbedding.toEmbedding) := by
      rw [historyMaximalPieces_orderEmbedding_map]; exact Finset.mem_map.2 ⟨_, wordHeapAppendedPiece_maximal u.out dependent j, rfl⟩
    rw [show (Finset.univ : Finset (WordHeapPiece (u.out ++ [j]) dependent)).map e.toOrderEmbedding.toEmbedding = Finset.univ from Finset.map_univ_equiv e.toEquiv] at hxm
    exact ⟨e _, hxm, (he _).trans (wordHeapAppendedPiece_label u.out dependent j)⟩
  · rintro ⟨x, hx, hlabel⟩
    have hmove : ∀ (a : J) (after : List J), (∀ b ∈ after, ¬ dependent a b) →
        Relation.EqvGen (IndependentHistoryExchange (fun u v => ¬ dependent u v)) (a :: after) (after ++ [a]) := by
      intro a after; induction after with
      | nil => intro _; exact .refl _
      | cons b after ih =>
        intro ha
        exact .trans _ _ _ (.rel _ _ (IndependentHistoryExchange.swap [] after a b (ha b List.mem_cons_self)))
          (historyShapeRelation_cons b (ih fun c hc => ha c (List.mem_cons_of_mem _ hc)))
    have hpref : ∀ (pre : List J) {u v : List J}, Relation.EqvGen (IndependentHistoryExchange (fun u v => ¬ dependent u v)) u v →
        Relation.EqvGen (IndependentHistoryExchange (fun u v => ¬ dependent u v)) (pre ++ u) (pre ++ v) := by
      intro pre; induction pre with | nil => exact fun h => h | cons a _ ih => exact fun h => historyShapeRelation_cons a (ih h)
    have hind : ∀ b ∈ g.out.drop (x.position.val + 1), ¬ dependent (wordHeapLabel x) b := by
      intro b hb hdep; obtain ⟨k, hk, hkb⟩ := List.mem_iff_getElem.1 hb
      have hyb : x.position.val + 1 + k < g.out.length := by simp only [List.length_drop] at hk; omega
      let y : WordHeapPiece g.out dependent := ⟨⟨x.position.val + 1 + k, hyb⟩⟩
      have hxy : x ≤ y := wordHeapStep_le ⟨by change x.position.val < x.position.val + 1 + k; omega,
        by change dependent (wordHeapLabel x) (g.out.get ⟨x.position.val + 1 + k, hyb⟩)
           rw [List.get_eq_getElem]; rw [List.getElem_drop] at hkb; rw [hkb]; exact hdep⟩
      have he : x.position.val + 1 + k = x.position.val := congrArg (fun z : WordHeapPiece g.out dependent => z.position.val) ((mem_historyMaximalPieces.1 hx).2 y (Finset.mem_univ y) hxy)
      omega
    have hdel := hpref (g.out.take x.position.val) (hmove (wordHeapLabel x) (g.out.drop (x.position.val + 1)) hind)
    have hword : g.out = g.out.take x.position.val ++ wordHeapLabel x :: g.out.drop (x.position.val + 1) := by
      change g.out = g.out.take x.position.val ++ g.out.get x.position :: g.out.drop (x.position.val + 1)
      rw [List.cons_get_drop_succ]; exact (List.take_append_drop _ _).symm
    rw [← hword, ← List.append_assoc, hlabel] at hdel
    exact ⟨Quotient.mk _ (g.out.take x.position.val ++ g.out.drop (x.position.val + 1)), (Quotient.sound hdel).symm.trans (Quotient.out_eq g)⟩

def historyFiniteMarkAppendEquiv (n : ℕ) {E : Type*} [MeasurableSpace E] : E × (Fin n → E) ≃ᵐ (Fin (n + 1) → E) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) (Fin.last n)).symm

theorem historyFiniteMarkAppendEquiv_preserving (n : ℕ) {E : Type*} [MeasurableSpace E]
    (π : Measure E) [IsProbabilityMeasure π] :
    MeasurePreserving (historyFiniteMarkAppendEquiv n (E := E))
      (π.prod (Measure.pi (fun _ : Fin n => π))) (Measure.pi (fun _ : Fin (n + 1) => π)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => π) (Fin.last n)).symm _

@[simp] theorem historyFiniteMarkAppendEquiv_last (n : ℕ) {E : Type*} [MeasurableSpace E] (fresh : E) (marks : Fin n → E) :
    historyFiniteMarkAppendEquiv n (fresh, marks) (Fin.last n) = fresh :=
  congrArg Prod.fst ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) (Fin.last n)).apply_symm_apply (fresh, marks))

@[simp] theorem historyFiniteMarkAppendEquiv_old (n : ℕ) {E : Type*} [MeasurableSpace E] (fresh : E) (marks : Fin n → E) (x : Fin n) :
    historyFiniteMarkAppendEquiv n (fresh, marks) x.castSucc = marks x := by
  change Fin.insertNth (α := fun _ : Fin (n + 1) => E) (Fin.last n) fresh marks x.castSucc = marks x
  rw [← Fin.succAbove_last]; exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => E) (Fin.last n) fresh marks x

def historyPrefixHeapEmbedding {J : Type*} (word : List J) (dependent : J → J → Prop) (j : J) :
    WordHeapPiece word dependent ↪o WordHeapPiece (word ++ [j]) dependent where
  toFun x := ⟨⟨x.position.val, by have := x.position.isLt; simp only [List.length_append, List.length_singleton]; omega⟩⟩
  inj' x y h := WordHeapPiece.ext (Fin.ext (congrArg (fun z : WordHeapPiece (word ++ [j]) dependent => z.position.val) h))
  map_rel_iff' := by
    intro x y; rw [wordHeap_le_iff_pos, wordHeap_le_iff_pos]
    have hget (p : Fin (word ++ [j]).length) (hp : p.val < word.length) : (word ++ [j]).get p = word.get ⟨p.val, hp⟩ := by
      rw [List.get_eq_getElem, List.getElem_append_left hp, List.get_eq_getElem]
    let f : Fin word.length → Fin (word ++ [j]).length := fun p => ⟨p.val, by have := p.isLt; simp only [List.length_append, List.length_singleton]; omega⟩
    refine ⟨fun hr => ?_, fun hr => Relation.ReflTransGen.lift f
      (fun a b h => ⟨h.1, by simpa only [hget (f a) a.isLt, hget (f b) b.isLt] using h.2⟩) _ _ hr⟩
    have hrefl : ∀ {p q : Fin (word ++ [j]).length} (hp : p.val < word.length) (hq : q.val < word.length),
        Relation.ReflTransGen (fun p q => p < q ∧ dependent ((word ++ [j]).get p) ((word ++ [j]).get q)) p q →
        Relation.ReflTransGen (fun p q => p < q ∧ dependent (word.get p) (word.get q)) ⟨p.val, hp⟩ ⟨q.val, hq⟩ := by
      intro p q hp hq h; induction h with
      | refl => exact .refl
      | @tail r q _ hstep ih =>
        have hr : r.val < word.length := lt_trans hstep.1 hq
        exact (ih hr).tail ⟨hstep.1, by simpa only [hget r hr, hget q hq] using hstep.2⟩
    have := hrefl x.position.isLt y.position.isLt hr; cases x; cases y; exact this

section CanonicalAppend
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyCanonicalAppendHeapIso_exists (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    ∃ e : WordHeapPiece (g.out ++ [j]) dependent ≃o WordHeapPiece (historyShapeAppend dependent j g).out dependent,
      ∀ x, wordHeapLabel (e x) = wordHeapLabel x :=
  historyShapeRelation_heapIso' dependent hsymm <|
    Quotient.exact ((congrArg (historyShapeAppend dependent j) (Quotient.out_eq g)).trans (Quotient.out_eq _).symm)

def historyCanonicalAppendHeapIso (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    WordHeapPiece (g.out ++ [j]) dependent ≃o WordHeapPiece (historyShapeAppend dependent j g).out dependent :=
  (historyCanonicalAppendHeapIso_exists dependent hsymm j g).choose

theorem historyCanonicalAppendHeapIso_label (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b))
    (x : WordHeapPiece (g.out ++ [j]) dependent) :
    wordHeapLabel (historyCanonicalAppendHeapIso dependent hsymm j g x) = wordHeapLabel x :=
  (historyCanonicalAppendHeapIso_exists dependent hsymm j g).choose_spec x

def historyCanonicalAppendCoordinates (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    Fin (historyShapeLength dependent g + 1) ≃ Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) :=
  (finCongr (by rw [historyShapeLength_out]; simp)).trans
    ((historyHeapCoordinateEquiv (historyCanonicalAppendHeapIso dependent hsymm j g)).trans
      (finCongr (historyShapeLength_out dependent (historyShapeAppend dependent j g)).symm))

def historyCanonicalMarkAppendEquiv (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b))
    {E : Type*} [MeasurableSpace E] :
    E × (Fin (historyShapeLength dependent g) → E) ≃ᵐ (Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) → E) :=
  (historyFiniteMarkAppendEquiv (historyShapeLength dependent g)).trans
    (MeasurableEquiv.piCongrLeft (fun _ => E) (historyCanonicalAppendCoordinates dependent hsymm j g))

theorem historyCanonicalMarkAppendEquiv_preserving (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b))
    {E : Type*} [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π] :
    MeasurePreserving (historyCanonicalMarkAppendEquiv dependent hsymm j g (E := E))
      (π.prod (Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)))
      (Measure.pi (fun _ : Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) => π)) :=
  (measurePreserving_piCongrLeft (fun _ => π) (historyCanonicalAppendCoordinates dependent hsymm j g)).comp
    (historyFiniteMarkAppendEquiv_preserving _ π)

def historyCanonicalAppendedPiece (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    WordHeapPiece (historyShapeAppend dependent j g).out dependent :=
  historyCanonicalAppendHeapIso dependent hsymm j g (wordHeapAppendedPiece g.out dependent j)

theorem historyCanonicalAppendedPiece_maximal (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    historyCanonicalAppendedPiece dependent hsymm j g ∈ historyMaximalPieces Finset.univ := by
  let e := historyCanonicalAppendHeapIso dependent hsymm j g
  have hx : e (wordHeapAppendedPiece g.out dependent j) ∈ historyMaximalPieces
      ((Finset.univ : Finset (WordHeapPiece (g.out ++ [j]) dependent)).map e.toOrderEmbedding.toEmbedding) := by
    rw [historyMaximalPieces_orderEmbedding_map]; exact Finset.mem_map.2 ⟨_, wordHeapAppendedPiece_maximal g.out dependent j, rfl⟩
  rwa [show (Finset.univ : Finset (WordHeapPiece (g.out ++ [j]) dependent)).map e.toOrderEmbedding.toEmbedding = Finset.univ from Finset.map_univ_equiv e.toEquiv] at hx

@[simp] theorem historyCanonicalAppendedPiece_label (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    wordHeapLabel (historyCanonicalAppendedPiece dependent hsymm j g) = j :=
  (historyCanonicalAppendHeapIso_label dependent hsymm j g _).trans (wordHeapAppendedPiece_label g.out dependent j)

@[simp] theorem historyCanonicalMarkAppendEquiv_fresh (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b))
    {E : Type*} [MeasurableSpace E] (fresh : E) (marks : Fin (historyShapeLength dependent g) → E) :
    historyCanonicalMarkAppendEquiv dependent hsymm j g (fresh, marks)
      (Fin.cast (historyShapeLength_out dependent (historyShapeAppend dependent j g)).symm
        (historyCanonicalAppendedPiece dependent hsymm j g).position) = fresh := by
  have hlast : historyCanonicalAppendCoordinates dependent hsymm j g (Fin.last (historyShapeLength dependent g)) =
      Fin.cast (historyShapeLength_out dependent (historyShapeAppend dependent j g)).symm
        (historyCanonicalAppendedPiece dependent hsymm j g).position := by
    have hl : (finCongr (by rw [historyShapeLength_out]; simp : historyShapeLength dependent g + 1 = (g.out ++ [j]).length))
        (Fin.last (historyShapeLength dependent g)) = (wordHeapAppendedPiece g.out dependent j).position :=
      Fin.ext (historyShapeLength_out dependent g)
    unfold historyCanonicalAppendCoordinates historyCanonicalAppendedPiece
    change Fin.cast (historyShapeLength_out dependent (historyShapeAppend dependent j g)).symm
      (historyHeapCoordinateEquiv (historyCanonicalAppendHeapIso dependent hsymm j g) _) = _
    rw [hl]; rfl
  rw [← hlast]
  exact (MeasurableEquiv.piCongrLeft_apply_apply (historyCanonicalAppendCoordinates dependent hsymm j g)
    (β := fun _ => E) (historyFiniteMarkAppendEquiv _ (fresh, marks)) (Fin.last _)).trans (historyFiniteMarkAppendEquiv_last _ _ _)

theorem historyCanonicalAppend_density_delete (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) (g : HistoryShape (fun a b => ¬ dependent a b))
    {E : Type*} [MeasurableSpace E] (fresh : E) (marks : Fin (historyShapeLength dependent g) → E)
    (a : E → ℝ) (ρ t : ℝ) :
    historyScaledUpperDensity
      (historyMarkedPieceWeight dependent a
        ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv dependent hsymm j g (fresh, marks)⟩)
      ρ (Finset.univ.erase (historyCanonicalAppendedPiece dependent hsymm j g)) t =
      historyMarkedDensity dependent ρ t a ⟨g, marks⟩ := by
  classical
  let e := historyCanonicalAppendHeapIso dependent hsymm j g
  let w := historyMarkedPieceWeight dependent a
    ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv dependent hsymm j g (fresh, marks)⟩
  have ht := historyScaledUpperDensity_orderEmbedding_map e.toOrderEmbedding w ρ
    (Finset.univ.erase (wordHeapAppendedPiece g.out dependent j)) t
  rw [Finset.map_erase, show (Finset.univ : Finset (WordHeapPiece (g.out ++ [j]) dependent)).map e.toOrderEmbedding.toEmbedding = Finset.univ from Finset.map_univ_equiv e.toEquiv] at ht
  have huniv : (Finset.univ : Finset (WordHeapPiece g.out dependent)).map (historyPrefixHeapEmbedding g.out dependent j).toEmbedding =
      (Finset.univ : Finset (WordHeapPiece (g.out ++ [j]) dependent)).erase (wordHeapAppendedPiece g.out dependent j) := by
    ext y; constructor
    · intro hy; obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hy
      exact Finset.mem_erase.2 ⟨fun he => by have hval : x.position.val = g.out.length := congrArg (fun z : WordHeapPiece (g.out ++ [j]) dependent => z.position.val) he; have := x.position.isLt; omega, Finset.mem_univ _⟩
    · intro hy; have hne := (Finset.mem_erase.1 hy).1; have hlt := y.position.isLt; simp only [List.length_append, List.length_singleton] at hlt
      have hval : y.position.val ≠ g.out.length := fun hv => hne (WordHeapPiece.ext (Fin.ext hv))
      exact Finset.mem_map.2 ⟨⟨⟨y.position.val, by omega⟩⟩, Finset.mem_univ _, WordHeapPiece.ext (Fin.ext rfl)⟩
  rw [← huniv, historyScaledUpperDensity_orderEmbedding_map] at ht
  have hw : (w ∘ e.toOrderEmbedding) ∘ historyPrefixHeapEmbedding g.out dependent j = historyMarkedPieceWeight dependent a ⟨g, marks⟩ := by
    funext x; apply congrArg a
    have hold : historyCanonicalAppendCoordinates dependent hsymm j g (Fin.cast (historyShapeLength_out dependent g).symm x.position).castSucc =
        Fin.cast (historyShapeLength_out dependent (historyShapeAppend dependent j g)).symm
          (e (historyPrefixHeapEmbedding g.out dependent j x)).position := by
      have hp : (finCongr (by rw [historyShapeLength_out]; simp : historyShapeLength dependent g + 1 = (g.out ++ [j]).length))
          (Fin.cast (historyShapeLength_out dependent g).symm x.position).castSucc = (historyPrefixHeapEmbedding g.out dependent j x).position := Fin.ext rfl
      unfold historyCanonicalAppendCoordinates
      change Fin.cast (historyShapeLength_out dependent (historyShapeAppend dependent j g)).symm (historyHeapCoordinateEquiv e _) = _; rw [hp]; rfl
    change historyCanonicalMarkAppendEquiv dependent hsymm j g (fresh, marks)
      (Fin.cast (historyShapeLength_out dependent (historyShapeAppend dependent j g)).symm
        (e (historyPrefixHeapEmbedding g.out dependent j x)).position) = _
    rw [← hold]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (historyCanonicalAppendCoordinates dependent hsymm j g)
      (β := fun _ => E) (historyFiniteMarkAppendEquiv _ (fresh, marks)) _).trans (historyFiniteMarkAppendEquiv_old _ _ _ _)
  rwa [hw] at ht

def historyMarkedAppend (dependent : J → J → Prop) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) {E : Type*} [MeasurableSpace E] (h : HistoryMarked dependent E × E) : HistoryMarked dependent E :=
  ⟨historyShapeAppend dependent j h.1.1, historyCanonicalMarkAppendEquiv dependent hsymm j h.1.1 (h.2, h.1.2)⟩

theorem historyMarkedAppend_measurable (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J) {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] :
    Measurable (historyMarkedAppend dependent hsymm j (E := E)) := by
  let X := fun g : HistoryShape (fun a b => ¬ dependent a b) => Fin (historyShapeLength dependent g) → E
  let e := historySigmaProdMeasurableEquiv X E
  let f : Sigma (fun g => X g × E) → HistoryMarked dependent E := fun h =>
    ⟨historyShapeAppend dependent j h.1, historyCanonicalMarkAppendEquiv dependent hsymm j h.1 (h.2.2, h.2.1)⟩
  have hf : Measurable f := (historySigma_measurable_iff _).2 fun g =>
    (historyMarked_measurable_mk dependent (historyShapeAppend dependent j g)).comp
      ((historyCanonicalMarkAppendEquiv dependent hsymm j g).measurable.comp MeasurableEquiv.prodComm.measurable)
  exact hf.comp e.measurable

end CanonicalAppend
end TransportAndAppend
end NearlyMinimax
