module

public import NearlyMinimax.HistoryPriorDensity

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-!
# Exact polynomial transport through actual order embeddings
-/

variable {A B : Type*} [PartialOrder A] [PartialOrder B] [DecidableEq A] [DecidableEq B]

variable {f : A ↪o B} {weight : B → ℝ} (ρ : ℝ) (k : ℕ) (S : Finset A) {t : ℝ}

theorem historyMaximalPieces_orderEmbedding_map :
    historyMaximalPieces (S.map f.toEmbedding) = (historyMaximalPieces S).map f.toEmbedding := by
  classical
  ext b
  constructor
  · intro hb
    obtain ⟨hb, hm⟩ := mem_historyMaximalPieces.1 hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hb
    refine Finset.mem_map.2 ⟨x, mem_historyMaximalPieces.2 ⟨hx, ?_⟩, rfl⟩
    intro y hy hxy
    exact f.injective (hm (f y) (Finset.mem_map.2 ⟨y, hy, rfl⟩) (f.monotone hxy))
  · intro hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hb
    obtain ⟨hx, hm⟩ := mem_historyMaximalPieces.1 hx
    refine mem_historyMaximalPieces.2 ⟨Finset.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    intro c hc hxc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hc
    exact congrArg f (hm y hy (f.le_iff_le.1 hxc))

theorem historyDeletionCoefficient_orderEmbedding_map :
    historyDeletionCoefficient weight k (S.map f.toEmbedding) =
      historyDeletionCoefficient (weight ∘ f) k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [historyDeletionCoefficient_succ, historyDeletionCoefficient_succ,
      historyMaximalPieces_orderEmbedding_map, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.map_erase, ih]
    rfl

theorem historyUpperDensity_orderEmbedding_map :
    historyUpperDensity weight (S.map f.toEmbedding) t = historyUpperDensity (weight ∘ f) S t := by
  rw [historyUpperDensity_eq_deletionPolynomial, historyUpperDensity_eq_deletionPolynomial]
  unfold historyDeletionPolynomial
  rw [Finset.card_map]
  apply Finset.sum_congr rfl
  intro k hk
  rw [historyDeletionCoefficient_orderEmbedding_map]

end

section
/-!
# Actual prefix heap and deletion of the appended maximal piece
-/

variable {J : Type*}

/-- Actual old positions embedded in the word with one appended occurrence. -/
def historyPrefixPosition (word : List J) (j : J) : Fin word.length ↪ Fin (word ++ [j]).length where
  toFun x := ⟨x.val, by have := x.isLt; simp only [List.length_append, List.length_singleton]; omega⟩
  inj' := by
    intro x y h
    apply Fin.ext
    exact congrArg (fun z : Fin (word ++ [j]).length => z.val) h

section
variable {word : List J} (dependent : J → J → Prop) (j : J) (x : Fin word.length)

/-- All existing labels retain their actual evaluation. -/
theorem historyPrefixPosition_get :
    (word ++ [j]).get (historyPrefixPosition word j x) = word.get x := by
  change (word ++ [j]).get ⟨x.val, _⟩ = word.get x
  simp

/-- An appended word position lying inside the old word has the same label. -/
theorem historyPrefixPosition_get_of_lt
    {x : Fin (word ++ [j]).length} (hx : x.val < word.length) :
    (word ++ [j]).get x = word.get ⟨x.val, hx⟩ := by
  simp [*]

/-- A path whose endpoint is in the prefix cannot have passed through the appended occurrence. -/
theorem historyPrefixPosition_reachable_reflect
    {p q : Fin (word ++ [j]).length} (hp : p.val < word.length) (hq : q.val < word.length)
    (h : Relation.ReflTransGen (historyPositionStep dependent (word ++ [j]).get) p q) :
    Relation.ReflTransGen (historyPositionStep dependent word.get) ⟨p.val, hp⟩ ⟨q.val, hq⟩ := by
  induction h with
  | refl => exact .refl
  | @tail r q hreach hstep ih =>
    have hlt : r.val < q.val := hstep.1
    have hr := hlt.trans hq
    apply (ih hr).tail
    refine ⟨hstep.1, ?_⟩
    simpa only [historyPrefixPosition_get_of_lt j hr, historyPrefixPosition_get_of_lt j hq] using hstep.2

/-- Exact reflection of the full actual heap relation in prefix positions. -/
theorem historyPrefixPosition_reachable_iff (y : Fin word.length) :
    Relation.ReflTransGen (historyPositionStep dependent word.get) x y ↔
      Relation.ReflTransGen (historyPositionStep dependent (word ++ [j]).get)
        (historyPrefixPosition word j x) (historyPrefixPosition word j y) := by
  constructor
  · exact Relation.ReflTransGen.lift (historyPrefixPosition word j)
      (fun a b h => by
        refine ⟨h.1, ?_⟩
        simpa only [historyPrefixPosition_get] using h.2) x y
  · intro h
    have hh := historyPrefixPosition_reachable_reflect dependent j x.isLt y.isLt h
    solve_by_elim

end

/-- The actual prefix dependency heap is an order embedding in the appended heap. -/
def historyPrefixHeapEmbedding (word : List J) (dependent : J → J → Prop) (j : J) :
    WordHeapPiece word dependent ↪o WordHeapPiece (word ++ [j]) dependent where
  toFun x := ⟨historyPrefixPosition word j x.position⟩
  inj' := by intro x y h; apply WordHeapPiece.ext; exact (historyPrefixPosition word j).injective (congrArg WordHeapPiece.position h)
  map_rel_iff' := by
    intro x y
    rw [wordHeap_le_iff_position_reachable, wordHeap_le_iff_position_reachable]
    exact (historyPrefixPosition_reachable_iff dependent j x.position y.position).symm

variable (word : List J) (dependent : J → J → Prop) (j : J)

/-- Deleting the appended maximal occurrence leaves exactly the image of the actual prefix heap. -/
theorem historyPrefixHeapEmbedding_univ :
    (Finset.univ : Finset (WordHeapPiece word dependent)).map (historyPrefixHeapEmbedding word dependent j).toEmbedding =
      (Finset.univ : Finset (WordHeapPiece (word ++ [j]) dependent)).erase (wordHeapAppendedPiece word dependent j) := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    apply Finset.mem_erase.2
    refine ⟨?_, Finset.mem_univ _⟩
    intro he
    have hv := congrArg (fun z : WordHeapPiece (word ++ [j]) dependent => z.position.val) he
    have hlt := x.position.isLt
    change x.position.val = word.length at hv
    omega
  · intro hy
    have hbound : y.position.val < word.length := by
      have hlt := y.position.isLt
      simp only [List.length_append, List.length_singleton] at hlt
      have hval : y.position.val ≠ word.length := by
        intro hv
        apply (Finset.mem_erase.1 hy).1
        apply WordHeapPiece.ext
        apply Fin.ext
        exact hv
      omega
    refine Finset.mem_map.2 ⟨⟨⟨y.position.val, hbound⟩⟩, Finset.mem_univ _, ?_⟩
    solve_by_elim

/-- Exact density deletion formula for the actual appended occurrence. -/
theorem historyPrefixHeap_density_delete
    (weight : WordHeapPiece (word ++ [j]) dependent → ℝ) (ρ t : ℝ) :
    historyScaledUpperDensity weight ρ (Finset.univ.erase (wordHeapAppendedPiece word dependent j)) t =
      historyScaledUpperDensity (weight ∘ historyPrefixHeapEmbedding word dependent j) ρ Finset.univ t := by
  rw [← historyPrefixHeapEmbedding_univ]
  unfold historyScaledUpperDensity
  exact historyUpperDensity_orderEmbedding_map Finset.univ
end

section
/-!
# Joint measurability of the actual marked-history append operation
-/

section
variable {I : Type*}

/-- The sum sigma-algebra makes sectionwise measurable maps measurable. -/
theorem historySigma_measurable_iff {X : I → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] (f : Sigma X → Y) :
    Measurable f ↔ ∀ i, Measurable (fun x => f ⟨i, x⟩) := by
  constructor
  · intro hf i
    have hi : Measurable (fun x : X i => (⟨i, x⟩ : Sigma X)) :=
      Measurable.of_le_map (iInf_le _ i)
    fun_prop
  · intro hf s hs
    rw [MeasurableSpace.measurableSet_iInf]
    solve_by_elim

/-- Standard Borel fibers let a product and a countable disjoint union interchange measurably. -/
def historySigmaProdMeasurableEquiv [Countable I] (X : I → Type*) (Y : Type*)
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [MeasurableSpace Y] [StandardBorelSpace Y] : (Sigma X) × Y ≃ᵐ Sigma (fun i => X i × Y) := by
  let := fun i => upgradeStandardBorel (X i)
  let := upgradeStandardBorel Y
  let : BorelSpace (Sigma X) := historySigma_borelSpace
  let : BorelSpace (Sigma (fun i => X i × Y)) := historySigma_borelSpace
  exact (Homeomorph.sigmaProdDistrib (X := X) (Y := Y)).toMeasurableEquiv

end

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {dependent : J → J → Prop} (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  (j : J) {E : Type*} [MeasurableSpace E]

/-- Apply one independent marked local update and reorder into the genuine canonical append. -/
def historyMarkedAppend
    (h : HistoryMarked dependent E × E) :
    HistoryMarked dependent E :=
  ⟨historyShapeAppend dependent j h.1.1,
    historyCanonicalMarkAppendEquiv hsymm j h.1.1 (h.2, h.1.2)⟩

/-- Both the old history and fresh mark vary measurably in the actual append operation. -/
theorem historyMarkedAppend_measurable
    [StandardBorelSpace E] :
    Measurable (historyMarkedAppend hsymm j (E := E)) := by
  let X := fun g : HistoryShape (fun a b => ¬ dependent a b) => Fin (historyShapeLength dependent g) → E
  let f : Sigma (fun g => X g × E) → HistoryMarked dependent E := fun h =>
    ⟨historyShapeAppend dependent j h.1,
      historyCanonicalMarkAppendEquiv hsymm j h.1 (h.2.2, h.2.1)⟩
  have hf : Measurable f := by
    rw [historySigma_measurable_iff]
    intro g
    exact (historyMarked_measurable_mk (historyShapeAppend dependent j g)).comp
      ((historyCanonicalMarkAppendEquiv hsymm j g).measurable.comp
        MeasurableEquiv.prodComm.measurable)
  exact hf.comp (historySigmaProdMeasurableEquiv X E).measurable
end

section
/-!
# Exact marked density after deleting the appended maximal occurrence
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

@[simp] theorem historyFiniteMarkAppendEquiv_old (n : ℕ) {E : Type*} [MeasurableSpace E]
    (fresh : E) (marks : Fin n → E) (x : Fin n) :
    historyFiniteMarkAppendEquiv n (fresh, marks) x.castSucc = marks x := by
  have hh := congrArg (fun p : E × (Fin n → E) => p.2 x)
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) (Fin.last n)).apply_symm_apply (fresh, marks))
  change historyFiniteMarkAppendEquiv n (fresh, marks) ((Fin.last n).succAbove x) = marks x at hh
  simpa only [Fin.succAbove_last_apply] using hh

variable {dependent : J → J → Prop} {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i}
  {j : J} {g : HistoryShape (fun a b => ¬ dependent a b)} {E : Type*} [MeasurableSpace E]
  {fresh : E} {marks : Fin (historyShapeLength dependent g) → E}
  (x : WordHeapPiece g.out dependent)

/-- Actual prefix occurrences have the old mark coordinates in the canonical append. -/
theorem historyCanonicalAppendCoordinates_old :
    historyCanonicalAppendCoordinates hsymm j g
      (Fin.cast (historyShapeLength_out g).symm x.position).castSucc =
      Fin.cast (historyShapeLength_out (historyShapeAppend dependent j g)).symm
        (historyCanonicalAppendHeapIso hsymm j g
          (historyPrefixHeapEmbedding g.out dependent j x)).position := rfl

/-- The source deleted polynomial equals the original marked density, with no deletion-density premise. -/
theorem historyCanonicalAppend_density_delete
    {a : E → ℝ} {ρ t : ℝ} :
    historyScaledUpperDensity
      (historyMarkedPieceWeight dependent a
        ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv hsymm j g (fresh, marks)⟩)
      ρ (Finset.univ.erase (historyCanonicalAppendedPiece hsymm j g)) t =
      historyMarkedDensity dependent ρ t a ⟨g, marks⟩ := by
  classical
  let e := historyCanonicalAppendHeapIso hsymm j g
  let w := historyMarkedPieceWeight dependent a
    ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv hsymm j g (fresh, marks)⟩
  let S := Finset.univ.erase (wordHeapAppendedPiece g.out dependent j)
  have ht :
      historyScaledUpperDensity w ρ (S.map e.toEquiv.toEmbedding) t =
        historyScaledUpperDensity (w ∘ e) ρ S t := by
    unfold historyScaledUpperDensity
    exact historyUpperDensity_orderIso_map S
  rw [Finset.map_erase, Finset.map_univ_equiv] at ht
  have hw : (w ∘ e) ∘ historyPrefixHeapEmbedding g.out dependent j =
      historyMarkedPieceWeight dependent a ⟨g, marks⟩ := by
    funext x
    apply congrArg a
    rw [← historyCanonicalAppendCoordinates_old]
    have hh := MeasurableEquiv.piCongrLeft_apply_apply
      (historyCanonicalAppendCoordinates hsymm j g)
      (β := fun _ => E) (historyFiniteMarkAppendEquiv _ (fresh, marks))
      (Fin.cast (historyShapeLength_out g).symm x.position).castSucc
    change MeasurableEquiv.piCongrLeft
      (fun _ : Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) => E)
      (historyCanonicalAppendCoordinates hsymm j g)
      (historyFiniteMarkAppendEquiv _ (fresh, marks))
      (historyCanonicalAppendCoordinates hsymm j g
        (Fin.cast (historyShapeLength_out g).symm x.position).castSucc) = _
    simp [*]
  rw [historyPrefixHeap_density_delete, hw] at ht
  exact ht
end

section
/-!
# Actual marked reference append change of variables
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

omit [Fintype J] [LinearOrder J] in
theorem historyMeasure_smul_sum {I X : Type*} [MeasurableSpace X]
    (c : ℝ≥0∞) (μ : I → Measure X) : c • Measure.sum μ = Measure.sum (fun i => c • μ i) := by
  ext s hs
  simp only [Measure.smul_apply, Measure.sum_apply _ hs, smul_eq_mul]
  exact ENNReal.tsum_mul_left.symm

section
variable (dependent : J → J → Prop) (Δ : ℕ)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (j : J)

/-- The actual countable reference component consisting of appended shapes. -/
def historyMarkedTerminalReferenceRaw
    {E : Type*} [MeasurableSpace E] (π : Measure E) :
    Measure (HistoryMarked dependent E) :=
  Measure.sum fun g => ENNReal.ofReal (historyShapeReferenceWeight dependent Δ (historyShapeAppend dependent j g)) •
    Measure.map (Sigma.mk (historyShapeAppend dependent j g))
      (Measure.pi (fun _ : Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) => π))

/-- Exact source rho factor for the actual marked append, derived from both finite mark and shape laws. -/
theorem historyMarkedReferenceRaw_append
    (Δ : ℕ) (j : J) {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (π : Measure E) [IsProbabilityMeasure π] :
    ENNReal.ofReal (historyReferenceRho Δ) •
      Measure.map (historyMarkedAppend hsymm j (E := E))
        ((historyMarkedReferenceRaw dependent Δ π).prod π) =
      historyMarkedTerminalReferenceRaw dependent Δ j π := by
  unfold historyMarkedReferenceRaw historyMarkedTerminalReferenceRaw
  rw [Measure.prod_sum_left, Measure.map_sum (historyMarkedAppend_measurable hsymm j).aemeasurable,
      historyMeasure_smul_sum]
  congr 1
  funext g
  have historyMarkedAppend_fiber_map :
      Measure.map (historyMarkedAppend hsymm j (E := E))
        ((Measure.map (Sigma.mk g) (Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π))).prod π) =
        Measure.map (Sigma.mk (historyShapeAppend dependent j g))
          (Measure.pi (fun _ : Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) => π)) := by
    let ν := Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)
    let f : (Fin (historyShapeLength dependent g) → E) × E → HistoryMarked dependent E :=
      fun p => historyMarkedAppend hsymm j (⟨g, p.1⟩, p.2)
    have hf : Measurable f := (historyMarkedAppend_measurable hsymm j).comp
      ((historyMarked_measurable_mk g).prodMap measurable_id)
    have hm : (Measure.map (Sigma.mk g) ν).prod π =
        Measure.map (Prod.map (fun marks : Fin (historyShapeLength dependent g) → E =>
          (⟨g, marks⟩ : HistoryMarked dependent E)) id) (ν.prod π) := by
      simpa only [Measure.map_id] using
        Measure.map_prod_map ν π (historyMarked_measurable_mk g) measurable_id
    rw [hm, Measure.map_map (historyMarkedAppend_measurable hsymm j)
      ((historyMarked_measurable_mk g).prodMap measurable_id)]
    change Measure.map f (ν.prod π) = _
    let m := fun p : (Fin (historyShapeLength dependent g) → E) × E =>
      historyCanonicalMarkAppendEquiv hsymm j g (p.2, p.1)
    have hp : MeasurePreserving m (ν.prod π)
        (Measure.pi (fun _ : Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) => π)) :=
      (historyCanonicalMarkAppendEquiv_preserving hsymm j g π).comp Measure.measurePreserving_swap
    change Measure.map ((fun marks : Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) → E =>
      (⟨historyShapeAppend dependent j g, marks⟩ : HistoryMarked dependent E)) ∘ m) (ν.prod π) = _
    rw [← Measure.map_map (historyMarked_measurable_mk _) hp.measurable, hp.map_eq]
  rw [Measure.prod_smul_left, Measure.map_smul, smul_smul,
    historyMarkedAppend_fiber_map, (show historyShapeReferenceWeight dependent Δ (historyShapeAppend dependent j g) =
        historyReferenceRho Δ * historyShapeReferenceWeight dependent Δ g by
        unfold historyShapeReferenceWeight
        rw [historyShapeLength_append, pow_succ, mul_comm]),
    ENNReal.ofReal_mul (historyReferenceRho_pos Δ).le]
  exact (historyMarkedAppend_measurable hsymm j).aemeasurable

/-- Shapes with a true appended maximal label, including all of their marks. -/
def historyMarkedTerminalSet {E : Type*} :
    Set (HistoryMarked dependent E) := {h | h.1 ∈ Set.range (historyShapeAppend dependent j)}

theorem historyMarkedTerminalSet_measurable
    {E : Type*} [MeasurableSpace E] : MeasurableSet (historyMarkedTerminalSet dependent j (E := E)) := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro g
  change MeasurableSet {marks : Fin (historyShapeLength dependent g) → E |
    g ∈ Set.range (historyShapeAppend dependent j)}
  measurability

end

variable {dependent : J → J → Prop} (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (Δ : ℕ) (j : J) {E : Type*}
  [MeasurableSpace E]
include hrefl hsymm

/-- The append component is exactly the actual reference measure restricted to appended shapes. -/
theorem historyMarkedTerminalReferenceRaw_eq_restrict
    {π : Measure E} :
    historyMarkedTerminalReferenceRaw dependent Δ j π =
      (historyMarkedReferenceRaw dependent Δ π).restrict (historyMarkedTerminalSet dependent j) := by
  classical
  let G := Set.range (historyShapeAppend dependent j)
  let μ := fun g : HistoryShape (fun a b => ¬ dependent a b) =>
    ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) •
      Measure.map (fun marks : Fin (historyShapeLength dependent g) → E =>
        (⟨g, marks⟩ : HistoryMarked dependent E)) (Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π))
  have hr : ∀ g, (μ g).restrict (historyMarkedTerminalSet dependent j) =
      if g ∈ G then μ g else 0 := by
    intro g
    rw [Measure.restrict_smul, Measure.restrict_map (historyMarked_measurable_mk g)
      (historyMarkedTerminalSet_measurable dependent j)]
    have hp : (fun marks : Fin (historyShapeLength dependent g) → E =>
        (⟨g, marks⟩ : HistoryMarked dependent E)) ⁻¹' historyMarkedTerminalSet dependent j =
        if g ∈ G then Set.univ else ∅ := by
      ext marks
      simp only [Set.mem_preimage, historyMarkedTerminalSet, Set.mem_ofPred_eq]
      grind
    rw [hp]
    by_cases hg : g ∈ G <;> simp [hg, μ]
  change _ = (Measure.sum μ).restrict _
  rw [Measure.restrict_sum _ (historyMarkedTerminalSet_measurable dependent j)]
  simp_rw [hr]
  have historyMeasure_sum_subtype :
      Measure.sum (fun i => if i ∈ G then μ i else 0) = Measure.sum (fun i : G => μ i.val) := by
    classical
    ext s hs
    simp only [Measure.sum_apply _ hs]
    trans ∑' i, if i ∈ G then μ i s else 0
    · apply tsum_congr
      intro i
      split_ifs <;> rfl
    simpa [Set.indicator_apply] using (tsum_subtype G (fun i => μ i s)).symm
  rw [historyMeasure_sum_subtype]
  have historyShapeAppend_injective :
      Function.Injective (historyShapeAppend dependent j) := by
    intro g h heq
    induction g using Quotient.inductionOn
    rename_i u
    induction h using Quotient.inductionOn
    rename_i v
    apply Quotient.sound
    apply historyShapeRelation_of_pair_projections hrefl hsymm
    intro i k hik
    have hc := congrArg (fun shape => historyShapePairCode hrefl hsymm shape ⟨(i, k), hik⟩) heq
    change historyPairProjection i k (u ++ [j]) = historyPairProjection i k (v ++ [j]) at hc
    unfold historyPairProjection at hc ⊢
    rw [List.filter_append, List.filter_append] at hc
    exact List.append_cancel_right hc
  let e := Equiv.ofInjective (historyShapeAppend dependent j)
    historyShapeAppend_injective
  exact Measure.sum_comp_equiv e (fun g : G => μ g.val)

/-- The same exact append change of variables holds for the normalized reference probability. -/
theorem historyMarkedReference_append_restrict
    [StandardBorelSpace E]
    (π : Measure E) [IsProbabilityMeasure π] :
    ENNReal.ofReal (historyReferenceRho Δ) •
      Measure.map (historyMarkedAppend hsymm j (E := E))
        ((historyMarkedReference dependent Δ π).prod π) =
      (historyMarkedReference dependent Δ π).restrict (historyMarkedTerminalSet dependent j) := by
  let c := (historyMarkedReferenceRaw dependent Δ π Set.univ)⁻¹
  change ENNReal.ofReal (historyReferenceRho Δ) •
      Measure.map (historyMarkedAppend hsymm j) ((c • historyMarkedReferenceRaw dependent Δ π).prod π) =
        (c • historyMarkedReferenceRaw dependent Δ π).restrict _
  rw [Measure.prod_smul_left, Measure.map_smul, Measure.restrict_smul]
  swap
  · exact (historyMarkedAppend_measurable hsymm j).aemeasurable
  rw [smul_smul, mul_comm, ← smul_smul,
    (show ENNReal.ofReal (historyReferenceRho Δ) •
      Measure.map (historyMarkedAppend hsymm j (E := E))
        ((historyMarkedReferenceRaw dependent Δ π).prod π) =
      (historyMarkedReferenceRaw dependent Δ π).restrict (historyMarkedTerminalSet dependent j) from
        (historyMarkedReferenceRaw_append dependent hsymm Δ j π).trans
      (historyMarkedTerminalReferenceRaw_eq_restrict hrefl hsymm Δ j))]
end

section
/-!
# Genuine uniform derivative bound for the marked-history density
-/

set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [LinearOrder J]

variable (dependent : J → J → Prop) (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {Δ : ℕ}
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) (ρ t B : ℝ) (hρ : 0 < ρ)
  (ht : 0 ≤ t) (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E] (a : E → ℝ)
  (ha : ∀ e, |a e| ≤ B) (hsmall : t * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
include hrefl hsymm hlabels hρ ht hB ha hsmall in
/-- Every genuine maximal deletion is the old canonical density of an actual append inverse. -/
theorem historyMarkedDensity_deleted_bounds
    {g : HistoryShape (fun a b => ¬ dependent a b)} (marks : Fin (historyShapeLength dependent g) → E)
    {x : WordHeapPiece g.out dependent} (hx : x ∈ historyMaximalPieces Finset.univ) :
    (1 / 2 : ℝ) ^ Fintype.card J ≤
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ (Finset.univ.erase x) t ∧
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ (Finset.univ.erase x) t ≤
        (3 / 2 : ℝ) ^ Fintype.card J := by
  classical
  generalize hj : wordHeapLabel x = j
  obtain ⟨old, rfl⟩ := (historyShape_terminal_iff_maximal hsymm j g).2 ⟨x, hx, hj⟩
  rw [wordHeap_maximal_label_injective hrefl hsymm hx
    (historyCanonicalAppendedPiece_maximal)
    (hj.trans (historyCanonicalAppendedPiece_label hsymm j old).symm)]
  rw [← (historyCanonicalMarkAppendEquiv hsymm j old).apply_symm_apply marks, historyCanonicalAppend_density_delete]
  exact historyMarkedDensity_bounds hrefl hsymm hlabels hρ ht hB ha hsmall ⟨old, ((historyCanonicalMarkAppendEquiv hsymm j old (E := E)).symm marks).2⟩

/-- The true finite maximal-deletion expression for the time derivative. -/
def historyMarkedDensityDerivative
    {E : Type*} (a : E → ℝ) (h : HistoryMarked dependent E) : ℝ :=
  ρ⁻¹ * ∑ x ∈ historyMaximalPieces Finset.univ,
    historyMarkedPieceWeight dependent a h x *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ (Finset.univ.erase x) t

variable {dependent}

/-- Differentiability comes from the actual finite upper-set polynomial. -/
theorem historyMarkedDensity_hasDerivAt
    {E : Type*} (a : E → ℝ) (h : HistoryMarked dependent E) :
    HasDerivAt (fun u => historyMarkedDensity dependent ρ u a h)
      (historyMarkedDensityDerivative dependent ρ t a h) t :=
  historyScaledUpperDensity_hasDerivAt _ ρ Finset.univ t

include hrefl hsymm hlabels hρ ht hB ha hsmall in
/-- The derivative bound depends on the finite label set, not the unbounded history length. -/
theorem historyMarkedDensityDerivative_bound
    (h : HistoryMarked dependent E) :
    |historyMarkedDensityDerivative dependent ρ t a h| ≤
      ρ⁻¹ * (Fintype.card J : ℝ) * B * (3 / 2 : ℝ) ^ Fintype.card J := by
  classical
  let S := historyMaximalPieces (Finset.univ : Finset (WordHeapPiece h.1.out dependent))
  let C := (3 / 2 : ℝ) ^ Fintype.card J
  have hC : 0 ≤ C := by positivity
  have hw : ∀ x ∈ S, |historyMarkedPieceWeight dependent a h x *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ (Finset.univ.erase x) t| ≤ B * C := by
    intro x hx
    have hb := historyMarkedDensity_deleted_bounds dependent hrefl hsymm hlabels
      ρ t B hρ ht hB a ha hsmall h.2 hx
    have hn :=
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul (ha _) hb.2 hn hB
  have hc : (S.card : ℝ) ≤ Fintype.card J := by
    exact_mod_cast wordHeap_maximal_card_le_labels hrefl hsymm Finset.univ
  unfold historyMarkedDensityDerivative
  rw [abs_mul, abs_of_pos (inv_pos.2 hρ)]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hρ.le))
  calc
    _ ≤ ρ⁻¹ * (S.card : ℝ) * (B * C) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw) (inv_nonneg.2 hρ.le)
    _ ≤ _ := by
      change _ ≤ ρ⁻¹ * (Fintype.card J : ℝ) * B * C
      nlinarith [mul_nonneg hB hC, mul_le_mul_of_nonneg_right hc (mul_nonneg (inv_nonneg.2 hρ.le)
        (mul_nonneg hB hC))]

/-- Actual polynomial measurability on every fixed canonical deletion subset. -/
theorem historyMarkedSubdensity_fiber_measurable
    (ha : Measurable a)
    {g : HistoryShape (fun i j => ¬ dependent i j)} (S : Finset (WordHeapPiece g.out dependent)) :
    Measurable (fun marks : Fin (historyShapeLength dependent g) → E =>
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ S t) := by
  classical
  simp_rw [historyScaledUpperDensity_eq_components, historyComponentWeight]
  change Measurable (fun marks : Fin (historyShapeLength dependent g) → E =>
    ∑ P ∈ historyUpperSets S, (t / ρ) ^ P.card * historyOrderVolume P *
      ∏ x ∈ P, a (marks (Fin.cast (historyShapeLength_out g).symm x.position)))
  fun_prop

/-- The actual finite derivative is measurably evaluable under the countable reference law. -/
theorem historyMarkedDensityDerivative_measurable
    (ha : Measurable a) :
    Measurable (historyMarkedDensityDerivative dependent ρ t a) := by
  classical
  rw [historyMarked_measurable_iff]
  intro g
  unfold historyMarkedDensityDerivative
  change Measurable (fun marks : Fin (historyShapeLength dependent g) → E =>
    ρ⁻¹ * ∑ x ∈ historyMaximalPieces (Finset.univ : Finset (WordHeapPiece g.out dependent)),
      a (marks (Fin.cast (historyShapeLength_out g).symm x.position)) *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ (Finset.univ.erase x) t)
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum _
  intro x hx
  exact (ha.comp (measurable_pi_apply (Fin.cast (historyShapeLength_out g).symm x.position))).mul
    (historyMarkedSubdensity_fiber_measurable ρ t a ha (Finset.univ.erase x))
end

section
/-!
# Differentiating actual marked-history expectations
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The expectation weighted by the actual source history polynomial. -/
def historyMarkedExpectation {dependent : J → J → Prop} (ρ : ℝ)
    {E : Type*} [MeasurableSpace E] (μ : Measure (HistoryMarked dependent E))
    (a : E → ℝ) (F : HistoryMarked dependent E → ℝ) (t : ℝ) : ℝ :=
  ∫ h, F h * historyMarkedDensity dependent ρ t a h ∂μ

end

section
/-!
# Actual maximal-label decomposition of the history derivative
-/

set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [LinearOrder J]

variable (dependent : J → J → Prop) (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {Δ : ℕ}
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) (ρ t B : ℝ) (hρ : 0 < ρ)
  (ht : 0 ≤ t) (hB : 0 ≤ B) {E : Type*} (a : E → ℝ) (j : J)
  (h : HistoryMarked dependent E)

/-- The actual maximal-deletion contribution of one spatial label. -/
def historyMarkedLabelTerm : ℝ :=
  ∑ x ∈ historyMaximalPieces Finset.univ,
    if wordHeapLabel x = j then historyMarkedPieceWeight dependent a h x *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ (Finset.univ.erase x) t else 0

/-- Genuine finite maximal pieces partition by their actual labels. -/
theorem historyMarkedDensityDerivative_eq_labelSum :
    historyMarkedDensityDerivative dependent ρ t a h =
      ρ⁻¹ * ∑ j, historyMarkedLabelTerm dependent ρ t a j h := by
  classical
  unfold historyMarkedDensityDerivative historyMarkedLabelTerm
  rw [Finset.sum_comm]
  simp

include hsymm

variable {dependent}

/-- There is no contribution when the actual shape has no maximal piece of that label. -/
theorem historyMarkedLabelTerm_eq_zero
    (hn : h ∉ historyMarkedTerminalSet dependent j) : historyMarkedLabelTerm dependent ρ t a j h = 0 := by
  classical
  unfold historyMarkedLabelTerm
  apply Finset.sum_eq_zero
  intro x hx
  have hl : wordHeapLabel x ≠ j := by
    intro he
    apply hn
    exact (historyShape_terminal_iff_maximal hsymm j h.1).2 ⟨x, hx, he⟩
  simp [hl]

include hrefl

/-- On a genuine append, the unique fresh maximal label has exactly the old deleted density. -/
theorem historyMarkedLabelTerm_append
    [MeasurableSpace E] (a : E → ℝ) (j : J)
    (h : HistoryMarked dependent E) (fresh : E) :
    historyMarkedLabelTerm dependent ρ t a j (historyMarkedAppend hsymm j (h, fresh)) =
      a fresh * historyMarkedDensity dependent ρ t a h := by
  classical
  rcases h with ⟨g, marks⟩
  unfold historyMarkedLabelTerm
  change (∑ y ∈ historyMaximalPieces (Finset.univ : Finset (WordHeapPiece (historyShapeAppend dependent j g).out dependent)),
    if wordHeapLabel y = j then historyMarkedPieceWeight dependent a
      ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv hsymm j g (fresh, marks)⟩ y *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a
        ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv hsymm j g (fresh, marks)⟩)
        ρ (Finset.univ.erase y) t else 0) = _
  rw [Finset.sum_eq_single (historyCanonicalAppendedPiece hsymm j g)]
  · rw [ite_eq_left (historyCanonicalAppendedPiece_label hsymm j g)]
    exact congrArg₂ (fun u v : ℝ => u * v)
      (congrArg a (historyCanonicalMarkAppendEquiv_fresh hsymm j g))
      (historyCanonicalAppend_density_delete)
  · intro y hy hne
    have hn : wordHeapLabel y ≠ j := by
      intro hj
      apply hne
      exact wordHeap_maximal_label_injective hrefl hsymm hy
        (historyCanonicalAppendedPiece_maximal)
        (hj.trans (historyCanonicalAppendedPiece_label hsymm j g).symm)
    simp [hn]
  · intro hn
    exact (hn (historyCanonicalAppendedPiece_maximal)).elim

omit hrefl hsymm

/-- Every fixed maximal-label contribution is actually measurable. -/
theorem historyMarkedLabelTerm_measurable
    [MeasurableSpace E] {a : E → ℝ} (ha : Measurable a) {j : J} :
    Measurable (historyMarkedLabelTerm dependent ρ t a j) := by
  classical
  rw [historyMarked_measurable_iff]
  intro g
  unfold historyMarkedLabelTerm
  change Measurable (fun marks : Fin (historyShapeLength dependent g) → E =>
    ∑ x ∈ historyMaximalPieces (Finset.univ : Finset (WordHeapPiece g.out dependent)),
      if wordHeapLabel x = j then
        a (marks (Fin.cast (historyShapeLength_out g).symm x.position)) *
        historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ (Finset.univ.erase x) t else 0)
  apply Finset.measurable_fun_sum _
  intro x hx
  split_ifs
  · exact (ha.comp (measurable_pi_apply (Fin.cast (historyShapeLength_out g).symm x.position))).mul
      (historyMarkedSubdensity_fiber_measurable ρ t a ha (Finset.univ.erase x))
  fun_prop

include hrefl hsymm hlabels hρ ht hB

/-- The label contribution is bounded uniformly over all finite histories. -/
theorem historyMarkedLabelTerm_bound
    [MeasurableSpace E] {a : E → ℝ} (ha : ∀ e, |a e| ≤ B)
    (hsmall : t * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    {j : J} {h : HistoryMarked dependent E} :
    |historyMarkedLabelTerm dependent ρ t a j h| ≤ B * (3 / 2 : ℝ) ^ Fintype.card J := by
  classical
  by_cases hn : h ∈ historyMarkedTerminalSet dependent j
  · rcases h with ⟨g, marks⟩
    obtain ⟨old, rfl⟩ := hn
    let p := (historyCanonicalMarkAppendEquiv hsymm j old (E := E)).symm marks
    rw [← (historyCanonicalMarkAppendEquiv hsymm j old).apply_symm_apply marks]
    change |historyMarkedLabelTerm dependent ρ t a j
      (historyMarkedAppend hsymm j (⟨old, p.2⟩, p.1))| ≤ _
    rw [historyMarkedLabelTerm_append hrefl hsymm, abs_mul]
    have hb := historyMarkedDensity_bounds hrefl hsymm hlabels hρ ht hB ha hsmall ⟨old, p.2⟩
    have hp :=
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
    rw [abs_of_nonneg hp]
    exact mul_le_mul (ha _) hb.2 hp hB
  · rw [historyMarkedLabelTerm_eq_zero hsymm ρ t a j h hn, abs_zero]
    positivity
end

section
/-!
# Actual weak transport of the positive marked-history prior
-/

set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {dependent : J → J → Prop} (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {Δ : ℕ} (hΔ : 1 ≤ Δ)
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) (T ρ t B : ℝ) (hρ : 0 < ρ)
  (ht : 0 ≤ t) (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E]
  (μ : Measure (HistoryMarked dependent E))

/-- The actual generator before folding the history into raw fields: append a fresh local mark. -/
def historyMarkedGeneratorExpectation
    (π : Measure E)
    (a : E → ℝ) (F : HistoryMarked dependent E → ℝ) : ℝ :=
  ∑ j, ∫ p : HistoryMarked dependent E × E,
    F (historyMarkedAppend hsymm j p) * a p.2 *
      historyMarkedDensity dependent ρ t a p.1 ∂μ.prod π

include hrefl hsymm

include hlabels hρ ht hB

omit hρ
include hΔ

/-- The integral of the actual density derivative is exactly the source signed append generator. -/
theorem historyMarkedDensityDerivative_integral_eq_generator
    [StandardBorelSpace E]
    (π : Measure E) [IsProbabilityMeasure π] {a : E → ℝ} (ha : Measurable a)
    (habound : ∀ e, |a e| ≤ B)
    (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    {F : HistoryMarked dependent E → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ h, |F h| ≤ M) :
    (∫ h, F h * historyMarkedDensityDerivative dependent (historyReferenceRho Δ) t a h
      ∂historyMarkedReference dependent Δ π) =
      historyMarkedGeneratorExpectation hsymm (historyReferenceRho Δ) t
        (historyMarkedReference dependent Δ π) π a F := by
  let μ := historyMarkedReference dependent Δ π
  let := historyMarkedReference_probability hrefl hsymm hΔ hlabels π
  have hi :=
    fun j => show Integrable (fun h => F h * historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h) μ by
      let ρ := historyReferenceRho Δ
      apply Integrable.of_bound (hF.mul (historyMarkedLabelTerm_measurable ρ t ha)).aestronglyMeasurable
        (M * (B * (3 / 2 : ℝ) ^ Fintype.card J))
      apply Eventually.of_forall
      intro h
      change ‖F h * historyMarkedLabelTerm dependent ρ t a j h‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hFbound h)
        (historyMarkedLabelTerm_bound hrefl hsymm hlabels ρ t B (historyReferenceRho_pos Δ) ht hB
          habound hsmall)
        (abs_nonneg _) hM
  have hp : ∀ h : HistoryMarked dependent E,
      F h * historyMarkedDensityDerivative dependent (historyReferenceRho Δ) t a h =
        (historyReferenceRho Δ)⁻¹ * ∑ j, F h * historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h := by
    intro h
    rw [historyMarkedDensityDerivative_eq_labelSum]
    trans (historyReferenceRho Δ)⁻¹ *
        (F h * ∑ j, historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h)
    · ring
    rw [Finset.mul_sum]
  simp_rw [hp]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hi j)]
  change (historyReferenceRho Δ)⁻¹ *
    (∑ j, ∫ h, F h * historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h
      ∂historyMarkedReference dependent Δ π) = _
  have historyMarkedLabelTerm_integral (j : J) :
      (∫ h, F h * historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h
        ∂historyMarkedReference dependent Δ π) =
      historyReferenceRho Δ * ∫ p : HistoryMarked dependent E × E,
        F (historyMarkedAppend hsymm j p) * a p.2 *
          historyMarkedDensity dependent (historyReferenceRho Δ) t a p.1
          ∂(historyMarkedReference dependent Δ π).prod π := by
    let μ := historyMarkedReference dependent Δ π
    let G := fun h : HistoryMarked dependent E =>
      F h * historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h
    have hG : Measurable G := hF.mul (historyMarkedLabelTerm_measurable _ t ha)
    have he := congrArg (fun ν : Measure (HistoryMarked dependent E) => ∫ h, G h ∂ν)
      (historyMarkedReference_append_restrict hrefl hsymm Δ j π)
    rw [integral_smul_measure, integral_map (historyMarkedAppend_measurable hsymm j).aemeasurable
      hG.aestronglyMeasurable] at he
    have hi : (historyMarkedTerminalSet dependent j).indicator G = G := by
      funext h
      by_cases ht : h ∈ historyMarkedTerminalSet dependent j
      · simp [ht]
      · simp [ht, G, historyMarkedLabelTerm_eq_zero hsymm _ t a j h ht]
    rw [← integral_indicator (historyMarkedTerminalSet_measurable dependent j), hi,
        ENNReal.toReal_ofReal (historyReferenceRho_pos Δ).le] at he
    change historyReferenceRho Δ *
        (∫ p : HistoryMarked dependent E × E, G (historyMarkedAppend hsymm j p) ∂μ.prod π) =
          ∫ h, G h ∂μ at he
    have hp : ∀ p : HistoryMarked dependent E × E,
        G (historyMarkedAppend hsymm j p) =
          F (historyMarkedAppend hsymm j p) * a p.2 *
            historyMarkedDensity dependent (historyReferenceRho Δ) t a p.1 := by
      intro p
      dsimp only [G]
      rw [historyMarkedLabelTerm_append hrefl hsymm]
      ring
    grind
  simp_rw [historyMarkedLabelTerm_integral]
  unfold historyMarkedGeneratorExpectation
  rw [← Finset.mul_sum]
  have hn := ne_of_gt (historyReferenceRho_pos Δ)
  simp [*]

omit ht hB

/-- Genuine interior weak evolution of the positive marked-history density law. -/
theorem historyMarkedExpectation_weak_transport {t : ℝ} (ht : 0 < t) (htT : t < T) (hB : 0 ≤ B)
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (π : Measure E) [IsProbabilityMeasure π] {a : E → ℝ} (ha : Measurable a)
    (habound : ∀ e, |a e| ≤ B)
    (hsmall : T * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    {F : HistoryMarked dependent E → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ h, |F h| ≤ M) :
    HasDerivAt (historyMarkedExpectation (historyReferenceRho Δ)
      (historyMarkedReference dependent Δ π) a F)
      (historyMarkedGeneratorExpectation hsymm (historyReferenceRho Δ) t
        (historyMarkedReference dependent Δ π) π a F) t := by
  let := historyMarkedReference_probability hrefl hsymm hΔ hlabels π
  have hs :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htT.le hB) (historyReferenceRho_pos Δ).le).trans hsmall
  let ρ' := historyReferenceRho Δ
  have hρ' := historyReferenceRho_pos Δ
  let μ' := historyMarkedReference dependent Δ π
  have historyMarkedExpectation_hasDerivAt :
      Integrable (fun h => F h * historyMarkedDensityDerivative dependent ρ' t a h) μ' ∧
        HasDerivAt (historyMarkedExpectation ρ' μ' a F)
          (∫ h, F h * historyMarkedDensityDerivative dependent ρ' t a h ∂μ') t := by
    let C := (3 / 2 : ℝ) ^ Fintype.card J
    let D := ρ'⁻¹ * (Fintype.card J : ℝ) * B * C
    have hC : 0 ≤ C := by positivity
    have hs : ∀ u ∈ Ioo 0 T, u * B / ρ' ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2) := fun u hu =>
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2.le hB) hρ'.le).trans hsmall
    have hbound : ∀ u ∈ Ioo 0 T, ∀ h : HistoryMarked dependent E,
        |F h * historyMarkedDensityDerivative dependent ρ' u a h| ≤ M * D := by
      intro u hu h
      rw [abs_mul]
      exact mul_le_mul (hFbound h)
        (historyMarkedDensityDerivative_bound hrefl hsymm hlabels ρ' u B hρ' hu.1.le hB
          a habound (hs u hu) h) (abs_nonneg _) hM
    have hFM : ∀ u, Measurable (fun h => F h * historyMarkedDensity dependent ρ' u a h) :=
      fun u => hF.mul (historyMarkedDensity_measurable dependent u ha)
    have hDM :=
      fun u => hF.mul (historyMarkedDensityDerivative_measurable ρ' u a ha)
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ') (F := fun u h => F h * historyMarkedDensity dependent ρ' u a h)
      (F' := fun u h => F h * historyMarkedDensityDerivative dependent ρ' u a h)
      (bound := fun _ => M * D) (s := Ioo 0 T)
      (Ioo_mem_nhds ht htT) (Eventually.of_forall fun u => (hFM u).aestronglyMeasurable)
      ?_ (hDM t).aestronglyMeasurable
      (Eventually.of_forall fun h u hu => by bound)
      (integrable_const (M * D))
      (Eventually.of_forall fun h u _ => (historyMarkedDensity_hasDerivAt ρ' u a h).const_mul (F h))
    apply Integrable.of_bound (hFM t).aestronglyMeasurable (M * C)
    apply Eventually.of_forall
    intro h
    rw [Real.norm_eq_abs, abs_mul]
    have hb := historyMarkedDensity_bounds hrefl hsymm hlabels hρ' ht.le hB habound (hs t ⟨ht, htT⟩) h
    have hn :=
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
    rw [abs_of_nonneg hn]
    exact mul_le_mul (hFbound h) hb.2 hn hM
  have hd := historyMarkedExpectation_hasDerivAt.2
  rw [historyMarkedDensityDerivative_integral_eq_generator hrefl hsymm hΔ hlabels
    t B ht.le hB π ha habound hs hF hM hFbound] at hd
  exact hd
end

section
/-!
# Weak evolution under the actual positive history prior, rather than only its polynomial
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {dependent : J → J → Prop} (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (Δ : ℕ)
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) {t B : ℝ} (ht : 0 ≤ t)
  (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E] (π : Measure E) (a : E → ℝ)
  (ha : Measurable a) (habound : ∀ e, |a e| ≤ B)
  (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
  (F : HistoryMarked dependent E → ℝ)
include hrefl hsymm hlabels ht hB ha habound hsmall

/-- A source-positive history prior expectation is exactly its actual polynomial integral. -/
theorem historyMarkedPrior_integral_eq_expectation :
    (∫ h, F h ∂historyMarkedPrior dependent Δ t π a) =
      historyMarkedExpectation (historyReferenceRho Δ) (historyMarkedReference dependent Δ π) a F t := by
  rw [historyMarkedPrior_eq_withDensity ha,
    integral_withDensity_eq_integral_toReal_smul
      (historyMarkedDensity_measurable dependent t ha).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  unfold historyMarkedExpectation
  apply integral_congr_ae
  apply Eventually.of_forall
  intro h
  have hp :=
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans (historyMarkedDensity_bounds hrefl hsymm hlabels (historyReferenceRho_pos Δ) ht hB habound hsmall h).1
  simp only [ENNReal.toReal_ofReal hp, smul_eq_mul]
  ring

variable (t)

/-- The signed local append expression evaluated under the actual positive prior. -/
def historyMarkedPriorGenerator : ℝ :=
  ∑ j, ∫ p : HistoryMarked dependent E × E,
    F (historyMarkedAppend hsymm j p) * a p.2
      ∂(historyMarkedPrior dependent Δ t π a).prod π

omit ha habound hsmall

/-- The genuine prior generator equals the source reference polynomial generator. -/
theorem historyMarkedPriorGenerator_eq_reference
    [IsProbabilityMeasure π] {a : E → ℝ} (ha : Measurable a)
    (habound : ∀ e, |a e| ≤ B)
    (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    {F : HistoryMarked dependent E → ℝ} :
    historyMarkedPriorGenerator hsymm Δ t π a F =
      historyMarkedGeneratorExpectation hsymm (historyReferenceRho Δ) t
        (historyMarkedReference dependent Δ π) π a F := by
  unfold historyMarkedPriorGenerator historyMarkedGeneratorExpectation
  apply Finset.sum_congr rfl
  intro j hj
  have hm : Measurable (fun p : HistoryMarked dependent E × E =>
      ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a p.1)) :=
    (historyMarkedDensity_measurable dependent t ha).ennreal_ofReal.comp measurable_fst
  rw [historyMarkedPrior_eq_withDensity ha,
    prod_withDensity_left (historyMarkedDensity_measurable dependent t ha).ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  have hp :=
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans (historyMarkedDensity_bounds hrefl hsymm hlabels (historyReferenceRho_pos Δ) ht hB habound hsmall p.1).1
  simp only [ENNReal.toReal_ofReal hp, smul_eq_mul]
  ring
end

section
/-!
# Endpoint regularity and absolute continuity of the actual history prior
-/

set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {dependent : J → J → Prop} (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {Δ : ℕ}
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) {ρ T B : ℝ} (hρ : 0 < ρ)
  (hT : 0 ≤ T) (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E]
  (μ : Measure (HistoryMarked dependent E)) [IsProbabilityMeasure μ] {a : E → ℝ}
  (ha : Measurable a) (habound : ∀ e, |a e| ≤ B)
  (hsmall : T * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) {F : HistoryMarked dependent E → ℝ}
  (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ h, |F h| ≤ M)
include hrefl hsymm hlabels hρ hB habound hsmall

/-- The actual finite density has a Lipschitz constant uniform over unbounded histories. -/
theorem historyMarkedDensity_lipschitzOn
    (h : HistoryMarked dependent E) :
    LipschitzOnWith ⟨ρ⁻¹ * (Fintype.card J : ℝ) * B * (3 / 2 : ℝ) ^ Fintype.card J, by positivity⟩
      (fun t => historyMarkedDensity dependent ρ t a h) (Icc 0 T) := by
  apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun u hu => (historyMarkedDensity_hasDerivAt ρ u a h).hasDerivWithinAt)
  intro u hu
  apply NNReal.coe_le_coe.1
  change ‖historyMarkedDensityDerivative dependent ρ u a h‖ ≤ _
  rw [Real.norm_eq_abs]
  exact historyMarkedDensityDerivative_bound hrefl hsymm hlabels ρ u B hρ hu.1 hB a habound
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hB) hρ.le).trans hsmall) h

omit hρ hB habound hsmall

include hρ hB ha habound hsmall hF hM hFbound

/-- Actual history expectations are Lipschitz on the closed source interval. -/
theorem historyMarkedExpectation_lipschitzOn :
    LipschitzOnWith ⟨M * (ρ⁻¹ * (Fintype.card J : ℝ) * B * (3 / 2 : ℝ) ^ Fintype.card J), by positivity⟩
      (historyMarkedExpectation ρ μ a F) (Icc 0 T) := by
  let D := ρ⁻¹ * (Fintype.card J : ℝ) * B * (3 / 2 : ℝ) ^ Fintype.card J
  have hs : ∀ u ∈ Icc 0 T, u * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2) := fun u hu =>
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hB) hρ.le).trans hsmall
  have hi :=
    fun u hu => show Integrable (fun h => F h * historyMarkedDensity dependent ρ u a h) μ by
      apply Integrable.of_bound (hF.mul (historyMarkedDensity_measurable dependent u ha)).aestronglyMeasurable
        (M * (3 / 2 : ℝ) ^ Fintype.card J)
      apply Eventually.of_forall
      intro h
      change ‖F h * historyMarkedDensity dependent ρ u a h‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      have hb := historyMarkedDensity_bounds hrefl hsymm hlabels hρ hu.1 hB habound (hs u hu) h
      have hp :=
        (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
      rw [abs_of_nonneg hp]
      exact mul_le_mul (hFbound h) hb.2 hp hM
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [Real.dist_eq, historyMarkedExpectation, historyMarkedExpectation, ← integral_sub (hi u hu) (hi v hv)]
  change ‖∫ h, F h * historyMarkedDensity dependent ρ u a h - F h * historyMarkedDensity dependent ρ v a h ∂μ‖ ≤
    M * D * dist u v
  have hb : ∀ᵐ h ∂μ, ‖F h * historyMarkedDensity dependent ρ u a h - F h * historyMarkedDensity dependent ρ v a h‖ ≤
      M * D * dist u v := by
    apply Eventually.of_forall
    intro h
    rw [← mul_sub, norm_mul, Real.norm_eq_abs]
    have hl := (historyMarkedDensity_lipschitzOn hrefl hsymm hlabels hρ hB habound hsmall h).dist_le_mul u hu v hv
    rw [dist_eq_norm] at hl
    change ‖historyMarkedDensity dependent ρ u a h - historyMarkedDensity dependent ρ v a h‖ ≤ D * dist u v at hl
    exact (mul_le_mul_of_nonneg_right (hFbound h) (norm_nonneg _)).trans
      (by nlinarith)
  simpa using norm_integral_le_of_norm_le_const hb

include hT

end

section
/-!
# Invariant observable laws derived from genuine conditional local annihilation
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {dependent : J → J → Prop} (hrefl : ∀ j, dependent j j)
  {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i} {Δ : ℕ} (hΔ : 1 ≤ Δ)
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) {T t B : ℝ} (hT : 0 ≤ T)
  (ht : 0 ≤ t) (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
  {π : Measure E} [IsProbabilityMeasure π] {a : E → ℝ} (ha : Measurable a)
  (habound : ∀ e, |a e| ≤ B)
include hrefl hΔ hlabels ht hB ha habound

omit ht
include hT

/-- An annihilated bounded observable has the same expectation throughout the closed source interval. -/
theorem historyMarkedPrior_invariant_observable
    (hsmall : T * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    {F : HistoryMarked dependent E → ℝ} (hF : Measurable F)
    (M : ℝ) (hM : 0 ≤ M) (hFbound : ∀ h, |F h| ≤ M)
    (hkill : ∀ j h, ∫ e, F (historyMarkedAppend hsymm j (h, e)) * a e ∂π = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ h, F h ∂historyMarkedPrior dependent Δ t π a) = ∫ h, F h ∂historyMarkedReference dependent Δ π := by
  let μ := historyMarkedReference dependent Δ π
  let := historyMarkedReference_probability hrefl hsymm hΔ hlabels π
  let f := historyMarkedExpectation (historyReferenceRho Δ) μ a F
  have hs : ∀ u ∈ Icc 0 T, u * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2) := fun u hu =>
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hB)
      (historyReferenceRho_pos Δ).le).trans hsmall
  have hAC : AbsolutelyContinuousOnInterval f 0 T :=
    by
      have hl := historyMarkedExpectation_lipschitzOn hrefl hsymm hlabels
        (historyReferenceRho_pos Δ) hB
        μ ha habound hsmall hF hM hFbound
      rw [← uIcc_of_le hT] at hl
      exact hl.absolutelyContinuousOnInterval
  have hn0 : ∀ᵐ u : ℝ, u ≠ 0 := by rw [ae_iff]; simp
  have hnT : ∀ᵐ u : ℝ, u ≠ T := by rw [ae_iff]; simp
  have hzero : ∀ᵐ u : ℝ, u ∈ uIcc 0 T → HasDerivAt f 0 u := by
    filter_upwards [hn0, hnT] with u hu0 huT hu
    rw [uIcc_of_le hT] at hu
    have hd := historyMarkedExpectation_weak_transport hrefl hsymm hΔ hlabels
      T B (lt_of_le_of_ne hu.1 (Ne.symm hu0)) (lt_of_le_of_ne hu.2 huT) hB
      π ha habound hsmall hF hM hFbound
    have historyMarkedGeneratorExpectation_eq_zero :
        historyMarkedGeneratorExpectation hsymm (historyReferenceRho Δ) u
          (historyMarkedReference dependent Δ π) π a F = 0 := by
      let μ := historyMarkedReference dependent Δ π
      let := historyMarkedReference_probability hrefl hsymm hΔ hlabels π
      unfold historyMarkedGeneratorExpectation
      apply Finset.sum_eq_zero
      intro j hj
      let G := fun p : HistoryMarked dependent E × E =>
        F (historyMarkedAppend hsymm j p) * a p.2 *
          historyMarkedDensity dependent (historyReferenceRho Δ) u a p.1
      have hInt : Integrable G (μ.prod π) := by
        apply Integrable.of_bound
          (((hF.comp (historyMarkedAppend_measurable hsymm j)).mul (ha.comp measurable_snd)).mul
            ((historyMarkedDensity_measurable dependent u ha).comp measurable_fst)).aestronglyMeasurable (M * B * (3 / 2 : ℝ) ^ Fintype.card J)
        apply Eventually.of_forall
        intro p
        change ‖F (historyMarkedAppend hsymm j p) * a p.2 *
          historyMarkedDensity dependent (historyReferenceRho Δ) u a p.1‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hb := historyMarkedDensity_bounds hrefl hsymm hlabels (historyReferenceRho_pos Δ) hu.1 hB habound (hs u hu) p.1
        have hp : 0 ≤ historyMarkedDensity dependent (historyReferenceRho Δ) u a p.1 :=
          (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
        rw [abs_of_nonneg hp]
        exact mul_le_mul (mul_le_mul (hFbound _) (habound _) (abs_nonneg _) hM) hb.2 hp (mul_nonneg hM hB)
      change (∫ p, G p ∂μ.prod π) = 0
      rw [integral_prod G hInt]
      have hin : ∀ h, ∫ e, G (h, e) ∂π = 0 := by
        intro h
        dsimp only [G]
        rw [integral_mul_const, hkill j h, zero_mul]
      simp [*]
    rw [historyMarkedGeneratorExpectation_eq_zero] at hd
    exact hd
  obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero hzero
  rw [historyMarkedPrior_integral_eq_expectation hrefl hsymm Δ hlabels ht.1 hB π a ha habound (hs t ht) F]
  change f t = _
  rw [(hC t (by simp [*])).trans
    (hC 0 (by simp)).symm]
  simp [f, μ, historyMarkedExpectation, historyMarkedDensity_zero]
end

section
/-!
# Invariant pushforward law from actual conditional signed update annihilation
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Actual weak transport and local signed annihilation prove equality of pushforward laws.
The hypothesis is the local packet integral for indicators; law invariance is the conclusion. -/
theorem historyMarkedPrior_invariant_law {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i}
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    {E X : Type*} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace X]
    {π : Measure E} [IsProbabilityMeasure π] {a : E → ℝ} (ha : Measurable a)
    (hcenter : ∫ e, a e ∂π = 0) (habound : ∀ e, |a e| ≤ B)
    (hsmall : T * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    {f : HistoryMarked dependent E → X} (hf : Measurable f)
    (hkill : ∀ j h S, MeasurableSet S →
      ∫ e, (S.indicator (fun _ : X => (1 : ℝ)))
        (f (historyMarkedAppend hsymm j (h, e))) * a e ∂π = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measure.map f (historyMarkedPrior dependent Δ t π a) =
      Measure.map f (historyMarkedReference dependent Δ π) := by
  let := historyMarkedPrior_probability hrefl hsymm hΔ hlabels ht.1 hB
    (Integrable.of_bound ha.aestronglyMeasurable B
      (Eventually.of_forall fun e => by bound)) hcenter habound
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hB) (historyReferenceRho_pos Δ).le).trans
      hsmall)
  let := historyMarkedReference_probability hrefl hsymm hΔ hlabels π
  ext S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  let F := (f ⁻¹' S).indicator (fun _ : HistoryMarked dependent E => (1 : ℝ))
  have he := historyMarkedPrior_invariant_observable hrefl hΔ hlabels hT hB ha habound hsmall
      ((measurable_const : Measurable (fun _ : HistoryMarked dependent E => (1 : ℝ))).indicator (hf hS)) 1 (by norm_num) (by
        intro h
        by_cases hh : f h ∈ S <;> simp [F, hh]) (by
        solve_by_elim) ht
  change (∫ h, (f ⁻¹' S).indicator (1 : HistoryMarked dependent E → ℝ) h
    ∂historyMarkedPrior dependent Δ t π a) =
      ∫ h, (f ⁻¹' S).indicator (1 : HistoryMarked dependent E → ℝ) h
        ∂historyMarkedReference dependent Δ π at he
  rw [integral_indicator_one (hf hS), integral_indicator_one (hf hS)] at he
  exact he
end

end NearlyMinimax
