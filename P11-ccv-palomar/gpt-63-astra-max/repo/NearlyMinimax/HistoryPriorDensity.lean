module

public import NearlyMinimax.HistoryComponents

@[expose] public section

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace NearlyMinimax

/-!
# Finite history shapes and well-defined local state updates

Shapes are quotients of finite piece words by exchanges of consecutive
independent pieces. The state obtained by applying the marked updates descends
to this quotient. Commutativity of disjoint pointwise-affine patch updates and
separate response-coordinate updates is proved concretely.
-/

inductive IndependentHistoryExchange {α : Type*} (independent : α → α → Prop) : List α → List α → Prop
  | swap (before after : List α) (x y : α) (hxy : independent x y) :
      IndependentHistoryExchange independent (before ++ x :: y :: after) (before ++ y :: x :: after)

def historyShapeSetoid {α : Type*} (independent : α → α → Prop) : Setoid (List α) where
  r := Relation.EqvGen (IndependentHistoryExchange independent)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

def HistoryShape {α : Type*} (independent : α → α → Prop) := Quotient (historyShapeSetoid independent)

def historyWordState {α X : Type*} (update : α → X → X) (initial : X) (word : List α) : X :=
  word.foldl (fun state piece => update piece state) initial

instance historyShape_countable {α : Type*} [Countable α] (independent : α → α → Prop) :
    Countable (HistoryShape independent) := by
  unfold HistoryShape
  infer_instance

section
variable {X : Type*} (P Q patch : Set X) (A B C D : X → ℝ) (hPQ : Disjoint P Q)
  (state : X → ℝ)

def affinePatchUpdate : X → ℝ := by
  classical
  exact fun x => if x ∈ patch then A x * state x + B x else state x

include hPQ

end

section
variable {α X E : Type*} [DecidableEq α] {i : α} (j : α) (patch : Set X) (A B : X → ℝ)
  (response : E → E)

def responseCoordinateUpdate
    (state : α → E) : α → E := Function.update state j (response (state j))

def rawPatchUpdate
    (state : (X → ℝ) × (α → E)) : (X → ℝ) × (α → E) :=
  (affinePatchUpdate patch A B state.1, responseCoordinateUpdate j response state.2)

/-- The actual density/response patch updates commute at disjoint, distinct labels. -/
theorem rawPatchUpdate_commute {j : α}
    {P Q : Set X} {A B C D : X → ℝ} {f g : E → E}
    (hij : i ≠ j) (hPQ : Disjoint P Q) {state : (X → ℝ) × (α → E)} :
    rawPatchUpdate j Q C D g (rawPatchUpdate i P A B f state) =
      rawPatchUpdate i P A B f (rawPatchUpdate j Q C D g state) := Prod.ext (show affinePatchUpdate Q C D (affinePatchUpdate P A B state.1) =
          affinePatchUpdate P A B (affinePatchUpdate Q C D state.1) by
          classical
          funext x
          by_cases hxP : x ∈ P
          · simp [affinePatchUpdate, hxP, fun hxQ => Set.disjoint_left.1 hPQ hxP hxQ]
          · by_cases hxQ : x ∈ Q <;> simp [affinePatchUpdate, hxP, hxQ])
    (show responseCoordinateUpdate j g (responseCoordinateUpdate i f state.2) =
      responseCoordinateUpdate i f (responseCoordinateUpdate j g state.2) by
      unfold responseCoordinateUpdate
      grind)

end

section
/-!
# Dependent-pair projections determine a history shape

The projections of a word onto each dependent pair of labels are invariant
under consecutive independent exchanges. Conversely, equality of these
projections produces such exchanges, by moving the first letter through its
independent predecessors. This is the concrete injective encoding used for
the finite reference-law normalizer in `lower_heaps`.
-/

variable {J : Type*} [DecidableEq J]

def historyPairProjection (i j : J) (word : List J) : List J :=
  word.filter (fun x => decide (x = i ∨ x = j))

omit [DecidableEq J] in
theorem history_dependent_pair_members {dependent : J → J → Prop}
    (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    {i j x y : J} (hij : dependent i j) (hx : x = i ∨ x = j) (hy : y = i ∨ y = j) :
    dependent x y := by
  grind

section
variable {dependent : J → J → Prop} (hrefl : ∀ i, dependent i i)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {i j : J} (hij : dependent i j)
  {u v : List J}
include hrefl hsymm hij

theorem historyPairProjection_shape_invariant
    (h : Relation.EqvGen (IndependentHistoryExchange (fun a b => ¬ dependent a b)) u v) :
    historyPairProjection i j u = historyPairProjection i j v := by
  induction h with
  | rel _ _ h =>
    cases h with
    | swap before after x y hxy =>
      by_cases hx : x = i ∨ x = j
      · have hy : ¬ (y = i ∨ y = j) := fun hy => hxy (history_dependent_pair_members hrefl hsymm hij hx hy)
        simp [historyPairProjection, List.filter_append, hx, hy]
      · by_cases hy : y = i ∨ y = j <;> simp [historyPairProjection, List.filter_append, hx, hy]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end

theorem history_first_decomposition {a : J} {word : List J} (ha : a ∈ word) :
    ∃ before after, word = before ++ a :: after ∧ a ∉ before := by
  induction word with
  | nil => simp at ha
  | cons b word ih =>
    by_cases hba : b = a
    · subst b; exact ⟨[], word, rfl, by simp⟩
    grind

theorem historyPairProjection_prefix_head {a b : J} {before after : List J}
    (ha : a ∉ before) (hb : b ∈ before) :
    (historyPairProjection a b (before ++ a :: after)).head? = some b := by
  induction before with
  | nil => simp at hb
  | cons c before ih =>
    have hca : c ≠ a := fun h => ha (List.mem_cons.2 (Or.inl h.symm))
    by_cases hcb : c = b
    · subst c; simp [historyPairProjection]
    · simpa [historyPairProjection, hca, hcb] using ih (fun h => ha (List.mem_cons.2 (Or.inr h)))
        ((List.mem_cons.1 hb).resolve_left (Ne.symm hcb))

omit [DecidableEq J] in
theorem historyShapeRelation_cons {independent : J → J → Prop} {a : J} {u v : List J}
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
theorem historyShapeRelation_move_first {independent : J → J → Prop} {a : J} (before after : List J)
    (hbefore : ∀ b ∈ before, independent b a) :
    Relation.EqvGen (IndependentHistoryExchange independent) (before ++ a :: after) (a :: (before ++ after)) := by
  induction before with
  | nil => exact .refl _
  | cons b before ih =>
    exact .trans _ _ _ (historyShapeRelation_cons
      (ih (fun c hc => hbefore c (List.mem_cons_of_mem _ hc))))
      (.rel _ _ (IndependentHistoryExchange.swap [] (before ++ after) b a
        (hbefore b (List.mem_cons_self))))

/-- Equality of the actual dependent pair chains determines the history shape. -/
theorem historyShapeRelation_of_pair_projections {dependent : J → J → Prop}
    (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    {u v : List J} (hproj : ∀ i j, dependent i j → historyPairProjection i j u = historyPairProjection i j v) :
    Relation.EqvGen (IndependentHistoryExchange (fun a b => ¬ dependent a b)) u v := by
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
    have hmove := historyShapeRelation_move_first (independent := fun b c => ¬ dependent b c) before after
      (by
        intro b hb hba
        have hh := congrArg List.head? (hproj a b (hsymm hba))
        rw [hv, historyPairProjection_prefix_head ha hb] at hh
        have hab : a = b := by simpa [historyPairProjection] using hh
        grind)
    have hrest : ∀ i j, dependent i j → historyPairProjection i j u = historyPairProjection i j (before ++ after) := by
      intro i j hij
      have hm : historyPairProjection i j v = historyPairProjection i j (a :: (before ++ after)) := by
        rw [hv]
        exact historyPairProjection_shape_invariant hrefl hsymm hij hmove
      have hh := (hproj i j hij).trans hm
      by_cases hai : a = i ∨ a = j
      · simpa [historyPairProjection, hai] using hh
      · simpa [historyPairProjection, hai] using hh
    rw [hv]
    exact .trans _ _ _ (historyShapeRelation_cons (ih hrest)) (.symm _ _ hmove)

def historyShapePairCode {dependent : J → J → Prop}
    (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) :
    HistoryShape (fun a b => ¬ dependent a b) → ({p : J × J // dependent p.1 p.2} → List J) :=
  Quotient.lift (fun word p => historyPairProjection p.val.1 p.val.2 word)
    (fun _ _ h => funext (fun p => historyPairProjection_shape_invariant hrefl hsymm p.prop h))
end

section
/-!
# Actual shape multiplicities and finite pair-chain coding

For fixed label multiplicities, a shape injects into one fixed-length binary
chain for each unordered distinct dependent pair. Its cardinality is therefore
at most the product of the pair-interleaving bounds used in the paper.
-/

variable {J : Type*} [DecidableEq J]

section
variable {i : J} (dependent independent : J → J → Prop) (j : J) (word : List J)

theorem historyWord_count_shape_invariant {u v : List J}
    (h : Relation.EqvGen (IndependentHistoryExchange independent) u v) : u.count j = v.count j := by
  induction h with
  | rel _ _ h =>
    cases h with
    | swap before after x y hxy => grind
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def historyShapeMultiplicity :
    HistoryShape (fun a b => ¬ dependent a b) → ℕ :=
  Quotient.lift (List.count j) (fun _ _ h => historyWord_count_shape_invariant _ j h)

theorem historyShapeMultiplicity_out
    (g : HistoryShape (fun a b => ¬ dependent a b)) :
    (Quotient.out g).count j = historyShapeMultiplicity dependent j g := by
  change historyShapeMultiplicity dependent j (Quotient.mk _ (Quotient.out g)) = _
  exact congrArg (historyShapeMultiplicity dependent j) (Quotient.out_eq g)

abbrev HistoryMultiplicityShape (n : J → ℕ) :=
  {g : HistoryShape (fun a b => ¬ dependent a b) // ∀ j, historyShapeMultiplicity dependent j g = n j}

theorem historyPairProjection_symm :
    historyPairProjection i j word = historyPairProjection j i word := by
  unfold historyPairProjection
  grind

theorem historyPairProjection_self :
    historyPairProjection j j word = List.replicate (word.count j) j := by
  induction word with
  | nil => simp [historyPairProjection]
  | cons a word ih =>
    by_cases haj : a = j
    · subst a
      simpa [historyPairProjection, List.replicate_succ] using congrArg (List.cons j) ih
    · simpa [historyPairProjection, haj] using ih

end

section
variable {i j : J} (hij : i ≠ j) {word : List J}

def historyPairBits (i j : J) (word : List J) : List Bool :=
  (historyPairProjection i j word).map (fun x => decide (x = j))

include hij

theorem historyPairBits_length :
    (historyPairBits i j word).length = word.count i + word.count j := by
  have historyPairProjection_length :
      (historyPairProjection i j word).length = word.count i + word.count j := by
    induction word with
    | nil => simp [historyPairProjection]
    | cons a word ih =>
      by_cases hai : a = i
      · subst a
        simp [historyPairProjection] at ih
        simp [historyPairProjection, hij]
        omega
      · by_cases haj : a = j
        · subst a
          simp [historyPairProjection] at ih
          simp [historyPairProjection, Ne.symm hij]
          omega
        · simpa [historyPairProjection, List.count_cons, hai, haj] using ih
  rw [historyPairBits, List.length_map, historyPairProjection_length]

theorem historyPairBits_reconstruct :
    (historyPairBits i j word).map (fun b => if b then j else i) = historyPairProjection i j word := by
  unfold historyPairBits
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (historyPairProjection i j word)]
  apply List.map_congr_left
  intro x hx
  have hm := of_decide_eq_true (List.mem_filter.1 hx).2
  grind

theorem historyPairProjection_eq_of_bits_eq {u v : List J}
    (h : historyPairBits i j u = historyPairBits i j v) : historyPairProjection i j u = historyPairProjection i j v := by
  rw [← historyPairBits_reconstruct hij, ← historyPairBits_reconstruct hij, h]

end

abbrev HistoryOrderedDependentPair (dependent : J → J → Prop) [LinearOrder J] :=
  {p : J × J // p.1 < p.2 ∧ dependent p.1 p.2}

instance historyOrderedDependentPair_fintype [Fintype J] [LinearOrder J] (dependent : J → J → Prop) :
    Fintype (HistoryOrderedDependentPair dependent) := by
  unfold HistoryOrderedDependentPair
  exact Fintype.ofFinite _

section
variable (dependent : J → J → Prop) [LinearOrder J] (hrefl : ∀ i, dependent i i)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (n : J → ℕ)

def historyMultiplicityPairCode
    (g : HistoryMultiplicityShape dependent n) :
    ∀ p : HistoryOrderedDependentPair dependent, List.Vector Bool (n p.val.1 + n p.val.2) := fun p =>
  ⟨historyPairBits p.val.1 p.val.2 (Quotient.out g.val), by
    rw [historyPairBits_length p.prop.1.ne, historyShapeMultiplicity_out, historyShapeMultiplicity_out,
      g.prop p.val.1, g.prop p.val.2]⟩

include hrefl hsymm

theorem historyMultiplicityPairCode_injective :
    Function.Injective (historyMultiplicityPairCode dependent n) := by
  intro g h hcode
  have hproj : ∀ i j, dependent i j → historyPairProjection i j (Quotient.out g.val) = historyPairProjection i j (Quotient.out h.val) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact historyPairProjection_eq_of_bits_eq hlt.ne
        (congrArg Subtype.val (congrFun hcode ⟨⟨i, j⟩, hlt, hij⟩))
    · subst j
      rw [historyPairProjection_self, historyPairProjection_self, historyShapeMultiplicity_out,
        historyShapeMultiplicity_out, g.prop, h.prop]
    · rw [historyPairProjection_symm, historyPairProjection_symm j]
      exact historyPairProjection_eq_of_bits_eq hgt.ne
        (congrArg Subtype.val (congrFun hcode ⟨⟨j, i⟩, hgt, hsymm hij⟩))
  apply Subtype.ext
  exact (Quotient.out_eq g.val).symm.trans ((Quotient.sound (historyShapeRelation_of_pair_projections hrefl hsymm hproj)).trans (Quotient.out_eq h.val))

end

variable [Fintype J] [LinearOrder J] (dependent : J → J → Prop)
  (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  (n : J → ℕ)
include hrefl hsymm

end

section
/-!
# The actual dependent-degree shape-count exponent

Each distinct dependent pair contributes one binary interleaving. Counting
pair incidences label by label proves the exact exponent
`(Delta-1) * sum_j n_j` in the source reference-law estimate.
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

variable (dependent : J → J → Prop) (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {Δ : ℕ}
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) (j : J)

def historyIncidentPairs : Finset (HistoryOrderedDependentPair dependent) := by
  classical
  exact Finset.univ.filter (fun p => p.val.1 = j ∨ p.val.2 = j)

def historyPairOtherLabel
    (p : HistoryOrderedDependentPair dependent) : J := if p.val.1 = j then p.val.2 else p.val.1

theorem historyIncidentPair_reconstruct
    {p : HistoryOrderedDependentPair dependent} (hp : p ∈ historyIncidentPairs dependent j) :
    p.val = if j < historyPairOtherLabel dependent j p then
      (j, historyPairOtherLabel dependent j p) else (historyPairOtherLabel dependent j p, j) := by
  rcases p with ⟨⟨a, b⟩, hab, hdep⟩
  obtain ⟨_, hp⟩ := Finset.mem_filter.1 hp
  dsimp at hp ⊢
  rcases hp with rfl | rfl
  · simp [historyPairOtherLabel, hab]
  · simp [historyPairOtherLabel, hab.ne, not_lt_of_gt hab]

include hrefl hsymm in
theorem historyIncidentPairs_card_le :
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
      · rw [← hp]; exact p.prop.1.ne.symm
      grind
    · have hne : p.val.1 ≠ j := by grind
      have he : historyPairOtherLabel dependent j p = p.val.1 := by simp [historyPairOtherLabel, hne]
      rw [he]
      exact Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ _, by grind⟩⟩
  · intro p hp q hq hpq
    apply Subtype.ext
    rw [historyIncidentPair_reconstruct dependent j hp,
      historyIncidentPair_reconstruct dependent j hq, hpq]

theorem historyPairExponent_incidence (n : J → ℕ) :
    (∑ p : HistoryOrderedDependentPair dependent, (n p.val.1 + n p.val.2)) =
      ∑ j : J, (historyIncidentPairs dependent j).card * n j := by
  classical
  have hp : ∀ p : HistoryOrderedDependentPair dependent,
      n p.val.1 + n p.val.2 = ∑ j : J, if p.val.1 = j ∨ p.val.2 = j then n j else 0 := by
    intro p
    have ht : ∀ j : J, (if p.val.1 = j ∨ p.val.2 = j then n j else 0) =
        (if p.val.1 = j then n j else 0) + (if p.val.2 = j then n j else 0) := by
      intro j
      by_cases h1 : p.val.1 = j
      · have h2 : p.val.2 ≠ j := fun h => p.prop.1.ne (h1.trans h.symm)
        simp [h1, h2]
      · by_cases h2 : p.val.2 = j <;> simp [h1, h2]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp
  apply Eq.trans (Finset.sum_congr rfl (fun p _ => hp p))
  apply Eq.trans Finset.sum_comm
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_filter]
  simp [historyIncidentPairs]

include hrefl hsymm hlabels

/-- The exact finite-multiplicity shape bound in `lower_heaps`. -/
theorem historyMultiplicityShape_card_le_degree
    {n : J → ℕ} :
    Nat.card (HistoryMultiplicityShape dependent n) ≤ 2 ^ ((Δ - 1) * ∑ j : J, n j) := by
  calc
    _ ≤ ∏ p : HistoryOrderedDependentPair dependent, 2 ^ (n p.val.1 + n p.val.2) :=
      by
        have hh := Nat.card_le_card_of_injective (historyMultiplicityPairCode dependent n)
          (historyMultiplicityPairCode_injective dependent hrefl hsymm n)
        have hc : Nat.card (∀ p : HistoryOrderedDependentPair dependent, List.Vector Bool (n p.val.1 + n p.val.2)) =
            ∏ p : HistoryOrderedDependentPair dependent, 2 ^ (n p.val.1 + n p.val.2) := by
          rw [Nat.card_eq_fintype_card]
          simp only [Fintype.card_pi, card_vector, Fintype.card_bool]
        order
    _ = _ :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
      (by
        rw [historyPairExponent_incidence, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        exact Nat.mul_le_mul_right (n j) ((historyIncidentPairs_card_le dependent hrefl hsymm j).trans
          (Nat.sub_le_sub_right (hlabels j) 1)))
end

section
/-!
# Finite mass of the actual infinite history-shape reference law

The shape weight is `rho^length`, with the exact source
`rho = (1/2)^(Delta+1)`. Fixed-multiplicity fibers use the proved actual shape
count. Every finite shape sum is bounded by a product of finite geometric
sums, giving summability and the source normalizer bound `(4/3)^|labels|`.
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

section
variable (Δ : ℕ) (dependent : J → J → Prop) (word : List J)

def historyShapeLength
    (g : HistoryShape (fun a b => ¬ dependent a b)) : ℕ := ∑ j : J, historyShapeMultiplicity dependent j g

theorem historyShapeLength_mk :
    historyShapeLength dependent (Quotient.mk _ word) = word.length := show (∑ j : J, word.count j) = word.length by
      induction word with
      | nil => simp
      | cons a word ih =>
        have hc : ∀ j : J, (a :: word).count j = word.count j + if j = a then 1 else 0 := by
          grind
        simp_rw [hc]
        rw [Finset.sum_add_distrib, ih]
        simp

def historyReferenceRho : ℝ := (1 / 2 : ℝ) ^ (Δ + 1)

theorem historyReferenceRho_pos : 0 < historyReferenceRho Δ := by
  unfold historyReferenceRho
  positivity

theorem historyReferenceRho_times_degree_power (hΔ : 1 ≤ Δ) :
    historyReferenceRho Δ * (2 : ℝ) ^ (Δ - 1) = 1 / 4 := by
  have hc : Δ + 1 = (Δ - 1) + 2 := by omega
  unfold historyReferenceRho
  rw [hc, pow_add]
  trans ((1 / 2 : ℝ) * 2) ^ (Δ - 1) * (1 / 2 : ℝ) ^ 2
  · rw [mul_pow]; ring
  norm_num

end

variable (dependent : J → J → Prop) (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (Δ : ℕ) (hΔ : 1 ≤ Δ)
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
  (A : Finset (HistoryShape (fun a b => ¬ dependent a b))) (n : J → ℕ)

def historyShapeReferenceWeight
    (g : HistoryShape (fun a b => ¬ dependent a b)) : ℝ :=
  historyReferenceRho Δ ^ historyShapeLength dependent g

include hrefl hsymm hlabels

theorem historyFiniteMultiplicityFiber_card_le :
    (A.filter (fun g => (fun j => historyShapeMultiplicity dependent j g) = n)).card ≤
      2 ^ ((Δ - 1) * ∑ j : J, n j) := by
  classical
  let F := A.filter (fun g => (fun j => historyShapeMultiplicity dependent j g) = n)
  let f : F → HistoryMultiplicityShape dependent n := fun g =>
    ⟨g.val, fun j => congrFun (Finset.mem_filter.1 g.prop).2 j⟩
  let := Finite.of_injective _ (historyMultiplicityPairCode_injective dependent hrefl hsymm n)
  have hh := Nat.card_le_card_of_injective f (by
      intro g h heq
      grind)
  have hF : Nat.card F = F.card := by simp
  rw [hF] at hh
  exact hh.trans (historyMultiplicityShape_card_le_degree dependent hrefl hsymm hlabels)

include hΔ

theorem historyReferenceWeight_finite_sum_le :
    (∑ g ∈ A, historyShapeReferenceWeight dependent Δ g) ≤ (4 / 3 : ℝ) ^ Fintype.card J := by
  classical
  let code := fun g => (fun j => historyShapeMultiplicity dependent j g)
  let C := A.image code
  let N := (∑ n ∈ C, ∑ j : J, n j) + 1
  have hbox : C ⊆ Fintype.piFinset (fun _ : J => Finset.range N) := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro j
    have h1 : n j ≤ ∑ i : J, n i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : (∑ j : J, n j) ≤ ∑ m ∈ C, ∑ j : J, m j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn
    grind
  calc
    _ = _ :=
      (Finset.sum_fiberwise_of_maps_to (fun g hg => Finset.mem_image_of_mem code hg) _).symm
    _ ≤ ∑ n ∈ C, (1 / 4 : ℝ) ^ (∑ j : J, n j) := by
      apply Finset.sum_le_sum
      intro n hn
      classical
      have heq : (∑ g ∈ A.filter (fun g => (fun j => historyShapeMultiplicity dependent j g) = n),
          historyShapeReferenceWeight dependent Δ g) =
          ((A.filter (fun g => (fun j => historyShapeMultiplicity dependent j g) = n)).card : ℝ) *
            historyReferenceRho Δ ^ (∑ j : J, n j) := by
        trans ∑ _g ∈ A.filter (fun g => (fun j => historyShapeMultiplicity dependent j g) = n),
            historyReferenceRho Δ ^ (∑ j : J, n j)
        · apply Finset.sum_congr rfl
          intro g hg
          have he := (Finset.mem_filter.1 hg).2
          unfold historyShapeReferenceWeight historyShapeLength
          rw [he]
        simp
      rw [heq]
      trans (2 : ℝ) ^ ((Δ - 1) * ∑ j : J, n j) * historyReferenceRho Δ ^ (∑ j : J, n j)
      · apply mul_le_mul_of_nonneg_right _ (pow_nonneg (historyReferenceRho_pos Δ).le _)
        exact_mod_cast historyFiniteMultiplicityFiber_card_le dependent hrefl hsymm Δ hlabels A n
      rw [pow_mul, ← mul_pow, mul_comm, historyReferenceRho_times_degree_power Δ hΔ]
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg hbox (fun _ _ _ => by positivity)
    _ = ∏ _j : J, ∑ r ∈ Finset.range N, (1 / 4 : ℝ) ^ r := by
      simp_rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.sum_prod_piFinset (Finset.range N) (fun _ r => (1 / 4 : ℝ) ^ r)
    _ ≤ ∏ _j : J, (4 / 3 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro j hj
      have hh := history_finite_geom_sum_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1) N
      linarith
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

end

section
/-!
# Actual marked-history reference probability measure

The countable shape law uses the source weight `rho^length`. Conditional on a
shape, all of its marks have the independent finite product law. The source
shape-count argument proves finiteness, and the empty shape proves nonzero
mass, so normalization constructs a probability measure without a finiteness
or positivity assumption on the desired law.
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

instance historyShape_measurableSpace (independent : J → J → Prop) :
    MeasurableSpace (HistoryShape independent) := ⊤

abbrev HistoryMarked (dependent : J → J → Prop) (E : Type*) :=
  Σ g : HistoryShape (fun a b => ¬ dependent a b), Fin (historyShapeLength dependent g) → E

section
variable {dependent : J → J → Prop} {E : Type*} [MeasurableSpace E]
  (g : HistoryShape (fun a b => ¬ dependent a b))

/-- Each canonical history fiber is measurably included in the marked-history space. -/
theorem historyMarked_measurable_mk :
    Measurable (fun marks : Fin (historyShapeLength dependent g) → E => (⟨g, marks⟩ : HistoryMarked dependent E)) := by
  apply Measurable.of_le_map
  exact iInf_le _ g

/-- A map on histories is measurable exactly when it is measurable on every shape fiber. -/
theorem historyMarked_measurable_iff {E X : Type*}
    [MeasurableSpace E] [MeasurableSpace X] {f : HistoryMarked dependent E → X} :
    Measurable f ↔ ∀ g, Measurable (fun marks => f ⟨g, marks⟩) := by
  constructor
  · intro hf g
    exact hf.comp (historyMarked_measurable_mk g)
  · intro hf s hs
    change MeasurableSet[⨅ g, MeasurableSpace.map (Sigma.mk g)
      (inferInstance : MeasurableSpace (Fin (historyShapeLength dependent g) → E))] (f ⁻¹' s)
    rw [MeasurableSpace.measurableSet_iInf]
    solve_by_elim

/-- A countable disjoint union of Borel fibers has exactly their sum sigma-algebra. -/
theorem historySigma_borelSpace {I : Type*} [Countable I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] :
    BorelSpace (Sigma X) := by
  constructor
  apply le_antisymm
  · intro s hs
    let := borel (Sigma X)
    let : BorelSpace (Sigma X) := ⟨rfl⟩
    have hu : s = ⋃ i, Sigma.mk i '' (Sigma.mk i ⁻¹' s) := by
      ext x
      constructor
      · intro hx; exact Set.mem_iUnion.2 ⟨x.1, x.2, hx, rfl⟩
      · intro hx
        rcases Set.mem_iUnion.1 hx with ⟨i, y, hy, rfl⟩
        exact hy
    rw [hu]
    exact MeasurableSet.iUnion fun i =>
      (Topology.IsClosedEmbedding.sigmaMk (i := i)).measurableEmbedding.measurableSet_image' (MeasurableSpace.measurableSet_iInf.1 hs i)
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    rw [MeasurableSpace.measurableSet_iInf]
    intro i
    exact (hs.preimage continuous_sigmaMk).measurableSet

/-- The chosen representative has exactly the intrinsic number of pieces. -/
theorem historyShapeLength_out :
    historyShapeLength dependent g = g.out.length := by
  have hh := congrArg (historyShapeLength dependent) (Quotient.out_eq g)
  rw [historyShapeLength_mk] at hh
  omega

/-- Label evaluations in the canonical word of a shape. -/
def historyShapeCanonicalLabels : Fin (historyShapeLength dependent g) → J :=
  fun i => g.out.get (Fin.cast (historyShapeLength_out g) i)

end

omit [Fintype J] [LinearOrder J] in
/-- Finite marked update recursion is measurable for measurable local updates. -/
theorem historyMarked_indexFold_measurable {E X : Type*}
    [MeasurableSpace E] [MeasurableSpace X] {update : J → E → X → X}
    (hu : ∀ j, Measurable (fun ex : E × X => update j ex.1 ex.2))
    {n : ℕ} (labels : Fin n → J) (indices : List (Fin n))
    (f : (Fin n → E) → X) (hf : Measurable f) :
    Measurable (fun marks => indices.foldl (fun state i => update (labels i) (marks i) state) (f marks)) := by
  induction indices generalizing f with
  | nil => exact hf
  | cons i indices ih =>
    fun_prop

section
variable (dependent : J → J → Prop) {E X : Type*}

/-- The actual finite recursion on a canonical marked representative. -/
def historyMarkedRawState
    (update : J → E → X → X) (initial : X) (h : HistoryMarked dependent E) : X :=
  (List.ofFn (fun i : Fin (historyShapeLength dependent h.1) => i)).foldl
    (fun state i => update (historyShapeCanonicalLabels h.1 i) (h.2 i) state) initial

variable {dependent}

/-- No measurability of a desired law is assumed: it follows from the finite recursion. -/
theorem historyMarkedRawState_measurable
    [MeasurableSpace E] [MeasurableSpace X] {update : J → E → X → X}
    (hu : ∀ j, Measurable (fun ex : E × X => update j ex.1 ex.2)) {initial : X} :
    Measurable (historyMarkedRawState dependent update initial) := by
  rw [historyMarked_measurable_iff]
  intro g
  unfold historyMarkedRawState
  exact historyMarked_indexFold_measurable hu
    (historyShapeCanonicalLabels g) (List.ofFn (fun i : Fin (historyShapeLength dependent g) => i))
    (fun _ => initial) measurable_const

end

variable (dependent : J → J → Prop) (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (Δ : ℕ) (hΔ : 1 ≤ Δ)
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) {E : Type*}
  [MeasurableSpace E] (π : Measure E)

/-- The unnormalized source measure: countably many shapes, independently marked. -/
def historyMarkedReferenceRaw : Measure (HistoryMarked dependent E) :=
  Measure.sum fun g => ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) •
    Measure.map (Sigma.mk g) (Measure.pi fun _ : Fin (historyShapeLength dependent g) => π)

theorem historyMarkedReferenceRaw_univ
    [IsProbabilityMeasure π] :
    historyMarkedReferenceRaw dependent Δ π Set.univ =
      ∑' g, ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) := by
  unfold historyMarkedReferenceRaw
  simp

/-- The empty shape contributes exactly one unit of raw reference mass. -/
theorem historyMarkedReferenceRaw_univ_one_le
    [IsProbabilityMeasure π] :
    1 ≤ historyMarkedReferenceRaw dependent Δ π Set.univ := by
  rw [historyMarkedReferenceRaw_univ]
  let empty : HistoryShape (fun a b => ¬ dependent a b) := Quotient.mk _ []
  have he : ENNReal.ofReal (historyShapeReferenceWeight dependent Δ empty) = 1 := by
    simp [empty, historyShapeReferenceWeight, historyShapeLength_mk]
  rw [← he]
  exact ENNReal.le_tsum (f := fun g => ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g)) empty

include hrefl hsymm hΔ hlabels in
theorem historyMarkedReferenceRaw_finite
    [IsProbabilityMeasure π] :
    IsFiniteMeasure (historyMarkedReferenceRaw dependent Δ π) := by
  constructor
  rw [historyMarkedReferenceRaw_univ]
  exact (show Summable (historyShapeReferenceWeight dependent Δ) from summable_of_sum_le (fun _ => pow_nonneg
  (historyReferenceRho_pos Δ).le _)
    (historyReferenceWeight_finite_sum_le dependent hrefl hsymm Δ hΔ hlabels)).tsum_ofReal_lt_top

/-- The normalized actual infinite marked-history reference law `tau_0`. -/
def historyMarkedReference : Measure (HistoryMarked dependent E) :=
  (historyMarkedReferenceRaw dependent Δ π Set.univ)⁻¹ • historyMarkedReferenceRaw dependent Δ π

include hrefl hsymm hΔ hlabels

variable {dependent Δ}

theorem historyMarkedReference_probability
    [IsProbabilityMeasure π] :
    IsProbabilityMeasure (historyMarkedReference dependent Δ π) := by
  let :=
    historyMarkedReferenceRaw_finite dependent hrefl hsymm Δ hΔ hlabels π
  unfold historyMarkedReference
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ (measure_ne_top _ _)
  have hh := historyMarkedReferenceRaw_univ_one_le dependent Δ π
  positivity
end

section
/-!
# The actual positive polynomial density on independently marked histories

Each history is evaluated in its canonical word. Its signed weight is the
proved finite upper-set polynomial, not a prescribed prior density.
-/

set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [LinearOrder J]

section
variable (dependent : J → J → Prop) (ρ t : ℝ) {E : Type*} (a : E → ℝ)
  (h : HistoryMarked dependent E)

/-- The signed mark at an actual canonical heap occurrence. -/
def historyMarkedPieceWeight
    (x : WordHeapPiece h.1.out dependent) : ℝ :=
  a (h.2 (Fin.cast (historyShapeLength_out h.1).symm x.position))

/-- The source upper-set polynomial on the actual marked dependency heap. -/
def historyMarkedDensity : ℝ :=
  historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ Finset.univ t

end

section
variable {I A : Type*} (dependent : J → J → Prop) (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {Δ : ℕ}
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) {ρ : ℝ} (t : ℝ) {E : Type*}
  [Fintype I] [DecidableEq I] [DecidableEq A] [MeasurableSpace E] {π : Measure E}
  [IsProbabilityMeasure π] {a : E → ℝ} (ha : Measurable a)
include ha

theorem historyMarkedDensity_fiber_measurable
    (g : HistoryShape (fun i j => ¬ dependent i j)) :
    Measurable (fun marks => historyMarkedDensity dependent ρ t a ⟨g, marks⟩) := by
  classical
  unfold historyMarkedDensity
  simp_rw [historyScaledUpperDensity_eq_components, historyComponentWeight]
  change Measurable (fun marks : Fin (historyShapeLength dependent g) → E =>
    ∑ P ∈ historyUpperSets (Finset.univ : Finset (WordHeapPiece g.out dependent)),
      (t / ρ) ^ P.card * historyOrderVolume P * ∏ x ∈ P,
        a (marks (Fin.cast (historyShapeLength_out g).symm x.position)))
  fun_prop

theorem historyMarkedDensity_measurable :
    Measurable (historyMarkedDensity dependent ρ t a) :=
  (historyMarked_measurable_iff).2
    (historyMarkedDensity_fiber_measurable dependent t ha)

omit ha
include hrefl hsymm hlabels

variable {dependent t}

/-- The source positivity interval is uniform over all shapes and all bounded marks. -/
theorem historyMarkedDensity_bounds {B : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (hB : 0 ≤ B)
    {E : Type*} {a : E → ℝ} (ha : ∀ e, |a e| ≤ B)
    (hsmall : t * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) (h : HistoryMarked dependent E) :
    (1 / 2 : ℝ) ^ Fintype.card J ≤ historyMarkedDensity dependent ρ t a h ∧
      historyMarkedDensity dependent ρ t a h ≤ (3 / 2 : ℝ) ^ Fintype.card J :=
  by
    let word := h.1.out
    have hb := historyUpperDensity_bounds_of_degree_bound (historyMarkedPieceWeight dependent a h) hρ ht hB
      (fun _ => ha _) (by
        intro x
        change (wordHeapCoverGraph word dependent).degree x ≤ 2 * Δ
        exact (wordHeapCoverGraph_degree_le hrefl hsymm x).trans (Nat.mul_le_mul_left 2 (hlabels _))) (by
          grind)
    have hc := wordHeap_maximal_card_le_labels hrefl hsymm (Finset.univ : Finset (WordHeapPiece word dependent))
    refine ⟨?_, ?_⟩
    · exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hc).trans hb.1
    · exact hb.2.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hc)

omit hrefl hsymm hlabels

/-- A finite product over selected independent coordinates factors into expectations. -/
theorem historyIntegral_pi_finset_prod
    {S : Finset I} :
    (∫ marks : I → E, ∏ i ∈ S, a (marks i) ∂Measure.pi (fun _ => π)) =
      ∏ _i ∈ S, ∫ e, a e ∂π := by
  classical
  have hp : ∀ marks : I → E, (∏ i : I, if i ∈ S then a (marks i) else 1) =
      ∏ i ∈ S, a (marks i) := fun marks => Finset.prod_ite_mem_eq S _
  simp_rw [← hp]
  rw [integral_fintype_prod_eq_prod (fun (i : I) (e : E) => if i ∈ S then a e else 1)]
  refine Eq.trans ?_ (Finset.prod_ite_mem_eq S _)
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hS : i ∈ S <;> simp [hS]

/-- Selected independent mark products factor even with an injective piece indexing. -/
theorem historyIntegral_pi_indexed_prod
    {index : A → I} (hi : Function.Injective index) (P : Finset A) :
    (∫ marks : I → E, ∏ x ∈ P, a (marks (index x)) ∂Measure.pi (fun _ => π)) =
      ∏ _x ∈ P, ∫ e, a e ∂π := by
  have hp : ∀ marks : I → E, (∏ i ∈ P.image index, a (marks i)) =
      ∏ x ∈ P, a (marks (index x)) := fun marks => Finset.prod_image hi.injOn
  refine Eq.trans ?_ <| Eq.trans (historyIntegral_pi_finset_prod) (Finset.prod_image hi.injOn)
  simp [*]

theorem historyIntegrable_pi_indexed_prod
    (ha : Integrable a π) {index : A → I}
    (hi : Function.Injective index) (P : Finset A) :
    Integrable (fun marks : I → E => ∏ x ∈ P, a (marks (index x))) (Measure.pi (fun _ => π)) := by
  have hp :
      Integrable (fun marks : I → E => ∏ i ∈ (P.image index), a (marks i)) (Measure.pi (fun _ => π)) := by
    let S := P.image index
    classical
    simpa only [Finset.prod_ite_mem_eq] using Integrable.fintype_prod (μ := fun _ : I => π)
        (f := fun i e => if i ∈ S then a e else 1)
        (fun i => by by_cases hi : i ∈ S <;> simp [hi, ha])
  simpa only [Finset.prod_image hi.injOn] using hp

end

variable {dependent : J → J → Prop} (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (Δ : ℕ) (hΔ : 1 ≤ Δ)
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) (ρ t : ℝ) {B : ℝ} (ht : 0 ≤ t)
  (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
  {a : E → ℝ} (ha : Integrable a π) (hcenter : ∫ e, a e ∂π = 0) (habound : ∀ e, |a e| ≤ B)
  (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
  (g : HistoryShape (fun i j => ¬ dependent i j))

/-- Occurrences in a canonical heap have distinct independent mark coordinates. -/
def historyMarkedPieceIndex : WordHeapPiece g.out dependent → Fin (historyShapeLength dependent g) :=
  fun x => Fin.cast (historyShapeLength_out g).symm x.position

include ha hcenter in
/-- Centering kills every nonempty upper-set monomial of the actual density. -/
theorem historyMarkedDensity_fiber_integral_one :
    (∫ marks, historyMarkedDensity dependent ρ t a ⟨g, marks⟩
      ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)) = 1 := by
  classical
  let index := historyMarkedPieceIndex g
  have hi : Function.Injective (historyMarkedPieceIndex g) := by
    intro x y hxy
    apply WordHeapPiece.ext
    exact Fin.cast_injective _ hxy
  unfold historyMarkedDensity
  simp_rw [historyScaledUpperDensity_eq_components, historyComponentWeight]
  change (∫ marks, ∑ P ∈ historyUpperSets (Finset.univ : Finset (WordHeapPiece g.out dependent)),
    (t / ρ) ^ P.card * historyOrderVolume P * ∏ x ∈ P, a (marks (index x))
    ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)) = 1
  rw [integral_finsetSum _ (fun P _ => (fun P =>
    (historyIntegrable_pi_indexed_prod ha hi P).const_mul _) P)]
  simp_rw [integral_const_mul, historyIntegral_pi_indexed_prod hi, hcenter]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro P hP hne
    rw [Finset.prod_const]
    simp [zero_pow (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hne))]
  simp

@[simp] theorem historyMarkedDensity_zero {E : Type*}
    (a : E → ℝ) (h : HistoryMarked dependent E) : historyMarkedDensity dependent ρ 0 a h = 1 := by
  unfold historyMarkedDensity historyScaledUpperDensity
  exact historyUpperDensity_at_zero _ _

/-- The actual polynomial tilts the independent marks within a shape. -/
def historyMarkedFiberPrior
    (π : Measure E) (a : E → ℝ)
    (g : HistoryShape (fun i j => ¬ dependent i j)) :
    Measure (Fin (historyShapeLength dependent g) → E) :=
  (Measure.pi (fun _ => π)).withDensity
    (fun marks => ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a ⟨g, marks⟩))

variable (dependent)

/-- The actual positive marked-history prior before source reference normalization. -/
def historyMarkedPriorRaw
    (π : Measure E) (a : E → ℝ) : Measure (HistoryMarked dependent E) :=
  Measure.sum fun g => ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) •
    Measure.map (Sigma.mk g) (historyMarkedFiberPrior Δ t π a g)

/-- The path uses exactly the same time-independent source normalizer. -/
def historyMarkedPrior
    (π : Measure E) (a : E → ℝ) : Measure (HistoryMarked dependent E) :=
  (historyMarkedReferenceRaw dependent Δ π Set.univ)⁻¹ • historyMarkedPriorRaw dependent Δ t π a

include hrefl hsymm hlabels ht hB ha hcenter habound hsmall

variable {dependent t Δ}

theorem historyMarkedPriorRaw_univ :
    historyMarkedPriorRaw dependent Δ t π a Set.univ = historyMarkedReferenceRaw dependent Δ π Set.univ := by
  rw [historyMarkedReferenceRaw_univ]
  unfold historyMarkedPriorRaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  congr 1
  funext g
  let : IsProbabilityMeasure (historyMarkedFiberPrior Δ t π a g) := by
    have he := historyMarkedDensity_fiber_integral_one (historyReferenceRho Δ) t ha hcenter g
    constructor
    unfold historyMarkedFiberPrior
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one he) (Filter.Eventually.of_forall (by
          intro marks
          have hb := historyMarkedDensity_bounds hrefl hsymm hlabels
            (historyReferenceRho_pos Δ) ht hB habound hsmall ⟨g, marks⟩
          exact (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1)), he]
    simp
  simp

include hΔ

/-- The source path of positive prior measures is genuinely constructed for the whole interval. -/
theorem historyMarkedPrior_probability :
    IsProbabilityMeasure (historyMarkedPrior dependent Δ t π a) := by
  let :=
    historyMarkedReferenceRaw_finite dependent hrefl hsymm Δ hΔ hlabels π
  constructor
  unfold historyMarkedPrior
  rw [Measure.smul_apply, historyMarkedPriorRaw_univ hrefl hsymm hlabels ht hB ha hcenter habound hsmall,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (historyMarkedReferenceRaw_univ_one_le dependent Δ π))) (measure_ne_top _ _)
end

section
/-!
# Integrating genuine conditional fiber bounds over the countable history reference
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- A uniform conditional fiber bound passes to the actual normalized countable reference law. -/
theorem historyMarkedReference_integral_le_of_fiber_bound {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
    (F : HistoryMarked dependent E → ℝ) (hF : Measurable F)
    {R C : ℝ} (hbound : ∀ h, |F h| ≤ R)
    (hconditional : ∀ g, (∫ marks, F ⟨g, marks⟩
      ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)) ≤ C) :
    (∫ h, F h ∂historyMarkedReference dependent Δ π) ≤ C := by
  let μ := historyMarkedReferenceRaw dependent Δ π
  let := historyMarkedReferenceRaw_finite dependent hrefl hsymm Δ hΔ hlabels π
  let :=
    historyMarkedReference_probability hrefl hsymm hΔ hlabels π
  have hi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable R
    (Eventually.of_forall fun h => by bound)
  have hc : Integrable (fun _ : HistoryMarked dependent E => C) μ := integrable_const C
  have hr : (∫ h, F h ∂μ) ≤ ∫ _ : HistoryMarked dependent E, C ∂μ := by
    change (∫ h, F h ∂Measure.sum _) ≤ ∫ _ : HistoryMarked dependent E, C ∂Measure.sum _
    rw [integral_sum_measure hi, integral_sum_measure hc]
    apply Summable.tsum_le_tsum (fun g => ?_)
      (hasSum_integral_measure hi).summable (hasSum_integral_measure hc).summable
    rw [integral_smul_measure, integral_smul_measure,
      integral_map (historyMarked_measurable_mk g).aemeasurable hF.aestronglyMeasurable,
      integral_map (historyMarked_measurable_mk g).aemeasurable measurable_const.aestronglyMeasurable]
    simp only [smul_eq_mul]
    simpa using mul_le_mul_of_nonneg_left (hconditional g) (ENNReal.toReal_nonneg)
  have he : (∫ h, F h ∂historyMarkedReference dependent Δ π) ≤
      ∫ _ : HistoryMarked dependent E, C ∂historyMarkedReference dependent Δ π := by
    unfold historyMarkedReference
    rw [integral_smul_measure, integral_smul_measure]
    gcongr
  simpa using he
end

section
/-!
# The constructed path is the source density tilt of the reference law
-/

set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {dependent : J → J → Prop} {Δ : ℕ} {t : ℝ} {E : Type*} [MeasurableSpace E]
  {π : Measure E} {a : E → ℝ} (ha : Measurable a)
include ha

/-- The actual unnormalized mixture is exactly the reference measure tilted by Phi. -/
theorem historyMarkedPriorRaw_eq_withDensity :
    historyMarkedPriorRaw dependent Δ t π a =
      (historyMarkedReferenceRaw dependent Δ π).withDensity
        (fun h => ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a h)) := by
  let p := fun h =>
    ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a h)
  have hm : ∀ g, Measure.map (fun marks => (⟨g, marks⟩ : HistoryMarked dependent E))
      (historyMarkedFiberPrior Δ t π a g) =
        (Measure.map (fun marks => (⟨g, marks⟩ : HistoryMarked dependent E))
          (Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π))).withDensity p := by
    intro g
    change Measure.map _ ((Measure.pi _).withDensity (p ∘ _)) = _
    ext s hs
    rw [Measure.map_apply (historyMarked_measurable_mk g) hs, withDensity_apply _ (hs.preimage
      (historyMarked_measurable_mk g)), withDensity_apply _ hs,
      Measure.restrict_map (historyMarked_measurable_mk g) hs, lintegral_map
        (historyMarkedDensity_measurable dependent t ha).ennreal_ofReal
        (historyMarked_measurable_mk g)]
    rfl
  change historyMarkedPriorRaw dependent Δ t π a = (historyMarkedReferenceRaw dependent Δ π).withDensity p
  unfold historyMarkedPriorRaw historyMarkedReferenceRaw
  rw [withDensity_sum]
  apply congrArg Measure.sum
  funext g
  rw [withDensity_smul_measure]
  simp [*]

/-- Thus the actual positive prior path uses precisely dnu_t = Phi_t d tau_0. -/
theorem historyMarkedPrior_eq_withDensity :
    historyMarkedPrior dependent Δ t π a =
      (historyMarkedReference dependent Δ π).withDensity
        (fun h => ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a h)) := by
  unfold historyMarkedPrior historyMarkedReference
  rw [withDensity_smul_measure, historyMarkedPriorRaw_eq_withDensity ha]
end

section
/-!
# Actual shape append and its reference-weight change

Appending a fixed label descends through independent exchanges, is injective
by the proved dependent-pair characterization, increases length by exactly one,
and multiplies the exact source reference weight by `rho`.
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

omit [Fintype J] [LinearOrder J] in
/-- Independent-exchange equivalence is preserved by an arbitrary suffix. -/
theorem historyShapeRelation_append {independent : J → J → Prop} {u v : List J}
    (h : Relation.EqvGen (IndependentHistoryExchange independent) u v) {suffix : List J} :
    Relation.EqvGen (IndependentHistoryExchange independent) (u ++ suffix) (v ++ suffix) := by
  induction h with
  | rel u v h =>
    cases h with
    | swap before after x y hxy =>
      simpa only [List.append_assoc, List.cons_append] using
        Relation.EqvGen.rel _ _ (IndependentHistoryExchange.swap before (after ++ suffix) x y hxy)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Appending an actual local-update label is well-defined on the history shape. -/
def historyShapeAppend (dependent : J → J → Prop) (j : J) :
    HistoryShape (fun a b => ¬ dependent a b) → HistoryShape (fun a b => ¬ dependent a b) :=
  Quotient.lift (fun word => Quotient.mk _ (word ++ [j]))
    (fun _ _ h => Quotient.sound (historyShapeRelation_append h))

omit [Fintype J] [LinearOrder J] in
@[simp] theorem historyShapeAppend_mk (dependent : J → J → Prop) (j : J) (word : List J) :
    historyShapeAppend dependent j (Quotient.mk _ word) = Quotient.mk _ (word ++ [j]) := rfl

variable (dependent : J → J → Prop) (Δ : ℕ) (j : J)
  (g : HistoryShape (fun a b => ¬ dependent a b))

@[simp] theorem historyShapeLength_append :
    historyShapeLength dependent (historyShapeAppend dependent j g) = historyShapeLength dependent g + 1 := by
  induction g using Quotient.inductionOn
  rename_i word
  rw [historyShapeAppend_mk, historyShapeLength_mk, historyShapeLength_mk]
  simp

end

section
/-!
# Actual order transport under an adjacent independent exchange

Finite word positions generate heap order by earlier dependent labels. Swapping
two adjacent independent positions preserves every generating relation and its
transitive closure. This supplies the order component of marked-coordinate
transport without assuming representative invariance of a density.
-/

variable {J : Type*} {n : ℕ}

section
variable (word : List J) (dependent : J → J → Prop) (labels : Fin n → J)

def historyPositionStep
    (x y : Fin n) : Prop := x < y ∧ dependent (labels x) (labels y)

variable {labels}

theorem historyAdjacent_swap_lt {dependent : J → J → Prop}
    {i j x y : Fin n} (hij : i.val + 1 = j.val)
    (hind : ¬ dependent (labels i) (labels j))
    (hxy : historyPositionStep dependent labels x y) :
    Equiv.swap i j x < Equiv.swap i j y := by
  have hlt := hxy.1
  by_cases hxi : x = i
  · subst x
    by_cases hyj : y = j
    · subst y; exact (hind hxy.2).elim
    · have hyi : y ≠ i := by intro he; subst y; simp at hlt
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyi hyj]
      change j.val < y.val
      omega
  grind

/-- The actual word heap relation is its dependency relation on positions. -/
theorem wordHeap_le_iff_position_reachable
    (x y : WordHeapPiece word dependent) :
    x ≤ y ↔ Relation.ReflTransGen (historyPositionStep dependent word.get) x.position y.position := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail hreach hstep ih => exact ih.tail hstep
  · intro h
    have hlift : ∀ {p q : Fin word.length},
        Relation.ReflTransGen (historyPositionStep dependent word.get) p q →
          Relation.ReflTransGen wordHeapStep (⟨p⟩ : WordHeapPiece word dependent) ⟨q⟩ := by
      intro p q hpq
      induction hpq with
      | refl => exact .refl
      | tail hreach hstep ih => exact ih.tail hstep
    bound

end

theorem historyEquiv_reachable_iff {A B : Type*} {e : A ≃ B}
    {r : A → A → Prop} {s : B → B → Prop}
    (hstep : ∀ x y, r x y ↔ s (e x) (e y)) (x y : A) :
    Relation.ReflTransGen r x y ↔ Relation.ReflTransGen s (e x) (e y) := by
  constructor
  · exact Relation.ReflTransGen.lift e (fun a b h => (hstep a b).1 h) x y
  · intro h
    have hlift := Relation.ReflTransGen.lift e.symm
      (r := s) (p := r) (fun a b h => by
        apply (hstep (e.symm a) (e.symm b)).2
        simpa only [e.apply_symm_apply] using h) (e x) (e y) h
    grind

/-- Actual dependency heaps are isomorphic when their generating positions are. -/
def wordHeapOrderIsoPosition {word word' : List J} {dependent : J → J → Prop}
    (e : Fin word.length ≃ Fin word'.length)
    (hstep : ∀ x y, historyPositionStep dependent word.get x y ↔
      historyPositionStep dependent word'.get (e x) (e y)) :
    WordHeapPiece word dependent ≃o WordHeapPiece word' dependent where
  toFun x := ⟨e x.position⟩
  invFun x := ⟨e.symm x.position⟩
  left_inv x := WordHeapPiece.ext (e.symm_apply_apply x.position)
  right_inv x := WordHeapPiece.ext (e.apply_symm_apply x.position)
  map_rel_iff' := by
    intro x y
    rw [wordHeap_le_iff_position_reachable, wordHeap_le_iff_position_reachable]
    exact (historyEquiv_reachable_iff hstep x.position y.position).symm

variable (labels : Fin n → J)

/-- Tuple positions and their actual finite word positions are canonically identical. -/
def historyTuplePositionEquiv : Fin (List.ofFn labels).length ≃ Fin n :=
  finCongr List.length_ofFn

theorem historyTuplePositionEquiv_get (i : Fin (List.ofFn labels).length) :
    (List.ofFn labels).get i = labels (historyTuplePositionEquiv labels i) := List.get_ofFn labels i

/-- The actual word-position permutation of an adjacent tuple exchange. -/
def historyTupleSwapPositions (i j : Fin n) :
    Fin (List.ofFn labels).length ≃ Fin (List.ofFn (labels ∘ Equiv.swap i j)).length :=
  (historyTuplePositionEquiv labels).trans
    ((Equiv.swap i j).trans (historyTuplePositionEquiv (labels ∘ Equiv.swap i j)).symm)

/-- Swapping adjacent independent updates constructs an actual dependency-heap order isomorphism. -/
def historyTupleSwapHeapIso {dependent : J → J → Prop}
    (hsymm : ∀ ⦃a b⦄, dependent a b → dependent b a)
    {i j : Fin n} (hij : i.val + 1 = j.val) (hind : ¬ dependent (labels i) (labels j)) :
    WordHeapPiece (List.ofFn labels) dependent ≃o
      WordHeapPiece (List.ofFn (labels ∘ Equiv.swap i j)) dependent :=
  wordHeapOrderIsoPosition (historyTupleSwapPositions labels i j) (by
    intro x y
    unfold historyPositionStep
    simp only [historyTuplePositionEquiv_get]
    have hx : (historyTuplePositionEquiv (labels ∘ Equiv.swap i j))
        (historyTupleSwapPositions labels i j x) = Equiv.swap i j (historyTuplePositionEquiv labels x) := by
      simp [historyTupleSwapPositions]
    have hy : (historyTuplePositionEquiv (labels ∘ Equiv.swap i j))
        (historyTupleSwapPositions labels i j y) = Equiv.swap i j (historyTuplePositionEquiv labels y) := by
      simp [historyTupleSwapPositions]
    rw [hx, hy]
    simp only [Function.comp_def, Equiv.swap_apply_self]
    constructor
    · intro h
      have hpos : historyPositionStep dependent labels (historyTuplePositionEquiv labels x)
          (historyTuplePositionEquiv labels y) := by
        refine ⟨?_, h.2⟩
        simpa [historyTuplePositionEquiv, finCongr] using h.1
      have he := historyAdjacent_swap_lt hij hind hpos
      exact ⟨by simpa [historyTupleSwapPositions, historyTuplePositionEquiv, finCongr] using he, h.2⟩
    · intro h
      have hnew : historyPositionStep dependent (labels ∘ Equiv.swap i j)
          (Equiv.swap i j (historyTuplePositionEquiv labels x))
          (Equiv.swap i j (historyTuplePositionEquiv labels y)) := by
        refine ⟨?_, ?_⟩
        · simpa [historyTupleSwapPositions, historyTuplePositionEquiv, finCongr] using h.1
        · simpa only [Function.comp_def, Equiv.swap_apply_self] using h.2
      have hind' : ¬ dependent ((labels ∘ Equiv.swap i j) i) ((labels ∘ Equiv.swap i j) j) := by
        simp only [Function.comp_def, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact fun hd => hind (hsymm hd)
      have he := historyAdjacent_swap_lt hij hind' hnew
      exact ⟨by simpa [historyTuplePositionEquiv, finCongr] using he, h.2⟩)
end

section
/-!
# Actual heap-density transport through order isomorphisms

The maximal-deletion coefficients and the polynomial density are proved
invariant under a genuine heap order isomorphism with transported marks.
Combined with adjacent-exchange heap isomorphisms, this is the finite algebra
needed before append/delete can be lifted to the reference law.
-/

variable {A B : Type*} [PartialOrder A] [PartialOrder B] [DecidableEq A] [DecidableEq B]

variable {e : A ≃o B} {weight : B → ℝ} (ρ : ℝ) (k : ℕ) (S : Finset A) {t : ℝ}

theorem historyMaximalPieces_orderIso_map :
    historyMaximalPieces (S.map e.toEquiv.toEmbedding) =
      (historyMaximalPieces S).map e.toEquiv.toEmbedding := by
  classical
  have hmem : ∀ (T : Finset A) (b : B), b ∈ T.map e.toEquiv.toEmbedding ↔ e.symm b ∈ T := by
    simp
  ext b
  rw [mem_historyMaximalPieces, hmem, hmem, mem_historyMaximalPieces]
  constructor
  · rintro ⟨hb, hm⟩
    refine ⟨hb, ?_⟩
    intro a ha hba
    apply e.injective
    simpa only [e.apply_symm_apply] using
      hm (e a) (Finset.mem_map.2 ⟨a, ha, rfl⟩) (by simpa only [e.apply_symm_apply] using e.monotone hba)
  · rintro ⟨hb, hm⟩
    refine ⟨hb, ?_⟩
    intro c hc hbc
    simpa only [e.apply_symm_apply] using congrArg e
      (hm (e.symm c) ((hmem S c).1 hc) (e.symm.monotone hbc))

/-- All genuine deletion coefficients are preserved, not just their eventual bounds. -/
theorem historyDeletionCoefficient_orderIso_map :
    historyDeletionCoefficient weight k (S.map e.toEquiv.toEmbedding) =
      historyDeletionCoefficient (weight ∘ e) k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [historyDeletionCoefficient_succ, historyDeletionCoefficient_succ,
      historyMaximalPieces_orderIso_map, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.map_erase, ih]
    rfl

/-- The actual upper-set density inherits invariance from its proved deletion polynomial. -/
theorem historyUpperDensity_orderIso_map :
    historyUpperDensity weight (S.map e.toEquiv.toEmbedding) t =
      historyUpperDensity (weight ∘ e) S t := by
  rw [historyUpperDensity_eq_deletionPolynomial, historyUpperDensity_eq_deletionPolynomial]
  unfold historyDeletionPolynomial
  rw [Finset.card_map]
  apply Finset.sum_congr rfl
  intro k hk
  rw [historyDeletionCoefficient_orderIso_map]

end

section
/-!
# Actual canonical-coordinate transport for marked independent exchanges
-/

variable {A : Type*} {n : ℕ}

variable (f : Fin n → A) (i j : Fin n) (hij : i.val + 1 = j.val)
include hij

theorem historyTuple_swap_take :
    (List.ofFn (f ∘ Equiv.swap i j)).take i.val = (List.ofFn f).take i.val := by
  apply List.ext_getElem (by simp)
  grind

theorem historyTuple_swap_drop :
    (List.ofFn (f ∘ Equiv.swap i j)).drop (j.val + 1) = (List.ofFn f).drop (j.val + 1) := by
  apply List.ext_getElem (by simp)
  grind

/-- The explicit word decomposition at two adjacent positions. -/
theorem historyTuple_adjacent_decomposition :
    List.ofFn f = (List.ofFn f).take i.val ++ f i :: f j :: (List.ofFn f).drop (j.val + 1) := by
  have hi : i.val < (List.ofFn f).length := by simp
  have hj : j.val < (List.ofFn f).length := by simp
  apply Eq.trans (List.take_append_drop _ _).symm
  rw [List.drop_eq_getElem_cons hi, hij, List.drop_eq_getElem_cons hj]
  simp
end

section
/-!
# Concrete coordinate transport for independent word exchanges
-/

variable {J : Type*}

/-- The actual word obtained by swapping the two distinguished adjacent positions. -/
theorem historyWord_swap_tuple {before after : List J} {a b : J} :
    let word := before ++ a :: b :: after
    let i : Fin word.length := ⟨before.length, by grind⟩
    let j : Fin word.length := ⟨before.length + 1, by grind⟩
    List.ofFn (word.get ∘ Equiv.swap i j) = before ++ b :: a :: after := by
  dsimp only
  let word := before ++ a :: b :: after
  let i : Fin word.length := ⟨before.length, by grind⟩
  let j : Fin word.length := ⟨before.length + 1, by grind⟩
  have hi : word.get i = a := by
    grind
  have hj : word.get j = b := by
    grind
  have hc := historyTuple_adjacent_decomposition (word.get ∘ Equiv.swap i j) i j (rfl)
  rw [historyTuple_swap_take word.get i j (rfl),
    historyTuple_swap_drop word.get i j (rfl)] at hc
  simp only [Function.comp_def, Equiv.swap_apply_left, Equiv.swap_apply_right, hi, hj,
    List.ofFn_get] at hc
  have ht : word.take i.val = before := by
    grind
  have hd : word.drop (j.val + 1) = after := by
    change (before ++ a :: b :: after).drop (before.length + 1 + 1) = after
    rw [List.drop_append]
    have hb : before.drop (before.length + 1 + 1) = [] := by
      rw [List.drop_eq_nil_iff]
      omega
    rw [hb, List.nil_append, show before.length + 1 + 1 - before.length = 2 by omega]
    rfl
  rw [ht, hd] at hc
  exact hc

variable {dependent : J → J → Prop} (hsymm : ∀ ⦃a b⦄, dependent a b → dependent b a)
  {u v : List J}
include hsymm

/-- The tuple exchange carries each piece's label with its occurrence. -/
theorem historyTupleSwapHeapIso_label
    {n : ℕ} {labels : Fin n → J} {i j : Fin n} {hij : i.val + 1 = j.val}
    {hind : ¬ dependent (labels i) (labels j)}
    (x : WordHeapPiece (List.ofFn labels) dependent) :
    wordHeapLabel (historyTupleSwapHeapIso labels hsymm hij hind x) = wordHeapLabel x := by
  simp [wordHeapLabel, historyTupleSwapHeapIso, wordHeapOrderIsoPosition,
    historyTupleSwapPositions, historyTuplePositionEquiv, finCongr,
    Function.comp_def]
  rfl

/-- Actual equivalent words carry the same labelled dependency heap. -/
theorem historyShapeRelation_heapIso
    (h : Relation.EqvGen (IndependentHistoryExchange (fun a b => ¬ dependent a b)) u v) :
    ∃ e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent,
      ∀ x, wordHeapLabel (e x) = wordHeapLabel x := by
  induction h with
  | rel u v h =>
    cases h with
    | swap before after a b hind =>
      let word := before ++ a :: b :: after
      let i : Fin word.length := ⟨before.length, by grind⟩
      let j : Fin word.length := ⟨before.length + 1, by grind⟩
      have hind' : ¬ dependent (word.get i) (word.get j) := by grind
      have he : ∃ e : WordHeapPiece (List.ofFn word.get) dependent ≃o
          WordHeapPiece (List.ofFn (word.get ∘ Equiv.swap i j)) dependent,
          ∀ x, wordHeapLabel (e x) = wordHeapLabel x :=
        ⟨historyTupleSwapHeapIso word.get hsymm (rfl) hind',
          historyTupleSwapHeapIso_label hsymm⟩
      rw [List.ofFn_get word, historyWord_swap_tuple] at he
      exact he
  | refl u => exact ⟨OrderIso.refl _, fun _ => rfl⟩
  | symm u v h ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.symm, ?_⟩
    intro x
    simpa only [e.apply_symm_apply] using (he (e.symm x)).symm
  | trans u v w h₁ h₂ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun x => (he₂ (e₁ x)).trans (he₁ x)⟩
end

section
/-!
# True finite mark-law and density transport through heap coordinates
-/

variable {J : Type*}

/-- Actual word occurrences and their mark coordinates. -/
def wordHeapPiecePositionEquiv (word : List J) (dependent : J → J → Prop) :
    WordHeapPiece word dependent ≃ Fin word.length where
  toFun := WordHeapPiece.position
  invFun i := ⟨i⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

variable {u v : List J} {dependent : J → J → Prop}
  (e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent) {E : Type*}
  [MeasurableSpace E] (marks : Fin u.length → E) (x : WordHeapPiece u dependent)

/-- A true heap isomorphism induces a bijection of actual mark coordinates. -/
def historyHeapCoordinateEquiv : Fin u.length ≃ Fin v.length :=
  (wordHeapPiecePositionEquiv u dependent).symm.trans
    (e.toEquiv.trans (wordHeapPiecePositionEquiv v dependent))

@[simp] theorem historyHeapCoordinateEquiv_position :
    historyHeapCoordinateEquiv e x.position = (e x).position := rfl

/-- This is the actual measurable coordinate insertion into another word representative. -/
def historyHeapMarkEquiv :
    (Fin u.length → E) ≃ᵐ (Fin v.length → E) :=
  MeasurableEquiv.piCongrLeft (fun _ => E) (historyHeapCoordinateEquiv e)

@[simp] theorem historyHeapMarkEquiv_position :
    historyHeapMarkEquiv e marks (e x).position = marks x.position := by
  simpa only [historyHeapMarkEquiv, historyHeapCoordinateEquiv_position] using MeasurableEquiv.piCongrLeft_apply_apply (historyHeapCoordinateEquiv e)
      (β := fun _ : Fin v.length => E) marks x.position
end

section
/-!
# Actual maximal-piece deletion inverts quotient append
-/

variable {J : Type*}

section
variable {word : List J} {dependent : J → J → Prop} (x : WordHeapPiece word dependent)
  (hx : x ∈ historyMaximalPieces Finset.univ) {independent : J → J → Prop}

/-- Shape equivalence can be prefixed by any word. -/
theorem historyShapeRelation_prefix {preword : List J}
    {u v : List J} (h : Relation.EqvGen (IndependentHistoryExchange independent) u v) :
    Relation.EqvGen (IndependentHistoryExchange independent) (preword ++ u) (preword ++ v) := by
  induction preword with
  | nil => exact h
  | cons a preword ih => exact historyShapeRelation_cons ih

/-- A piece can be moved to the last position precisely across independent following labels. -/
theorem historyShapeRelation_move_last {a : J} {after : List J}
    (hafter : ∀ b ∈ after, independent a b) :
    Relation.EqvGen (IndependentHistoryExchange independent) (a :: after) (after ++ [a]) := by
  induction after with
  | nil => exact .refl _
  | cons b after ih =>
    exact .trans _ _ _ (.rel _ _ (IndependentHistoryExchange.swap [] after a b
      (hafter b List.mem_cons_self)))
      (historyShapeRelation_cons (ih (fun c hc => hafter c (List.mem_cons_of_mem _ hc))))

/-- The concrete word obtained by deleting one specified actual occurrence. -/
def historyWordDeletePiece : List J :=
  word.take x.position.val ++ word.drop (x.position.val + 1)

include hx

/-- The actual word heap deletion has exactly the shape required by append. -/
theorem wordHeap_maximal_delete_shape :
    Relation.EqvGen (IndependentHistoryExchange (fun a b => ¬ dependent a b))
      word (historyWordDeletePiece x ++ [wordHeapLabel x]) := by
  have wordHeap_maximal_suffix_independent :
      ∀ b ∈ word.drop (x.position.val + 1), ¬ dependent (wordHeapLabel x) b := by
    intro b hb hdep
    obtain ⟨k, hk, hkb⟩ := List.mem_iff_getElem.1 hb
    have hybound : x.position.val + 1 + k < word.length := by
      simp only [List.length_drop] at hk
      omega
    let y : WordHeapPiece word dependent := ⟨⟨x.position.val + 1 + k, hybound⟩⟩
    have hylabel : wordHeapLabel y = b := by
      change word.get ⟨x.position.val + 1 + k, hybound⟩ = b
      rw [List.get_eq_getElem]
      simpa only [List.getElem_drop] using hkb
    have he := (mem_historyMaximalPieces.1 hx).2 y (Finset.mem_univ y)
      (wordHeapStep_le ⟨by dsimp [y]; change x.position.val < x.position.val + 1 + k; omega,
        by simpa only [hylabel] using hdep⟩)
    grind
  have hmove := historyShapeRelation_move_last (independent := fun a b => ¬ dependent a b) wordHeap_maximal_suffix_independent
  have hword : word = word.take x.position.val ++ wordHeapLabel x :: word.drop (x.position.val + 1) := by
    change word = word.take x.position.val ++ word.get x.position :: word.drop (x.position.val + 1)
    simp
  conv_lhs => rw [hword]
  simpa only [historyWordDeletePiece, List.append_assoc] using historyShapeRelation_prefix hmove

end

variable [Fintype J] [LinearOrder J]

/-- The concrete last occurrence in a word with an appended label. -/
def wordHeapAppendedPiece (word : List J) (dependent : J → J → Prop) (j : J) :
    WordHeapPiece (word ++ [j]) dependent := ⟨⟨word.length, by simp⟩⟩

omit [Fintype J] [LinearOrder J] in
@[simp] theorem wordHeapAppendedPiece_label {word : List J} {dependent : J → J → Prop} {j : J} :
    wordHeapLabel (wordHeapAppendedPiece word dependent j) = j := by
  unfold wordHeapLabel wordHeapAppendedPiece
  rw [List.get_eq_getElem, List.getElem_append_right (by rfl)]
  simp

omit [Fintype J] [LinearOrder J] in
theorem wordHeapAppendedPiece_maximal {word : List J} {dependent : J → J → Prop} {j : J} :
    wordHeapAppendedPiece word dependent j ∈ historyMaximalPieces Finset.univ := by
  apply mem_historyMaximalPieces.2
  refine ⟨Finset.mem_univ _, ?_⟩
  intro y hy hxy
  have hlo := wordHeap_reachable_position_le hxy
  have hhi := y.position.isLt
  simp only [List.length_append, List.length_singleton] at hhi
  apply WordHeapPiece.ext
  apply Fin.ext
  change word.length ≤ y.position.val at hlo
  change y.position.val = word.length
  omega

omit [Fintype J] [LinearOrder J] in
/-- The terminal-shape range is exactly the genuine maximal-piece label condition. -/
theorem historyShape_terminal_iff_maximal {dependent : J → J → Prop}
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    g ∈ Set.range (historyShapeAppend dependent j) ↔
      ∃ x : WordHeapPiece g.out dependent,
        x ∈ historyMaximalPieces Finset.univ ∧ wordHeapLabel x = j := by
  constructor
  · rintro ⟨u, hu⟩
    have hmk : (Quotient.mk _ (u.out ++ [j]) : HistoryShape (fun a b => ¬ dependent a b)) = g := by
      calc
        _ = _ := rfl
        _ = _ := congrArg _ (Quotient.out_eq u)
        _ = g := hu
    obtain ⟨e, he⟩ := historyShapeRelation_heapIso hsymm
      (Quotient.exact (hmk.trans (Quotient.out_eq g).symm))
    let x := wordHeapAppendedPiece u.out dependent j
    have hxmap : e x ∈ historyMaximalPieces ((Finset.univ : Finset (WordHeapPiece (u.out ++ [j]) dependent)).map e.toEquiv.toEmbedding) := by
      rw [historyMaximalPieces_orderIso_map]
      exact Finset.mem_map.2 ⟨x, wordHeapAppendedPiece_maximal, rfl⟩
    rw [Finset.map_univ_equiv e.toEquiv] at hxmap
    exact ⟨e x, hxmap, (he x).trans (wordHeapAppendedPiece_label)⟩
  · rintro ⟨x, hx, hlabel⟩
    have hd :
        historyShapeAppend dependent (wordHeapLabel x) (Quotient.mk _ (historyWordDeletePiece x)) =
          (Quotient.mk _ g.out : HistoryShape (fun a b => ¬ dependent a b)) := by
      rw [historyShapeAppend_mk]
      exact (Quotient.sound (wordHeap_maximal_delete_shape x hx)).symm
    rw [hlabel] at hd
    exact ⟨Quotient.mk _ (historyWordDeletePiece x), hd.trans (Quotient.out_eq g)⟩
end

section
/-!
# Actual independent mark insertion and canonical append coordinates
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

omit [Fintype J] [LinearOrder J] in
/-- The canonical appended word carries the same actual labelled dependency heap. -/
theorem historyCanonicalAppendHeapIso_exists {dependent : J → J → Prop}
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    ∃ e : WordHeapPiece (g.out ++ [j]) dependent ≃o
        WordHeapPiece (historyShapeAppend dependent j g).out dependent,
      ∀ x, wordHeapLabel (e x) = wordHeapLabel x := by
  have hr :=
    Quotient.exact ((congrArg (historyShapeAppend dependent j) (Quotient.out_eq g)).trans (Quotient.out_eq _).symm)
  exact historyShapeRelation_heapIso hsymm hr

/-- Choose once an actual representative coordinate transport, not a law or score bound. -/
def historyCanonicalAppendHeapIso {dependent : J → J → Prop}
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    WordHeapPiece (g.out ++ [j]) dependent ≃o
      WordHeapPiece (historyShapeAppend dependent j g).out dependent :=
  (historyCanonicalAppendHeapIso_exists hsymm j g).choose

omit [Fintype J] [LinearOrder J] in
theorem historyCanonicalAppendHeapIso_label {dependent : J → J → Prop}
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    {j : J} {g : HistoryShape (fun a b => ¬ dependent a b)} (x : WordHeapPiece (g.out ++ [j]) dependent) :
    wordHeapLabel (historyCanonicalAppendHeapIso hsymm j g x) = wordHeapLabel x :=
  (historyCanonicalAppendHeapIso_exists hsymm j g).choose_spec x

section
variable {dependent : J → J → Prop} (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) (n : ℕ) {E : Type*}
  [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π]

/-- Insert one genuinely independent mark at the last finite coordinate. -/
def historyFiniteMarkAppendEquiv :
    E × (Fin n → E) ≃ᵐ (Fin (n + 1) → E) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) (Fin.last n)).symm

theorem historyFiniteMarkAppendEquiv_preserving :
    MeasurePreserving (historyFiniteMarkAppendEquiv n (E := E))
      (π.prod (Measure.pi (fun _ : Fin n => π))) (Measure.pi (fun _ : Fin (n + 1) => π)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => π) (Fin.last n)).symm _

/-- The real position bijection from old coordinates plus a fresh last coordinate to the canonical append. -/
def historyCanonicalAppendCoordinates :
    Fin (historyShapeLength dependent g + 1) ≃ Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) :=
  (finCongr (by rw [historyShapeLength_out]; simp)).trans
    ((historyHeapCoordinateEquiv (historyCanonicalAppendHeapIso hsymm j g)).trans
      (finCongr (historyShapeLength_out (historyShapeAppend dependent j g)).symm))

/-- Actual independent insertion followed by the actual canonical heap-coordinate permutation. -/
def historyCanonicalMarkAppendEquiv :
    E × (Fin (historyShapeLength dependent g) → E) ≃ᵐ
      (Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) → E) :=
  (historyFiniteMarkAppendEquiv (historyShapeLength dependent g)).trans
    (MeasurableEquiv.piCongrLeft (fun _ => E) (historyCanonicalAppendCoordinates hsymm j g))

/-- The actual canonical append adds precisely one independent pi mark. -/
theorem historyCanonicalMarkAppendEquiv_preserving :
    MeasurePreserving (historyCanonicalMarkAppendEquiv hsymm j g (E := E))
      (π.prod (Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)))
      (Measure.pi (fun _ : Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) => π)) :=
  (measurePreserving_piCongrLeft (fun _ => π) (historyCanonicalAppendCoordinates hsymm j g)).comp
    (historyFiniteMarkAppendEquiv_preserving _ π)

/-- The actual maximal piece corresponding to the freshly appended update. -/
def historyCanonicalAppendedPiece :
    WordHeapPiece (historyShapeAppend dependent j g).out dependent :=
  historyCanonicalAppendHeapIso hsymm j g (wordHeapAppendedPiece g.out dependent j)

end

omit [Fintype J] [LinearOrder J] in
theorem historyCanonicalAppendedPiece_maximal {dependent : J → J → Prop}
    {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i}
    {j : J} {g : HistoryShape (fun a b => ¬ dependent a b)} :
    historyCanonicalAppendedPiece hsymm j g ∈ historyMaximalPieces Finset.univ := by
  let e := historyCanonicalAppendHeapIso hsymm j g
  have hx : e (wordHeapAppendedPiece g.out dependent j) ∈ historyMaximalPieces
      ((Finset.univ : Finset (WordHeapPiece (g.out ++ [j]) dependent)).map e.toEquiv.toEmbedding) := by
    rw [historyMaximalPieces_orderIso_map]
    exact Finset.mem_map.2 ⟨_, wordHeapAppendedPiece_maximal, rfl⟩
  rw [Finset.map_univ_equiv e.toEquiv] at hx
  exact hx

omit [Fintype J] [LinearOrder J] in
@[simp] theorem historyCanonicalAppendedPiece_label {dependent : J → J → Prop}
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) :
    wordHeapLabel (historyCanonicalAppendedPiece hsymm j g) = j :=
  (historyCanonicalAppendHeapIso_label hsymm _).trans
    (wordHeapAppendedPiece_label)

variable {dependent : J → J → Prop} (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  (j : J) (g : HistoryShape (fun a b => ¬ dependent a b))

/-- The freshly added coordinate in the canonical marked-history fiber. -/
def historyCanonicalFreshCoordinate :
    Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) :=
  Fin.cast (historyShapeLength_out (historyShapeAppend dependent j g)).symm
    (historyCanonicalAppendedPiece hsymm j g).position

theorem historyCanonicalAppendCoordinates_last :
    historyCanonicalAppendCoordinates hsymm j g (Fin.last (historyShapeLength dependent g)) =
      historyCanonicalFreshCoordinate hsymm j g := by
  have hl : (finCongr (by
      rw [historyShapeLength_out]; simp)) (Fin.last (historyShapeLength dependent g)) =
      (wordHeapAppendedPiece g.out dependent j).position := by
    apply Fin.ext
    exact historyShapeLength_out g
  unfold historyCanonicalAppendCoordinates historyCanonicalFreshCoordinate historyCanonicalAppendedPiece
  simp [*]

@[simp] theorem historyFiniteMarkAppendEquiv_last (n : ℕ) {E : Type*} [MeasurableSpace E]
    (fresh : E) (marks : Fin n → E) :
    historyFiniteMarkAppendEquiv n (fresh, marks) (Fin.last n) = fresh := by
  exact congrArg Prod.fst
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) (Fin.last n)).apply_symm_apply (fresh, marks))

/-- The canonical maximal-piece mark is exactly the independent fresh mark, including after reordering. -/
@[simp] theorem historyCanonicalMarkAppendEquiv_fresh
    {E : Type*} [MeasurableSpace E]
    {fresh : E} {marks : Fin (historyShapeLength dependent g) → E} :
    historyCanonicalMarkAppendEquiv hsymm j g (fresh, marks)
      (historyCanonicalFreshCoordinate hsymm j g) = fresh := by
  rw [← historyCanonicalAppendCoordinates_last]
  change MeasurableEquiv.piCongrLeft
    (fun _ : Fin (historyShapeLength dependent (historyShapeAppend dependent j g)) => E)
    (historyCanonicalAppendCoordinates hsymm j g)
    (historyFiniteMarkAppendEquiv _ (fresh, marks))
    (historyCanonicalAppendCoordinates hsymm j g (Fin.last (historyShapeLength dependent g))) = fresh
  rw [MeasurableEquiv.piCongrLeft_apply_apply
    (historyCanonicalAppendCoordinates hsymm j g)
    (β := fun _ => E) (historyFiniteMarkAppendEquiv _ (fresh, marks)) (Fin.last _), historyFiniteMarkAppendEquiv_last]
end

end NearlyMinimax
