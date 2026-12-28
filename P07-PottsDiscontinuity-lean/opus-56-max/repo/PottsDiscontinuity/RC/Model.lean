module

public import Mathlib

/-! # The random-cluster model on a general graph

Edges are indexed by `E` with endpoints `s : E → Sym2 V`. All infinite clusters carry the same label `none`, so
that the wired boundary condition is the configuration which is open outside a finite set of edges. -/

@[expose] public section

open Finset Function
open scoped Classical

namespace PottsDiscontinuity.RC

variable {V E : Type*} (s : E → Sym2 V)

/-- The open subgraph. -/
def graph (ω : E → Bool) : SimpleGraph V := .fromEdgeSet {a | ∃ e, ω e = true ∧ s e = a}

def cluster (ω : E → Bool) (x : V) : Set V := {y | (graph s ω).Reachable x y}

/-- The cluster of a site, or `none` for all infinite clusters. -/
noncomputable def label (ω : E → Bool) (x : V) : Option (Set V) := if (cluster s ω x).Infinite then none else some (cluster s ω x)

variable {s} {ω ω' : E → Bool} {x y : V}

theorem graph_mono (h : ω ≤ ω') : graph s ω ≤ graph s ω' :=
  SimpleGraph.fromEdgeSet_mono fun _ ⟨e, he, h'⟩ => ⟨e, Bool.eq_true_of_true_le (he ▸ h e), h'⟩

theorem cluster_congr (h : (graph s ω).Reachable x y) : cluster s ω x = cluster s ω y := Set.ext fun _ => ⟨h.symm.trans, h.trans⟩

theorem label_eq_none : label s ω x = none ↔ (cluster s ω x).Infinite := by simp [label]

theorem label_eq_iff : label s ω x = label s ω y ↔
    (graph s ω).Reachable x y ∨ (cluster s ω x).Infinite ∧ (cluster s ω y).Infinite := by
  have h : cluster s ω x = cluster s ω y ↔ (graph s ω).Reachable x y :=
    ⟨fun h => by have : y ∈ cluster s ω y := .rfl; rwa [← h] at this, cluster_congr⟩
  rw [← h]
  unfold label
  split_ifs with hx hy hy
  · simp [hx, hy]
  · exact iff_of_false (by simp) fun h' => h'.elim (fun h => hy (h ▸ hx)) fun h => hy h.2
  · exact iff_of_false (by simp) fun h' => h'.elim (fun h => hx (h ▸ hy)) fun h => hx h.1
  · simp [hx]

theorem label_mono (h : ω ≤ ω') (hl : label s ω x = label s ω y) : label s ω' x = label s ω' y := by
  have h' z : cluster s ω z ⊆ cluster s ω' z := fun _ => .mono (graph_mono h)
  exact label_eq_iff.2 ((label_eq_iff.1 hl).imp (.mono (graph_mono h)) (.imp (.mono (h' _)) (.mono (h' _))))

theorem reachable_update {e : E} (he : s e = s(x, y)) (a b : V) : (graph s (update ω e true)).Reachable a b ↔
    (graph s ω).Reachable a b ∨ (graph s ω).Reachable a x ∧ (graph s ω).Reachable y b ∨
      (graph s ω).Reachable a y ∧ (graph s ω).Reachable x b := by
  have hm : graph s ω ≤ graph s (update ω e true) := graph_mono fun e' => by by_cases h : e' = e <;> simp [h]
  have hxy : (graph s (update ω e true)).Reachable x y := by
    by_cases h : x = y
    · exact h ▸ .rfl
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, by simp, he⟩, h⟩)
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact .inl .rfl
    | @cons a c b h w ih =>
      obtain ⟨⟨e', he', h'⟩, hac⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
      by_cases h'' : e' = e
      · subst h''
        rcases Sym2.eq_iff.1 (he.symm.trans h') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all
      · have hac : (graph s ω).Reachable a c :=
          SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e', by simpa [h''] using he', h'⟩, hac⟩)
        exact ih.imp hac.trans (.imp (.imp_left hac.trans) (.imp_left hac.trans))
  · rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [h.mono hm, (h.mono hm).trans (hxy.trans (h'.mono hm)), (h.mono hm).trans (hxy.symm.trans (h'.mono hm))]

theorem label_update {e : E} (he : s e = s(x, y)) (a b : V) : label s (update ω e true) a = label s (update ω e true) b ↔
    label s ω a = label s ω b ∨ label s ω a = label s ω x ∧ label s ω b = label s ω y ∨
      label s ω a = label s ω y ∧ label s ω b = label s ω x := by
  have hm {a b} := label_mono (s := s) (x := a) (y := b) (show ω ≤ update ω e true from fun e' => by by_cases h : e' = e <;> simp [h])
  have hr {a b} (h : (graph s ω).Reachable a b) : label s ω a = label s ω b := label_eq_iff.2 (.inl h)
  have hi a (h : (cluster s (update ω e true) a).Infinite) : label s ω a = none ∨ label s ω a = label s ω x ∧ label s ω y = none ∨
      label s ω a = label s ω y ∧ label s ω x = none := by
    rw [show cluster s (update ω e true) a = cluster s ω a ∪ ({z | (graph s ω).Reachable a x ∧ (graph s ω).Reachable y z} ∪
        {z | (graph s ω).Reachable a y ∧ (graph s ω).Reachable x z}) from Set.ext fun z => reachable_update he a z,
      Set.infinite_union, Set.infinite_union] at h
    exact h.imp label_eq_none.2 (.imp (fun h => ⟨hr h.nonempty.some_mem.1, label_eq_none.2 (h.mono fun _ h => h.2)⟩)
      fun h => ⟨hr h.nonempty.some_mem.1, label_eq_none.2 (h.mono fun _ h => h.2)⟩)
  constructor
  · intro h
    rcases label_eq_iff.1 h with h | ⟨h, h'⟩
    · exact ((reachable_update he a b).1 h).imp hr (.imp (.imp hr fun h => (hr h).symm) (.imp hr fun h => (hr h).symm))
    · have := hi a h
      have := hi b h'
      grind
  · have h : label s (update ω e true) x = label s (update ω e true) y := label_eq_iff.2 (.inl ((reachable_update he x y).2 (.inr (.inl ⟨.rfl, .rfl⟩))))
    rintro (h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [hm h', (hm h₁).trans (h.trans (hm h₂).symm), (hm h₁).trans (h.symm.trans (hm h₂).symm)]

/-- The number of clusters which meet `U`; infinite clusters count as one. -/
noncomputable def count (s : E → Sym2 V) (U : Finset V) (ω : E → Bool) : ℕ := (U.image (label s ω)).card

theorem card_image_congr {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {U : Finset α} {f : α → β} {g : α → γ} (h : ∀ a ∈ U, ∀ b ∈ U, f a = f b ↔ g a = g b) :
    (U.image f).card = (U.image g).card := by
  induction U using Finset.induction_on with
  | empty => rfl
  | insert a U ha ih =>
    have h' : f a ∈ U.image f ↔ g a ∈ U.image g := by
      simp only [mem_image]
      exact exists_congr fun b => and_congr_right fun hb => h b (mem_insert_of_mem hb) a (mem_insert_self a U)
    rw [image_insert, image_insert, card_insert_eq_ite, card_insert_eq_ite, ih fun b hb c hc => h b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)]
    simp only [h']

theorem count_update {e : E} (he : s e = s(x, y)) {U : Finset V} (hx : x ∈ U) (hy : y ∈ U) :
    count s U (update ω e true) + (if label s ω x = label s ω y then 0 else 1) = count s U ω := by
  have h := label_update (ω := ω) he
  split_ifs with hl
  · rw [add_zero, count, count]
    exact card_image_congr fun a _ b _ => (h a b).trans (by grind)
  · have h₁ : U.image (label s (update ω e true)) = (U.filter fun a => label s ω a ≠ label s ω x).image (label s (update ω e true)) := by
      ext z
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨a, ha, rfl⟩
        by_cases hax : label s ω a = label s ω x
        · exact ⟨y, ⟨hy, Ne.symm hl⟩, (h y a).2 (.inr (.inr ⟨rfl, hax⟩))⟩
        · exact ⟨a, ⟨ha, hax⟩, rfl⟩
      · rintro ⟨a, ⟨ha, -⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
    have h₂ : (U.filter fun a => label s ω a ≠ label s ω x).image (label s ω) = (U.image (label s ω)).erase (label s ω x) := by
      ext z
      simp only [mem_image, mem_filter, mem_erase]
      constructor
      · rintro ⟨a, ⟨ha, h⟩, rfl⟩
        exact ⟨h, a, ha, rfl⟩
      · rintro ⟨h, a, ha, rfl⟩
        exact ⟨a, ⟨ha, h⟩, rfl⟩
    rw [count, h₁, card_image_congr (g := label s ω), h₂]
    · exact card_erase_add_one (mem_image_of_mem _ hx)
    · intro a ha b hb
      simp only [mem_filter] at ha hb
      exact (h a b).trans (or_iff_left (by simp [ha.2, hb.2]))

/-! ### Finite volume -/

structure Param where
  p : ℝ
  q : ℝ
  pos : 0 < p
  lt : p < 1
  one_le : 1 ≤ q

variable (P : Param) {ι κ : Type*} [Fintype ι] [Fintype κ] (j : ι → E)

/-- The random-cluster weight for the edges `j i`, counting the clusters which meet `U`. -/
noncomputable def weight (s : E → Sym2 V) (j : ι → E) (U : Finset V) (ω : E → Bool) : ℝ :=
  (∏ i, if ω (j i) then P.p else 1 - P.p) * P.q ^ count s U ω

theorem weight_pos (U : Finset V) (ω : E → Bool) : 0 < weight P s j U ω :=
  mul_pos (prod_pos fun i _ => by split_ifs <;> linarith [P.pos, P.lt]) (pow_pos (by linarith [P.one_le]) _)

/-- The weight of an event for configurations which agree with `η` off the range of `j`. -/
noncomputable def mass (s : E → Sym2 V) (j : ι → E) (U : Finset V) (η : E → Bool) (A : Set (E → Bool)) : ℝ :=
  ∑ σ : ι → Bool, A.indicator (weight P s j U) (extend j σ η)

noncomputable def ends (s : E → Sym2 V) (j : ι → E) : Finset V := univ.biUnion fun i => (s (j i)).toFinset

/-- The random-cluster probability on the edges `j i` with boundary condition `η`. -/
noncomputable def prob (s : E → Sym2 V) (j : ι → E) (η : E → Bool) (A : Set (E → Bool)) : ℝ :=
  mass P s j (ends s j) η A / mass P s j (ends s j) η Set.univ

variable {P j} {U : Finset V} {η ζ : E → Bool}

theorem mass_nonneg (A : Set (E → Bool)) : 0 ≤ mass P s j U η A := sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => (weight_pos ..).le) _

theorem mass_pos {A : Set (E → Bool)} (σ : ι → Bool) (h : extend j σ η ∈ A) : 0 < mass P s j U η A :=
  sum_pos' (fun _ _ => Set.indicator_nonneg (fun _ _ => (weight_pos ..).le) _) ⟨σ, mem_univ _, by rw [Set.indicator_of_mem h]; exact weight_pos ..⟩

theorem mem_ends_iff {x : V} : x ∈ ends s j ↔ ∃ i, x ∈ s (j i) := by simp [ends]

theorem mem_ends (i : ι) {x : V} (h : x ∈ s (j i)) : x ∈ ends s j := mem_ends_iff.2 ⟨i, h⟩

variable {V' E' : Type*} {s' : E' → Sym2 V'} {j' : ι → E'} {η' : E' → Bool}

/-- In every configuration, corresponding edges which join sites with the same label in the first volume do so in the second. -/
def Below (s : E → Sym2 V) (j : ι → E) (η : E → Bool) (s' : E' → Sym2 V') (j' : ι → E') (η' : E' → Bool) : Prop :=
  ∀ i (σ : ι → Bool), (∀ x ∈ s (j i), ∀ y ∈ s (j i), label s (extend j σ η) x = label s (extend j σ η) y) →
    ∀ x ∈ s' (j' i), ∀ y ∈ s' (j' i), label s' (extend j' σ η') x = label s' (extend j' σ η') y

omit [Fintype ι] in
theorem Below.refl : Below s j η s j η := fun _ _ => id

omit [Fintype ι] in
theorem extend_le {σ τ : ι → Bool} (h : σ ≤ τ) (h' : η ≤ ζ) : extend j σ η ≤ extend j τ ζ := fun e => by
  unfold extend
  split_ifs
  exacts [h _, h' _]

omit [Fintype ι] in
theorem extend_insert (hj : Injective j) (σ : ι → Bool) (i : ι) (D : Finset ι) :
    extend j (σ ⊔ fun i' => decide (i' ∈ insert i D)) η = update (extend j (σ ⊔ fun i => decide (i ∈ D)) η) (j i) true := by
  ext e
  by_cases he : e ∈ Set.range j
  · obtain ⟨k, rfl⟩ := he
    by_cases h : k = i <;> simp [hj.extend_apply, h, hj.eq_iff]
  · rw [extend_apply' _ _ _ he, update_of_ne fun h => he ⟨i, h.symm⟩, extend_apply' _ _ _ he]

/-- Opening edges merges at least as many clusters in the lower volume and the smaller configuration. -/
theorem count_le (h : Below s j η s' j' η') (hj : Injective j) (hj' : Injective j') {U : Finset V} {U' : Finset V'} (hU : ends s j ⊆ U) (hU' : ends s' j' ⊆ U')
    {σ τ : ι → Bool} (hσ : σ ≤ τ) (D : Finset ι) : count s U (extend j (σ ⊔ fun i => i ∈ D) η) + count s' U' (extend j' τ η') ≤
      count s U (extend j σ η) + count s' U' (extend j' (τ ⊔ fun i => i ∈ D) η') := by
  induction D using Finset.induction_on with
  | empty =>
    have h₀ (σ : ι → Bool) : (σ ⊔ fun _ => false) = σ := by ext; simp
    simp [h₀]
  | insert i D _ ih =>
    obtain ⟨x, y, hs⟩ : ∃ x y, s (j i) = s(x, y) := (s (j i)).ind fun x y => ⟨x, y, rfl⟩
    obtain ⟨x', y', hs'⟩ : ∃ x y, s' (j' i) = s(x, y) := (s' (j' i)).ind fun x y => ⟨x, y, rfl⟩
    have h₁ := count_update (ω := extend j (σ ⊔ fun i => decide (i ∈ D)) η) hs (hU (mem_ends_iff.2 ⟨i, by simp [hs]⟩)) (hU (mem_ends_iff.2 ⟨i, by simp [hs]⟩))
    have h₂ := count_update (ω := extend j' (τ ⊔ fun i => decide (i ∈ D)) η') hs' (hU' (mem_ends_iff.2 ⟨i, by simp [hs']⟩)) (hU' (mem_ends_iff.2 ⟨i, by simp [hs']⟩))
    have h₃ (h' : label s (extend j (σ ⊔ fun i => decide (i ∈ D)) η) x = label s (extend j (σ ⊔ fun i => decide (i ∈ D)) η) y) :
        label s' (extend j' (τ ⊔ fun i => decide (i ∈ D)) η') x' = label s' (extend j' (τ ⊔ fun i => decide (i ∈ D)) η') y' := by
      refine label_mono (extend_le (sup_le_sup_right hσ _) le_rfl) (h i _ ?_ x' (by simp [hs']) y' (by simp [hs']))
      simp only [hs, Sym2.mem_iff]
      rintro _ (rfl | rfl) _ (rfl | rfl) <;> first | rfl | exact h' | exact h'.symm
    rw [extend_insert hj, extend_insert hj']
    split_ifs at h₁ h₂ <;> first | omega | exact absurd (h₃ ‹_›) ‹_›

/-- The four functions theorem for two volumes. -/
theorem mass_four (h : Below s j η s' j' η') (hj : Injective j) (hj' : Injective j') {U : Finset V} {U' : Finset V'} (hU : ends s j ⊆ U) (hU' : ends s' j' ⊆ U')
    {X Z : Set (E → Bool)} {Y W : Set (E' → Bool)} (h' : ∀ σ τ : ι → Bool, extend j σ η ∈ X → extend j' τ η' ∈ Y → extend j (σ ⊓ τ) η ∈ Z ∧ extend j' (σ ⊔ τ) η' ∈ W) :
    mass P s j U η X * mass P s' j' U' η' Y ≤ mass P s j U η Z * mass P s' j' U' η' W := by
  have hi (A : Set (E → Bool)) ω : 0 ≤ A.indicator (weight P s j U) ω := Set.indicator_nonneg (fun _ _ => (weight_pos ..).le) _
  have hi' (A : Set (E' → Bool)) ω : 0 ≤ A.indicator (weight P s' j' U') ω := Set.indicator_nonneg (fun _ _ => (weight_pos ..).le) _
  refine four_functions_theorem_univ (fun _ => _) (fun _ => _) (fun _ => _) (fun _ => _) (fun _ => hi ..) (fun _ => hi' ..) (fun _ => hi ..) (fun _ => hi' ..) fun σ τ => ?_
  by_cases hX : extend j σ η ∈ X
  · by_cases hY : extend j' τ η' ∈ Y
    · obtain ⟨hZ, hW⟩ := h' σ τ hX hY
      rw [Set.indicator_of_mem hX, Set.indicator_of_mem hY, Set.indicator_of_mem hZ, Set.indicator_of_mem hW, weight, weight, weight, weight]
      refine (mul_mul_mul_comm ..).trans_le (.trans_eq ?_ (mul_mul_mul_comm ..))
      simp only [hj.extend_apply, hj'.extend_apply]
      rw [← prod_mul_distrib, ← prod_mul_distrib, ← pow_add, ← pow_add]
      have hc := count_le h hj hj' hU hU' (inf_le_right : σ ⊓ τ ≤ τ) (univ.filter fun i => σ i = true ∧ τ i = false)
      have := P.one_le
      refine mul_le_mul (prod_congr rfl fun i _ => ?_).le (pow_le_pow_right₀ P.one_le ?_) (by positivity) (prod_nonneg fun i _ => ?_)
      · cases h : σ i <;> cases h' : τ i <;> simp [h, h', mul_comm]
      · convert hc using 4 <;> ext i <;> cases h : σ i <;> cases h' : τ i <;> simp [h, h']
      · have := P.pos; have := P.lt
        split_ifs <;> nlinarith
    · rw [Set.indicator_of_notMem hY, mul_zero]
      exact mul_nonneg (hi _ _) (hi' _ _)
  · rw [Set.indicator_of_notMem hX, zero_mul]
    exact mul_nonneg (hi _ _) (hi' _ _)

/-- The clusters may be counted in any set of sites which contains the ends of the edges. -/
theorem weight_ends (hj : Injective j) {U : Finset V} (hU : ends s j ⊆ U) :
    ∃ c > 0, ∀ σ : ι → Bool, weight P s j U (extend j σ η) = c * weight P s j (ends s j) (extend j σ η) := by
  have hq : 0 < P.q := by linarith [P.one_le]
  refine ⟨P.q ^ count s U (extend j ⊥ η) / P.q ^ count s (ends s j) (extend j ⊥ η), by positivity, fun σ => ?_⟩
  have h₁ := count_le (.refl (η := η)) hj hj hU subset_rfl (le_refl ⊥) (univ.filter fun i => σ i = true)
  have h₂ := count_le (.refl (η := η)) hj hj subset_rfl hU (le_refl ⊥) (univ.filter fun i => σ i = true)
  rw [show (⊥ ⊔ fun i => decide (i ∈ univ.filter fun i => σ i = true)) = σ by ext; simp] at h₁ h₂
  have h := congrArg (P.q ^ ·) (show count s U (extend j σ η) + count s (ends s j) (extend j ⊥ η) = count s (ends s j) (extend j σ η) + count s U (extend j ⊥ η) by omega)
  simp only [pow_add] at h
  simp only [weight]
  field_simp
  linear_combination (∏ i, if extend j σ η (j i) then P.p else 1 - P.p) * h

/-- The clusters may be counted in any set of sites which contains the ends of the edges. -/
theorem prob_eq (hj : Injective j) (hU : ends s j ⊆ U) (A : Set (E → Bool)) : prob P s j η A = mass P s j U η A / mass P s j U η Set.univ := by
  obtain ⟨c, hc, hw⟩ := weight_ends (P := P) (η := η) hj hU
  have hm A : mass P s j U η A = c * mass P s j (ends s j) η A := by
    rw [mass, mass, mul_sum]
    exact sum_congr rfl fun σ _ => by simp only [Set.indicator_apply, hw, mul_ite, mul_zero]
  rw [hm, hm, mul_div_mul_left _ _ hc.ne', prob]

theorem prob_four (h : Below s j η s' j' η') (hj : Injective j) (hj' : Injective j') {X Z : Set (E → Bool)} {Y W : Set (E' → Bool)}
    (h' : ∀ σ τ : ι → Bool, extend j σ η ∈ X → extend j' τ η' ∈ Y → extend j (σ ⊓ τ) η ∈ Z ∧ extend j' (σ ⊔ τ) η' ∈ W) :
    prob P s j η X * prob P s' j' η' Y ≤ prob P s j η Z * prob P s' j' η' W := by
  simp only [prob, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mass_four h hj hj' subset_rfl subset_rfl h') (mul_nonneg (mass_nonneg _) (mass_nonneg _))

theorem prob_lattice (hj : Injective j) {X Y Z W : Set (E → Bool)}
    (h : ∀ a ∈ X, ∀ b ∈ Y, (∀ e ∉ Set.range j, a e = η e) → (∀ e ∉ Set.range j, b e = η e) → a ⊓ b ∈ Z ∧ a ⊔ b ∈ W) :
    prob P s j η X * prob P s j η Y ≤ prob P s j η Z * prob P s j η W := by
  refine prob_four .refl hj hj fun σ τ hσ hτ => ?_
  have h' := h _ hσ _ hτ (fun _ => extend_apply' _ _ _) fun _ => extend_apply' _ _ _
  have h₁ : extend j (σ ⊓ τ) η = extend j σ η ⊓ extend j τ η := funext fun e => by simp only [Pi.inf_apply, Function.extend]; split_ifs <;> simp
  have h₂ : extend j (σ ⊔ τ) η = extend j σ η ⊔ extend j τ η := funext fun e => by simp only [Pi.sup_apply, Function.extend]; split_ifs <;> simp
  rwa [h₁, h₂]

theorem mass_univ_pos : 0 < mass P s j U η Set.univ := mass_pos (fun _ => false) trivial

theorem prob_univ : prob P s j η Set.univ = 1 := div_self mass_univ_pos.ne'

/-- Increasing events are more likely in the upper volume. -/
theorem prob_le_of_below (h : Below s j η s' j' η') (hj : Injective j) (hj' : Injective j') {A : Set (E → Bool)} {A' : Set (E' → Bool)}
    (hA : ∀ σ τ : ι → Bool, σ ≤ τ → extend j σ η ∈ A → extend j' τ η' ∈ A') : prob P s j η A ≤ prob P s' j' η' A' := by
  simpa [prob_univ] using prob_four (P := P) h hj hj' (X := A) (Y := .univ) (Z := .univ) (W := A') fun σ τ hσ _ => ⟨trivial, hA _ _ le_sup_left hσ⟩

theorem prob_mono {A B : Set (E → Bool)} (h : ∀ σ : ι → Bool, extend j σ η ∈ A → extend j σ η ∈ B) : prob P s j η A ≤ prob P s j η B := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (mass_nonneg _)
  by_cases hA : extend j σ η ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (h σ hA)]
  · exact (Set.indicator_of_notMem hA _).trans_le (Set.indicator_nonneg (fun _ _ => (weight_pos ..).le) _)

theorem prob_congr {A B : Set (E → Bool)} (h : ∀ σ : ι → Bool, extend j σ η ∈ A ↔ extend j σ η ∈ B) : prob P s j η A = prob P s j η B :=
  (prob_mono fun σ => (h σ).1).antisymm (prob_mono fun σ => (h σ).2)

/-- Finite energy: closing an edge costs at most a factor `1 - p`. -/
theorem prob_close (hj : Injective j) (i : ι) (A : Set (E → Bool)) :
    (1 - P.p) * prob P s j η {ω | update ω (j i) false ∈ A} ≤ prob P s j η {ω | ω ∈ A ∧ ω (j i) = false} := by
  have hp := P.pos
  have hp' := P.lt
  have hq := P.one_le
  let flip (σ : ι → Bool) := update σ i !σ i
  have hf : Involutive flip := fun σ => by ext k; by_cases h : k = i <;> simp [flip, h]
  have hu (σ : ι → Bool) b : extend j (update σ i b) η = update (extend j σ η) (j i) b := by
    ext e
    by_cases he : e ∈ Set.range j
    · obtain ⟨k, rfl⟩ := he
      by_cases h : k = i <;> simp [hj.extend_apply, h, hj.eq_iff]
    · rw [extend_apply' _ _ _ he, update_of_ne fun h => he ⟨i, h.symm⟩, extend_apply' _ _ _ he]
  have hw (σ : ι → Bool) (h : σ i = false) : (1 - P.p) * weight P s j (ends s j) (extend j (flip σ) η) ≤ P.p * weight P s j (ends s j) (extend j σ η) := by
    have h₁ : count s (ends s j) (extend j (flip σ) η) ≤ count s (ends s j) (extend j σ η) := by
      obtain ⟨x, y, hs⟩ : ∃ x y, s (j i) = s(x, y) := (s (j i)).ind fun x y => ⟨x, y, rfl⟩
      have := count_update (ω := extend j σ η) hs (mem_ends (s := s) (j := j) i (by simp [hs])) (mem_ends i (by simp [hs]))
      simp only [flip, h, Bool.not_false, hu]
      omega
    simp only [flip, h, Bool.not_false] at h₁
    simp only [weight, hj.extend_apply, ← mul_prod_erase univ _ (mem_univ i)]
    have h₂ : ∏ k ∈ univ.erase i, (if flip σ k then P.p else 1 - P.p) = ∏ k ∈ univ.erase i, if σ k then P.p else 1 - P.p :=
      prod_congr rfl fun k hk => by simp [flip, (mem_erase.1 hk).1]
    have h₃ : 0 ≤ ∏ k ∈ univ.erase i, if σ k then P.p else 1 - P.p := prod_nonneg fun k _ => by split_ifs <;> linarith
    rw [h₂]
    simp only [flip, update_self, h, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq h₁) (mul_nonneg (mul_nonneg hp.le (sub_nonneg.2 hp'.le)) h₃)]
  rw [prob, prob, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (mass_nonneg _)
  have h₁ := Equiv.sum_comp (hf.toPerm flip) fun σ => {ω | update ω (j i) false ∈ A}.indicator (weight P s j (ends s j)) (extend j σ η)
  have h₂ := Equiv.sum_comp (hf.toPerm flip) fun σ => {ω | ω ∈ A ∧ ω (j i) = false}.indicator (weight P s j (ends s j)) (extend j σ η)
  have h : ∑ σ, (1 - P.p) * ({ω | update ω (j i) false ∈ A}.indicator (weight P s j (ends s j)) (extend j σ η) +
      {ω | update ω (j i) false ∈ A}.indicator (weight P s j (ends s j)) (extend j (flip σ) η)) ≤
        ∑ σ, ({ω | ω ∈ A ∧ ω (j i) = false}.indicator (weight P s j (ends s j)) (extend j σ η) +
          {ω | ω ∈ A ∧ ω (j i) = false}.indicator (weight P s j (ends s j)) (extend j (flip σ) η)) := by
    refine sum_le_sum fun σ _ => ?_
    have key (σ : ι → Bool) (h : σ i = false) : (1 - P.p) * ({ω | update ω (j i) false ∈ A}.indicator (weight P s j (ends s j)) (extend j σ η) +
      {ω | update ω (j i) false ∈ A}.indicator (weight P s j (ends s j)) (extend j (flip σ) η)) ≤
        ({ω | ω ∈ A ∧ ω (j i) = false}.indicator (weight P s j (ends s j)) (extend j σ η) +
          {ω | ω ∈ A ∧ ω (j i) = false}.indicator (weight P s j (ends s j)) (extend j (flip σ) η)) := by
      have h₁ : update (extend j σ η) (j i) false = extend j σ η := by rw [← hu, ← h, update_eq_self]
      have h₂ : update (extend j (flip σ) η) (j i) false = extend j σ η := by rw [← hu]; simp [flip, ← h]
      have h₃ : extend j σ η (j i) = false := (hj.extend_apply ..).trans h
      have h₄ : extend j (flip σ) η (j i) = true := (hj.extend_apply ..).trans (by simp [flip, h])
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, h₁, h₂, h₃, h₄, and_true, Bool.true_eq_false, and_false, ite_false, add_zero]
      split_ifs
      · linarith [hw σ h]
      · simp
    cases h : σ i
    · exact key σ h
    · have := key (flip σ) (by simp [flip, h])
      rwa [hf σ, add_comm, add_comm (Set.indicator {ω | ω ∈ A ∧ ω (j i) = false} _ _)] at this
  simp only [mass, ← mul_sum, sum_add_distrib] at h ⊢
  simp only [Involutive.coe_toPerm] at h₁ h₂
  rw [h₁, h₂] at h
  linarith

theorem prob_close_all (hj : Injective j) (K : Finset ι) (A : Set (E → Bool)) :
    (1 - P.p) ^ K.card * prob P s j η {ω | (fun e => ω e && decide (e ∉ K.image j)) ∈ A} ≤
      prob P s j η {ω | ω ∈ A ∧ ∀ i ∈ K, ω (j i) = false} := by
  induction K using Finset.induction_on generalizing A with
  | empty => simp; exact le_rfl
  | insert i K hi ih =>
    have hp : 0 < 1 - P.p := by linarith [P.lt]
    have h := ih {ω | update ω (j i) false ∈ A}
    have h₁ (ω : E → Bool) : (fun e => ω e && decide (e ∉ (insert i K).image j)) = update (fun e => ω e && decide (e ∉ K.image j)) (j i) false := by
      ext e
      by_cases he : e = j i <;> simp [he]
    simp only [Set.mem_ofPred_eq, ← h₁] at h
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left (h.trans (prob_mono (B := {ω | update ω (j i) false ∈ {ω | ω ∈ A ∧ ∀ i ∈ K, ω (j i) = false}}) fun σ hσ =>
      ⟨hσ.1, fun k hk => ?_⟩)) hp.le).trans ((prob_close hj i _).trans (prob_mono fun σ hσ => ⟨hσ.1.1, ?_⟩))
    · by_cases h : k = i
      · simp [h]
      · rw [update_of_ne (hj.ne h)]; exact hσ.2 k hk
    · simpa using ⟨hσ.2, hσ.1.2⟩

/-- The domain Markov property. -/
theorem prob_inter (hj : Injective j) {j₁ : κ → E} (hj₁ : Injective j₁) (h : Set.range j₁ ⊆ Set.range j)
    (hζ : ∀ e ∉ Set.range j, ζ e = η e) (A : Set (E → Bool)) : prob P s j η (A ∩ {ω | ∀ e ∉ Set.range j₁, ω e = ζ e}) =
      prob P s j₁ ζ A * prob P s j η {ω | ∀ e ∉ Set.range j₁, ω e = ζ e} := by
  let c := ∏ e ∈ univ.image j \ univ.image j₁, if ζ e then P.p else 1 - P.p
  have hw (σ : κ → Bool) : weight P s j (ends s j) (extend j₁ σ ζ) = c * weight P s j₁ (ends s j) (extend j₁ σ ζ) := by
    have h' : univ.image j₁ ⊆ univ.image j := by simpa [subset_iff, Set.subset_def] using h
    have h₁ := prod_sdiff (f := fun e => if extend j₁ σ ζ e then P.p else 1 - P.p) h'
    rw [prod_image fun _ _ _ _ h => hj₁ h, prod_image fun _ _ _ _ h => hj h] at h₁
    rw [weight, ← h₁, weight, ← mul_assoc]
    congr 2
    refine prod_congr rfl fun e he => ?_
    rw [extend_apply' _ _ _ fun h => (mem_sdiff.1 he).2 (by simpa using h)]
  have hm A : mass P s j (ends s j) η (A ∩ {ω | ∀ e ∉ Set.range j₁, ω e = ζ e}) = c * mass P s j₁ (ends s j) ζ A := by
    rw [mass, mass, mul_sum]
    have he (σ : κ → Bool) : extend j (fun i => extend j₁ σ ζ (j i)) η = extend j₁ σ ζ := by
      ext e
      by_cases he : e ∈ Set.range j
      · obtain ⟨i, rfl⟩ := he; exact hj.extend_apply _ _ _
      · rw [extend_apply' _ _ _ he, extend_apply' _ _ _ fun h' => he (h h'), hζ e he]
    refine (sum_of_injOn (fun σ i => extend j₁ σ ζ (j i)) (fun σ _ τ _ hστ => funext fun k => ?_) (fun _ _ => mem_univ _) (fun τ _ hτ => ?_) fun σ _ => ?_).symm
    · obtain ⟨i, hi⟩ := h ⟨k, rfl⟩
      simpa [hi, hj₁.extend_apply] using congrFun hστ i
    · refine Set.indicator_of_notMem (fun h' => hτ ⟨fun k => extend j τ η (j₁ k), mem_univ _, funext fun i => ?_⟩) _
      change extend j₁ _ ζ (j i) = τ i
      rw [← hj.extend_apply τ η i]
      by_cases hi : j i ∈ Set.range j₁
      · obtain ⟨k, hk⟩ := hi; rw [← hk, hj₁.extend_apply]
      · rw [extend_apply' _ _ _ hi, h'.2 _ hi]
    · simp only [he, Set.indicator_apply, hw, mul_ite, mul_zero, Set.mem_inter_iff]
      refine if_congr (iff_self_and.2 fun _ e he => extend_apply' _ _ _ he) rfl rfl
  have hc : 0 < c := prod_pos fun e _ => by split_ifs <;> linarith [P.pos, P.lt]
  have hU : ends s j₁ ⊆ ends s j := fun x hx => by
    obtain ⟨k, hx⟩ := mem_ends_iff.1 hx
    obtain ⟨i, hi⟩ := h ⟨k, rfl⟩
    exact mem_ends i (hi ▸ hx)
  have h₂ := hm Set.univ
  rw [Set.univ_inter] at h₂
  rw [prob_eq hj₁ hU, prob, prob, hm, h₂]
  have := mass_univ_pos (P := P) (s := s) (j := j₁) (U := ends s j) (η := ζ)
  field_simp

omit [Fintype ι] in
theorem extend_agree (h : ∀ e ∉ Set.range j, ζ e = η e) : extend j (ζ ∘ j) η = ζ := funext fun e => by
  unfold extend
  split_ifs with h'
  exacts [congrArg ζ h'.choose_spec, (h e h').symm]

theorem prob_agree_pos {S : Set E} (h : ∀ e ∉ Set.range j, ζ e = η e) : 0 < prob P s j η {ω | ∀ e ∉ S, ω e = ζ e} :=
  div_pos (mass_pos (ζ ∘ j) (by rw [extend_agree h]; exact fun _ _ => rfl)) mass_univ_pos

/-- Events which do not depend on the edges in `F`. -/
def Outside (F : Set E) (B : Set (E → Bool)) : Prop := ∀ ω ω', (∀ e ∉ F, ω e = ω' e) → ω ∈ B → ω' ∈ B

theorem prob_wired_le (hj : Injective j) {j₁ : κ → E} (hj₁ : Injective j₁) (h : Set.range j₁ ⊆ Set.range j) {A B : Set (E → Bool)}
    (hA : IsUpperSet A) (hB : Outside (Set.range j₁) B) : prob P s j ⊤ (A ∩ B) ≤ prob P s j₁ ⊤ A * prob P s j ⊤ B := by
  refine le_of_mul_le_mul_right ((prob_lattice hj (Z := B) (W := A ∩ {ω | ∀ e ∉ Set.range j₁, ω e = (⊤ : E → Bool) e}) ?_).trans_eq ?_) (prob_agree_pos (S := Set.range j₁) fun _ _ => rfl)
  · rintro a ⟨ha, ha'⟩ b hb - -
    exact ⟨hB a _ (fun e he => by simp [hb e he]) ha', hA le_sup_left ha, fun e he => by simp [hb e he]⟩
  · rw [prob_inter hj hj₁ h fun _ _ => rfl]
    ring

theorem prob_free_ge (hj : Injective j) {j₁ : κ → E} (hj₁ : Injective j₁) (h : Set.range j₁ ⊆ Set.range j) {A B : Set (E → Bool)}
    (hA : IsUpperSet A) (hB : Outside (Set.range j₁) B) : prob P s j₁ ⊥ A * prob P s j ⊥ B ≤ prob P s j ⊥ (A ∩ B) := by
  refine le_of_mul_le_mul_right (.trans_eq ?_ (mul_comm ..)) (prob_agree_pos (P := P) (s := s) (j := j) (η := ⊥) (S := Set.range j₁) fun _ _ => rfl)
  rw [mul_right_comm, ← prob_inter hj hj₁ h fun _ _ => rfl]
  refine prob_lattice hj ?_
  rintro a ⟨ha, ha'⟩ b hb - -
  exact ⟨fun e he => by simp [ha' e he], hA le_sup_left ha, hB b _ (fun e he => by simp [ha' e he]) hb⟩

theorem prob_fkg (hj : Injective j) {A B : Set (E → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prob P s j η A * prob P s j η B ≤ prob P s j η (A ∩ B) := by
  simpa [prob_univ] using prob_lattice (P := P) (η := η) hj (Z := .univ) (W := A ∩ B) fun a ha b hb _ _ => ⟨trivial, hA le_sup_left ha, hB le_sup_right hb⟩

end PottsDiscontinuity.RC
