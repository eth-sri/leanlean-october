module

public import proofs.RAF.All

@[expose] public section

namespace HordijkSteelThreshold
open Classical MeasureTheory ProbabilityTheory SimpleGraph Filter unitInterval
open RAF RAF.Polymer RAF.Concrete
open scoped ENNReal

/-! ### Small reusable helpers -/

theorem mem_uf {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p] {x : α} (h : p x) :
    x ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

theorem map_apply_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [Finite α] [Finite β]
    (μ : Measure α) (f : α → β) (s : Set β) : μ.map f s = μ (f ⁻¹' s) :=
  Measure.map_apply (measurable_of_finite f) (Set.toFinite s).measurableSet

theorem card_biUnion_le_mul {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → Finset β) (c : ℕ)
    (h : ∀ x ∈ S, (f x).card ≤ c) : (S.biUnion f).card ≤ S.card * c :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum h).trans (by simp))

/-! ### Polymer counts, ambient independence, and canonical catalysis -/

theorem card_molecules_exact (n : Nat) : Fintype.card (Molecule n) = 2 ^ (n + 1) - 2 := by
  rw [show Fintype.card (Molecule n) = ∑ k : Fin n, 2 ^ (k.val + 1) by simp [Molecule, Word],
    Fin.sum_univ_eq_sum_range (fun k : Nat => 2 ^ (k + 1))]
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ, pow_succ]; have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega); omega

noncomputable def ambientCoordLaw (p : I) : Measure Prop :=
  toNNReal p • Measure.dirac True + toNNReal (σ p) • Measure.dirac False

noncomputable instance ambientCoordLaw_isProbability (p : I) : IsProbabilityMeasure (ambientCoordLaw p) := by
  constructor; simp [ambientCoordLaw]

noncomputable def staticOpenReactions {N : ℕ} (ω : Reaction N → Prop) : Finset (Reaction N) :=
  Finset.univ.filter ω

/-! ### Binary word codes and reaction split decoding -/

def binaryWordCode : List Bool → ℕ
  | [] => 0
  | b :: s => (if b then 2 ^ s.length else 0) + binaryWordCode s

theorem binaryWordCode_lt (s : List Bool) : binaryWordCode s < 2 ^ s.length := by
  induction s with
  | nil => simp [binaryWordCode]
  | cons b s ih => cases b <;> simp [binaryWordCode, pow_succ] <;> omega

theorem binaryWordCode_append (s t : List Bool) :
    binaryWordCode (s ++ t) = binaryWordCode s * 2 ^ t.length + binaryWordCode t := by
  induction s with
  | nil => simp [binaryWordCode]
  | cons b s ih => cases b <;> simp [binaryWordCode, ih, pow_add, Nat.add_mul, Nat.add_assoc]

theorem binaryWordCode_injective_length {s t : List Bool}
    (hlen : s.length = t.length) (hcode : binaryWordCode s = binaryWordCode t) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons b s ih =>
    cases t with
    | nil => simp at hlen
    | cons c t =>
      have hst : s.length = t.length := by simpa using hlen
      have hs := binaryWordCode_lt s; have ht := binaryWordCode_lt t; rw [← hst] at ht
      cases b <;> cases c <;> simp only [binaryWordCode, Bool.false_eq_true, ite_false, ite_true, zero_add, ← hst] at hcode <;>
        first | omega | exact congrArg _ (ih hst (by omega))

noncomputable def binaryListWordEquiv (m : ℕ) : {s : List Bool // s.length = m} ≃ Word m :=
  Equiv.ofBijective (fun s => ⟨binaryWordCode s.val, by simpa only [s.2] using binaryWordCode_lt s.val⟩)
    ⟨fun s t h => Subtype.ext (binaryWordCode_injective_length (s.2.trans t.2.symm) (congrArg Fin.val h)), fun k => by
      have hex (m k : ℕ) (hk : k < 2 ^ m) : ∃ s : List Bool, s.length = m ∧ binaryWordCode s = k := by
        induction m generalizing k with
        | zero => exact ⟨[], rfl, by simp [binaryWordCode]; omega⟩
        | succ m ih =>
          by_cases hlow : k < 2 ^ m
          · obtain ⟨s, hs, hc⟩ := ih k hlow; exact ⟨false :: s, by simp [hs], by simpa [binaryWordCode] using hc⟩
          · obtain ⟨s, hs, hc⟩ := ih (k - 2 ^ m) (by rw [pow_succ] at hk; omega)
            exact ⟨true :: s, by simp [hs], by simp [binaryWordCode, hs, hc]; omega⟩
      obtain ⟨s, hs, hc⟩ := hex m k.val k.isLt; exact ⟨⟨s, hs⟩, Fin.ext hc⟩⟩

noncomputable def moleculeWord {n : ℕ} (x : Molecule n) : List Bool :=
  ((binaryListWordEquiv (molLength x)).symm x.2).val

theorem moleculeWord_length {n : ℕ} (x : Molecule n) : (moleculeWord x).length = molLength x :=
  ((binaryListWordEquiv (molLength x)).symm x.2).property

theorem binaryWordCode_moleculeWord {n : ℕ} (x : Molecule n) : binaryWordCode (moleculeWord x) = x.2.val :=
  congrArg Fin.val ((binaryListWordEquiv (molLength x)).apply_symm_apply x.2)

theorem moleculeWord_injective {N : ℕ} : Function.Injective (@moleculeWord N) := by
  rintro ⟨kx, vx⟩ ⟨ky, vy⟩ h
  have hh := congrArg List.length h; rw [moleculeWord_length, moleculeWord_length] at hh
  have hidx : kx = ky := Fin.ext (by unfold molLength at hh; dsimp at hh; omega)
  subst ky
  have hc := congrArg binaryWordCode h; rw [binaryWordCode_moleculeWord, binaryWordCode_moleculeWord] at hc
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hc))

theorem moleculeWord_nonempty {N : ℕ} (x : Molecule N) : moleculeWord x ≠ [] :=
  List.ne_nil_of_length_pos (by rw [moleculeWord_length]; exact Nat.succ_pos _)

theorem moleculeWord_cap {N : ℕ} (x : Molecule N) : (moleculeWord x).length ≤ N := by
  rw [moleculeWord_length]; exact x.1.isLt

private theorem reaction_code_split {n : ℕ} (r : Reaction n) :
    let s := moleculeWord (reactionProduct r)
    (s.drop (reactionLeftLength r)).length = reactionRightLength r ∧
    r.2.1.val = binaryWordCode (s.take (reactionLeftLength r)) * 2 ^ reactionRightLength r +
      binaryWordCode (s.drop (reactionLeftLength r)) ∧
    binaryWordCode (s.drop (reactionLeftLength r)) < 2 ^ reactionRightLength r := by
  dsimp only
  have hadd := reaction_length_add r
  have hdrop : ((moleculeWord (reactionProduct r)).drop (reactionLeftLength r)).length = reactionRightLength r := by
    rw [List.length_drop, moleculeWord_length, molLength_reactionProduct]; omega
  have hc := binaryWordCode_append ((moleculeWord (reactionProduct r)).take (reactionLeftLength r))
    ((moleculeWord (reactionProduct r)).drop (reactionLeftLength r))
  rw [List.take_append_drop, hdrop, binaryWordCode_moleculeWord] at hc
  exact ⟨hdrop, hc, hdrop ▸ binaryWordCode_lt _⟩

theorem moleculeWord_reactionLeft {n : ℕ} (r : Reaction n) :
    moleculeWord (reactionLeft r) = (moleculeWord (reactionProduct r)).take (reactionLeftLength r) := by
  obtain ⟨_, hc, hlt⟩ := reaction_code_split r
  have hadd := reaction_length_add r
  refine binaryWordCode_injective_length (by rw [moleculeWord_length, molLength_reactionLeft, List.length_take, moleculeWord_length, molLength_reactionProduct]; omega) ?_
  rw [binaryWordCode_moleculeWord]; change r.2.1.val / 2 ^ reactionRightLength r = _
  rw [hc, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, Nat.add_zero]

theorem moleculeWord_reactionRight {n : ℕ} (r : Reaction n) :
    moleculeWord (reactionRight r) = (moleculeWord (reactionProduct r)).drop (reactionLeftLength r) := by
  obtain ⟨hdrop, hc, hlt⟩ := reaction_code_split r
  refine binaryWordCode_injective_length (by rw [moleculeWord_length, molLength_reactionRight, hdrop]) ?_
  rw [binaryWordCode_moleculeWord]; change r.2.1.val % 2 ^ reactionRightLength r = _
  rw [hc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem reaction_words_append {N : ℕ} (r : Reaction N) :
    moleculeWord (reactionLeft r) ++ moleculeWord (reactionRight r) = moleculeWord (reactionProduct r) := by
  rw [moleculeWord_reactionLeft, moleculeWord_reactionRight, List.take_append_drop]

def sourceWordMolecule {N : ℕ} (s : List Bool) (hs : 0 < s.length) (hN : s.length ≤ N) : Molecule N :=
  moleculeOfCode hs hN ⟨binaryWordCode s, binaryWordCode_lt s⟩

@[simp] theorem sourceWordMolecule_length {N : ℕ} (s : List Bool) (hs : 0 < s.length) (hN : s.length ≤ N) :
    molLength (sourceWordMolecule s hs hN) = s.length := by simp [sourceWordMolecule]

@[simp] theorem sourceWordMolecule_word {N : ℕ} (s : List Bool) (hs : 0 < s.length) (hN : s.length ≤ N) :
    moleculeWord (sourceWordMolecule s hs hN) = s :=
  binaryWordCode_injective_length (by rw [moleculeWord_length, sourceWordMolecule_length])
    (by rw [binaryWordCode_moleculeWord]; rfl)

def sourceSplitReaction {n : ℕ} (x : Molecule n) (k : ℕ) (hk : 0 < k) (hkm : k < molLength x) : Reaction n :=
  ⟨x.1, x.2, ⟨k - 1, by unfold molLength at hkm; omega⟩⟩

@[simp] theorem sourceSplitReaction_product {n : ℕ} (x : Molecule n) (k : ℕ) (hk : 0 < k) (hkm : k < molLength x) :
    reactionProduct (sourceSplitReaction x k hk hkm) = x := rfl

@[simp] theorem sourceSplitReaction_leftLength {n : ℕ} (x : Molecule n) (k : ℕ) (hk : 0 < k) (hkm : k < molLength x) :
    reactionLeftLength (sourceSplitReaction x k hk hkm) = k := by change k - 1 + 1 = k; omega

/-! ### Reversible closure primitives -/

theorem revClosureStep_mono {M R : Type*} [DecidableEq M] (Q : ReversibleCRS M R)
    {S T : Finset R} {A B : Finset M} (hST : S ⊆ T) (hAB : A ⊆ B) :
    revClosureStep Q S A ⊆ revClosureStep Q T B := fun x hx => by
  simp [revClosureStep, RevEnabledLhs, RevEnabledRhs, apply_ite (x ∈ ·)] at hx ⊢
  exact hx.imp (fun h => hAB h) fun ⟨r, hr, h⟩ =>
    ⟨r, hST hr, h.imp (fun h => ⟨h.1.trans hAB, h.2⟩) (fun h => ⟨h.1.trans hAB, h.2⟩)⟩

theorem revClosureAt_mono_reactions {M R : Type*} [DecidableEq M] (Q : ReversibleCRS M R)
    {S T : Finset R} (hST : S ⊆ T) : ∀ k, revClosureAt Q S k ⊆ revClosureAt Q T k
  | 0 => Finset.Subset.rfl
  | k + 1 => revClosureStep_mono Q hST (revClosureAt_mono_reactions Q hST k)

theorem revClosureAt_mono_stage {M R : Type*} [DecidableEq M] (Q : ReversibleCRS M R) (S : Finset R)
    {i j : Nat} (hij : i ≤ j) : revClosureAt Q S i ⊆ revClosureAt Q S j := by
  induction j, hij using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ _ _ ih => exact ih.trans Finset.subset_union_left

noncomputable def revClosure {M R : Type*} [Fintype M] [DecidableEq M] (Q : ReversibleCRS M R) (S : Finset R) : Finset M :=
  Finset.univ.filter fun x => ∃ k, x ∈ revClosureAt Q S k

theorem revClosure_mono {M R : Type*} [Fintype M] [DecidableEq M] (Q : ReversibleCRS M R) : Monotone (revClosure Q) :=
  fun _ _ hST _ hx => let ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2; mem_uf ⟨k, revClosureAt_mono_reactions Q hST k hk⟩

theorem revClosure_seed_transfer {M R : Type*} [Fintype M] [DecidableEq M] {Q1 Q2 : ReversibleCRS M R}
    (hl : Q1.lhs = Q2.lhs) (hr : Q1.rhs = Q2.rhs) {S : Finset R} (hfood : Q1.food ⊆ revClosure Q2 S) :
    revClosure Q1 S ⊆ revClosure Q2 S := by
  have hsub (A : Finset M) (hA : A ⊆ revClosure Q2 S) : ∃ m, A ⊆ revClosureAt Q2 S m := by
    choose f hf using fun y : A => (Finset.mem_filter.mp (hA y.2)).2
    exact ⟨A.attach.sup f, fun y hy => revClosureAt_mono_stage Q2 S (Finset.le_sup (f := f) (Finset.mem_attach _ ⟨y, hy⟩)) (hf ⟨y, hy⟩)⟩
  have hrec k : revClosureAt Q1 S k ⊆ revClosure Q2 S := by
    induction k with
    | zero => exact hfood
    | succ k ih =>
      intro x hx; simp [revClosureAt, revClosureStep, RevEnabledLhs, RevEnabledRhs, hl, hr, apply_ite (x ∈ ·)] at hx
      rcases hx with hx | ⟨r, hrS, h⟩
      · exact ih hx
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (obtain ⟨m, hm⟩ := hsub _ (h1.trans ih); exact mem_uf ⟨m + 1, by simp [revClosureAt, revClosureStep, RevEnabledLhs, RevEnabledRhs, apply_ite (x ∈ ·)]; exact Or.inr ⟨r, hrS, by tauto⟩⟩)
  exact fun _ hx => let ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2; hrec k hk

noncomputable def temporaryReactionClosure {N : ℕ} (L : ℕ) (S : Finset (Reaction N)) : Finset (Molecule N) :=
  Finset.univ.filter (fun x => ∃ k, x ∈ revClosureAt (binaryPolymerCRS N L) S k)

theorem temporaryReactionClosure_food {N L : ℕ} (S : Finset (Reaction N)) (x : Molecule N) (hx : molLength x ≤ L) :
    x ∈ temporaryReactionClosure L S := mem_uf ⟨0, mem_uf hx⟩

theorem temporaryReactionClosure_ligation {N L : ℕ} (S : Finset (Reaction N)) (r : Reaction N) (hr : r ∈ S)
    (hl : reactionLeft r ∈ temporaryReactionClosure L S) (hh : reactionRight r ∈ temporaryReactionClosure L S) :
    reactionProduct r ∈ temporaryReactionClosure L S := by
  obtain ⟨kl, hkl⟩ := (Finset.mem_filter.mp hl).2; obtain ⟨kr, hkr⟩ := (Finset.mem_filter.mp hh).2
  refine mem_uf ⟨max kl kr + 1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_union_left _ ?_⟩)⟩
  rw [ite_eq_left (by
    simpa [RevEnabledLhs, binaryPolymerCRS, Finset.insert_subset_iff] using
      And.intro (revClosureAt_mono_stage _ S (Nat.le_max_left _ _) hkl) (revClosureAt_mono_stage _ S (Nat.le_max_right _ _) hkr))]
  exact Finset.mem_singleton_self _

theorem temporaryReactionClosure_cleavage {N L : ℕ} (S : Finset (Reaction N)) (r : Reaction N) (hr : r ∈ S)
    (hp : reactionProduct r ∈ temporaryReactionClosure L S) :
    reactionLeft r ∈ temporaryReactionClosure L S ∧ reactionRight r ∈ temporaryReactionClosure L S := by
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
  have hadd y (hy : y ∈ ({reactionLeft r, reactionRight r} : Finset _)) : y ∈ temporaryReactionClosure L S :=
    mem_uf ⟨k + 1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_union_right _ (by
      rw [ite_eq_left (by simpa [RevEnabledRhs, binaryPolymerCRS] using hk)]; exact hy)⟩)⟩
  exact ⟨hadd _ (by simp), hadd _ (by simp)⟩

theorem temporaryReactionClosure_induction {N L : ℕ} (S : Finset (Reaction N)) (P : Molecule N → Prop)
    (hfood : ∀ x, molLength x ≤ L → P x)
    (hlig : ∀ r ∈ S, P (reactionLeft r) → P (reactionRight r) → P (reactionProduct r))
    (hcleave : ∀ r ∈ S, P (reactionProduct r) → P (reactionLeft r) ∧ P (reactionRight r))
    (x : Molecule N) (hx : x ∈ temporaryReactionClosure L S) : P x := by
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2; clear hx
  induction k generalizing x with
  | zero => exact hfood x (by simpa [revClosureAt, binaryPolymerCRS, binaryFood] using hk)
  | succ k ih =>
    rcases Finset.mem_union.mp hk with hx | hx
    · exact ih x hx
    · obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
      simp [RevEnabledLhs, RevEnabledRhs, binaryPolymerCRS, Finset.insert_subset_iff, apply_ite (x ∈ ·)] at hx
      rcases hx with ⟨⟨hl, hr'⟩, rfl⟩ | ⟨hp, rfl | rfl⟩
      · exact hlig r hr (ih _ hl) (ih _ hr')
      · exact (hcleave r hr (ih _ hp)).1
      · exact (hcleave r hr (ih _ hp)).2

/-! ### Short words & actual binary words -/

def shortBinaryWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => insert [] (((shortBinaryWords k).image (List.cons true)) ∪ ((shortBinaryWords k).image (List.cons false)))

theorem mem_shortBinaryWords (s : List Bool) (k : ℕ) : s ∈ shortBinaryWords k ↔ s.length ≤ k := by
  induction k generalizing s with
  | zero => simp [shortBinaryWords]
  | succ k ih => cases s with | nil => simp [shortBinaryWords] | cons b t => cases b <;> simp [shortBinaryWords, ih]

theorem shortBinaryWords_card_exact (n : ℕ) : (shortBinaryWords n).card + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp [shortBinaryWords]
  | succ n ih =>
    have hd : Disjoint ((shortBinaryWords n).image (List.cons true)) ((shortBinaryWords n).image (List.cons false)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
    rw [shortBinaryWords, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ List.cons_injective, Finset.card_image_of_injective _ List.cons_injective, pow_succ]
    omega

def actualBinaryWords (N : ℕ) : Finset (List Bool) := (shortBinaryWords N).erase []

theorem mem_actualBinaryWords (s : List Bool) (N : ℕ) : s ∈ actualBinaryWords N ↔ s ≠ [] ∧ s.length ≤ N := by
  simp only [actualBinaryWords, Finset.mem_erase, mem_shortBinaryWords]

theorem actualBinaryWords_card (N : ℕ) : (actualBinaryWords N).card = 2 ^ (N + 1) - 2 := by
  have h := shortBinaryWords_card_exact N
  rw [actualBinaryWords, Finset.card_erase_of_mem ((mem_shortBinaryWords [] N).mpr (by simp))]; omega

/-! ### Peierls contour/detour/diamond machinery for `measure_temporaryClosure_deficit` -/

def molecularContourConstant : ℕ := 2 * 7 ^ 64 * 81

noncomputable def contourBudget (a : I) (k : ℕ) : ENNReal :=
  (molecularContourConstant : ENNReal) * (1 - (toNNReal a : ENNReal) ^ 2) ^ k

section PeierlsInternal

private def BoundedFoodWord (L N : ℕ) := {s : List Bool // s = [] ∨ (L < s.length ∧ s.length ≤ N)}

private theorem bfw_len_le {L N : ℕ} (v : BoundedFoodWord L N) : v.1.length ≤ N :=
  v.2.elim (fun h => by simp [h]) (·.2)

private noncomputable instance (L N : ℕ) : Fintype (BoundedFoodWord L N) :=
  haveI : Finite (BoundedFoodWord L N) := Finite.of_injective
    (fun v : BoundedFoodWord L N => (⟨v.1, (mem_shortBinaryWords _ _).mpr (bfw_len_le v)⟩ : ↥(shortBinaryWords N)))
    fun _ _ h => Subtype.ext (congrArg (fun x : ↥(shortBinaryWords N) => x.1) h)
  Fintype.ofFinite _

private def bfwRoot (L N : ℕ) : BoundedFoodWord L N := ⟨[], Or.inl rfl⟩

private def wMolV (L N : ℕ) (s : List Bool) : BoundedFoodWord L N :=
  if h : L < s.length ∧ s.length ≤ N then ⟨s, Or.inr h⟩ else bfwRoot L N

private theorem bfw_nonroot_len {L N : ℕ} (v : BoundedFoodWord L N) (hv : v ≠ bfwRoot L N) : L < v.1.length :=
  v.2.elim (fun h => (hv (Subtype.ext h)).elim) (·.1)

private abbrev WEdge (L N : ℕ) := BoundedFoodWord L N × Bool
private noncomputable def wEdges (L N : ℕ) : Finset (WEdge L N) := Finset.univ.filter (·.1 ≠ bfwRoot L N)

private def wParent {L N : ℕ} (e : WEdge L N) : BoundedFoodWord L N :=
  ⟨if e.1.1.length ≤ L + 1 then [] else if e.2 then e.1.1.dropLast else e.1.1.tail, by
    by_cases h : e.1.1.length ≤ L + 1
    · exact Or.inl (by simp [h])
    · right; have := bfw_len_le e.1; cases e.2 <;> (simp [h]; omega)⟩

private theorem wParent_comm {L N : ℕ} (v : BoundedFoodWord L N) :
    wParent (wParent (v, true), false) = wParent (wParent (v, false), true) := Subtype.ext <| by
  by_cases h : v.1.length ≤ L + 1
  · simp [wParent, h]
  · simp only [wParent, ite_eq_right h, ↓reduceIte, Bool.false_eq_true, List.length_dropLast, List.length_tail]
    split_ifs <;> simp [List.tail_dropLast]

private noncomputable def wCut {L N : ℕ} (f : BoundedFoodWord L N → Bool) : Finset (WEdge L N) :=
  (wEdges L N).filter fun e => f e.1 ≠ f (wParent e)
private def wReach {L N : ℕ} (active : Finset (WEdge L N)) : BoundedFoodWord L N → BoundedFoodWord L N → Prop :=
  Relation.EqvGen fun x y => ∃ e ∈ active, e.1 = x ∧ wParent e = y

private def wSlot {L N : ℕ} (v : BoundedFoodWord L N) : Fin 4 → WEdge L N
  | 0 => (v, false) | 1 => (v, true) | 2 => (wParent (v, true), false) | 3 => (wParent (v, false), true)

private def wDiamAdj {L N : ℕ} (e d : WEdge L N) : Prop := ∃ v i j, wSlot v i = e ∧ wSlot v j = d

private def wContourReach {L N : ℕ} (C : Finset (WEdge L N)) :=
  Relation.EqvGen fun e d => e ∈ C ∧ d ∈ C ∧ wDiamAdj e d

private theorem wBond_connected {L N : ℕ} (f : BoundedFoodWord L N → Bool)
    (hmin : ∀ g, (wCut g).Nonempty → wCut g ⊆ wCut f → wCut g = wCut f)
    {e d : WEdge L N} (he : e ∈ wCut f) (hd : d ∈ wCut f) : wContourReach (wCut f) e d := by
  let F := (wCut f).filter (wContourReach (wCut f) e)
  have hsub : F ⊆ wCut f := Finset.filter_subset _ _
  have heF : e ∈ F := Finset.mem_filter.mpr ⟨he, .refl e⟩
  have hind (h : BoundedFoodWord L N → Bool) (x : WEdge L N) :
      decide (x ∈ wCut h) = (h x.1 ^^ h (wParent x)) := by
    rcases x with ⟨v, b⟩; by_cases hr : v = bfwRoot L N
    · subst hr; simp [wCut, wEdges, show wParent (bfwRoot L N, b) = bfwRoot L N from Subtype.ext (by simp [wParent, bfwRoot])]
    · cases h1 : h v <;> cases h2 : h (wParent (v, b)) <;> simp [wCut, wEdges, hr, h1, h2]
  have hFpar v : ((((decide ((v, false) ∈ F) ^^ decide ((v, true) ∈ F)) ^^
      decide ((wParent (v, true), false) ∈ F)) ^^ decide ((wParent (v, false), true) ∈ F)) = false) := by
    by_cases hex : ∃ i, wSlot v i ∈ F
    · obtain ⟨i, hi⟩ := hex
      have heq j : wSlot v j ∈ F ↔ wSlot v j ∈ wCut f := ⟨fun h => hsub h, fun hj =>
        Finset.mem_filter.mpr ⟨hj, .trans _ _ _ (Finset.mem_filter.mp hi).2
          (.rel _ _ ⟨(Finset.mem_filter.mp hi).1, hj, v, i, j, rfl, rfl⟩)⟩⟩
      have h0 := heq 0; have h1 := heq 1; have h2 := heq 2; have h3 := heq 3
      simp only [wSlot] at h0 h1 h2 h3; simp [h0, h1, h2, h3, hind, wParent_comm v, Bool.xor_left_comm]
    · push Not at hex; simp [Fin.forall_fin_succ, wSlot] at hex; simp [hex]
  let pot : ℕ → BoundedFoodWord L N → Bool :=
    Nat.rec (fun _ => false) fun _ ih v => decide ((v, true) ∈ F) ^^ ih (wParent (v, true))
  have hps k v : pot (k + 1) v = (decide ((v, true) ∈ F) ^^ pot k (wParent (v, true))) := rfl
  have hpot k (v : BoundedFoodWord L N) (hv : v.1.length - L ≤ k) :
      (pot k v ^^ pot k (wParent (v, false))) = decide ((v, false) ∈ F) ∧
      (pot k v ^^ pot k (wParent (v, true))) = decide ((v, true) ∈ F) := by
    induction k generalizing v with
    | zero =>
      have hr : v = bfwRoot L N := Subtype.ext (v.2.elim id fun h => by omega)
      have hn b : (bfwRoot L N, b) ∉ F := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub h)).1).2 rfl
      simp [pot, hr, hn]
    | succ k ih =>
      have hht : (wParent (v, true)).1.length - L ≤ k := by
        dsimp [wParent]; split_ifs <;> simp; omega
      obtain ⟨hil, hir⟩ := ih (wParent (v, true)) hht
      rw [wParent_comm v] at hil
      have hd := hFpar v; rw [hps, hps, hps]
      exact ⟨by rw [← hil] at hd; simpa [Bool.xor_comm, Bool.xor_left_comm] using congrArg (· ^^ decide ((v, false) ∈ F)) hd,
        by rw [← hir]; simp⟩
  have hgF : wCut (pot N) = F := by
    ext x; have hp := hpot N x.1 (by have := bfw_len_le x.1; omega)
    exact decide_eq_decide.mp (by rw [hind (pot N) x]; rcases x with ⟨v, b⟩; cases b <;> [exact hp.1; exact hp.2])
  exact (Finset.mem_filter.mp ((hgF ▸ hmin (pot N) (hgF.symm ▸ ⟨e, heF⟩) (hgF.symm ▸ hsub)).symm ▸ hd)).2

/-! #### Parent preimages, contour graph degree 9, and covering tour counting -/

private theorem bfwParent_pre {L N : ℕ} {b : Bool} {u v : BoundedFoodWord L N}
    (hv : v ≠ bfwRoot L N) (hp : wParent (u, b) = v) :
    ∃ c : Bool, u.1 = if b then v.1 ++ [c] else c :: v.1 := by
  have he := congrArg Subtype.val hp
  have hs : ¬ u.1.length ≤ L + 1 := fun h => hv (Subtype.ext (by simp [wParent, h] at he; exact he))
  cases b
  · simp only [wParent, ite_eq_right hs, Bool.false_eq_true, ite_false] at he
    cases hu : u.1 with | nil => simp [hu] at hs | cons c _ => exact ⟨c, by simp [hu] at he; simp [he]⟩
  · simp only [wParent, ite_eq_right hs, ite_true] at he
    have hu : u.1 ≠ [] := fun h => by simp [h] at hs
    exact ⟨u.1.getLast hu, he ▸ (List.dropLast_append_getLast hu).symm⟩

private theorem bfwParent_fiber_le {L N : ℕ} (b : Bool) (v : BoundedFoodWord L N) (hv : v ≠ bfwRoot L N) :
    (Finset.univ.filter fun u : BoundedFoodWord L N => wParent (u, b) = v).card ≤ 2 :=
  (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool).image fun c => if b then v.val ++ [c] else c :: v.val)
    Subtype.val (fun _ hu => let ⟨c, hc⟩ := bfwParent_pre hv (Finset.mem_filter.mp hu).2; Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc.symm⟩)
    (fun _ _ _ _ h => Subtype.ext h)).trans (Finset.card_image_le.trans (by decide))

private def wContourGraph (L N : ℕ) : SimpleGraph (WEdge L N) where
  Adj e d := e ∈ wEdges L N ∧ d ∈ wEdges L N ∧ e ≠ d ∧ wDiamAdj e d
  symm := ⟨fun _ _ ⟨h1, h2, hn, v, i, j, hi, hj⟩ => ⟨h2, h1, hn.symm, v, j, i, hj, hi⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

private theorem covering_tour {L N : ℕ} (C : Finset (WEdge L N)) (hsub : C ⊆ wEdges L N) (r : WEdge L N)
    (hr : r ∈ C) (hconn : ∀ d ∈ C, wContourReach C r d) :
    ∃ p : (wContourGraph L N).Walk r r, p.support.toFinset = C ∧ p.length = 2 * (C.card - 1) := by
  have hcross S (hs : S ⊆ C) (hrS : r ∈ S) (hne : S ≠ C) : ∃ u ∈ S, ∃ v ∈ C, v ∉ S ∧ (wContourGraph L N).Adj u v := by
    by_contra h
    have cl u hu v hv ha huS : v ∈ S := by_contra fun hvS =>
      h ⟨u, huS, v, hv, hvS, hsub hu, hsub hv, fun he => hvS (he ▸ huS), ha⟩
    have inv u v (hp : wContourReach C u v) : u ∈ S ↔ v ∈ S := by
      induction hp with
      | rel u v hr' => obtain ⟨hu, hv, w, i, j, hi, hj⟩ := hr'; exact ⟨cl u hu v hv ⟨w, i, j, hi, hj⟩, cl v hv u hu ⟨w, j, i, hj, hi⟩⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
    exact hne (Finset.Subset.antisymm hs fun d hd => (inv r d (hconn d hd)).mp hrS)
  have extd k (p : (wContourGraph L N).Walk r r) (hp : p.support.toFinset ⊆ C)
      (hl : p.length = 2 * (p.support.toFinset.card - 1)) (hk : (C \ p.support.toFinset).card = k) :
      ∃ q : (wContourGraph L N).Walk r r, q.support.toFinset = C ∧ q.length = 2 * (C.card - 1) := by
    induction k generalizing p with
    | zero =>
      have he := Finset.eq_of_subset_of_card_le hp (by have := Finset.card_sdiff_add_card_eq_card hp; omega)
      exact ⟨p, he, he ▸ hl⟩
    | succ k ih =>
      have hrp : r ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
      obtain ⟨u, hu, v, hv, hvs, huv⟩ := hcross _ hp hrp fun h => by simp [h] at hk
      have hu' := List.mem_toFinset.mp hu
      let q := (p.takeUntil u hu').append ((Walk.cons huv (Walk.cons huv.symm Walk.nil)).append (p.dropUntil u hu'))
      have hqs : q.support.toFinset = insert v p.support.toFinset := by
        ext x
        have hpx : x ∈ p.support ↔ x ∈ (p.takeUntil u hu').support ∨ x ∈ (p.dropUntil u hu').support := by
          conv_lhs => rw [← p.take_spec hu']
          exact Walk.mem_support_append_iff _ _
        simp only [q, List.mem_toFinset, Finset.mem_insert, Walk.mem_support_append_iff,
          Walk.support_cons, Walk.support_nil, List.mem_cons]
        have : u ∈ (p.takeUntil u hu').support := Walk.end_mem_support _; grind
      have hql : q.length = p.length + 2 := by
        have := congrArg Walk.length (p.take_spec hu'); simp only [Walk.length_append] at this
        simp only [q, Walk.length_append, Walk.length_cons, Walk.length_nil]; omega
      have hqsub : q.support.toFinset ⊆ C := hqs ▸ Finset.insert_subset hv hp
      have hc : q.support.toFinset.card = p.support.toFinset.card + 1 := hqs ▸ Finset.card_insert_of_notMem hvs
      have hpos : 0 < p.support.toFinset.card := Finset.card_pos.mpr ⟨r, hrp⟩
      have := Finset.card_sdiff_add_card_eq_card hp; have := Finset.card_sdiff_add_card_eq_card hqsub
      exact ih q hqsub (by omega) (by omega)
  exact extd _ Walk.nil (by simpa) (by simp) rfl

private noncomputable def wAnchoredContours (L N : ℕ) (r : WEdge L N) (b : ℕ) :=
  (wEdges L N).powerset.filter fun C => C.card = b ∧ r ∈ C ∧ ∀ d ∈ C, wContourReach C r d

/-! #### End-edit graph, contour locality, and anchor radius -/

private def endWordGraph : SimpleGraph (List Bool) where
  Adj u v := ∃ b : Bool, v = b :: u ∨ u = b :: v ∨ v = u ++ [b] ∨ u = v ++ [b]
  symm := ⟨fun _ _ ⟨b, h⟩ => ⟨b, by tauto⟩⟩
  loopless := ⟨fun _ ⟨b, h⟩ => by rcases h with h | h | h | h <;> (have := congrArg List.length h; simp at this)⟩

private noncomputable def wMolSide {L N : ℕ} (f : BoundedFoodWord L N → Bool) (c : Bool) : Finset (List Bool) :=
  (actualBinaryWords N).filter fun s => f (wMolV L N s) = c

private theorem wBond_anchor_radius {L N : ℕ} (f : BoundedFoodWord L N → Bool)
    (hmin : ∀ g, (wCut g).Nonempty → wCut g ⊆ wCut f → wCut g = wCut f)
    (e : WEdge L N) (he : e ∈ wCut f) (c : Bool)
    (hminor : (wMolSide f c).card ≤ (actualBinaryWords N \ wMolSide f c).card)
    (s : List Bool) (hs : s ∈ wMolSide f c) :
    ∃ p : endWordGraph.Walk s e.1.1, p.length ≤ 64 * (wCut f).card := by
  set b := (wCut f).card; set e1 := e.1.1; set A := actualBinaryWords N; set H := e1.length + 4 * b
  have hb : 1 ≤ b := Finset.card_pos.mpr ⟨e, he⟩
  obtain ⟨hsA, hsc⟩ := Finset.mem_filter.mp hs; obtain ⟨_, hsN⟩ := (mem_actualBinaryWords s N).mp hsA
  have heL : L < e1.length := bfw_nonroot_len e.1 (Finset.mem_filter.mp ((Finset.filter_subset _ _ : wCut f ⊆ wEdges L N) he)).2
  have heN : e1.length ≤ N := bfw_len_le e.1
  have hvia {u v core p1 r1 p2 r2 : List Bool} (hu : u = p1 ++ core ++ r1) (hv : v = p2 ++ core ++ r2) :
      ∃ q : endWordGraph.Walk u v, q.length ≤ p1.length + r1.length + p2.length + r2.length := by
    have hL p w : ∃ q : endWordGraph.Walk (p ++ w) w, q.length = p.length := by
      induction p with
      | nil => exact ⟨.nil, rfl⟩
      | cons b p ih => obtain ⟨q, hq⟩ := ih; exact ⟨.cons ⟨b, Or.inr (Or.inl rfl)⟩ q, by change q.length + 1 = _; simp [hq]⟩
    have hR w r : ∃ q : endWordGraph.Walk (w ++ r) w, q.length = r.length := by
      induction r using List.reverseRecOn with
      | nil => exact ⟨Walk.nil.copy (List.append_nil w).symm rfl, by simp⟩
      | append_singleton r b ih =>
        obtain ⟨q, hq⟩ := ih
        exact ⟨.cons ⟨b, Or.inr (Or.inr (Or.inr (List.append_assoc w r [b]).symm))⟩ q, by change q.length + 1 = _; simp [hq]⟩
    obtain ⟨a1, ha1⟩ := hR (p1 ++ core) r1; obtain ⟨b1, hb1⟩ := hL p1 core
    obtain ⟨a2, ha2⟩ := hR (p2 ++ core) r2; obtain ⟨b2, hb2⟩ := hL p2 core
    exact ⟨((a1.append b1).append (a2.append b2).reverse).copy hu.symm hv.symm, by simp [ha1, hb1, ha2, hb2]; omega⟩
  have hnil (h : s.length + e1.length ≤ 64 * b) : ∃ p : endWordGraph.Walk s e1, p.length ≤ 64 * b :=
    let ⟨p, hp⟩ := hvia (core := []) (p1 := s) (r1 := []) (p2 := e1) (r2 := []) (by simp) (by simp)
    ⟨p, by simp at hp; omega⟩
  by_cases hNsmall : N ≤ 32 * b
  · exact hnil (by omega)
  obtain ⟨pTour, hpTour, hlTour⟩ := covering_tour (wCut f) (Finset.filter_subset _ _) e he fun _ hx => wBond_connected f hmin he hx
  have hloc d (hd : d ∈ wCut f) : ∃ q : endWordGraph.Walk e1 d.1.1, q.length ≤ 4 * (b - 1) := by
    have hslot (v : BoundedFoodWord L N) (i : Fin 4) (hsi : wSlot v i ∈ wEdges L N) :
        ∃ p : endWordGraph.Walk (wSlot v i).1.1 v.1, p.length ≤ 1 := by
      fin_cases i <;> [exact ⟨.nil, Nat.zero_le 1⟩; exact ⟨.nil, Nat.zero_le 1⟩;
        (obtain ⟨c, hc⟩ := bfwParent_pre (b := true) (Finset.mem_filter.mp hsi).2 rfl; exact ⟨.cons ⟨c, Or.inr (Or.inr (Or.inl hc))⟩ .nil, le_rfl⟩);
        (obtain ⟨c, hc⟩ := bfwParent_pre (b := false) (Finset.mem_filter.mp hsi).2 rfl; exact ⟨.cons ⟨c, Or.inl hc⟩ .nil, le_rfl⟩)]
    have hlift : ∀ {x y : WEdge L N} (p : (wContourGraph L N).Walk x y),
        ∃ q : endWordGraph.Walk x.1.1 y.1.1, q.length ≤ 2 * p.length := fun p => by
      induction p with
      | nil => exact ⟨.nil, by simp⟩
      | @cons x y z hxy p ih =>
        have : (Walk.cons hxy p).length = p.length + 1 := rfl
        obtain ⟨hx, hy, _, v, i, j, rfl, rfl⟩ := hxy
        obtain ⟨p1, h1⟩ := hslot v i hx; obtain ⟨p2, h2⟩ := hslot v j hy; obtain ⟨q, hq⟩ := ih
        exact ⟨(p1.append p2.reverse).append q, by simp only [Walk.length_append, Walk.length_reverse]; omega⟩
    have hdp : d ∈ pTour.support := List.mem_toFinset.mp (hpTour.symm ▸ hd)
    obtain ⟨q, hq⟩ := hlift (pTour.takeUntil d hdp); have := pTour.length_takeUntil_le_length hdp; exact ⟨q, by omega⟩
  have hcutH d (hd : d ∈ wCut f) : d.1.1.length ≤ H := by
    obtain ⟨q, hq⟩ := hloc d hd
    have hlen : ∀ {u v : List Bool} (p : endWordGraph.Walk u v), v.length ≤ u.length + p.length := fun p => by
      induction p with
      | nil => simp
      | cons ha p ih => change _ ≤ _ + (p.length + 1); rcases ha with ⟨_, h | h | h | h⟩ <;> (have := congrArg List.length h; simp at this; omega)
    have := hlen q; change d.1.1.length ≤ e1.length + 4 * b; omega
  have hband (hHN : H + 2 ≤ N) {u v : BoundedFoodWord L N} (hu : H < u.1.length) (hv : H < v.1.length) : f u = f v := by
    have hstepS (s : List Bool) (hs : H < s.length) (hsN : s.length ≤ N) (b' : Bool) :
        f (wMolV L N s) = f (wMolV L N (if b' then s.dropLast else s.tail)) := by
      have hv1 : (wMolV L N s).1 = s := by simp [wMolV, show L < s.length ∧ s.length ≤ N from ⟨by omega, hsN⟩]
      have hne : wMolV L N s ≠ bfwRoot L N := fun h => by have := congrArg (·.1.length) h; rw [hv1] at this; simp only [bfwRoot, List.length_nil] at this; omega
      refine (by_contra fun hn => by
        have := hcutH (wMolV L N s, b') (Finset.mem_filter.mpr ⟨mem_uf hne, hn⟩); dsimp at this; rw [hv1] at this; omega :
        f (wMolV L N s) = f (wParent (wMolV L N s, b'))).trans (congrArg f (Subtype.ext ?_))
      dsimp [wParent]; rw [hv1]; cases b' <;> simp [wMolV, show ¬ s.length ≤ L + 1 by omega, show L < s.length - 1 ∧ s.length - 1 ≤ N by omega]
    have hdrop k (s : List Bool) (hs : H < s.length) (hsN : s.length ≤ N) (hk : s.length - (H + 1) = k) :
        f (wMolV L N s) = f (wMolV L N (s.take (H + 1))) := by
      induction k generalizing s with
      | zero => rw [List.take_of_length_le (by omega)]
      | succ k ih =>
        rw [hstepS s hs hsN true]; dsimp; rw [ih s.dropLast (by simp; omega) (by simp; omega) (by simp; omega)]
        congr 2; rw [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
    have hshift (t a : List Bool) (ha : a.length = H + 1) : f (wMolV L N a) = f (wMolV L N ((a ++ t).drop t.length)) := by
      induction t generalizing a with
      | nil => simp
      | cons c' t ih =>
        have h1 := hstepS (a ++ [c']) (by simp [ha]) (by simp [ha]; omega)
        have h1t : f (wMolV L N (a ++ [c'])) = f (wMolV L N a) := by simpa [List.dropLast_concat] using h1 true
        cases a with | nil => simp at ha | cons x a' =>
        have h1f := h1 false; simp at h1f
        rw [← h1t, List.cons_append, h1f, ih (a' ++ [c']) (by simpa using ha)]
        simp [List.append_assoc]
    have hself (x : BoundedFoodWord L N) (hx : H < x.1.length) : wMolV L N x.1 = x :=
      Subtype.ext (by simp [wMolV, show L < x.1.length ∧ x.1.length ≤ N from ⟨by omega, bfw_len_le x⟩])
    rw [← hself u hu, ← hself v hv, hdrop _ u.1 hu (bfw_len_le u) rfl, hdrop _ v.1 hv (bfw_len_le v) rfl,
      hshift (v.1.take (H + 1)) (u.1.take (H + 1)) (by simp; omega)]
    congr 2; exact List.drop_left' (by simp; omega)
  have hmaj (c0 : Bool) (hlt : (A \ wMolSide f c0).card < 2 ^ (N - 1)) : c ≠ c0 := fun hc0 => by
    rw [hc0] at hminor
    have hp := Finset.card_sdiff_add_card_eq_card (show wMolSide f c0 ⊆ A from Finset.filter_subset _ _)
    rw [show A.card = 2 ^ (N + 1) - 2 from actualBinaryWords_card N] at hp
    have : 2 ^ (N + 1) = 4 * 2 ^ (N - 1) := by rw [show N + 1 = N - 1 + 2 by omega, pow_add]; ring
    have : 1 ≤ 2 ^ (N - 1) := Nat.one_le_pow _ _ (by omega); omega
  by_cases hshort : e1.length ≤ 20 * b
  · let v0 : BoundedFoodWord L N := ⟨List.replicate N false, Or.inr ⟨by simp; omega, by simp⟩⟩
    have hconst t (ht : t ∈ A) (htl : H < t.length) : f (wMolV L N t) = f v0 :=
      hband (by omega)
        (by simp [wMolV, show L < t.length ∧ t.length ≤ N from ⟨by omega, ((mem_actualBinaryWords t N).mp ht).2⟩]; exact htl) (by simp [v0]; omega)
    have hcomp : A \ wMolSide f (f v0) ⊆ shortBinaryWords H := fun t ht =>
      let ⟨htA, htM⟩ := Finset.mem_sdiff.mp ht
      (mem_shortBinaryWords t H).mpr (by_contra fun hgt => htM (Finset.mem_filter.mpr ⟨htA, hconst t htA (by omega)⟩))
    have hcne := hmaj (f v0) <| (Finset.card_le_card hcomp).trans_lt <|
      (by have := shortBinaryWords_card_exact H; omega : (shortBinaryWords H).card < 2 ^ (H + 1)).trans_le (pow_le_pow_right₀ (by decide) (by omega))
    have hsH : s.length ≤ H := by_contra fun hgt => hcne (hsc.symm.trans (hconst s hsA (by omega)))
    exact hnil (by omega)
  · let core := (e1.drop (4 * b)).take (e1.length - 8 * b)
    have hcore_len : core.length = e1.length - 8 * b := by simp [core]; omega
    have he_decomp : e1 = e1.take (4 * b) ++ core ++ e1.drop (e1.length - 4 * b) := by
      rw [List.append_assoc, show e1.drop (e1.length - 4 * b) = (e1.drop (4 * b)).drop (e1.length - 8 * b) by
        rw [List.drop_drop]; congr 1; omega, List.take_append_drop, List.take_append_drop]
    have hcut_core d (hd : d ∈ wCut f) : ∃ l r, d.1.1 = l ++ core ++ r := by
      have hw : ∀ {u v : List Bool} (p : endWordGraph.Walk u v) l r, u = l ++ core ++ r → p.length ≤ l.length → p.length ≤ r.length → ∃ l' r', v = l' ++ core ++ r' := fun p => by
        induction p with
        | nil => exact fun l r hu _ _ => ⟨l, r, hu⟩
        | @cons u v' w ha p ih =>
          intro l r hu hl hr; simp only [Walk.length_cons] at hl hr
          rcases ha with ⟨c, rfl | rfl | rfl | rfl⟩
          · exact ih (c :: l) r (by simp [hu]) (by simp; omega) (by omega)
          · cases l with | nil => simp at hl | cons _ l' => exact ih l' r (by simp only [List.cons_append, List.cons.injEq] at hu; exact hu.2) (by simp at hl; omega) (by omega)
          · exact ih l (r ++ [c]) (by simp [hu, List.append_assoc]) (by omega) (by simp; omega)
          · cases r using List.reverseRecOn with | nil => simp at hr | append_singleton r' _ =>
              rw [← List.append_assoc] at hu; exact ih l r' (List.append_inj_left' hu rfl) (by omega) (by simp at hr; omega)
      obtain ⟨q, hq⟩ := hloc d hd; exact hw q _ _ he_decomp (by simp; omega) (by simp; omega)
    have havoid k (u : BoundedFoodWord L N) (hu : u.1.length ≤ k) (hav : ¬ ∃ l r, u.1 = l ++ core ++ r) :
        f u = f (bfwRoot L N) := by
      induction k generalizing u with
      | zero => rw [show u = bfwRoot L N from Subtype.ext (List.eq_nil_of_length_eq_zero (by omega))]
      | succ k ih =>
        by_cases hr : u = bfwRoot L N; · rw [hr]
        rw [show f u = f (wParent (u, true)) from by_contra fun hne => hav (hcut_core (u, true) (Finset.mem_filter.mpr ⟨mem_uf hr, hne⟩))]
        by_cases hlen : u.1.length ≤ L + 1
        · rw [show wParent (u, true) = bfwRoot L N from Subtype.ext (by simp [wParent, hlen, bfwRoot])]
        · refine ih _ (by simp [wParent, hlen]; omega) fun ⟨l, r, hlr⟩ => hav ⟨l, r ++ [u.1.getLast fun h => hr (Subtype.ext h)], ?_⟩
          rw [← List.append_assoc, ← hlr]; simp [wParent, hlen, List.dropLast_append_getLast]
    have hnonroot t (ht : t ∈ A) (hne : f (wMolV L N t) ≠ f (bfwRoot L N)) :
        ∃ l r, t = l ++ core ++ r ∧ l.length ≤ 12 * b + 1 ∧ r.length ≤ 12 * b + 1 := by
      have htN := ((mem_actualBinaryWords t N).mp ht).2
      have htL : L < t.length := by_contra fun hle => hne (by simp [wMolV, show ¬ (L < t.length ∧ t.length ≤ N) by omega])
      have htv : (wMolV L N t).1 = t := by simp [wMolV, htL, htN]
      obtain ⟨l, r, hlr⟩ : ∃ l r, t = l ++ core ++ r := by_contra fun hav =>
        hne (havoid N (wMolV L N t) (bfw_len_le _) (htv.symm ▸ hav))
      have hlen : t.length ≤ H + 1 := by_contra fun hgt => by
        have hcne : core ≠ [] := List.ne_nil_of_length_pos (by omega)
        let v0 : BoundedFoodWord L N := ⟨List.replicate (H + 1) (!core.head hcne), Or.inr ⟨by simp; omega, by simp; omega⟩⟩
        exact hne ((hband (by omega) (by rw [htv]; omega) (by simp [v0])).trans
          (havoid N v0 (bfw_len_le v0) fun ⟨l, r, hlr⟩ => by
            have := List.eq_of_mem_replicate (show core.head hcne ∈ v0.1 by rw [hlr]; simp [List.head_mem hcne])
            cases core.head hcne <;> simp at this))
      have hsum := congrArg List.length hlr; simp only [List.length_append] at hsum; exact ⟨l, r, hlr, by omega, by omega⟩
    let env := ((shortBinaryWords (12 * b + 1)) ×ˢ (shortBinaryWords (12 * b + 1))).image fun lr => lr.1 ++ core ++ lr.2
    have hcomp : A \ wMolSide f (f (bfwRoot L N)) ⊆ env := fun t ht => by
      obtain ⟨htA, htM⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨l, r, hlr, hl, hr⟩ := hnonroot t htA fun heq => htM (Finset.mem_filter.mpr ⟨htA, heq⟩)
      exact Finset.mem_image.mpr ⟨(l, r), Finset.mem_product.mpr ⟨(mem_shortBinaryWords l _).mpr hl, (mem_shortBinaryWords r _).mpr hr⟩, hlr.symm⟩
    have henv_lt : env.card < 2 ^ (N - 1) := by
      have hp : (shortBinaryWords (12 * b + 1)).card < 2 ^ (12 * b + 1 + 1) := by have := shortBinaryWords_card_exact (12 * b + 1); omega
      exact ((Finset.card_image_le.trans (by rw [Finset.card_product])).trans_lt (Nat.mul_self_lt_mul_self hp)).trans_le
        (by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by omega))
    obtain ⟨l, r, hlr, hl, hr⟩ := hnonroot s hsA (hsc.symm ▸ hmaj _ ((Finset.card_le_card hcomp).trans_lt henv_lt))
    obtain ⟨p, hp⟩ := hvia hlr he_decomp
    simp only [List.length_take, List.length_drop] at hp; exact ⟨p, by omega⟩

/-! #### End-word balls, envelope count, detours, and `measure_temporaryClosure_deficit` -/

private def endWordChoices (s : List Bool) : Finset (List Bool) :=
  [s, s.tail, s.dropLast, true :: s, false :: s, s ++ [true], s ++ [false]].toFinset

private def endWordBall : ℕ → List Bool → Finset (List Bool)
  | 0, s => {s}
  | k + 1, s => (endWordChoices s).biUnion (endWordBall k)

private noncomputable def wMolEnvelope (L N : ℕ) (s : List Bool) (b : ℕ) :=
  ((wEdges L N).filter fun e => e.1.1 ∈ endWordBall (64 * b) s).biUnion fun e => wAnchoredContours L N e b

private abbrev WShortKey (L N w : ℕ) := WEdge L N × Fin w

private noncomputable def wDetourLower {L N w : ℕ} (d : WShortKey L N w) : Option (WShortKey L N w) :=
  if d.2.1 = 0 ∨ wParent d.1 = bfwRoot L N then none
  else some ((wParent d.1, d.1.2), ⟨d.2.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) d.2.2⟩)

private noncomputable def wDetourKeys {L N w : ℕ} (d : WShortKey L N w) : Finset (WShortKey L N w) :=
  {d} ∪ (wDetourLower d).toFinset

private noncomputable def wShortReaction {L N w : ℕ} (hL : 2 * w ≤ L) (r : WShortKey L N w) : Option (Reaction N) :=
  if hr : r.1.1 = bfwRoot L N then none
  else
    let hl := bfw_nonroot_len r.1.1 hr
    let x := sourceWordMolecule r.1.1.1 (by omega) (bfw_len_le r.1.1)
    let sp := if r.1.2 then molLength x - (r.2.1 + 1) else r.2.1 + 1
    some (sourceSplitReaction x sp
      (by have := r.2.2; cases hb : r.1.2 <;> [simp [sp, hb]; (simp [sp, x, hb]; omega)])
      (by have := r.2.2; cases hb : r.1.2 <;> (simp [sp, x, hb]; omega)))

private noncomputable def wDetourRxns {L N w : ℕ} (hL : 2 * w ≤ L) (d : WShortKey L N w) : Finset (Reaction N) :=
  (wDetourKeys d).biUnion fun r => (wShortReaction hL r).toFinset

private theorem wShortReaction_spec {L N w : ℕ} (hL : 2 * w ≤ L) {r : WShortKey L N w} {a : Reaction N}
    (hr : wShortReaction hL r = some a) :
    r.1.1 ≠ bfwRoot L N ∧ moleculeWord (reactionProduct a) = r.1.1.1 ∧
      reactionLeftLength a = if r.1.2 then r.1.1.1.length - (r.2.1 + 1) else r.2.1 + 1 := by
  have hrn : r.1.1 ≠ bfwRoot L N := fun h => by simp [wShortReaction, h] at hr
  unfold wShortReaction at hr; rw [dite_eq_right hrn] at hr
  have ha := Option.some.inj hr; subst a; exact ⟨hrn, by simp, by simp⟩

private def wFail {L N w : ℕ} (hL : 2 * w ≤ L) (U : Finset (WShortKey L N w)) : Set (Reaction N → Prop) :=
  {ω | ∀ d ∈ U, ¬ ∀ r ∈ wDetourRxns hL d, ω r}

private def wBadP {L N w : ℕ} (hL : 2 * w ≤ L) (s : List Bool) (ω : Reaction N → Prop) : Prop :=
  ∃ j : ℕ, ∃ C ∈ wMolEnvelope L N s (j + 1), ω ∈ wFail hL (C ×ˢ (Finset.univ : Finset (Fin w)))

private noncomputable def wEff {L N w : ℕ} (hL : 2 * w ≤ L) (ω : Reaction N → Prop) : Finset (WEdge L N) :=
  (wEdges L N).filter fun e => ∃ j : Fin w, ∀ r ∈ wDetourRxns hL (e, j), ω r

private theorem wBadP_meas {L N w k : ℕ} (hL : 2 * w ≤ L) (hk : 5 * k ≤ w) (s : List Bool) (a : I) :
    (Measure.pi fun _ : Reaction N => ambientCoordLaw a) {ω | wBadP hL s ω} ≤ contourBudget a k / (1 - contourBudget a k) := by
  let μ := Measure.pi fun _ : Reaction N => ambientCoordLaw a; let p : ENNReal := (toNNReal a : ENNReal); let rx := @wDetourRxns L N w hL
  have hdeg (e : WEdge L N) : ((wContourGraph L N).neighborFinset e).card ≤ 9 := by
    by_cases he : e ∈ wEdges L N
    · have hn : e.1 ≠ bfwRoot L N := (Finset.mem_filter.mp he).2
      let inc := Finset.univ.filter fun v : BoundedFoodWord L N => ∃ i, wSlot v i = e
      have hinc : inc.card ≤ 3 := by
        rcases e with ⟨u, b⟩
        have hs : inc ⊆ insert u (Finset.univ.filter fun v => wParent (v, !b) = u) := fun v hv => by
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hv).2; cases b <;> fin_cases i <;> simp_all [wSlot]
        have := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _); have := bfwParent_fiber_le (!b) u hn; omega
      have hsub : (wContourGraph L N).neighborFinset e ⊆ inc.biUnion fun v => ((Finset.univ : Finset (Fin 4)).image (wSlot v)).erase e :=
        fun d hd => by
          obtain ⟨_, _, hne, v, i, j, hi, hj⟩ := (mem_neighborFinset _ _ _).mp hd
          exact Finset.mem_biUnion.mpr ⟨v, mem_uf ⟨i, hi⟩, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩⟩⟩
      exact ((Finset.card_le_card hsub).trans <| card_biUnion_le_mul inc _ 3 fun v hv => by
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hv).2
        have hc : ((Finset.univ : Finset (Fin 4)).image (wSlot v)).card ≤ 4 := Finset.card_image_le.trans (by decide)
        rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)]; omega).trans (by omega)
    · rw [show (wContourGraph L N).neighborFinset e = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun _ hd => he ((mem_neighborFinset _ _ _).mp hd).1]; simp
  have henv b (hb : 0 < b) : (wMolEnvelope L N s b).card ≤ molecularContourConstant ^ b := by
    have hball m t : (endWordBall m t).card ≤ 7 ^ m := by
      induction m generalizing t with
      | zero => simp [endWordBall]
      | succ m ih =>
        simp only [endWordBall]
        exact (card_biUnion_le_mul _ _ (7 ^ m) fun v _ => ih v).trans
          (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (List.toFinset_card_le _))
    have hwalks n (u v : WEdge L N) : ((wContourGraph L N).finsetWalkLength n u v).card ≤ 9 ^ n := by
      induction n generalizing u v with
      | zero => simp only [finsetWalkLength]; split <;> [ (rename_i h; subst v; simp); simp ]
      | succ n ih =>
        simp only [finsetWalkLength]
        exact (card_biUnion_le_mul _ _ (9 ^ n) fun w' _ => by simpa using ih w' v).trans
          (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by simpa [SimpleGraph.neighborFinset] using hdeg u))
    have hanc : ((wEdges L N).filter fun e => e.1.1 ∈ endWordBall (64 * b) s).card ≤ 2 * 7 ^ (64 * b) := by
      have h1 := Finset.card_le_card_of_injOn (s := (wEdges L N).filter fun e => e.1.1 ∈ endWordBall (64 * b) s)
        (t := endWordBall (64 * b) s ×ˢ (Finset.univ : Finset Bool)) (fun e => (e.1.1, e.2))
        (fun _ he => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2, Finset.mem_univ _⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) h.2)
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h1
      have := hball (64 * b) s; omega
    have hraw := (card_biUnion_le_mul _ _ (81 ^ (b - 1)) fun r _ => by
      have hs : wAnchoredContours L N r b ⊆ ((wContourGraph L N).finsetWalkLength (2 * (b - 1)) r r).image (·.support.toFinset) := fun C hC => by
        obtain ⟨hp, hb', hr, hc⟩ := Finset.mem_filter.mp hC
        obtain ⟨p, hps, hpl⟩ := covering_tour C (Finset.mem_powerset.mp hp) r hr hc
        exact Finset.mem_image.mpr ⟨p, mem_finsetWalkLength_iff.mpr (hb' ▸ hpl), hps⟩
      simpa [pow_mul] using (Finset.card_le_card hs).trans (Finset.card_image_le.trans (hwalks _ r r))).trans (Nat.mul_le_mul_right _ hanc)
    have h2 : 2 ≤ 2 ^ b := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ 2) (show 1 ≤ b by omega)
    calc _ ≤ 2 * 7 ^ (64 * b) * 81 ^ (b - 1) := hraw
      _ ≤ 2 ^ b * 7 ^ (64 * b) * 81 ^ b := Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) (pow_le_pow_right₀ (by decide) (Nat.sub_le b 1))
      _ = molecularContourConstant ^ b := by simp only [molecularContourConstant, mul_pow, pow_mul]
  have hrc d : (rx d).card ≤ 2 :=
    (card_biUnion_le_mul _ _ 1 fun r _ => by cases wShortReaction hL r <;> simp).trans
      (by simpa [wDetourKeys] using (Finset.card_union_le _ _).trans (by cases wDetourLower d <;> simp : ({d} : Finset _).card + _ ≤ 2))
  have hinc (r0 : Reaction N) : (Finset.univ.filter fun d : WShortKey L N w => r0 ∈ rx d).card ≤ 3 := by
    by_cases ha : ∃ r : WShortKey L N w, wShortReaction hL r = some r0
    · obtain ⟨r, hr⟩ := ha
      let low := Finset.univ.filter fun d : WShortKey L N w => wDetourLower d = some r
      have hsub : (Finset.univ.filter fun d : WShortKey L N w => r0 ∈ rx d) ⊆ insert r low := fun d hd => by
        obtain ⟨s', hs', hsa⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hd).2
        have hsr : s' = r := by
          obtain ⟨hsn, hps, hls⟩ := wShortReaction_spec hL (Option.mem_toFinset.mp hsa)
          obtain ⟨_, hpr, hlr⟩ := wShortReaction_spec hL hr
          have hv : s'.1.1 = r.1.1 := Subtype.ext (hps.symm.trans hpr)
          have hrl := bfw_nonroot_len s'.1.1 hsn
          rcases s' with ⟨⟨sv, ss⟩, sj⟩; rcases r with ⟨⟨rv, rs⟩, rj⟩; dsimp at hv hrl hlr hls; subst rv
          have hsp := hls.symm.trans hlr; have := sj.2; have := rj.2
          cases ss <;> cases rs <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hsp <;>
            first | omega | exact Prod.ext rfl (Fin.ext (by dsimp only at hsp ⊢; omega))
        rw [hsr] at hs'
        simp only [wDetourKeys, Finset.mem_union, Finset.mem_singleton, Option.mem_toFinset] at hs'
        exact hs'.elim (fun h => Finset.mem_insert.mpr (Or.inl h.symm)) (fun h => Finset.mem_insert.mpr (Or.inr (mem_uf h)))
      have hlow : low.card ≤ 2 := by
        have hdet d (h : wDetourLower d = some r) : wParent d.1 = r.1.1 ∧ d.1.2 = r.1.2 ∧ d.2.1 = r.2.1 + 1 := by
          unfold wDetourLower at h; split_ifs at h with hz
          obtain rfl := Option.some.inj h; push Not at hz; exact ⟨rfl, rfl, by dsimp; omega⟩
        exact (Finset.card_le_card_of_injOn (t := Finset.univ.filter fun u : BoundedFoodWord L N => wParent (u, r.1.2) = r.1.1)
          (fun d : WShortKey L N w => d.1.1)
          (fun d hd => let ⟨hp, hs, _⟩ := hdet d (Finset.mem_filter.mp hd).2; mem_uf (by simpa only [← hs, Prod.mk.eta] using hp))
          (fun d hd e he hde => by
            obtain ⟨_, hs, hj⟩ := hdet d (Finset.mem_filter.mp hd).2; obtain ⟨_, ht, hk'⟩ := hdet e (Finset.mem_filter.mp he).2
            exact Prod.ext (Prod.ext hde (hs.trans ht.symm)) (Fin.ext (by omega)))).trans
          (bfwParent_fiber_le r.1.2 r.1.1 (wShortReaction_spec hL hr).1)
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    · rw [show (Finset.univ.filter fun d : WShortKey L N w => r0 ∈ rx d) = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun _ hd =>
        let ⟨r, _, hr⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hd).2; ha ⟨r, Option.mem_toFinset.mp hr⟩]; simp
  have hfail_one (B : Finset (Reaction N)) : μ {ω | ¬ ∀ r ∈ B, ω r} = 1 - p ^ B.card := by
    change μ ({ω | ∀ r ∈ B, ω r}ᶜ) = _
    rw [measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ,
      show {ω : Reaction N → Prop | ∀ r ∈ B, ω r} = (B : Set _).pi fun _ => {True} by ext; simp, Measure.pi_pi_finset]
    simp [ambientCoordLaw, p]
  have hind_all : iIndepFun (fun r (ω : Reaction N → Prop) => ω r) μ := by
    rw [show μ = Measure.infinitePi fun _ : Reaction N => ambientCoordLaw a from (Measure.infinitePi_eq_pi _).symm]
    exact iIndepFun_infinitePi fun _ => measurable_id
  have hprod : ∀ U : Finset (WShortKey L N w),
      (∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (rx i) (rx j)) → μ (wFail hL U) = ∏ d ∈ U, (1 - p ^ (rx d).card) := fun U => by
    induction U using Finset.induction_on with
    | empty => intro _; simp [wFail]
    | @insert i U hi ih =>
      intro hdU
      have hBD : Disjoint (rx i) (U.biUnion rx) := Finset.disjoint_left.mpr fun r hri hrD => by
        obtain ⟨j, hj, hrj⟩ := Finset.mem_biUnion.mp hrD
        exact Finset.disjoint_left.mp (hdU i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))) hri hrj
      have hp := ((hind_all.indepFun_finset (rx i) (U.biUnion rx) hBD fun r => measurable_pi_apply r).comp
        (measurable_of_finite fun (v : rx i → Prop) => ¬ ∀ r (hr : r ∈ rx i), v ⟨r, hr⟩)
        (measurable_of_finite fun (v : U.biUnion rx → Prop) =>
          ∀ j (hj : j ∈ U), ¬ ∀ r (hr : r ∈ rx j), v ⟨r, Finset.mem_biUnion.mpr ⟨j, hj, hr⟩⟩)).measure_inter_preimage_eq_mul
        {True} {True} (MeasurableSet.singleton True) (MeasurableSet.singleton True)
      rw [show wFail hL (insert i U) = {ω | ¬ ∀ r ∈ rx i, ω r} ∩ wFail hL U by ext; simp [wFail, rx], Finset.prod_insert hi,
        ← hfail_one (rx i), ← ih fun j hj k hk hne => hdU j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne]
      simpa only [Function.comp_def, Set.preimage, Set.mem_singleton_iff, eq_iff_iff, iff_true, wFail] using hp
  have hfail (C : Finset (WEdge L N)) : μ (wFail hL (C ×ˢ (Finset.univ : Finset (Fin w)))) ≤ ((1 - p ^ 2) ^ k) ^ C.card := by
    let S := C ×ˢ (Finset.univ : Finset (Fin w))
    let P (T : Finset (WShortKey L N w)) : Prop := ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (rx i) (rx j)
    let fam := S.powerset.filter P
    obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image fam Finset.card ⟨∅, by simp [fam, P]⟩
    obtain ⟨hTS, hdis⟩ := Finset.mem_filter.mp hT; have hsub := Finset.mem_powerset.mp hTS
    let nb j := insert j ((rx j).biUnion fun r => (Finset.univ.filter fun i => r ∈ rx i).erase j)
    have hcov : S ⊆ T.biUnion nb := fun i hi => by
      by_cases hiT : i ∈ T
      · exact Finset.mem_biUnion.mpr ⟨i, hiT, Finset.mem_insert_self _ _⟩
      · obtain ⟨j, hj, hij⟩ : ∃ j ∈ T, ¬ Disjoint (rx i) (rx j) := by_contra fun hn => by
          push Not at hn
          have hnew : insert i T ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi hsub),
            fun j hj k hk hne => by
              rcases Finset.mem_insert.mp hj with rfl | hjT <;> rcases Finset.mem_insert.mp hk with rfl | hkT <;>
                first | exact (hne rfl).elim | exact hn _ ‹_› | exact (hn _ ‹_›).symm | exact hdis _ hjT _ hkT hne⟩
          have := hmax _ hnew; rw [Finset.card_insert_of_notMem hiT] at this; omega
        obtain ⟨r, hri, hrj⟩ := Finset.not_disjoint_iff.mp hij
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr
          ⟨r, hrj, Finset.mem_erase.mpr ⟨fun he => hiT (he ▸ hj), mem_uf hri⟩⟩⟩
    have hcard : S.card ≤ 5 * T.card := ((Finset.card_le_card hcov).trans <| card_biUnion_le_mul T nb 5 fun j _ =>
      (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
        ((card_biUnion_le_mul (rx j) _ 2 fun r hr => by
          have := Finset.card_erase_add_one (mem_uf hr : j ∈ Finset.univ.filter fun i => r ∈ rx i)
          have := hinc r; omega).trans (by have := hrc j; omega)) 1).trans (by rw [Nat.mul_comm])
    simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
    have hkt : k * C.card ≤ T.card := by have := Nat.mul_le_mul_right C.card hk; nlinarith
    have ha1 : p ≤ 1 := by dsimp [p]; exact_mod_cast a.2.2
    calc μ (wFail hL S) ≤ μ (wFail hL T) := measure_mono fun _ h d hd => h d (hsub hd)
      _ = ∏ d ∈ T, (1 - p ^ (rx d).card) := hprod T hdis
      _ ≤ ∏ _d ∈ T, (1 - p ^ 2) := Finset.prod_le_prod fun d _ => tsub_le_tsub_left (pow_le_pow_of_le_one (zero_le : 0 ≤ p) ha1 (hrc d)) 1
      _ = (1 - p ^ 2) ^ T.card := by simp
      _ ≤ (1 - p ^ 2) ^ (k * C.card) := pow_le_pow_of_le_one (zero_le : (0 : ENNReal) ≤ _) (tsub_le_self : (1 : ENNReal) - _ ≤ 1) hkt
      _ = _ := pow_mul _ _ _
  rw [show {ω : Reaction N → Prop | wBadP hL s ω} = ⋃ j : ℕ, ⋃ C ∈ wMolEnvelope L N s (j + 1),
      wFail hL (C ×ˢ (Finset.univ : Finset (Fin w))) by ext; simp [wBadP]]
  calc _ ≤ ∑' j : ℕ, μ (⋃ C ∈ wMolEnvelope L N s (j + 1), wFail hL (C ×ˢ Finset.univ)) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, (contourBudget a k) ^ (j + 1) := ENNReal.tsum_le_tsum fun j => by
        calc _ ≤ ∑ C ∈ wMolEnvelope L N s (j + 1), μ (wFail hL (C ×ˢ Finset.univ)) := measure_biUnion_finset_le _ _
          _ ≤ ∑ _C ∈ wMolEnvelope L N s (j + 1), ((1 - p ^ 2) ^ k) ^ (j + 1) :=
              Finset.sum_le_sum fun C hC => by obtain ⟨_, _, hCe⟩ := Finset.mem_biUnion.mp hC; rw [← (Finset.mem_filter.mp hCe).2.1]; exact hfail C
          _ ≤ (molecularContourConstant : ENNReal) ^ (j + 1) * ((1 - p ^ 2) ^ k) ^ (j + 1) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast henv (j + 1) (Nat.succ_pos j)
          _ = (contourBudget a k) ^ (j + 1) := by rw [contourBudget, mul_pow]
    _ = _ := by rw [ENNReal.tsum_geometric_add_one, div_eq_mul_inv]

end PeierlsInternal

theorem measure_temporaryClosure_deficit {L N w k : ℕ} (hL : 2 * w ≤ L)
    (hk : 5 * k ≤ w) (hfood : 0 < L) (hN : 0 < N) (a : I) (d : ℕ) (hd : 0 < d) :
    (Measure.pi fun _ : Reaction N => ambientCoordLaw a) {ω |
      (temporaryReactionClosure L (Finset.univ.filter ω)).card + d ≤ Fintype.card (Molecule N)} ≤
      contourBudget a k / (1 - contourBudget a k) +
      (Fintype.card (Molecule N) : ENNReal) * (contourBudget a k / (1 - contourBudget a k)) / d := by
  let μ := Measure.pi fun _ : Reaction N => ambientCoordLaw a; let B := contourBudget a k / (1 - contourBudget a k)
  let bad (ω : Reaction N → Prop) : Finset ↥(actualBinaryWords N) := Finset.univ.filter fun s => wBadP hL s.val ω
  rw [show Fintype.card (Molecule N) = Fintype.card ↥(actualBinaryWords N) by rw [card_molecules_exact, Fintype.card_coe, actualBinaryWords_card]]
  have hsub : {ω : Reaction N → Prop | (temporaryReactionClosure L (Finset.univ.filter ω)).card + d ≤ Fintype.card ↥(actualBinaryWords N)} ⊆
      {ω | wBadP hL [false] ω} ∪ {ω | d ≤ (bad ω).card} := fun ω hω =>
    if hr : wBadP hL [false] ω then Or.inl hr else Or.inr (by
      let pool := Finset.univ.filter fun s : ↥(actualBinaryWords N) => wReach (wEff hL ω) (bfwRoot L N) (wMolV L N s.1)
      have := (Finset.card_le_card (show (Finset.univ : Finset ↥(actualBinaryWords N)) ⊆ bad ω ∪ pool from fun x _ =>
        if hx : x ∈ bad ω then Finset.mem_union_left _ hx else Finset.mem_union_right _ (mem_uf (by
          have hball : ∀ m {u v : List Bool} (q : endWordGraph.Walk u v), q.length ≤ m → v ∈ endWordBall m u := fun m => by
            induction m with
            | zero => intro u v q hm; rw [q.eq_of_length_eq_zero (by omega)]; simp [endWordBall]
            | succ m ih =>
              intro u v q hm; cases q with
              | nil => exact Finset.mem_biUnion.mpr ⟨u, by simp [endWordChoices], ih .nil (Nat.zero_le _)⟩
              | cons ha q => exact Finset.mem_biUnion.mpr ⟨_, by rcases ha with ⟨b, rfl | rfl | rfl | rfl⟩ <;> cases b <;> simp [endWordChoices],
                  ih q (Nat.le_of_succ_le_succ hm)⟩
          rw [show bfwRoot L N = wMolV L N [false] by simp [wMolV, show ¬ L < 1 by omega]]; by_contra hn
          set u := wMolV L N [false]; set v := wMolV L N x.1; set active := wEff hL ω
          have hex : ∃ m, ∃ f : BoundedFoodWord L N → Bool, f u ≠ f v ∧ wCut f ⊆ wEdges L N \ active ∧ (wCut f).card = m := by
            let f y := decide (wReach active u y)
            refine ⟨(wCut f).card, f, by simp [f, hn]; exact .refl u, fun e he => ?_, rfl⟩
            obtain ⟨heE, hd'⟩ := Finset.mem_filter.mp he
            refine Finset.mem_sdiff.mpr ⟨heE, fun heA => hd' ?_⟩
            have hab : wReach active e.1 (wParent e) := .rel _ _ ⟨e, heA, rfl, rfl⟩
            simp only [f, show wReach active u e.1 ↔ wReach active u (wParent e) from
              ⟨fun h' => .trans _ _ _ h' hab, fun h' => .trans _ _ _ h' (.symm _ _ hab)⟩]
          obtain ⟨f, hneq, hcut, hcard⟩ := Nat.find_spec hex
          have hmin0 g hg hgc : (wCut f).card ≤ (wCut g).card := hcard ▸ Nat.find_min' hex ⟨g, hg, hgc, rfl⟩
          have ⟨e, he⟩ : (wCut f).Nonempty := by_contra fun hne => by
            have hroot m (y : BoundedFoodWord L N) (hy : y.1.length ≤ m) : f y = f (bfwRoot L N) := by
              induction m generalizing y with
              | zero => rw [show y = bfwRoot L N from Subtype.ext (List.eq_nil_of_length_eq_zero (by omega))]
              | succ m ih =>
                by_cases hr' : y = bfwRoot L N; · rw [hr']
                rw [show f y = f (wParent (y, true)) from by_contra fun hd' => hne ⟨(y, true), Finset.mem_filter.mpr ⟨mem_uf hr', hd'⟩⟩]
                exact ih _ (by dsimp [wParent]; split_ifs <;> simp; omega)
            exact hneq ((hroot N u (bfw_len_le u)).trans (hroot N v (bfw_len_le v)).symm)
          have hmin g (hgne : (wCut g).Nonempty) (hgsub : wCut g ⊆ wCut f) : wCut g = wCut f := by
            by_cases hsep : g u ≠ g v
            · exact Finset.eq_of_subset_of_card_le hgsub (hmin0 g hsep (hgsub.trans hcut))
            · have hxor : (f u ^^ g u) ≠ (f v ^^ g v) := fun h => hneq (by rw [not_ne_iff.mp hsep] at h; simpa using congrArg (· ^^ g v) h)
              have hc : wCut (fun y => f y ^^ g y) = wCut f \ wCut g := by
                ext e'; by_cases he' : e' ∈ wEdges L N
                · have hi : g e'.1 ≠ g (wParent e') → f e'.1 ≠ f (wParent e') := fun hg =>
                    (Finset.mem_filter.mp (hgsub (Finset.mem_filter.mpr ⟨he', hg⟩))).2
                  simp only [wCut, Finset.mem_sdiff, Finset.mem_filter, he', true_and]
                  cases h1 : f e'.1 <;> cases h2 : f (wParent e') <;> cases h3 : g e'.1 <;> cases h4 : g (wParent e') <;> simp [h1, h2, h3, h4] at hi ⊢
                · simp [wCut, he']
              have hm := hmin0 (fun y => f y ^^ g y) hxor (hc ▸ Finset.sdiff_subset.trans hcut)
              have hlt := Finset.card_lt_card (Finset.sdiff_ssubset hgsub hgne); rw [hc] at hm; omega
          have hminor_bad c t (ht : t ∈ wMolSide f c) (hm : (wMolSide f c).card ≤ (actualBinaryWords N \ wMolSide f c).card) : wBadP hL t ω := by
            obtain ⟨p, hp⟩ := wBond_anchor_radius f hmin e he c hm t ht
            refine ⟨(wCut f).card - 1, wCut f, ?_, fun ⟨d', j⟩ hdj hop => ?_⟩
            · rw [Nat.sub_add_cancel (Finset.card_pos.mpr ⟨e, he⟩)]
              exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨(Finset.filter_subset _ _ : wCut f ⊆ wEdges L N) he, hball _ p hp⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), rfl, he, fun _ hd' => wBond_connected f hmin he hd'⟩⟩
            · obtain ⟨hb, hnd⟩ := Finset.mem_sdiff.mp (hcut (Finset.mem_product.mp hdj).1)
              exact hnd (Finset.mem_filter.mpr ⟨hb, j, hop⟩)
          have hcomp c1 c2 (h : c1 ≠ c2) : actualBinaryWords N \ wMolSide f c1 = wMolSide f c2 := by
            ext t; simp only [Finset.mem_sdiff, wMolSide, Finset.mem_filter]
            cases c1 <;> cases c2 <;> cases f (wMolV L N t) <;> simp at h ⊢
          rcases le_total (wMolSide f (f u)).card (wMolSide f (f v)).card with hm | hm
          · exact hr (hminor_bad _ _ (Finset.mem_filter.mpr ⟨(mem_actualBinaryWords _ _).mpr ⟨by simp, by simp; omega⟩, rfl⟩) (by rwa [hcomp _ _ hneq]))
          · exact hx (mem_uf (hminor_bad _ _ (Finset.mem_filter.mpr ⟨x.2, rfl⟩) (by rwa [hcomp _ _ hneq.symm]))))))).trans (Finset.card_union_le _ _)
      simp only [Finset.card_univ] at this
      let S := Finset.univ.filter ω; let cl := temporaryReactionClosure L S
      let gen (v : BoundedFoodWord L N) := ∀ h : 0 < v.1.length, sourceWordMolecule v.1 h (bfw_len_le v) ∈ cl
      have hgen_iff (x : Molecule N) : gen (wMolV L N (moleculeWord x)) ↔ x ∈ cl := by
        by_cases hxl : L < (moleculeWord x).length
        · have hx : ∀ h, sourceWordMolecule (moleculeWord x) h (moleculeWord_cap x) = x := fun _ => moleculeWord_injective (sourceWordMolecule_word _ _ _)
          simp [gen, wMolV, hxl, moleculeWord_cap, hx, show 0 < (moleculeWord x).length by omega]
        · simp [gen, wMolV, hxl, bfwRoot]; exact temporaryReactionClosure_food S x (by rw [← moleculeWord_length]; omega)
      let src (s : ↥(actualBinaryWords N)) : Molecule N :=
        sourceWordMolecule s.1 (List.length_pos_iff.mpr ((mem_actualBinaryWords s.1 N).mp s.2).1) ((mem_actualBinaryWords s.1 N).mp s.2).2
      have hp : pool.card ≤ cl.card := Finset.card_le_card_of_injOn src (fun s hs => by
        have hprop : ∀ {u v : BoundedFoodWord L N}, wReach (wEff hL ω) u v → (gen u ↔ gen v) := fun hr => by
          induction hr with
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
          | rel _ _ h =>
            obtain ⟨e, he, rfl, rfl⟩ := h; obtain ⟨heE, j, hopen⟩ := Finset.mem_filter.mp he
            let dropS (s : List Bool) (side : Bool) (m : ℕ) := if side then s.take (s.length - m) else s.drop m
            have hstep (r : WShortKey L N w) (hr' : r ∈ wDetourKeys (e, j)) (hrn : r.1.1 ≠ bfwRoot L N) :
                gen r.1.1 ↔ gen (wMolV L N (dropS r.1.1.1 r.1.2 (r.2.1 + 1))) := by
              obtain ⟨a', ha'⟩ : ∃ a', wShortReaction hL r = some a' := by unfold wShortReaction; rw [dite_eq_right hrn]; exact ⟨_, rfl⟩
              have haS : a' ∈ S := mem_uf (hopen a' (Finset.mem_biUnion.mpr ⟨r, hr', Option.mem_toFinset.mpr ha'⟩))
              obtain ⟨_, hprod, hleft⟩ := wShortReaction_spec hL ha'
              have hrl := bfw_nonroot_len r.1.1 hrn; have hj := r.2.2
              have hmv : wMolV L N (moleculeWord (reactionProduct a')) = r.1.1 := by
                rw [hprod]; exact Subtype.ext (by simp [wMolV, hrl, bfw_len_le r.1.1])
              conv_lhs => rw [← hmv, hgen_iff]
              cases hs' : r.1.2
              · rw [← show moleculeWord (reactionRight a') = dropS r.1.1.1 false (r.2.1 + 1) by rw [moleculeWord_reactionRight, hprod, hleft]; simp [hs', dropS], hgen_iff]
                exact ⟨fun h => (temporaryReactionClosure_cleavage S a' haS h).2,
                  fun h => temporaryReactionClosure_ligation S a' haS (temporaryReactionClosure_food S _ (by rw [molLength_reactionLeft, hleft]; simp [hs']; omega)) h⟩
              · rw [← show moleculeWord (reactionLeft a') = dropS r.1.1.1 true (r.2.1 + 1) by rw [moleculeWord_reactionLeft, hprod, hleft]; simp [hs', dropS], hgen_iff]
                exact ⟨fun h => (temporaryReactionClosure_cleavage S a' haS h).1,
                  fun h => temporaryReactionClosure_ligation S a' haS h (temporaryReactionClosure_food S _ (by
                    have := reaction_length_add a'; simp [← molLength_reactionProduct, ← moleculeWord_length, hprod, hleft, hs'] at this; rw [molLength_reactionRight]; omega))⟩
            have h1 := hstep (e, j) (by simp [wDetourKeys]) (Finset.mem_filter.mp heE).2
            by_cases hlen1 : e.1.1.length ≤ L + 1
            · have hnot : ¬ (L < (dropS e.1.1 e.2 (j.1 + 1)).length ∧ (dropS e.1.1 e.2 (j.1 + 1)).length ≤ N) := by
                cases e.2 <;> simp [dropS] <;> omega
              rwa [show wMolV L N (dropS e.1.1 e.2 (j.1 + 1)) = wParent e from Subtype.ext (by simp [wMolV, hnot, wParent, hlen1, bfwRoot])] at h1
            · have hpval : (wParent e).1 = dropS e.1.1 e.2 1 := by
                cases hb : e.2 <;> simp [hb, wParent, hlen1, dropS, List.dropLast_eq_take, List.drop_one]
              have hpr : wParent e ≠ bfwRoot L N := fun h => by
                have := congrArg (·.1.length) h; rw [hpval] at this; cases hb : e.2 <;> simp [hb, dropS, bfwRoot] at this <;> omega
              by_cases hj0 : j.1 = 0
              · have hdrop1 : wMolV L N (dropS e.1.1 e.2 1) = wParent e :=
                  Subtype.ext (by simp [wMolV, ← hpval, bfw_nonroot_len _ hpr, bfw_len_le])
                rwa [hj0, zero_add, hdrop1] at h1
              · let r : WShortKey L N w := ((wParent e, e.2), ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩)
                have h2 := hstep r (by simp [wDetourKeys, wDetourLower, hj0, hpr, r]) hpr
                have hcomp : dropS (wParent e).1 e.2 (j.1 - 1 + 1) = dropS e.1.1 e.2 (j.1 + 1) := by
                  rw [show j.1 - 1 + 1 = j.1 by omega, hpval]; cases e.2 <;> [simp [dropS]; (simp [dropS, List.take_take]; omega)]
                dsimp only [r] at h2; rw [hcomp] at h2; exact h1.trans h2.symm
        exact (hgen_iff (src s)).mp <| by simpa [src] using (hprop (Finset.mem_filter.mp hs).2).mp (fun h => by simp [bfwRoot] at h))
        (fun _ _ _ _ h => Subtype.ext (by simpa [src] using congrArg moleculeWord h))
      change cl.card + d ≤ _ at hω; change d ≤ _; omega)
  have hmark : μ {ω | d ≤ (bad ω).card} ≤ (Fintype.card ↥(actualBinaryWords N) : ENNReal) * B / d := by
    have hm : μ {ω | d ≤ (bad ω).card} ≤ (∫⁻ ω, ((bad ω).card : ENNReal) ∂μ) / d := by
      simpa only [Nat.cast_le] using meas_ge_le_lintegral_div (μ := μ)
        (f := fun ω => ((bad ω).card : ENNReal)) (measurable_of_finite _).aemeasurable (ε := (d : ENNReal))
        (by exact_mod_cast hd.ne') (by simp)
    refine hm.trans (ENNReal.div_le_div_right ?_ _)
    have he (ω : Reaction N → Prop) : ((bad ω).card : ENNReal) = ∑ s : ↥(actualBinaryWords N), Set.indicator {ω' | s ∈ bad ω'} (fun _ => (1 : ENNReal)) ω := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [he]; rw [lintegral_finsetSum Finset.univ fun _ _ => measurable_of_finite _]
    calc _ = ∑ s : ↥(actualBinaryWords N), μ {ω' | s ∈ bad ω'} :=
          Finset.sum_congr rfl fun _ _ => lintegral_indicator_one (Set.toFinite _).measurableSet
      _ ≤ ∑ _s : ↥(actualBinaryWords N), B := Finset.sum_le_sum fun s _ => by simpa [bad] using wBadP_meas hL hk s.val a
      _ = _ := by simp
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (wBadP_meas hL hk [false] a) hmark))

end HordijkSteelThreshold
