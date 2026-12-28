module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterMap

/-!
# WP-I, part 8: preorder intervals of a tree in breadth-first order

A rooted tree on the nodes `[0, n)` given as a breadth-first search leaves it (`BTree`): the
queue `q` (a bijection of `[0, n)`, the root `q 0` first) and the parent `par h` of every other
node, which comes earlier in the queue.

* `BTree.Anc g h`: `g` is on the path from `h` to the root; `sub g` (the descendants),
  `sub_eq` (`sub g = {g} ⊔ ⋃ sub c` over the children), hence `card_sub` (the size recursion).
* **Sizes** (`SizeInv`): processing the queue backwards and adding the size of every node to its
  parent computes `|sub g|`.
* **Preorder** (`PreInv`): processing the queue forwards, every node takes the next free slot of
  its parent and advances it by its size.  At the end (`PreInv.final`) the preorder `pre` is
  injective and the descendants of `g` are exactly the nodes whose preorder lies in
  `[pre g, pre g + |sub g|)` (`PreInv.anc_iff`).
-/

namespace Chazelle.Core.Cluster

@[expose] public section

variable {h i g a b c c' x p : ℕ} {sz : ℕ → ℕ}

/-- A tree in breadth-first order on the nodes `[0, n)`. -/
structure BTree where
  /-- number of nodes -/
  n : ℕ
  /-- the queue -/
  q : ℕ → ℕ
  /-- the parent of a non-root node -/
  par : ℕ → ℕ

namespace BTree

variable (R : BTree)

/-- Well-formedness: the queue is a bijection of `[0, n)` and parents come earlier. -/
structure OK : Prop where
  n_pos : 0 < R.n
  q_lt : ∀ i, i < R.n → R.q i < R.n
  q_inj : ∀ i, i < R.n → ∀ j, j < R.n → R.q i = R.q j → i = j
  par_lt : ∀ i, 0 < i → i < R.n → ∃ j, j < i ∧ R.q j = R.par (R.q i)

/-- The root. -/
def root : ℕ := R.q 0

/-- The parent, the root being its own parent. -/
def up (h : ℕ) : ℕ := if h = R.root then h else R.par h

/-- `g` is an ancestor of `h` (reflexive). -/
def Anc (g h : ℕ) : Prop := ∃ m, R.up^[m] h = g

/-- The descendants of `g`. -/
noncomputable def sub (g : ℕ) : Finset ℕ :=
  haveI := Classical.decPred (fun h => R.Anc g h)
  (Finset.range R.n).filter (fun h => R.Anc g h)

/-- The children of `g`. -/
noncomputable def ch (g : ℕ) : Finset ℕ :=
  (Finset.range R.n).filter fun h => h ≠ R.root ∧ R.par h = g

variable {R}

section
variable (hR : R.OK)
include hR

theorem OK.surj (hh : h < R.n) : ∃ i, i < R.n ∧ R.q i = h := by
  classical
  have hsub : (Finset.range R.n).image R.q ⊆ Finset.range R.n := by
    grind [q_lt]
  have hcard : ((Finset.range R.n).image R.q).card = R.n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    grind [q_inj]
  have heq := auto Finset.eq_of_subset_of_card_le
  grind

open Classical in
/-- The position of a node in the queue. -/
noncomputable def pos (h : ℕ) : ℕ := if hh : ∃ i, i < R.n ∧ R.q i = h then Nat.find hh else 0

theorem OK.pos_spec (hh : h < R.n) : R.pos h < R.n ∧ R.q (R.pos h) = h := by
  classical
  have hex := hR.surj hh
  grind [pos]

theorem OK.pos_q (hi : i < R.n) : R.pos (R.q i) = i := by
  have := hR.pos_spec (hR.q_lt i hi)
  grind [q_inj]

theorem OK.root_lt : R.root < R.n := hR.q_lt 0 hR.n_pos

theorem OK.pos_root : R.pos R.root = 0 := hR.pos_q hR.n_pos

/-- The parent of a non-root node is a node earlier in the queue. -/
theorem OK.par_spec (hh : h < R.n) (hr : h ≠ R.root) :
    R.par h < R.n ∧ R.pos (R.par h) < R.pos h := by
  obtain ⟨hp, hq⟩ := hR.pos_spec hh
  obtain ⟨j, hj, hqj⟩ := hR.par_lt (R.pos h) (by grind [root]) hp
  rw [hq] at hqj
  rwd [← hqj, hR.pos_q]
  exact ⟨auto hR.q_lt j, hj⟩

theorem OK.up_lt (hh : h < R.n) : R.up h < R.n := by
  unfold up
  split_ifs with hr
  · omega
  · exact (hR.par_spec hh hr).1

theorem OK.iterate_up_lt (m : ℕ) (hh : h < R.n) : R.up^[m] h < R.n := by
  induction m generalizing h with
  | zero => exact hh
  | succ m ih => rw [Function.iterate_succ_apply]; grind [up_lt]

/-- Ancestors come no later in the queue. -/
theorem OK.pos_le_of_anc (hh : h < R.n) (hgh : R.Anc g h) :
    R.pos g ≤ R.pos h := by
  obtain ⟨m, rfl⟩ := hgh
  induction m generalizing h with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    grind [par_spec, up]

end

theorem anc_refl (g : ℕ) : R.Anc g g := ⟨0, rfl⟩

theorem anc_up (h : ℕ) : R.Anc (R.up h) h := ⟨1, rfl⟩

theorem Anc.trans (h1 : R.Anc a b) (h2 : R.Anc b c) : R.Anc a c := by
  obtain ⟨m1, rfl⟩ := h1
  obtain ⟨m2, rfl⟩ := h2
  exact ⟨m1 + m2, by rw [Function.iterate_add_apply]⟩

section
variable (hR : R.OK) (hh : h < R.n)
include hR hh

/-- Anti-symmetry of ancestry. -/
theorem OK.anc_antisymm (hg : g < R.n) (h1 : R.Anc g h)
    (h2 : R.Anc h g) : g = h := by
  have := hR.pos_le_of_anc hh h1
  have := hR.pos_le_of_anc hg h2
  have e1 := (hR.pos_spec hg).2
  grind [pos, pos_spec]

/-- The root is an ancestor of every node. -/
theorem OK.anc_root : R.Anc R.root h := by
  induction hp : R.pos h using Nat.strong_induction_on generalizing h with
  | _ p ih =>
    by_cases hr : h = R.root
    · grind [anc_refl]
    · obtain ⟨hpn, hpp⟩ := hR.par_spec hh hr
      have := auto ih (R.pos (R.par h)) _ hpn rfl
      refine this.trans ?_
      have : R.up h = R.par h := by grind [up]
      grind [anc_up]

end

/-- Stepping up from a proper descendant. -/
theorem anc_iff_up (hgh : g ≠ h) : R.Anc g h ↔ R.Anc g (R.up h) := by
  constructor
  · rintro ⟨m, hm⟩
    rcases m with _ | m
    · exact absurd hm.symm hgh
    · exact ⟨m, by rw [Function.iterate_succ_apply] at hm; omega⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by rw [Function.iterate_succ_apply]; omega⟩

section
variable (hR : R.OK)
include hR

/-- **The descendants of `g`**: `g` and the descendants of its children, disjointly. -/
theorem OK.sub_eq (hg : g < R.n) :
    R.sub g = insert g ((R.ch g).biUnion R.sub) := by
  classical
  ext h
  simp only [sub, ch, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hh, hgh⟩
    by_cases heq : h = g
    · omega
    · right
      -- the child of `g` on the path from `h`
      obtain ⟨m, hm⟩ := hgh
      have key : ∀ m h, h < R.n → R.up^[m] h = g → h ≠ g →
          ∃ c, (c < R.n ∧ c ≠ R.root ∧ R.par c = g) ∧ h < R.n ∧ R.Anc c h := by
        intro m
        induction m with
        | zero => intro h _ hm hne; exact absurd hm hne
        | succ m ih =>
          intro h hh hm hne
          rw [Function.iterate_succ_apply] at hm
          grind [anc_refl, up, up_lt, anc_up, Anc.trans]
      grind
  · rintro (rfl | ⟨c, ⟨hc⟩, hh, hch⟩)
    · grind [anc_refl]
    · refine ⟨hh, Anc.trans ?_ hch⟩
      have : R.up c = g := by grind [up]
      grind [anc_up]

/-- Descendants of distinct children are disjoint. -/
theorem OK.sub_disjoint (hc : c ∈ R.ch g) (hc' : c' ∈ R.ch g)
    (hne : c ≠ c') : Disjoint (R.sub c) (R.sub c') := by
  classical
  rw [Finset.disjoint_left]
  intro h h1 h2
  simp only [sub, ch, Finset.mem_filter, Finset.mem_range] at h1 h2 hc hc'
  -- both `c` and `c'` are ancestors of `h`, so one is an ancestor of the other
  have key : ∀ m m' h, R.up^[m] h = c → R.up^[m'] h = c' → R.Anc c c' ∨ R.Anc c' c := by
    intro m m' h hm hm'
    rcases le_total m m' with hle | hle
    · right; refine ⟨m' - m, ?_⟩
      rw [← hm', ← hm, ← Function.iterate_add_apply]; grind
    · left; refine ⟨m - m', ?_⟩
      rw [← hm', ← hm, ← Function.iterate_add_apply]; grind
  obtain ⟨m⟩ := h1.2
  obtain ⟨m'⟩ := h2.2
  -- a child of `g` that is an ancestor of another child of `g` is that child
  have hup : ∀ x, x < R.n → x ≠ R.root → R.par x = g → R.up x = g := fun x _ hxr hpx => by
    grind [up]
  grind [par_spec, anc_antisymm, anc_iff_up, anc_up]

/-- A child comes after its parent in the queue. -/
theorem OK.pos_ch (hc : c ∈ R.ch g) : R.pos g < R.pos c := by
  simp only [ch, Finset.mem_filter, Finset.mem_range] at hc
  have := hR.par_spec hc.1 hc.2.1
  grind

/-- A node is not a descendant of its own children. -/
theorem OK.notMem_sub_ch (hc : c ∈ R.ch g) : g ∉ R.sub c := by
  intro hg
  simp only [sub, Finset.mem_filter, Finset.mem_range] at hg
  have := hR.pos_le_of_anc hg.1 hg.2
  have := hR.pos_ch hc
  omega

/-- **The size recursion**: `|sub g| = 1 + Σ_{c child of g} |sub c|`. -/
theorem OK.card_sub (hg : g < R.n) :
    (R.sub g).card = 1 + ∑ c ∈ R.ch g, (R.sub c).card := by
  classical
  rw [hR.sub_eq hg, Finset.card_insert_of_notMem, Finset.card_biUnion]
  · omega
  · intro c hc c' hc' hne
    exact auto hR.sub_disjoint
  grind [notMem_sub_ch]

/-- The root's subtree is everything. -/
theorem OK.card_sub_root : (R.sub R.root).card = R.n := by
  classical
  have : R.sub R.root = Finset.range R.n := by
    grind [anc_root, sub]
  grind

end

/-! ## Sizes -/

/-- **The invariant of the size loop** (queue entries from `i` on processed): the size array holds
`1 + Σ |sub c|` over the processed children. -/
def SizeInv (sz : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ g, g < R.n → sz g = 1 + ∑ c ∈ (R.ch g).filter fun c => i ≤ R.pos c, (R.sub c).card

/-- The start: all sizes `1`. -/
theorem SizeInv.init (h : ∀ g, g < R.n → sz g = 1) (hR : R.OK) :
    R.SizeInv sz R.n := by
  intro g hg
  have hempty : (R.ch g).filter (fun c => R.n ≤ R.pos c) = ∅ := by
    refine Finset.filter_false_of_mem fun c hc => ?_
    simp only [ch, Finset.mem_filter, Finset.mem_range] at hc
    have := (hR.pos_spec hc.1).1
    omega
  grind

section
variable (hR : R.OK) (hS : R.SizeInv sz (i + 1))
include hR hS

/-- At an entry, the size array holds the true size. -/
theorem SizeInv.eq_card
    (hi : i < R.n) : sz (R.q i) = (R.sub (R.q i)).card := by
  rw [hS _ (hR.q_lt i hi), hR.card_sub (hR.q_lt i hi)]
  congr 1
  refine Finset.sum_congr (Finset.filter_true_of_mem fun c hc => ?_) (by omega)
  have := hR.pos_ch hc
  grind [OK.pos_q]

/-- **One step of the size loop**: at the entry `i ≥ 1`, add its size to its parent. -/
theorem SizeInv.step
    (hi0 : 0 < i) (hi : i < R.n) :
    R.SizeInv (Function.update sz (R.par (R.q i)) (sz (R.par (R.q i)) + sz (R.q i))) i := by
  classical
  have hq := hR.q_lt i hi
  have hpos := hR.pos_q hi
  intro g hg
  have hch : ∀ c, c ∈ (R.ch g).filter (fun c => i ≤ R.pos c) ↔
      c ∈ (R.ch g).filter (fun c => i + 1 ≤ R.pos c) ∨ (c = R.q i ∧ R.par (R.q i) = g) := by
    grind [ch, OK.pos_spec, root, OK.q_inj, OK.n_pos]
  by_cases hpg : R.par (R.q i) = g
  · subst hpg
    rw [Function.update_self, hS _ hg, hS.eq_card hR hi]
    have hset : (R.ch (R.par (R.q i))).filter (fun c => i ≤ R.pos c) =
        insert (R.q i) ((R.ch (R.par (R.q i))).filter fun c => i + 1 ≤ R.pos c) := by
      grind
    grind
  · rw [Function.update_of_ne (Ne.symm hpg), hS _ hg]
    congr 1
    refine Finset.sum_congr ?_ (by omega)
    grind

end

/-- At the end of the size loop, the sizes are the true sizes. -/
theorem SizeInv.final (hR : R.OK) (hS : R.SizeInv sz 1) (hg : g < R.n) :
    sz g = (R.sub g).card := by
  rw [hS g hg, hR.card_sub hg]
  congr 1
  refine Finset.sum_congr (Finset.filter_true_of_mem fun c hc => ?_) (by omega)
  have := hR.pos_ch hc
  omega

theorem mem_ch : x ∈ R.ch g ↔ x < R.n ∧ x ≠ R.root ∧ R.par x = g := by
  simp [ch]

/-- A subtree has at most `n` nodes. -/
theorem card_sub_le (g : ℕ) : (R.sub g).card ≤ R.n := by
  grind [sub]

/-- During the size loop, sizes are at most the true sizes. -/
theorem SizeInv.le (hR : R.OK) (hS : R.SizeInv sz i)
    (hg : g < R.n) : sz g ≤ (R.sub g).card := by
  rw [hS g hg, hR.card_sub hg]
  have := Finset.sum_le_sum_of_subset (f := fun c => (R.sub c).card)
    (Finset.filter_subset (fun c => i ≤ R.pos c) (R.ch g))
  omega

/-! ## Preorder -/

/-- **The invariant of the preorder loop** (queue entries before `i` processed): the next free
slot of a processed node follows its processed children; a processed non-root node has its
interval `[pre c, pre c + |sub c|)` inside the used part of its parent's; processed siblings have
disjoint intervals. -/
structure PreInv (pre slot : ℕ → ℕ) (i : ℕ) : Prop where
  i_pos : 0 < i
  i_le : i ≤ R.n
  root : pre R.root = 0
  slotEq : ∀ j, j < i → slot (R.q j) =
    pre (R.q j) + 1 + ∑ c ∈ (R.ch (R.q j)).filter fun c => R.pos c < i, (R.sub c).card
  nest : ∀ j, 0 < j → j < i →
    pre (R.par (R.q j)) + 1 ≤ pre (R.q j) ∧
      pre (R.q j) + (R.sub (R.q j)).card ≤ slot (R.par (R.q j))
  disj : ∀ j j', 0 < j → j < i → 0 < j' → j' < i → j ≠ j' → R.par (R.q j) = R.par (R.q j') →
    pre (R.q j) + (R.sub (R.q j)).card ≤ pre (R.q j') ∨
      pre (R.q j') + (R.sub (R.q j')).card ≤ pre (R.q j)
  bound : ∀ j, j < i → pre (R.q j) + (R.sub (R.q j)).card ≤ R.n

/-- The start: the root takes preorder `0` and next slot `1`. -/
theorem PreInv.init (hR : R.OK) {pre slot : ℕ → ℕ} (hp : pre R.root = 0) (hs : slot R.root = 1) :
    R.PreInv pre slot 1 := by
  classical
  refine ⟨by omega, hR.n_pos, hp, fun j hj => ?_, by omega,
    by omega, fun j hj => ?_⟩
  swap
  · grind [BTree.root, sub]
  have_hj0_2
  have hempty : (R.ch (R.q 0)).filter (fun c => R.pos c < 1) = ∅ := by
    refine Finset.filter_false_of_mem fun c hc => ?_
    have := hR.pos_ch hc
    omega
  grind [BTree.root]

/-- **One step of the preorder loop**: the entry `i ≥ 1` takes the next free slot of its parent,
which advances by its size; its own next free slot follows it. -/
theorem PreInv.step (hR : R.OK) {pre slot : ℕ → ℕ} (hP : R.PreInv pre slot i)
    (hi : i < R.n) :
    R.PreInv (Function.update pre (R.q i) (slot (R.par (R.q i))))
      (Function.update (Function.update slot (R.par (R.q i))
        (slot (R.par (R.q i)) + (R.sub (R.q i)).card)) (R.q i) (slot (R.par (R.q i)) + 1))
      (i + 1) := by
  classical
  set c := R.q i with hc_def
  set p := R.par c with hp_def
  have hcn : c < R.n := hR.q_lt i hi
  have hcr : c ≠ R.root := by
    intro h; have := hR.q_inj i hi 0 hR.n_pos h; have := hP.i_pos; omega
  have hposc : R.pos c = i := hR.pos_q hi
  obtain ⟨hpn, hpp⟩ := hR.par_spec hcn hcr
  rw [hposc, ← hp_def] at hpp
  rw [← hp_def] at hpn
  have hpq := (hR.pos_spec hpn).2
  have hpc : p ≠ c := by grind
  -- facts about processed entries
  have hne : ∀ j, j < i → R.q j ≠ c := by
    intro j hj h; have := auto hR.q_inj j _ i; omega
  have pre_old : ∀ j, j < i → Function.update pre c (slot p) (R.q j) = pre (R.q j) :=
    by grind
  have hchild_pos : ∀ x, x ∈ R.ch c → i < R.pos x := by
    intro x hx; have := hR.pos_ch hx; omega
  -- the slot of the parent covers the processed children
  have hslot_p := hP.slotEq (R.pos p) hpp
  refine ⟨by omega, by omega, ?_, fun j hj => ?_, fun j hj0 hj => ?_,
    fun j j' hj0 hj hj0' hj' hjj' hpar => ?_, fun j hj => ?_⟩
  rotate_right
  · -- the bound
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hji
    · rw [pre_old j hj]; exact hP.bound j hj
    · rw [hji, Function.update_self]
      have hb := hP.bound (R.pos p) hpp
      have hcp : c ∈ R.ch p := auto mem_ch.mpr
      have hsum := Finset.sum_le_sum_of_subset (f := fun x => (R.sub x).card) (show insert c ((R.ch p).filter fun x => R.pos x < i) ⊆ R.ch p by
          grind)
      grind [OK.card_sub]
  · grind [root]
  · -- slots
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hji
    · rw [pre_old j hj, Function.update_of_ne (hne j hj)]
      by_cases hjp : R.q j = p
      · have hset : (R.ch (R.q j)).filter (fun x => R.pos x < i + 1) =
            insert c ((R.ch (R.q j)).filter fun x => R.pos x < i) := by
          grind [ch, OK.pos_spec]
        grind
      · have hset : (R.ch (R.q j)).filter (fun x => R.pos x < i + 1) =
            (R.ch (R.q j)).filter (fun x => R.pos x < i) := by
          grind [ch, OK.pos_spec]
        grind [slotEq]
    · -- the new entry
      rw [hji, Function.update_self, Function.update_self]
      have hempty : (R.ch c).filter (fun x => R.pos x < i + 1) = ∅ :=
        (by grind)
      grind
  · -- nesting
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hji
    · obtain ⟨n1⟩ := hP.nest j hj0 hj
      grind [OK.pos_q, OK.q_lt, BTree.root, ch]
    grind
  grind [disj, nest]

section final

variable {pre slot : ℕ → ℕ}

theorem one_le_card_sub (hg : g < R.n) : 1 ≤ (R.sub g).card := by
  classical
  refine Finset.card_pos.mpr ⟨g, ?_⟩
  grind [anc_refl, sub]

section
variable (hR : R.OK)
include hR

/-- At the end, every next free slot is at the end of the interval. -/
theorem PreInv.slot_final (hP : R.PreInv pre slot R.n) (hg : g < R.n) :
    slot g = pre g + (R.sub g).card := by
  obtain ⟨hpn, hpq⟩ := hR.pos_spec hg
  have := hP.slotEq (R.pos g) hpn
  rw [hpq] at this
  rw [this, hR.card_sub hg]
  have : (R.ch g).filter (fun c => R.pos c < R.n) = R.ch g :=
    Finset.filter_true_of_mem fun c hc => (hR.pos_spec (mem_ch.mp hc).1).1
  grind

/-- At the end, the interval of a non-root node is inside its parent's, after the parent. -/
theorem PreInv.nest_final (hP : R.PreInv pre slot R.n) (hc : c < R.n)
    (hcr : c ≠ R.root) :
    pre (R.par c) + 1 ≤ pre c ∧ pre c + (R.sub c).card ≤ pre (R.par c) + (R.sub (R.par c)).card := by
  grind [OK.par_spec, pos, slot_final, BTree.root, nest]

/-- Ancestors have enclosing intervals. -/
theorem PreInv.anc_le (hP : R.PreInv pre slot R.n) (hh : h < R.n)
    (hgh : R.Anc g h) :
    pre g ≤ pre h ∧ pre h + (R.sub h).card ≤ pre g + (R.sub g).card := by
  obtain ⟨m, rfl⟩ := hgh
  induction m generalizing h with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨i1, i2⟩ := ih (hR.up_lt hh)
    by_cases hr : h = R.root
    · grind [up]
    · rw [show R.up h = R.par h by grind [up]] at i1 i2 ⊢
      grind [nest_final, sub]

/-- A proper ancestor comes strictly earlier in preorder. -/
theorem PreInv.anc_lt (hP : R.PreInv pre slot R.n) (hh : h < R.n)
    (hgh : R.Anc g h) (hne : g ≠ h) : pre g < pre h := by
  have hgn : g < R.n := by obtain ⟨m, rfl⟩ := hgh; exact hR.iterate_up_lt m hh
  have hr : h ≠ R.root := by
    grind [OK.anc_root, OK.anc_antisymm]
  have h1 := (anc_iff_up hne).mp hgh
  rw [show R.up h = R.par h by grind [up]] at h1
  have := (hP.anc_le hR (hR.par_spec hh hr).1 h1).1
  have := (hP.nest_final hR hh hr).1
  omega

/-- The child of `p` on the path to a proper descendant `g`. -/
theorem OK.exists_ch_anc (hg : g < R.n) (hpg : R.Anc p g) (hne : p ≠ g) :
    ∃ c, c ∈ R.ch p ∧ R.Anc c g := by
  classical
  have hpn : p < R.n := by obtain ⟨m, rfl⟩ := hpg; exact hR.iterate_up_lt m hg
  have hmem : g ∈ R.sub p := by
    grind [sub]
  grind [sub_eq, sub]

/-- The key step of the disjointness of unrelated nodes (the later one's parent). -/
theorem PreInv.disj_step (hP : R.PreInv pre slot R.n) (hg : g < R.n)
    (hh : h < R.n) (hgh : ¬ R.Anc g h) (hhg : ¬ R.Anc h g) (hpos : R.pos g < R.pos h)
    (ih : ∀ g' h', g' < R.n → h' < R.n → R.pos g' + R.pos h' < R.pos g + R.pos h →
      ¬ R.Anc g' h' → ¬ R.Anc h' g' →
        pre g' + (R.sub g').card ≤ pre h' ∨ pre h' + (R.sub h').card ≤ pre g') :
    pre g + (R.sub g).card ≤ pre h ∨ pre h + (R.sub h).card ≤ pre g := by
  have hr : h ≠ R.root := fun hr => hhg (hr ▸ hR.anc_root hg)
  obtain ⟨hpn⟩ := hR.par_spec hh hr
  have hph := (show R.up h = R.par h by grind [up]) ▸ anc_up h
  obtain ⟨nh1⟩ := hP.nest_final hR hh hr
  by_cases hgp : R.Anc g (R.par h)
  · grind [Anc.trans]
  by_cases hpg : R.Anc (R.par h) g
  · obtain ⟨c, hc, hcg⟩ := auto hR.exists_ch_anc hg hpg
    obtain ⟨hcn, hcr, hcp⟩ := mem_ch.mp hc
    obtain ⟨pcn, pcq⟩ := hR.pos_spec hcn
    obtain ⟨phn, phq⟩ := hR.pos_spec hh
    have hd := auto hP.disj (R.pos c) (R.pos h) (by grind [BTree.root]) pcn _ phn
      (fun e => (show c ≠ h by grind) (by rw [← pcq, ← phq, e])) (by rw [pcq, phq, hcp])
    rw [pcq, phq] at hd
    obtain ⟨a1⟩ := hP.anc_le hR hg hcg
    omega
  grind

/-- **Unrelated nodes have disjoint intervals.** -/
theorem PreInv.disj_unrel (hP : R.PreInv pre slot R.n) :
    ∀ g h, g < R.n → h < R.n → ¬ R.Anc g h → ¬ R.Anc h g →
      pre g + (R.sub g).card ≤ pre h ∨ pre h + (R.sub h).card ≤ pre g := by
  intro g h
  induction hs : R.pos g + R.pos h using Nat.strong_induction_on generalizing g h with
  | _ s ih =>
    intro hg hh hgh hhg
    have hgne : g ≠ h := fun e => hgh (e ▸ anc_refl g)
    rcases Nat.lt_or_gt_of_ne (show R.pos g ≠ R.pos h by
        intro e
        exact hgne (by rw [← (hR.pos_spec hg).2, ← (hR.pos_spec hh).2, e])) with hlt | hlt
    · grind [disj_step]
    · have := hP.disj_step hR hh hg hhg hgh hlt (by grind)
      omega

/-- **Preorder intervals**: at the end, `h` is a descendant of `g` iff `pre h` lies in
`[pre g, pre g + |sub g|)`; preorders are below `n`. -/
theorem PreInv.anc_iff (hP : R.PreInv pre slot R.n) (hg : g < R.n)
    (hh : h < R.n) : R.Anc g h ↔ pre g ≤ pre h ∧ pre h < pre g + (R.sub g).card := by
  have hσh := one_le_card_sub hh
  constructor
  · intro hgh
    have := auto hP.anc_le
    omega
  · rintro ⟨h1⟩
    by_contra hgh
    by_cases hhg : R.Anc h g
    · grind [anc_lt]
    · have := auto hP.disj_unrel hR g h
      omega

/-- Preorders are below `n`. -/
theorem PreInv.pre_lt (hP : R.PreInv pre slot R.n) (hh : h < R.n) :
    pre h < R.n := by
  have := (hP.anc_iff hR hR.root_lt hh).mp (hR.anc_root hh)
  grind [OK.card_sub_root, root]
