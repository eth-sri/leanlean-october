module

public import Chazelle.Auto
public import Chazelle.Separator.Clusters
public import Mathlib.Data.Nat.Size

/-!
# WP-I, part 18: the work stack of pieces

The recursive separation of `Separator/Clusters.lean` (`exists_split`), run with a stack of
pieces stored *in place*: a piece is a segment `p = (lo, hi)` of positions of an item array
`act`, its items are `act lo, …, act (hi - 1)`.  Splitting a piece rewrites `act` inside its
segment only, the three classes becoming consecutive sub-segments.

`SInv` (the invariant): the *live* segments (on the stack `stk`, all large; or finished, in
`fin`, all small) have pairwise disjoint position ranges and item sets, partition the vertices
outside `H` and the separator set `D`, each lies in one slab, every edge between vertices outside
`H ∪ D` lies in a live segment, and the potential `s |D| + Σ_{stack} 3k (2 |P| - s) ≤ 6 k μ`
holds (`sum_split_bound`).  A ghost counter `nsp` of splits satisfies
`nsp · s + Σ_{stack} (2 |P| - s) ≤ 2 μ` (so there are at most `2 μ / s` splits).

* `SInv.split`: the top segment is replaced by its large classes, its small nonempty classes are
  finished, after removing a separator of at most `3k` of its items (`SplitOK`);
* `SInv.final`: with an empty stack, the finished segments are clusters of at most `s`
  vertices, every edge outside `H ∪ D` stays in one cluster, and `s |D| ≤ 6 k μ`;
* `split_size_pot`: the potential `Σ |P| · size |P|` pays `|P|` for every split.
-/

namespace Chazelle.Core.Cluster

@[expose] public section

open Finset

variable {act act' e : ℕ → ℕ} {p : ℕ × ℕ} {v t t' nsp : ℕ} {sep D : Finset ℕ}

/-- The items of the segment `p`. -/
def items (act : ℕ → ℕ) (p : ℕ × ℕ) : Finset ℕ := (Finset.Ico p.1 p.2).image act

/-- The length of a segment. -/
def len (p : ℕ × ℕ) : ℕ := p.2 - p.1

theorem items_card (h : Set.InjOn act (Finset.Ico p.1 p.2)) :
    (items act p).card = len p := by
  unfold items len
  rw [Finset.card_image_of_injOn h, Nat.card_Ico]

theorem mem_items :
    v ∈ items act p ↔ ∃ i, p.1 ≤ i ∧ i < p.2 ∧ act i = v := by
  grind [items]

/-- Items only depend on the array inside the segment. -/
theorem items_congr
    (h : ∀ i, p.1 ≤ i → i < p.2 → act' i = act i) : items act' p = items act p := by
  grind [items]

section stack

variable (μ k s : ℕ) (H : Finset ℕ) (slab : ℕ → ℕ) (Adj : ℕ → ℕ → Prop)

/-- A live segment: on the stack or finished. -/
def Lv (stk : List (ℕ × ℕ)) (fin : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop := p ∈ stk ∨ p ∈ fin

/-- Disjoint position ranges (empty ranges are disjoint from everything). -/
def RDisj (p q : ℕ × ℕ) : Prop := p.2 ≤ q.1 ∨ q.2 ≤ p.1 ∨ p.2 ≤ p.1 ∨ q.2 ≤ q.1

/-- **The invariant of the work stack.** -/
structure SInv (act : ℕ → ℕ) (stk : List (ℕ × ℕ)) (fin : Finset (ℕ × ℕ)) (D : Finset ℕ)
    (nsp : ℕ) : Prop where
  wf : ∀ p, Lv stk fin p → p.1 ≤ p.2
  inj : ∀ p, Lv stk fin p → Set.InjOn act (Finset.Ico p.1 p.2)
  lt : ∀ p, Lv stk fin p → ∀ v ∈ items act p, v < μ
  nodup : stk.Nodup
  sf : ∀ p ∈ stk, p ∉ fin
  rdisj : ∀ p q, Lv stk fin p → Lv stk fin q → p ≠ q → RDisj p q
  disj : ∀ p q, Lv stk fin p → Lv stk fin q → p ≠ q → Disjoint (items act p) (items act q)
  big : ∀ p ∈ stk, s < len p
  small : ∀ p ∈ fin, len p ≤ s
  cover : ∀ v, v < μ → v ∉ H → v ∉ D → ∃ p, Lv stk fin p ∧ v ∈ items act p
  off : ∀ p, Lv stk fin p → ∀ v ∈ items act p, v ∉ D ∧ v ∉ H
  inslab : ∀ p, Lv stk fin p → ∀ v ∈ items act p, ∀ w ∈ items act p, slab v = slab w
  edge : ∀ x y, Adj x y → x ∉ H → x ∉ D → y ∉ H → y ∉ D →
    ∃ p, Lv stk fin p ∧ x ∈ items act p ∧ y ∈ items act p
  hD : Disjoint D H
  pot : s * D.card + ∑ p ∈ stk.toFinset, 3 * k * (2 * len p - s) ≤ 6 * k * μ
  pot2 : nsp * s + ∑ p ∈ stk.toFinset, (2 * len p - s) ≤ 2 * μ

variable {μ k s H slab Adj}

/-- **A valid split** of the segment `p = (lo, hi)` in place: the array changes only inside
`[lo, hi)`; the classes are the consecutive segments `(e t, e (t + 1))`, `t < 3`, inside
`[lo, hi)`, the new array is injective on their union, they hold exactly the items of `p` off
the separator `sep ⊆ items p`, at most half of them each, and no edge joins two classes;
`|sep| ≤ 3k`. -/
structure SplitOK (act act' : ℕ → ℕ) (p : ℕ × ℕ) (e : ℕ → ℕ) (sep : Finset ℕ) : Prop where
  out : ∀ i, (i < p.1 ∨ p.2 ≤ i) → i < μ → act' i = act i
  e0 : p.1 ≤ e 0
  mono : ∀ t, t < 3 → e t ≤ e (t + 1)
  e3 : e 3 ≤ p.2
  inj : Set.InjOn act' (Finset.Ico (e 0) (e 3))
  sub : sep ⊆ items act p
  parts : ∀ v, v ∈ items act p → v ∉ sep → ∃ t, t < 3 ∧ v ∈ items act' (e t, e (t + 1))
  inparts : ∀ t, t < 3 → ∀ v ∈ items act' (e t, e (t + 1)), v ∈ items act p ∧ v ∉ sep
  half : ∀ t, t < 3 → 2 * len (e t, e (t + 1)) ≤ len p
  noedge : ∀ x y, Adj x y → ∀ t t', t < 3 → t' < 3 → x ∈ items act' (e t, e (t + 1)) →
    y ∈ items act' (e t', e (t' + 1)) → t = t'
  card : sep.card ≤ 3 * k

/-- The class `t` of a split. -/
def scls (e : ℕ → ℕ) (t : ℕ) : ℕ × ℕ := (e t, e (t + 1))

theorem SplitOK.e_mono
    (hS : SplitOK (μ := μ) (k := k) (Adj := Adj) act act' p e sep) (htt : t ≤ t')
    (ht' : t' ≤ 3) : e t ≤ e t' := by
  induction t' with
  | zero => grind
  | succ n ih =>
    grind [mono]

theorem SplitOK.scls_in
    (hS : SplitOK (μ := μ) (k := k) (Adj := Adj) act act' p e sep) (ht : t < 3) :
    p.1 ≤ e t ∧ e t ≤ e (t + 1) ∧ e (t + 1) ≤ p.2 := by
  refine ⟨le_trans hS.e0 (auto hS.e_mono (Nat.zero_le _)), hS.mono t ht,
    le_trans (auto hS.e_mono) hS.e3⟩

theorem SplitOK.scls_inj
    (hS : SplitOK (μ := μ) (k := k) (Adj := Adj) act act' p e sep) (ht : t < 3) :
    Set.InjOn act' (Finset.Ico (e t) (e (t + 1))) := by
  have a := auto hS.e_mono (Nat.zero_le t)
  have b := hS.e_mono (show t + 1 ≤ 3 by omega) le_rfl
  intro x hx y hy hxy
  exact auto hS.inj _
    _ hxy

/-- Distinct classes are disjoint. -/
theorem SplitOK.scls_disj
    (hS : SplitOK (μ := μ) (k := k) (Adj := Adj) act act' p e sep) (ht : t < 3) (ht' : t' < 3)
    (hne : t ≠ t') : Disjoint (items act' (scls e t)) (items act' (scls e t')) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨i, a, b, c⟩ := mem_items.mp hv
  obtain ⟨i', a', b', c'⟩ := mem_items.mp hv'
  simp only [scls] at a b a' b'
  have h0 := auto hS.e_mono (Nat.zero_le t)
  have h0' := auto hS.e_mono (Nat.zero_le t')
  have h3 := hS.e_mono (show t + 1 ≤ 3 by omega) le_rfl
  have h3' := hS.e_mono (show t' + 1 ≤ 3 by omega) le_rfl
  have := auto hS.inj _
    _ (c.trans c'.symm)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  all_goals grind [e_mono]

set_option hygiene false

local macro "have_hcard" : tactic => `(tactic| (
    have hcard : ∀ t, t < 3 → (items act' (scls e t)).card = len (scls e t) :=
      fun t ht => items_card (hS.scls_inj ht)
    rw [← Finset.sum_congr rfl fun t ht => hcard t (Finset.mem_range.mp ht),
      ← Finset.card_biUnion fun t ht t' ht' htt' => hS.scls_disj (Finset.mem_range.mp ht)
        (Finset.mem_range.mp ht') htt', ← items_card (hI.inj p hLp)]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp hv))

local macro "rcases_hlive" : tactic => `(tactic| (
    rcases hlive q hq with ⟨h1, h2⟩ | ⟨t, ht, rfl, _⟩))

/-- **Split the top segment.**  The large classes are pushed (`news`), the small nonempty ones
finished. -/
theorem SInv.split {rest news : List (ℕ × ℕ)}
    {fin : Finset (ℕ × ℕ)}
    (hI : SInv μ k s H slab Adj act (p :: rest) fin D nsp)
    (hS : SplitOK (μ := μ) (k := k) (Adj := Adj) act act' p e sep)
    (hnews : ∀ q, q ∈ news ↔ ∃ t, t < 3 ∧ q = scls e t ∧ s < len q) (hnd : news.Nodup)
    (hrng : ∀ q, Lv (p :: rest) fin q → q.2 ≤ μ) :
    SInv μ k s H slab Adj act' (news ++ rest)
      (fin ∪ ((Finset.range 3).image (scls e)).filter fun q => 0 < len q ∧ len q ≤ s)
      (D ∪ sep) (nsp + 1) := by
  classical
  set fin' := fin ∪ ((Finset.range 3).image (scls e)).filter fun q => 0 < len q ∧ len q ≤ s
  have hLp : Lv (p :: rest) fin p := Or.inl (List.mem_cons_self)
  have hbig := hI.big p List.mem_cons_self
  have hpwf := hI.wf p hLp
  have hoffp := hI.off p hLp
  -- the old live segments other than `p` are untouched
  have hold : ∀ q, Lv (p :: rest) fin q → q ≠ p → items act' q = items act q := by
    intro q hq hqp
    refine items_congr fun i a b => hS.out i ?_ (by grind)
    rcases auto hI.rdisj q p with h | h | h | h
    all_goals omega
  -- classification of the new live segments
  have hlive : ∀ q, Lv (news ++ rest) fin' q →
      (Lv (p :: rest) fin q ∧ q ≠ p) ∨ (∃ t, t < 3 ∧ q = scls e t ∧ 0 < len q) := by
    intro q hq
    rcases hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · grind
      · refine Or.inl ⟨Or.inl (List.mem_cons_of_mem _ hq), fun h => ?_⟩
        subst h
        exact (List.nodup_cons.mp hI.nodup).1 hq
    grind [sf, Lv]
  have hcls_live : ∀ t, t < 3 → 0 < len (scls e t) → Lv (news ++ rest) fin' (scls e t) := by
    grind [Lv]
  have hold_live : ∀ q, Lv (p :: rest) fin q → q ≠ p → Lv (news ++ rest) fin' q := by
    grind [Lv]
  have hclsp : ∀ t, t < 3 → scls e t ≠ p ∧ len (scls e t) < len p := by
    grind [scls, SplitOK.half]
  have hnew_items : ∀ t, t < 3 → ∀ v ∈ items act' (scls e t), v ∈ items act p ∧ v ∉ sep :=
    hS.inparts
  have hsep_off : ∀ v ∈ sep, v ∉ D ∧ v ∉ H := fun v hv => hoffp v (hS.sub hv)
  -- range disjointness of a class and an old segment
  have hrd_cls_old : ∀ t, t < 3 → ∀ q, Lv (p :: rest) fin q → q ≠ p → RDisj (scls e t) q := by
    intro t ht q hq hqp
    obtain ⟨a⟩ := hS.scls_in ht
    rcases auto hI.rdisj q p with h | h | h | h
    all_goals grind [scls, RDisj]
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq v hv => ?_, ?_, fun q hq hqf => ?_,
    fun q q' hq hq' hne => ?_, fun q q' hq hq' hne => ?_, fun q hq => ?_, fun q hq => ?_,
    fun v hv h1 h2 => ?_, fun q hq v hv => ?_, fun q hq v hv w hw => ?_,
    fun x y hxy a b c d => ?_, ?_, ?_, ?_⟩
  · -- well formed
    grind [len, wf]
  · -- injective
    rcases_hlive
    · intro i hi j hj hij
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      have ho : ∀ i, q.1 ≤ i → i < q.2 → act' i = act i := by
        intro i a b
        refine hS.out i ?_ (by grind)
        rcases auto hI.rdisj q p with h | h | h | h
        all_goals omega
      rw [ho i hi.1 hi.2, ho j hj.1 hj.2] at hij
      exact auto hI.inj q h1 _ _ hij
    · exact hS.scls_inj ht
  · -- vertices
    rcases_hlive
    · rw [hold q h1 h2] at hv; exact hI.lt q h1 v hv
    · exact auto hI.lt p hLp v
  · -- nodup
    refine List.Nodup.append hnd (List.nodup_cons.mp hI.nodup).2 ?_
    intro q hq1 hq2
    obtain ⟨t, ht, rfl, hb⟩ := (hnews q).mp hq1
    have hq2' : Lv (p :: rest) fin (scls e t) := Or.inl (List.mem_cons_of_mem _ hq2)
    unfold len at hb hbig
    grind [RDisj]
  · -- stack and finished disjoint
    grind [sf, Lv, len, RDisj]
  · -- range disjointness
    rcases hlive q hq with ⟨h1, h2⟩ | ⟨t, ht, rfl, _⟩ <;>
      rcases hlive q' hq' with ⟨h1'⟩ | ⟨t', ht', rfl, _⟩
    · grind [rdisj]
    · grind [RDisj]
    · grind
    · simp only [RDisj, scls]
      rcases Nat.lt_or_gt_of_ne (show t ≠ t' by grind) with h | h
      all_goals grind [SplitOK.e_mono]
  · -- item disjointness
    rcases hlive q hq with ⟨h1, h2⟩ | ⟨t, ht, rfl, _⟩ <;>
      rcases hlive q' hq' with ⟨h1', h2'⟩ | ⟨t', ht', rfl, _⟩
    · grind [disj]
    · rw [hold q h1 h2, Finset.disjoint_left]
      intro v hv hv'
      exact auto Finset.disjoint_left.mp (auto hI.disj q p) hv
    · rw [hold q' h1' h2', Finset.disjoint_left]
      intro v hv hv'
      exact auto Finset.disjoint_left.mp (auto hI.disj q' p) hv'
    grind [SplitOK.scls_disj]
  · -- large on the stack
    rcases List.mem_append.mp hq with hq | hq
    · grind
    · exact hI.big q (List.mem_cons_of_mem _ hq)
  · -- small finished
    grind [small]
  · -- cover
    grind [cover, scls, SplitOK.parts, Lv, items, len]
  · -- off
    rcases_hlive
    · rw [hold q h1 h2] at hv
      obtain ⟨a, b⟩ := hI.off q h1 v hv
      refine ⟨?_, b⟩
      rw [Finset.mem_union, not_or]
      refine ⟨a, fun hs => ?_⟩
      exact Finset.disjoint_left.mp (auto hI.disj q p) hv (hS.sub hs)
    grind
  · -- slabs
    grind [inslab]
  · -- edges
    rw [Finset.mem_union, not_or] at b d
    obtain ⟨q, hq⟩ := hI.edge x y hxy a b.1 c d.1
    by_cases hqp : q = p
    all_goals grind [scls, SplitOK.parts, SplitOK.noedge, items, len]
  · -- `D ∪ sep` stays off `H`
    rw [Finset.disjoint_union_left]
    exact ⟨hI.hD, auto Finset.disjoint_left.mpr⟩
  · -- the potential
    rw [Finset.card_union_of_disjoint (auto Finset.disjoint_right.mpr)]
    have hpot := hI.pot
    have hpr := (List.nodup_cons.mp hI.nodup).1
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hpr)] at hpot
    rw [List.toFinset_append, Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro q h1 h2
        exact List.disjoint_of_nodup_append (List.Nodup.append hnd (List.nodup_cons.mp hI.nodup).2
          (by
            intro q hq1 hq2
            grind [Lv, len, RDisj])) (List.mem_toFinset.mp h1)
            (List.mem_toFinset.mp h2))]
    -- the new terms
    have hnewsum : ∑ q ∈ news.toFinset, 3 * k * (2 * len q - s) ≤
        ∑ t ∈ Finset.range 3, 3 * k * (2 * len (scls e t) - s) :=
      le_trans (auto Finset.sum_le_sum_of_subset_of_nonneg (by
        intro q hq
        obtain ⟨t, ht, rfl, _⟩ := (hnews q).mp (List.mem_toFinset.mp hq)
        grind))
        (auto Finset.sum_image_le_of_nonneg)
    -- the recursion bound
    have hb3 : 3 * k * (s + ∑ t ∈ Finset.range 3, (2 * len (scls e t) - s)) ≤
        3 * k * (2 * len p - s) := Nat.mul_le_mul_left _ (Chazelle.Separator.sum_split_bound (Finset.range 3) (fun t => len (scls e t))
        (len p) s (by
          have_hcard
          exact (hnew_items t (Finset.mem_range.mp ht) v hvt).1) (fun t ht => hS.half t (Finset.mem_range.mp ht)) hbig)
    rw [Nat.mul_add, Finset.mul_sum] at hb3
    have hsc : s * sep.card ≤ s * (3 * k) := Nat.mul_le_mul_left _ hS.card
    grind
  · -- the split counter
    have hpot := hI.pot2
    have hpr := (List.nodup_cons.mp hI.nodup).1
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hpr)] at hpot
    rw [List.toFinset_append, Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro q h1 h2
        obtain ⟨t, ht, rfl, hb⟩ := (hnews q).mp (List.mem_toFinset.mp h1)
        have hrd := hI.rdisj _ p (Or.inl (List.mem_cons_of_mem _ (List.mem_toFinset.mp h2))) hLp (hclsp t ht).1
        obtain ⟨a⟩ := hS.scls_in ht
        unfold len at hb hbig
        simp only [scls] at hrd hb
        rcases hrd with h | h | h | h <;> omega)]
    have hnewsum : ∑ q ∈ news.toFinset, (2 * len q - s) ≤
        ∑ t ∈ Finset.range 3, (2 * len (scls e t) - s) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (by
        intro q hq
        obtain ⟨t, ht, rfl, _⟩ := (hnews q).mp (List.mem_toFinset.mp hq)
        exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩) fun _ _ _ => Nat.zero_le _)
        (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
    have hb := Chazelle.Separator.sum_split_bound (Finset.range 3) (fun t => len (scls e t))
      (len p) s (by
        have_hcard
        exact (hnew_items t (Finset.mem_range.mp ht) v hvt).1) (fun t ht => hS.half t (Finset.mem_range.mp ht)) hbig
    rw [Nat.add_mul, one_mul]
    omega

/-- **The size potential of a split**: `Σ_{classes} |C| · size |C| + |P| ≤ |P| · size |P|`
when the classes have at most half of `|P|` items each and at most `|P|` in total. -/
theorem split_size_pot (m : ℕ → ℕ) (M : ℕ) (hsum : ∑ t ∈ Finset.range 3, m t ≤ M)
    (hhalf : ∀ t, t < 3 → 2 * m t ≤ M) :
    ∑ t ∈ Finset.range 3, m t * Nat.size (m t) + M ≤ M * Nat.size M := by
  have hsz : ∀ t, t < 3 → m t * Nat.size (m t) + m t ≤ m t * Nat.size M := by
    intro t ht
    rcases Nat.eq_zero_or_pos (m t) with h0 | hpos
    · grind
    · have h2 := Nat.size_le_size (hhalf t ht)
      have h3 : Nat.size (2 * m t) = Nat.size (m t) + 1 := by
        exact auto Nat.size_shiftLeft _ 1
      calc m t * Nat.size (m t) + m t = m t * (Nat.size (m t) + 1) := by ring
        _ ≤ m t * Nat.size M := auto Nat.mul_le_mul_left
  have h1 : ∑ t ∈ Finset.range 3, (m t * Nat.size (m t) + m t) ≤
      ∑ t ∈ Finset.range 3, m t * Nat.size M :=
    auto Finset.sum_le_sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  rcases Nat.eq_zero_or_pos M with hM | hM
  · grind
  · have h3 : (M - ∑ t ∈ Finset.range 3, m t) ≤ (M - ∑ t ∈ Finset.range 3, m t) * Nat.size M :=
      Nat.le_mul_of_pos_right _ (Nat.size_pos.mpr hM)
    have h4 : (M - ∑ t ∈ Finset.range 3, m t) * Nat.size M + (∑ t ∈ Finset.range 3, m t) *
        Nat.size M = M * Nat.size M := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hsum]
    omega
