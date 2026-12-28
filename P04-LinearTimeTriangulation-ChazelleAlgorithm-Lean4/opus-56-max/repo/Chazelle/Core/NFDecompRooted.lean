module

public import Chazelle.Auto
public import Chazelle.Core.SpecNF

/-!
# Tree decomposition (WP-C), part 1: rooted trees, components and the edge separator

The region–chord tree of a normal form, once rooted by a breadth-first search, is described by
index functions: `ord` (the search order, a bijection of `[0, R)` with inverse `pos`), `prg` (the
parent region) and `pch` (the parent chord) of every region other than the root `0`.  `Rooted`
collects the facts the search establishes.

For a set of **removed chords** (`rem e = 1`), `ChX` is the child relation avoiding removed
chords and `AncX` its reflexive-transitive closure; a **top** is the root or a region whose parent
chord is removed; the **component** of a top is the set of its `AncX`-descendants; `sz rem u` is
the number of `AncX`-descendants of `u`.

* `AncX.chain`, `top_unique`, `exists_top`: ancestors form a chain, every region has a unique top.
* `sz_rec`: `sz u = 1 + Σ sz c` over the children of `u` in its component.
* `exists_good`: **the edge separator of a tree of maximum degree `D`** — in a component of
  `n ≥ 2` regions there is a non-top region `c` with `n - 1 ≤ D · min (sz c) (n - sz c)`, so
  cutting the parent chord of `c` leaves components with at most `(D - 1)(n - 1) / D` edges each.
-/

namespace Chazelle.Core.Dec

@[expose] public section

open Relation Finset

variable {r s a b u t t' v w s' c : ℕ} {rem' : ℕ → ℕ}

/-- The facts a breadth-first search from region `0` establishes on the region–chord tree with
`R` regions and `K` chords (chord `i` joins `up i` and `dn i`). -/
structure Rooted (R K : ℕ) (up dn ord pos prg pch : ℕ → ℕ) : Prop where
  hR : R = K + 1
  ord_lt : ∀ i, i < R → ord i < R
  pos_lt : ∀ r, r < R → pos r < R
  ord_pos : ∀ r, r < R → ord (pos r) = r
  pos_ord : ∀ i, i < R → pos (ord i) = i
  root : ord 0 = 0
  prg_lt : ∀ s, s < R → s ≠ 0 → prg s < R
  pos_prg : ∀ s, s < R → s ≠ 0 → pos (prg s) < pos s
  pch_lt : ∀ s, s < R → s ≠ 0 → pch s < K
  ends : ∀ s, s < R → s ≠ 0 →
    (up (pch s) = prg s ∧ dn (pch s) = s) ∨ (up (pch s) = s ∧ dn (pch s) = prg s)
  pch_surj : ∀ i, i < K → ∃ s, s < R ∧ s ≠ 0 ∧ pch s = i
  ends_lt : ∀ i, i < K → up i < R ∧ dn i < R

/-- `y` is a child of `x` (not through a removed chord). -/
def ChX (R : ℕ) (prg pch rem : ℕ → ℕ) (x y : ℕ) : Prop :=
  y < R ∧ y ≠ 0 ∧ prg y = x ∧ rem (pch y) ≠ 1

/-- `a` is an ancestor of `u` in its component (not through a removed chord). -/
def AncX (R : ℕ) (prg pch rem : ℕ → ℕ) : ℕ → ℕ → Prop := ReflTransGen (ChX R prg pch rem)

/-- A top: the root, or a region whose parent chord is removed. -/
def IsTop (pch rem : ℕ → ℕ) (t : ℕ) : Prop := t = 0 ∨ rem (pch t) = 1

instance (pch rem : ℕ → ℕ) (t : ℕ) : Decidable (IsTop pch rem t) :=
  inferInstanceAs (Decidable (t = 0 ∨ rem (pch t) = 1))

/-- No chord removed. -/
def rem0 : ℕ → ℕ := fun _ => 0

attribute [grind =] rem0

section rooted

variable {R K : ℕ} {up dn ord pos prg pch : ℕ → ℕ} (h : Rooted R K up dn ord pos prg pch)
include h

theorem Rooted.pos_inj (hr : r < R) (hs : s < R) (he : pos r = pos s) : r = s := by
  grind [ord_pos]

theorem Rooted.R_pos : 0 < R := by grind [hR]

variable {rem : ℕ → ℕ}

section
variable (hab : AncX R prg pch rem a b)
include hab

/-- An ancestor precedes its descendants in the search order. -/
theorem AncX.pos_le (hb : b < R) :
    a < R ∧ pos a ≤ pos b ∧ (a ≠ b → pos a < pos b) := by
  induction hab with
  | refl => omega
  | tail hax hxc ih =>
    grind [ChX, Rooted.prg_lt, Rooted.pos_prg]

theorem AncX.antisymm (hba : AncX R prg pch rem b a)
    (hb : b < R) : a = b := by
  grind [pos_le]

end

omit h in
/-- The last step of an ancestor path. -/
theorem AncX.back_iff (_h : Rooted R K up dn ord pos prg pch) :
    AncX R prg pch rem a s ↔ a = s ∨ (s < R ∧ s ≠ 0 ∧ rem (pch s) ≠ 1 ∧ AncX R prg pch rem a (prg s)) := by
  constructor
  · intro hs
    rcases hs.cases_tail with e | ⟨x, hax, hx⟩
    · omega
    · obtain ⟨hsR, hs0, hp, hr⟩ := hx
      exact Or.inr ⟨hsR, hs0, hr, hp ▸ hax⟩
  · rintro (rfl | ⟨hsR, hs0, hr, hax⟩)
    · exact ReflTransGen.refl
    · exact hax.tail ⟨hsR, hs0, rfl, hr⟩

/-- Ancestors of a region form a chain. -/
theorem AncX.chain (hau : AncX R prg pch rem a u) (hbu : AncX R prg pch rem b u) :
    AncX R prg pch rem a b ∨ AncX R prg pch rem b a := by
  induction hau generalizing b with
  | refl => grind
  | tail hax hxc ih =>
    rcases (AncX.back_iff h).1 hbu with rfl | ⟨-, -, -, hbx⟩
    · exact Or.inl (hax.tail hxc)
    grind [ChX]

omit h in
/-- A proper descendant is not a top. -/
theorem AncX.not_top (hab : AncX R prg pch rem a b) (hne : a ≠ b) : ¬ IsTop pch rem b := by
  rcases hab.cases_tail with e | ⟨x, -, hx⟩
  all_goals grind [IsTop, ChX]

/-- The top of a region is unique. -/
theorem top_unique (ht : IsTop pch rem t) (ht' : IsTop pch rem t')
    (hu : AncX R prg pch rem t u) (hu' : AncX R prg pch rem t' u) : t = t' := by
  grind [AncX.not_top, AncX.chain]

section
variable (hu : u < R)
include hu

/-- Every region has a top. -/
theorem exists_top : ∃ t, IsTop pch rem t ∧ AncX R prg pch rem t u := by
  induction hp : pos u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases ht : IsTop pch rem u
    · exact ⟨u, ht, ReflTransGen.refl⟩
    · simp only [IsTop, not_or] at ht
      obtain ⟨t, htt, hta⟩ := ih (pos (prg u)) (hp ▸ h.pos_prg u hu ht.1) (h.prg_lt u hu ht.1) rfl
      exact ⟨t, htt, hta.tail ⟨hu, ht.1, rfl, ht.2⟩⟩

/-- Every region descends from the root (no chord removed). -/
theorem anc_root : AncX R prg pch rem0 0 u := by
  obtain ⟨t⟩ := exists_top h (rem := rem0) hu
  grind [IsTop]

end

omit h in
/-- Removing more chords shrinks the ancestor relation. -/
theorem AncX.mono (hrem : ∀ e, rem e = 1 → rem' e = 1)
    (hab : AncX R prg pch rem' a b) : AncX R prg pch rem a b := by
  induction hab with
  | refl => exact ReflTransGen.refl
  | tail _ hxc ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hxc
    exact ih.tail ⟨h1, h2, h3, by grind⟩

section
variable (hab : AncX R prg pch rem a b)
include hab

omit h in
theorem AncX.to0 : AncX R prg pch rem0 a b :=
  auto AncX.mono (rem := rem0)

/-- A path whose chords are all kept by `rem'` survives. -/
theorem AncX.of_keep
    (hkeep : ∀ w, AncX R prg pch rem a w → AncX R prg pch rem w b → w ≠ a → rem' (pch w) ≠ 1) :
    AncX R prg pch rem' a b := by
  induction hab with
  | refl => exact ReflTransGen.refl
  | tail hax hxc ih =>
    rename_i x c
    have hc : AncX R prg pch rem a c := hax.tail hxc
    refine (ih fun w hw1 hw2 hw3 => hkeep w hw1 (hw2.tail hxc) hw3).tail ?_
    obtain ⟨h1, h2, h3, _⟩ := hxc
    refine ⟨h1, h2, h3, hkeep c hc ReflTransGen.refl ?_⟩
    grind [Rooted.prg_lt, Rooted.pos_prg, pos_le]

end

section
variable (hav : AncX R prg pch rem a v)
include hav

/-- The part of a component below one of its regions. -/
theorem AncX.of_anc0 (hbv : AncX R prg pch rem0 b v)
    (hab : AncX R prg pch rem0 a b) (hv : v < R) : AncX R prg pch rem b v := by
  induction hav generalizing b with
  | refl =>
    have := AncX.antisymm h hab hbv ((hbv.pos_le h hv).1)
    subst this
    exact ReflTransGen.refl
  | tail hax hxc ih =>
    grind [ChX, back_iff]

/-- The upper part of a component path. -/
theorem AncX.upper (hwv : AncX R prg pch rem0 w v)
    (haw : AncX R prg pch rem0 a w) (hv : v < R) : AncX R prg pch rem a w := by
  induction hav generalizing w with
  | refl =>
    rw [AncX.antisymm h hwv haw hv]
    exact ReflTransGen.refl
  | tail hax hxc ih =>
    grind [ChX, back_iff]

end

/-- The parent chords of distinct regions are distinct. -/
theorem Rooted.pch_inj (hs : s < R) (hs' : s' < R) (h0 : s ≠ 0) (h0' : s' ≠ 0)
    (he : pch s = pch s') : s = s' := by
  grind [pos_prg, ends]

/-- With no chord removed below `K`, every region is in the component of the root. -/
theorem anc_root_of (hu : u < R) (hrem : ∀ e, e < K → rem e ≠ 1) :
    AncX R prg pch rem 0 u :=
  (anc_root h hu).of_keep h fun w _ hw hw0 =>
    hrem _ (h.pch_lt w (AncX.pos_le h hw hu).1 hw0)

/-- The part of a component below a member `c`. -/
theorem anc_member (htc : AncX R prg pch rem t c) (hv : v < R) :
    AncX R prg pch rem c v ↔ AncX R prg pch rem t v ∧ AncX R prg pch rem0 c v :=
  ⟨fun hcv => ⟨htc.trans hcv, hcv.to0⟩, fun ⟨htv, hcv⟩ => htv.of_anc0 h hcv htc.to0 hv⟩

end rooted

/-! ## Sizes -/

section sizes

variable (R : ℕ) (prg pch : ℕ → ℕ)

open Classical in
/-- The `AncX`-descendants of `u` (below `R`). -/
noncomputable def sub (rem : ℕ → ℕ) (u : ℕ) : Finset ℕ :=
  (range R).filter (AncX R prg pch rem u)

/-- The number of `AncX`-descendants of `u`: the size of the part of its component below it. -/
noncomputable def sz (rem : ℕ → ℕ) (u : ℕ) : ℕ := (sub R prg pch rem u).card

open Classical in
/-- The children of `u` in its component. -/
noncomputable def kids (rem : ℕ → ℕ) (u : ℕ) : Finset ℕ :=
  (range R).filter (ChX R prg pch rem u)

end sizes

section sizes2

variable {R K : ℕ} {up dn ord pos prg pch : ℕ → ℕ} (h : Rooted R K up dn ord pos prg pch)
include h

variable {rem : ℕ → ℕ}

omit h in
theorem mem_sub : v ∈ sub R prg pch rem u ↔ v < R ∧ AncX R prg pch rem u v := by
  classical
  simp [sub]

omit h in
theorem mem_kids : c ∈ kids R prg pch rem u ↔ ChX R prg pch rem u c := by
  grind [ChX, kids]

omit h in
theorem self_mem_sub (hu : u < R) : u ∈ sub R prg pch rem u :=
  mem_sub.2 ⟨hu, ReflTransGen.refl⟩

omit h in
theorem sz_pos (_h : Rooted R K up dn ord pos prg pch)
    (hu : u < R) : 1 ≤ sz R prg pch rem u :=
  Finset.card_pos.2 ⟨u, self_mem_sub hu⟩

/-- **The size recurrence**: `sz u = 1 + Σ sz c` over the children `c` of `u` in its component. -/
theorem sz_rec (hu : u < R) :
    sz R prg pch rem u = 1 + ∑ c ∈ kids R prg pch rem u, sz R prg pch rem c := by
  classical
  unfold sz
  rw [show sub R prg pch rem u = insert u ((kids R prg pch rem u).biUnion (sub R prg pch rem)) by
      ext v
      rw [Finset.mem_insert, Finset.mem_biUnion, mem_sub]
      constructor
      · rintro ⟨hv, hav⟩
        rcases hav.cases_head with e | ⟨c, huc, hcv⟩
        · omega
        · exact Or.inr ⟨c, mem_kids.2 huc, mem_sub.2 ⟨hv, hcv⟩⟩
      · rintro (rfl | ⟨c, hc, hv⟩)
        · exact ⟨hu, ReflTransGen.refl⟩
        · rw [mem_kids] at hc
          rw [mem_sub] at hv
          exact ⟨hv.1, ReflTransGen.head hc hv.2⟩, Finset.card_insert_of_notMem (by grind [ChX, Rooted.pos_prg, sub, AncX.pos_le, kids]), Finset.card_biUnion (by
      intro c hc c' hc' hne
      rw [Finset.mem_coe, mem_kids] at hc hc'
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv hv'
      rw [mem_sub] at hv hv'
      rcases AncX.chain h hv.2 hv'.2 with h1 | h1
      · rcases (AncX.back_iff h).1 h1 with e | ⟨-, -, -, h2⟩
        · omega
        · rw [hc'.2.2.1] at h2
          have h3 := (h2.pos_le h hu).2.1
          have h4 := h.pos_prg c hc.1 hc.2.1
          rw [hc.2.2.1] at h4
          omega
      · rcases (AncX.back_iff h).1 h1 with e | ⟨-, -, -, h2⟩
        · omega
        · rw [hc.2.2.1] at h2
          have h3 := (h2.pos_le h hu).2.1
          have h4 := h.pos_prg c' hc'.1 hc'.2.1
          rw [hc'.2.2.1] at h4
          omega)]
  omega

/-- A proper descendant has a strictly smaller subtree. -/
theorem sz_lt (hac : AncX R prg pch rem a c) (hne : a ≠ c) (hc : c < R) :
    sz R prg pch rem c + 1 ≤ sz R prg pch rem a := by
  classical
  have ha := (hac.pos_le h hc).1
  have := Finset.card_le_card (show insert a (sub R prg pch rem c) ⊆ sub R prg pch rem a by
      intro v hv
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact self_mem_sub ha
      · rw [mem_sub] at hv ⊢
        exact ⟨hv.1, hac.trans hv.2⟩)
  rw [Finset.card_insert_of_notMem (by grind [AncX.antisymm, sub])] at this
  exact this

end sizes2

/-! ## The edge separator -/

/-- A sum of `card s ≤ D` terms (plus an optional extra term, present iff `e`) equal to `m ≥ 1`
has a term `x` with `m ≤ D x`. -/
theorem pigeon {s : Finset ℕ} (f : ℕ → ℕ) (u m D : ℕ) (e : Prop) [Decidable e]
    (hsum : ∑ c ∈ s, f c + u = m) (hcard : s.card + (if e then 1 else 0) ≤ D)
    (hu : ¬ e → u = 0) (hm : 1 ≤ m) :
    (∃ c ∈ s, m ≤ D * f c) ∨ (e ∧ m ≤ D * u) := by
  classical
  by_contra hno
  simp only [not_or, not_exists, not_and, not_le] at hno
  obtain ⟨h1, h2⟩ := hno
  have hs : ∑ c ∈ s, D * f c ≤ ∑ c ∈ s, m := auto Finset.sum_le_sum
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hs
  by_cases he : e
  · have h2' := h2 he
    rw [ite_eq_left he] at hcard
    have : D * m = D * (∑ c ∈ s, f c) + D * u := by grind
    have h4 : (s.card + 1) * m ≤ D * m := Nat.mul_le_mul_right _ hcard
    grind
  · have hu0 := hu he
    rw [ite_eq_right he, add_zero] at hcard
    rw [hu0, add_zero] at hsum
    have hs' : ∑ c ∈ s, D * f c < ∑ c ∈ s, m := Finset.sum_lt_sum_of_nonempty (by
        rcases Finset.eq_empty_or_nonempty s with h0 | h0
        all_goals grind) h1
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hsum] at hs'
    have h4 : s.card * m ≤ D * m := Nat.mul_le_mul_right _ hcard
    omega

section sep

variable {R K : ℕ} {up dn ord pos prg pch : ℕ → ℕ} (h : Rooted R K up dn ord pos prg pch)
include h

variable {rem : ℕ → ℕ} {D : ℕ}

/-- **The edge separator.**  In the component of a top `t` with `n = sz t ≥ 2` regions, if every
region has at most `D` tree neighbours, there is a non-top region `c` of the component with
`n - 1 ≤ D · min (sz c) (n - sz c)`. -/
theorem exists_good
    (hdeg : ∀ v, v < R → (kids R prg pch rem0 v).card + (if v = 0 then 0 else 1) ≤ D)
 (ht : t < R) (hn : 2 ≤ sz R prg pch rem t) :
    ∃ c, c < R ∧ AncX R prg pch rem t c ∧ c ≠ t ∧
      sz R prg pch rem t - 1 ≤ D * min (sz R prg pch rem c) (sz R prg pch rem t - sz R prg pch rem c) := by
  classical
  set n := sz R prg pch rem t with hn_def
  set V := (range R).filter (fun v => AncX R prg pch rem t v ∧ n < 2 * sz R prg pch rem v) with hV
  have htV : t ∈ V := by
    rw [hV, Finset.mem_filter, Finset.mem_range]
    exact ⟨ht, ReflTransGen.refl, by omega⟩
  obtain ⟨v, hvV, hvmax⟩ := auto Finset.exists_max_image V pos
  rw [hV, Finset.mem_filter, Finset.mem_range] at hvV
  obtain ⟨hvR, htv, hvbig⟩ := hvV
  -- the children of `v` are small
  have hkids : (kids R prg pch rem v).card ≤ (kids R prg pch rem0 v).card := by
    apply Finset.card_le_card
    grind [ChX, kids]
  have hrec := sz_rec h (rem := rem) hvR
  have hvt : v ≠ t → v ≠ 0 := by
    intro hne h0
    exact AncX.not_top htv (Ne.symm hne) (Or.inl h0)
  have hsv : sz R prg pch rem v ≤ n := by
    by_cases e : t = v
    · grind
    · have := auto sz_lt; omega
  rcases auto pigeon (sz R prg pch rem) _ (n - 1) D (v ≠ t) (show ∑ c ∈ kids R prg pch rem v, sz R prg pch rem c +
      (if v ≠ t then n - sz R prg pch rem v else 0) = n - 1 by
      grind) with
    ⟨c, hc, hc'⟩ | ⟨hne, hu⟩
  · have hc2 := (show ∀ c ∈ kids R prg pch rem v, 2 * sz R prg pch rem c ≤ n by
        intro c hc
        rw [mem_kids] at hc
        by_contra hbig
        have hcV : c ∈ V := by
          rw [hV, Finset.mem_filter, Finset.mem_range]
          exact ⟨hc.1, htv.tail hc, by omega⟩
        have h4 := h.pos_prg c hc.1 hc.2.1
        rw [hc.2.2.1] at h4
        grind) c hc
    rw [mem_kids] at hc
    refine ⟨c, hc.1, htv.tail hc, ?_, ?_⟩
    all_goals grind
  grind
