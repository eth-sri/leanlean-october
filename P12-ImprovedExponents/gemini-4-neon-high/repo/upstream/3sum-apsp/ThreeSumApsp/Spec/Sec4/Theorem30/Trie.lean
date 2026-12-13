/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Induction
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ThreeSumApsp.Spec

def trieWalk (T : List ℤ) (p : ℕ) : List ℕ → ℕ
  | [] => p
  | d :: l => trieWalk T (T.getD (p + d) 0).toNat l

def trieLookup (T : List ℤ) (root : ℕ) (key : List ℕ) : ℤ := T.getD (trieWalk T root key) 0

def trieNew (T : List ℤ) : List ℤ := T ++ List.replicate 11 0

def trieInsert (T : List ℤ) (p : ℕ) : List ℕ → ℤ → List ℤ
  | [], v => T.set p v
  | d :: l, v =>
    if T.getD (p + d) 0 = 0 then trieInsert (trieNew (T.set (p + d) T.length)) T.length l v
    else trieInsert T (T.getD (p + d) 0).toNat l v

def WalkOK (T : List ℤ) (p : ℕ) : List ℕ → Prop
  | [] => 0 < p ∧ p + 11 ≤ T.length
  | d :: l => 0 < p ∧ p + 11 ≤ T.length ∧ 0 < T.getD (p + d) 0 ∧ WalkOK T (T.getD (p + d) 0).toNat l

def InsertOK (T : List ℤ) (p : ℕ) : List ℕ → Prop
  | [] => 0 < p ∧ p + 11 ≤ T.length
  | d :: l => 0 < p ∧ p + 11 ≤ T.length ∧
      if T.getD (p + d) 0 = 0 then InsertOK (trieNew (T.set (p + d) T.length)) T.length l
      else 0 < T.getD (p + d) 0 ∧ InsertOK T (T.getD (p + d) 0).toNat l

theorem length_trieNew (T : List ℤ) : (trieNew T).length = T.length + 11 := by simp [trieNew]

theorem length_trieInsert_le (T : List ℤ) (p : ℕ) (key : List ℕ) (v : ℤ) :
    (trieInsert T p key v).length ≤ T.length + 11 * key.length := by
  induction key generalizing T p with
  | nil => simp [trieInsert]
  | cons d l ih =>
    rw [trieInsert, List.length_cons]
    split_ifs
    · have := ih (trieNew (T.set (p + d) T.length)) T.length
      rw [length_trieNew, List.length_set] at this; omega
    · have := ih T (T.getD (p + d) 0).toNat; omega

end ThreeSumApsp.Spec

end

namespace ThreeSumApsp.Spec

def cells (T : List ℤ) : ℕ → ℤ := fun a => T.getD a 0

private theorem cells_set (T : List ℤ) (a : ℕ) (z : ℤ) (ha : a < T.length) :
    cells (T.set a z) = Function.update (cells T) a z := by
  funext x
  by_cases hx : x = a
  · subst hx; simp [cells, ha]
  · simp [cells, hx, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hx)]

private theorem cells_trieNew (T : List ℤ) : cells (trieNew T) = cells T := by
  funext x
  simp only [cells, trieNew, List.getD_eq_getElem?_getD]
  by_cases hx : x < T.length
  · rw [List.getElem?_append_left hx]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : T.length ≤ x),
      List.getElem?_replicate]
    split_ifs <;> rfl

structure TrieInv (L lo : ℕ) (μ : ℕ → ℤ) (nd : ℕ × List ℕ → ℕ) (fr : ℕ) : Prop where
  child : ∀ i w a, w.length < L → a < 11 → nd (i, w) ≠ 0 → μ (nd (i, w) + a) = nd (i, w ++ [a])
  range : ∀ x, nd x ≠ 0 → lo ≤ nd x ∧ nd x + 11 ≤ fr ∧ 11 ∣ (nd x - lo)
  inj : ∀ x y, nd x ≠ 0 → nd x = nd y → x = y
  closed : ∀ i w a, nd (i, w ++ [a]) ≠ 0 → nd (i, w) ≠ 0
  fresh : ∀ a, fr ≤ a → μ a = 0
  lo_pos : 0 < lo
  fr_aligned : lo ≤ fr ∧ 11 ∣ (fr - lo)

private theorem TrieInv.cell_inj {L lo fr : ℕ} {μ : ℕ → ℤ} {nd : ℕ × List ℕ → ℕ}
    (h : TrieInv L lo μ nd fr) {x y : ℕ × List ℕ} {a b : ℕ} (hx : nd x ≠ 0) (hy : nd y ≠ 0)
    (ha : a < 11) (hb : b < 11) (hcell : nd x + b = nd y + a) : x = y ∧ b = a := by
  have := h.range x hx; have := h.range y hy
  exact ⟨h.inj x y hx (by omega), by omega⟩

private theorem TrieInv.prefix_ne {L lo fr : ℕ} {μ : ℕ → ℤ} {nd : ℕ × List ℕ → ℕ}
    (h : TrieInv L lo μ nd fr) {i : ℕ} {w : List ℕ} (l : List ℕ) (hw : nd (i, w ++ l) ≠ 0) :
    nd (i, w) ≠ 0 := by
  induction l using List.reverseRecOn with
  | nil => simpa using hw
  | append_singleton l a ih => exact ih (h.closed _ _ _ (by rwa [← List.append_assoc] at hw))

private theorem TrieInv.addVertex {L lo fr : ℕ} {μ μ' : ℕ → ℤ} {nd : ℕ × List ℕ → ℕ}
    (h : TrieInv L lo μ nd fr) {x : ℕ × List ℕ} (hx : nd x = 0)
    (hparent : ∀ i w a, (i, w ++ [a]) = x → nd (i, w) ≠ 0) (hfresh : ∀ c, fr ≤ c → μ' c = 0)
    (hchild : ∀ i w a, w.length < L → a < 11 → nd (i, w) ≠ 0 →
      μ' (nd (i, w) + a) = Function.update nd x fr (i, w ++ [a])) :
    TrieInv L lo μ' (Function.update nd x fr) (fr + 11) := by
  have := h.lo_pos; have := h.fr_aligned
  refine ⟨fun i w a hw ha hnd => ?_, fun y hnd => ?_, fun y y' hnd heq => ?_, fun i w a hnd => ?_,
    fun c hc => hfresh c (by omega), h.lo_pos, by omega, by omega⟩
  · by_cases hwx : (i, w) = x
    · have hne : (i, w ++ [a]) ≠ x := fun happ => by simp [← hwx] at happ
      have hnone : nd (i, w ++ [a]) = 0 := by
        by_contra hc; exact h.closed _ _ _ hc (by rw [hwx, hx])
      rw [hwx, Function.update_self, Function.update_of_ne hne, hfresh _ (by omega), hnone]; rfl
    · rw [Function.update_of_ne hwx] at hnd ⊢; exact hchild i w a hw ha hnd
  · simp only [Function.update_apply] at hnd ⊢
    split_ifs at hnd ⊢
    · omega
    · have := h.range y hnd; omega
  · simp only [Function.update_apply] at hnd heq
    split_ifs at hnd heq with hyx hyx'
    · rw [hyx, hyx']
    · have := h.range y' (by omega); omega
    · have := h.range y hnd; omega
    · exact h.inj y y' hnd heq
  · by_cases hwx : (i, w) = x
    · rw [hwx, Function.update_self]; omega
    · rw [Function.update_of_ne hwx]
      by_cases happ : (i, w ++ [a]) = x
      · exact hparent i w a happ
      · exact h.closed i w a (by rwa [Function.update_of_ne happ] at hnd)

private structure Inserted (L lo : ℕ) (x : ℕ × List ℕ) (v : ℤ) (T : List ℤ) (nd : ℕ × List ℕ → ℕ)
    (T' : List ℤ) (nd' : ℕ × List ℕ → ℕ) : Prop where
  inv : TrieInv L lo (cells T') nd' T'.length
  vertex : nd' x ≠ 0
  value : cells T' (nd' x) = v
  old_vertex : ∀ y, nd y ≠ 0 → nd' y = nd y
  old_root : ∀ i, nd' (i, []) ≠ 0 → nd (i, []) ≠ 0
  old_value : ∀ i w, w.length = L → nd (i, w) ≠ 0 → (i, w) ≠ x →
    cells T' (nd (i, w)) = cells T (nd (i, w))

private theorem trieInsert_spec {L lo i : ℕ} {T : List ℤ} {nd : ℕ × List ℕ → ℕ} {w : List ℕ}
    (v : ℤ) (key : List ℕ) (hinv : TrieInv L lo (cells T) nd T.length) (hw : nd (i, w) ≠ 0)
    (hlen : w.length + key.length = L) (hkey : ∀ d ∈ key, d < 11) :
    InsertOK T (nd (i, w)) key ∧
      ∃ nd', Inserted L lo (i, w ++ key) v T nd (trieInsert T (nd (i, w)) key v) nd' := by
  induction key generalizing T nd w with
  | nil =>
    rw [List.append_nil, trieInsert]
    have hin := (hinv.range _ hw).2.1
    have hcells : cells (T.set (nd (i, w)) v) = Function.update (cells T) (nd (i, w)) v :=
      cells_set T _ _ (by omega)
    refine ⟨⟨Nat.pos_of_ne_zero hw, hin⟩, nd, ?_, hw, by rw [hcells, Function.update_self],
      fun _ _ => rfl, fun _ h => h, fun j u _ hu hne => by
        rw [hcells, Function.update_of_ne fun hnd => hne (hinv.inj _ _ hu hnd)]⟩
    rw [hcells, List.length_set]
    refine { hinv with child := fun j u b hu hb hnd => ?_, fresh := fun c hc => ?_ }
    · rw [Function.update_of_ne, hinv.child j u b hu hb hnd]
      intro hc
      obtain ⟨hju, -⟩ := hinv.cell_inj (a := 0) hnd hw (by omega) hb hc
      obtain ⟨-, rfl⟩ := Prod.mk.inj hju; simp at hlen; omega
    · rw [Function.update_of_ne (by omega), hinv.fresh c hc]
  | cons d l ih =>
    have hpos := Nat.pos_of_ne_zero hw; have hin := (hinv.range _ hw).2.1
    have hd : d < 11 := hkey d (by simp)
    have hl : ∀ x ∈ l, x < 11 := fun x hx => hkey x (by simp [hx])
    rw [List.length_cons] at hlen
    have hchild : T.getD (nd (i, w) + d) 0 = nd (i, w ++ [d]) := hinv.child i w d (by omega) hd hw
    have hlen' : (w ++ [d]).length + l.length = L := by simp; omega
    rw [List.append_cons, trieInsert, InsertOK, hchild]
    by_cases hz : nd (i, w ++ [d]) = 0
    · have hinv₁ : TrieInv L lo (cells (trieNew (T.set (nd (i, w) + d) T.length)))
          (Function.update nd (i, w ++ [d]) T.length)
          (trieNew (T.set (nd (i, w) + d) T.length)).length := by
        rw [cells_trieNew, cells_set T _ _ (by omega), length_trieNew, List.length_set]
        refine hinv.addVertex hz (fun j u b happ => ?_) (fun c hc => ?_) fun j u b hu hb hnd => ?_
        · obtain ⟨rfl, happ'⟩ := Prod.mk.inj happ; rwa [(List.append_inj' happ' rfl).1]
        · rw [Function.update_of_ne (by omega), hinv.fresh c hc]
        · by_cases hcell : nd (j, u) + b = nd (i, w) + d
          · obtain ⟨hju, rfl⟩ := hinv.cell_inj hnd hw hd hb hcell
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hju; rw [Function.update_self, Function.update_self]
          · have hne : (j, u ++ [b]) ≠ (i, w ++ [d]) := fun happ => by
              obtain ⟨rfl, happ'⟩ := Prod.mk.inj happ
              obtain ⟨rfl, hba⟩ := List.append_inj' happ' rfl
              exact hcell (by rw [List.singleton_inj.mp hba])
            rw [Function.update_of_ne hcell, Function.update_of_ne hne, hinv.child j u b hu hb hnd]
      obtain ⟨hok, nd', hins⟩ :=
        ih hinv₁ (w := w ++ [d]) (by rw [Function.update_self]; omega) hlen' hl
      rw [Function.update_self] at hok hins
      rw [hz, Int.natCast_zero, if_pos rfl, if_pos rfl]
      have hupd : ∀ y, nd y ≠ 0 → Function.update nd (i, w ++ [d]) T.length y = nd y :=
        fun y hy => Function.update_of_ne (fun h => hy (by rw [h, hz])) _ _
      refine ⟨⟨hpos, hin, hok⟩, nd', hins.inv, hins.vertex, hins.value,
        fun y hy => (hins.old_vertex y (by rwa [hupd y hy])).trans (hupd y hy),
        fun j hj => by have := hins.old_root j hj; rwa [Function.update_of_ne (by simp)] at this,
        fun j u hL hu hx => ?_⟩
      rw [← hupd _ hu, hins.old_value j u hL (by rwa [hupd _ hu]) hx,
        cells_trieNew, cells_set T _ _ (by omega), hupd _ hu]
      refine Function.update_of_ne (fun hcell => ?_) _ _
      obtain ⟨hju, -⟩ := hinv.cell_inj (b := 0) hu hw hd (by omega) hcell
      obtain ⟨-, rfl⟩ := Prod.mk.inj hju; omega
    · obtain ⟨hok, nd', hins⟩ := ih hinv (w := w ++ [d]) hz hlen' hl
      have hz' : (nd (i, w ++ [d]) : ℤ) ≠ 0 := by exact_mod_cast hz
      rw [if_neg hz', if_neg hz', Int.toNat_natCast]
      exact ⟨⟨hpos, hin, by omega, hok⟩, nd', hins⟩

private theorem trieWalk_spec {L lo i : ℕ} {T : List ℤ} {nd : ℕ × List ℕ → ℕ} {w : List ℕ}
    (hinv : TrieInv L lo (cells T) nd T.length) (key : List ℕ)
    (hlen : w.length + key.length ≤ L) (hkey : ∀ d ∈ key, d < 11) (hne : nd (i, w ++ key) ≠ 0) :
    WalkOK T (nd (i, w)) key ∧ trieWalk T (nd (i, w)) key = nd (i, w ++ key) := by
  induction key generalizing w with
  | nil => rw [List.append_nil] at hne ⊢; exact ⟨⟨Nat.pos_of_ne_zero hne, (hinv.range _ hne).2.1⟩, rfl⟩
  | cons d l ih =>
    rw [List.length_cons] at hlen; rw [List.append_cons] at hne ⊢
    have hwd := hinv.prefix_ne l hne; have hw := hinv.prefix_ne [d] hwd
    have hchild : T.getD (nd (i, w) + d) 0 = nd (i, w ++ [d]) :=
      hinv.child i w d (by omega) (hkey d (by simp)) hw
    obtain ⟨hok, hwalk⟩ := ih (w := w ++ [d]) (by simp; omega) (fun x hx => hkey x (by simp [hx])) hne
    rw [WalkOK, trieWalk, hchild, Int.toNat_natCast]
    exact ⟨⟨Nat.pos_of_ne_zero hw, (hinv.range _ hw).2.1, by omega, hok⟩, hwalk⟩

public section

def TrieRep (L lo : ℕ) (T : List ℤ) (roots : ℕ → ℕ) (f : ℕ × List ℕ → Option ℤ) : Prop :=
  ∃ nd, TrieInv L lo (cells T) nd T.length ∧ (∀ i, nd (i, []) = roots i) ∧
    ∀ i key v, f (i, key) = some v → key.length = L ∧ nd (i, key) ≠ 0 ∧ cells T (nd (i, key)) = v

namespace TrieRep

theorem empty (L : ℕ) (T : List ℤ) (hT : 0 < T.length) :
    TrieRep L T.length T (fun _ => 0) fun _ => none :=
  ⟨fun _ => 0,
    ⟨fun _ _ _ _ _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ _ h => absurd rfl h,
      fun _ _ _ h => absurd rfl h,
      fun a ha => by simp [cells, List.getD_eq_getElem?_getD, List.getElem?_eq_none ha],
      hT, Nat.le_refl _, by simp⟩,
    fun _ => rfl, fun _ _ _ h => by simp at h⟩

variable {L lo : ℕ} {T : List ℤ} {roots : ℕ → ℕ} {f : ℕ × List ℕ → Option ℤ}

theorem length_pos (h : TrieRep L lo T roots f) : 0 < T.length := by
  obtain ⟨_, hinv, -, -⟩ := h; exact Nat.lt_of_lt_of_le hinv.lo_pos hinv.fr_aligned.1

theorem mono {g : ℕ × List ℕ → Option ℤ} (h : TrieRep L lo T roots f)
    (hg : ∀ x v, g x = some v → f x = some v) : TrieRep L lo T roots g := by
  obtain ⟨nd, hinv, hroots, hval⟩ := h
  exact ⟨nd, hinv, hroots, fun i key v hx => hval i key v (hg _ v hx)⟩

theorem new (h : TrieRep L lo T roots f) (i : ℕ) (hi : roots i = 0) :
    TrieRep L lo (trieNew T) (Function.update roots i T.length) f := by
  obtain ⟨nd, hinv, hroots, hval⟩ := h
  refine ⟨Function.update nd (i, []) T.length, ?_, fun j => ?_, fun j key v hf => ?_⟩
  · rw [cells_trieNew, length_trieNew]
    exact hinv.addVertex (by rw [hroots, hi]) (fun _ _ _ h => by simp at h) hinv.fresh
      fun j w a hw ha hnd => by rw [Function.update_of_ne (by simp), hinv.child j w a hw ha hnd]
  · by_cases hsame : j = i
    · rw [hsame, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hsame, Function.update_of_ne (by simpa using hsame), hroots]
  · obtain ⟨hlen, hne, hv⟩ := hval j key v hf
    rw [Function.update_of_ne fun hkey => hne (by rw [hkey, hroots, hi]), cells_trieNew]
    exact ⟨hlen, hne, hv⟩

theorem insert (h : TrieRep L lo T roots f) (i : ℕ) (hi : roots i ≠ 0) (key : List ℕ)
    (hk : key.length = L) (hd : ∀ d ∈ key, d < 11) (v : ℤ) :
    TrieRep L lo (trieInsert T (roots i) key v) roots (Function.update f (i, key) (some v)) := by
  obtain ⟨nd, hinv, hroots, hval⟩ := h
  have hspec := trieInsert_spec (i := i) (w := []) v key hinv (by rwa [hroots]) (by simpa using hk) hd
  rw [hroots] at hspec
  obtain ⟨-, nd', hins⟩ := hspec
  refine ⟨nd', hins.inv, fun j => ?_, fun j key' v' hf => ?_⟩
  · by_cases hz : roots j = 0
    · by_contra hc; exact hins.old_root j (fun hnd => hc (by rw [hnd, hz])) (by rw [hroots, hz])
    · rw [hins.old_vertex (j, []) (by rwa [hroots]), hroots]
  · by_cases hkey : (j, key') = (i, key)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkey; simp at hf; exact ⟨hk, hins.vertex, hf ▸ hins.value⟩
    · rw [Function.update_of_ne hkey] at hf
      obtain ⟨hlen, hne, hv⟩ := hval j key' v' hf
      rw [hins.old_vertex _ hne]
      exact ⟨hlen, hne, (hins.old_value j key' hlen hne hkey).trans hv⟩

theorem insertOK (h : TrieRep L lo T roots f) (i : ℕ) (hi : roots i ≠ 0) (key : List ℕ)
    (hk : key.length = L) (hd : ∀ d ∈ key, d < 11) : InsertOK T (roots i) key := by
  obtain ⟨nd, hinv, hroots, -⟩ := h
  have := (trieInsert_spec (i := i) (w := []) 0 key hinv (by rwa [hroots]) (by simpa using hk) hd).1
  rwa [hroots] at this

private theorem walk_spec (h : TrieRep L lo T roots f) (i : ℕ) (key : List ℕ)
    (hd : ∀ d ∈ key, d < 11) (v : ℤ) (hf : f (i, key) = some v) :
    WalkOK T (roots i) key ∧ T.getD (trieWalk T (roots i) key) 0 = v := by
  obtain ⟨nd, hinv, hroots, hval⟩ := h
  obtain ⟨hlen, hne, hv⟩ := hval i key v hf
  obtain ⟨hok, hwalk⟩ := trieWalk_spec (i := i) (w := []) hinv key (by simp [hlen]) hd hne
  rw [hroots] at hok hwalk
  exact ⟨hok, hwalk ▸ hv⟩

theorem lookup (h : TrieRep L lo T roots f) (i : ℕ) (key : List ℕ) (hd : ∀ d ∈ key, d < 11) (v : ℤ)
    (hf : f (i, key) = some v) : trieLookup T (roots i) key = v :=
  (h.walk_spec i key hd v hf).2

theorem walkOK (h : TrieRep L lo T roots f) (i : ℕ) (key : List ℕ) (hd : ∀ d ∈ key, d < 11) (v : ℤ)
    (hf : f (i, key) = some v) : WalkOK T (roots i) key :=
  (h.walk_spec i key hd v hf).1

end TrieRep

end

end ThreeSumApsp.Spec
