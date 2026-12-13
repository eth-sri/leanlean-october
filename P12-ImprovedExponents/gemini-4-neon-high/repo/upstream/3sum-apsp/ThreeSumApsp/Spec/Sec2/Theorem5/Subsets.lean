/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Bool.Count
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace ThreeSumApsp.Spec

def unrank : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | L + 1, 0, _ => false :: unrank L 0 0
  | L + 1, m + 1, r =>
    if r < L.choose m then true :: unrank L m r else false :: unrank L (m + 1) (r - L.choose m)

private def rank : List Bool → ℕ
  | [] => 0
  | true :: l => rank l
  | false :: l => (if l.count true = 0 then 0 else l.length.choose (l.count true - 1)) + rank l

@[simp] theorem length_unrank (L m r : ℕ) : (unrank L m r).length = L := by
  fun_induction unrank L m r <;> simp [*]

theorem count_unrank {L m r : ℕ} (hr : r < L.choose m) : (unrank L m r).count true = m := by
  fun_induction unrank L m r <;> grind [Nat.choose_succ_succ']

theorem count_false_unrank {L m r : ℕ} (hr : r < L.choose m) :
    (unrank L m r).count false = L - m := by
  have := List.count_not_add_count (unrank L m r) true
  rw [count_unrank hr, length_unrank, Bool.not_true] at this; omega

private theorem rank_unrank {L m r : ℕ} (hr : r < L.choose m) : rank (unrank L m r) = r := by
  fun_induction unrank L m r with
  | case1 m r => cases m <;> simp_all [rank]
  | case2 L r ih => simp_all [rank, count_unrank]
  | case3 L m r h ih => simpa [rank] using ih h
  | case4 L m r h ih =>
    rw [Nat.choose_succ_succ'] at hr
    have hrest : r - L.choose m < L.choose (m + 1) := by omega
    simp only [rank, count_unrank hrest, length_unrank, ih hrest, Nat.succ_ne_zero, if_false,
      Nat.add_sub_cancel]; omega

def maskSet (L : ℕ) (mask : List Bool) : Finset (Fin L) :=
  Finset.univ.filter fun ℓ => mask.getD ℓ false

def maskOf {L : ℕ} (Q : Finset (Fin L)) : List Bool := List.ofFn fun ℓ => decide (ℓ ∈ Q)

theorem length_maskOf {L : ℕ} (Q : Finset (Fin L)) : (maskOf Q).length = L := by simp [maskOf]

theorem getD_maskOf {L n : ℕ} (Q : Finset (Fin L)) (hn : n < L) :
    (maskOf Q).getD n false = decide ((⟨n, hn⟩ : Fin L) ∈ Q) := by simp [maskOf, hn]

theorem card_maskSet_unrank {L m r : ℕ} (hr : r < L.choose m) :
    (maskSet L (unrank L m r)).card = m := by
  have hc : ∀ {L} (mask : List Bool), mask.length = L → (maskSet L mask).card = mask.count true := by
    intro L mask; induction mask generalizing L with
    | nil => rintro rfl; simp [maskSet]
    | cons x l ih =>
      rintro rfl; have hrest := ih rfl; unfold maskSet at hrest ⊢
      rw [List.length_cons, Fin.card_filter_univ_succ]; cases x <;> simpa using hrest
  rw [hc _ (length_unrank L m r), count_unrank hr]

theorem maskOf_maskSet {L : ℕ} (mask : List Bool) (h : mask.length = L) :
    maskOf (maskSet L mask) = mask := by
  subst h; exact List.ext_getElem (by simp [maskOf]) fun _ _ _ => by simp [maskOf, maskSet]

theorem eq_of_maskSet_unrank_eq {L m r r' : ℕ} (hr : r < L.choose m) (hr' : r' < L.choose m)
    (h : maskSet L (unrank L m r) = maskSet L (unrank L m r')) : r = r' := by
  rw [← rank_unrank hr, ← rank_unrank hr',
    ← maskOf_maskSet _ (length_unrank L m r), h, maskOf_maskSet _ (length_unrank L m r')]

theorem unrank_zero {L m : ℕ} (hm : m ≤ L) :
    unrank L m 0 = List.replicate m true ++ List.replicate (L - m) false := by
  induction L generalizing m with
  | zero => simp [unrank, Nat.le_zero.mp hm]
  | succ L ih =>
    cases m with
    | zero => simpa [unrank, List.replicate_succ] using ih (Nat.zero_le L)
    | succ m =>
      have hm' : m ≤ L := Nat.le_of_succ_le_succ hm
      simp [unrank, Nat.choose_pos hm', ih hm', List.replicate_succ]

theorem unrank_succ_shape {L m r : ℕ} (hr : r + 1 < L.choose m) :
    ∃ (pre : List Bool) (a b : ℕ), L = pre.length + 2 + a + b ∧
      unrank L m r = pre ++ true :: false :: (List.replicate a false ++ List.replicate b true) ∧
      unrank L m (r + 1)
        = pre ++ false :: true :: (List.replicate b true ++ List.replicate a false) := by
  have hlast : ∀ {L m}, m ≤ L → unrank L m (L.choose m - 1) = List.replicate (L - m) false ++ List.replicate m true := by
    intro L; induction L with
    | zero => intro m hm; simp [unrank, Nat.le_zero.mp hm]
    | succ L ih =>
      rintro (_ | m) hm
      · simpa [unrank, List.replicate_succ] using ih (Nat.zero_le L)
      · rcases Nat.lt_or_ge m L with hlt | hge
        · have hpos : 0 < L.choose (m + 1) := Nat.choose_pos hlt
          rw [unrank, if_neg (by rw [Nat.choose_succ_succ']; omega),
            show (L + 1).choose (m + 1) - 1 - L.choose m = L.choose (m + 1) - 1 by rw [Nat.choose_succ_succ']; omega,
            ih hlt, show L + 1 - (m + 1) = L - (m + 1) + 1 by omega]; rfl
        · obtain rfl : m = L := by omega
          simpa [unrank, List.replicate_succ] using ih le_rfl
  induction L generalizing m r with
  | zero => cases m <;> simp at hr
  | succ L ih =>
    cases m with
    | zero => simp at hr
    | succ m =>
      rw [Nat.choose_succ_succ'] at hr
      rcases Nat.lt_trichotomy (r + 1) (L.choose m) with hboth | hlast' | hneither
      · obtain ⟨pre, a, b, hlen, hthis, hnext⟩ := ih hboth
        exact ⟨true :: pre, a, b, by simp; omega, by rw [unrank, if_pos (by omega), hthis, List.cons_append],
          by rw [unrank, if_pos hboth, hnext, List.cons_append]⟩
      · have hmL : m + 1 ≤ L := by
          by_contra hcon; rw [Nat.choose_eq_zero_of_lt (by omega : L < m + 1)] at hr; omega
        refine ⟨[], L - m - 1, m, by simp; omega, ?_, ?_⟩
        · rw [unrank, if_pos (by omega), show r = L.choose m - 1 by omega, hlast (by omega),
            show L - m = L - m - 1 + 1 by omega]; rfl
        · rw [unrank, if_neg (by omega), hlast', Nat.sub_self, unrank_zero hmL, Nat.sub_sub]; rfl
      · obtain ⟨pre, a, b, hlen, hthis, hnext⟩ := ih (m := m + 1) (r := r - L.choose m) (by omega)
        exact ⟨false :: pre, a, b, by simp; omega, by rw [unrank, if_neg (by omega), hthis, List.cons_append],
          by rw [unrank, if_neg (by omega), show r + 1 - L.choose m = r - L.choose m + 1 by omega, hnext, List.cons_append]⟩

end ThreeSumApsp.Spec
