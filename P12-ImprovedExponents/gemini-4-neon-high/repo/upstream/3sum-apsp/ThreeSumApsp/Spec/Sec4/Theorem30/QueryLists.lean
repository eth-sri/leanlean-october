/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec4.BoxesFromLeaves
public import ThreeSumApsp.Sec4.Theorem30
public import ThreeSumApsp.Spec.Sec4.Theorem30.Cubes
public import ThreeSumApsp.Spec.Sec4.Theorem30.NineStrings

@[expose] public section

namespace ThreeSumApsp.Spec

def scatter : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: w, [] => x :: w
  | x :: w, d :: s => if x = 9 then d :: scatter w s else x :: scatter w (d :: s)

def lowList (m t : ℕ) (w : List ℕ) : List (List ℕ) := (nineStrs m (m - t + 1) m).map (scatter w)

def starRun : List ℕ → List ℕ
  | [] => []
  | d :: l => if d = 9 then 10 :: starRun l else d :: l

def boxesOf (m t : ℕ) (w : List ℕ) : List (List ℕ) :=
  (nineStrs m (m - t) (m - t)).map fun s => scatter w (starRun s)

def queryTerms (m t : ℕ) (encA encB : List ℤ) (stored : List ℕ → ℤ) (w : List ℕ) : List ℤ :=
  (lowList m t w).map (leafProduct encA encB) ++ (boxesOf m t w).map stored

theorem scatter_cons_of_ne {x : ℕ} (hx : x ≠ 9) (w s : List ℕ) :
    scatter (x :: w) s = x :: scatter w s := by
  cases s with
  | nil => cases w <;> rfl
  | cons d s => simp [scatter, hx]

theorem scatter_nine_cons (w : List ℕ) (d : ℕ) (s : List ℕ) :
    scatter (9 :: w) (d :: s) = d :: scatter w s := by simp [scatter]

theorem length_scatter (w s : List ℕ) : (scatter w s).length = w.length := by
  fun_induction scatter w s <;> simp_all

private theorem scatter_inj (w s s' : List ℕ) (hs : s.length = w.count 9)
    (hs' : s'.length = w.count 9) (h : scatter w s = scatter w s') : s = s' := by
  fun_induction scatter w s generalizing s' <;> cases s' <;> grind [scatter]

def starRunIf (flag : Bool) (s : List ℕ) : List ℕ := if flag then starRun s else s

theorem starRunIf_cons_of_ne {d : ℕ} (hd : d ≠ 9) (flag : Bool) (s : List ℕ) :
    starRunIf flag (d :: s) = d :: starRunIf false s := by cases flag <;> simp [starRunIf, starRun, hd]

theorem starRunIf_nine_cons (flag : Bool) (s : List ℕ) :
    starRunIf flag (9 :: s) = (if flag then 10 else 9) :: starRunIf flag s := by
  cases flag <;> simp [starRunIf, starRun]

private def Unreached (w u : List ℕ) (i : ℕ) : Prop :=
  w.getD i 0 = 9 ∧ ∀ j, w.getD j 0 = 9 → u.getD j 0 ≠ 9 → i < j

private theorem getD_scatter_starRun (w s : List ℕ) (hs : s.length = w.count 9) (i : ℕ) :
    (Unreached w (scatter w s) i → (scatter w (starRun s)).getD i 0 = 10) ∧
      (¬ Unreached w (scatter w s) i →
        (scatter w (starRun s)).getD i 0 = (scatter w s).getD i 0) := by
  have h0 : ∀ x y w u, Unreached (x :: w) (y :: u) 0 ↔ x = 9 ∧ y = 9 := fun x y w u => by
    rw [Unreached, ← Nat.and_forall_add_one]
    simp only [List.getD_cons_zero, lt_irrefl, Nat.zero_lt_succ, implies_true, and_true]; tauto
  have hS : ∀ x y w u i, Unreached (x :: w) (y :: u) (i + 1) ↔ (x = 9 → y = 9) ∧ Unreached w u i :=
    fun x y w u i => by
      rw [Unreached, Unreached, ← Nat.and_forall_add_one]
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.not_lt_zero, Nat.add_lt_add_iff_right]; tauto
  induction w generalizing s i with
  | nil => simp [scatter, Unreached]
  | cons x w ih =>
    by_cases hx : x = 9
    · subst hx; rw [List.count_cons_self] at hs
      obtain ⟨d, s, rfl⟩ := List.exists_cons_of_length_eq_add_one hs
      by_cases hd : d = 9
      · subst hd; rw [starRun, if_pos rfl, scatter_nine_cons, scatter_nine_cons]
        cases i with
        | zero => simp [h0]
        | succ i => simpa [hS] using ih s (by simpa using hs) i
      · rw [starRun, if_neg hd, scatter_nine_cons]
        exact ⟨fun h => absurd (h.2 0 rfl hd) (Nat.not_lt_zero i), fun _ => rfl⟩
    · rw [List.count_cons_of_ne hx] at hs
      rw [scatter_cons_of_ne hx, scatter_cons_of_ne hx]
      cases i with
      | zero => simp [h0, hx]
      | succ i => simpa [hS, hx] using ih s hs i

section

variable {L m t : ℕ} {η : OutStr L}

private theorem exists_leaf_scatter {s : List ℕ} (hlen : s.length = (digitsO η).count 9)
    (hdig : ∀ d ∈ s, d < 10) :
    ∃ τ : Leaf L, digitsT τ = scatter (digitsO η) s ∧ Leaf.Contributes τ η ∧
      (P0Levels τ).card = s.count 9 := by
  have hmem : ∀ w s d, d ∈ scatter w s → d ∈ w ∨ d ∈ s := fun w s d h => by
    fun_induction scatter w s <;> grind
  have hget : ∀ w s i, w.getD i 0 ≠ 9 → (scatter w s).getD i 0 = w.getD i 0 := fun w s i h => by
    fun_induction scatter w s generalizing i <;> cases i <;> simp_all
  have hcnt : ∀ w s, s.length = w.count 9 → (scatter w s).count 9 = s.count 9 := fun w s h => by
    fun_induction scatter w s <;> grind
  obtain ⟨τ, hτ⟩ := exists_digitsT (L := L) (scatter (digitsO η) s)
    (by rw [length_scatter, length_digitsO]) fun d hd => (hmem _ _ d hd).elim (digitsO_lt η d) (hdig d)
  refine ⟨τ, hτ, fun ℓ => ?_, by rw [card_P0Levels, hτ, hcnt _ _ hlen]⟩
  rw [contributes_iff, ← getD_digitsO, ← getD_digitsT, hτ]
  by_cases h9 : (digitsO η).getD ℓ 0 = 9
  · exact Or.inl h9
  · exact Or.inr (hget _ _ _ h9)

theorem exists_of_mem_lowList (hη : (innerSetO η).card = m) (l : List ℕ)
    (h : l ∈ lowList m t (digitsO η)) : ∃ τ ∈ lowLeaves m t η, digitsT τ = l := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨hlen, hdig, hlo, -⟩ := (mem_nineStrs s).mp hs
  obtain ⟨τ, hτ, hcontr, hcard⟩ := exists_leaf_scatter (hlen.trans (by rw [← card_innerSetO, hη])) hdig
  exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcontr, by rw [order, hcard]; omega⟩, hτ⟩

theorem length_lowList (ht : t ≤ m) (w : List ℕ) :
    (lowList m t w).length = ∑ d ∈ Finset.range t, alpha m d := by
  rw [lowList, List.length_map, length_nineStrs]
  refine Finset.sum_nbij' (fun f => m - f) (fun d => m - d) ?_ ?_ ?_ ?_
    fun f hf => by rw [alpha, Nat.choose_symm (Finset.mem_Icc.mp hf).2]
  all_goals simp only [Finset.mem_Icc, Finset.mem_range]; intro a ha; omega

theorem sum_lowList (ht : t ≤ m) (hη : (innerSetO η).card = m) (F : List ℕ → ℤ) :
    ((lowList m t (digitsO η)).map F).sum = ∑ τ ∈ lowLeaves m t η, F (digitsT τ) :=
  List.sum_map_eq_sum_of_length_eq_card _
    ((nineStrs_nodup _ _ _).map_on fun s hs s' hs' h => scatter_inj _ s s'
      (by rw [length_of_mem_nineStrs hs, ← card_innerSetO, hη])
      (by rw [length_of_mem_nineStrs hs', ← card_innerSetO, hη]) h)
    _ digitsT (digitsT_injective L) (exists_of_mem_lowList hη)
    ((length_lowList ht _).trans (lemma_28_counts m t ht η hη).1.symm) F

theorem exists_of_mem_boxesOf (ht : t ≤ m) (hη : (innerSetO η).card = m) (l : List ℕ)
    (h : l ∈ boxesOf m t (digitsO η)) : ∃ π ∈ (Vsets m t η).biUnion (BV η), digitsC π = l := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨hlen, hdig, hlo, hhi⟩ := (mem_nineStrs s).mp hs
  have hlen' : s.length = (digitsO η).count 9 := hlen.trans (by rw [← card_innerSetO, hη])
  obtain ⟨τ, hτ, hcontr, hcard⟩ := exists_leaf_scatter hlen' hdig
  refine ⟨starBelow η τ, starBelow_mem hcontr (by rw [order, hcard]; omega),
    digitsC_eq_of_getD _ (by rw [length_scatter, length_digitsO]) fun ℓ => ?_⟩
  have hunr : Unreached (digitsO η) (digitsT τ) ℓ ↔ ℓ ∈ FV (innerSetO η) (Zof (innerSetO η) τ) := by
    rw [Unreached, getD_digitsO_eq_nine, FV, Finset.mem_filter,
      forall_nine_digitsO η fun j => (digitsT τ).getD j 0 ≠ 9 → (ℓ : ℕ) < j]
    refine and_congr_right fun _ => ⟨fun h ℓ' hℓ' => ?_, fun h ℓ' hℓ' h9 => ?_⟩
    · obtain ⟨hQ, hZ⟩ := Finset.mem_sdiff.mp hℓ'
      exact h ℓ' hQ fun h9 => hZ (Finset.mem_filter.mpr ⟨hQ, by rwa [getD_digitsT, termIdx_eq_nine] at h9⟩)
    · exact h ℓ' (Finset.mem_sdiff.mpr ⟨hℓ', fun hZ => h9 (by rw [getD_digitsT, termIdx_eq_nine]; exact (Finset.mem_filter.mp hZ).2)⟩)
  obtain ⟨hstar, hterm⟩ := getD_scatter_starRun (digitsO η) s hlen' ℓ
  rw [← hτ, hunr] at hstar hterm
  rw [starBelow, Cube.starAt]
  split_ifs with h
  · exact hstar h
  · rw [hterm h, getD_digitsT, cubeIdx_term]

theorem length_boxesOf (ht : t ≤ m) (w : List ℕ) : (boxesOf m t w).length = alpha m t := by
  rw [boxesOf, List.length_map, length_nineStrs, Finset.Icc_self, Finset.sum_singleton, alpha,
    Nat.choose_symm ht, Nat.sub_sub_self ht]

theorem sum_boxesOf (ht : t ≤ m) (hη : (innerSetO η).card = m) (F : List ℕ → ℤ) :
    ((boxesOf m t (digitsO η)).map F).sum = ∑ π ∈ (Vsets m t η).biUnion (BV η), F (digitsC π) := by
  have hlen : ∀ s, (starRun s).length = s.length := fun s => by fun_induction starRun s <;> simp_all
  have hundo : ∀ {s}, 10 ∉ s → starsToNines (starRun s) = s := fun {s} h => by
    fun_induction starRun s with
    | case1 => rfl
    | case2 l ih => simp_all [starsToNines]
    | case3 d l hd => exact starsToNines_of_notMem h
  exact List.sum_map_eq_sum_of_length_eq_card _
    ((nineStrs_nodup _ _ _).map_on fun s hs s' hs' h => by
      have hrun := scatter_inj _ (starRun s) (starRun s')
        (by rw [hlen, length_of_mem_nineStrs hs, ← card_innerSetO, hη])
        (by rw [hlen, length_of_mem_nineStrs hs', ← card_innerSetO, hη]) h
      rw [← hundo (ten_notMem_of_mem_nineStrs hs), hrun, hundo (ten_notMem_of_mem_nineStrs hs')])
    _ digitsC (digitsC_injective L) (exists_of_mem_boxesOf ht hη)
    ((length_boxesOf ht _).trans (lemma_28_counts m t ht η hη).2.2.symm) F

end

theorem sum_queryTerms_storedD {L m t : ℕ} (ht : t ≤ m) (encA encB : Leaf L → ℤ) {η : OutStr L}
    (hη : (innerSetO η).card = m) :
    (queryTerms m t (arrT encA) (arrT encB) (storedD (arrT encA) (arrT encB)) (digitsO η)).sum
      = queryValue m t encA encB η := by
  rw [queryTerms, List.sum_append, queryValue, sum_lowList ht hη, sum_boxesOf ht hη,
    Finset.sum_biUnion (BV_pairwiseDisjoint η _)]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun τ _ => leafProduct_digitsT encA encB τ)
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [storedD, dpValueD_digitsC, card_starLevels])

end ThreeSumApsp.Spec
