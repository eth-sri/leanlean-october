module

public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Contracts
public import ThreeSumApsp.Sec3.Theorem21a.ChanHe.FromNumbers
public import ThreeSumApsp.Spec.Sec3.Problems

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

def bitOf (V β : ℕ) (x : ℤ) : ℤ := if (lab V x).testBit β then 1 else 0
def bitRow (Λ z : ℕ) : List ℤ := (List.range Λ).map fun β => if z.testBit β then 1 else 0

@[simp] theorem length_bitRow (Λ z : ℕ) : (bitRow Λ z).length = Λ := by simp [bitRow]

theorem bitTable_append (V Λ : ℕ) (L : List ℤ) (x : ℤ) :
    bitTable V Λ (L ++ [x]) = bitTable V Λ L ++ bitRow Λ (lab V x) := by
  simp [bitTable, bitRow, List.flatMap_append]

theorem length_bitTable (V Λ : ℕ) (L : List ℤ) : (bitTable V Λ L).length = L.length * Λ := by
  induction L with
  | nil => simp [bitTable]
  | cons _ _ ih => simp [bitTable, ih, Nat.succ_mul, Nat.add_comm]

theorem getD_bitTable (V Λ : ℕ) (L : List ℤ) {i β : ℕ} (hi : i < L.length) (hβ : β < Λ) :
    (bitTable V Λ L).getD (i * Λ + β) 0 = bitOf V β (L.getD i 0) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    change (bitRow Λ (lab V x) ++ bitTable V Λ L).getD _ 0 = _
    cases i with
    | zero => rw [List.getD_append _ _ _ _ (by simpa)]; simp [bitRow, List.getD_eq_getElem?_getD, hβ, bitOf]
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [length_bitRow, Nat.succ_mul]; omega), length_bitRow,
        show (i + 1) * Λ + β - Λ = i * Λ + β by rw [Nat.succ_mul]; omega, ih (by simpa using hi), List.getD_cons_succ]

theorem pickList_eq (V Λ : ℕ) {β β' : ℕ} (hβ : β < Λ) (hβ' : β' < Λ) (b b' two : ℤ) (L : List ℤ) :
    pickList Λ β β' b b' two L (bitTable V Λ L) =
      L.filter fun x => decide (bitOf V β x = b ∧ (two = 0 ∨ bitOf V β' x = b')) := by
  have hL : L = (List.range L.length).map fun i => L.getD i 0 :=
    List.ext_getElem (by simp) fun i h1 _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  conv_rhs => rw [hL, List.filter_map]
  unfold pickList; congr 1
  exact List.filter_congr fun i hi => by
    have hi' := List.mem_range.1 hi
    rw [getD_bitTable V Λ L hi' hβ, getD_bitTable V Λ L hi' hβ']; rfl

private theorem bitOf_iff (V β : ℕ) (x : ℤ) (v : Bool) : bitOf V β x = (if v then 1 else 0) ↔ (lab V x).testBit β = v := by
  unfold bitOf; cases v <;> cases (lab V x).testBit β <;> simp

theorem pick_splitA (V Λ : ℕ) {β β' : ℕ} (hβ : β < Λ) (hβ' : β' < Λ) (v : Bool) (b' : ℤ) {L : List ℤ} (hL : L.Nodup) :
    (pickList Λ β β' (if v then 1 else 0) b' 0 L (bitTable V Λ L)).Nodup ∧
      (pickList Λ β β' (if v then 1 else 0) b' 0 L (bitTable V Λ L)).toFinset = splitA V β v L.toFinset := by
  rw [pickList_eq V Λ hβ hβ']; exact ⟨hL.filter _, by ext x; simp [splitA, bitOf_iff]⟩

theorem pick_splitB (V Λ : ℕ) {β β' : ℕ} (hβ : β < Λ) (hβ' : β' < Λ) (v w : Bool) {L : List ℤ} (hL : L.Nodup) :
    (pickList Λ β β' (if !v then 1 else 0) (if w then 1 else 0) 1 L (bitTable V Λ L)).Nodup ∧
      (pickList Λ β β' (if !v then 1 else 0) (if w then 1 else 0) 1 L (bitTable V Λ L)).toFinset =
        splitB V β β' v w L.toFinset := by
  rw [pickList_eq V Λ hβ hβ']
  exact ⟨hL.filter _, by ext x; simp only [List.toFinset_filter, Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq, bitOf_iff, splitB]; simp⟩

theorem length_pickList_le (Λ β β' : ℕ) (b b' two : ℤ) (L BT : List ℤ) :
    (pickList Λ β β' b b' two L BT).length ≤ L.length := by
  unfold pickList; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)

structure Values (n : ℕ) (X D C : List ℤ) : Prop where
  nodup : D.Nodup
  values : D.toFinset = univ.image (vecOf n X)
  counts : C = D.map fun a => ((#{i : Fin n | vecOf n X i = a} : ℕ) : ℤ)

theorem Values.of_perm {n : ℕ} {X Ls D : List ℤ} (hX : X.length = n) (hp : Ls.Perm X)
    (hD : D.Nodup) (hv : D.toFinset = Ls.toFinset) :
    Values n X D (D.map fun a => (Ls.count a : ℤ)) := by
  have hof : X = List.ofFn (vecOf n X) :=
    List.ext_getElem (by simp [hX]) fun _ h1 _ => by simp [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  refine ⟨hD, ?_, List.map_congr_left fun a _ => by rw [hp.count_eq]; conv_lhs => rw [hof]; rw [List.count_ofFn]⟩
  rw [hv, List.toFinset_eq_of_perm _ _ hp]; conv_lhs => rw [hof]
  ext a; simp [List.mem_ofFn]

theorem Values.length_le {n : ℕ} {X D C : List ℤ} (h : Values n X D C) : D.length ≤ n := by
  rw [← List.toFinset_card_of_nodup h.nodup, h.values]; exact card_image_univ_le _

theorem Values.twice {n : ℕ} {X D C : List ℤ} (h : Values n X D C) :
    (twiceList D C).Nodup ∧ (twiceList D C).toFinset = twiceSet (vecOf n X) := by
  have hfilter : twiceList D C =
      (D.filter fun a => decide (a ≠ 0 ∧ 2 ≤ #{i : Fin n | vecOf n X i = a})).map (2 * ·) := by
    unfold twiceList; rw [h.counts, ← List.map_prod_left_eq_zip, List.filter_map, List.map_map]
    congr 1; exact List.filter_congr fun a _ => by simp only [Function.comp, decide_eq_decide]; exact and_congr_right fun _ => by norm_cast
  rw [hfilter]
  refine ⟨(h.nodup.filter _).map fun _ _ hab => by simpa using hab, ?_⟩
  have hmem : ∀ a : ℤ, a ∈ D ↔ a ∈ univ.image (vecOf n X) := fun a => by rw [← h.values, List.mem_toFinset]
  ext y; simp [twiceSet, hmem]

theorem length_twiceList_le (D C : List ℤ) : (twiceList D C).length ≤ D.length := by
  unfold twiceList; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp [List.length_zip])

theorem Values.zeroThree {n : ℕ} {X D C : List ℤ} (h : Values n X D C) :
    (∃ q ∈ D.zip C, q.1 = 0 ∧ 3 ≤ q.2) ↔ 3 ≤ #{i : Fin n | vecOf n X i = 0} := by
  rw [h.counts, ← List.map_prod_left_eq_zip]
  constructor
  · rintro ⟨_, hq, h0, h3⟩; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hq; simp at h0 h3; subst h0; exact_mod_cast h3
  · intro h3
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 (by omega : (#{i : Fin n | vecOf n X i = 0}) ≠ 0)
    have h0 : (0 : ℤ) ∈ D := by rw [← List.mem_toFinset, h.values]; exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
    exact ⟨_, List.mem_map.2 ⟨0, h0, rfl⟩, rfl, Int.ofNat_le.2 h3⟩

end Light.Sec3.ChanHe
