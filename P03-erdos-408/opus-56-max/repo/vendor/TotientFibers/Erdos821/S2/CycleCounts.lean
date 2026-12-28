module

public import Erdos821.S2.CycleBlocks
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! Counting cycles on a prescribed support by fixing their first address. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

variable {α : Type*} [Fintype α] [DecidableEq α]

variable (B : Finset α)

def cyclesOn : Finset (Equiv.Perm α) :=
  Finset.univ.filter (fun c => c.IsCycle ∧ c.support = B)

section
variable (x : α)

def tailOrders  :=
  (B.erase x).toList.permutations.toFinset

lemma anchoredCycle_properties (hx : x ∈ B)
    (hB : 2 ≤ B.card) (l) (hl : l ∈ tailOrders B x) :
    (x :: l).Nodup ∧ 2 ≤ (x :: l).length ∧
      (x :: l).formPerm.IsCycle ∧ (x :: l).formPerm.support = B ∧
      (x :: l).formPerm.toList x = x :: l := by
  obtain ⟨hn, hxl, hs, hlen⟩ := show l.Nodup ∧ x ∉ l ∧ l.toFinset = B.erase x ∧ l.length = B.card - 1 by
      have hp := List.mem_permutations.mp (List.mem_toFinset.mp hl)
      have hs : l.toFinset = B.erase x := by
        ext y
        simpa  using
          hp.mem_iff
      refine ⟨hp.nodup_iff.mpr (B.erase x).nodup_toList, ?_, hs, ?_⟩
      · intro hxl
        have hxm : x ∈ l.toFinset := List.mem_toFinset.mpr hxl
        grind
      · rw [hp.length_eq, Finset.length_toList, Finset.card_erase_of_mem hx]
  have hn' : (x :: l).Nodup := by grind
  have hlen' : 2 ≤ (x :: l).length := by grind
  refine ⟨hn', hlen', List.isCycle_formPerm hn' hlen', ?_, ?_⟩
  · rw [List.support_formPerm_of_nodup _ hn', show (x :: l).toFinset = B by simp only [List.toFinset_cons, hs, Finset.insert_erase hx]]
    grind
  · simpa using Equiv.Perm.toList_formPerm_nontrivial (x :: l) hlen' hn'

end

/-- There are (|B|-1)! cycles with prescribed support B. -/
theorem cyclesOn_card (hB : 2 ≤ B.card) :
    (cyclesOn B).card = (B.card - 1).factorial := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  rw [← show (tailOrders B x).image (fun l => (x :: l).formPerm) = cyclesOn B by
      ext c
      constructor
      · intro hc
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
        have hp := anchoredCycle_properties B x hx hB l hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1, hp.2.2.2.1⟩
      · intro hc
        obtain ⟨_, hcyc, hs⟩ := Finset.mem_filter.mp hc
        have hx' : x ∈ c.support := by grind
        cases heq : c.toList x with
        | nil =>
          have := Equiv.Perm.toList_eq_nil_iff.mp heq
          grind
        | cons y l =>
          have hy : y = x := by
            simpa only [heq, List.getElem_cons_zero] using c.toList_getElem_zero x hx'
          subst y
          have hnodup : (x :: l).Nodup := by simpa only [heq] using c.nodup_toList x
          have hl : l ∈ tailOrders B x := by
            apply List.mem_toFinset.mpr
            apply List.mem_permutations.mpr
            apply List.perm_of_nodup_nodup_toFinset_eq (by grind) (B.erase x).nodup_toList
            simpa  using by
                rw [← show insert x l.toFinset = B by simpa only [heq, List.toFinset_cons] using (show (c.toList x).toFinset = B by
                    rw [← hs]
                    ext y
                    simp only [List.mem_toFinset, Equiv.Perm.mem_toList_iff]
                    constructor
                    · rintro ⟨hxy, _⟩
                      exact hxy.mem_support_iff.mp hx'
                    · intro hy
                      exact ⟨hcyc.sameCycle (Equiv.Perm.mem_support.mp hx')
                        (Equiv.Perm.mem_support.mp hy), hx'⟩)]
                simp only [Finset.erase_insert_eq_erase]
                exact (Finset.erase_eq_of_notMem (by simpa using by grind)).symm
          have hcform : (x :: l).formPerm = c := by
            rw [← heq, Equiv.Perm.formPerm_toList, hcyc.cycleOf_eq (Equiv.Perm.mem_support.mp hx')]
          grind,
    Finset.card_image_of_injOn (by
        intro l hl l' hl' h
        have h1 := (anchoredCycle_properties B x hx hB l hl).2.2.2.2
        have h2 := (anchoredCycle_properties B x hx hB l' hl').2.2.2.2
        grind)]
  unfold tailOrders
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (B.erase x).nodup_toList),
    List.length_permutations, Finset.length_toList, Finset.card_erase_of_mem hx]
