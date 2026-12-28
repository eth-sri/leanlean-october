module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStepL3
public import Chazelle.Core.SweepEvLoopStartM

/-!
# The sweep (WP-D), stage 3: label lists (Task L1)

* `stp_addLs_all`: appending labels to a list without repetitions drawn from a set of at most four
  labels keeps every label;
* `stp_mem_full`: a full list without repetitions inside a set of at most four labels holds all of it;
* `stp_curLab_eq`: the label set of a key is the image of its label list.
-/

namespace Chazelle.Core.SweepEv

open Set Programs Sweep

@[expose] public section

variable {U : Finset ℕ} {x i : ℕ} {c : Config}

theorem addLs_append' (l a b : List ℕ) : addLs l (a ++ b) = addLs (addLs l a) b := by
  grind [addLs]

/-- **A full list inside a set of at most four labels holds all of it.** -/
theorem stp_mem_full {l : List ℕ} (hnd : l.Nodup) (hl : l.length = 4)
    (hU : ∀ x ∈ l, x ∈ U) (hc : U.card ≤ 4) (hx : x ∈ U) : x ∈ l := by
  classical
  have hcard : l.toFinset.card = 4 := by rw [List.toFinset_card_of_nodup hnd, hl]
  rw [← auto Finset.eq_of_subset_of_card_le fun y hy => hU y (List.mem_toFinset.1 hy)] at hx
  exact List.mem_toFinset.1 hx

/-- **Appending labels from a set of at most four** keeps every label. -/
theorem stp_addLs_all (hc : U.card ≤ 4) :
    ∀ vs l, l.Nodup → l.length ≤ 4 → (∀ x ∈ l, x ∈ U) → (∀ x ∈ vs, x ∈ U) →
      (addLs l vs).Nodup ∧ (addLs l vs).length ≤ 4 ∧ (∀ x ∈ addLs l vs, x ∈ U) ∧
        (∀ x ∈ l, x ∈ addLs l vs) ∧ (∀ x ∈ vs, x ∈ addLs l vs) := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil =>
    grind [addLs]
  | append_singleton vs v ih =>
    intro l hnd hl hU hV
    obtain ⟨h1, h2, h3, h4, h5⟩ := auto ih l
    rw [addLs_append']
    have hvU : v ∈ U := by grind
    set l' := addLs l vs with hl'
    rw [show addLs l' [v] = addL l' v from rfl]
    refine ⟨addL_nodup h1 v, addL_length_le h2 v, fun x hx => ?_, fun x hx => mem_addL_of_mem (h4 x hx),
      fun x hx => ?_⟩
    · rcases mem_addL hx with h | h
      all_goals grind
    · rcases List.mem_append.1 hx with h | h
      · exact mem_addL_of_mem (h5 x h)
      · rw [List.mem_singleton] at h
        subst h
        unfold addL
        split_ifs with hif
        all_goals grind [stp_mem_full]

/-- **The label set of a key** is the image of its label list. -/
theorem stp_curLab_eq {P : Polygon} {J : Merge.Junction} {N₂ : NF}
    (h4 : c.nreg kN ≤ 4) :
    curLab P J N₂ c = regOf J.right.model P.sheared N₂ '' {l | l ∈ c.lblOf kN kL} := by
  unfold curLab labSet
  congr 1
  ext l
  simp only [mem_ofPred_eq, Config.lblOf, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨0, by grind⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
  grind

/-- The registers of a label list are its entries. -/
theorem stp_mem_lblOf (hi : i < c.nreg kN) (h4 : c.nreg kN ≤ 4) :
    c.nreg (kL + i) ∈ c.lblOf kN kL := by
  grind [Config.lblOf]
