module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoSpec
public import Chazelle.Core.SweepEvOrgM

/-!
# The sweep RAM (WP-D), answers: endpoint queries at the top of `C₂` (`TopCountSpec`)

**`topCount : TopCountSpec`**: at most two endpoint queries of a normal form `N₂` of the model of
`C₂` have the top of `C₂` as origin.  The origin of an even query is the left end of its chord, of
an odd one the right end; a horizontal chord of the domain is determined by its height and one end
(`hchord_right_eq`, `hchord_left_eq`), and the chord sets of a normal form are distinct, so two
queries of the same parity with the same origin are equal (`endOrigin_inj`).
-/

namespace Chazelle.Core.SweepIo

open Set
open Chazelle.Chain (IsHChordIn)
@[expose] public section

variable {D : Set Point} {y a b b' a' : ℝ} {Q : Polygon} {N : NF} {k j j' : ℕ}

section
variable (h : IsHChordIn D y a b)
include h

/-- A horizontal chord of a domain is determined by its height and its left end. -/
theorem hchord_right_eq
    (h' : IsHChordIn D y a b') : b = b' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h.right_not (h'.open_mem b h.lt hlt)
  · exact h'.right_not (h.open_mem b' h'.lt hlt)

/-- A horizontal chord of a domain is determined by its height and its right end. -/
theorem hchord_left_eq
    (h' : IsHChordIn D y a' b) : a = a' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.left_not (h.open_mem a' hlt h'.lt)
  · exact h.left_not (h'.open_mem a hlt h.lt)

end

/-- The chord records of a normal form of a chain model are augmented chords. -/
theorem chord_aug {C : Chain} (hN : C.model.IsNF Q N)
    (hk : k < N.nChords) :
    ∃ y a b, IsHChordIn C.dom y a b ∧ (N.chord k).toSet C.model Q = Visibility.hseg y a b ∧
      Merge.lend ((N.chord k).toSet C.model Q) = (a, y) ∧
      Merge.rend ((N.chord k).toSet C.model Q) = (b, y) := by
  obtain ⟨y, a, b, hH, -, heq⟩ :=
    Merge.augChords_spec (show _ ∈ C.augChords from hN.1.2.1 (by
      refine_chord
      grind))
  grind

/-- Two endpoint queries of the same parity with the same origin are equal. -/
theorem endOrigin_inj {J : Merge.Junction}
    (hN : J.right.model.IsNF Q N) (hj : j < 2 * N.nChords)
    (hj' : j' < 2 * N.nChords) (hp : j % 2 = j' % 2)
    (h : J.endOrigin Q N j = J.endOrigin Q N j') : j = j' := by
  obtain ⟨y⟩ := auto chord_aug hN (k := j / 2)
  obtain ⟨y'⟩ := auto chord_aug hN (k := j' / 2)
  have := auto hN.2.1 _ _ _ _ (show (N.chord (j / 2)).toSet J.right.model Q =
      (N.chord (j' / 2)).toSet J.right.model Q by
      grind [Merge.Junction.endOrigin, hchord_left_eq, hchord_right_eq])
  omega

/-- **At most two endpoint queries start at the top of `C₂`.** -/
theorem topCount : TopCountSpec := by
  intro P J N₂ _ _ hN
  classical
  set l := (List.range (2 * N₂.nChords)).filter
    (fun j => decide (J.endOrigin P.sheared N₂ j = J.right.top)) with hl
  have hnd : l.Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hmem : ∀ j ∈ l.toFinset, j < 2 * N₂.nChords ∧ J.endOrigin P.sheared N₂ j = J.right.top := by
    intro j hj
    rw [List.mem_toFinset, hl, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
    omega
  calc l.toFinset.card ≤ (Finset.range 2).card :=
        Finset.card_le_card_of_injOn (fun j => j % 2)
          (fun j _ => by grind)
          (fun j hj j' hj' h => by
            grind [endOrigin_inj])
    _ = 2 := Finset.card_range 2
