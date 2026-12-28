module

public import Chazelle.Core.RestoreTValid

/-!
# WP-E, the candidate test on the RAM, part 12: the count test as a scan

The count test (`CountOK`) asks for two exit chords of the region attached strictly on each side
of the new chord.  An attached admissible chord record is attached exactly at its two ends
(`attach_key_cases`), so an exit chord is attached strictly inside the key interval `(k₁, k₂)` iff
one of the keys of its ends is (`SideHit`).  The exit chords of region `r` are the records listed
in its chord list (`RegionsOK`), distinct records being distinct chords; so the side counts are
the numbers of places `t` of the list whose record satisfies `SideHit` (`sideExits_ncard`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set
open Chazelle.Chain (sideInArc TouchesIn)

variable {i p r : ℕ}

open Classical in
/-- The number of places `t' < t` satisfying `p`. -/
noncomputable def cntP (p : ℕ → Prop) (t : ℕ) : ℕ := ((Finset.range t).filter p).card

open Classical in
theorem cntP_succ (p : ℕ → Prop) (t : ℕ) :
    cntP p (t + 1) = cntP p t + (if p t then 1 else 0) := by
  unfold cntP
  rw [Finset.range_add_one, Finset.filter_insert]
  grind

variable {M : Model} {P : Polygon} {N : NF}

/-- The exit chord record `i` has an end with key strictly inside `(k₁, k₂)`. -/
def SideHit (M : Model) (P : Polygon) (N : NF) (k₁ k₂ : ℝ) (i : ℕ) : Prop :=
  sideInArc k₁ k₂ (M.key P.sheared (N.chord i).lpos) ∨
    sideInArc k₁ k₂ (M.key P.sheared (N.chord i).rpos)

section
variable (hGM : M.GoodModel) (hNF : M.IsNF P.sheared N)
include hGM hNF

/-- **The attachments of a record** are its ends (by key). -/
theorem record_attach (hi : i < N.nChords)
 {t : ℝ} (h : M.W.SideAttach ((N.chord i).toSet M P.sheared) p t) :
    p + t = M.key P.sheared (N.chord i).lpos ∨ p + t = M.key P.sheared (N.chord i).rpos := by
  have hM := walkAx_of_goodModel hGM
  have hat := hNF.2.2.1 i hi
  exact attach_key_cases hM (hNF.1.2.1 (chord_toSet_mem' hi)) hat.1 hat.2 (by
      intro h'
      have := endpoints_lt hM (hNF.1.2.1 (chord_toSet_mem' hi)) hat
      have e : M.pos P.sheared (N.chord i).lpos = M.pos P.sheared (N.chord i).rpos := h'
      grind) h

/-- **An exit chord record is attached inside `(k₁, k₂)` iff one of its ends is.** -/
theorem attach_side_iff (hi : i < N.nChords)
    (k₁ k₂ : ℝ) :
    (∃ p t, M.W.SideAttach ((N.chord i).toSet M P.sheared) p t ∧ sideInArc k₁ k₂ (p + t)) ↔
      SideHit M P N k₁ k₂ i := by
  have hat := hNF.2.2.1 i hi
  constructor
  · grind [SideHit, record_attach]
  · rintro (h | h)
    · exact ⟨_, _, hat.1, h⟩
    · exact ⟨_, _, hat.2, h⟩

/-- **The side counts are the numbers of places of the region's chord list** satisfying
`SideHit`. -/
theorem sideExits_ncard {reg : ℕ → Set Point}
    (hregs : M.NFRegs P.sheared N reg) (hr : r < N.nRegions) (k₁ k₂ : ℝ) :
    (sideExits M (N.F M P.sheared) (reg r) k₁ k₂).ncard =
      cntP (fun t => SideHit M P N k₁ k₂ (N.chordAt r t)) (N.region r).chords.length := by
  obtain ⟨-, -, -, hRok⟩ := hregs
  obtain ⟨hlist, hnd, -⟩ := hRok r hr
  set L := (N.region r).chords with hL
  -- the chords of the side are the images of the places
  rw [show sideExits M (N.F M P.sheared) (reg r) k₁ k₂ =
      (fun t => (N.chord (N.chordAt r t)).toSet M P.sheared) ''
        {t | t < L.length ∧ SideHit M P N k₁ k₂ (N.chordAt r t)} by
      ext c
      constructor
      · rintro ⟨⟨hcF, htouch⟩, p⟩
        obtain ⟨i, hi, rfl⟩ := mem_F_iff hcF
        obtain ⟨t', ht'⟩ := List.getElem_of_mem (show i ∈ L by grind)
        have hat : N.chordAt r t' = i := by
          grind [Core.NF.chordAt]
        grind [attach_side_iff]
      · rintro ⟨t', ⟨ht'⟩, rfl⟩
        grind [NF.chord, Merge.exitsIn, NF.nChords, attach_side_iff, sideExits, NF.F, Core.NF.chordAt], (show Set.InjOn (fun t => (N.chord (N.chordAt r t)).toSet M P.sheared)
      {t | t < L.length ∧ SideHit M P N k₁ k₂ (N.chordAt r t)} by
      rintro t₁ ⟨h₁, -⟩ t₂ ⟨h₂, -⟩ heq
      have hij := hNF.2.1 _ _ (by grind [Core.NF.chordAt]) (by grind [Core.NF.chordAt]) heq
      grind [Core.NF.chordAt]).ncard_image]
  classical
  unfold cntP
  rw [← Set.ncard_coe_finset]
  congr 1
  grind
