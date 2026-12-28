module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseMathRec

/-!
# Down phase, math (H-R1): region records of `buildNF`, continued

* `regArcs_facts`: the arcs of region `r` are arcs of `reg r`, sorted by start key, complete;
* `chordPos_eq`: chord positions with equal keys are equal (distinct heights);
* `chordPos_ne`: the two ends of a chord record have distinct keys;
* `atVtx_iff`: `DrvR.atVtx` tests that a chord position is at a walk vertex;
* `partner_spec`: `DrvR.partner` returns the other end of an exit chord record of `r`.
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set
open Chazelle.Chain (sideInArc TouchesIn)
open DownHost
open BuildNF (buildNF)
open DrvR (ivB qE atVtx)

variable {x x' : WPos} {i r : ℕ}

variable {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}

/-! ## Chord positions -/

section

variable {M : Model} {N : NF}

section
variable (hN : M.IsNF Q N)
include hN

/-- **Chord positions with the same key are equal** (distinct heights). -/
theorem chordPos_eq (hdh : Q.DistinctHeights)
    (hx : ChordPos N x) (hx' : ChordPos N x') (hk : M.key Q x = M.key Q x') : x = x' := by
  obtain ⟨i, hi, hxi⟩ := hx
  obtain ⟨i', hi', hxi'⟩ := hx'
  obtain ⟨-, hA, ek, eh, hh, hy⟩ := chordPos_attach hN hi hxi
  obtain ⟨-, hA', ek', eh', hh', hy'⟩ := auto chordPos_attach
  rw [ek, ek'] at hk
  obtain ⟨he⟩ := key_inj hA.2.1 hA.2.2.1 hA'.2.1 hA'.2.2.1 hk
  have hhh : (N.chord i).h = (N.chord i').h := by
    by_contra hne; exact auto hdh _ _ hh hh' hne
  grind [CRec.rpos, CRec.lpos]

/-- **The two ends of a chord record have distinct keys.** -/
theorem chordPos_ne (hM : WalkAx M) (hi : i < N.nChords) :
    M.key Q (N.chord i).lpos ≠ M.key Q (N.chord i).rpos := by
  intro hk
  obtain ⟨hmem, hA, ek, -⟩ := chordPos_attach hN hi (Or.inl rfl)
  obtain ⟨-, hA', ek', -⟩ := chordPos_attach hN hi (Or.inr rfl)
  rw [ek, ek'] at hk
  obtain ⟨he⟩ := key_inj hA.2.1 hA.2.2.1 hA'.2.1 hA'.2.2.1 hk
  have hP : M.pos Q (N.chord i).lpos = M.pos Q (N.chord i).rpos := by
    unfold Model.pos; grind
  obtain ⟨a, b, hab, hcab, -⟩ := hM.ends _ (hN.1.2.1 hmem)
  have ha : a ∈ (N.chord i).toSet M Q := by rw [hcab]; exact Geometry.left_mem_segment _ _
  have hb : b ∈ (N.chord i).toSet M Q := by rw [hcab]; exact Geometry.right_mem_segment _ _
  unfold CRec.toSet at ha hb
  grind [Visibility.hseg]

end

end

/-- **`DrvR.atVtx` tests that a chord position is at a walk vertex** (distinct heights). -/
theorem atVtx_iff {N : NF} (hN : Q.interiorModel.IsNF Q N) (hdh : Q.DistinctHeights)
    {li : Bool} (hli : li = true ↔ Q.LeftInside) (hx : ChordPos N x) :
    atVtx li Q.n x = true ↔
      Q.interiorModel.key Q x = ⌊Q.interiorModel.key Q x⌋₊ := by
  obtain ⟨i, hi, hxi⟩ := hx
  obtain ⟨-, hA, ek, eh, hh, hy⟩ := auto chordPos_attach
  have hp := walk_n Q ▸ hA.1
  have hW : Q.interiorModel.W = Q.interiorWalk := rfl
  rw [ek, floor_add hA.2.1 hA.2.2.1]
  unfold atVtx
  rw [decide_eq_true_iff, eh, Nat.add_sub_cancel]
  constructor
  · grind [Model.wa, Polygon.n, ivB, Polygon.vtx, Model.param, Polygon.interiorWalk]
  · intro h
    rw [show Q.interiorModel.param Q x = 0 by linarith, Chazelle.Chain.sidePt_zero, hW, walk_vtx hli hp] at hy
    by_contra hne
    exact hdh _ _ hh (ivB_lt li hp) hne hy.symm

/-- **`DrvR.partner` returns the other end of an exit chord record** attached at `x`. -/
theorem partner_spec {N : NF}
    (hxc : ∃ i ∈ (N.region r).chords, x = (N.chord i).lpos ∨ x = (N.chord i).rpos) :
    ∃ i ∈ (N.region r).chords,
      (x = (N.chord i).lpos ∧ N.partner r x = (N.chord i).rpos) ∨
        (x = (N.chord i).rpos ∧ N.partner r x = (N.chord i).lpos) := by
  grind [Core.NF.partner]

/-! ## The arcs of a region record -/

/-- **The arcs of region `r` of `buildNF`**: arcs of `reg r`, sorted by start key, complete. -/
theorem regArcs_facts (hQ : Q.Simple) (hL : Q.interiorModel.ChordTriplesOK Q L)
    (hperm : E.Perm (List.range (2 * L.length)))
    (hsort : E.Pairwise (Q.interiorModel.codeLe Q L)) (hK : 0 < L.length)
    {reg : ℕ → Set Point}
    (hregs : Q.interiorModel.NFRegs Q (buildNF Q.interiorModel Q L E) reg)
    (hr : r < (buildNF Q.interiorModel Q L E).nRegions) :
    let N := buildNF Q.interiorModel Q L E
    let as := (N.region r).arcs
    (∀ t, t < as.length → as.getD t 0 < N.arcs.length ∧
      Q.interiorModel.IsArc (N.F Q.interiorModel Q) (reg r)
        (Q.interiorModel.key Q (N.arc (as.getD t 0)).s)
        (Q.interiorModel.key Q (N.arc (as.getD t 0)).e)) ∧
    (∀ t t', t < t' → t' < as.length →
      Q.interiorModel.key Q (N.arc (as.getD t 0)).s <
        Q.interiorModel.key Q (N.arc (as.getD t' 0)).s) ∧
    (∀ a b, Q.interiorModel.IsArc (N.F Q.interiorModel Q) (reg r) a b →
      ∃ t, t < as.length ∧ Q.interiorModel.key Q (N.arc (as.getD t 0)).s = a ∧
        Q.interiorModel.key Q (N.arc (as.getD t 0)).e = b) := by
  intro N as
  obtain ⟨-, -, ⟨hA1, hA2, hA3, hA4⟩, -⟩ := hregs
  have hN := auto isNF_build
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, hseq⟩, -⟩ := hN
  have hsorted : as.Pairwise (· < ·) := region_arcs_sorted hK (by grind [NF.nRegions, buildNF])
  have hget : ∀ t ht, as.getD t 0 = as[t]'ht := by grind
  have hmem : ∀ t, t < as.length → as.getD t 0 < N.arcs.length ∧
      (N.arc (as.getD t 0)).reg = r := by
    intro t ht
    rw [hget t ht]
    exact (hA4 r hr _).1 (List.getElem_mem ht)
  refine ⟨fun t ht => ?_, fun t t' htt ht' => ?_, fun a b hab => ?_⟩
  · obtain ⟨hj, hreg⟩ := hmem t ht
    have := (hA1 _ hj).2
    rw [hreg] at this
    exact ⟨hj, this⟩
  · obtain ⟨hj'⟩ := hmem t' ht'
    have hlt : as.getD t 0 < as.getD t' 0 := by
      rwd [hget, hget t' ht']
      exact auto List.pairwise_iff_getElem.1 hsorted t t'
    have hle : Q.interiorModel.key Q (N.arc (as.getD t 0)).s ≤
        Q.interiorModel.key Q (N.arc (as.getD t' 0)).s := by
      simpa [DownDrv.buildNF_seq] using List.pairwise_iff_getElem.1 hseq (as.getD t 0) (as.getD t' 0)
          (by grind [buildNF])
          (by grind [buildNF]) hlt
    grind
  · obtain ⟨j, hj⟩ := hA3 r hr a b hab
    obtain ⟨t⟩ := List.getElem_of_mem (show j ∈ as by grind)
    grind
