module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildValid

/-!
# WP-C (BuildNF): the comparator of the event sort

The machine sorts the event codes (`2 i`: left endpoint of chord `i`, `2 i + 1`: right endpoint)
with a comparator made of one walk-key comparison (`WalkKey.keyCmp`) and, at equal keys, one bit:
the **tie bit** `tieBit M L c` (the parity of the code, flipped when the walk edge of the position
goes down; `WalkKey.dirCode` computes the direction by one height test).

**Main result** `sorted_of_codeLe`: if the codes are sorted by `codeLe` (key, then tie bit), the
events are sorted by `BuildSort.EvLe` (key, then the cyclic tie rule), so `BuildNF.Input` holds
and the computed normal form is valid (`BuildNF.Input.isNF`).  The proof is the tie fact: equal
keys are the same walk position, the two chords attached there go east (the left-endpoint event)
and west (the right-endpoint event), and at a vertex whose leaving edge goes down the west chord's
event has the larger cyclic distance (`BuildOrder.tie_rule_down`), up: the east chord's
(`BuildOrder.tie_rule_up`).
-/

namespace Chazelle.Core.BuildNF

@[expose] public section

open Set List
open Chazelle.Chain (sideInArc sideKey_inj)
open BuildSort (Ev EvLe kap cycDist)
open BuildOrder (chordSet chordSet_mem chordSet_inj getD_mem)
open BuildRegions (eL eR crec kl kr)

variable {a b c i e o c' : ℕ} {E : List ℕ}

/-- **The tie bit** of an event code: its parity, flipped when the walk edge of its position goes
down. -/
noncomputable def tieBit (M : Model) (L : List (ℕ × ℕ × ℕ)) (c : ℕ) : ℕ :=
  if (M.wb (wposOf L c).edge).2 < (M.wa (wposOf L c).edge).2 then 1 - c % 2 else c % 2

/-- **The comparator of the event sort**: by key, then by tie bit. -/
def _root_.Chazelle.Core.Model.codeLe (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (c c' : ℕ) : Prop :=
  M.key Q (wposOf L c) < M.key Q (wposOf L c') ∨
    (M.key Q (wposOf L c) = M.key Q (wposOf L c') ∧ tieBit M L c ≤ tieBit M L c')

/-- The comparator is total. -/
theorem codeLe_total (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (c c' : ℕ) :
    M.codeLe Q L c c' ∨ M.codeLe Q L c' c := by
  grind [Core.Model.codeLe]

/-- The comparator is transitive. -/
theorem codeLe_trans (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ))
    (h1 : M.codeLe Q L a b) (h2 : M.codeLe Q L b c) : M.codeLe Q L a c := by
  grind [Core.Model.codeLe]

variable {M : Model} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)}

/-- The attachment of the position of an event code. -/
theorem attach_wposOf (hL : M.ChordTriplesOK Q L) (hc : c < 2 * L.length) :
    M.W.SideAttach (chordSet M Q L (c / 2)) (wposOf L c).edge (M.param Q (wposOf L c)) := by
  have_hi_2
  have hatt := hL.2.2.1 _ (getD_mem hi)
  unfold wposOf
  split_ifs
  · exact hatt.1
  · exact hatt.2

theorem wposOf_even (hc : c % 2 = 0) : wposOf L c = (crec L (c / 2)).lpos := by
  grind [wposOf]

theorem wposOf_odd (hc : c % 2 = 1) : wposOf L c = (crec L (c / 2)).rpos := by
  grind [wposOf]

theorem evOf_even (hc : c % 2 = 0) : evOf M Q L c = eL M Q L (c / 2) := by
  grind [evOf]

theorem evOf_odd (hc : c % 2 = 1) : evOf M Q L c = eR M Q L (c / 2) := by
  grind [evOf]

section
variable (hM : WalkAx M) (hL : M.ChordTriplesOK Q L)
include hM hL

/-- The left endpoint is left of the right endpoint (for a chord of a valid list). -/
theorem pos_lt' (hi : i < L.length) :
    (M.pos Q (crec L i).lpos).1 < (M.pos Q (crec L i).rpos).1 :=
  BuildOrder.endpoints hM (hL.1.2.1 (chordSet_mem hi)) (hL.2.2.1 _ (getD_mem hi))

/-- **The tie between a left-endpoint event and a right-endpoint event at one position.** -/
theorem tie_codes
    (he : e < 2 * L.length) (ho : o < 2 * L.length) (hee : e % 2 = 0) (hoo : o % 2 = 1)
    (_hij : e / 2 ≠ o / 2) (hpe : (wposOf L e).edge = (wposOf L o).edge)
    (hpt : M.param Q (wposOf L e) = M.param Q (wposOf L o)) :
    (M.wb (wposOf L e).edge).2 ≠ (M.wa (wposOf L e).edge).2 ∧
      ((M.wb (wposOf L e).edge).2 < (M.wa (wposOf L e).edge).2 →
        cycDist M.W.n (evOf M Q L e).2.1 (evOf M Q L e).2.2 <
          cycDist M.W.n (evOf M Q L o).2.1 (evOf M Q L o).2.2) ∧
      ((M.wa (wposOf L e).edge).2 < (M.wb (wposOf L e).edge).2 →
        cycDist M.W.n (evOf M Q L o).2.1 (evOf M Q L o).2.2 <
          cycDist M.W.n (evOf M Q L e).2.1 (evOf M Q L e).2.2) := by
  set i := e / 2
  set i' := o / 2
  have hi : i < L.length := by omega
  have hi' : i' < L.length := by omega
  have hattI := hL.2.2.1 _ (getD_mem hi)
  have hattI' := hL.2.2.1 _ (getD_mem hi')
  -- the common position
  set p := (crec L i).lp
  set t := M.param Q (crec L i).lpos
  have hAe : M.W.SideAttach (chordSet M Q L i) p t := hattI.1
  have hAw : M.W.SideAttach (chordSet M Q L i') p t := by
    have : M.W.SideAttach (chordSet M Q L i') (crec L i').rp (M.param Q (crec L i').rpos) :=
      hattI'.2
    grind [CRec.rpos, wposOf, CRec.lpos]
  -- directions
  have hptE : M.W.sidePt p t = M.pos Q (crec L i).lpos := rfl
  have hE : ∀ z ∈ chordSet M Q L i, (M.W.sidePt p t).1 ≤ z.1 := by
    rintro z ⟨-, hz, -⟩; grind [crec]
  have hptW : M.W.sidePt p t = M.pos Q (crec L i').rpos := by
    show M.W.sidePt p t = M.W.sidePt (crec L i').rp (M.param Q (crec L i').rpos)
    grind [CRec.rpos, wposOf, CRec.lpos]
  have hW : ∀ z ∈ chordSet M Q L i', z.1 ≤ (M.W.sidePt p t).1 := by
    rintro z ⟨-, -, hz⟩; grind [crec]
  -- the other ends
  have hBe' : M.W.sidePt (crec L i).rp (M.param Q (crec L i).rpos) ≠ M.W.sidePt p t := by
    intro h'
    have : M.pos Q (crec L i).rpos = M.pos Q (crec L i).lpos := h'
    grind [pos_lt']
  have hBw' : M.W.sidePt (crec L i').lp (M.param Q (crec L i').lpos) ≠ M.W.sidePt p t := by
    intro h'
    have : M.pos Q (crec L i').lpos = M.pos Q (crec L i').rpos := by rwa [← hptW]
    grind [pos_lt']
  obtain ⟨-, hhor, -⟩ := auto hM.tie_shape hL.1.2.1 (chordSet_mem hi) (chordSet_mem hi')
  have hkl : kl M Q L i = p + t := rfl
  have hkr' : kr M Q L i' = p + t := by
    show ((crec L i').rp) + M.param Q (crec L i').rpos = p + t
    grind [CRec.rpos, wposOf, CRec.lpos]
  rw [show (wposOf L e).edge = p by rw [wposOf_even hee]; rfl, show evOf M Q L e = (i, kl M Q L i, kr M Q L i) by rw [evOf_even hee]; rfl, show evOf M Q L o = (i', kr M Q L i', kl M Q L i') by grind [evOf_odd, eR]]
  refine ⟨hhor, fun hdown => ?_, fun hup => ?_⟩
  · obtain ⟨ht0, hlt⟩ := BuildOrder.tie_rule_down hM hL.1.2.1 hL.1.1 (chordSet_mem hi) (chordSet_mem hi')
      hAe hAw hE hW hdown hattI.2 hBe' hattI'.1 hBw'
    simp only
    rwa [hkl, hkr', ht0, add_zero]
  · obtain ⟨ht0, hlt⟩ := BuildOrder.tie_rule_up hM hL.1.2.1 hL.1.1 (chordSet_mem hi) (chordSet_mem hi')
      hAe hAw hE hW hup hattI.2 hBe' hattI'.1 hBw'
    simp only
    rwa [hkl, hkr', ht0, add_zero]

/-- **The comparator implies the event order** (for distinct codes of a valid chord list). -/
theorem evLe_of_codeLe
    (hc : c < 2 * L.length) (hc' : c' < 2 * L.length) (hne : c ≠ c')
    (hle : M.codeLe Q L c c') : EvLe M.W.n (evOf M Q L c) (evOf M Q L c') := by
  unfold Core.Model.codeLe at hle
  rw [key_wposOf, key_wposOf] at hle
  rcases hle with hlt | ⟨heq, htb⟩
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    have hA := attach_wposOf hL hc
    have hA' := attach_wposOf hL hc'
    obtain ⟨hpe⟩ := sideKey_inj hA.2.1 hA.2.2.1 hA'.2.1 hA'.2.2.1 (by rw [← Model.key, ← Model.key, key_wposOf, key_wposOf]; omega)
    have_hi_2
    have hi' : c' / 2 < L.length := by omega
    have hposeq : M.pos Q (wposOf L c) = M.pos Q (wposOf L c') := by
      grind [Model.pos]
    -- the two chords differ
    have hij : c / 2 ≠ c' / 2 := by
      grind [pos_lt', wposOf]
    have hadm : M.famOf Q L ⊆ M.Adm := hL.1.2.1
    -- the common position
    have hA'' : M.W.SideAttach (chordSet M Q L (c' / 2)) (wposOf L c).edge
        (M.param Q (wposOf L c)) := by grind
    have hsp : M.W.sidePt (wposOf L c).edge (M.param Q (wposOf L c)) = M.pos Q (wposOf L c) := rfl
    have hEast : ∀ d, d % 2 = 0 → ∀ z ∈ chordSet M Q L (d / 2), (M.pos Q (wposOf L d)).1 ≤ z.1 := by
      intro d hd z hz; rw [wposOf_even hd]; exact hz.2.1
    have hWest : ∀ d, d % 2 = 1 → ∀ z ∈ chordSet M Q L (d / 2), z.1 ≤ (M.pos Q (wposOf L d)).1 := by
      intro d hd z hz; rw [wposOf_odd hd]; exact hz.2.2
    have htbc' : tieBit M L c' = if (M.wb (wposOf L c).edge).2 < (M.wa (wposOf L c).edge).2
        then 1 - c' % 2 else c' % 2 := by grind [tieBit]
    rw [show tieBit M L c = if (M.wb (wposOf L c).edge).2 < (M.wa (wposOf L c).edge).2
        then 1 - c % 2 else c % 2 from rfl, htbc'] at htb
    rcases Nat.mod_two_eq_zero_or_one c with h0 | h0 <;>
      rcases Nat.mod_two_eq_zero_or_one c' with h1 | h1
    · exfalso
      apply hij
      refine chordSet_inj hL hi hi' (hM.attach_east_unique hadm (chordSet_mem hi) (chordSet_mem hi')
        hA hA'' ?_ ?_)
      all_goals grind
    · grind [tie_codes]
    · grind [tie_codes]
    · exfalso
      apply hij
      refine chordSet_inj hL hi hi' (hM.attach_west_unique hadm (chordSet_mem hi) (chordSet_mem hi')
        hA hA'' ?_ ?_)
      all_goals grind

/-- **Codes sorted by the comparator give events sorted by the tie rule.** -/
theorem sorted_of_codeLe
    (hperm : E.Perm (List.range (2 * L.length))) (hsort : E.Pairwise (M.codeLe Q L)) :
    (E.map (evOf M Q L)).Pairwise (EvLe M.W.n) := by
  rw [pairwise_map]
  refine (hsort.and (hperm.nodup_iff.2 nodup_range)).imp_of_mem fun {a b} ha hb hab => ?_
  grind [evLe_of_codeLe]

/-- **WP-C: the normal form computed from comparator-sorted event codes is valid.** -/
theorem isNF_of_codeLe
    (hperm : E.Perm (List.range (2 * L.length))) (hsort : E.Pairwise (M.codeLe Q L)) :
    M.IsNF Q (buildNF M Q L E) ∧
      (buildNF M Q L E).chords.map (fun r => (r.h, r.lp, r.rp)) = L ∧ (buildNF M Q L E).dec = [] :=
  Input.isNF ⟨hM, hL, hperm, sorted_of_codeLe hM hL hperm hsort⟩

end

/-- **The good-model form**: for a good model and a valid chord list of `Q`, sorting the event
codes by `codeLe` and building `buildNF` gives a valid normal form with the chords of the list. -/
theorem isNF_goodModel (hM : M.GoodModel) (hL : M.ChordTriplesOK Q L)
    (hperm : E.Perm (List.range (2 * L.length))) (hsort : E.Pairwise (M.codeLe Q L)) :
    M.IsNF Q (buildNF M Q L E) ∧
      (buildNF M Q L E).chords.map (fun r => (r.h, r.lp, r.rp)) = L ∧ (buildNF M Q L E).dec = [] :=
  isNF_of_codeLe (walkAx_of_goodModel hM) hL hperm hsort
