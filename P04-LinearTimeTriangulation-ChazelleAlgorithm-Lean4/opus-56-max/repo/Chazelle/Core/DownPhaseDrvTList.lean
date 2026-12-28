module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvTPiece
public import Chazelle.Core.NFBuildValid
public import Chazelle.Core.DownPhaseMathLevel
public import Chazelle.Core.DownPhaseMathCount

/-!
# Down-phase transition (D2), part 4: the filtered chord list

For the canonical normal form `N` of the top chain `C` of `Q = Qof P`, the RAM filter outputs
`transL li n c₀ (triplesOf N)`: the kept triples (`keepT`), mapped (`trT`).  Then:

* `famOf_transL`: its chords are exactly the pieces `Trans.pieces Q (N.F …)` (T-R1);
* `chordTriplesOK_transL`: it is a valid chord list of the interior model (distinct, attached,
  admissible chords; T-R2);
* `transL_length_le`: it is not longer than the chord list of `N`, and `ncard_F`: the family
  of `N` has as many chords as `N` has records;
* **`trans_math`**: with the transition theorem (`Trans.transition`) and Lemma 2.3 for the top
  chain (`DownMath.trans_count`): (I1) degree `≤ 4`, (I2) weight `≤ 2^(⌈βp⌉+12)`, and the count
  bound of `DownMath.cnt_trans`.
-/

namespace Chazelle.Core.DrvT

@[expose] public section

open Set
open Chazelle.Chain (IsHChordIn)
open Chazelle.Visibility (hseg)

/-- The triples `(h, lp, rp)` of the chord records of a normal form. -/
def _root_.Chazelle.Core.NF.triplesOf (N : NF) : List (ℕ × ℕ × ℕ) := N.chords.map fun r => (r.h, r.lp, r.rp)

/-- **The output of the filter.** -/
def transL (li : Bool) (n c₀ : ℕ) (L₀ : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (L₀.filter (keepT li n c₀)).map (trT n c₀)

theorem transL_length_le (li : Bool) (n c₀ : ℕ) (L₀ : List (ℕ × ℕ × ℕ)) :
    (transL li n c₀ L₀).length ≤ L₀.length := by
  grind [transL]

/-- The chords of the computed normal form are the chords of the list. -/
theorem F_buildNF (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) :
    (BuildNF.buildNF M Q L E).F M Q = M.famOf Q L := by
  ext c
  simp only [NF.F, BuildNF.buildNF, List.mem_map, List.mem_range, Core.Model.famOf]
  constructor
  · rintro ⟨r, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨_, BuildOrder.getD_mem hi, rfl⟩
  · rintro_x
    unfold BuildNF.chordRec
    rw_getD
    rfl

/-- **Two chords of a domain containing the same nondegenerate segment are equal.** -/
theorem chord_eq_of_sub {D : Set Point} {y₁ a₁ b₁ y₂ a₂ b₂ y a b : ℝ}
    (h₁ : IsHChordIn D y₁ a₁ b₁) (h₂ : IsHChordIn D y₂ a₂ b₂) (hab : a < b)
    (s₁ : hseg y a b ⊆ hseg y₁ a₁ b₁) (s₂ : hseg y a b ⊆ hseg y₂ a₂ b₂) :
    hseg y₁ a₁ b₁ = hseg y₂ a₂ b₂ := by
  obtain ⟨ey₁⟩ := hseg_sub hab.le s₁
  have hm : (((a + b) / 2, y) : Point) ∈ hseg y a b := ⟨rfl, by linarith, by linarith⟩
  rcases Chazelle.Chain.hchordIn_inter h₁ h₂ (s₁ hm) (s₂ hm) with ⟨e1⟩ | ⟨hp, -⟩
  all_goals grind

variable {P : Polygon} {C : Chain} {N : NF}

/-- The record of a triple has the chord and attachment of the record. -/
theorem recOf_triple (M : Model) (Q : Polygon) (r : CRec) :
    (recOf (r.h, r.lp, r.rp)).toSet M Q = r.toSet M Q := rfl

/-- **The records of a valid chain normal form.** -/
theorem triples_props {Q : Polygon} (hN : C.model.IsNF Q N) {x : ℕ × ℕ × ℕ}
    (hx : x ∈ N.triplesOf) :
    x.1 < Q.n ∧ (recOf x).toSet C.model Q ∈ C.model.Adm ∧
      (recOf x).Attached C.model Q ∧
      (recOf x).toSet C.model Q ∈ N.F C.model Q := by
  obtain ⟨hFam, -, hatt, reg, -, -, -, -, -, hh, -⟩ := hN
  unfold Core.NF.triplesOf at hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  have hci : N.chord i = N.chords[i] := by
    grind [NF.chord]
  refine ⟨?_, hFam.2.1 ⟨_, List.getElem_mem hi, rfl⟩, ?_, ⟨_, List.getElem_mem hi, rfl⟩⟩
  · have := hh i hi; grind
  · have := hatt i hi; rw [hci] at this; exact this

/-- The chain chords of the records are pairwise distinct. -/
theorem nodup_triples_toSet {Q : Polygon} (hN : C.model.IsNF Q N) :
    (N.triplesOf.map fun x => (recOf x).toSet C.model Q).Nodup := by
  obtain ⟨-, hdist, -⟩ := hN
  unfold Core.NF.triplesOf
  rw [List.map_map, List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [List.getElem_map, Function.comp] at hij
  have := hdist i.1 j.1 (by grind [NF.nChords])
    (by grind [NF.nChords]) (by rwa [show N.chord i.1 = N.chords[i.1]'(by grind) by
                                    grind [NF.chord], show N.chord j.1 = N.chords[j.1]'(by grind) by
                                    grind [NF.chord]])
  omega

/-- **The number of chords** of a valid normal form is its number of records. -/
theorem ncard_F {M : Model} {Q : Polygon} {N : NF}
    (hdist : ∀ i i', i < N.nChords → i' < N.nChords →
      (N.chord i).toSet M Q = (N.chord i').toSet M Q → i = i') :
    (N.F M Q).ncard = N.chords.length := by
  rw [show N.F M Q = {c | c ∈ N.chords.map fun r => r.toSet M Q} by
      grind [NF.F], show {c | c ∈ N.chords.map fun r => r.toSet M Q} =
      ((N.chords.map fun r => r.toSet M Q).toFinset) by
    ext c; simp, Set.ncard_coe_finset, List.toFinset_card_of_nodup (by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      grind [NF.chord, NF.nChords]), List.length_map]

section filt

variable {Q : Polygon}
variable (hQ : Q.Simple) (T : Trans.Top Q C) (hD : Trans.DistinctH Q) {li : Bool}
  (hli : li = true ↔ Q.LeftInside)
include hQ T hD hli

set_option hygiene false

local macro "unfold_transL" : tactic => `(tactic| (
    unfold transL at hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'))

section
variable (hN : C.model.IsNF Q N)
include hN

/-- **(T-R1) The chords of the filtered list are the pieces.** -/
theorem famOf_transL :
    Q.interiorModel.famOf Q (transL li Q.n (c0 C li) N.triplesOf) =
      Trans.pieces Q (N.F C.model Q) := by
  have_hmn_2
  ext d
  constructor
  · rintro ⟨x', hx', rfl⟩
    unfold_transL
    obtain ⟨hxm, hk⟩ := List.mem_filter.1 hx
    obtain ⟨h1, h2, h3, h4⟩ := triples_props hN hxm
    obtain ⟨hA, hsub, -⟩ := auto rec_kept
    exact ⟨hA, _, h4, hsub⟩
  · rintro ⟨hdA, c, ⟨r, hr, rfl⟩, hdc⟩
    have hxm : (r.h, r.lp, r.rp) ∈ N.triplesOf := auto List.mem_map.2
    obtain ⟨h1, h2, h3, -⟩ := triples_props hN hxm
    rw [← recOf_triple] at hdc
    cases hk : keepT li Q.n (c0 C li) (r.h, r.lp, r.rp) with
    | false => exact (auto rec_dropped).elim
    | true =>
      obtain ⟨hA, hsub, -⟩ := auto rec_kept
      obtain ⟨y, a, b, hch, -, hcab⟩ := h2
      rw [hcab] at hsub hdc
      refine ⟨_, ?_, auto Trans.one_piece hQ T (hD C.m 0 (by omega) (by omega) (by omega))⟩
      grind [transL]

/-- **(T-R2) The filtered list is a valid chord list of the interior model.** -/
theorem chordTriplesOK_transL
    (hFam : Q.interiorModel.ChordFamily Q (Trans.pieces Q (N.F C.model Q))) :
    Q.interiorModel.ChordTriplesOK Q (transL li Q.n (c0 C li) N.triplesOf) := by
  refine_script_2
  · have := auto famOf_transL
    unfold Core.Model.famOf at this
    grind
  · unfold transL
    rw [List.map_map]
    refine List.Nodup.map_on (fun x hx x' hx' hxx => ?_)
      ((List.Nodup.of_map _ (nodup_triples_toSet hN)).filter _)
    obtain ⟨hxm, hk⟩ := List.mem_filter.1 hx
    obtain ⟨hxm', hk'⟩ := List.mem_filter.1 hx'
    obtain ⟨h1, h2, h3, -⟩ := triples_props hN hxm
    obtain ⟨h1', h2', h3', -⟩ := triples_props hN hxm'
    obtain ⟨hA, hsub, -⟩ := rec_kept hQ T hD hli h1 h2 h3 hk
    obtain ⟨hA', hsub', -⟩ := auto rec_kept
    simp only [Function.comp] at hxx
    rw [hxx] at hsub
    obtain ⟨y, a, b, hch, -, hcab⟩ := h2
    obtain ⟨y', a', b', hch', -, hcab'⟩ := h2'
    obtain ⟨y'', a'', b'', hch'', hd⟩ := hA'
    rw [hd] at hsub hsub'
    rw [hcab] at hsub
    rw [hcab'] at hsub'
    have heq := chord_eq_of_sub hch hch' hch''.lt hsub hsub'
    refine List.inj_on_of_nodup_map (nodup_triples_toSet hN) hxm hxm' ?_
    grind
  · intro x' hx'
    unfold_transL
    obtain ⟨hxm, hk⟩ := List.mem_filter.1 hx
    obtain ⟨h1, h2, h3, -⟩ := triples_props hN hxm
    exact (auto rec_kept).2.2
  · intro x' hx'
    unfold_transL
    obtain ⟨hxm, -⟩ := List.mem_filter.1 hx
    exact (triples_props hN hxm).1

end

end filt

/-! ## The math of the transition -/

/-- **The math of the transition**: from the canonical normal form of the top chain, the
filtered list is a valid interior chord list whose family has degree `≤ 4` and weight
`≤ 2^(⌈βp⌉+12)`, with at most as many chords as the normal form, which satisfies the count of
Lemma 2.3. -/
theorem trans_math (hG : P.GoodEnv) (hC : TopChain P C)
    (hN : IsCanonicalNF C.model P.sheared N (topGran P.n) 4) {li : Bool}
    (hli : li = true ↔ P.sheared.LeftInside) :
    P.sheared.interiorModel.ChordTriplesOK P.sheared (transL li P.n (c0 C li) N.triplesOf) ∧
      P.sheared.interiorModel.DegLe
        (P.sheared.interiorModel.famOf P.sheared (transL li P.n (c0 C li) N.triplesOf)) 4 ∧
      P.sheared.interiorModel.Semigranular
        (P.sheared.interiorModel.famOf P.sheared (transL li P.n (c0 C li) N.triplesOf))
        (2 ^ (Cost.ceilBeta (topGrade P.n) + 12)) ∧
      (transL li P.n (c0 C li) N.triplesOf).length ≤ (N.F C.model P.sheared).ncard ∧
      (N.F C.model P.sheared).ncard * (gradeGran (topGrade P.n) + 1) ≤
        840 * (2 * (P.n - 1) + 1) := by
  have_hQ
  have_hn
  have T : Trans.Top P.sheared C := ⟨hC.1, hC.2.1, by rw [hn]; exact hC.2.2⟩
  have hD : Trans.DistinctH P.sheared := (goodShear_epsOf hG.2).2.1
  obtain ⟨hNF, hdeg, hgran, hdec⟩ := hN
  obtain ⟨hFam, hdegP, hwtP, -⟩ := Trans.transition hQ T hD (by rw [hC.1]; exact hNF.1) hgran.1 hdeg
  have hfam := auto famOf_transL
  rw [← hn]
  refine ⟨auto chordTriplesOK_transL, by grind, ?_, ?_, ?_⟩
  · rw [hfam]
    intro U hU
    refine (hwtP U hU).trans ?_
    have := DownStep.gamma1_le (topGrade P.n)
    grind
  · rw [ncard_F hNF.2.1]
    have := transL_length_le li P.sheared.n (c0 C li) N.triplesOf
    unfold Core.NF.triplesOf at this; rw [List.length_map] at this
    exact this
  · have := DownMath.trans_count (by rw [hC.1]; omega) ⟨hNF, hdeg, hgran, hdec⟩
    rw [hn]
    unfold topGran at this
    have hm : C.m = P.n - 1 := by have := hC.2.2; omega
    omega
