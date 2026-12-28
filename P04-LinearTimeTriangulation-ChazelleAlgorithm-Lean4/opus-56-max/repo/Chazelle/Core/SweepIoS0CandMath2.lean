module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoS0CandMath

/-!
# The sweep RAM (WP-D), answers: stop and table candidates of a side-0 query (mathematics, 2)

* `cut_key`: an attachment of a chord of `F₂⁺` on the `C₁` part is a key of the event log
  (`LogOK`: no cut strictly between two keys or after the last one);
* `stopRecs_unique`, `logRecs_unique`: the record lists in memory are determined by the memory;
* `stop_cand`, `tab_cand`: the stop records and the regular table entries give candidate
  origins (`CandAt`) at their positions, attached at cuts;
* `valid_iff`: the regular origins (on `C₂`, neither the shared vertex nor the top) by their
  normalised walk positions.
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Set
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Sweep WalkEmbed

@[expose] public section

/-! ## Cuts are log keys -/

variable {p A i j : ℕ} {t : ℝ} {rs rs' : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {Q : Polygon} {N : NF}

theorem gW_lt (J : Merge.Junction) : (gW J : ℝ) < J.whole.model.W.n := by
  rw [cm_n]
  have := tpos_lt J.whole J.m₁
  exact_mod_cast (by omega : 6 + J.whole.tpos J.m₁ < 2 * J.whole.m + 7)

/-- **An attachment of a chord of `F₂⁺` on the `C₁` part is a key of the event log.** -/
theorem cut_key (J : Merge.Junction) {S₂ : Set (Set Point)} {es : List (ℕ × ℝ × Set (Set Point))}
    (hL : LogOK J S₂ es) {e : Set Point} (he : e ∈ J.F₂plus S₂)
    (hA : J.whole.model.W.SideAttach e p t) (hst : (Lst J) ≤ J.oW (p + t)) :
    ∃ i, i < es.length ∧ (es.getD i (0, 0, ∅)).1 = p ∧ (es.getD i (0, 0, ∅)).2.1 = t := by
  obtain ⟨hne, hmem, hhead, hsort, hgap, hlast, -⟩ := hL
  set n := J.whole.model.W.n with hn
  set x := p + t with hx
  have ht0 := hA.2.1
  have ht1 := hA.2.2.1
  have hx0 : 0 ≤ x := by positivity
  have hxn : x < n := by
    have : (p : ℝ) + 1 ≤ n := by exact_mod_cast hA.1
    linarith
  have hlen := List.length_pos_iff.2 hne
  -- keys of the log
  let K : ℕ → ℝ := fun i => (es.getD i (0, 0, ∅)).1 + (es.getD i (0, 0, ∅)).2.1
  have hget : ∀ i hi, es.getD i (0, 0, ∅) = es[i] := by grind
  set i := Nat.findGreatest (fun i => J.oW (K i) ≤ J.oW x) (es.length - 1) with hi
  have hiP : J.oW (K i) ≤ J.oW x := Nat.findGreatest_spec (P := fun i => J.oW (K i) ≤ J.oW x)
    (Nat.zero_le _) (by
      have h := hhead (es.getD 0 (0, 0, ∅)) (by
        rw [hget 0 hlen, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]; rfl)
      grind)
  have hil : i < es.length := by
    have : i ≤ es.length - 1 := Nat.findGreatest_le _
    omega
  have hKi := hmem _ ((show ∀ i, i < es.length → es.getD i (0, 0, ∅) ∈ es by grind) i hil)
  obtain ⟨h1⟩ := key_split hKi.2.1 hKi.2.2.1 ht0 ht1 (auto off_inj (by positivity) (gW_lt J) _ (by
        have : ((es.getD i (0, 0, ∅)).1 : ℝ) + 1 ≤ n := by exact_mod_cast hKi.1
        grind) hx0 hxn (show J.oW (K i) = J.oW x by
        rcases hiP.lt_or_eq with hlt | h
        · exfalso
          by_cases hnext : i + 1 < es.length
          · have hnot :=
              Nat.findGreatest_is_greatest (P := fun i => J.oW (K i) ≤ J.oW x)
                (n := es.length - 1) (k := i + 1) (by omega) (by omega)
            exact auto hgap i hnext x ⟨e, he, p, t, hA, rfl⟩
          · have hlast' : es.getLast? = some (es.getD i (0, 0, ∅)) := by
              rw [List.getLast?_eq_getElem?, hget i hil, show es.length - 1 = i by omega, List.getElem?_eq_getElem hil]
            exact (hlast _ (by omega) x ⟨e, he, p, t, hA, rfl⟩ hx0 hxn) ⟨hlt, off_lt hxn (by positivity)⟩
        omega))
  grind

/-! ## Records in memory -/

theorem stopRecs_unique {m : ℕ → ℕ}
    (h : StopRecsAt m A rs) (h' : StopRecsAt m A rs') (hl : rs.length = rs'.length) : rs = rs' := by
  apply List.ext_getElem hl
  intro i hi hi'
  obtain ⟨a1⟩ := h i hi
  obtain ⟨b1⟩ := h' i hi'
  grind

section
variable (J : Merge.Junction)

/-- The key of a log record in the event log. -/
theorem logOf_getD (Q : Polygon) (N : NF)
    {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} (hi : i < ls.length) :
    ((logOf J Q N ls).getD i (0, 0, ∅)).1 = (ls.getD i (0, 0, 0, 0, 0, 0, 0)).1 ∧
      ((logOf J Q N ls).getD i (0, 0, ∅)).2.1 = J.whole.model.param Q
        ⟨(ls.getD i (0, 0, 0, 0, 0, 0, 0)).1, (ls.getD i (0, 0, 0, 0, 0, 0, 0)).2.1⟩ := by
  grind [logOf]

/-! ## The candidates of the stops and the table -/

/-- **A stop record gives a candidate origin** at its position, attached at a log key. -/
theorem stop_cand
    (hN : J.right.model.IsNF Q N)
    (hS : StopsOK J (N.F J.right.model Q) (stopsOf J Q N rs))
    {r : ℕ × ℕ × ℕ × ℕ × ℕ} (hr : r ∈ rs) (hkind : r.2.2.1 ≤ 2)
    (hk : r.2.2.1 = 1 → r.2.2.2.1 < N.nChords) :
    CandAt J (stopOrig J Q N r.2.2.1 r.2.2.2.1 r.2.2.2.2) (dirOf r.2.2.2.2)
        (J.whole.model.W.sidePt r.1 (J.whole.model.param Q ⟨r.1, r.2.1⟩)) ∧
      J.stopSet Q N r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∈ J.F₂plus (N.F J.right.model Q) ∧
      J.whole.model.W.SideAttach (J.stopSet Q N r.2.2.1 r.2.2.2.1 r.2.2.2.2) r.1
        (J.whole.model.param Q ⟨r.1, r.2.1⟩) ∧
      (Lst J) ≤ J.oW (r.1 + J.whole.model.param Q ⟨r.1, r.2.1⟩) := by
  obtain ⟨hF, -, hA, hL⟩ := hS.1 _ (show (r.1, J.whole.model.param Q ⟨r.1, r.2.1⟩,
      J.stopSet Q N r.2.2.1 r.2.2.2.1 r.2.2.2.2) ∈ stopsOf J Q N rs by
      grind [stopsOf])
  obtain ⟨n1, n2⟩ := stopOrig_not_dom J hN (b := r.2.2.2.2) hk
  refine ⟨⟨n2, n1, ?_⟩, hF, hA, hL⟩
  rw [← stopSet_eq]; exact hA.2.2.2.1

/-- **A regular table entry gives a candidate origin** at its position, attached at a log key. -/
theorem tab_cand {T : ℕ → Option (ℕ × ℝ)}
    (hT : TabOK J Q N T) (hj : j < 2 * N.nChords) (hon : J.endOrigin Q N j ∈ J.right.set)
    (hsh : J.endOrigin Q N j ≠ J.shared) (htop : J.endOrigin Q N j ≠ J.right.top)
 (hTj : T j = some (p, t)) :
    CandAt J (J.endOrigin Q N j) (endDir j) (J.whole.model.W.sidePt p t) ∧
      J.whole.shoot (J.endOrigin Q N j) (endDir j) ∈ J.F₂plus (N.F J.right.model Q) ∧
      J.whole.model.W.SideAttach (J.whole.shoot (J.endOrigin Q N j) (endDir j)) p t ∧
      (Lst J) ≤ J.oW (p + t) := by
  obtain ⟨hfree, hm⟩ := auto hT j
  rw [hTj] at hm
  obtain ⟨hA, hpt, hL⟩ := hm
  obtain ⟨n1, n2⟩ := right_not_dom J hon
  refine ⟨⟨n2, n1, ?_⟩, ?_, hA, hL⟩
  · exact ⟨1, zero_le_one, le_rfl, by grind⟩
  · left
    have hk : j / 2 < N.nChords := by omega
    have hc := chord_mem_F (M := J.right.model) (Q := Q) hk
    grind [endDir, Merge.Junction.fusion, Merge.Junction.endOrigin]

/-! ## Regular origins by their positions -/

/-- **The regular origins**: on `C₂`, neither the shared vertex nor the top, by a normalised walk
position of the model of `C₂`. -/
theorem valid_iff (hP : J.right.P.Simple) (Q : Polygon) {x : WPos}
    (hx : x.edge < J.right.model.W.n) (h0 : 0 ≤ J.right.model.param Q x)
    (h1 : J.right.model.param Q x < 1)
    (hnorm : x.hgt = 0 ↔ J.right.model.param Q x = 0) :
    (J.right.model.pos Q x ∈ J.right.set ∧ J.right.model.pos Q x ≠ J.shared ∧
        J.right.model.pos Q x ≠ J.right.top) ↔
      (6 ≤ x.edge ∧ x.edge ≤ 2 * J.right.m + 5 ∧
        (x.hgt ≠ 0 ∨ (x.edge ≠ 6 ∧ x.edge ≠ 6 + J.right.tpos 0 ∧
          x.edge ≠ 6 + midT J.right))) := by
  have hmem := auto pos_mem_set_iff J.right
  have hsh := auto atEnd_iff J.right hP (Or.inl rfl) Q
  have htop := auto atTop_iff J.right hP Q
  rw [Merge.Junction.right_vertex_zero] at hsh
  grind
