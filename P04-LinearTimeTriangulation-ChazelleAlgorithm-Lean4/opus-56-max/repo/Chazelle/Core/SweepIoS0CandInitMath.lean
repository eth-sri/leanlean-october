module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoS0CandAux
public import Chazelle.Core.SweepIoCand1G
public import Chazelle.Core.SweepEvShot

/-!
# The sweep RAM (WP-D), answers: the slot table of the side-0 candidates (mathematics)

* `iniLogKey`, `search_exact`: the binary search in the log (`lsPr`) is downward closed, and its
  answer is the index of a log record with the key of the target;
* `attach_idx`: an attachment of a chord of `F₂⁺` on the `C₁` part at a stored position is a
  log record;
* `SlotVal`, `slotOK_store`: a slot written with a candidate origin keeps the table good;
* `endPos_facts`, `stopPos`, `stop_slot`, `tab_slot`: the origin positions of the stop records
  and the regular table entries.
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Set SweepRam WalkEmbed Sweep SweepEv

@[expose] public section

/-! ## The search in the log -/

variable {m : ℕ → ℕ} {AL j G e B t s h a E k kind b : ℕ} {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
  {P : Polygon} {J : Merge.Junction} {N : NF} {S₂ : Set (Set Point)}

/-- The key of a log record in memory. -/
theorem iniLogKey (P : Polygon) (J : Merge.Junction) (N : NF)
 (hrec : LogRecsAt m AL ls)
    (hj : j < ls.length) :
    J.whole.model.key P.sheared ⟨m (AL + 7 * j), m (AL + 7 * j + 1)⟩ =
      (((logOf J P.sheared N ls).getD j (0, 0, ∅)).1) +
        ((logOf J P.sheared N ls).getD j (0, 0, ∅)).2.1 := by
  obtain ⟨a1, a2, -⟩ := hrec j hj
  grind [Model.key, logOf]

/-- **The search in the log**: `lsPr` is downward closed, and an answer of the search is the
index of a log record whose key is the target's. -/
theorem search_exact
    (hG : G = gW J)
    (hrec : LogRecsAt m AL ls) (hLog : LogOK J S₂ (logOf J P.sheared N ls)) (x : WPos) :
    (∀ a b, a ≤ b → b < ls.length → lsPr P J m AL G x b → lsPr P J m AL G x a) ∧
    ∀ i, i < ls.length → m (AL + 7 * i) = x.edge →
      J.whole.model.param P.sheared (logPos m AL i) = J.whole.model.param P.sheared x →
      ∀ t, (∀ j, j < t → lsPr P J m AL G x j) →
        (∀ j, t ≤ j → j < ls.length → ¬ lsPr P J m AL G x j) → t = i := by
  obtain ⟨-, -, -, hsort, -⟩ := hLog
  set es := logOf J P.sheared N ls with hes
  have hpr : ∀ j, j < ls.length → (lsPr P J m AL G x j ↔
      J.oW ((es.getD j (0, 0, ∅)).1 + (es.getD j (0, 0, ∅)).2.1) <
        J.oW (J.whole.model.key P.sheared x)) := by
    grind [lsPr, iniLogKey, Merge.Junction.oW]
  have hlt : ∀ a b, a < b → b < ls.length →
      J.oW ((es.getD a (0, 0, ∅)).1 + (es.getD a (0, 0, ∅)).2.1) <
        J.oW ((es.getD b (0, 0, ∅)).1 + (es.getD b (0, 0, ∅)).2.1) := by
    intro a b hab hb
    have ha' : a < es.length := by grind [logOf]
    have hb' : b < es.length := by grind [logOf]
    rw [auto List.getD_eq_getElem, auto List.getD_eq_getElem]
    exact auto List.pairwise_iff_getElem.1 hsort a b
  refine ⟨fun a b hab hb h => ?_, fun i hi he hp t h1 h2 => ?_⟩
  · rcases hab.lt_or_eq with hab | rfl
    all_goals grind
  grind [lsPr, iniLogKey, Model.key, logPos]

/-- **An attachment at a stored position is a log record.** -/
theorem attach_idx
    (hrec : LogRecsAt m AL ls) (hLog : LogOK J S₂ (logOf J P.sheared N ls)) {e : Set Point}
    (he : e ∈ J.F₂plus S₂) {x : WPos}
    (hA : J.whole.model.W.SideAttach e x.edge (J.whole.model.param P.sheared x))
    (hst : (Lst J) ≤ J.oW (x.edge + J.whole.model.param P.sheared x)) :
    ∃ i, i < ls.length ∧ m (AL + 7 * i) = x.edge ∧
      J.whole.model.param P.sheared (logPos m AL i) =
        J.whole.model.param P.sheared x := by
  obtain ⟨i, hi, h1⟩ := auto cut_key J
  rw [show (logOf J P.sheared N ls).length = ls.length by unfold logOf; simp] at hi
  obtain ⟨l1⟩ := logOf_getD J P.sheared N hi
  obtain ⟨a1, a2, -⟩ := hrec i hi
  grind [logPos]

/-! ## Slots -/

/-- **The content of a good flagged slot**: a proper position of the model of `C₂` whose point is
a candidate origin for `w` in the direction of the slot. -/
def SlotVal (P : Polygon) (J : Merge.Junction) (u : WPos) (s : ℕ) (w : Point) : Prop :=
  u.edge < J.right.model.W.n ∧ J.right.model.ProperPos P.sheared P.n u ∧
    CandAt J (J.right.model.pos P.sheared u) (dS s) w

/-- The memory after writing the slot `(t, s)` with `(1, e, h)`. -/
def slotW (m : ℕ → ℕ) (B t s e h : ℕ) : ℕ → ℕ :=
  upd (upd (upd m (slotA B t s) 1) (slotA B t s + 1) e) (slotA B t s + 2) h

theorem slotW_other (ha : a < slotA B t s ∨ slotA B t s + 2 < a) :
    slotW m B t s e h a = m a := by
  unfold slotW
  grind

theorem slotW_flag : slotW m B t s e h (slotA B t s) = 1 := by
  unfold slotW
  grind

/-- **Writing a slot with a candidate origin keeps the slots good.** -/
theorem slotOK_store
    (hsep : AL + 7 * E ≤ B) (ht : t < E) (hs : s ≤ 1)
    (hok : ∀ i, i < E → ∀ s', s' ≤ 1 → SlotOK P J m B AL i s')
    (hv : SlotVal P J ⟨e, h⟩ s (logPt P J m AL t)) :
    ∀ i, i < E → ∀ s', s' ≤ 1 → SlotOK P J (slotW m B t s e h) B AL i s' := by
  intro i hi s' hs'
  have hL : ∀ j, j < E → logPt P J (slotW m B t s e h) AL j = logPt P J m AL j := by
    grind [logPt, slotW_other, logPos]
  by_cases hit : i = t ∧ s' = s
  · obtain ⟨rfl, rfl⟩ := hit
    unfold SlotOK
    rw [slotW_flag, show slotW m B i s' e h (slotA B i s' + 1) = e by
        unfold slotW; grind, show slotW m B i s' e h (slotA B i s' + 2) = h by
        unfold slotW; grind, hL i hi]
    exact ⟨le_rfl, fun _ => hv⟩
  · have g : ∀ d, d < 3 → slotW m B t s e h (slotA B i s' + d) = m (slotA B i s' + d) :=
      fun d hd => auto slotW_other
    unfold SlotOK
    rwd [show slotW m B t s e h (slotA B i s') = m (slotA B i s') by
        simpa using auto g 0, g, g, hL i hi]
    exact hok i hi s' hs'

/-! ## Origin positions -/

/-- **The normalised end position of a chord** of `N₂`: a proper position of the model of `C₂`
whose point is the endpoint origin `2 k + s`. -/
theorem endPos_facts
    (hN : J.right.model.IsNF P.sheared N) (hk : k < N.nChords) (hs : s ≤ 1) :
    (endPos N k s).edge < J.right.model.W.n ∧
      J.right.model.ProperPos P.sheared P.n
        ⟨(endPos N k s).edge, nhgt J.right.model P.sheared (endPos N k s)⟩ ∧
      J.right.model.pos P.sheared
        ⟨(endPos N k s).edge, nhgt J.right.model P.sheared (endPos N k s)⟩ =
        J.endOrigin P.sheared N (2 * k + s) ∧
      (nhgt J.right.model P.sheared (endPos N k s) = 0 ↔
        J.right.model.param P.sheared
          ⟨(endPos N k s).edge, nhgt J.right.model P.sheared (endPos N k s)⟩ = 0) := by
  have hA := hN.2.2.1 k hk
  have hhn := (regOf_spec hN).2.2.2.2.2.1 k hk
  have_hQn
  have hpl : J.right.model.ProperPos P.sheared P.n (N.chord k).lpos :=
    ⟨hA.1.2.1, hA.1.2.2.1, by grind [CRec.lpos]⟩
  have hpr : J.right.model.ProperPos P.sheared P.n (N.chord k).rpos :=
    ⟨hA.2.2.1, hA.2.2.2.1, by grind [CRec.rpos]⟩
  have he : (endPos N k s).edge < J.right.model.W.n := by
    unfold endPos; split_ifs
    · exact hA.1.1
    · exact hA.2.1
  obtain ⟨n1, -, n3⟩ := nhgt_facts (show J.right.model.ProperPos P.sheared P.n (endPos N k s) by
      unfold endPos; grind)
  have hj : 2 * k + s < 2 * N.nChords := by omega
  obtain ⟨o1, -⟩ := endOrigin_eq J hN hj
  grind

/-- The origin position of a stop record `(kind, k, b)`. -/
noncomputable def stopPos (P : Polygon) (J : Merge.Junction) (N : NF) (kind k b : ℕ) : WPos :=
  if kind = 0 then ⟨cstR J 1, 0⟩
  else if kind = 1 then
    ⟨(endPos N k (sOf b)).edge, nhgt J.right.model P.sheared (endPos N k (sOf b))⟩
  else ⟨6, 0⟩

theorem ini_dS_sOf (b : ℕ) : dS (sOf b) = dirOf b := by
  grind [dirOf, dS]

theorem ini_sOf_le (b : ℕ) : sOf b ≤ 1 := by grind

/-- **The origin position of a stop record.** -/
theorem stopPos_facts (hP : J.P.Simple)
    (hN : J.right.model.IsNF P.sheared N) (_hkind : kind ≤ 2)
    (hk : kind = 1 → k < N.nChords) :
    (stopPos P J N kind k b).edge < J.right.model.W.n ∧
      J.right.model.ProperPos P.sheared P.n (stopPos P J N kind k b) ∧
      J.right.model.pos P.sheared (stopPos P J N kind k b) = stopOrig J P.sheared N kind k b := by
  have hn := cm_n J.right
  have ht := tpos_lt J.right 0
  unfold stopPos stopOrig
  by_cases h0 : kind = 0
  · simp only [ite_eq_left h0]
    have hlt : cstR J 1 < J.right.model.W.n := by
      grind [cstR]
    have hp0 := Cand1.param_hgt0 J.right.model P.sheared (cstR J 1)
    refine_hlt
    exact auto (Cand1.shared_iffR hP P.sheared hlt (by grind) (by grind)).2
  · simp only [ite_eq_right h0]
    by_cases h1 : kind = 1
    · simp only [ite_eq_left h1]
      obtain ⟨a1, a2, a3, -⟩ := endPos_facts hN (hk h1) (ini_sOf_le b)
      grind [dirOf]
    · simp only [ite_eq_right h1]
      have hlt : 6 < J.right.model.W.n := by omega
      have hp0 := Cand1.param_hgt0 J.right.model P.sheared 6
      refine_hlt
      exact auto (Cand1.top_iffR hP P.sheared hlt (by grind) (by grind)).2
