module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoS0MathA

/-!
# The side-0 answer cases (sweep, `Side0MathSpec`), part 2: labels from the event log

**`labels_of_log`**: for a position `(p, t)` of the `C₁` part (offset beyond the start) whose log
entry is `i`, every label of a region `U` of `F₂⁺` faced just after or just before the position
is in the label set of the entry `i`, or of the entry `i - 1` (`i > 0`), or is a gap label.
-/

namespace Chazelle.Core.S0Math

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft sideInArc)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open WalkEmbed Sweep

@[expose] public section

variable {i pz : ℕ}

variable (J : Merge.Junction)

theorem gW_lt : gW J < J.whole.model.W.n := by
  have hn := cm_n J.whole
  have := tpos_lt J.whole J.m₁
  unfold gW; omega

theorem getD_mem {α : Type*} {l : List α} (hi : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  grind

set_option maxHeartbeats 2000000 in
/-- **The labels of the region faced at a position, from the event log.** -/
theorem labels_of_log (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    {es : List (ℕ × ℝ × Set (Set Point))} (hlog : LogOK J S₂ es) (hi : i < es.length)
 {tz : ℝ} (hpz : pz < J.whole.model.W.n) (htz0 : 0 ≤ tz) (htz1 : tz < 1)
    (hLst : (Lst J) < J.oW (pz + tz))
    (hlo : J.oW ((es.getD i (0, 0, ∅)).1 + (es.getD i (0, 0, ∅)).2.1) ≤ J.oW (pz + tz))
    (hhi : i + 1 < es.length →
      J.oW (pz + tz) < J.oW ((es.getD (i + 1) (0, 0, ∅)).1 + (es.getD (i + 1) (0, 0, ∅)).2.1))
    {U : Set Point} (hU : U ∈ J.whole.model.regions (J.F₂plus S₂))
    (hface : AfterFaces J.whole.model pz tz U ∨ BeforeFaces J.whole.model pz tz U) :
    ∀ V ∈ J.right.model.regions S₂, J.RLabel S₂ U V →
      V ∈ (es.getD i (0, 0, ∅)).2.2 ∨ (0 < i ∧ V ∈ (es.getD (i - 1) (0, 0, ∅)).2.2) ∨
        J.GapLab S₂ V := by
  have hM := FactsChain.walkAx J.whole hP
  have hF : J.F₂plus S₂ ⊆ J.whole.model.Adm := F₂plus_subset J hS₂
  have hfin := F₂plus_finite J hS₂f
  have hg := gW_lt J
  set d : ℕ × ℝ × Set (Set Point) := (0, 0, ∅) with hd
  have hent : ∀ j, j < es.length → (es.getD j d).1 < J.whole.model.W.n ∧
      0 ≤ (es.getD j d).2.1 ∧ (es.getD j d).2.1 < 1 :=
    fun j hj => by
      obtain ⟨h1, h2, h3, -⟩ := hlog.2.1 _ (getD_mem hj d)
      grind
  set x := J.oW (pz + tz) with hx
  set k := J.oW (((es.getD i d).1) + (es.getD i d).2.1) with hk
  obtain ⟨ub, hxub, hgub⟩ : ∃ ub : ℝ, x < ub ∧ ∀ y, J.whole.model.IsCut (J.F₂plus S₂) y →
      0 ≤ y → y < J.whole.model.W.n → ¬ (k < J.oW y ∧ J.oW y < ub) := by
    by_cases h : i + 1 < es.length
    · exact ⟨_, hhi h, hlog.2.2.2.2.1 i h⟩
    · refine ⟨J.whole.model.W.n, off_lt (Corr.key_mem hpz htz0 htz1).2 (Nat.cast_nonneg _), ?_⟩
      exact hlog.2.2.2.2.2.1 _ (by grind)
  -- positions with the offset of the entry are the entry
  have hpos_eq : x = k → pz = (es.getD i d).1 ∧ tz = (es.getD i d).2.1 := fun h => by
    obtain ⟨e1, e2, e3⟩ := hent i hi
    have := auto off_inj (Nat.cast_nonneg _) (by exact_mod_cast hg) _ (Corr.key_mem hpz htz0 htz1).2
      _ (auto Corr.key_mem).2
    exact auto Chazelle.Chain.sideKey_inj
  -- the label conclusion from the region faced just after the entry `i` or `i - 1`
  have finI : AfterFaces J.whole.model (es.getD i d).1 (es.getD i d).2.1 U →
      ∀ V ∈ J.right.model.regions S₂, J.RLabel S₂ U V →
        V ∈ (es.getD i d).2.2 ∨ (0 < i ∧ V ∈ (es.getD (i - 1) d).2.2) ∨ J.GapLab S₂ V := by
    intro hA V hV hl
    rcases (fun j hj => hlog.2.2.2.2.2.2 _ (getD_mem hj d)) i hi U hU hA V hV hl with h | h
    all_goals grind
  -- the region after a non-cut position after the entry
  have viaNear : ∀ q u, q < J.whole.model.W.n → u ∈ Ioo 0 1 →
      ¬ J.whole.model.IsCut (J.F₂plus S₂) (q + u) → J.whole.model.Faces q u U →
      k < J.oW (q + u) → J.oW (q + u) < ub →
      AfterFaces J.whole.model (es.getD i d).1 (es.getD i d).2.1 U := by
    intro q u hq hu hnc hf h1 h2
    obtain ⟨e1, e2, -⟩ := hent i hi
    exact after_of_near hM hF hfin hg hU e1 e2 hq hu hnc hf h1
      fun y hy hy0 hyn ⟨a1, a2⟩ => hgub y hy hy0 hyn ⟨a1, lt_trans a2 h2⟩
  rcases hface with hA | hB
  · rcases hlo.lt_or_eq with hlt | heq
    · obtain ⟨s, hs0, hsε, hts, hnc, hf, hoff⟩ :=
        near_after hM hF hfin hg hpz htz0 htz1 hA (ε := ub - x) (by linarith)
      have hoff' : J.oW (pz + (tz + s)) = x + s := hoff
      refine finI (viaNear pz (tz + s) hpz hts hnc hf ?_ ?_)
      all_goals grind
    grind
  · rcases hlo.lt_or_eq with hlt | heq
    · obtain ⟨q⟩ := faces_near_before hM hF hfin hg hpz htz0 htz1
        (show 0 < x from (by grind)) hB (ε := x - k) (by linarith)
      grind [Merge.Junction.oW]
    · -- the position is the entry `i`: `i > 0` and the entry `i - 1` faces the region
      have hi0 : 0 < i := by
        by_contra h0
        have := hlog.2.2.1 _ (show es.getD 0 d ∈ es.head? by
            cases es with
            | nil => grind
            | cons a l => grind)
        grind
      have hi1 : i - 1 < es.length := by omega
      have hgap' := hlog.2.2.2.2.1 (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hgap'
      have hsort : J.oW (((es.getD (i - 1) d).1) + (es.getD (i - 1) d).2.1) < k := by
        have := auto List.pairwise_iff_getElem.1 hlog.2.2.2.1 (i - 1) i
        rw [hk, auto List.getD_eq_getElem, auto List.getD_eq_getElem]
        omega
      obtain ⟨q, u, hq, hu, hnc, hf, h1, h2⟩ := faces_near_before hM hF hfin hg hpz htz0 htz1
        (show 0 < x from (by grind)) hB
        (ε := k - J.oW (((es.getD (i - 1) d).1) + (es.getD (i - 1) d).2.1)) (by linarith)
      obtain ⟨e1, e2, -⟩ := hent (i - 1) hi1
      have h1' : x - (k - J.oW (((es.getD (i - 1) d).1) + (es.getD (i - 1) d).2.1)) <
          J.oW (q + u) := h1
      have h2' : J.oW (q + u) < x := h2
      intro V hV hl
      rcases (fun j hj => hlog.2.2.2.2.2.2 _ (getD_mem hj d)) (i - 1) hi1 U hU (after_of_near hM hF hfin hg hU e1 e2 hq hu hnc hf
          (show J.oW _ < J.oW (q + u) by linarith)
          fun y hy hy0 hyn ⟨a1, a2⟩ => hgap' y hy hy0 hyn (by grind [Merge.Junction.oW])) V hV hl with h | h
      all_goals grind
