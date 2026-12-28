module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.BruteCorner

/-!
# WP-K: the far end of a vertex chord by a naive scan

The chord of the chain vertex `v_k` in direction `σ` ends at the nearest point, on the side `σ`,
of the chain edges that straddle the height of `v_k` (`Strad`, `Cand`), or on the side `σ` of the
box if there is none.  `scan` is the left-to-right minimum search the RAM performs over the chain
edges (`scan_some`, `scan_none`), and `far_end` identifies its result with `C.chordEnd k σ`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideCcw sideCross sideDot sideLeft sideLeftOf)
open Chazelle.Visibility (rayPt OpenEdgePt xAt)

namespace Brute

variable {k J j : ℕ} {σ : ℝ}

variable {C : Chain}

/-- The chain edge `j` straddles the height of the vertex `v_k` (strictly). -/
def Strad (C : Chain) (j k : ℕ) : Prop :=
  ((C.vertex j).2 < (C.vertex k).2 ∧ (C.vertex k).2 < (C.vertex (j + 1)).2) ∨
    ((C.vertex (j + 1)).2 < (C.vertex k).2 ∧ (C.vertex k).2 < (C.vertex j).2)

/-- The abscissa of (the line of) chain edge `j` at the height of `v_k`. -/
noncomputable def edgeXk (C : Chain) (j k : ℕ) : ℝ :=
  xAt (C.vertex j) (C.vertex (j + 1)) (C.vertex k).2

/-- Chain edge `j` is a candidate for the chord of `v_k` in direction `σ`. -/
def Cand (C : Chain) (k : ℕ) (σ : ℝ) (j : ℕ) : Prop :=
  j < C.m ∧ Strad C j k ∧ 0 < σ * (edgeXk C j k - (C.vertex k).1)

open Classical in
/-- **The scan**: the first candidate among the chain edges `< J` with the nearest point
(strictly nearer points replace the current one). -/
noncomputable def scan (C : Chain) (k : ℕ) (σ : ℝ) : ℕ → Option ℕ
  | 0 => none
  | j + 1 =>
    if Cand C k σ j then
      (match scan C k σ j with
        | none => some j
        | some b => if σ * edgeXk C j k < σ * edgeXk C b k then some j else some b)
    else scan C k σ j

theorem scan_some {k : ℕ} {σ : ℝ} : ∀ {J b : ℕ}, scan C k σ J = some b →
    b < J ∧ Cand C k σ b ∧ ∀ j, j < J → Cand C k σ j → σ * edgeXk C b k ≤ σ * edgeXk C j k
  | 0, b, h => by simp [scan] at h
  | J + 1, b, h => by
    unfold scan at h
    split_ifs at h with hc
    · rcases hr : scan C k σ J with _ | b'
      · rw [hr] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨by omega, hc, fun j hj hcj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · have := scan_none_aux hr j hj
          grind
        grind
      · rw [hr] at h
        obtain ⟨hb'J⟩ := scan_some hr
        grind
    · obtain ⟨h1⟩ := scan_some h
      grind
where
  scan_none_aux : ∀ {J : ℕ}, scan C k σ J = none → ∀ j, j < J → ¬ Cand C k σ j
    | 0, _, j, hj => by omega
    | J + 1, h, j, hj => by
      unfold scan at h
      split_ifs at h with hc
      · grind
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact scan_none_aux h j hj
        omega

theorem scan_none (h : scan C k σ J = none) :
    ∀ j, j < J → ¬ Cand C k σ j :=
  scan_some.scan_none_aux h

/-! ## The far end of a vertex chord -/

theorem xAt_mem_edge (hDH : C.P.DistinctHeights) (hj : j < C.m)
    (hs : Strad C j k) : ((edgeXk C j k, (C.vertex k).2)) ∈ C.chainEdge j := by
  rw [C.chainEdge_eq, Visibility.mem_segment_iff_xAt (ChainObs.vertex_snd_ne hDH (by omega) (by omega) (by omega))]
  grind [Strad, edgeXk]

/-- **The far end of a vertex chord** is the nearest candidate point, or on the box. -/
theorem far_end (hDH : C.P.DistinctHeights) (hk : k ≤ C.m)
    (hσ : σ = 1 ∨ σ = -1) (hf : C.DirFree k σ) :
    (∀ b, scan C k σ C.m = some b →
      C.chordEnd k σ = (edgeXk C b k, (C.vertex k).2) ∧ Cand C k σ b) ∧
    (scan C k σ C.m = none → C.chordEnd k σ = (σ * C.radius, (C.vertex k).2)) := by
  obtain ⟨hpos, hend, hint⟩ := auto C.chord_spec
  have hσσ : σ * σ = 1 := by grind
  set v := C.vertex k with hv
  have he1 : (C.chordEnd k σ).1 = v.1 + σ * C.chordParam k σ := rfl
  have he2 : (C.chordEnd k σ).2 = v.2 := rfl
  -- candidates are not nearer than the end
  have hB : C.chordEnd k σ ∈ C.set → ∃ j, Cand C k σ j ∧ edgeXk C j k = (C.chordEnd k σ).1 := by
    rintro ⟨j, hj, hmem⟩
    have hne : (C.vertex j).2 ≠ (C.vertex (j + 1)).2 :=
      ChainObs.vertex_snd_ne hDH (by omega) (by omega) (by omega)
    rw [C.chainEdge_eq, Visibility.mem_segment_iff_xAt hne] at hmem
    obtain ⟨⟨hm1, hm2⟩, hx⟩ := hmem
    have hnev := C.chordEnd_ne_vertex hk hσ hf
    have hne1 : (C.vertex j).2 ≠ v.2 := by
      intro e
      apply hnev
      have : j = k := by
        by_contra hjk; exact auto ChainObs.vertex_snd_ne hDH _ hk hjk e
      grind [xAt]
    have hne2 : (C.vertex (j + 1)).2 ≠ v.2 := by
      intro e
      apply hnev
      have : j + 1 = k := by
        by_contra hjk; exact auto ChainObs.vertex_snd_ne hDH _ hk hjk e
      grind [xAt]
    rw [he2] at hm1 hm2 hx
    have hs : Strad C j k := by
      grind [Strad]
    have hX : edgeXk C j k = (C.chordEnd k σ).1 := hx.symm
    grind [Cand]
  -- candidate points are inside the box
  have hbox : ∀ j, Cand C k σ j → σ * edgeXk C j k < C.radius := by
    rintro j ⟨hj, hs, -⟩
    have h1 := (abs_lt.1 (C.set_subset_box ⟨j, hj, auto xAt_mem_edge⟩).1)
    rcases_hσ
  refine ⟨fun b hb => ?_, fun hb => ?_⟩
  · obtain ⟨-, hcb, hmin⟩ := scan_some hb
    have hA' := (show ∀ j, Cand C k σ j → C.chordParam k σ ≤ σ * (edgeXk C j k - v.1) by
        intro j ⟨hj, hs, hx⟩
        by_contra hlt
        push Not at hlt
        have hin := auto hint
        rw [show rayPt v σ (σ * (edgeXk C j k - v.1)) = ((edgeXk C j k, v.2) : Point) by
            grind] at hin
        exact C.not_mem_set_of_mem_dom hin ⟨j, hj, auto xAt_mem_edge⟩) b hcb
    rcases auto C.chordEnd_cases with hset | hwall
    · obtain ⟨j0, hc0, hX0⟩ := hB hset
      have h1 := hmin j0 (hc0.1) hc0
      rw [hX0, he1] at h1
      have h2 : σ * edgeXk C b k = σ * (C.chordEnd k σ).1 := by
        grind [Cand]
      grind
    · exfalso
      have : σ * (v.1 + σ * C.chordParam k σ) = σ * v.1 + C.chordParam k σ := by
        grind
      grind
  · rcases auto C.chordEnd_cases with hset | hwall
    all_goals grind [scan_none, Cand]
