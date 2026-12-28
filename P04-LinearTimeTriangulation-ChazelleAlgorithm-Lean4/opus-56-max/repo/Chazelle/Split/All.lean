module

public import Chazelle.Auto
public import Chazelle.Split.Once

/-!
# Splitting a sub-polygon along a system of non-crossing diagonals

A *diagonal system* for `(P, l)` (`DiagSystem P l D`): `subPoly P l` is simple, every `d ∈ D` is
an interior diagonal of it (`IsDiag P l d`), and the members of `D` are pairwise non-crossing
(`NonCross P`: their segments meet at most in common endpoints; in particular no two members of
`D` name the same segment).

`splitAll l D` cuts `l` along the head diagonal `d` of `D` (pieces `splitFst l d` and
`splitSnd l d`), sends each remaining diagonal to the first piece when both its endpoints are
entries of the first piece (`diagsFst`) and to the second piece otherwise (`diagsSnd`), and
recurses (well-founded recursion on `D.length`).  `combineTri T l D` assembles triangulations
`T m` of the output pieces `m` (in positions of `m`) into triangles in positions of `l`.

## Main results

* `pieceOf_splitAll`: every output piece `m` is a simple sub-polygon whose entries are entries of
  `l`, whose cyclic edges are cyclic edges of `l` or members of `D` (either orientation), whose
  interior avoids the boundary of `subPoly P l` and every segment of `D`, and whose filled region
  lies in that of `subPoly P l` (`PieceOf P l D m`).
* `weakTriangulates_combineTri`: if every output piece `m` is weakly triangulated by `T m`, then
  `combineTri T l D` weakly triangulates `subPoly P l`; `map_relabelList_combineTri`: in original
  indices it is the concatenation of the `T m` relabelled by `relabelList m`; both packaged as
  `exists_weakTriangulates_of_splitAll`.
* `length_splitAll`: there are `D.length + 1` pieces; `sum_length_splitAll`: their lengths add up
  to `l.length + 2 * D.length`.
-/

namespace Chazelle.Split

@[expose] public section

open Set
open Chazelle.Jordan (interior_filled)
open Chazelle.Existence (WeakTriangulates relabel)
open Chazelle.EarClip (n_subPoly relabelList)

/-! ### The recursion -/

variable {m : List ℕ} {d' : ℕ × ℕ} {T : List ℕ → List Polygon.Triangle}

/-- Both endpoints of `d` are entries of `m` (as a Boolean test). -/
def sideTest (m : List ℕ) (d : ℕ × ℕ) : Bool := decide (d.1 ∈ m) && decide (d.2 ∈ m)

attribute [grind =] sideTest

theorem sideTest_eq_true {d : ℕ × ℕ} :
    sideTest m d = true ↔ d.1 ∈ m ∧ d.2 ∈ m := by
  grind

/-- The diagonals of `D` sent to the first piece of `l` cut along `d`: those with both endpoints
in `splitFst l d`. -/
def diagsFst (l : List ℕ) (d : ℕ × ℕ) (D : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  D.filter (sideTest (splitFst l d))

/-- The diagonals of `D` sent to the second piece of `l` cut along `d`: all the others. -/
def diagsSnd (l : List ℕ) (d : ℕ × ℕ) (D : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  D.filter fun d' => !sideTest (splitFst l d) d'

theorem mem_diagsFst {l : List ℕ} {d : ℕ × ℕ} {D : List (ℕ × ℕ)} :
    d' ∈ diagsFst l d D ↔ d' ∈ D ∧ d'.1 ∈ splitFst l d ∧ d'.2 ∈ splitFst l d := by
  grind [diagsFst]

theorem mem_diagsSnd {l : List ℕ} {d : ℕ × ℕ} {D : List (ℕ × ℕ)} :
    d' ∈ diagsSnd l d D ↔ d' ∈ D ∧ ¬ (d'.1 ∈ splitFst l d ∧ d'.2 ∈ splitFst l d) := by
  grind [diagsSnd]

/-- **Splitting `l` along all the diagonals of `D`**: cut along the head diagonal, distribute the
remaining diagonals to the two pieces, and recurse. -/
def splitAll : List ℕ → List (ℕ × ℕ) → List (List ℕ)
  | l, [] => [l]
  | l, d :: D =>
    splitAll (splitFst l d) (diagsFst l d D) ++ splitAll (splitSnd l d) (diagsSnd l d D)
termination_by _ D => D.length
decreasing_by
  all_goals
    simp only [diagsFst, diagsSnd, List.length_cons]
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- **Assembling triangulations of the pieces.**  Given triangles `T m` for each piece `m` (in
positions of `m`), the triangles in positions of `l`, following the recursion of `splitAll`. -/
def combineTri (T : List ℕ → List Polygon.Triangle) :
    List ℕ → List (ℕ × ℕ) → List Polygon.Triangle
  | l, [] => T l
  | l, d :: D =>
    (combineTri T (splitFst l d) (diagsFst l d D)).map (relabel (l.idxOf d.1) l.length) ++
      (combineTri T (splitSnd l d) (diagsSnd l d D)).map (relabel (l.idxOf d.2) l.length)
termination_by _ D => D.length
decreasing_by
  all_goals
    simp only [diagsFst, diagsSnd, List.length_cons]
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

@[simp] theorem splitAll_nil (l : List ℕ) : splitAll l [] = [l] := by
  rw [splitAll]

theorem splitAll_cons (l : List ℕ) (d : ℕ × ℕ) (D : List (ℕ × ℕ)) :
    splitAll l (d :: D) =
      splitAll (splitFst l d) (diagsFst l d D) ++ splitAll (splitSnd l d) (diagsSnd l d D) := by
  rw [splitAll]

@[simp] theorem combineTri_nil (T : List ℕ → List Polygon.Triangle) (l : List ℕ) :
    combineTri T l [] = T l := by
  rw [combineTri]

theorem combineTri_cons (T : List ℕ → List Polygon.Triangle) (l : List ℕ) (d : ℕ × ℕ)
    (D : List (ℕ × ℕ)) :
    combineTri T l (d :: D) =
      (combineTri T (splitFst l d) (diagsFst l d D)).map (relabel (l.idxOf d.1) l.length) ++
        (combineTri T (splitSnd l d) (diagsSnd l d D)).map (relabel (l.idxOf d.2) l.length) := by
  rw [combineTri]

/-- Induction principle following the recursion of `splitAll`. -/
theorem splitAll_induction {motive : List ℕ → List (ℕ × ℕ) → Prop}
    (nil : ∀ l, motive l [])
    (cons : ∀ l d D, motive (splitFst l d) (diagsFst l d D) →
      motive (splitSnd l d) (diagsSnd l d D) → motive l (d :: D)) :
    ∀ l D, motive l D := by
  suffices H : ∀ N l D, D.length ≤ N → motive l D from fun l D => H _ l D le_rfl
  intro N
  induction N with
  | zero =>
    grind
  | succ N ih =>
    intro l D hD
    cases D with
    | nil => grind
    | cons d D =>
      grind [diagsSnd, diagsFst]

/-! ### Diagonal systems -/

/-- **A diagonal system for `(P, l)`**: `subPoly P l` is simple, every member of `D` is an
interior diagonal of it, and the members of `D` are pairwise non-crossing. -/
structure DiagSystem (P : Polygon) (l : List ℕ) (D : List (ℕ × ℕ)) : Prop where
  simple : (P.subPoly l).Simple
  diag : ∀ d ∈ D, IsDiag P l d
  noncross : D.Pairwise (NonCross P)

variable {P : Polygon}

section System

variable {l : List ℕ} {d : ℕ × ℕ} {D : List (ℕ × ℕ)}

section
variable (h : DiagSystem P l (d :: D))
include h

/-- The head diagonal of a system splits `l` into a `SplitPair`. -/
theorem DiagSystem.splitPair :
    SplitPair P l d (splitFst l d) (splitSnd l d) :=
  splitPair_split h.simple (h.diag d List.mem_cons_self)

theorem DiagSystem.tail_isDiag (hd' : d' ∈ D) :
    IsDiag P l d' :=
  h.diag d' (List.mem_cons_of_mem _ hd')

theorem DiagSystem.tail_nonCross (hd' : d' ∈ D) :
    NonCross P d d' :=
  (List.pairwise_cons.1 h.noncross).1 d' hd'

end

/-- A tail diagonal whose endpoints are not both in the first piece is a diagonal of the second
piece. -/
theorem DiagSystem.isDiag_snd (h : DiagSystem P l (d :: D)) {d' : ℕ × ℕ} (hd' : d' ∈ D)
    (hmem : ¬ (d'.1 ∈ splitFst l d ∧ d'.2 ∈ splitFst l d)) : IsDiag P (splitSnd l d) d' :=
  h.splitPair.isDiag_snd h.simple (h.tail_isDiag hd') (h.tail_nonCross hd') hmem

/-- A tail diagonal whose endpoints are both in the first piece is a diagonal of the first
piece. -/
theorem DiagSystem.isDiag_fst (h : DiagSystem P l (d :: D)) {d' : ℕ × ℕ} (hd' : d' ∈ D)
    (hmem : d'.1 ∈ splitFst l d ∧ d'.2 ∈ splitFst l d) : IsDiag P (splitFst l d) d' :=
  h.splitPair.isDiag_fst h.simple (h.tail_isDiag hd') (h.tail_nonCross hd') hmem

section
variable (h : DiagSystem P l (d :: D))
include h

/-- The system passes to the first piece. -/
theorem DiagSystem.fst :
    DiagSystem P (splitFst l d) (diagsFst l d D) where
  simple := h.splitPair.simple₁
  diag d' hd' := by
    grind [diagsFst, isDiag_fst]
  noncross := (List.pairwise_cons.1 h.noncross).2.filter _

/-- The system passes to the second piece. -/
theorem DiagSystem.snd :
    DiagSystem P (splitSnd l d) (diagsSnd l d D) where
  simple := h.splitPair.simple₂
  diag d' hd' := by
    grind [isDiag_snd, mem_diagsSnd]
  noncross := (List.pairwise_cons.1 h.noncross).2.filter _

end

end System

/-! ### The pieces -/

/-- The properties of an output piece `m` of splitting `l` along `D`. -/
structure PieceOf (P : Polygon) (l : List ℕ) (D : List (ℕ × ℕ)) (m : List ℕ) : Prop where
  simple : (P.subPoly m).Simple
  sub : ∀ x ∈ m, x ∈ l
  edges : ∀ k < m.length, CycEdge l (m.getD k 0) (m.getD ((k + 1) % m.length) 0) ∨
    (m.getD k 0, m.getD ((k + 1) % m.length) 0) ∈ D ∨
      (m.getD ((k + 1) % m.length) 0, m.getD k 0) ∈ D
  not_boundary : ∀ p ∈ interior (P.subPoly m).filled, p ∉ (P.subPoly l).boundary
  not_diag : ∀ d ∈ D, ∀ p ∈ interior (P.subPoly m).filled, p ∉ pairSeg P d
  filled_subset : (P.subPoly m).filled ⊆ (P.subPoly l).filled

/-- With no diagonals, `l` itself is the piece. -/
theorem pieceOf_self {l : List ℕ} (hQ : (P.subPoly l).Simple) : PieceOf P l [] l where
  simple := hQ
  sub _ h := h
  edges k hk := Or.inl (cycEdge_self l hk)
  not_boundary p hp := by
    rw [interior_filled hQ] at hp
    grind
  not_diag _ h := absurd h List.not_mem_nil
  filled_subset := subset_rfl

/-- **Lifting a piece through one split.**  A piece of the first piece `l₁` of `l` cut along `d`,
for a diagonal list `D₁ ⊆ D` such that the diagonals of `D` not in `D₁` lie in the second piece,
is a piece of `l` for `d :: D`. -/
theorem PieceOf.lift {l l₁ l₂ : List ℕ} {d : ℕ × ℕ} {D D₁ : List (ℕ × ℕ)}
    (hs : SplitPair P l d l₁ l₂) (hsub : ∀ d' ∈ D₁, d' ∈ D)
    (hrest : ∀ d' ∈ D, d' ∉ D₁ → pairSeg P d' ⊆ (P.subPoly l₂).filled)
 (hm : PieceOf P l₁ D₁ m) : PieceOf P l (d :: D) m where
  simple := hm.simple
  sub x hx := hs.sub₁ x (hm.sub x hx)
  edges k hk := by
    rcases hm.edges k hk with h | h | h
    · rcases auto hs.edges₁ with h' | h' | h'
      all_goals grind
    all_goals grind
  not_boundary p hp :=
    hs.interior_not_mem_boundary (interior_mono hm.filled_subset hp)
  not_diag d' hd' p hp := by
    have hp₁ := interior_mono hm.filled_subset hp
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact hs.interior_not_mem_chord hp₁
    · by_cases h₁ : d' ∈ D₁
      · grind [not_diag]
      · exact fun h => hs.interior_not_mem_filled hp₁ ((by grind))
  filled_subset := hm.filled_subset.trans hs.filled_subset

/-- **Properties of the output pieces.**  Every piece `m` of `splitAll l D`, for a diagonal
system `D` of `(P, l)`, is a simple sub-polygon whose entries are entries of `l`, whose cyclic
edges are cyclic edges of `l` or members of `D` (in either orientation), whose interior avoids the
boundary of `subPoly P l` and every segment of `D`, and whose filled region lies in that of
`subPoly P l`. -/
theorem pieceOf_splitAll {l : List ℕ} {D : List (ℕ × ℕ)} (h : DiagSystem P l D) :
    ∀ m ∈ splitAll l D, PieceOf P l D m := by
  revert h
  refine splitAll_induction (motive := fun l D => DiagSystem P l D →
    ∀ m ∈ splitAll l D, PieceOf P l D m) ?_ ?_ l D
  · grind [DiagSystem.simple, pieceOf_self, splitAll_nil]
  · intro l d D ih₁ ih₂ h m hm
    rw [splitAll_cons, List.mem_append] at hm
    rcases hm with hm | hm
    · refine (ih₁ h.fst m hm).lift h.splitPair (fun d' hd' => (mem_diagsFst.1 hd').1) ?_
      intro d' hd' hn
      rw [mem_diagsFst, not_and] at hn
      exact (h.isDiag_snd hd' (hn hd')).2.2.2.2
    · refine (ih₂ h.snd m hm).lift h.splitPair.symm (fun d' hd' => (mem_diagsSnd.1 hd').1) ?_
      intro d' hd' hn
      rw [mem_diagsSnd, not_and, not_not] at hn
      exact (h.isDiag_fst hd' (hn hd')).2.2.2.2

/-! ### Combining triangulations -/

/-- **Combination.**  If every piece `m` of `splitAll l D` (for a diagonal system `D`) is weakly
triangulated by `T m` (in positions of `m`), then `combineTri T l D` weakly triangulates
`subPoly P l` (in positions of `l`). -/
theorem weakTriangulates_combineTri {l : List ℕ} {D : List (ℕ × ℕ)} (h : DiagSystem P l D)
    (hT : ∀ m ∈ splitAll l D, WeakTriangulates (P.subPoly m) (T m)) :
    WeakTriangulates (P.subPoly l) (combineTri T l D) := by
  revert h hT
  refine splitAll_induction (motive := fun l D => DiagSystem P l D →
    (∀ m ∈ splitAll l D, WeakTriangulates (P.subPoly m) (T m)) →
      WeakTriangulates (P.subPoly l) (combineTri T l D)) ?_ ?_ l D
  · grind [splitAll_nil, combineTri]
  · intro l d D ih₁ ih₂ h hT
    rw [combineTri_cons]
    exact weakTriangulates_split h.simple (h.diag d List.mem_cons_self)
      (ih₁ h.fst fun m hm => hT m (by grind [splitAll]))
      (ih₂ h.snd fun m hm => hT m (by grind [splitAll]))

/-- **The combined triangulation in original indices** is the concatenation, over the pieces
`m` of `splitAll l D`, of the triangles `T m` relabelled to original indices by
`relabelList m`. -/
theorem map_relabelList_combineTri {l : List ℕ} {D : List (ℕ × ℕ)} (h : DiagSystem P l D)
    (hT : ∀ m ∈ splitAll l D, WeakTriangulates (P.subPoly m) (T m)) :
    (combineTri T l D).map (relabelList l) =
      (splitAll l D).flatMap (fun m => (T m).map (relabelList m)) := by
  revert h hT
  refine splitAll_induction (motive := fun l D => DiagSystem P l D →
    (∀ m ∈ splitAll l D, WeakTriangulates (P.subPoly m) (T m)) →
      (combineTri T l D).map (relabelList l) =
        (splitAll l D).flatMap fun m => (T m).map (relabelList m)) ?_ ?_ l D
  · grind [splitAll_nil, combineTri_nil]
  · intro l d D ih₁ ih₂ h hT
    have hd := h.diag d List.mem_cons_self
    rw [combineTri_cons, splitAll_cons, List.flatMap_append, List.map_append, List.map_map,
      List.map_map, ← ih₁ h.fst fun m hm => hT m (by grind [splitAll]), ← ih₂ h.snd fun m hm => hT m (by grind [splitAll])]
    congr 1
    · apply List.map_congr_left
      intro t ht
      have hb := index_lt_of_weak (weakTriangulates_combineTri h.fst fun m hm => hT m (by grind [splitAll])) ht
      rw [n_subPoly] at hb
      exact relabelList_relabel_fst hd.1 hd.2.1 hd.2.2.1 hb
    · apply List.map_congr_left
      intro t ht
      have hb := index_lt_of_weak (weakTriangulates_combineTri h.snd fun m hm => hT m (by grind [splitAll])) ht
      rw [n_subPoly] at hb
      exact relabelList_relabel_snd hd.1 hd.2.1 hd.2.2.1 hb

/-! ### Sizes -/
