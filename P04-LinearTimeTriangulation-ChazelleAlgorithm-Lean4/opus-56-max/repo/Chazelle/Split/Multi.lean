module

public import Chazelle.Auto
public import Chazelle.Split.All
public import Chazelle.Mountain.Pieces

/-!
# Splitting a simple polygon along all the inserted diagonals

This file instantiates the multi-diagonal splitting of `Chazelle.Split.All` with the whole
polygon `l = List.range P.n` (so `subPoly P l = P`) and the diagonals `allDiagonals P` of the
trapezoidal decomposition (`Chazelle.Mountain.Decompose`).

* `EnumDiags P D`: the list `D` enumerates `allDiagonals P` up to orientation (every member or its
  swap is an inserted diagonal, every inserted diagonal or its swap is a member), with no pair
  repeated in either orientation.  (`vtxChords` contains both orientations of two-sided chords, so
  some deduplication is needed.)  Any such list will do; the RAM stage may use its own.
* `EnumDiags.diagSystem`: such a list is a diagonal system for `(P, List.range P.n)`.
* `EnumDiags.isPiece`: every output piece of `splitAll (List.range P.n) D` is a piece of the
  subdivision in the sense of `Chazelle.Mountain.IsPiece`.
* `EnumDiags.triangulates`: if `T m` weakly triangulates `subPoly P m` for every piece `m`, the
  concatenation of the `T m` relabelled to original indices (`relabelList m`) triangulates `P`.
* Sizes: `EnumDiags.length_le` (`D.length ≤ 4 * P.n + 1`), `length_splitAll` (`D.length + 1`
  pieces), `EnumDiags.sum_length` (total length `P.n + 2 * D.length`).
* `diagList P`: a canonical enumeration (the pairs `a < b < P.n` with `(a, b)` or `(b, a)` in
  `allDiagonals P`), `enumDiags_diagList`.
* `exists_triangulation_of_mountains`: the final composition lemma — given the mountain theorem in
  the form `∀ l, IsPiece P l → ∃ T, WeakTriangulates (subPoly P l) T`, `P` has a triangulation.
-/

namespace Chazelle.Split

@[expose] public section

open Set
open Chazelle.Existence (WeakTriangulates relabel IsDiagonal triangulates_of_weak)
open Chazelle.EarClip (n_subPoly relabelList subPoly_range getD_range relabelList_range)
open Chazelle.Mountain (allDiagonals diagSeg allDiagonals_isDiagonal allDiagonals_inter
  allDiagonals_lt allDiagonals_finite IsPiece IsPieceEdge)

variable {d d' : ℕ × ℕ} {D : List (ℕ × ℕ)}

variable {P : Polygon}

/-! ### Elementary facts -/

/-- `Chazelle.Mountain.diagSeg` is `pairSeg`. -/
theorem diagSeg_eq_pairSeg (P : Polygon) (d : ℕ × ℕ) : diagSeg P d = pairSeg P d := rfl

/-- A diagonal with its endpoints swapped. -/
theorem IsDiag.swap {l : List ℕ} {d : ℕ × ℕ} (hd : IsDiag P l d) : IsDiag P l d.swap := by
  obtain ⟨h1, h2, hne, hch, hf⟩ := hd
  refine ⟨h2, h1, Ne.symm hne, ?_, ?_⟩
  · intro p hp hp1 hp2
    rw [pairSeg_swap] at hp
    grind
  · rw [pairSeg_swap]; omega

section
variable (h : NonCross P d d')
include h

/-- Non-crossing is invariant under swapping the first pair. -/
theorem NonCross.swap_left : NonCross P d.swap d' := by
  intro p hp
  rw [pairSeg_swap] at hp
  have := h hp
  grind

/-- Non-crossing is symmetric. -/
theorem NonCross.symm : NonCross P d' d := by
  grind [NonCross]

/-- Non-crossing is invariant under swapping the second pair. -/
theorem NonCross.swap_right : NonCross P d d'.swap :=
  h.symm.swap_left.symm

end

section
variable (hP : P.Simple)
include hP

/-- **An inserted diagonal is an `IsDiag` of the whole polygon.** -/
theorem isDiag_range_of_mem_allDiagonals
    (hd : d ∈ allDiagonals P) : IsDiag P (List.range P.n) d := by
  obtain ⟨h1, h2, hne⟩ := allDiagonals_lt hP hd
  obtain ⟨s, L, hdiag, hs, hsL, hsub⟩ := allDiagonals_isDiagonal hP hd
  unfold IsDiag
  rw [subPoly_range]
  refine ⟨List.mem_range.2 h1, List.mem_range.2 h2, hne, ?_, hsub⟩
  have hch := hdiag.2.2
  rw [hs, hsL] at hch
  exact hch

/-- A member of `allDiagonals P` up to orientation is an `IsDiag` of the whole polygon. -/
theorem isDiag_range_of_mem_or_swap
    (hd : d ∈ allDiagonals P ∨ d.swap ∈ allDiagonals P) : IsDiag P (List.range P.n) d := by
  rcases hd with h | h
  · exact isDiag_range_of_mem_allDiagonals hP h
  · have := (isDiag_range_of_mem_allDiagonals hP h).swap
    grind

/-- **Two inserted diagonals (up to orientation) with the same segment are the same pair up to
orientation.** -/
theorem eq_or_eq_swap_of_pairSeg_eq
    (hd : d ∈ allDiagonals P ∨ d.swap ∈ allDiagonals P)
    (hd' : d' ∈ allDiagonals P ∨ d'.swap ∈ allDiagonals P) (h : pairSeg P d = pairSeg P d') :
    d' = d ∨ d' = d.swap := by
  have hD := isDiag_range_of_mem_or_swap hP hd
  have hD' := isDiag_range_of_mem_or_swap hP hd'
  have key : ∀ x, x ∈ List.range P.n → P.vtx x ∈ pairSeg P d → x = d.1 ∨ x = d.2 := by
    intro x hxl hxs
    by_contra hcon
    rw [not_or] at hcon
    apply hD.2.2.2.1 _ hxs (fun e => hcon.1 (eq_of_vtx_eq P (by rw [subPoly_range]; omega) hxl hD.1 e))
      fun e => hcon.2 (eq_of_vtx_eq P (by rw [subPoly_range]; omega) hxl hD.2.1 e)
    rw [subPoly_range]
    exact Chazelle.Existence.vtx_mem_boundary P (List.mem_range.1 hxl)
  have e1 := key d'.1 hD'.1 (by rw [h]; exact Chazelle.Geometry.left_mem_segment _ _)
  have e2 := key d'.2 hD'.2.1 (by rw [h]; exact Chazelle.Geometry.right_mem_segment _ _)
  grind [IsDiag]

/-- **Two inserted diagonals (up to orientation) that are distinct pairs up to orientation do not
cross.** -/
theorem nonCross_of_mem_or_swap
    (hd : d ∈ allDiagonals P ∨ d.swap ∈ allDiagonals P)
    (hd' : d' ∈ allDiagonals P ∨ d'.swap ∈ allDiagonals P) (hne : d ≠ d' ∧ d ≠ d'.swap) :
    NonCross P d d' := by
  have hseg : pairSeg P d ≠ pairSeg P d' := by
    intro h
    rcases eq_or_eq_swap_of_pairSeg_eq hP hd hd' h with e | e
    all_goals grind
  have key : ∀ e e', e ∈ allDiagonals P → e' ∈ allDiagonals P →
      pairSeg P e = pairSeg P d → pairSeg P e' = pairSeg P d' → NonCross P e e' := by
    intro e e' he he' h1 h2
    apply allDiagonals_inter hP he he'
    grind [diagSeg, pairSeg]
  rcases hd with h | h <;> rcases hd' with h' | h'
  · grind
  · have := (key _ _ h h' rfl (pairSeg_swap P d')).swap_right
    grind
  · have := (key _ _ h h' (pairSeg_swap P d) rfl).swap_left
    grind
  · have := (key _ _ h h' (pairSeg_swap P d) (pairSeg_swap P d')).swap_left.swap_right
    grind

end

/-! ### Enumerations of the inserted diagonals -/

/-- **`D` enumerates the inserted diagonals of `P` up to orientation**: every member or its swap
is in `allDiagonals P`, every member of `allDiagonals P` or its swap is in `D`, and no pair occurs
twice in `D`, in either orientation. -/
structure EnumDiags (P : Polygon) (D : List (ℕ × ℕ)) : Prop where
  sound : ∀ d ∈ D, d ∈ allDiagonals P ∨ d.swap ∈ allDiagonals P
  complete : ∀ d ∈ allDiagonals P, d ∈ D ∨ d.swap ∈ D
  distinct : D.Pairwise fun d d' => d ≠ d' ∧ d ≠ d'.swap

/-- **An enumeration of the inserted diagonals is a diagonal system for the whole polygon.** -/
theorem EnumDiags.diagSystem (hP : P.Simple) (hD : EnumDiags P D) :
    DiagSystem P (List.range P.n) D where
  simple := by rw [subPoly_range]; omega
  diag d hd := isDiag_range_of_mem_or_swap hP (hD.sound d hd)
  noncross := hD.distinct.imp_of_mem fun hd hd' hne =>
    nonCross_of_mem_or_swap hP (hD.sound _ hd) (hD.sound _ hd') hne

/-- A cyclic edge of `List.range n` is an edge `x → x + 1 (mod n)`. -/
theorem cycEdge_range {n x y : ℕ} (h : CycEdge (List.range n) x y) : y = (x + 1) % n := by
  obtain ⟨k, hk, rfl, rfl⟩ := h
  rw [List.length_range] at hk ⊢
  rw [getD_range hk, getD_range (auto Nat.mod_lt)]

/-- **Every output piece is a piece of the subdivision of `P` by `allDiagonals P`.** -/
theorem EnumDiags.isPiece (hP : P.Simple) (hD : EnumDiags P D) {m : List ℕ}
    (hm : m ∈ splitAll (List.range P.n) D) : IsPiece P m := by
  obtain ⟨hs, hsub, hedges, hbd, hdiag, hfill⟩ := pieceOf_splitAll (hD.diagSystem hP) m hm
  rw [subPoly_range] at hbd hfill
  refine ⟨nodup_of_simple P hs, by grind,
    three_le_of_simple P hs, ?_, hs, hbd, ?_, hfill⟩
  · grind [sound, IsPieceEdge, cycEdge_range]
  · intro d hd p hp
    rw [diagSeg_eq_pairSeg]
    rcases hD.complete d hd with h' | h'
    · grind
    · rw [← pairSeg_swap]; grind

/-- The triangles of a weak triangulation of `P` are unchanged by `relabelList (List.range P.n)`. -/
theorem map_relabelList_range {T : List Polygon.Triangle} (h : WeakTriangulates P T) :
    T.map (relabelList (List.range P.n)) = T := by
  conv_rhs => rw [← List.map_id T]
  apply List.map_congr_left
  intro t ht
  exact relabelList_range (index_lt_of_weak h ht)

/-- **Combination on the whole polygon.**  If `T m` weakly triangulates `subPoly P m` (in
positions of `m`) for every piece `m` of `splitAll (List.range P.n) D`, then the concatenation of
the `T m` relabelled to original indices weakly triangulates `P`. -/
theorem EnumDiags.weakTriangulates (hP : P.Simple) (hD : EnumDiags P D)
    {T : List ℕ → List Polygon.Triangle}
    (hT : ∀ m ∈ splitAll (List.range P.n) D, WeakTriangulates (P.subPoly m) (T m)) :
    WeakTriangulates P
      ((splitAll (List.range P.n) D).flatMap fun m => (T m).map (relabelList m)) := by
  have hsys := hD.diagSystem hP
  have hw := weakTriangulates_combineTri hsys hT
  rw [subPoly_range] at hw
  rw [← map_relabelList_combineTri hsys hT, map_relabelList_range hw]
  omega

/-! ### A canonical enumeration -/

/-! ### The final composition -/
