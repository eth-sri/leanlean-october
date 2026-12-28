module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseMathHost
public import Chazelle.Core.DownPhaseDrvMBase
public import Chazelle.Existence.Rotate
public import Chazelle.Mountain.PiecesMain

/-!
# Down phase, math (H-R1, H-R2): host lists up to rotation and reversal

A list `L` of symbolic points that represents the host keys of a region `R` cyclically from the
index `i0` on (`RepPt` for `(i0 + j) mod nk` at position `j`) evaluates to the host polygon
rotated by `i0` (`poly_of_rep`, H-R1), and consecutive points satisfy `HostEdgeOK` (`edgeOK_of_rep`,
H-R2).  The driver writes the host of a clockwise `Q` in reversed order; regularity is symmetric
(`hostEdgeOK_symm`) and simplicity, the boundary and the filled region are invariant under rotation
and reversal (`polyFacts_rotate`, `polyFacts_rev`):

* `PolyFacts Q S R P`: `P` is simple, its interior is `R`, its boundary lies on `∂Q ∪ ⋃ S`, and
  every vertex of `hostPoly Q S R` is a vertex of `P`.
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set DownHost

variable {P P' : Polygon} {n i0 : ℕ} {li : Bool} {L : List SymPt}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

/-- Polygons with the same vertices are equal. -/
theorem poly_eq_of_vtx (hn : P.n = P'.n)
    (hv : ∀ i, i < P.n → P.vtx i = P'.vtx i) : P = P' := by
  cases P with
  | mk l =>
    cases P' with
    | mk l' =>
      congr 1
      refine List.ext_getElem hn fun i h1 h2 => ?_
      have := hv i h1
      simp only [Polygon.vtx] at this
      grind

/-- `HostEdgeOK` is symmetric. -/
theorem hostEdgeOK_symm {s s' : SymPt} (h : HostEdgeOK n s s') : HostEdgeOK n s' s := by
  cases s <;> cases s' <;> grind [HostEdgeOK] <;> tauto

section

variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
  (hR : R ∈ Q.interiorModel.regions S)
include hQ hFam hne hR

/-- **H-R1 (list level)**: a list representing the host keys from index `i0` on evaluates to the
host polygon rotated by `i0`. -/
theorem poly_of_rep (hli : li = true ↔ Q.LeftInside)
    (hdh : Q.DistinctHeights)
    (hL : L.length = nk Q.interiorModel S R)
    (hrep : ∀ j, j < nk Q.interiorModel S R →
      RepPt li Q S R ((i0 + j) % nk Q.interiorModel S R) (L.getD j (.vtx 0))) :
    (⟨L.map (SymPt.eval Q)⟩) = (Q.hostPoly S R).rotate i0 := by
  have h3 := auto three_le_nk
  apply poly_eq_of_vtx
  · show (L.map (SymPt.eval Q)).length = ((Q.hostPoly S R).rotate i0).n
    rw [Existence.n_rotate, hostPoly_n, List.length_map, hL]
  · intro j hj
    have hj' : j < nk Q.interiorModel S R := by grind [Polygon.n]
    rw [Existence.vtx_rotate _ _ (by rw [hostPoly_n]; omega), hostPoly_n,
      hostPoly_vtx (auto Nat.mod_lt), ← rep_eval hQ hFam hli hdh (auto Nat.mod_lt) (hrep j hj')]
    grind [Polygon.vtx]

/-- **H-R2 (list level)**: consecutive points of a representing list satisfy `HostEdgeOK`. -/
theorem edgeOK_of_rep (hdh : Q.DistinctHeights)
    (hL : L.length = nk Q.interiorModel S R)
    (hrep : ∀ j, j < nk Q.interiorModel S R →
      RepPt li Q S R ((i0 + j) % nk Q.interiorModel S R) (L.getD j (.vtx 0))) :
    ∀ j, j < L.length →
      HostEdgeOK Q.n (L.getD j (.vtx 0)) (L.getD ((j + 1) % L.length) (.vtx 0)) := by
  have h3 := auto three_le_nk
  set N := nk Q.interiorModel S R
  intro j hj
  rw [hL] at hj ⊢
  have h2 := hrep ((j + 1) % N) (auto Nat.mod_lt)
  rw [show (i0 + (j + 1) % N) % N = ((i0 + j) % N + 1) % N by
      grind] at h2
  exact rep_edgeOK hQ hFam hne hR hdh (auto Nat.mod_lt) (hrep j hj) h2

end

/-- **Regularity of a host whose points form a regular cyclic list.** -/
theorem hostRegular_of_list {H : Host}
    (h : ∀ j, j < (H.pts n).length →
      HostEdgeOK n ((H.pts n).getD j (.vtx 0))
        ((H.pts n).getD ((j + 1) % (H.pts n).length) (.vtx 0))) : HostRegular n H := h

/-- **Regularity is invariant under reversal of the point list.** -/
theorem regular_reverse
    (h : ∀ j, j < L.length → HostEdgeOK n (L.getD j (.vtx 0)) (L.getD ((j + 1) % L.length) (.vtx 0))) :
    ∀ j, j < L.reverse.length →
      HostEdgeOK n (L.reverse.getD j (.vtx 0)) (L.reverse.getD ((j + 1) % L.reverse.length) (.vtx 0)) := by
  intro j hj
  rw [List.length_reverse] at hj ⊢
  set m := L.length
  have hrev : ∀ k, k < m → L.reverse.getD k (.vtx 0) = L.getD (m - 1 - k) (.vtx 0) := by
    grind
  rw [hrev j hj, hrev _ (auto Nat.mod_lt)]
  -- the pair is the reversed pair at index `m - 1 - (j + 1) % m`
  set k := m - 1 - (j + 1) % m with hk
  have hkm : k < m := by omega
  have hk1 : (k + 1) % m = m - 1 - j := by
    by_cases h1 : j + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hk
      rw [hk, auto Nat.mod_eq_of_lt]; omega
    · rw [show j + 1 = m by omega, Nat.mod_self] at hk
      rw [hk, show m - 1 - 0 + 1 = m by omega, Nat.mod_self]; omega
  grind [hostEdgeOK_symm]

/-! ## Geometric facts of rotated and reversed host polygons -/

/-- The facts the driver consumes about the polygon of its host description. -/
def PolyFacts (Q : Polygon) (S : Set (Set Point)) (R : Set Point) (P : Polygon) : Prop :=
  P.Simple ∧ P.filled \ P.boundary = R ∧ P.boundary ⊆ Q.boundary ∪ ⋃₀ S ∧
    ∀ j, j < (Q.hostPoly S R).n → ∃ j', j' < P.n ∧ P.vtx j' = (Q.hostPoly S R).vtx j

section

variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
  (hR : R ∈ Q.interiorModel.regions S)
include hQ hFam hne hR

/-- The facts for a rotation of the host polygon. -/
theorem polyFacts_rotate (i0 : ℕ) : PolyFacts Q S R ((Q.hostPoly S R).rotate i0) := by
  have hint := auto DownDrv.region_eq_intHost
  have hbd := auto DownDrv.hostPoly_bd_sub
  refine ⟨Existence.simple_rotate _ _ (auto hostPts_simple), ?_, ?_, ?_⟩
  · rw [Existence.filled_rotate, Existence.boundary_rotate]; grind
  · rw [Existence.boundary_rotate]; omega
  · intro j hj
    obtain ⟨i, hi⟩ := auto Existence.exists_rot_index _ i0 j hj
    exact ⟨i, by grind [Polygon.n, Polygon.rotate], by grind [Polygon.rotate, Polygon.vtx]⟩

/-- The facts for a reversal of a rotation of the host polygon. -/
theorem polyFacts_rev (i0 : ℕ) (hn : P.n = ((Q.hostPoly S R).rotate i0).n)
    (hv : ∀ k, k < ((Q.hostPoly S R).rotate i0).n →
      P.vtx k = ((Q.hostPoly S R).rotate i0).vtx (((Q.hostPoly S R).rotate i0).n - 1 - k)) :
    PolyFacts Q S R P := by
  obtain ⟨hs, hint, hbd, hvx⟩ := polyFacts_rotate hQ hFam hne hR i0
  have hbd' := Mountain.rev_boundary hn hv
  refine ⟨auto Mountain.rev_simple, ?_, ?_, ?_⟩
  · grind [Polygon.filled]
  · grind
  · intro j hj
    obtain ⟨j', hj', e⟩ := hvx j hj
    set m := ((Q.hostPoly S R).rotate i0).n
    refine ⟨m - 1 - j', by omega, ?_⟩
    rw [auto hv, show m - 1 - (m - 1 - j') = j' by omega]
    omega
