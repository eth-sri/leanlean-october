module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Ears.Basic
public import Chazelle.Ears.Test
public import Chazelle.Ears.Exists
public import Mathlib.Data.List.Rotate

/-!
# Sub-polygons on a list of original indices

The ear-clipping algorithm maintains the *remaining polygon* as a list `l : List ℕ` of
original vertex indices of `P`, in boundary order.  The remaining polygon is
`subPoly P l := ⟨l.map P.vtx⟩`: its vertex `j` is `P.vtx l[j]` and its `n` is `l.length`.

## Conventions fixed here (shared with the RAM implementation)

* `subPoly P (List.range P.n) = P` (`subPoly_range`).
* `subPoly P (l.rotate r) = (subPoly P l).rotate r` (`subPoly_rotate`).
* **Clipping.**  For `l` of length `m` and a position `p < m`,
  `clipList l p := (l.rotate (p + m - 1)).eraseIdx 1`
  is the list with `l[p]` removed, *starting at the predecessor* `l[(p + m - 1) % m]`:
  `(clipList l p)[0] = l[(p + m - 1) % m]` and `(clipList l p)[k] = l[(p + k) % m]` for
  `1 ≤ k < m - 1` (`getElem?_clipList`, `getD_clipList`).  For `1 ≤ p` this is
  `(l.rotate (p - 1)).eraseIdx 1` (`clipList_eq_rotate_eraseIdx`), and `clipList l 1 = l.eraseIdx 1`.
  Geometrically, `subPoly P ((clipList l p).rotate 1) = Chazelle.Ears.clip (subPoly P l) p`
  (`subPoly_clipList_rotate`), equivalently
  `subPoly P (clipList l p) = (clip (subPoly P l) p).rotate (m - 2)` (`subPoly_clipList_eq`).
* **Triangles.**  A triangle of `subPoly P l` is given by positions in `l`;
  `relabelList l t := (l.getD t.1 0, l.getD t.2.1 0, l.getD t.2.2 0)` maps it to original indices
  (`triSet_relabelList`, `triVertices_relabelList`, `validTriangle_relabelList`).
* `weakTriangulates_rotate`: the weak version of `Chazelle.Existence.triangulates_rotate`.
* `weakTriangulates_clipList`: the ear-clipping step for sub-polygons: a weak triangulation `T`
  of `subPoly P (clipList l p)` (in positions of `clipList l p`) yields the weak triangulation
  `earTriangle (subPoly P l) p :: T.map (clipRelabel m p)` of `subPoly P l` (in positions of `l`),
  where `clipRelabel m p` is the position map `clipList l p → l`; on original indices
  `relabelList l (clipRelabel m p t) = relabelList (clipList l p) t` (`relabelList_clipRelabel`).
-/

namespace Chazelle.EarClip

@[expose] public section

open Chazelle.Existence Chazelle.Ears

/-! ### Elementary list facts -/

variable {i n j p k : ℕ} {t : Polygon.Triangle} {T : List Polygon.Triangle}

/-- `getD` at an in-range index is `getElem`. -/
theorem getD_eq_getElem_of_lt {α : Type} (l : List α) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  grind

/-- `(range n).getD i 0 = i` for `i < n`. -/
theorem getD_range (hi : i < n) : (List.range n).getD i 0 = i := by
  grind

/-- Two polygons with the same vertex list are equal. -/
theorem polygon_ext {P Q : Polygon} (h : P.vertices = Q.vertices) : P = Q := by
  cases P; cases Q; simp_all

/-! ### The sub-polygon -/

/-- The sub-polygon of `P` on the index list `l`: vertex `j` is `P.vtx l[j]`. -/
def _root_.Chazelle.Polygon.subPoly (P : Polygon) (l : List ℕ) : Polygon := ⟨l.map P.vtx⟩

variable (P : Polygon)

section
variable (l : List ℕ)

/-- The vertex list of `subPoly P l`. -/
theorem vertices_subPoly : (P.subPoly l).vertices = l.map P.vtx := rfl

/-- `subPoly P l` has `l.length` vertices. -/
@[simp] theorem n_subPoly : (P.subPoly l).n = l.length := by
  simp [Polygon.subPoly, Polygon.n]

/-- Vertex `j < l.length` of `subPoly P l` is `P.vtx l[j]`. -/
theorem vtx_subPoly (hj : j < l.length) :
    (P.subPoly l).vtx j = P.vtx l[j] := by
  grind [Polygon.subPoly, Polygon.vtx]

/-- Vertex `j < l.length` of `subPoly P l` is `P.vtx (l.getD j 0)`. -/
theorem vtx_subPoly_getD (hj : j < l.length) :
    (P.subPoly l).vtx j = P.vtx (l.getD j 0) := by
  grind [vtx_subPoly]

end

/-- `subPoly P (List.range P.n) = P`. -/
theorem subPoly_range : P.subPoly (List.range P.n) = P := by
  apply polygon_ext
  rw [vertices_subPoly]
  apply List.ext_getElem
  all_goals grind [Polygon.n, Polygon.vtx]

/-- Rotating the index list rotates the sub-polygon. -/
theorem subPoly_rotate (l : List ℕ) (r : ℕ) :
    P.subPoly (l.rotate r) = (P.subPoly l).rotate r := by
  apply polygon_ext
  rw [vertices_subPoly]
  unfold Polygon.rotate
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_rotate, List.getElem_range, n_subPoly]
    grind [vtx_subPoly]

/-! ### Clipping a position -/

/-- The list with position `p` removed, starting at the predecessor `l[(p + m - 1) % m]`. -/
def clipList (l : List ℕ) (p : ℕ) : List ℕ := (l.rotate (p + l.length - 1)).eraseIdx 1

section
variable (l : List ℕ)

/-- `clipList` for `1 ≤ p`: rotate by `p - 1` and erase position `1`. -/
theorem clipList_eq_rotate_eraseIdx (hp : 1 ≤ p) :
    clipList l p = (l.rotate (p - 1)).eraseIdx 1 := by
  unfold clipList
  rw [show p + l.length - 1 = (p - 1) + l.length by omega, ← List.rotate_mod,
    Nat.add_mod_right, List.rotate_mod]

/-- The clipped list has one element fewer. -/
theorem length_clipList (p : ℕ) (h2 : 2 ≤ l.length) :
    (clipList l p).length = l.length - 1 := by
  unfold clipList
  rw [List.length_eraseIdx_of_lt (by rw [List.length_rotate]; omega), List.length_rotate]

/-- The entries of the clipped list: position `0` is the predecessor `l[(p + m - 1) % m]`,
position `k ≥ 1` is `l[(p + k) % m]`. -/
theorem getElem?_clipList (p : ℕ) (h2 : 2 ≤ l.length)
    (hk : k < l.length - 1) :
    (clipList l p)[k]? =
      if k = 0 then l[(p + l.length - 1) % l.length]? else l[(p + k) % l.length]? := by
  unfold clipList
  rw [List.getElem?_eraseIdx]
  split_ifs with h1 h0 h0
  · rw [auto List.getElem?_rotate]
    grind
  · omega
  · omega
  · rw [auto List.getElem?_rotate]
    congr 1
    rw [show k + 1 + (p + l.length - 1) = p + k + l.length by omega, Nat.add_mod_right]

/-- `getD` version of `getElem?_clipList`. -/
theorem getD_clipList (p : ℕ) (h2 : 2 ≤ l.length)
    (hk : k < l.length - 1) (d : ℕ) :
    (clipList l p).getD k d =
      if k = 0 then l.getD ((p + l.length - 1) % l.length) d else l.getD ((p + k) % l.length) d := by
  grind [getElem?_clipList]

/-- The clipped list, rotated by one (so that it starts at the successor `l[(p + 1) % m]`),
is the vertex list of `Chazelle.Ears.clip (subPoly P l) p`. -/
theorem subPoly_clipList_rotate (p : ℕ) (h3 : 3 ≤ l.length) (hp : p < l.length) :
    P.subPoly ((clipList l p).rotate 1) = clip (P.subPoly l) p := by
  have hlen := auto length_clipList l p
  have hn := n_subPoly P l
  apply polygon_ext
  rw [vertices_subPoly]
  unfold clip Polygon.arc
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hk : k < l.length - 1
  · rwd [auto List.getElem?_range, auto List.getElem?_rotate, hlen,
      auto getElem?_clipList l p _ (auto Nat.mod_lt), Option.map_some,
      prevIdx_add_two_add_mod, hn,
      vtx_subPoly P l (auto Nat.mod_lt)]
    by_cases hk1 : k + 1 < l.length - 1
    · rw [ite_eq_right (by rw [Nat.mod_eq_of_lt hk1]; omega), Nat.mod_eq_of_lt hk1,
        List.getElem?_eq_getElem (auto Nat.mod_lt), Option.map_some,
        show p + (k + 1) = p + 1 + k by omega]
    · rw [show k + 1 = l.length - 1 by omega, Nat.mod_self, ite_eq_left rfl, List.getElem?_eq_getElem (auto Nat.mod_lt),
        Option.map_some, show p + 1 + k = p + l.length - 1 by omega]
  · rw [List.getElem?_eq_none (by rw [List.length_rotate, hlen]; omega),
      auto List.getElem?_eq_none]
    rfl

/-- The sub-polygon of the clipped list is the clipped polygon rotated by `m - 2`. -/
theorem subPoly_clipList_eq (p : ℕ) (h3 : 3 ≤ l.length) (hp : p < l.length) :
    P.subPoly (clipList l p) = (clip (P.subPoly l) p).rotate (l.length - 2) := by
  rw [← subPoly_clipList_rotate P l p h3 hp, ← subPoly_rotate, List.rotate_rotate]
  congr 1
  rw [show 1 + (l.length - 2) = (clipList l p).length by grind [length_clipList],
    List.rotate_length]

end

/-! ### Relabelling triangles -/

/-- A triangle given by positions in `l`, mapped to original indices. -/
def relabelList (l : List ℕ) (t : Polygon.Triangle) : Polygon.Triangle :=
  (l.getD t.1 0, l.getD t.2.1 0, l.getD t.2.2 0)

/-- Relabelling through `List.range n` is the identity on triangles with indices `< n`. -/
theorem relabelList_range (h : t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n) :
    relabelList (List.range n) t = t := by
  grind [relabelList]

/-- The position map from `clipList l p` (length `m - 1`) to `l` (length `m`), as a triangle
relabelling: rotate by `m - 2` (undoing the rotation of `subPoly_clipList_eq`) then embed the
clipped polygon `clip (subPoly P l) p` into `subPoly P l` via `i ↦ (p + 1 + i) % m`. -/
def clipRelabel (m p : ℕ) (t : Polygon.Triangle) : Polygon.Triangle :=
  relabel ((p + 1) % m) m (relabel (m - 2) (m - 1) t)

section
variable (l : List ℕ)

/-- The scalar version of `clipRelabel` agrees with the entries of `clipList`. -/
theorem getD_clipList_eq (p : ℕ) (h3 : 3 ≤ l.length)
    (hi : i < l.length - 1) :
    (clipList l p).getD i 0 =
      l.getD (((p + 1) % l.length + (l.length - 2 + i) % (l.length - 1)) % l.length) 0 := by
  rwd [getD_clipList]
  split_ifs with h0
  · subst h0
    rw [Nat.mod_eq_of_lt (by omega : l.length - 2 + 0 < l.length - 1),
      Nat.mod_add_mod, show p + 1 + (l.length - 2 + 0) = p + l.length - 1 by omega]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [show l.length - 2 + (k + 1) = k + (l.length - 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k < l.length - 1), Nat.mod_add_mod,
      show p + 1 + k = p + (k + 1) by omega]

/-- Relabelling a triangle of `clipList l p` to original indices, through `clipRelabel`. -/
theorem relabelList_clipRelabel (p : ℕ) (h3 : 3 ≤ l.length)
    (ht : t.1 < l.length - 1 ∧ t.2.1 < l.length - 1 ∧ t.2.2 < l.length - 1) :
    relabelList l (clipRelabel l.length p t) = relabelList (clipList l p) t := by
  obtain ⟨t1⟩ := t
  simp only [relabelList, clipRelabel, relabel_fst, relabel_snd_fst, relabel_snd_snd]
  grind [getD_clipList_eq]

end

/-! ### Weak triangulations and rotation -/

/-- **Weak triangulations transfer along rotation**: a weak triangulation of `P.rotate s`
relabels (`relabel s P.n`) to a weak triangulation of `P`. -/
theorem weakTriangulates_rotate (s : ℕ)
    (hT : WeakTriangulates (P.rotate s) T) : WeakTriangulates P (T.map (relabel s P.n)) := by
  obtain ⟨hvalid, hcount, hunion, hdisj, hvert⟩ := hT
  have hidx : ∀ t ∈ T, t.1 < P.n ∧ t.2.1 < P.n ∧ t.2.2 < P.n := by
    grind [Polygon.validTriangle, Polygon.n, Polygon.rotate]
  refine_script_3
  · intro t ht
    rw_mem_map
    exact validTriangle_rotate P s (hvalid t' ht')
  · grind [Polygon.n, Polygon.rotate]
  · rw [← filled_rotate P s, ← hunion]
    ext p
    simp only [Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hp⟩
      exact ⟨t, ht, by rw [triSet_rotate P s (hidx t ht)]; omega⟩
    · rintro ⟨t, ht, hp⟩
      exact ⟨_, ⟨t, ht, rfl⟩, by rw [← triSet_rotate P s (hidx t ht)]; omega⟩
  · rw [List.pairwise_map]
    refine hdisj.imp_of_mem ?_
    intro a b ha hb h
    rw [triSet_rotate P s (hidx a ha), triSet_rotate P s (hidx b hb)] at h
    omega
  · intro t ht i hi hmem
    rw_mem_map
    obtain ⟨j⟩ := auto exists_rot_index _ s i hi
    grind [Polygon.triVertices, Polygon.n, Polygon.rotate, Polygon.triSet, Polygon.vtx, relabel]

/-! ### The clipping step for sub-polygons -/

section
variable (l : List ℕ)

/-- **Ear clipping on index lists.**  If position `p` of `l` is an ear of `Q = subPoly P l`
and `T` weakly triangulates `subPoly P (clipList l p)` (triangles in positions of
`clipList l p`), then `earTriangle Q p :: T.map (clipRelabel m p)` weakly triangulates `Q`
(triangles in positions of `l`). -/
theorem weakTriangulates_clipList (p : ℕ) (h3 : 3 ≤ l.length) (hp : p < l.length)
    (hQ : (P.subPoly l).Simple) (he : IsEar (P.subPoly l) p)
    (hT : WeakTriangulates (P.subPoly (clipList l p)) T) :
    WeakTriangulates (P.subPoly l)
      (earTriangle (P.subPoly l) p :: T.map (clipRelabel l.length p)) := by
  have hn := n_subPoly P l
  have hp' : p < (P.subPoly l).n := by omega
  rw [subPoly_clipList_eq P l p h3 hp] at hT
  have h1 := auto weakTriangulates_rotate
  rwd [n_clip, hn] at h1
  have h2 := auto weakTriangulates_clip
  rw [List.map_map, prevIdx_add_two_mod _ hp', hn] at h2
  exact h2

/-- Simplicity of the sub-polygon of the clipped list. -/
theorem simple_subPoly_clipList (p : ℕ) (h3 : 3 ≤ l.length) (hp : p < l.length)
    (hQ : (P.subPoly l).Simple) (he : IsEar (P.subPoly l) p) :
    (P.subPoly (clipList l p)).Simple := by
  rw [subPoly_clipList_eq P l p h3 hp]
  exact simple_rotate _ _ (auto simple_clip)
