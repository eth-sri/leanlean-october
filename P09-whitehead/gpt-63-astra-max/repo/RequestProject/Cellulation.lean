module

public import RequestProject.TruncatedCubes

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.Davis

open RACG Mirror Comb PresModel Cell
variable {α : Type} (a b : ℕ → α)

/-! ### The marked polygon of the closed surface of genus `q` -/

/-- The letter at the position `k` of the surface word. -/
def sLet k :=
  if k % 4 = 0 then (a (k / 4), true)
  else if k % 4 = 1 then (b (k / 4), true)
  else if k % 4 = 2 then (a (k / 4), false)
  else (b (k / 4), false)

/-- **The surface word of genus `n`**: the product of the commutators
`a_h b_h a_h⁻¹ b_h⁻¹`, written out as a list of letters. -/
def surfWord : ℕ → List (α × Bool)
  | 0 => []
  | n + 1 => surfWord n ++ [(a n, true), (b n, true), (a n, false), (b n, false)]

@[simp] theorem surfWord_length n : (surfWord a b n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [surfWord, ih]; omega

theorem surfWord_getElem? n k (hk : k < 4 * n) :
    (surfWord a b n)[k]? = some (sLet a b k) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases Nat.lt_or_ge k (4 * n) with hlt | hge
      · have hlen : k < (surfWord a b n).length := by rw [surfWord_length]; exact hlt
        erw [List.getElem?_append_left hlen]
        exact ih hlt
      · have hlen := surfWord_length a b n
        erw [List.getElem?_append_right (by omega), hlen]
        have hdiv : k / 4 = n := by omega
        have hk4 : k - 4 * n < 4 := by omega
        interval_cases h : (k - 4 * n)
        · have hmod : k % 4 = 0 := by omega
          simp [sLet, hmod, hdiv]
        · have hmod : k % 4 = 1 := by omega
          simp [sLet, hmod, hdiv]
        · have hmod : k % 4 = 2 := by omega
          simp [sLet, hmod, hdiv]
        · have hmod : k % 4 = 3 := by omega
          simp [sLet, hmod, hdiv]

/-! ### The surface word as a product of commutators -/

/-- The two distinguished generators of the block of the genus `h`. -/
def genLw : ℕ × Bool → List (α × Bool) := fun x => if x.2 then [(b x.1, true)] else [(a x.1, true)]

/-- The list of pairs of distinguished generators of the surface block. -/
def genPairs n :=
  (List.range n).map fun h => ((h, false), (h, true))

theorem commWord_append {ι G : Type} [Group G] (f : ι → G) l l' :
    commWord f (l ++ l') = commWord f l * commWord f l' := by
  simp [commWord]

/-- **The surface word is the product of the commutators of the distinguished generators.** -/
theorem mk_surfWord n :
    FreeGroup.mk (surfWord a b n)
      = commWord (fun x => FreeGroup.mk (genLw a b x)) (genPairs n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hrange : List.range (n + 1) = List.range n ++ [n] := by
        simp [List.range_succ]
      have hpairs : genPairs (n + 1) = genPairs n ++ [((n, false), (n, true))] := by
        simp [genPairs, hrange]
      erw [← FreeGroup.mul_mk, ih, hpairs, commWord_append]
      congr 1

variable (q : ℕ) [NeZero q]

/-! ### The identification of the boundary of the polygon -/

instance neZero_eight_mul : NeZero (8 * q) := ⟨by have := Nat.pos_of_neZero q; omega⟩

/-- The vertices of the surface: the single corner, and the midpoint of each side. -/
abbrev KVtx := Option (Fin q × Bool)

/-- The edges of the surface: for every pair of identified sides, its two halves. -/
abbrev IEdg := Fin q × Bool × Bool

omit [NeZero q] in
theorem genus_hlt (p : Fin (8 * q)) : p.val / 2 / 4 < q := by
  omega

/-- **The identification of the vertices of the polygon**: all corners become one vertex, the
midpoint of a side is identified with the midpoint of the side paired with it. -/
def gvc (p : Fin (8 * q)) : KVtx q :=
  if p.val % 2 = 0 then none
  else some (⟨p.val / 2 / 4, genus_hlt q p⟩, decide (p.val / 2 % 4 % 2 = 1))

/-- **The identification of the edges of the polygon**: the two sides of a pair are identified
with reversed orientation, so the two halves are exchanged. -/
def gec (p : Fin (8 * q)) : IEdg q :=
  (⟨p.val / 2 / 4, genus_hlt q p⟩, decide (p.val / 2 % 4 % 2 = 1),
    xor (decide (p.val % 2 = 1)) (decide (2 ≤ p.val / 2 % 4)))

/-- The label of a vertex of the surface. -/
def gvlab : KVtx q → Rose α
  | none => Rose.base
  | some (h, i) => Rose.mid (if i then b h.val else a h.val)

/-- The label of an edge of the surface. -/
def gelb : IEdg q → Rose α := fun x => Rose.edg (if x.2.1 then b x.1.val else a x.1.val) x.2.2

section

omit [NeZero q]

theorem genus_hM : 8 * q = 2 * (surfWord a b q).length := by
  rw [surfWord_length]; omega

/-- **The boundary of the polygon reads the surface word, on the vertices.** -/
theorem genus_hvlab p :
    gvlab a b q (gvc q p) = vertLab (surfWord a b q) p.val := by
  have hlt := p.isLt
  set k := p.val with hk
  by_cases hpar : k % 2 = 0
  · rw [gvc, if_pos hpar]
    rw [vertLab_of_even hpar]
    rfl
  · have hodd : k % 2 = 1 := by omega
    have hs : k / 2 < 4 * q := by omega
    have hget :=
      surfWord_getElem? a b q (k / 2) hs
    rw [gvc, if_neg hpar, vertLab_of_odd hodd hget]
    have hr : k / 2 % 4 = 0 ∨ k / 2 % 4 = 1 ∨ k / 2 % 4 = 2 ∨ k / 2 % 4 = 3 := by omega
    show Rose.mid (if (decide (k / 2 % 4 % 2 = 1)) then b (k / 2 / 4) else a (k / 2 / 4))
      = Rose.mid (sLet a b (k / 2)).1
    rcases hr with h | h | h | h <;> simp [sLet, h]

/-- **The boundary of the polygon reads the surface word, on the edges.** -/
theorem genus_helb p :
    gelb a b q (gec q p) = edgeLab (surfWord a b q) p.val := by
  have hlt := p.isLt
  set k := p.val with hk
  have hs : k / 2 < 4 * q := by omega
  have hget :=
    surfWord_getElem? a b q (k / 2) hs
  rw [edgeLab_eq hget]
  have hr : k / 2 % 4 = 0 ∨ k / 2 % 4 = 1 ∨ k / 2 % 4 = 2 ∨ k / 2 % 4 = 3 := by omega
  have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
  show Rose.edg (if (decide (k / 2 % 4 % 2 = 1)) then b (k / 2 / 4) else a (k / 2 / 4))
      (xor (decide (k % 2 = 1)) (decide (2 ≤ k / 2 % 4)))
    = Rose.edg (sLet a b (k / 2)).1 (if k % 2 = 0 then !(sLet a b (k / 2)).2
        else (sLet a b (k / 2)).2)
  rcases hr with h | h | h | h <;> rcases hpar with h2 | h2 <;>
    simp [sLet, h, h2]

end

/-- The other endpoint of a half-side is the corresponding midpoint or the common corner. -/
theorem gvc_succ (i : Fin (8 * q)) :
    gvc q (i + 1) = if i.val % 2 = 0 then some ((gec q i).1, (gec q i).2.1) else none := by
  have hv := fin_succ_val i
  have : (i + 1).val = i.val + 1 ∨ ((i + 1).val = 0 ∧ i.val + 1 = 8 * q) := by
    rcases Nat.lt_or_ge (i.val + 1) (8 * q) with h | h
    · exact Or.inl (hv.trans (Nat.mod_eq_of_lt h))
    · rw [show i.val + 1 = 8 * q by omega, Nat.mod_self] at hv
      omega
  rw [gvc]
  split_ifs <;> (try simp [gec, Fin.ext_iff]) <;> omega

/-- **The identification is consistent**: two positions of the polygon carrying the same edge of
the surface carry the same pair of endpoints. -/
theorem genus_compat : Compat (gvc q) (gec q) := by
  intro i j hij
  have h (p : Fin (8 * q)) : gvc q p =
      if p.val % 2 = 0 then none else some ((gec q p).1, (gec q p).2.1) := rfl
  rw [gvc_succ, gvc_succ, h i, h j, hij]
  split_ifs <;> simp

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel Cell
variable (q : ℕ) [NeZero q]

/-! ### The boundary of the polygon of genus `q`: the surface relator is filled -/

/-- The face poset of the closed surface of genus `q`. -/
abbrev gc := genus_compat q

/-- The base vertex: the single corner of the polygon. -/
def gBase :=
  spx1 (cV (gc q) (cyc (8 * q) 0))

/-! ### Elementary computations with the identifications -/

theorem cyc_mod_two k : (cyc (8 * q) k).val % 2 = k % 2 :=
  Nat.mod_mod_of_dvd k ⟨4 * q, by ring⟩

theorem cyc_val_of_lt {k : ℕ} (hk : k < 8 * q) : (cyc (8 * q) k).val = k :=
  Nat.mod_eq_of_lt hk

/-- Every corner of the polygon is the same vertex of the surface. -/
theorem gvc_even {k : ℕ} (hk : k % 2 = 0) : gvc q (cyc (8 * q) k) = none := by
  simp_all [cyc_mod_two, gvc]

theorem gvc_congr_lt {k k' : ℕ} (hk : k < 8 * q) (hk' : k' < 8 * q) (ho : k % 2 = 1)
    (ho' : k' % 2 = 1) (h1 : k / 2 / 4 = k' / 2 / 4)
    (h2 : (k / 2 % 4 % 2 = 1) ↔ (k' / 2 % 4 % 2 = 1)) :
    gvc q (cyc (8 * q) k) = gvc q (cyc (8 * q) k') := by
  have v := cyc_val_of_lt q hk
  have v' := cyc_val_of_lt q hk'
  simp_all [gvc]

theorem gec_congr_lt {k k' : ℕ} (hk : k < 8 * q) (hk' : k' < 8 * q)
    (h1 : k / 2 / 4 = k' / 2 / 4)
    (h2 : (k / 2 % 4 % 2 = 1) ↔ (k' / 2 % 4 % 2 = 1))
    (h3 : xor (decide (k % 2 = 1)) (decide (2 ≤ k / 2 % 4))
      = xor (decide (k' % 2 = 1)) (decide (2 ≤ k' / 2 % 4))) :
    gec q (cyc (8 * q) k) = gec q (cyc (8 * q) k') := by
  have v := cyc_val_of_lt q hk
  have v' := cyc_val_of_lt q hk'
  simp_all [gec]

/-- All the corners of the polygon are one and the same cell. -/
theorem cV_even {k : ℕ} (hk : k % 2 = 0) :
    cV (gc q) (cyc (8 * q) k) = cV (gc q) (cyc (8 * q) 0) :=
  congrArg (fun x => toS (gvc q) (gec q) (gc q) (vtx x))
    ((gvc_even q hk).trans (gvc_even q rfl).symm)

/-! ### The sides of the polygon, and the pairing -/

/-- The side of the polygon starting at the position `m`. -/
abbrev gPath m := pPath (gc q) m

theorem isPath_gPath {m : ℕ} (hm : m % 2 = 0) :
    IsPath (sdCx (gc q)).src (sdCx (gc q)).tgt (gPath q m) (gBase q) (gBase q) := by
  have h1 := isPath_bdEdge (gc q) (cyc (8 * q) m)
  rw [← cyc_succ] at h1
  have h2 := isPath_bdEdge (gc q) (cyc (8 * q) (m + 1))
  rw [← cyc_succ] at h2
  have h3 := h1.append h2
  rw [cV_even q hm, cV_even q (k := m + 1 + 1) (by omega)] at h3
  exact h3

theorem isPath_bdPath8 n :
    IsPath (sdCx (gc q)).src (sdCx (gc q)).tgt (bdPath (gc q) (8 * n)) (gBase q) (gBase q) := by
  have h := isPath_bdPath (gc q) (8 * n)
  rw [cV_even q (k := 8 * n) (by omega)] at h
  exact h

/-- The two sides of a pair are inverse edge paths: the first half. -/
theorem bdEdge_rev_a {h : ℕ} (hh : h < q) :
    bdEdge (gc q) (cyc (8 * q) (8 * h + 4))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h + 1))) := by
  refine bdEdge_rev (gc q) ?_ ?_ ?_
  · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
    grind
  · rw [← cyc_succ]
    exact (gvc_even q (by omega)).trans (gvc_even q (by omega)).symm
  · rw [← cyc_succ]
    exact gvc_congr_lt q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The two sides of a pair are inverse edge paths: the second half. -/
theorem bdEdge_rev_b {h : ℕ} (hh : h < q) :
    bdEdge (gc q) (cyc (8 * q) (8 * h + 5))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h))) := by
  refine bdEdge_rev (gc q) ?_ ?_ ?_
  · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
    grind
  · rw [← cyc_succ]
    exact gvc_congr_lt q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [← cyc_succ]
    exact (gvc_even q (by omega)).trans (gvc_even q (by omega)).symm

/-- The two sides of the second pair are inverse edge paths: the first half. -/
theorem bdEdge_rev_c {h : ℕ} (hh : h < q) :
    bdEdge (gc q) (cyc (8 * q) (8 * h + 6))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h + 3))) := by
  refine bdEdge_rev (gc q) ?_ ?_ ?_
  · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
    grind
  · rw [← cyc_succ]
    exact (gvc_even q (by omega)).trans
      (gvc_even q (by omega)).symm
  · rw [← cyc_succ]
    exact gvc_congr_lt q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The two sides of the second pair are inverse edge paths: the second half. -/
theorem bdEdge_rev_d {h : ℕ} (hh : h < q) :
    bdEdge (gc q) (cyc (8 * q) (8 * h + 7))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h + 2))) := by
  refine bdEdge_rev (gc q) ?_ ?_ ?_
  · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
    grind
  · rw [← cyc_succ]
    exact gvc_congr_lt q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [← cyc_succ]
    exact (gvc_even q (by omega)).trans
      (gvc_even q (by omega)).symm

/-- **The side `4h+2` of the polygon is the side `4h` reversed.** -/
theorem gPath_rev_a {h : ℕ} (hh : h < q) :
    gPath q (8 * h + 4) = revPath (gPath q (8 * h)) := by
  simp_all [pPath_eq, revPath_append, bdEdge_rev_a, bdEdge_rev_b]

/-- **The side `4h+3` of the polygon is the side `4h+1` reversed.** -/
theorem gPath_rev_b {h : ℕ} (hh : h < q) :
    gPath q (8 * h + 6) = revPath (gPath q (8 * h + 2)) := by
  simp_all [pPath_eq, revPath_append, bdEdge_rev_c, bdEdge_rev_d]

/-! ### The classes of the sides in the fundamental group -/

/-- The class of the side of the polygon starting at an even position. -/
def gcl {m : ℕ} hm :=
  Pi1.mk ⟨gPath q m, isPath_gPath q hm⟩

/-- The class of the first `8n` sides of the polygon. -/
def bcl n :=
  Pi1.mk ⟨bdPath (gc q) (8 * n), isPath_bdPath8 q n⟩

theorem gcl_congr {m m' : ℕ} (hm : m % 2 = 0) (hm' : m' % 2 = 0) (e : m = m') :
    gcl q hm = gcl q hm' := by
  subst e; rfl

theorem gcl_inv {m m' : ℕ} (hm : m % 2 = 0) (hm' : m' % 2 = 0)
    (e : gPath q m' = revPath (gPath q m)) : gcl q hm' = (gcl q hm)⁻¹ := (pi1_mk_congr _ (e ▸ isPath_gPath q hm') e).trans (pi1_mk_rev (isPath_gPath q hm) _)

/-- The generators of the block: the side `4h` (for `i = false`) and the side `4h+1`
(for `i = true`) of the polygon. -/
theorem gIdx_even (x : ℕ × Bool) : (8 * x.1 + (if x.2 then 2 else 0)) % 2 = 0 := by
  grind

def gGen x :=
  gcl q (gIdx_even x)

/-- The sides of the block of the genus `h`, concatenated. -/
abbrev gBlock n :=
  ((gPath q (8 * n) ++ gPath q (8 * n + 2)) ++ gPath q (8 * n + 4)) ++ gPath q (8 * n + 6)

theorem bdPath_block n :
    bdPath (gc q) (8 * (n + 1)) = bdPath (gc q) (8 * n) ++ gBlock q n := by
  grind [bdPath_add_two]

theorem bcl_succ n (hn : n < q) :
    bcl q (n + 1) = bcl q n * (gGen q (n, false) * gGen q (n, true)
      * (gGen q (n, false))⁻¹ * (gGen q (n, true))⁻¹) := by
  have h0 : (8 * n) % 2 = 0 := by omega
  have h2 : (8 * n + 2) % 2 = 0 := by omega
  have h4 : (8 * n + 4) % 2 = 0 := by omega
  have h6 : (8 * n + 6) % 2 = 0 := by omega
  -- the four sides of the block
  have e4 := gcl_inv q h0 h4 (gPath_rev_a q hn)
  have e6 := gcl_inv q h2 h6 (gPath_rev_b q hn)
  have eF : gGen q (n, false) = gcl q h0 := gcl_congr q _ _ (by norm_num)
  have eT : gGen q (n, true) = gcl q h2 := gcl_congr q _ _ (by norm_num)
  -- the class of the block is the commutator
  have hblock : Pi1.mk (⟨gBlock q n, ((((isPath_gPath q h0).append (isPath_gPath q h2)).append
        (isPath_gPath q h4)).append (isPath_gPath q h6))⟩ : Loop (sdCx (gc q)) (gBase q))
      = gcl q h0 * gcl q h2 * gcl q h4 * gcl q h6 := rfl
  rw [bcl, bcl]
  rw [pi1_mk_congr (isPath_bdPath8 q (n + 1))
    ((isPath_bdPath8 q n).append ((((isPath_gPath q h0).append (isPath_gPath q h2)).append
      (isPath_gPath q h4)).append (isPath_gPath q h6))) (bdPath_block q n)]
  rw [pi1_mk_append (isPath_bdPath8 q n) ((((isPath_gPath q h0).append (isPath_gPath q h2)).append
      (isPath_gPath q h4)).append (isPath_gPath q h6)), hblock, eF, eT, e4, e6]

/-- **The class of the first `n` blocks of the boundary is the product of the first `n`
commutators.** -/
theorem bcl_eq_commWord {n : ℕ} (hn : n ≤ q) :
    bcl q n = commWord (gGen q) (genPairs n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hlt : n < q := by omega
      have hpairs : genPairs (n + 1) = genPairs n ++ [((n, false), (n, true))] := by
        simp [genPairs, List.range_succ]
      rw [bcl_succ q n hlt, ih (by omega), hpairs, commWord_append, commWord_cons, commWord_nil,
        mul_one]

/-! ### The filling -/

/-- **The loop of the distinguished generator `(h, i)` of the block**: the side `4h + i` of the
polygon, traversed once. -/
def gSig (x : ℕ × Bool) :=
  gPath q (8 * (x.1 % q) + (if x.2 then 2 else 0))

theorem gSig_eq x :
    gSig q x = gPath q (8 * (x.1 % q) + (if x.2 then 2 else 0)) := rfl

omit [NeZero q] in
theorem gSig_even (x : ℕ × Bool) : (8 * (x.1 % q) + (if x.2 then 2 else 0)) % 2 = 0 :=
  gIdx_even (x.1 % q, x.2)

theorem isPath_gSig x :
    IsPath (sdCx (gc q)).src (sdCx (gc q)).tgt (gSig q x) (gBase q) (gBase q) :=
  isPath_gPath q (gSig_even q x)

theorem cls_gSig {x : ℕ × Bool} (hx : x.1 < q) :
    Pi1.mk ⟨gSig q x, isPath_gSig q x⟩ = gGen q x :=
  pi1_mk_congr _ _ (by rw [gSig_eq, Nat.mod_eq_of_lt hx])

/-- **The surface relator is filled**: the product of the commutators of the classes of the
loops of the distinguished generators is trivial in the fundamental group of the surface of
genus `q`. -/
theorem genus_hfilling :
    commWord (fun x => Pi1.mk ⟨gSig q x, isPath_gSig q x⟩)
      (genPairs q) = 1 := by
  have hstep : ∀ p ∈ genPairs q,
      Pi1.mk ⟨gSig q p.1, isPath_gSig q p.1⟩ = gGen q p.1 ∧
      Pi1.mk ⟨gSig q p.2, isPath_gSig q p.2⟩ = gGen q p.2 := by
    intro p hp
    simp only [genPairs, List.mem_map, List.mem_range] at hp
    obtain ⟨h, hh, rfl⟩ := hp
    have hmod := Nat.mod_eq_of_lt hh
    exact ⟨cls_gSig q (by exact hh), cls_gSig q (by exact hh)⟩
  rw [commWord_congr_on hstep, ← bcl_eq_commWord q (le_refl q), bcl]
  exact pi1_mk_eq_one _ (htpy_bdLoop_nil (gc q))

end FiniteChains.Davis.Genus

namespace FiniteChains.ASC

section
variable {V : Type u} [DecidableEq V]

/-! ### The barycentric subdivision of a closed surface is again a closed surface -/
/-- "The predicate `P` has exactly two witnesses." -/

def ExactlyTwo {α : Sort*} (P : α → Prop) :=
  ∃ x y, x ≠ y ∧ P x ∧ P y ∧ ∀ z, P z → z = x ∨ z = y

/-- Every edge of `K` lies in exactly two triangles: for every edge `e` there are exactly
two vertices outside `e` spanning a triangle with it. -/
def EdgeInTwoTriangles (K : ASC V) :=
  ∀ e ∈ K.faces, e.card = 2 → ExactlyTwo fun v => v ∉ e ∧ insert v e ∈ K.faces

variable {P : Type u} [Preorder P]

theorem isChain_triple {x y z : P} (hxy : x ≤ y ∨ y ≤ x) (hxz : x ≤ z ∨ z ≤ x)
    (hyz : y ≤ z ∨ z ≤ y) : IsChain (· ≤ ·) ({x, y, z}) := by
  rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) hpq <;> first
    | exact absurd rfl hpq
    | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm

theorem le_or_le_of_isChain {s : Set P} (hs : IsChain (· ≤ ·) s) {x y : P} (hx : x ∈ s)
    (hy : y ∈ s) : x ≤ y ∨ y ≤ x := by
  by_cases hxy : x = y
  · simp_all
  · exact hs hx hy hxy

end

section
variable {P : Type u} [PartialOrder P]

/-! ### When is the order complex of a two-dimensional cell poset a closed surface? -/

/-- **The local conditions of a two-dimensional closed cell structure**, read on its face
poset: a rank function which is strictly monotone and at most two, exactly two vertices on
every edge, exactly two faces through every edge, and exactly two edges of a face through a
vertex of that face. -/
structure SurfaceRank (P : Type u) [PartialOrder P] where
  /-- The dimension of a cell. -/
  rk : P → ℕ
  /-- The rank increases strictly along the face order. -/
  rk_lt_of_lt : ∀ {x y : P}, x < y → rk x < rk y
  /-- The cell structure is two-dimensional. -/
  rk_le_two : ∀ x : P, rk x ≤ 2
  /-- Every edge has exactly two endpoints. -/
  two_vertices : ∀ e : P, rk e = 1 → ExactlyTwo (fun v : P => v < e)
  /-- Every edge lies in exactly two faces. -/
  two_faces : ∀ e : P, rk e = 1 → ExactlyTwo (fun f : P => e < f)
  /-- Every vertex of a face lies in exactly two edges of that face. -/
  two_edges : ∀ v f : P, rk v = 0 → rk f = 2 → v < f →
    ExactlyTwo (fun e : P => v < e ∧ e < f)
  /-- Every cell is a face of a two-dimensional cell. -/
  exists_face : ∀ x : P, ∃ f : P, rk f = 2 ∧ x ≤ f
  /-- Every two-dimensional cell has a vertex. -/
  exists_vertex : ∀ f : P, rk f = 2 → ∃ v : P, rk v = 0 ∧ v < f

namespace SurfaceRank

variable (S : SurfaceRank P)

theorem rk_eq_of_le_of_rk_le {x y : P} (S : SurfaceRank P) (h : x ≤ y) (hxy : S.rk y ≤ S.rk x) :
    x = y := by
  rcases h.lt_or_eq with hlt | rfl
  · exact absurd (S.rk_lt_of_lt hlt) (by omega)
  · rfl

/-- A cell of rank two is maximal. -/
theorem not_lt_of_rk_two {f x : P} (S : SurfaceRank P) (hf : S.rk f = 2) : ¬ f < x :=
  fun h => absurd (S.rk_lt_of_lt h) (by have := S.rk_le_two x; omega)

end SurfaceRank

/-! ### Transfer of `ExactlyTwo` along an equivalence of predicates -/

theorem ExactlyTwo.congr {α : Sort*} {P Q : α → Prop} (h : ExactlyTwo P)
    (hPQ : ∀ x, P x ↔ Q x) : ExactlyTwo Q := by
  obtain ⟨x, y, hxy, hx, hy, huniq⟩ := h
  exact ⟨x, y, hxy, (hPQ x).1 hx, (hPQ y).1 hy, fun z hz => huniq z ((hPQ z).2 hz)⟩

section
variable [DecidableEq P]

/-! ### The order complex of a surface poset -/

theorem isChain_pair_iff {x y : P} :
    IsChain (· ≤ ·) (({x, y} : Finset P) : Set P) ↔ (x ≤ y ∨ y ≤ x) := by
  constructor
  · intro h
    by_cases hxy : x = y
    · simp_all
    · aesop
  · intro h
    rintro a ha b hb hab <;> grind

theorem mem_orderComplex_triple {x y z : P} (hxy : x ≤ y) :
    insert z ({x, y}) ∈ (orderComplex P).faces ↔
      ((z ≤ x ∨ x ≤ z) ∧ (z ≤ y ∨ y ≤ z)) := by
  rw [mem_orderComplex]
  constructor
  · intro h
    rw [show ((insert z ({x, y} : Finset P) : Finset P) : Set P) = {z, x, y} by simp] at h
    have hz : z ∈ ({z, x, y} : Set P) := by simp
    have hx : x ∈ ({z, x, y} : Set P) := by simp
    have hy : y ∈ ({z, x, y} : Set P) := by simp
    exact ⟨le_or_le_of_isChain h hz hx, le_or_le_of_isChain h hz hy⟩
  · rintro ⟨hzx, hzy⟩
    simpa using isChain_triple hzx hzy (Or.inl hxy)

namespace SurfaceRank

/-- The neighbours of an edge of the order complex, described by the ranks of its two cells. -/
theorem neighbours_iff (_S : SurfaceRank P) {x y z : P} (hxy : x < y) :
    (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y}) ∈ (orderComplex P).faces) ↔
      (z ≠ x ∧ z ≠ y ∧ (z ≤ x ∨ x ≤ z) ∧ (z ≤ y ∨ y ≤ z)) := by
  grind [mem_orderComplex_triple]

theorem neighbours_zero_one (S : SurfaceRank P) {x y z : P} (hxy : x < y) (hx : S.rk x = 0)
    (hy : S.rk y = 1) :
    (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y}) ∈ (orderComplex P).faces) ↔
      y < z := by
  rw [neighbours_iff S hxy]
  constructor
  · rintro ⟨hzx, hzy, hcx, hcy⟩
    have hxz : x < z := by
      rcases hcx with h | h
      · exact absurd h fun hh => hzx (S.rk_eq_of_le_of_rk_le hh (by omega))
      · exact lt_of_le_of_ne h (Ne.symm hzx)
    rcases hcy with h | h
    · -- `z < y` would force `rk z = 0`, contradicting `x < z`
      have hzlt := lt_of_le_of_ne h hzy
      have h1 := S.rk_lt_of_lt hxz
      have h2 := S.rk_lt_of_lt hzlt
      omega
    · exact lt_of_le_of_ne h (Ne.symm hzy)
  · grind

theorem neighbours_one_two (S : SurfaceRank P) {x y z : P} (hxy : x < y) (hx : S.rk x = 1)
    (hy : S.rk y = 2) :
    (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y}) ∈ (orderComplex P).faces) ↔
      z < x := by
  rw [neighbours_iff S hxy]
  constructor
  · rintro ⟨hzx, hzy, hcx, hcy⟩
    rcases hcx with h | h
    · exact lt_of_le_of_ne h hzx
    · -- `x < z` forces `rk z = 2`, and then `z` and `y` are two comparable maximal cells
      have hxz := lt_of_le_of_ne h (Ne.symm hzx)
      have hrz : S.rk z = 2 := by
        have := S.rk_lt_of_lt hxz
        have := S.rk_le_two z
        omega
      rcases hcy with h' | h'
      · exact absurd (S.rk_eq_of_le_of_rk_le h' (by omega)) hzy
      · exact absurd (S.rk_eq_of_le_of_rk_le h' (by omega)) (Ne.symm hzy)
  · grind

theorem neighbours_zero_two (S : SurfaceRank P) {x y z : P} (hxy : x < y) (hx : S.rk x = 0)
    (hy : S.rk y = 2) :
    (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y}) ∈ (orderComplex P).faces) ↔
      (x < z ∧ z < y) := by
  rw [neighbours_iff S hxy]
  constructor
  · rintro ⟨hzx, hzy, hcx, hcy⟩
    have hxz : x < z := by
      rcases hcx with h | h
      · exact absurd h fun hh => hzx (S.rk_eq_of_le_of_rk_le hh (by omega))
      · exact lt_of_le_of_ne h (Ne.symm hzx)
    refine ⟨hxz, ?_⟩
    rcases hcy with h | h
    · exact lt_of_le_of_ne h hzy
    · exact absurd (lt_of_le_of_ne h (Ne.symm hzy)) (S.not_lt_of_rk_two hy)
  · grind

omit [DecidableEq P] in
/-- The rank of the smaller cell of an edge of the order complex is `0` or `1`, and the possible
pairs of ranks are `(0,1)`, `(1,2)` and `(0,2)`. -/
theorem rk_cases (S : SurfaceRank P) {x y : P} (hxy : x < y) :
    (S.rk x = 0 ∧ S.rk y = 1) ∨ (S.rk x = 1 ∧ S.rk y = 2) ∨ (S.rk x = 0 ∧ S.rk y = 2) := by
  have h1 := S.rk_lt_of_lt hxy
  have h2 := S.rk_le_two y
  omega

/-- **Every edge of the order complex lies in exactly two triangles.** -/
theorem edgeInTwoTriangles (S : SurfaceRank P) : EdgeInTwoTriangles (orderComplex P) := by
  have key : ∀ x y : P, x < y →
      ExactlyTwo fun z : P => z ∉ ({x, y} : Finset P) ∧
        insert z ({x, y}) ∈ (orderComplex P).faces := by
    intro x y hxy
    rcases S.rk_cases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (S.two_faces y hy).congr fun z => (S.neighbours_zero_one hxy hx hy).symm
    · exact (S.two_vertices x hx).congr fun z => (S.neighbours_one_two hxy hx hy).symm
    · exact (S.two_edges x y hx hy hxy).congr fun z => (S.neighbours_zero_two hxy hx hy).symm
  intro s hs hcard
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hcard
  have hcomp := isChain_pair_iff.1 hs
  rcases hcomp with h | h
  · exact key x y (lt_of_le_of_ne h hxy)
  · have hpair := Finset.pair_comm x y
    rw [hpair]
    exact key y x (lt_of_le_of_ne h (Ne.symm hxy))

omit [DecidableEq P] in
/-- The order complex of a two-dimensional cell poset is two-dimensional. -/
theorem chain_card_le_three (S : SurfaceRank P) {s : Finset P}
    (hs : s ∈ (orderComplex P).faces) : s.card ≤ 3 := by
  have hinj : Set.InjOn S.rk s := by
    intro a ha b hb hab
    rcases le_or_le_of_isChain hs ha hb with h | h
    · exact S.rk_eq_of_le_of_rk_le h (le_of_eq hab.symm)
    · exact (S.rk_eq_of_le_of_rk_le h (le_of_eq hab)).symm
  have hsub : s.image S.rk ⊆ ({0, 1, 2}) := by
    intro n hn
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
    have := S.rk_le_two a
    grind
  have hcard :=
    Finset.card_image_of_injOn (by assumption)
  calc s.card = (s.image S.rk).card := hcard.symm
    _ ≤ ({0, 1, 2} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 3 := by decide

/-- **Every cell is a vertex of a triangle of the order complex.** -/
theorem vertexInTriangle (S : SurfaceRank P) x :
    ∃ s ∈ (orderComplex P).faces, s.card = 3 ∧ x ∈ s := by
  -- a two-cell above `x`, a vertex of it and an edge between them
  obtain ⟨f, hf, hxf⟩ := S.exists_face x
  obtain ⟨v, hv, hvf⟩ := S.exists_vertex f hf
  obtain ⟨e, -, -, ⟨hve, hef⟩, -, -⟩ := S.two_edges v f hv hf hvf
  have hchain : ({v, e, f}) ∈ (orderComplex P).faces := by
    rw [mem_orderComplex]
    have :=
      isChain_triple (Or.inl hve.le) (Or.inl (hve.trans hef).le) (Or.inl hef.le)
    simpa [Finset.coe_insert] using this
  have hcard : ({v, e, f} : Finset P).card = 3 := by
    have h1 := hve.ne
    have h2 := (hve.trans hef).ne
    have h3 := hef.ne
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3])]
    simp
  -- `x` is a face of `f`; it is `f` itself, or a vertex or an edge of `f`
  rcases eq_or_lt_of_le hxf with rfl | hlt
  · exact ⟨{v, e, x}, hchain, hcard, by simp⟩
  · have hrx : S.rk x = 0 ∨ S.rk x = 1 := by
      have := S.rk_lt_of_lt hlt
      omega
    rcases hrx with hrx | hrx
    · -- `x` is a vertex of `f`
      obtain ⟨e', -, -, ⟨hxe, he'f⟩, -, -⟩ := S.two_edges x f hrx hf hlt
      refine ⟨{x, e', f}, ?_, ?_, by simp⟩
      · rw [mem_orderComplex]
        have :=
          isChain_triple (Or.inl hxe.le) (Or.inl (hxe.trans he'f).le) (Or.inl he'f.le)
        simpa [Finset.coe_insert] using this
      · have h1 := hxe.ne
        have h2 := (hxe.trans he'f).ne
        have h3 := he'f.ne
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3])]
        simp
    · -- `x` is an edge of `f`
      obtain ⟨w, -, -, hwx, -, -⟩ := S.two_vertices x hrx
      refine ⟨{w, x, f}, ?_, ?_, by simp⟩
      · rw [mem_orderComplex]
        have :=
          isChain_triple (Or.inl hwx.le) (Or.inl (hwx.trans hlt).le) (Or.inl hlt.le)
        simpa [Finset.coe_insert] using this
      · have h1 := hwx.ne
        have h2 := (hwx.trans hlt).ne
        have h3 := hlt.ne
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3])]
        simp

end SurfaceRank

end

/-! ### Connected links -/
/-- The link graph of the cell `v`: the cells strictly above `v`, joined when comparable. -/

def LinkAdj (v : P) x y := v < x ∧ v < y ∧ (x ≤ y ∨ y ≤ x)

/-- **The link of every vertex is connected.**  Together with the degree conditions of
`FiniteChains.ASC.SurfaceRank` — which make every link a disjoint union of cycles — this is the
condition which distinguishes a closed surface from a pinched one. -/
def LinkConnected (S : SurfaceRank P) :=
  ∀ v : P, S.rk v = 0 → ∀ x y : P, v < x → v < y → Relation.ReflTransGen (LinkAdj v) x y

/-- **A closed surface, as a cell poset**: the local conditions of a two-dimensional closed cell
structure together with connectedness of all vertex links. -/
structure ClosedSurfacePoset (P : Type u) [PartialOrder P] where
  /-- The local incidence conditions. -/
  toSurfaceRank : SurfaceRank P
  /-- All vertex links are connected. -/
  link_connected : LinkConnected toSurfaceRank

end

open Relation
variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]

/-! ### The dual graph of the order complex of a two-dimensional cell poset -/
/-! ### Flags -/

omit [Fintype P] [DecidableEq P] in
/-- The ranks of a two-step chain in a two-dimensional cell poset are `0, 1, 2`. -/
theorem SurfaceRank.rk_flag (S : SurfaceRank P) {x y z : P} (hxy : x < y) (hyz : y < z) :
    S.rk x = 0 ∧ S.rk y = 1 ∧ S.rk z = 2 := by
  have h1 := S.rk_lt_of_lt hxy
  have h2 := S.rk_lt_of_lt hyz
  have h3 := S.rk_le_two z
  omega

section

omit [Fintype P]

/-- A flag spans a triangle of the order complex. -/
theorem isTri_of_flag {v e f : P} (hve : v < e) (hef : e < f) :
    IsTri (orderComplex P) ({v, e, f}) := by
  refine ⟨?_, ?_⟩
  · rw [mem_orderComplex]
    have :=
      isChain_triple (Or.inl hve.le) (Or.inl (hve.trans hef).le) (Or.inl hef.le)
    simpa
  · grind

/-- **Every triangle of the order complex is a flag.** -/
theorem orderComplex_exists_flag_of_isTri {σ : Finset P}
    (h : IsTri (orderComplex P) σ) :
    ∃ v e f : P, v < e ∧ e < f ∧ σ = ({v, e, f}) := by
  obtain ⟨hface, hcard⟩ := h
  have hchain := mem_orderComplex.1 hface
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
  have hmem : ∀ x ∈ ({a, b, c} : Finset P), x ∈ ({a, b, c} : Finset P) := by
    simp
  have cmp : ∀ x ∈ ({a, b, c} : Finset P), ∀ y ∈ ({a, b, c} : Finset P), x ≠ y →
      x < y ∨ y < x := by
    intro x hx y hy hxy
    rcases hchain (hmem x hx) (hmem y hy) hxy with h | h
    · exact Or.inl (lt_of_le_of_ne h hxy)
    · exact Or.inr (lt_of_le_of_ne h (Ne.symm hxy))
  grind

end

/-! ### Adjacent flags -/

omit [PartialOrder P] [Fintype P] in
/-- Two triples which agree outside one entry meet in a pair. -/
theorem card_inter_insert {x y z z' : P} (hxy : x ≠ y) (hz : z ∉ ({x, y} : Finset P))
    (hz' : z' ∉ ({x, y} : Finset P)) (hne : z ≠ z') :
    ((insert z ({x, y})) ∩ (insert z' ({x, y} : Finset P))).card = 2 := by
  simp_all

section

omit [Fintype P]

/-- Two flags over the same edge and face, with different vertices, are adjacent. -/
theorem triAdj_vtx {v v' e f : P} (hve : v < e) (hef : e < f) (hv'e : v' < e) (hvv' : v ≠ v') :
    TriAdj (orderComplex P) ({v, e, f}) ({v', e, f}) := by
  refine ⟨isTri_of_flag hve hef, isTri_of_flag hv'e hef, ?_⟩
  grind

/-- Two flags over the same vertex and face, with different edges, are adjacent. -/
theorem triAdj_edge {v e e' f : P} (hve : v < e) (hef : e < f) (hve' : v < e') (he'f : e' < f)
    (hee' : e ≠ e') :
    TriAdj (orderComplex P) ({v, e, f}) ({v, e', f}) := by
  refine ⟨isTri_of_flag hve hef, isTri_of_flag hve' he'f, ?_⟩
  grind [hve.ne', hef.ne, hve'.ne', he'f.ne]

/-- Two flags over the same vertex and edge, with different faces, are adjacent. -/
theorem triAdj_face {v e f f' : P} (hve : v < e) (hef : e < f) (hef' : e < f') (hff' : f ≠ f') :
    TriAdj (orderComplex P) ({v, e, f}) ({v, e, f'}) := by
  refine ⟨isTri_of_flag hve hef, isTri_of_flag hve hef', ?_⟩
  grind

end

/-! ### The two global conditions -/

/-- Two faces are adjacent when they share an edge. -/
def FaceAdj (S : SurfaceRank P) f f' := ∃ e : P, S.rk e = 1 ∧ e < f ∧ e < f'

/-- **The faces of the cell structure are connected through shared edges.** -/
def FacesConnected S :=
  ∀ f f' : P, S.rk f = 2 → S.rk f' = 2 → ReflTransGen (FaceAdj S) f f'

/-- **Two distinct vertices of a face are joined by an edge of that face.**  This holds for a
face with three vertices; it is what makes the flags of a fixed face connected. -/
def FaceEdges (S : SurfaceRank P) :=
  ∀ v v' f : P, S.rk v = 0 → S.rk v' = 0 → S.rk f = 2 → v < f → v' < f → v ≠ v' →
    ∃ e : P, v < e ∧ v' < e ∧ e < f

namespace SurfaceRank

variable (S : SurfaceRank P)

omit [Fintype P] [DecidableEq P] in
/-- A face of rank two carries a flag. -/
theorem exists_flag_of_rk_two {f : P} (hf : S.rk f = 2) :
    ∃ v e : P, S.rk v = 0 ∧ v < e ∧ e < f := by
  obtain ⟨v, hv, hvf⟩ := S.exists_vertex f hf
  obtain ⟨e, -, -, ⟨hve, hef⟩, -, -⟩ := S.two_edges v f hv hf hvf
  grind

omit [Fintype P]

/-- **The flags of a fixed face are connected in the dual graph.** -/
theorem conn_in_face (hfe : FaceEdges S) {f v e v' e' : P} (hf : S.rk f = 2)
    (hv : S.rk v = 0) (hve : v < e) (hef : e < f)
    (hv' : S.rk v' = 0) (hv'e' : v' < e') (he'f : e' < f) :
    ReflTransGen (TriAdj (orderComplex P)) ({v, e, f}) ({v', e', f}) := by
  by_cases hvv' : v = v'
  · subst hvv'
    by_cases hee' : e = e'
    · subst hee'; exact ReflTransGen.refl
    · exact ReflTransGen.single (triAdj_edge hve hef hv'e' he'f hee')
  · obtain ⟨e'', hve'', hv'e'', he''f⟩ :=
      hfe v v' f hv hv' hf (hve.trans hef) (hv'e'.trans he'f) hvv'
    have s1 : ReflTransGen (TriAdj (orderComplex P)) ({v, e, f})
        ({v, e'', f}) := by
      by_cases h : e = e''
      · subst h; exact ReflTransGen.refl
      · exact ReflTransGen.single (triAdj_edge hve hef hve'' he''f h)
    have s2 :=
      ReflTransGen.single (triAdj_vtx hve'' he''f hv'e'' hvv')
    have s3 : ReflTransGen (TriAdj (orderComplex P)) ({v', e'', f})
        ({v', e', f}) := by
      by_cases h : e'' = e'
      · subst h; exact ReflTransGen.refl
      · exact ReflTransGen.single (triAdj_edge hv'e'' he''f hv'e' he'f h)
    exact (s1.trans s2).trans s3

/-- Crossing a shared edge: any flag of `f` is connected to any flag of an adjacent face `f'`. -/
theorem conn_face_step (hfe : FaceEdges S) {f f' v e v' e' : P} (hadj : FaceAdj S f f')
    (hv : S.rk v = 0) (hve : v < e) (hef : e < f)
    (hv' : S.rk v' = 0) (hv'e' : v' < e') (he'f' : e' < f') :
    ReflTransGen (TriAdj (orderComplex P)) ({v, e, f}) ({v', e', f'}) := by
  obtain ⟨d, hd, hdf, hdf'⟩ := hadj
  have hf : S.rk f = 2 := by have := S.rk_lt_of_lt hdf; have := S.rk_le_two f; omega
  have hf' : S.rk f' = 2 := by have := S.rk_lt_of_lt hdf'; have := S.rk_le_two f'; omega
  obtain ⟨w, -, -, hwd, -, -⟩ := S.two_vertices d hd
  have hw : S.rk w = 0 := by have := S.rk_lt_of_lt hwd; omega
  have s1 := S.conn_in_face hfe hf hv hve hef hw hwd hdf
  have s2 : ReflTransGen (TriAdj (orderComplex P)) ({w, d, f})
      ({w, d, f'}) := by
    by_cases hff' : f = f'
    · subst hff'; exact ReflTransGen.refl
    · exact ReflTransGen.single (triAdj_face hwd hdf hdf' hff')
  have s3 := S.conn_in_face hfe hf' hw hwd hdf' hv' hv'e' he'f'
  exact (s1.trans s2).trans s3

/-- Flags over faces joined by a chain of adjacent faces are connected. -/
theorem conn_along_faces (hfe : FaceEdges S) {f f' : P} (hchain : ReflTransGen (FaceAdj S) f f')
    (hf : S.rk f = 2) {v e v' e' : P}
    (hv : S.rk v = 0) (hve : v < e) (hef : e < f)
    (hv' : S.rk v' = 0) (hv'e' : v' < e') (he'f' : e' < f') :
    ReflTransGen (TriAdj (orderComplex P)) ({v, e, f}) ({v', e', f'}) := by
  have key : ∀ {b : P}, ReflTransGen (FaceAdj S) f b → ∀ x y : P, S.rk x = 0 → x < y → y < b →
      ReflTransGen (TriAdj (orderComplex P)) ({v, e, f}) ({x, y, b}) := by
    intro b hb
    induction hb with
    | refl =>
        intro x y hx hxy hyb
        exact S.conn_in_face hfe hf hv hve hef hx hxy hyb
    | @tail c d hfc hcd ih =>
        intro x y hx hxy hyd
        obtain ⟨g, hg, hgc, -⟩ := id hcd
        have hc : S.rk c = 2 := by
          have := S.rk_lt_of_lt hgc
          have := S.rk_le_two c
          omega
        obtain ⟨w, d', hw, hwd', hd'c⟩ := S.exists_flag_of_rk_two hc
        exact (ih w d' hw hwd' hd'c).trans
          (S.conn_face_step hfe hcd hw hwd' hd'c hx hxy hyd)
  exact key hchain v' e' hv' hv'e' he'f'

/-- **The dual graph of the order complex is connected.** -/
theorem dual_connected (hfe : FaceEdges S) (hfc : FacesConnected S) :
    ∀ σ σ' : Finset P, IsTri (orderComplex P) σ → IsTri (orderComplex P) σ' →
      ReflTransGen (TriAdj (orderComplex P)) σ σ' := by
  intro σ σ' hσ hσ'
  obtain ⟨v, e, f, hve, hef, rfl⟩ := orderComplex_exists_flag_of_isTri hσ
  obtain ⟨v', e', f', hv'e', he'f', rfl⟩ := orderComplex_exists_flag_of_isTri hσ'
  obtain ⟨hv, -, hf⟩ := S.rk_flag hve hef
  obtain ⟨hv', -, hf'⟩ := S.rk_flag hv'e' he'f'
  exact S.conn_along_faces hfe (hfc f f' hf hf') hf hv hve hef hv' hv'e' he'f'

end SurfaceRank

end FiniteChains.ASC

namespace FiniteChains.Davis

section

open Cell ASC

section
variable {M : ℕ} [NeZero M]

/-! ### The polygon with identified sides is a closed surface: the local conditions -/
/-! ### Arithmetic of the boundary cycle -/

theorem succ_mod_eq n m (h : n < m) : (n + 1) % m = if n + 1 = m then 0 else n + 1 := by
  split
  · simp_all
  · next he => exact Nat.mod_eq_of_lt (by omega)

/-- The predecessor of a position of the boundary cycle. -/
def fpred (p : Fin M) : Fin M := ⟨(p.val + (M - 1)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩

theorem fpred_val (p : Fin M) : (fpred p).val = if p.val = 0 then M - 1 else p.val - 1 := by
  have hM := Nat.pos_of_neZero M
  have h := p.isLt
  show (p.val + (M - 1)) % M = _
  split
  · simp_all
  · next he =>
      have hrw : p.val + (M - 1) = M + (p.val - 1) := by omega
      rw [hrw, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem fpred_add_one (p : Fin M) : fpred p + 1 = p := by
  grind [fin_succ_val, fpred_val, succ_mod_eq]

theorem fin_add_one_injective (a b : Fin M) (hab : a + 1 = b + 1) : a = b := by
  simp_all

theorem fpred_succ (p : Fin M) : fpred (p + 1) = p :=
  fin_add_one_injective _ _ (fpred_add_one (p + 1))

theorem fin_succ_ne_self (hM : 2 ≤ M) (p : Fin M) : p + 1 ≠ p := by
  aesop

end

variable {κ ι : Type u} {M : ℕ} [NeZero M] {vc : Fin M → κ} {ec : Fin M → ι}

/-- **The sides of the polygon are glued in pairs**: every edge of the surface comes from
exactly two positions of the boundary. -/
def EdgePairs (ec : Fin M → ι) :=
  ∀ i : Fin M, ∃ j : Fin M, j ≠ i ∧ ec j = ec i ∧ ∀ k : Fin M, ec k = ec i → k = i ∨ k = j

/-- **No side of the polygon becomes a loop**: the two endpoints of a side stay distinct after
the identification. -/
def NoLoopSide (vc : Fin M → κ) := ∀ i : Fin M, vc i ≠ vc (i + 1)

/-- The identification data of a polygon whose sides are glued in pairs. -/
structure PolygonData (vc : Fin M → κ) (ec : Fin M → ι) : Prop where
  /-- The polygon has at least three positions. -/
  three_le : 3 ≤ M
  /-- The sides are glued in pairs. -/
  pairs : EdgePairs ec
  /-- No side becomes a loop. -/
  noLoop : NoLoopSide vc
  /-- Every vertex of the surface occurs on the boundary. -/
  vc_surj : Function.Surjective vc
  /-- Every edge of the surface occurs on the boundary. -/
  ec_surj : Function.Surjective ec

variable (hc : Compat vc ec)

/-- In the face poset, `x < y` means that `x` is a proper face of `y`. -/
theorem lt_iff_plt {x y : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc y) ↔ plt vc ec x y := by
  constructor
  · rintro ⟨hle, hnle⟩
    rcases hle with h | h
    · exact absurd (Or.inl h.symm) hnle
    · exact h
  · intro h
    refine lt_of_le_of_ne (Or.inr h) ?_
    intro he
    have hxy : x = y := he
    exact plt_irrefl (vc := vc) (ec := ec) x (hxy ▸ h)

/-! ### The faces of a cell -/

/-- The vertices of a boundary edge. -/
theorem lt_bed_iff {i : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (bed (ec i))) ↔ (x = vtx (vc i) ∨ x = vtx (vc (i + 1))) := by
  rw [lt_iff_plt]
  cases x with
  | vtx v =>
      simp only [Cell.vtx.injEq]
      constructor
      · rintro ⟨j, hj, hv⟩
        rcases hc j i hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv with hv | hv
        · exact Or.inl (hv ▸ h1)
        · exact Or.inr (hv ▸ h2)
        · exact Or.inr (hv ▸ h1)
        · exact Or.inl (hv ▸ h2)
      · rintro (rfl | rfl)
        · exact ⟨i, rfl, Or.inl rfl⟩
        · exact ⟨i, rfl, Or.inr rfl⟩
  | _ => simp [plt]

/-- The vertices of a collar edge. -/
theorem lt_ced_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (ced p)) ↔ (x = cvx p ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt]

/-- The vertices of the edge `dia p`. -/
theorem lt_dia_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (dia p)) ↔ (x = vtx (vc p) ∨ x = cvx p) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-- The vertices of the edge `gdi p`. -/
theorem lt_gdi_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (gdi p)) ↔ (x = vtx (vc p) ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-- The vertices of a radius. -/
theorem lt_rad_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (rad p)) ↔ (x = ctr ∨ x = cvx p) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt]

/-- The faces through a boundary edge: the outer triangles at the positions carrying it. -/
theorem bed_lt_iff {i : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (bed (ec i)) < toS vc ec hc y) ↔ ∃ p : Fin M, ec p = ec i ∧ y = tr1 p := by
  rw [lt_iff_plt]
  cases y with
  | tr1 p =>
      constructor
      · intro h
        exact ⟨p, h.symm, rfl⟩
      · rintro ⟨p', hp', hy⟩
        have : p = p' := by injection hy
        exact (this ▸ hp').symm
  | _ => simp [plt]

/-- The faces through a collar edge. -/
theorem ced_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (ced p) < toS vc ec hc y) ↔ (y = tr2 p ∨ y = inn p) := by
  rw [lt_iff_plt]
  cases y <;> simp [plt, eq_comm]

/-- The faces through the edge `dia p`. -/
theorem dia_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (dia p) < toS vc ec hc y) ↔ (y = tr2 p ∨ y = tr1 (fpred p)) := by
  rw [lt_iff_plt]
  cases y with
  | tr1 s =>
      simp only [plt, Cell.tr1.injEq, reduceCtorEq, false_or]
      grind [fpred_succ, fpred_add_one]
  | tr2 s => simp [plt, eq_comm]
  | _ => simp [plt]

/-- The faces through the edge `gdi p`. -/
theorem gdi_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (gdi p) < toS vc ec hc y) ↔ (y = tr1 p ∨ y = tr2 p) := by
  rw [lt_iff_plt]
  cases y <;> simp [plt, eq_comm]

/-- The faces through a radius. -/
theorem rad_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (rad p) < toS vc ec hc y) ↔ (y = inn p ∨ y = inn (fpred p)) := by
  rw [lt_iff_plt]
  cases y with
  | inn s =>
      grind [plt, Cell.inn.injEq, fpred_succ, fpred_add_one]
  | _ => simp [plt]

/-- The proper faces of an outer triangle. -/
theorem lt_tr1_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (tr1 p)) ↔
      (x = bed (ec p) ∨ x = dia (p + 1) ∨ x = gdi p ∨
        x = vtx (vc p) ∨ x = vtx (vc (p + 1)) ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-- The proper faces of an inner triangle of the collar. -/
theorem lt_tr2_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (tr2 p)) ↔
      (x = ced p ∨ x = dia p ∨ x = gdi p ∨
        x = vtx (vc p) ∨ x = cvx p ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-- The proper faces of a triangle of the fan. -/
theorem lt_inn_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (inn p)) ↔
      (x = ced p ∨ x = rad p ∨ x = rad (p + 1) ∨
        x = ctr ∨ x = cvx p ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp_all [plt]

/-! ### The local closed surface conditions -/
/-! ### The incidence counts -/

theorem toS_inj {x y : Cell κ ι M} (h : toS vc ec hc x = toS vc ec hc y) : x = y := h

theorem fpred_ne_self (hM : 2 ≤ M) (p : Fin M) : fpred p ≠ p := by
  intro h
  have hp := fpred_add_one p
  simp_all

theorem not_lt_rk_zero {v z : Cell κ ι M} (hv : Cell.rk v = 0) (hz : Cell.rk z = 0)
    (h : toS vc ec hc v < toS vc ec hc z) : False := by
  have := rk_lt_of_plt ((lt_iff_plt hc).1 h)
  omega

theorem two_of_iff {A : Type*} {a b : A} {P : A → Prop}
    (h : ∀ x, P x ↔ x = a ∨ x = b) (hne : a ≠ b) : ExactlyTwo P :=
  ⟨a, b, hne,(h a).2 (.inl rfl),(h b).2 (.inr rfl), fun x => (h x).1⟩

/-- Every edge of the surface has exactly two endpoints. -/
theorem two_vertices_SCell (hd : PolygonData vc ec) :
    ∀ e : SCell vc ec hc, Cell.rk e = 1 → ExactlyTwo fun v : SCell vc ec hc => v < e := by
  intro e he
  cases e with
  | bed i =>
      obtain ⟨j, rfl⟩ := hd.ec_surj i
      exact two_of_iff (fun _ => lt_bed_iff hc) (by simp [SCell, hd.noLoop j])
  | ced p =>
      exact two_of_iff (fun _ => lt_ced_iff hc) (by
        simpa [SCell] using (fin_succ_ne_self (le_trans (by decide) hd.three_le) p).symm)
  | dia p => exact two_of_iff (fun _ => lt_dia_iff hc) (by simp)
  | gdi p => exact two_of_iff (fun _ => lt_gdi_iff hc) (by simp)
  | rad p => exact two_of_iff (fun _ => lt_rad_iff hc) (by simp)
  | _ => simp [Cell.rk] at he

/-- Every edge of the surface lies in exactly two triangles. -/
theorem two_faces_SCell (hd : PolygonData vc ec) :
    ∀ e : SCell vc ec hc, Cell.rk e = 1 → ExactlyTwo fun f : SCell vc ec hc => e < f := by
  intro e he
  cases e with
  | bed e' =>
      obtain ⟨i, rfl⟩ := hd.ec_surj e'
      obtain ⟨j, hji, hecj, huniq⟩ := hd.pairs i
      refine ⟨tr1 i, tr1 j, ?_, (bed_lt_iff hc).2 ⟨i, rfl, rfl⟩, (bed_lt_iff hc).2 ⟨j, hecj, rfl⟩, ?_⟩
      · grind
      · intro z hz
        obtain ⟨p, hp, rfl⟩ := (bed_lt_iff hc).1 hz
        grind
  | ced p => exact two_of_iff (fun _ => ced_lt_iff hc) (by simp)
  | dia p => exact two_of_iff (fun _ => dia_lt_iff hc) (by simp)
  | gdi p => exact two_of_iff (fun _ => gdi_lt_iff hc) (by simp)
  | rad p =>
      exact two_of_iff (fun _ => rad_lt_iff hc) (by
        simpa [SCell] using (fpred_ne_self (le_trans (by decide) hd.three_le) p).symm)
  | _ => simp [Cell.rk] at he


/-- A single incidence table for the three kinds of triangles: the vertices
are `a, b, c`, and the sides are `x = ab`, `y = bc`, and `z = ac`. -/
theorem triangleSides (hd : PolygonData vc ec) {f : SCell vc ec hc} (hf : Cell.rk f = 2) :
    ∃ a b c x y z : SCell vc ec hc,
      (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
       Cell.rk a = 0 ∧ Cell.rk b = 0 ∧ Cell.rk c = 0 ∧
       Cell.rk x = 1 ∧ Cell.rk y = 1 ∧ Cell.rk z = 1) ∧
      (∀ w, w < f ↔ w = x ∨ w = y ∨ w = z ∨ w = a ∨ w = b ∨ w = c) ∧
      (∀ w, w < x ↔ w = a ∨ w = b) ∧
      (∀ w, w < y ↔ w = b ∨ w = c) ∧
      (∀ w, w < z ↔ w = a ∨ w = c) := by
  have h p := (fin_succ_ne_self (M := M) (le_trans (by decide) hd.three_le) p).symm
  cases f with
  | tr1 p =>
      refine ⟨vtx (vc p), vtx (vc (p + 1)), cvx (p + 1), bed (ec p), dia (p + 1), gdi p,
        ?_, fun _ => lt_tr1_iff hc, fun _ => lt_bed_iff hc, fun _ => lt_dia_iff hc,
        fun _ => lt_gdi_iff hc⟩
      simp [SCell, Cell.rk, hd.noLoop p]
  | tr2 p =>
      refine ⟨vtx (vc p), cvx p, cvx (p + 1), dia p, ced p, gdi p,
        ?_, fun _ => (lt_tr2_iff hc).trans or_left_comm, fun _ => lt_dia_iff hc,
        fun _ => lt_ced_iff hc, fun _ => lt_gdi_iff hc⟩
      simp [SCell, Cell.rk, h]
  | inn p =>
      refine ⟨ctr, cvx p, cvx (p + 1), rad p, ced p, rad (p + 1),
        ?_, fun _ => (lt_inn_iff hc).trans or_left_comm, fun _ => lt_rad_iff hc,
        fun _ => lt_ced_iff hc, fun _ => lt_rad_iff hc⟩
      simp [SCell, Cell.rk, h]
  | _ => simp [Cell.rk] at hf

/-- Every vertex of a triangle lies in exactly two of its edges. -/
theorem two_edges_SCell (hd : PolygonData vc ec) :
    ∀ v f : SCell vc ec hc, Cell.rk v = 0 → Cell.rk f = 2 → v < f →
      ExactlyTwo fun e : SCell vc ec hc => v < e ∧ e < f := by
  intro v f hv hf hvf
  obtain ⟨a, b, c, x, y, z, H, hf', hx, hy, hz⟩ := triangleSides hc hd hf
  have hn : ∀ w : SCell vc ec hc, v < w → Cell.rk w ≠ 0 := by
    intro w h h0
    exact not_lt_rk_zero hc hv h0 h
  have : v = a ∨ v = b ∨ v = c := by grind
  rcases this with rfl | rfl | rfl
  · refine ⟨x, z, ?_⟩; grind
  · refine ⟨x, y, ?_⟩; grind
  · refine ⟨y, z, ?_⟩; grind

/-- Every cell of the surface is a face of a triangle. -/
theorem exists_face_SCell (hd : PolygonData vc ec) :
    ∀ x : SCell vc ec hc, ∃ f : SCell vc ec hc, Cell.rk f = 2 ∧ x ≤ f := by
  intro x
  cases x with
  | vtx v =>
      obtain ⟨i, rfl⟩ := hd.vc_surj v
      exact ⟨tr1 i, rfl, le_of_lt ((lt_tr1_iff hc).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  | bed e =>
      obtain ⟨i, rfl⟩ := hd.ec_surj e
      exact ⟨tr1 i, rfl, le_of_lt ((lt_tr1_iff hc).2 (Or.inl rfl))⟩
  | cvx p =>
      exact ⟨tr2 p, rfl,
        le_of_lt ((lt_tr2_iff hc).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
  | ced p => exact ⟨tr2 p, rfl, le_of_lt ((lt_tr2_iff hc).2 (Or.inl rfl))⟩
  | dia p => exact ⟨tr2 p, rfl, le_of_lt ((lt_tr2_iff hc).2 (Or.inr (Or.inl rfl)))⟩
  | gdi p => exact ⟨tr2 p, rfl, le_of_lt ((lt_tr2_iff hc).2 (Or.inr (Or.inr (Or.inl rfl))))⟩
  | tr1 p => exact ⟨tr1 p, rfl, le_refl _⟩
  | tr2 p => exact ⟨tr2 p, rfl, le_refl _⟩
  | ctr =>
      exact ⟨inn 0, rfl, le_of_lt ((lt_inn_iff hc).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  | rad p => exact ⟨inn p, rfl, le_of_lt ((lt_inn_iff hc).2 (Or.inr (Or.inl rfl)))⟩
  | inn p => exact ⟨inn p, rfl, le_refl _⟩

/-- Every triangle of the surface has a vertex. -/
theorem exists_vertex_SCell :
    ∀ f : SCell vc ec hc, Cell.rk f = 2 → ∃ v : SCell vc ec hc, Cell.rk v = 0 ∧ v < f := by
  intro f hf
  cases f with
  | tr1 p =>
      exact ⟨vtx (vc p), rfl, (lt_tr1_iff hc).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | tr2 p =>
      exact ⟨vtx (vc p), rfl, (lt_tr2_iff hc).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | inn p => exact ⟨ctr, rfl, (lt_inn_iff hc).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | _ => simp_all [Cell.rk]

/-- **The face poset of a polygon with identified sides satisfies the local conditions of a
two-dimensional closed cell structure**: every edge has exactly two endpoints, every edge lies
in exactly two triangles, and every vertex of a triangle lies in exactly two of its edges. -/
def surfaceRank_SCell (hd : PolygonData vc ec) : SurfaceRank (SCell vc ec hc) where
  rk := Cell.rk
  rk_lt_of_lt := by
    intro x y h
    exact rk_lt_of_plt ((lt_iff_plt hc).1 h)
  rk_le_two := rk_le_two
  two_vertices := two_vertices_SCell hc hd
  two_faces := two_faces_SCell hc hd
  two_edges := two_edges_SCell hc hd
  exists_face := exists_face_SCell hc hd
  exists_vertex := exists_vertex_SCell hc

/-- **Every edge of the subdivision of the surface lies in exactly two triangles.** -/
theorem edgeInTwoTriangles_SCell [DecidableEq κ] [DecidableEq ι] (hd : PolygonData vc ec) :
    EdgeInTwoTriangles (orderComplex (SCell vc ec hc)) :=
  (surfaceRank_SCell hc hd).edgeInTwoTriangles

end

section

open Cell ASC Relation
variable {κ ι : Type u} {M : ℕ} [NeZero M] {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)

/-! ### The links of the vertices of the surface are connected -/
/-! ### Elementary steps of a link -/

local instance (v : SCell vc ec hc) : Std.Symm (LinkAdj v) :=
  ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

/-- Any two members of a list of successive incident cells are connected in the link. -/
theorem connected_by_link_chain {v x y : Cell κ ι M} (l : List (Cell κ ι M))
    (hx : x ∈ l) (hy : y ∈ l)
    (hl : l.IsChain fun a b => plt vc ec v a ∧ plt vc ec v b ∧ (plt vc ec a b ∨ plt vc ec b a)) :
    ReflTransGen (LinkAdj (toS vc ec hc v)) (toS vc ec hc x) (toS vc ec hc y) := by
  let g := toS vc ec hc
  have chain : (l.map g).IsChain (LinkAdj (g v)) := by
    apply (List.isChain_map g).mpr
    exact hl.imp fun a b h => ⟨(lt_iff_plt hc).mpr h.1, (lt_iff_plt hc).mpr h.2.1,
      h.2.2.imp (le_of_plt hc) (le_of_plt hc)⟩
  by_cases he : x = y
  · subst y; exact .refl
  · exact (chain.imp fun _ _ => ReflTransGen.single).pairwise.forall
      (List.mem_map_of_mem hx) (List.mem_map_of_mem hy) (fun h => he h)

/-! ### The link of the centre -/

theorem ctr_lt_iff {y : Cell κ ι M} :
    (toS vc ec hc ctr < toS vc ec hc y) ↔ (∃ p : Fin M, y = rad p ∨ y = inn p) := by
  rw [lt_iff_plt]
  cases y <;> simp [plt]

theorem ctr_lt_rad r : toS vc ec hc ctr < toS vc ec hc (rad r) :=
  (lt_rad_iff hc).2 (Or.inl rfl)

theorem ctr_lt_inn r : toS vc ec hc ctr < toS vc ec hc (inn r) :=
  (lt_inn_iff hc).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- The centre has a single circular link, traversed by successively
passing through each inner triangle to the next radius. -/
theorem link_connected_ctr x y (hx : toS vc ec hc ctr < x)
    (hy : toS vc ec hc ctr < y) : ReflTransGen (LinkAdj (toS vc ec hc ctr)) x y := by
  let c := toS vc ec hc ctr
  have radius (p : Fin M) : ReflTransGen (LinkAdj c) (toS vc ec hc (rad 0)) (toS vc ec hc (rad p)) := by
    induction p using (measure Fin.val).wf.induction with
    | h p ih =>
      by_cases h : p.val = 0
      · rw [show p = 0 from Fin.ext h]
      refine (ih (fpred p) ?_).trans (connected_by_link_chain hc [rad (fpred p), inn (fpred p), rad p]
        (by simp) (by simp) ?_)
      · change (fpred p).val < p.val
        rw [fpred_val, if_neg h]
        omega
      · simp [List.isChain_cons_cons, plt, fpred_add_one]
  have key (z : Cell κ ι M) (h : c < toS vc ec hc z) :
      ReflTransGen (LinkAdj c) (toS vc ec hc (rad 0)) (toS vc ec hc z) := by
    obtain ⟨p, rfl | rfl⟩ := (ctr_lt_iff hc).mp h
    · exact radius p
    · exact (radius p).tail ⟨ctr_lt_rad hc p, h, Or.inl (le_of_plt hc (Or.inl rfl))⟩
  exact (symm_of _ (key x hx)).trans (key y hy)

/-! ### The link of a collar vertex -/

theorem cvx_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (cvx p) < toS vc ec hc y) ↔
      (y = ced p ∨ y = ced (fpred p) ∨ y = dia p ∨ y = gdi (fpred p) ∨ y = rad p ∨
        y = tr1 (fpred p) ∨ y = tr2 p ∨ y = tr2 (fpred p) ∨ y = inn p ∨ y = inn (fpred p)) := by
  rw [lt_iff_plt]
  have key : ∀ r : Fin M, (p = r + 1) ↔ (r = fpred p) := by
    grind [fpred_succ, fpred_add_one]
  cases y <;> simp [plt, key, eq_comm]

/-- The collar link is a cycle; list its cells in order, starting on the diagonal. -/
theorem link_connected_cvx q x y
    (hx : toS vc ec hc (cvx (q + 1)) < x) (hy : toS vc ec hc (cvx (q + 1)) < y) :
    ReflTransGen (LinkAdj (toS vc ec hc (cvx (q + 1)))) x y := by
  let l : List (Cell κ ι M) := [dia (q + 1), tr2 (q + 1), ced (q + 1), inn (q + 1),
    rad (q + 1), inn q, ced q, tr2 q, gdi q, tr1 q]
  have hmem (z : Cell κ ι M) (h : toS vc ec hc (cvx (q + 1)) < toS vc ec hc z) : z ∈ l := by
    have := (cvx_lt_iff hc).mp h
    simp [l]
    grind [fpred_succ]
  refine connected_by_link_chain hc l (hmem x hx) (hmem y hy) ?_
  simp [l, List.isChain_cons_cons, plt]

/-- From the incoming side to the outgoing one, through the three triangles at a corner. -/
def cornerArc (ec : Fin M → ι) (i : Fin M) : List (Cell κ ι M) :=
  [bed (ec (fpred i)), tr1 (fpred i), dia i, tr2 i, gdi i, tr1 i, bed (ec i)]

theorem conn_cornerArc {w : κ} {i : Fin M} {z : Cell κ ι M}
    (hi : vc i = w) (hz : z ∈ cornerArc ec i) :
    ReflTransGen (LinkAdj (toS vc ec hc (vtx w))) (toS vc ec hc z) (toS vc ec hc (bed (ec i))) := by
  refine connected_by_link_chain hc _ hz (by simp [cornerArc]) ?_
  simp [cornerArc, List.isChain_cons_cons, plt, hi, fpred_add_one]
  grind [fpred_add_one]

theorem conn_bedin_bed {w : κ} {i : Fin M} (hi : vc i = w) :
    ReflTransGen (LinkAdj (toS vc ec hc (vtx w))) (toS vc ec hc (bed (ec (fpred i))))
      (toS vc ec hc (bed (ec i))) :=
  conn_cornerArc hc hi (List.mem_cons_self ..)

/-- The corner arcs cover the link of every boundary vertex. -/
theorem conn_to_bed {w : κ} z (hz : toS vc ec hc (vtx w) < toS vc ec hc z) :
    ∃ i : Fin M, vc i = w ∧ ReflTransGen (LinkAdj (toS vc ec hc (vtx w))) (toS vc ec hc z)
      (toS vc ec hc (bed (ec i))) := by
  suffices ∃ i, vc i = w ∧ z ∈ cornerArc ec i by
    obtain ⟨i, hi, h⟩ := this
    exact ⟨i, hi, conn_cornerArc hc hi h⟩
  rw [lt_iff_plt] at hz
  cases z <;> simp [plt, cornerArc] at * <;> grind [fpred_succ]

/-! ### Passing from one corner to the next -/

/-- **Two corners of the polygon at the same vertex sharing a side**: the positions `i` and `j`
carry the same vertex, and one of the two sides through `i` is identified with one of the two
sides through `j`. -/
def CornerAdj (vc : Fin M → κ) (ec : Fin M → ι) i j :=
  vc i = vc j ∧ (ec i = ec j ∨ ec i = ec (fpred j) ∨ ec (fpred i) = ec j ∨
    ec (fpred i) = ec (fpred j))

theorem cornerAdj_symm {i j : Fin M} (h : CornerAdj vc ec i j) : CornerAdj vc ec j i := by
  obtain ⟨hv, hh⟩ := h
  refine ⟨hv.symm, ?_⟩
  grind

theorem vc_eq_of_reflTransGen {i j : Fin M} (h : ReflTransGen (CornerAdj vc ec) i j) :
    vc i = vc j := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.1

/-- **The corners of the polygon over one vertex of the surface form a single cycle.** -/
def CornersConnected (vc : Fin M → κ) (ec : Fin M → ι) :=
  ∀ i j : Fin M, vc i = vc j → ReflTransGen (CornerAdj vc ec) i j

theorem conn_corner_step {w : κ} {i j : Fin M} (hi : vc i = w) (hj : vc j = w)
    (h : CornerAdj vc ec i j) :
    ReflTransGen (LinkAdj (toS vc ec hc (vtx w))) (toS vc ec hc (bed (ec i)))
      (toS vc ec hc (bed (ec j))) := by
  obtain ⟨-, hh⟩ := h
  rcases hh with h | h | h | h
  · rw [h]
  · rw [h]
    exact conn_bedin_bed hc hj
  · have hb := conn_bedin_bed hc hi
    simpa [h] using symm_of _ hb
  · have hb := conn_bedin_bed hc hi
    rw [h] at hb
    exact (symm_of _ hb).trans (conn_bedin_bed hc hj)

theorem conn_corner {w : κ} {i j : Fin M} (hi : vc i = w)
    (h : ReflTransGen (CornerAdj vc ec) i j) :
    ReflTransGen (LinkAdj (toS vc ec hc (vtx w))) (toS vc ec hc (bed (ec i)))
      (toS vc ec hc (bed (ec j))) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b c hib hbc ih =>
      have hb := (vc_eq_of_reflTransGen hib).symm.trans hi
      have hcv := hbc.1.symm.trans hb
      exact ih.trans (conn_corner_step hc hb hcv hbc)

/-- **The link of a vertex of the identified boundary is connected.** -/
theorem link_connected_vtx (hcorners : CornersConnected vc ec) w x y
    (hx : toS vc ec hc (vtx w) < x) (hy : toS vc ec hc (vtx w) < y) :
    ReflTransGen (LinkAdj (toS vc ec hc (vtx w))) x y := by
  obtain ⟨i, hi, hxi⟩ := conn_to_bed hc x hx
  obtain ⟨j, hj, hyj⟩ := conn_to_bed hc y hy
  have hij := hcorners i j (by simp_all)
  exact (hxi.trans (conn_corner hc hi hij)).trans
    (symm_of _ hyj)

/-! ### The closed surface -/

/-- **Every vertex link of the subdivision of the surface is connected.** -/
theorem linkConnected_SCell hd (hcorners : CornersConnected vc ec) :
    LinkConnected (surfaceRank_SCell hc hd) := by
  intro v hv x y hx hy
  cases v with
  | vtx w => exact link_connected_vtx hc hcorners w x y hx hy
  | cvx p =>
      have hp := fpred_add_one p
      rw [← hp] at hx hy ⊢
      exact link_connected_cvx hc (fpred p) x y hx hy
  | ctr => exact link_connected_ctr hc x y hx hy
  | _ => simp_all [surfaceRank_SCell, Cell.rk]

/-- **The polygon with identified sides is a closed surface**: the local incidence conditions
hold and all vertex links are connected. -/
def closedSurfacePoset_SCell (hd : PolygonData vc ec) (hcorners : CornersConnected vc ec) :
    ClosedSurfacePoset (SCell vc ec hc) where
  toSurfaceRank := surfaceRank_SCell hc hd
  link_connected := linkConnected_SCell hc hd hcorners

end

open Cell ASC Relation Genus
variable (q : ℕ) [NeZero q]

section

omit [NeZero q]

/-! ### The nerve of the block of genus `q` is a closed surface -/
/-! ### Reading the labels -/

/-- Two positions of the boundary carry the same edge of the surface exactly when they agree on
the commutator, on the letter, and on the half of the side. -/
theorem gec_eq_iff' m n :
    gec q m = gec q n ↔
      (m.val / 2 / 4 = n.val / 2 / 4 ∧
        m.val / 2 % 4 % 2 = n.val / 2 % 4 % 2 ∧
        (m.val % 2 + (if 2 ≤ m.val / 2 % 4 then 1 else 0)) % 2
          = (n.val % 2 + (if 2 ≤ n.val / 2 % 4 then 1 else 0)) % 2) := by
  have hm2 : m.val % 2 = 0 ∨ m.val % 2 = 1 := by omega
  have hn2 : n.val % 2 = 0 ∨ n.val % 2 = 1 := by omega
  by_cases h2 : 2 ≤ m.val / 2 % 4 <;> by_cases h4 : 2 ≤ n.val / 2 % 4 <;>
    rcases hm2 with h1 | h1 <;> rcases hn2 with h3 | h3 <;>
    simp [gec, Prod.ext_iff, Fin.ext_iff, decide_eq_decide, h1, h2, h3, h4] <;> omega

end

/-! ### The polygon data of the surface of genus `q` -/

theorem genus_pairs : EdgePairs (gec q) := by
  intro i
  have hq := Nat.pos_of_neZero q
  have hi := i.isLt
  have hh : i.val / 2 / 4 < q := by omega
  have hmlt : 8 * (i.val / 2 / 4) + 2 * (if i.val / 2 % 4 < 2 then i.val / 2 % 4 + 2
      else i.val / 2 % 4 - 2) + (1 - i.val % 2) < 8 * q := by
    split_ifs <;> omega
  refine ⟨⟨_, hmlt⟩, ?_, ?_, ?_⟩
  · rw [Ne, Fin.ext_iff]
    simp only []
    split_ifs <;> omega
  · rw [gec_eq_iff']
    refine ⟨?_, ?_, ?_⟩ <;> simp only [] <;> split_ifs <;> omega
  · intro k hk
    rw [gec_eq_iff'] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hk8 := k.isLt
    rw [Fin.ext_iff, Fin.ext_iff]
    simp only []
    split_ifs at h3 ⊢ <;> omega

theorem genus_noLoop : NoLoopSide (gvc q) := by
  intro p
  rw [gvc_succ, gvc]
  split <;> simp

theorem genus_vc_surj : Function.Surjective (gvc q) := by
  rintro (_ | ⟨h, i⟩)
  · exact ⟨0, rfl⟩
  · refine ⟨⟨8 * h.val + (if i then 3 else 1), by split <;> omega⟩, ?_⟩
    cases i <;> simp [gvc, Fin.ext_iff] <;> omega

theorem genus_ec_surj : Function.Surjective (gec q) := by
  rintro ⟨h, i, b⟩
  refine ⟨⟨8 * h.val + (if i then 2 else 0) + (if b then 1 else 0), by split_ifs <;> omega⟩, ?_⟩
  cases i <;> cases b <;> simp [gec, Fin.ext_iff] <;> omega

/-- **The identification of the boundary of the `4q`-gon is a polygon gluing**: the sides are
glued in pairs, no side becomes a loop, and every vertex and every edge occurs. -/
theorem genus_polygonData : PolygonData (gvc q) (gec q) where
  three_le := by have := Nat.pos_of_neZero q; omega
  pairs := genus_pairs q
  noLoop := genus_noLoop q
  vc_surj := genus_vc_surj q
  ec_surj := genus_ec_surj q

/-! ### The corners of the polygon form one cycle -/

/-- The corner circuit visits offsets 0, 6, 4, 2 within each commutator,
then the first corner of the next commutator. -/
theorem conn_even_zero (p : Fin (8 * q)) (hp : p.val % 2 = 0) :
    ReflTransGen (CornerAdj (gvc q) (gec q)) 0 p := by
  let rank (i : Fin (8 * q)) := i.val / 8 * 8 + (8 - i.val % 8) % 8
  induction p using (measure rank).wf.induction with
  | h p ih =>
    by_cases h : p.val = 0
    · rw [show p = 0 from Fin.ext h]
    let m : Fin (8 * q) := ⟨if p.val % 8 = 0 ∨ p.val % 8 = 6 then p.val - 6 else p.val + 2,
      by split <;> omega⟩
    have hm : m.val % 2 = 0 := by dsimp [m]; split <;> omega
    have hlt : rank m < rank p := by dsimp [rank, m]; split <;> omega
    refine (ih m hlt hm).tail ⟨by simp [gvc, hp, hm], Or.inr (Or.inl ?_)⟩
    rw [gec_eq_iff', fpred_val, if_neg h]
    dsimp [m]
    split_ifs <;> omega

theorem genus_cornersConnected : CornersConnected (gvc q) (gec q) := by
  intro i j hij
  by_cases hi : i.val % 2 = 0
  · have hj : j.val % 2 = 0 := by grind [gvc]
    letI : Std.Symm (CornerAdj (gvc q) (gec q)) := ⟨fun _ _ h => cornerAdj_symm h⟩
    exact (symm_of _ (conn_even_zero q i hi)).trans (conn_even_zero q j hj)
  have hj : j.val % 2 ≠ 0 := by grind [gvc]
  by_cases h : i = j
  · subst j; exact .refl
  refine ReflTransGen.single ⟨hij, Or.inr (Or.inl ?_)⟩
  simp [gvc, hi, hj, Fin.ext_iff] at hij
  rw [gec_eq_iff', fpred_val, if_neg (by omega)]
  split_ifs <;> omega

/-! ### The closed surface -/

/-- **The nerve of the block of genus `q` is a closed surface.** -/
def genusClosedSurface :=
  closedSurfacePoset_SCell (gc q) (genus_polygonData q) (genus_cornersConnected q)

/-- The triangulation of the surface of genus `q` is two-dimensional. -/
theorem genus_chain_card_le_three {s : Finset (SCell (gvc q) (gec q) (gc q))}
    (hs : s ∈ (orderComplex (SCell (gvc q) (gec q) (gc q))).faces) : s.card ≤ 3 :=
  (genusClosedSurface q).toSurfaceRank.chain_card_le_three hs

end FiniteChains.Davis

namespace FiniteChains.Comb

open CategoryTheory Simplicial

/-- A bounded strictly increasing rank bounds the dimension of every actual
nondegenerate simplex of the poset nerve. -/
theorem orderNerve_nonDegenerate_dimension_le {P : Type u} [PartialOrder P]
    (rank : P → ℕ) (hrank : StrictMono rank) d (hbound : ∀ p, rank p ≤ d)
    {n : ℕ} s (hs : s ∈ (nerve P).nonDegenerate n) : n ≤ d := by
  have hstrict := hrank.comp ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).mp hs)
  let g : Fin (n + 1) → Fin (d + 1) := fun i => ⟨rank (s.obj i), Nat.lt_succ_of_le (hbound _)⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply hstrict.injective
    exact congrArg Fin.val hij
  simpa using Fintype.card_le_of_injective g hg

/-- The actual Mathlib nerve of a bounded ranked poset has the asserted dimension. -/
theorem orderNerve_hasDimensionLE {P : Type u} [PartialOrder P]
    (rank : P → ℕ) (hrank : StrictMono rank) d (hbound : ∀ p, rank p ≤ d) :
    (nerve P).HasDimensionLE d := by
  constructor
  intro n hn
  apply Set.eq_univ_of_forall
  intro s
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
  intro hs
  have h := orderNerve_nonDegenerate_dimension_le rank hrank d hbound s hs
  omega

end FiniteChains.Comb
