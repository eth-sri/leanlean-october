module

public import RequestProject.OrderNerveTwoComplex
public import RequestProject.QCubeCanonicalTwoCycles
public import RequestProject.GenusLoops

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u}

/-- Nonempty attaching words give connected genuine presentation poset models. -/
theorem presPos_isConnected (w : J → List (α × Bool)) (hw : ∀ j, w j ≠ []) :
    IsConnected (orderCx (PresPos w)) := by
  apply coneAdj_isConnected _
    (cylP_isConnected _ (by
      have h : ∀ x : Rose α, orderComponentLabel _ x = orderComponentLabel _ Rose.base := by
        intro x
        cases x with
        | base => rfl
        | mid i =>
            exact (orderComponentLabel_eq_of_le (Rose.mid_le_edg i false)).trans
              (orderComponentLabel_eq_of_le (Rose.base_le_edg i false)).symm
        | edg i b => exact (orderComponentLabel_eq_of_le (Rose.base_le_edg i b)).symm
      intro x y
      exact (orderComponentLabel_eq_iff _ _).mp ((h x).trans (h y).symm)))
  intro j
  exact ⟨_,
    0, CPos.cor, List.length_pos_iff.mpr (hw j), rfl⟩

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
section
variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j)

/-- Evaluating a word in the presentation group is its actual quotient image. -/
theorem presGroup_wordVal (l : List (α × Bool)) :
    wordVal (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ)) l =
      QuotientGroup.mk (FreeGroup.mk l) := DFunLike.congr_fun (by
    aesop : _ = QuotientGroup.mk' _) _

include hw in
/-- The relator words evaluate to one in their actual presentation group. -/
theorem presGroup_wordVal_eq_one (j : J) :
    wordVal (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ)) (w j) = 1 := by
  change FreeGroup.lift _ _ = 1
  rw [(by
    aesop : (FreeGroup.lift _) = QuotientGroup.mk' _), hw j]
  exact (QuotientGroup.eq_one_iff _).2
    (Subgroup.subset_normalClosure (Set.mem_range.2 ⟨j, rfl⟩))

/-- The genuine presentation cocycle with values in its actual presentation group. -/
def presGroupCocycle : OrdCocycle (PresPos w) (PresGroup ρ) :=
  presCoc w (fun i => QuotientGroup.mk (FreeGroup.of i)) (presGroup_wordVal_eq_one ρ w hw)

@[simp] theorem presGroupCocycle_monodromy :
    (presGroupCocycle ρ w hw).monodromy (ptBase w) = readingPresW ρ w hw := rfl

/-- Reading gives genuine group coordinates on every actual endpoint fibre of the universal cover. -/
def presUniversalFibreGroupEquiv (hpos : ∀ j, 0 < (w j).length)
    (v : PresPos w) :
    {p : UV (orderCx (PresPos w)) (ptBase w) // endV p = v} ≃ PresGroup ρ :=
  Equiv.ofBijective (fun p => (presGroupCocycle ρ w hw).readVertex (ptBase w) p.val) ⟨by
    intro p q h
    grind [fun ρ w hw hpos p q he hr => (presGroupCocycle ρ w hw).readVertex_fibre_injective _
        (readingPresW_injective w ρ hw hpos) p q he hr], by
    intro z
    obtain ⟨p, hp⟩ := endV_surjective
      (presPos_isConnected w (fun j => List.length_pos_iff.mp (hpos j))) v
    obtain ⟨q, hq, hz⟩ := (presGroupCocycle ρ w hw).readVertex_fibre_surjective
      (ptBase w) (readingPresW_surjective ρ w hw) p z
    exact ⟨⟨q, hq.trans hp⟩, hz⟩⟩

end
end FiniteChains.PresModel
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb Cell
/-! Exact boundary incidences and cocycle values of the genuine marked loops. -/
variable (q : ℕ) [NeZero q]

def markedBoundaryPos (x : Fin q × Bool) (b : Bool) : Fin (8 * q) :=
  ⟨8 * x.1.val + (if x.2 then 2 else 0) + (if b then 1 else 0), by
    grind⟩

omit [NeZero q] in
theorem markedBoundaryPos_mod (x : Fin q × Bool) (b : Bool) :
    (markedBoundaryPos q x b).val / 2 % 4 = if x.2 then 1 else 0 := by
  grind [markedBoundaryPos]

omit [NeZero q] in
theorem markedBoundaryPos_par (x : Fin q × Bool) (b : Bool) :
    (markedBoundaryPos q x b).val % 2 = if b then 1 else 0 := by
  grind [markedBoundaryPos]

omit [NeZero q] in
theorem gvc_markedBoundaryPos_false (x : Fin q × Bool) :
    gvc q (markedBoundaryPos q x false) = none := by
  grind [gvc, markedBoundaryPos]

omit [NeZero q] in
theorem gvc_markedBoundaryPos_true (x : Fin q × Bool) :
    gvc q (markedBoundaryPos q x true) = some x := by
  rw [gvc, markedBoundaryPos_par]
  apply congrArg some
  apply Prod.ext
  all_goals grind [markedBoundaryPos]

omit [NeZero q] in
theorem gec_markedBoundaryPos (x : Fin q × Bool) (b : Bool) :
    gec q (markedBoundaryPos q x b) = (x.1, x.2, b) := by
  apply Prod.ext
  · grind [gec, markedBoundaryPos]
  · change (_,
      _) = (x.2, b)
    rw [markedBoundaryPos_mod, markedBoundaryPos_par]
    aesop

theorem markedBoundaryPos_succ (x : Fin q × Bool) :
    markedBoundaryPos q x false + 1 = markedBoundaryPos q x true := by
  apply Fin.ext
  rw [fin_succ_val]
  exact Nat.mod_eq_of_lt ((markedBoundaryPos q x true).isLt)

theorem gvc_markedBoundaryPos_end (x : Fin q × Bool) :
    gvc q (markedBoundaryPos q x true + 1) = none := by
  rw [gvc, if_pos]
  rw [fin_succ_val, Nat.mod_eq_of_lt (by
    grind [markedBoundaryPos] : _ < 8 * q)]
  grind [markedBoundaryPos_par]

theorem gSig_boundary_path (x : Fin q × Bool) :
    gSig q (x.1.val, x.2) =
      bdEdge (gc q) (markedBoundaryPos q x false) ++ bdEdge (gc q) (markedBoundaryPos q x true) := by
  rw [gSig, Nat.mod_eq_of_lt x.1.isLt]
  change pPath _ (8 * x.1.val + (if x.2 then 2 else 0)) = _
  rw [pPath_eq]
  have h₀ : cyc _ (8 * x.1.val + (if x.2 then 2 else 0)) =
      markedBoundaryPos q x false := by
    apply Fin.ext
    exact
      Nat.mod_eq_of_lt ((markedBoundaryPos q x false).isLt)
  have h₁ : cyc _ (8 * x.1.val + (if x.2 then 2 else 0) + 1) =
      markedBoundaryPos q x true := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (markedBoundaryPos q x true).isLt
  grind

variable {G : Type v} [Group G]
  (c : OrdCocycle (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q)))) G)

def boundaryMarkValue (d : OrdCocycle (SCell (gvc q) (gec q) (gc q)) G) (x : Fin q × Bool) : G :=
  d.val (.vtx none) (.bed (x.1, x.2, false)) *
    (d.val (.vtx (some x)) (.bed (x.1, x.2, false)))⁻¹ *
    (d.val (.vtx (some x)) (.bed (x.1, x.2, true)) *
      (d.val (.vtx none) (.bed (x.1, x.2, true)))⁻¹)

theorem read_gSig_boundaryMarkValue (x : Fin q × Bool) :
    c.readPath (gSig q (x.1.val, x.2)) = boundaryMarkValue q (barycentricCocycle c) x := by
  rw [gSig_boundary_path, OrdCocycle.readPath_append, read_bdEdge, read_bdEdge,
    markedBoundaryPos_succ]
  simp [cV, cE, gvc_markedBoundaryPos_false, gvc_markedBoundaryPos_true, gvc_markedBoundaryPos_end, gec_markedBoundaryPos, boundaryMarkValue, toS]

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb Cell
/-! Distinguished first-edge detection for the actual geometric marking loops. -/
variable (q : ℕ) [NeZero q]

abbrev MarkingSurfaceCell := SCell (gvc q) (gec q) (gc q)
abbrev MarkingSurfaceEdge := (orderCx (NeSpx (cmpRel (MarkingSurfaceCell q)))).E

def markingBaseCell : MarkingSurfaceCell q := .vtx none
def markingMidCell (i : Fin q × Bool) : MarkingSurfaceCell q := .vtx (some i)
def markingBedCell (i : Fin q × Bool) (b : Bool) : MarkingSurfaceCell q :=
  .bed (i.1, i.2, b)

theorem markingBaseLe (i : Fin q × Bool) (b : Bool) :
    markingBaseCell q ≤ markingBedCell q i b := by
  cases b with
  | false =>
    simpa  [cV, cE, gvc_markedBoundaryPos_false, gec_markedBoundaryPos,
      markingBaseCell, markingBedCell, toS] using
      cV_le_cE (gc q) (markedBoundaryPos q i false)
  | true =>
    simpa  [cV, cE, gvc_markedBoundaryPos_end, gec_markedBoundaryPos,
      markingBaseCell, markingBedCell, toS] using
      cV1_le_cE (gc q) (markedBoundaryPos q i true)

theorem markingMidLe (i : Fin q × Bool) (b : Bool) :
    markingMidCell q i ≤ markingBedCell q i b := by
  cases b with
  | false =>
    simpa  [markedBoundaryPos_succ, cV, cE, gvc_markedBoundaryPos_true,
      gec_markedBoundaryPos, markingMidCell, markingBedCell, toS] using
      cV1_le_cE (gc q) (markedBoundaryPos q i false)
  | true =>
    simpa  [cV, cE, gvc_markedBoundaryPos_true, gec_markedBoundaryPos,
      markingMidCell, markingBedCell, toS] using
      cV_le_cE (gc q) (markedBoundaryPos q i true)

def markingBaseFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingBaseCell q), spx2 (markingBaseLe q i b)),
    spx1_le_spx2_left (markingBaseLe q i b)⟩

def markingBedBaseFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingBedCell q i b), spx2 (markingBaseLe q i b)),
    spx1_le_spx2_right (markingBaseLe q i b)⟩

def markingMidFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingMidCell q i), spx2 (markingMidLe q i b)),
    spx1_le_spx2_left (markingMidLe q i b)⟩

def markingBedMidFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingBedCell q i b), spx2 (markingMidLe q i b)),
    spx1_le_spx2_right (markingMidLe q i b)⟩

/-- The edge detecting the marking `i`, traversed positively at its start. -/
def markingFirstEdge (i : Fin q × Bool) : MarkingSurfaceEdge q := markingBaseFlag q i false

def markingTail (i : Fin q × Bool) : List (MarkingSurfaceEdge q × Bool) :=
  [(markingBedBaseFlag q i false, false),
    (markingBedMidFlag q i false, true),
    (markingMidFlag q i false, false),
    (markingMidFlag q i true, true),
    (markingBedMidFlag q i true, false),
    (markingBedBaseFlag q i true, true),
    (markingBaseFlag q i true, false)]

/-- This is an equality of the original geometric paths, before passing to
path chains or projecting any cover sheets. -/
theorem gSig_first_edge (i : Fin q × Bool) :
    gSig q (i.1.val, i.2) = (markingFirstEdge q i, true) :: markingTail q i := by
  rw [gSig_boundary_path]
  simp  [bdEdge, markedBoundaryPos_succ, cV, cE,
    gvc_markedBoundaryPos_false, gvc_markedBoundaryPos_true,
    gvc_markedBoundaryPos_end, gec_markedBoundaryPos]
  rfl

theorem markingBaseFlag_eq_iff (i j : Fin q × Bool) (b c : Bool) :
    markingBaseFlag q i b = markingBaseFlag q j c ↔ i = j ∧ b = c := by
  constructor
  · intro h
    have ht := congrArg (fun e  => e.1.2.1) h
    change {markingBaseCell q, markingBedCell q i b} =
      {markingBaseCell q, markingBedCell q j c} at ht
    have hm : markingBedCell q i b ∈
        ({markingBaseCell q, markingBedCell q j c} : Finset _) := by
      grind
    simp   at hm
    rcases hm with hm | hm
    · cases hm
    · have he  := Cell.bed.inj hm
      grind
  grind

theorem markingFirstEdge_injective : Function.Injective (markingFirstEdge q) := fun i j h => ((markingBaseFlag_eq_iff q i j false false).mp h).1

theorem markingFirstEdge_ne_base_true (i j : Fin q × Bool) :
    markingFirstEdge q i ≠ markingBaseFlag q j true := by
  grind [markingBaseFlag_eq_iff, markingFirstEdge]

theorem markingFirstEdge_ne_mid (i j : Fin q × Bool) (b : Bool) :
    markingFirstEdge q i ≠ markingMidFlag q j b := by
  intro h
  cases (Finset.singleton_inj.mp (congrArg (fun e  => e.1.1.1) h))

theorem markingFirstEdge_ne_bed_base (i j : Fin q × Bool) (b : Bool) :
    markingFirstEdge q i ≠ markingBedBaseFlag q j b := by
  intro h
  cases (Finset.singleton_inj.mp (congrArg (fun e  => e.1.1.1) h))

theorem markingFirstEdge_ne_bed_mid (i j : Fin q × Bool) (b : Bool) :
    markingFirstEdge q i ≠ markingBedMidFlag q j b := by
  intro h
  cases (Finset.singleton_inj.mp (congrArg (fun e  => e.1.1.1) h))

/-- No marking's tail uses any distinguished edge, in either orientation. -/
theorem markingTail_avoids_firstEdge (i j : Fin q × Bool)
    (a : MarkingSurfaceEdge q × Bool) (ha : a ∈ markingTail q j) :
    a.1 ≠ markingFirstEdge q i := by
  simp  [markingTail] at ha
  all_goals grind [markingFirstEdge_ne_bed_base, markingFirstEdge_ne_bed_mid, markingFirstEdge_ne_mid, markingFirstEdge_ne_base_true]

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb Cell
/-! The actual marked loops control all nonabelian surface monodromy. -/
variable (q : ℕ) [NeZero q] {G : Type v} [Group G]
  {Ω : Type w} [MulAction G Ω]
  (d : OrdCocycle (SCell (gvc q) (gec q) (gc q)) G) (x₀ : Ω)

def boundaryVertexSection : KVtx q → Ω
  | none => x₀
  | some x => d.val (.vtx (some x)) (.bed (x.1, x.2, false)) •
      ((d.val (.vtx none) (.bed (x.1, x.2, false)))⁻¹ • x₀)

def boundaryEdgeSection (e : IEdg q) : Ω := (d.val (.vtx none) (.bed e))⁻¹ • x₀

theorem boundarySection_none (e : IEdg q) :
    d.val (.vtx none) (.bed e) • boundaryEdgeSection q d x₀ e =
      boundaryVertexSection q d x₀ none :=
  smul_inv_smul _ _

theorem boundarySection_midpoint
    (hm : ∀ x : Fin q × Bool, boundaryMarkValue q d x • x₀ = x₀) (e : IEdg q) :
    d.val (.vtx (some (e.1, e.2.1))) (.bed e) • boundaryEdgeSection q d x₀ e =
      boundaryVertexSection q d x₀ (some (e.1, e.2.1)) := by
  obtain ⟨h, b, t⟩ := e
  cases t with
  | false => rfl
  | true =>
    simpa  [boundaryMarkValue, boundaryVertexSection, boundaryEdgeSection,
      mul_smul] using (congrArg (fun z => d.val (.vtx (some (h, b))) (.bed (h, b, false)) •
      ((d.val (.vtx none) (.bed (h, b, false)))⁻¹ • z)) (hm (h, b)))

theorem boundarySection_incident
    (hm : ∀ x : Fin q × Bool, boundaryMarkValue q d x • x₀ = x₀)
    (v : KVtx q) (e : IEdg q) (hv : v = none ∨ v = some (e.1, e.2.1)) :
    d.val (.vtx v) (.bed e) • boundaryEdgeSection q d x₀ e = boundaryVertexSection q d x₀ v := by
  grind [boundarySection_none, boundarySection_midpoint]

variable (c : OrdCocycle (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q)))) G)

/-- A point fixed by the actual marked loops extends to a flat section on the
actual subdivided surface. This is a statement for every group action. -/
theorem genus_exists_flat_section
    (hm : ∀ x : Fin q × Bool, c.readPath (gSig q (x.1.val, x.2)) • x₀ = x₀) :
    ∃ s : NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) → Ω,
      c.IsFlatSection s ∧ s (gBase q) = x₀ := by
  let d := barycentricCocycle c
  obtain ⟨s, hs, hv, _⟩ := exists_flat_section d
    _ _
    fun p => ⟨boundarySection_incident q d x₀ (fun x => Eq.mpr (id (congrArg (fun _a => _a • x₀ = x₀) (Eq.symm (read_gSig_boundaryMarkValue q c x)))) (hm x)) _ _ (by
        unfold gvc
        split_ifs with hp
        · simp
        · exact Or.inr rfl),
        boundarySection_incident q d x₀ (fun x => Eq.mpr (id (congrArg (fun _a => _a • x₀ = x₀) (Eq.symm (read_gSig_boundaryMarkValue q c x)))) (hm x)) _ _ (by
          have hv := fin_succ_val p
          by_cases he : (p + 1).val % 2 = 0
          · simp_all [gvc]
          · have hs : (p + 1).val = p.val + 1 := by
              rw [hv]
              apply Nat.mod_eq_of_lt
              by_contra hn
              have hn' : p.val + 1 = 8 * q := by omega
              simp_all
            grind [gvc, gec])⟩
  refine ⟨barycentricSection c s, barycentricSection_flat c s hs, ?_⟩
  rw [gBase, barycentricSection_spx1]
  aesop

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
section
/-! Agreement on the genuine genus markings determines all surface monodromy. -/
variable (q : ℕ) [NeZero q] {G : Type v} [Group G]
  (c d : OrdCocycle (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q)))) G)

local instance genusSurfacePi1Group : Group
    (Pi1 (orderCx (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))))) (gBase q)) :=
  @Pi1.instGroup (orderCx (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))))) (gBase q)

/-- The marked equalities give the actual vertex gauge needed to glue the old
and base cocycles along the surface in the geometric mapping cylinder. -/
theorem genus_cocycle_gauge_of_marked
    (hm : ∀ x : Fin q × Bool,
      c.readPath (gSig q (x.1.val, x.2)) = d.readPath (gSig q (x.1.val, x.2))) :
    ∃ k : NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) → G,
      k (gBase q) = 1 ∧ ∀ {a b}, a ≤ b → c.val a b * k b = k a * d.val a b := by
  obtain ⟨s, hs, hb⟩ := genus_exists_flat_section q
    OrdCocycle.comparisonOne _ (by
    intro x
    rw [OrdCocycle.comparisonOne_fixed_iff]
    exact hm x : ∀ x : Fin q × Bool, (OrdCocycle.product c d).readPath _ •
      OrdCocycle.comparisonOne = OrdCocycle.comparisonOne)
  refine ⟨fun a => (s a).val, congrArg OrdCocycle.ComparisonPoint.val hb, ?_⟩
  intro a b hab
  exact (mul_inv_eq_iff_eq_mul).mp (congrArg OrdCocycle.ComparisonPoint.val (hs hab))

end
open PresModel BlockFamily
/-!
# The theorem applied to the block of the article, over the closed surface of genus `q`

This file feeds the genuine closed surface of genus `q` into the general theorem
`FiniteChains.Davis.injective_substHomF_of_surfaceW`.

The nerve of the block is the flag triangulation of the closed orientable surface of genus `q`
carried by the face poset `SCell (gvc q) (gec q)` of the `4q`-gon with its sides glued in pairs
according to the surface word `∏_{h<q} a_h b_h a_h⁻¹ b_h⁻¹`.  The marking
`FiniteChains.Davis.surfAtt` sends the boundary of the polygon onto the attaching circle of the
relator of the block, so that the side `4h` of the polygon reads the generator `a_h` and the
side `4h+1` reads `b_h`; the polygon itself is filled by the triangles of the surface, whence
`FiniteChains.Davis.Genus.genus_hfilling`, the hypothesis (B1) of the substitution.

* `FiniteChains.Davis.Genus.genusW` — the words of the presentation: the chosen words of the
  retained relators, and the surface word for the relator of the block;
* `FiniteChains.Davis.Genus.genusAtt` — the attaching map of the block, i.e. the marking of the
  surface;
* `FiniteChains.Davis.Genus.genus_hread` — the loop of the distinguished generator `(h, i)`
  reads exactly the letter `a_h`, resp. `b_h`;
* `FiniteChains.Davis.Genus.injective_substHomF_genus` — **the theorem applied to the block**:
  the structural homomorphism of the simultaneous substitution by the block of genus `q` is
  injective.
-/

variable {α : Type} (a b : ℕ → α) (q : ℕ) [NeZero q]

/-- The word read by the loop of the distinguished generator `x = (h, i)`: the letter `a_h` for
`i = false`, the letter `b_h` for `i = true`. -/
def genusLw (_ : PUnit) (x : ℕ × Bool) : List (α × Bool) :=
  [sLet a b (4 * (x.1 % q) + (if x.2 then 1 else 0))]

/-! ### The reading -/

omit [NeZero q] in
theorem genus_index (x : ℕ × Bool) :
    8 * (x.1 % q) + (if x.2 then 2 else 0)
      = 2 * (4 * (x.1 % q) + (if x.2 then 1 else 0)) := by
  rcases x with ⟨n, i⟩
  cases i
  · show 8 * (n % q) + 0 = 2 * (4 * (n % q) + 0)
    ring
  · show 8 * (n % q) + 2 = 2 * (4 * (n % q) + 1)
    ring

theorem genus_index_lt (x : ℕ × Bool) :
    4 * (x.1 % q) + (if x.2 then 1 else 0) < (surfWord a b q).length := by
  have hq : x.1 % q < q := Nat.mod_lt _ (Nat.pos_of_neZero q)
  rw [surfWord_length]
  rcases x with ⟨n, i⟩
  cases i
  · show 4 * (n % q) + 0 < 4 * q
    simp at hq ⊢
    omega
  · show 4 * (n % q) + 1 < 4 * q
    simp at hq ⊢
    omega

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
section
/-!
Finite marking of the genus block. The canonical loops are indexed by `Fin q × Bool`,
so there is one marking for each of the paper's `2q` distinguished generators.
This proves the filling and group injectivity for these actual loops; it does not assert
(B2), (B3), or a comparison with topological second homotopy groups.
-/

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (a b : ℕ → α)
  (q : ℕ) [NeZero q]

abbrev finiteSig (x : Fin q × Bool) := gSig q (x.1.val, x.2)

def finitePairs (q : ℕ) : List ((Fin q × Bool) × (Fin q × Bool)) :=
  (List.finRange q).map fun h => ((h, false), (h, true))

omit [NeZero q] in
/-- Reindexing the surface word by the finite set of its handles. -/
theorem commWord_finitePairs {G : Type} [Group G] (f : ℕ × Bool → G) :
    commWord (fun x : Fin q × Bool => f (x.1.val, x.2)) (finitePairs q) =
      commWord f (genPairs q) := by
  simp  [finitePairs, genPairs, commWord]
  rw [← (List.map_coe_finRange_eq_range ), List.map_map]
  rfl

local instance genusPi1Group : Group
    (Pi1 (orderCx (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))))) (gBase q)) :=
  @Pi1.instGroup (orderCx (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))))) (gBase q)

/-- The finite list of marked loops bounds the canonical surface polygon. -/
theorem finite_hfilling :
    commWord (fun x : Fin q × Bool =>
      Pi1.mk (⟨finiteSig q x, isPath_gSig q (x.1.val, x.2)⟩ :
        Loop (orderCx (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))))) (gBase q)))
      (finitePairs q) = 1 := (commWord_finitePairs q _).trans (genus_hfilling q)

abbrev finiteLw (_ : PUnit.{1}) (x : Fin q × Bool) : List (α × Bool) :=
  genusLw a b q (PUnit.unit.{1} : PUnit.{1}) (x.1.val, x.2)

end
/-! Structural group injectivity for substitution of arbitrary words in a finite genus block. -/

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

/-- Named generators for the two loops of a handle, extended periodically. -/
def namedA (h : ℕ) : α ⊕ (Fin q × Bool) :=
  Sum.inr (⟨h % q, Nat.mod_lt _ (Nat.pos_of_neZero q)⟩, false)

def namedB (h : ℕ) : α ⊕ (Fin q × Bool) :=
  Sum.inr (⟨h % q, Nat.mod_lt _ (Nat.pos_of_neZero q)⟩, true)

abbrev namedPres := SurfaceWordExpansion.expandedRel ρ u (finitePairs q)

theorem namedPres_surface : namedPres ρ q u (Sum.inr PUnit.unit) =
    FreeGroup.mk (surfWord (namedA (α := α) q) (namedB (α := α) q) q) := by
  change commWord (fun x => FreeGroup.of _) _ = _
  have h : (fun x  =>
      FreeGroup.mk (genLw (namedA  q) (namedB (α := α) q) (x.1.val, x.2))) =
        (fun x => FreeGroup.of (Sum.inr x)) := by
    funext x
    obtain ⟨h, b⟩ := x
    cases b <;> simp [genLw, namedA, namedB, (Nat.mod_eq_of_lt h.isLt)] <;> rfl
  rw [← h, commWord_finitePairs q (fun x =>
    FreeGroup.mk _)]
  exact (mk_surfWord _ _ q).symm

theorem namedLw_eq (s : PUnit.{1}) (x : Fin q × Bool) :
    finiteLw (namedA (α := α) q) (namedB (α := α) q) q s x = [(Sum.inr x, true)] := by
  obtain ⟨h, b⟩ := x
  have hm  := Nat.mod_eq_of_lt h.isLt
  cases b
  · change [_] = _
    simp_all [sLet, namedA]
  · change [_] = _
    grind [sLet, namedB]

variable (T : SpanningTree (orderCx (QOld (cmpRel (SCell (gvc q) (gec q) (gc q))))))

variable (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open ASC
/-! Integral chain collapse of the actual genus block, chosen independently of a cycle. -/

variable (q : ℕ) [NeZero q]

abbrev GenusVertex := SCell (gvc q) (gec q) (gc q)

instance genusVertexLinearOrder : LinearOrder (GenusVertex q) := by
  classical
  exact LinearOrder.lift' (toLinearExtension : GenusVertex q → LinearExtension (GenusVertex q))
    (fun _ _ h => h)

/-- A collapse of the genus block that removes each positive corner cube through its cut facet. -/
theorem exists_genus_pairCollapse :
    ∃ lp : List (Cube (GenusVertex q) × (Cube (GenusVertex q) ⊕ Finset (GenusVertex q))),
      Collapse.IsPairCollapse (spineInc (orderComplex (GenusVertex q))) lp
        (topCubes (orderComplex (GenusVertex q))) ∧
      ∀ p ∈ lp, p.1 = posCube (freeSet p.1) → p.2 = Sum.inr (freeSet p.1) :=
  let ⟨_, hl⟩ := genus_spine_collapse q
  exists_cut_pairCollapse (Finset.Subset.refl _) hl

def genusChainCollapse := Classical.choose (exists_genus_pairCollapse q)

theorem genusChainCollapse_isPairCollapse :
    Collapse.IsPairCollapse (spineInc (orderComplex (GenusVertex q))) (genusChainCollapse q)
      (topCubes (orderComplex (GenusVertex q))) :=
  (Classical.choose_spec (exists_genus_pairCollapse q)).1

theorem genusChainCollapse_positive_pair
    (p : Cube (GenusVertex q) × (Cube (GenusVertex q) ⊕ Finset (GenusVertex q)))
    (hp : p ∈ genusChainCollapse q) (hpos : p.1 = posCube (freeSet p.1)) :
    p.2 = Sum.inr (freeSet p.1) :=
  (Classical.choose_spec (exists_genus_pairCollapse q)).2 p hp hpos

theorem genusChainCollapse_old_face_nonpositive
    (t g : Cube (GenusVertex q))
    (hp : (t, Sum.inl g) ∈ genusChainCollapse q) : t ≠ posCube (freeSet t) := by
  intro ht
  cases (genusChainCollapse_positive_pair q (t, Sum.inl g) hp ht)

open RACG Mirror
/-! Surviving cells of the actual chosen truncated genus-block collapse. -/

abbrev GenusTruncatedCell := TruncatedCell (cmpRel (GenusVertex q))

def genusSpineCellSet : Set (GenusTruncatedCell q) :=
  {c | truncatedCellDimension c ≤ 2 ∧
    truncatedFaceIndex c ∉ (genusChainCollapse q).map Prod.snd}

/-- The cells of the actual spine, retaining their face order. -/
def GenusSpineCell := {c : GenusTruncatedCell q // c ∈ genusSpineCellSet q}

instance : PartialOrder (GenusSpineCell q) := Subtype.partialOrder _

instance : Finite (GenusSpineCell q) :=
  Finite.of_injective (fun c : GenusSpineCell q => truncatedFaceIndex c.1)
    (fun _ _ h => Subtype.ext (truncatedFaceIndex_injective h))

theorem genus_removedFace_dimension (c : GenusTruncatedCell q)
    (hc : truncatedFaceIndex c ∈ (genusChainCollapse q).map Prod.snd) :
    truncatedCellDimension c = 2 := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hc
  have hi := (genusChainCollapse_isPairCollapse q).pair_inc hp
  cases c with
  | inl c =>
    have hd : (freeSet (qCubeToCoordinate c.1)).card = 2 := by
      grind [truncatedFaceIndex, spineInc]
    simp_all [truncatedCellDimension]
  | inr σ =>
    change σ.1.card - 1 = 2
    rw [(by
      grind [truncatedFaceIndex, spineInc] : IsTri (orderComplex (GenusVertex q)) σ.1).2]

/-- Every vertex and edge survives, since all chosen faces have dimension two. -/
theorem genusSpineCellSet_of_dimension_lt_two (c : GenusTruncatedCell q)
    (hc : truncatedCellDimension c < 2) : c ∈ genusSpineCellSet q := by
  grind [genus_removedFace_dimension, genusSpineCellSet]

theorem genusSpineCell_dimension_le_two (c : GenusSpineCell q) :
    truncatedCellDimension c.1 ≤ 2 := c.2.1

theorem genus_simplex_mem_faces {σ : Finset (GenusVertex q)}
    (hσ : IsSimplex (cmpRel (GenusVertex q)) σ) :
    σ ∈ (orderComplex (GenusVertex q)).faces := fun a ha b hb _ => (isSimplex_cmpRel_iff.mp hσ) a ha b hb

theorem genus_oldCell_removed_iff_dimension_three
    (c : QOld (cmpRel (GenusVertex q))) :
    qCubeToCoordinate c.1 ∈ (genusChainCollapse q).map Prod.fst ↔
      truncatedCellDimension (Sum.inl c : GenusTruncatedCell q) = 3 := by
  constructor
  · intro hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    have ht := (genusChainCollapse_isPairCollapse q).top_mem hp
    rw [he] at ht
    simpa [truncatedCellDimension] using (mem_topCubes.mp ht).2
  · intro hd
    obtain ⟨f, hf⟩ := (genusChainCollapse_isPairCollapse q).covers (by
      apply mem_topCubes.mpr
      rw [freeSet_qCubeToCoordinate]
      exact ⟨genus_simplex_mem_faces q c.1.isSimplex, hd⟩) <;> grind

theorem genusTruncatedCell_dimension_le_three (c : GenusTruncatedCell q) :
    truncatedCellDimension c ≤ 3 := by
  cases c with
  | inl c => exact genus_chain_card_le_three q (genus_simplex_mem_faces q c.1.isSimplex)
  | inr σ =>
    have hs := genus_chain_card_le_three q (genus_simplex_mem_faces q σ.2.2)
    grind [truncatedCellDimension]

theorem genus_cutCell_dimension_le_two (σ : CutCell (cmpRel (GenusVertex q))) :
    truncatedCellDimension (Sum.inr σ : GenusTruncatedCell q) ≤ 2 := by
  have hs := genus_chain_card_le_three q (genus_simplex_mem_faces q σ.2.2)
  simp_all [truncatedCellDimension]

/-- Exact survival criterion: remove precisely the chosen top cells and their chosen faces. -/
theorem genusSpineCellSet_iff_survives (c : GenusTruncatedCell q) :
    c ∈ genusSpineCellSet q ↔
      truncatedFaceIndex c ∉ (genusChainCollapse q).map Prod.snd ∧
      (match c with
        | .inl d => qCubeToCoordinate d.1 ∉ (genusChainCollapse q).map Prod.fst
        | .inr _ => True) := by
  cases c with
  | inl c =>
    have hmax := genusTruncatedCell_dimension_le_three q (Sum.inl c)
    dsimp only
    rw [genus_oldCell_removed_iff_dimension_three]
    constructor
    · intro h
      exact ⟨h.2, by have := h.1; omega⟩
    · rintro ⟨hf, ht⟩
      exact ⟨by omega, hf⟩
  | inr σ =>
    constructor
    · intro h
      exact ⟨h.2, trivial⟩
    · rintro ⟨hf, _⟩
      exact ⟨genus_cutCell_dimension_le_two q σ, hf⟩

/-- The genuine finite simplicial two-complex associated with the surviving cells. -/
def genusSpineCx : Comb.Complex2 := Comb.strictOrderCx (GenusSpineCell q)

instance : Finite (genusSpineCx q).V := inferInstanceAs (Finite (GenusSpineCell q))
instance : Finite (genusSpineCx q).E :=
  inferInstanceAs (Finite (Comb.strictOrderCx (GenusSpineCell q)).E)
instance : Finite (genusSpineCx q).F :=
  inferInstanceAs (Finite (Comb.strictOrderCx (GenusSpineCell q)).F)

def genusSpineCellToOld (c : GenusSpineCell q) : QOld (cmpRel (GenusVertex q)) :=
  truncatedCellRetraction c.1

theorem genusSpineCellToOld_monotone : Monotone (genusSpineCellToOld q) :=
  fun _ _ h => truncatedCellRetraction_monotone h

/-- The comparison to the older cube-poset block is constructed from the actual cells. -/
def genusSpineToOld : Comb.Hom (genusSpineCx q) (Comb.orderCx (QOld (cmpRel (GenusVertex q)))) :=
  Comb.Hom.comp (Comb.orderCxMap (genusSpineCellToOld q) (genusSpineCellToOld_monotone q))
    (Comb.strictOrderIncl (GenusSpineCell q))

/-- The full cut one-skeleton survives. This supplies the cells of the canonical markings. -/
def genusSpineCutCell (σ : NeSpx (cmpRel (GenusVertex q))) (hσ : σ.1.card ≤ 2) :
    GenusSpineCell q :=
  ⟨Sum.inr ⟨σ.1, σ.2⟩, genusSpineCellSet_of_dimension_lt_two q _ (by
    simp_all [truncatedCellDimension])⟩

@[simp] theorem genusSpineCellToOld_cutCell (σ : NeSpx (cmpRel (GenusVertex q)))
    (hσ : σ.1.card ≤ 2) :
    genusSpineCellToOld q (genusSpineCutCell q σ hσ) = posQCube σ := rfl

instance : Nonempty (GenusSpineCell q) :=
  ⟨genusSpineCutCell q (spx1 (cC (gc q))) (by simp)⟩

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
/-! Canonical surface-generator paths in the actual surviving finite spine. -/

variable (q : ℕ) [NeZero q]

def spineCutSingleton (x : GenusVertex q) : GenusSpineCell q :=
  genusSpineCutCell q (spx1 x) (by simp)

def spineCutPair {x y : GenusVertex q} (h : x ≤ y) : GenusSpineCell q :=
  genusSpineCutCell q (spx2 h) (by
    exact Finset.card_insert_le x {y})

theorem spineCutSingleton_le_pair_left {x y : GenusVertex q} (h : x ≤ y) :
    spineCutSingleton q x ≤ spineCutPair q h := spx1_le_spx2_left h

theorem spineCutSingleton_le_pair_right {x y : GenusVertex q} (h : x ≤ y) :
    spineCutSingleton q y ≤ spineCutPair q h := spx1_le_spx2_right h

/-- Cross the surviving cut edge, normalizing away any degenerate germs. -/
def spineEdgeHop {x y : GenusVertex q} (h : x ≤ y) :
    List ((genusSpineCx q).E × Bool) :=
  normalizeOrdPath [ordPos (spineCutSingleton_le_pair_left q h),
    ordNeg (spineCutSingleton_le_pair_right q h)]

theorem isPath_spineEdgeHop {x y : GenusVertex q} (h : x ≤ y) :
    IsPath (genusSpineCx q).src (genusSpineCx q).tgt (spineEdgeHop q h)
      (spineCutSingleton q x) (spineCutSingleton q y) := by
  apply normalizeOrdPath_isPath
  aesop

/-- The actual spine crossing reads the same marked path in the older block model. -/
theorem spineEdgeHop_toOld_htpy {x y : GenusVertex q} (h : x ≤ y) :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (spx1 x)) (posQCube (spx1 y))
      (mapPath (genusSpineToOld q) (spineEdgeHop q h))
      (mapPath (surfCx (cmpRel (GenusVertex q))) (edgeHop h)) := by
  let p  :=
    [ordPos (spineCutSingleton_le_pair_left q h), ordNeg (spineCutSingleton_le_pair_right q h)]
  have hp : IsPath (orderCx _).src (orderCx _).tgt p
      (spineCutSingleton q x) (spineCutSingleton q y) := ⟨rfl, rfl, rfl⟩
  let g := orderCxMap _ (genusSpineCellToOld_monotone q)
  convert (mapPath_htpy g (normalizeOrdPath_htpy hp)) using 1 <;> simp [p, g, genusSpineToOld, spineEdgeHop, mapPath, Hom.comp,
    spineCutSingleton, spineCutPair, genusSpineCellToOld, genusSpineCutCell,
    truncatedCellRetraction, surfCx, edgeHop, hop, orderCxMap, spx1, spx2, ordPos, ordNeg]

/-- A polygon boundary edge, in the genuine simplicial spine. -/
def spineBdEdge (p : Fin (8 * q)) : List ((genusSpineCx q).E × Bool) :=
  spineEdgeHop q (cV_le_cE (gc q) p) ++
    revPath (spineEdgeHop q (cV1_le_cE (gc q) p))

theorem isPath_spineBdEdge (p : Fin (8 * q)) :
    IsPath (genusSpineCx q).src (genusSpineCx q).tgt (spineBdEdge q p)
      (spineCutSingleton q (cV (gc q) p)) (spineCutSingleton q (cV (gc q) (p + 1))) :=
  (isPath_spineEdgeHop q _).append (isPath_revPath (isPath_spineEdgeHop q _))

theorem spineBdEdge_toOld_htpy (p : Fin (8 * q)) :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q))))
      (posQCube (spx1 (cV (gc q) p))) (posQCube (spx1 (cV (gc q) (p + 1))))
      (mapPath (genusSpineToOld q) (spineBdEdge q p))
      (mapPath (surfCx (cmpRel (GenusVertex q))) (bdEdge (gc q) p)) := by
  have h1 := spineEdgeHop_toOld_htpy q (cV_le_cE _ p)
  have h2 := spineEdgeHop_toOld_htpy q (cV1_le_cE _ p)
  have hp2 := h2.symm.isPath (isPath_mapPath _ (isPath_edgeHop _))
  simpa  [spineBdEdge, bdEdge, ← revPath_edgeHop, Comb.mapPath_revPath] using (Htpy.append_congr (h1.symm.isPath (isPath_mapPath _ (isPath_edgeHop _))) (isPath_revPath hp2) h1 (htpy_revPath hp2 h2))

def spineSidePath (m : ℕ) : List ((genusSpineCx q).E × Bool) :=
  spineBdEdge q (cyc (8 * q) m) ++ spineBdEdge q (cyc (8 * q) (m + 1))

def spineBase : (genusSpineCx q).V :=
  spineCutSingleton q (cV (gc q) (cyc (8 * q) 0))

theorem isPath_spineSidePath {m : ℕ} (hm : m % 2 = 0) :
    IsPath (genusSpineCx q).src (genusSpineCx q).tgt (spineSidePath q m)
      (spineBase q) (spineBase q) := by
  have h1 := isPath_spineBdEdge q (cyc _ m)
  rw [← cyc_succ] at h1
  have h2 := isPath_spineBdEdge q (cyc _ (m + 1))
  rw [← cyc_succ] at h2
  have h3 := h1.append h2
  rw [cV_even q hm, cV_even q (k := m + 1 + 1) (by omega)] at h3
  exact h3

/-- The canonical `2q` marked loops, constructed on surviving cells. -/
def spineMarkedLoop (x : Fin q × Bool) : Loop (genusSpineCx q) (spineBase q) :=
  ⟨spineSidePath q (8 * x.1.val + if x.2 then 2 else 0),
    isPath_spineSidePath q (by grind)⟩

theorem spineMarkedLoop_toOld_htpy (x : Fin q × Bool) :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q)) (posQCube (gBase q))
      (mapPath (genusSpineToOld q) (spineMarkedLoop q x).1)
      (mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2))) := by
  let m := 8 * x.1.val + if x.2 then 2 else 0
  have hm : m % 2 = 0 := gIdx_even (x.1.val, x.2)
  have hh := (by
    have h1 := spineBdEdge_toOld_htpy q (cyc _ m)
    have h2 := spineBdEdge_toOld_htpy q (cyc _ (m + 1))
    rw [← cyc_succ] at h1 h2
    simpa  [spineSidePath, pPath] using
      Htpy.append_congr (h1.symm.isPath (by
      have hp := isPath_mapPath (surfCx _) (isPath_bdEdge (gc q) (cyc _ m))
      rw [← cyc_succ] at hp
      exact hp)) (h2.symm.isPath (by
      have hp := isPath_mapPath (surfCx _) (isPath_bdEdge (gc q) (cyc _ (m + 1)))
      rw [← cyc_succ] at hp
      exact hp)) h1 h2 : Htpy (orderCx (QOld (cmpRel (GenusVertex q))))
      (posQCube (spx1 (cV (gc q) (cyc (8 * q) m))))
      (posQCube (spx1 (cV (gc q) (cyc (8 * q) (m + 1 + 1)))))
      (mapPath (genusSpineToOld q) (spineSidePath q m))
      (mapPath (surfCx (cmpRel (GenusVertex q))) (gPath q m)))
  rw [cV_even q hm, cV_even q (k := m + 1 + 1) (by omega)] at hh
  simpa [spineMarkedLoop, gSig, Nat.mod_eq_of_lt x.1.isLt, gBase] using hh

/-- The actual spine marking maps to precisely the previously verified block marking. -/
theorem spineMarkedLoop_toOld_class (x : Fin q × Bool) :
    pi1Map (genusSpineToOld q) (spineBase q) (Pi1.mk (spineMarkedLoop q x)) =
      Pi1.mk ⟨mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2)),
        isPath_mapPath (surfCx _) (isPath_gSig q (x.1.val, x.2))⟩ := Quotient.sound (spineMarkedLoop_toOld_htpy q x)

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel
variable {α Jr : Type} (ρ : Jr ⊕ PUnit → FreeGroup α)
  (a b : ℕ → α) (q : ℕ) [NeZero q]

/-- Nonempty representatives retaining the prescribed genus surface word. -/
def genusNonemptyW : Jr ⊕ PUnit → List (α × Bool) :=
  Sum.elim (fun j => presNonemptyWords ρ (a 0) (Sum.inl j)) (fun _ => surfWord a b q)

omit [NeZero q] in
theorem mk_genusNonemptyW
    (hr : ρ (Sum.inr PUnit.unit) = FreeGroup.mk (surfWord a b q)) :
    ∀ j, FreeGroup.mk (genusNonemptyW ρ a b q j) = ρ j := by
  rintro (j | s)
  · exact mk_presNonemptyWords ρ _ _
  aesop

theorem genusNonemptyW_isConnected :
    IsConnected (orderCx (PresPos (genusNonemptyW ρ a b q))) :=
  presPos_isConnected _ fun j => by
    cases j with
    | inl j => exact presNonemptyWords_ne_nil ρ _ _
    | inr s =>
      intro h
      have hl := congrArg List.length h
      change (surfWord a b q).length = 0 at hl
      simp_all

abbrev genusNonemptyAtt :
    NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) →o PresPos (genusNonemptyW ρ a b q) :=
  surfAtt (w := genusNonemptyW ρ a b q) (j₀ := Sum.inr PUnit.unit)
    (genus_hM a b q) (genus_hvlab a b q) (genus_helb a b q) (gc q)

theorem genusNonemptyAtt_base :
    genusNonemptyAtt ρ a b q (gBase q) = ptBase (genusNonemptyW ρ a b q) := by
  erw [att_V]
  rfl

/-! Actual marking paths for the connected, nonempty-word base model.

-/
/-- Adding cancelling letters to empty retained relators leaves the actual
surface marking and its reading unchanged. -/
theorem genusNonempty_hread (s : PUnit) (x : ℕ × Bool) :
    Htpy (orderCx (PresPos (genusNonemptyW ρ a b q)))
      (ptBase (genusNonemptyW ρ a b q)) (ptBase (genusNonemptyW ρ a b q))
      ([] ++ mapPath (orderCxMap (genusNonemptyAtt ρ a b q)
        (genusNonemptyAtt ρ a b q).monotone) (gSig q x) ++ revPath [])
      (wordLoop (genusNonemptyW ρ a b q) (genusLw a b q s x)) := by
  set k : ℕ := 4 * (x.1 % q) + (if x.2 then 1 else 0) with hkdef
  have hk : k < (genusNonemptyW ρ a b q (Sum.inr PUnit.unit)).length :=
    genus_index_lt a b q x
  have hsig : gSig q x = bdEdge (gc q) (cyc _ (2 * k)) ++
      bdEdge (gc q) (cyc _ (2 * k + 1)) := by
    have h1 : gSig q x = gPath q (2 * k) := by
      rw [gSig_eq, genus_index]
    aesop
  have hlet : (genusNonemptyW ρ a b q (Sum.inr PUnit.unit))[k]'hk = sLet a b k := by
    have h' : (genusNonemptyW ρ a b q (Sum.inr PUnit.unit))[k]? = _ := (surfWord_getElem? a b q k (by
      have := genus_index_lt a b q x
      simp_all))
    rw [List.getElem?_eq_getElem hk] at h'
    exact Option.some.inj h'
  have hmain := htpy_mapPath_letter 
    (j₀ := Sum.inr PUnit.unit) (genus_hM a b q) (genus_hvlab a b q)
    (genus_helb a b q) (gc q) k hk
  have hword : wordLoop _ (genusLw a b q s x) =
      letterLoop (genusNonemptyW ρ a b q) (sLet a b k) := by
    grind [genusLw, wordLoop]
  simp_all

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open Comb
/-! The genuine connected component carrying the canonical spine marking. -/
variable (q : ℕ) [NeZero q]

def markedSpineCx : Complex2 := component (genusSpineCx q) (spineBase q)

def markedSpineBase : (markedSpineCx q).V :=
  ⟨spineBase q, reach_self _ _⟩

instance : Finite (markedSpineCx q).V := by
  change Finite (CV _ _)
  unfold CV
  infer_instance

instance : Finite (markedSpineCx q).E := by
  unfold markedSpineCx
  infer_instance

instance : Finite (markedSpineCx q).F := by
  unfold markedSpineCx
  infer_instance

def markedSpineLoop (x : Fin q × Bool) :
    Loop (markedSpineCx q) (markedSpineBase q) :=
  ⟨liftGerms (genusSpineCx q) (spineBase q) (spineMarkedLoop q x).1,
    isPath_liftGerms (reach_self _ _) (reach_self _ _) (spineMarkedLoop q x).2⟩

theorem markedSpineLoop_inclusion (x : Fin q × Bool) :
    mapPath (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineLoop q x).1 =
      (spineMarkedLoop q x).1 := map_cForget_liftGerms
    (reach_of_mem_path (spineMarkedLoop q x).2 (reach_self _ _))

theorem markedSpineLoop_inclusion_class (x : Fin q × Bool) :
    pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)
      (Pi1.mk (markedSpineLoop q x)) = Pi1.mk (spineMarkedLoop q x) := by
  apply congrArg Pi1.mk
  apply Subtype.ext
  exact markedSpineLoop_inclusion q x

theorem markedSpine_exists_tree :
    ∃ T : SpanningTree (markedSpineCx q), T.root = markedSpineBase q :=
  SpanningTree.exists_of_isConnected (component_isConnected _) _

/-- Passing to the actual component loses no based homotopies. -/
theorem markedSpine_inclusion_pi1_injective :
    Function.Injective
      (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)) := by
  erw [injective_iff_map_eq_one]
  rintro ⟨p⟩ hp
  have hl := htpy_liftGerms (reach_self _ _)
    (reach_self _ _) (Quotient.exact hp)
  erw [liftGerms_map_cForget] at hl
  exact Quotient.sound hl

/-- The marked component has precisely the fundamental group of the full spine at its base. -/
def markedSpinePi1Equiv :
    Pi1 (markedSpineCx q) (markedSpineBase q) ≃* Pi1 (genusSpineCx q) (spineBase q) :=
  MulEquiv.ofBijective
    (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q))
    ⟨markedSpine_inclusion_pi1_injective q, by
      rintro ⟨p⟩
      let lp : Loop _ (markedSpineBase q) :=
        ⟨_,
          isPath_liftGerms (reach_self _ _) (reach_self _ _) p.2⟩
      refine ⟨Pi1.mk lp, ?_⟩
      apply congrArg Pi1.mk
      apply Subtype.ext
      exact map_cForget_liftGerms (reach_of_mem_path p.2 (reach_self _ _))⟩

open RACG Mirror
open scoped Classical
/-! The full surviving spine is connected. The paths use only the retained
vertices and edges, together with a downward edge from the starting cell.
Pending final Lean verification.
-/

def spineSignVertex (ξ : GenusVertex q → ZMod 2) (hξ : ξ ≠ 0) : GenusSpineCell q :=
  ⟨Sum.inl (vtxCube ξ hξ), genusSpineCellSet_of_dimension_lt_two q _ (by
    simp [truncatedCellDimension, vtxCube])⟩

def spineSignEdge (v : GenusVertex q) (ξ : GenusVertex q → ZMod 2) : GenusSpineCell q :=
  ⟨Sum.inl (oneCube v ξ), genusSpineCellSet_of_dimension_lt_two q _ (by
    simp [truncatedCellDimension, oneCube])⟩

/-- Every surviving cell is joined to a retained sign vertex by genuine comparabilities. -/
theorem spineCell_label (c : GenusSpineCell q) : ∃ ξ hξ,
    orderComponentLabel _ c = orderComponentLabel _ (spineSignVertex q ξ hξ) := by
  obtain ⟨c | σ, hc⟩ := c
  · obtain ⟨ξ, hξ, h⟩ := exists_vtxCube_le c
    exact ⟨ξ, hξ, (orderComponentLabel_eq_of_le (a := spineSignVertex q ξ hξ) h).symm⟩
  · obtain ⟨v, hv⟩ := σ.2.1
    have h1 : Function.update (0 : GenusVertex q → ZMod 2) v 1 ≠ 0 := fun h => by
      simpa using congrFun h v
    refine ⟨_, h1, .trans (orderComponentLabel_eq_of_le (a := spineCutSingleton q v) ?_).symm
      ((orderComponentLabel_eq_of_le (b := spineSignEdge q v 0) ?_).trans
        (orderComponentLabel_eq_of_le (a := spineSignVertex q _ h1) (b := spineSignEdge q v 0)
          (vtxCube_update_le_oneCube v 1 h1)).symm)⟩
    · exact Finset.singleton_subset_iff.mpr hv
    · exact ⟨Finset.Subset.refl _, Function.update_eq_self v (0 : GenusVertex q → ZMod 2)⟩

theorem genusSpine_orderCx_isConnected : IsConnected (orderCx (GenusSpineCell q)) := by
  intro (a : GenusSpineCell q) (b : GenusSpineCell q)
  obtain ⟨ξ, hξ, ha⟩ := spineCell_label q a
  obtain ⟨η, hη, hb⟩ := spineCell_label q b
  exact (orderComponentLabel_eq_iff a b).1 (ha.trans ((signs_connected
    (f := fun ξ h => orderComponentLabel _ (spineSignVertex q ξ h)) (fun ξ h v b h' =>
      (orderComponentLabel_eq_of_le (b := spineSignEdge q v ξ) (vtxCube_le_oneCube h v)).trans
        (orderComponentLabel_eq_of_le (a := spineSignVertex q _ h') (b := spineSignEdge q v ξ)
          (vtxCube_update_le_oneCube v b h')).symm) hξ hη).trans hb.symm))

theorem genusSpineCx_isConnected : IsConnected (genusSpineCx q) :=
  strictOrderCx_isConnected (genusSpine_orderCx_isConnected q)

theorem markedSpine_component_onF_surjective :
    Function.Surjective (componentIncl (genusSpineCx q) (spineBase q)).onF := by
  intro t
  exact ⟨⟨t, genusSpineCx_isConnected q (spineBase q) ((genusSpineCx q).base t)⟩, rfl⟩

end FiniteChains.Davis.Genus
section
/-! Explicit nonabelian cocycle gluing on the actual quotient Q.

The transition function comes from the marked surface theorem, not an assumed
presentation of its fundamental group. This is the geometric construction
needed for the reverse substituted-group comparison.
-/

namespace FiniteChains.Davis
open RACG Mirror Comb
open scoped Classical
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [Preorder X] {att : NeSpx A →o X}
  {G : Type v} [Group G]

def positiveOldSimplex (d : QOld A) (hd : d.1.sgn = 0) : NeSpx A :=
  ⟨d.1.spx, Finset.nonempty_iff_ne_empty.mpr (fun h => d.2 ⟨h, hd⟩),
    d.1.isSimplex⟩

theorem posQCube_positiveOldSimplex (d : QOld A) (hd : d.1.sgn = 0) :
    posQCube (positiveOldSimplex d hd) = d := by
  apply Subtype.ext
  apply QCube.ext'
  all_goals aesop

omit [DecidableEq V] in
theorem positiveOldSimplex_posQCube (s : NeSpx A) :
    positiveOldSimplex (posQCube s) rfl = s := by
  rfl

theorem new_le_positiveOld {x : X} {d : QOld A}
    (h : qNew (A := A) (att := att) x ≤ qOldIncl d) :
    x ≤ att (positiveOldSimplex d h.1) := by
  obtain ⟨_, hn, hx⟩ := h
  exact hx

variable (old : OrdCocycle (QOld A) G) (base : OrdCocycle X G)
  (k : NeSpx A → G)

def quotientCocycleValue : Qpos A X att → Qpos A X att → G
  | .inl d, .inl e => old.val d e
  | .inl _, .inr _ => 1
  | .inr x, .inl e => if he : e.1.sgn = 0 then
      base.val x (att (positiveOldSimplex e he)) * (k (positiveOldSimplex e he))⁻¹
    else 1
  | .inr x, .inr y => base.val x y

theorem quotientCocycleValue_mixed (x : X) (e : QOld A) (he : e.1.sgn = 0) :
    quotientCocycleValue (att := att) old base k (.inr x) (.inl e) =
      base.val x (att (positiveOldSimplex e he)) * (k (positiveOldSimplex e he))⁻¹ := by
  simp_all [quotientCocycleValue]

variable (hk : ∀ {s t : NeSpx A}, s ≤ t →
  old.val (posQCube s) (posQCube t) * k t = k s * base.val (att s) (att t))

include hk in
theorem quotientCocycleValue_comp {a b c : Qpos A X att} (hab : a ≤ b) (hbc : b ≤ c) :
    quotientCocycleValue old base k a b * quotientCocycleValue old base k b c =
      quotientCocycleValue old base k a c := by
  classical
  cases a with
  | inl d =>
    cases b with
    | inl e =>
      cases c with
      | inl f => exact old.comp hab hbc
      | inr z => trivial
    | inr y => trivial
  | inr x =>
    cases b with
    | inl e =>
      cases c with
      | inr z => trivial
      | inl f =>
        have he  := hab.1
        have hf  := by
          funext z
          by_cases hz : z ∈ f.1.spx
          · exact f.1.sgn_eq_zero z hz
          · rw [← hbc.2 z hz]
            simp_all
        have hef : positiveOldSimplex e he ≤ positiveOldSimplex f hf := hbc.1
        have hg := hk hef
        rw [posQCube_positiveOldSimplex, posQCube_positiveOldSimplex] at hg
        rw [quotientCocycleValue_mixed old base k x e he,
          quotientCocycleValue_mixed old base k x f hf]
        change _ * old.val e f = _
        rw [mul_assoc, (by
          calc
            _ = (k (positiveOldSimplex e he))⁻¹ *
                (old.val e f * k (positiveOldSimplex f hf)) *
                  (k (positiveOldSimplex f hf))⁻¹ := by group
            _ = _ := by simp_all : _ * old.val e f =
            base.val (att (positiveOldSimplex e he)) (att (positiveOldSimplex f hf)) *
              (k (positiveOldSimplex f hf))⁻¹), ← mul_assoc, base.comp (new_le_positiveOld hab) (att.monotone hef)]
    | inr y =>
      cases c with
      | inr z => exact base.comp hab hbc
      | inl f =>
        have hf  := hbc.1
        rw [quotientCocycleValue_mixed old base k y f hf,
          quotientCocycleValue_mixed old base k x f hf]
        change base.val x y * _ = _
        rw [← mul_assoc, base.comp hab (new_le_positiveOld hbc)]

def gluedQuotientCocycle : OrdCocycle (Qpos A X att) G where
  val := quotientCocycleValue old base k
  comp := quotientCocycleValue_comp old base k hk

theorem gluedQuotientCocycle_cylinder (s : NeSpx A) :
    (gluedQuotientCocycle old base k hk).val
      (qNew (att := att) (att s)) (qOldIncl (posQCube s)) = (k s)⁻¹ := by
  change quotientCocycleValue old base k (.inr _) (.inl (posQCube s)) = _
  rw [quotientCocycleValue_mixed old base k _ _ rfl,
    positiveOldSimplex_posQCube, base.val_refl, one_mul]

def quotientOldBasedInclusion (s : NeSpx A) :
    Pi1 (orderCx (QOld A)) (posQCube s) →*
      Pi1 (orderCx (Qpos A X att)) (qNew (att := att) (att s)) :=
  (pi1Conj (isPath_ordPos (qNew_att_le_qOldIncl (att := att) s))).comp
    (pi1Map (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone) (posQCube s))

/-- The normalized cylinder edge makes the reverse reading on the based old
inclusion equal to the original old reading, without a conjugation factor. -/
theorem monodromy_quotientOldBasedInclusion (s : NeSpx A)
    (c : OrdCocycle (Qpos A X att) G) (χ : Pi1 (orderCx (QOld A)) (posQCube s) →* G)
    (hcyl : c.val (qNew (att s)) (qOldIncl (posQCube s)) = 1)
    (hread : ∀ p : Loop (orderCx (QOld A)) (posQCube s),
      c.readPath (mapPath (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone) p.1) =
        χ (Pi1.mk p)) :
    (c.monodromy (qNew (att s))).comp (quotientOldBasedInclusion (att := att) s) = χ := by
  ext z
  refine Quotient.inductionOn z ?_
  intro p
  change c.readPath
    (_ ++
      _) = _
  aesop

theorem monodromy_quotientBaseInclusion (x : X)
    (c : OrdCocycle (Qpos A X att) G) (d : OrdCocycle X G)
    (hd : ∀ a b, c.val (qNew a) (qNew b) = d.val a b) :
    (c.monodromy (qNew x)).comp
      (pi1Map (orderCxMap (qNew (A := A) (att := att)) qNew_monotone) x) =
        d.monodromy x := by
  ext z
  refine Quotient.inductionOn z ?_
  intro p
  change c.readPath _ = _
  rw [← OrdCocycle.comap_readPath, (OrdCocycle.eq_of_val_eq hd : c.comap _ qNew_monotone = d)]
  rfl

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
variable (q : ℕ) [NeZero q] {X : Type} [Preorder X]
  (att : NeSpx (cmpRel (GenusVertex q)) →o X) {G : Type v} [Group G]
  (old : OrdCocycle (QOld (cmpRel (GenusVertex q))) G) (base : OrdCocycle X G)

/-- The actual standard marked equalities suffice to glue on Q, preserving
both original cocycles and giving value 1 to the base cylinder edge. -/
theorem exists_quotientCocycle_of_marked
    (hm : ∀ x : Fin q × Bool,
      old.readPath (mapPath (surfCx (cmpRel (GenusVertex q)))
        (gSig q (x.1.val, x.2))) =
      base.readPath (mapPath (orderCxMap att att.monotone) (gSig q (x.1.val, x.2)))) :
    ∃ c : OrdCocycle (Qpos (cmpRel (GenusVertex q)) X att) G,
      (∀ d e, c.val (qOldIncl d) (qOldIncl e) = old.val d e) ∧
      (∀ x y, c.val (qNew x) (qNew y) = base.val x y) ∧
      c.val (qNew (att (gBase q))) (qOldIncl (posQCube (gBase q))) = 1 := by
  obtain ⟨k, hb, hk⟩ := genus_cocycle_gauge_of_marked q
    (old.comap posQCube posQCube_monotone) (base.comap att att.monotone) (by
    intro x
    grind [OrdCocycle.comap_readPath, surfCx])
  refine ⟨gluedQuotientCocycle old base k hk, ?_, ?_, ?_⟩
  · aesop
  · aesop
  · rw [gluedQuotientCocycle_cylinder, hb, inv_one]

end FiniteChains.Davis.Genus

end
section
end
namespace FiniteChains.Davis
open Comb
/-! Cellular filling chains of the actual marked surface words. -/

variable {X : Complex2.{u}} {a : X.V} {ι : Type u}

/-- The edge path spelling a product of commutators of marked loops. -/
def surfacePath (f : ι → Loop X a) : List (ι × ι) → List (X.E × Bool)
  | [] => []
  | p :: ps => (f p.1).1 ++ (f p.2).1 ++ revPath (f p.1).1 ++
      revPath (f p.2).1 ++ surfacePath f ps

theorem surfacePath_isLoop (f : ι → Loop X a) (ps : List (ι × ι)) :
    IsPath X.src X.tgt (surfacePath f ps) a a := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact ((((f p.1).2.append (f p.2).2).append (isPath_revPath (f p.1).2)).append
      (isPath_revPath (f p.2).2)).append ih

theorem surfacePath_class (f : ι → Loop X a) (ps : List (ι × ι)) :
    Pi1.mk ⟨surfacePath f ps, surfacePath_isLoop f ps⟩ =
      commWord (fun i => Pi1.mk (f i)) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [commWord_cons, ← ih]
    rfl

/-- The canonical surface word bounds by its proved edge-path relation. -/
theorem surfacePath_nullhomotopic (f : ι → Loop X a) (ps : List (ι × ι))
    (hf : commWord (fun i => Pi1.mk (f i)) ps = 1) :
    Htpy X a a (surfacePath f ps) [] := Quotient.exact ((surfacePath_class f ps).trans hf)

namespace Genus
variable (q : ℕ) [NeZero q]

def finiteMarkedLoops (x : Fin q × Bool) :
    Loop (sdCx (gc q)) (gBase q) :=
  ⟨finiteSig q x, isPath_gSig q (x.1.val, x.2)⟩

end Genus
end FiniteChains.Davis
