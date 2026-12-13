module

public import RequestProject.Bundle11
public import RequestProject.Bundle18
public import RequestProject.Bundle00
public import RequestProject.Bundle08
public import RequestProject.Bundle16
public import RequestProject.Bundle14
public import RequestProject.Bundle15
public import RequestProject.Bundle12
public import RequestProject.Bundle09
public import RequestProject.Bundle10
public import RequestProject.Bundle17
public import RequestProject.Bundle05
public import RequestProject.Bundle01
public import Mathlib

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v w

namespace FiniteChains.Davis
section
open Comb
variable {X : Complex2.{u}} {a : X.V} {ι : Type u}
def surfacePath (f : ι → Loop X a) : List (ι × ι) → List (X.E × Bool)
  | [] => []
  | p :: ps => (f p.1).1 ++ (f p.2).1 ++ revPath (f p.1).1 ++
      revPath (f p.2).1 ++ surfacePath f ps

theorem surfacePath_isLoop (f : ι → Loop X a) ps :
    IsPath X.src X.tgt (surfacePath f ps) a a := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact ((((f p.1).2.append (f p.2).2).append (isPath_revPath (f p.1).2)).append
      (isPath_revPath (f p.2).2)).append ih

theorem surfacePath_class (f : ι → Loop X a) ps :
    Pi1.mk ⟨surfacePath f ps, surfacePath_isLoop f ps⟩ =
      commWord (fun i => Pi1.mk (f i)) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [commWord_cons, ← ih]
    rfl

/-- The canonical surface word bounds by its proved edge-path relation. -/
theorem surfacePath_nullhomotopic (f : ι → Loop X a) ps
    (hf : commWord (fun i => Pi1.mk (f i)) ps = 1) :
    Htpy X a a (surfacePath f ps) [] := by
  have he := (surfacePath_class f ps).trans hf
  exact Quotient.exact he

namespace Genus
variable (q : ℕ) [NeZero q]

def finiteMarkedLoops (x : Fin q × Bool) :
    Loop (sdCx (gc q)) (gBase q) :=
  ⟨finiteSig q x, isPath_gSig q (x.1.val, x.2)⟩

end Genus
end

section
open Comb
def commutatorLetterBlock {ι : Type u} (p : ι × ι) : List (ι × Bool) :=
  [(p.1, true), (p.2, true), (p.1, false), (p.2, false)]

def commutatorLetters {ι : Type u} (ps : List (ι × ι)) : List (ι × Bool) :=
  ps.flatMap commutatorLetterBlock

theorem mk_commutatorLetterBlock {ι : Type u} (p : ι × ι) :
    FreeGroup.mk (commutatorLetterBlock p) =
      FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of p.1)⁻¹ * (FreeGroup.of p.2)⁻¹ := rfl

theorem mk_commutatorLetters {ι : Type u} (ps : List (ι × ι)) :
    FreeGroup.mk (commutatorLetters ps) = commWord FreeGroup.of ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      erw [← FreeGroup.mul_mk, mk_commutatorLetterBlock, ih, commWord_cons]

theorem wordPath_commutatorLetters {X : Complex2.{u}} {a} {ι : Type u}
    (f : ι → Loop X a) ps :
    wordPath f (commutatorLetters ps) = surfacePath f ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      erw [wordPath_append, ih]
      simp [commutatorLetterBlock, wordPath_cons, wordPath_nil,
        germLoopPath_pos, germLoopPath_neg, List.append_nil, surfacePath,
        List.append_assoc]

theorem surfacePath_append {X : Complex2.{u}} {a} {ι : Type u}
    (f : ι → Loop X a) ps rs :
    surfacePath f (ps ++ rs) = surfacePath f ps ++ surfacePath f rs := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp_all [List.cons_append, surfacePath, List.append_assoc]

theorem surfacePath_eq_flatMap {X : Complex2.{u}} {a} {ι : Type u}
    (f : ι → Loop X a) ps :
    surfacePath f ps = ps.flatMap (fun p =>
      (f p.1).1 ++ (f p.2).1 ++ revPath (f p.1).1 ++ revPath (f p.2).1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp_all [surfacePath, List.flatMap_cons, List.append_assoc]

theorem wordPath_map_letters {X : Complex2.{u}} {a} {ι κ : Type v}
    (f : κ → Loop X a) (j : ι → κ) l :
    wordPath f (l.map (fun x => (j x.1, x.2))) = wordPath (fun i => f (j i)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => aesop

namespace Genus
open Mirror BlockFamily
variable (q : ℕ)

/-- Exactly the four oriented letters of each handle, in polygon order. -/
def genusSurfaceLetters : List ((Fin q × Bool) × Bool) :=
  (finitePairs q).flatMap (fun p =>
    [(p.1, true), (p.2, true), (p.1, false), (p.2, false)])

theorem genusSurfaceLetters_mk :
    FreeGroup.mk (genusSurfaceLetters q) = commWord FreeGroup.of (finitePairs q) :=
  mk_commutatorLetters (finitePairs q)

variable [NeZero q]

def naturalSurfaceLoops (i : ℕ × Bool) : Loop (sdCx (gc q)) (gBase q) :=
  ⟨gSig q i, isPath_gSig q i⟩

theorem naturalSurfaceLoops_block {n} (hn : n < q) :
    surfacePath (naturalSurfaceLoops q) [((n, false), (n, true))] = gBlock q n := by
  have ha : (naturalSurfaceLoops q (n, false)).1 = gPath q (8 * n) := by
    simp only [naturalSurfaceLoops, gSig, Nat.mod_eq_of_lt hn, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero]
  have hb : (naturalSurfaceLoops q (n, true)).1 = gPath q (8 * n + 2) := by simp_all [naturalSurfaceLoops, gSig, Nat.mod_eq_of_lt]
  simp_all [surfacePath, List.append_nil, gPath_rev_a, gPath_rev_b]

/-- Every initial string of complete handle blocks is the actual polygon
boundary prefix, with its original edge order and signs. -/
theorem surfacePath_genPairs_eq_bdPath {n} (hn : n ≤ q) :
    surfacePath (naturalSurfaceLoops q) (genPairs n) = bdPath (gc q) (8 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hlt : n < q := by omega
      have hpairs : genPairs (n + 1) = genPairs n ++ [((n, false), (n, true))] := by simp [genPairs, List.range_succ, List.map_append]
      rw [hpairs, surfacePath_append, ih (by omega),
        naturalSurfaceLoops_block q hlt, bdPath_block]

theorem finiteSurfacePath_eq_bdPath :
    surfacePath (finiteMarkedLoops q) (finitePairs q) = bdPath (gc q) (8 * q) := by
  have hreindex : surfacePath (finiteMarkedLoops q) (finitePairs q) =
      surfacePath (naturalSurfaceLoops q) (genPairs q) := by
    simp [surfacePath_eq_flatMap, finitePairs, genPairs, List.flatMap_map]
    have hrange := List.map_coe_finRange_eq_range (n := q)
    rw [← hrange, List.flatMap_map]
    rfl
  exact hreindex.trans (surfacePath_genPairs_eq_bdPath q (le_refl q))

/-- The marked free-group word traverses the genuine polygon boundary exactly. -/
theorem genusSurfaceLetters_wordPath :
    wordPath (finiteMarkedLoops q) (genusSurfaceLetters q) = bdPath (gc q) (8 * q) := by
  erw [wordPath_commutatorLetters, finiteSurfacePath_eq_bdPath]

variable {I : Type}

/-- The same literal word on the named alphabet; no internal generator occurs. -/
def genusNamedSurfaceLetters : List ((I ⊕ (Fin q × Bool)) × Bool) :=
  (genusSurfaceLetters q).map (fun x => (Sum.inr x.1, x.2))

theorem genusNamedSurfaceLetters_mk :
    FreeGroup.mk (genusNamedSurfaceLetters (I := I) q) =
      commWord (fun i => FreeGroup.of (Sum.inr (α := I) i)) (finitePairs q) := by
  rw [genusNamedSurfaceLetters, ← FreeGroup.map.mk, genusSurfaceLetters_mk, map_commWord]
  simp_all

end Genus
end

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
section
open Mirror Comb
variable (q : ℕ) [NeZero q]
theorem markedSpineLoop_hfilling :
    commWord (fun x => Pi1.mk (markedSpineLoop q x))
      (finitePairs q) = 1 := by
  apply markedSpine_inclusion_pi1_injective q
  rw [map_one, map_commWord,
    commWord_congr (markedSpineLoop_inclusion_class q)]
  apply genusSpineToOld_pi1_injective q
  rw [map_one, map_commWord, commWord_congr (spineMarkedLoop_toOld_class q)]
  have h := congrArg (pi1Map (surfCx (cmpRel (GenusVertex q))) (gBase q))
    (finite_hfilling q)
  rw [map_one, map_commWord] at h
  exact h


def markedSpineTree : SpanningTree (markedSpineCx q) :=
  Classical.choose (markedSpine_exists_tree q)

theorem markedSpineTree_root : (markedSpineTree q).root = markedSpineBase q :=
  Classical.choose_spec (markedSpine_exists_tree q)

abbrev SpinePresentationGen := SpanningTree.NonTree (markedSpineTree q)
abbrev SpinePresentationRel := (markedSpineCx q).F

instance : Finite (SpinePresentationGen q) := inferInstance
instance : Finite (SpinePresentationRel q) := inferInstance

def spinePresentation : SpinePresentationRel q → FreeGroup (SpinePresentationGen q) :=
  SpanningTree.treeRel (markedSpineTree q)

def spinePresentationPi1Equiv :
    Pi1 (markedSpineCx q) (markedSpineTree q).root ≃* PresGroup (spinePresentation q) :=
  SpanningTree.pi1EquivPres (markedSpineTree q)

def spinePresentationMarkedWord (x : Fin q × Bool) :
    FreeGroup (SpinePresentationGen q) :=
  SpanningTree.pathWord (markedSpineTree q) (markedSpineLoop q x).1

/-- Reading a surface path in the genuine spanning-tree presentation preserves its word. -/
theorem pathWord_surfacePath {X} {a} {ι : Type}
    T (f : ι → Loop X a) ps :
    SpanningTree.pathWord T (surfacePath f ps) =
      commWord (fun i => SpanningTree.pathWord T (f i).1) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [surfacePath, SpanningTree.pathWord_append, SpanningTree.pathWord_revPath,
      ih, commWord_cons]

/-- The marked relation holds in this actual finite cell presentation. -/
theorem spinePresentationMarkedWord_hfilling :
    commWord (fun x => (QuotientGroup.mk' (relSub (spinePresentation q)))
      (spinePresentationMarkedWord q x)) (finitePairs q) = 1 := by
  have h := SpanningTree.wordClass_htpy (markedSpineTree q)
    ((surfacePath_nullhomotopic _ _ (markedSpineLoop_hfilling q)))
  change (QuotientGroup.mk' (relSub (spinePresentation q)))
      (SpanningTree.pathWord (markedSpineTree q)
        (surfacePath (markedSpineLoop q) (finitePairs q))) = 1 at h
  rw [pathWord_surfacePath, map_commWord] at h
  exact h

/-- Attach a disk along each of the genuine marked words. -/
def cappedSpinePresentation :
    SpinePresentationRel q ⊕ (Fin q × Bool) → FreeGroup (SpinePresentationGen q)
  | .inl f => spinePresentation q f
  | .inr x => spinePresentationMarkedWord q x

def cappedSpineCx : Complex2 where
  V := (markedSpineCx q).V
  E := (markedSpineCx q).E
  F := (markedSpineCx q).F ⊕ (Fin q × Bool)
  src := (markedSpineCx q).src
  tgt := (markedSpineCx q).tgt
  base := Sum.elim (markedSpineCx q).base (fun _ => markedSpineBase q)
  att := Sum.elim (markedSpineCx q).att (fun x => (markedSpineLoop q x).1)
  att_isLoop := by
    rintro (f | x)
    · exact (markedSpineCx q).att_isLoop f
    · exact (markedSpineLoop q x).2


def cappedSpineTree : SpanningTree (cappedSpineCx q) where
  root := (markedSpineTree q).root
  ht := (markedSpineTree q).ht
  isTree := (markedSpineTree q).isTree
  up := (markedSpineTree q).up
  ht_root := (markedSpineTree q).ht_root
  ht_eq_zero := (markedSpineTree q).ht_eq_zero
  up_src := (markedSpineTree q).up_src
  up_ht := (markedSpineTree q).up_ht
  isTree_iff := (markedSpineTree q).isTree_iff

/-- The capped presentation is precisely the cell presentation of the capped complex. -/
theorem cappedSpineTree_rel :
    SpanningTree.treeRel (cappedSpineTree q) = cappedSpinePresentation q := by
  funext f
  cases f <;> rfl

def cappedSpineIncl : Hom (markedSpineCx q) (cappedSpineCx q) where
  onV := id
  onE := id
  onF := Sum.inl
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := by continuity

def oldToFullCube :
    Hom (orderCx (QOld (cmpRel (GenusVertex q))))
      (orderCx (QCube (cmpRel (GenusVertex q)))) :=
  orderCxMap Subtype.val (fun _ _ h => h)

def markedSpineToFullCube :
    Hom (markedSpineCx q) (orderCx (QCube (cmpRel (GenusVertex q)))) :=
  Hom.comp (oldToFullCube q)
    (Hom.comp (genusSpineToOld q) (componentIncl (genusSpineCx q) (spineBase q)))

/-- The constructed map sends each actual capping loop to a null-homotopic loop. -/
theorem markedSpineToFullCube_mark_null x :
    Htpy (orderCx (QCube (cmpRel (GenusVertex q))))
      ((markedSpineToFullCube q).onV (markedSpineBase q))
      ((markedSpineToFullCube q).onV (markedSpineBase q))
      (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1) [] := by
  have h := mapPath_htpy (oldToFullCube q) (spineMarkedLoop_toOld_htpy q x)
  have hf := surfaceFullCube_loop_null (cmpRel (GenusVertex q))
    (isPath_gSig q (x.1.val, x.2))
  have he : mapPath (oldToFullCube q)
      (mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2))) =
      mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
        (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)) := by
    simp only [mapPath, List.map_map]
    rfl
  rw [he] at h
  have hh := h.trans hf
  unfold markedSpineToFullCube
  rw [← mapPath_comp, ← mapPath_comp, markedSpineLoop_inclusion]
  exact hh

def spineFreeToFullCube :
    FreeGroup (SpinePresentationGen q) →*
      Pi1 (orderCx (QCube (cmpRel (GenusVertex q))))
        ((markedSpineToFullCube q).onV (markedSpineTree q).root) :=
  (pi1Map (markedSpineToFullCube q) (markedSpineTree q).root).comp
    (SpanningTree.freeToPi1 (markedSpineTree q))

/-- All actual capped presentation relators die in the full cube quotient. -/
theorem spineFreeToFullCube_capped_rel
    m :
    spineFreeToFullCube q (cappedSpinePresentation q m) = 1 := by
  cases m with
  | inl f =>
      change pi1Map (markedSpineToFullCube q) _
        (SpanningTree.freeToPi1 (markedSpineTree q)
          (SpanningTree.treeRel (markedSpineTree q) f)) = 1
      rw [SpanningTree.freeToPi1_treeRel, map_one]
  | inr x =>
      change pi1Map (markedSpineToFullCube q) _
        (SpanningTree.freeToPi1 (markedSpineTree q)
          (SpanningTree.pathWord (markedSpineTree q) (markedSpineLoop q x).1)) = 1
      rw [SpanningTree.freeToPi1_pathWord _ (markedSpineLoop q x).2]
      change pi1Map (markedSpineToFullCube q) _
        (pi1Conj ((markedSpineTree q).treePath_isPath (markedSpineBase q))
          (Pi1.mk (markedSpineLoop q x))) = 1
      rw [pi1Map_pi1Conj]
      have hz : pi1Map (markedSpineToFullCube q) (markedSpineBase q)
          (Pi1.mk (markedSpineLoop q x)) = 1 :=
        Quotient.sound (markedSpineToFullCube_mark_null q x)
      simp_all

/-- The genuine capped presentation maps to the full-cube fundamental group. -/
def cappedPresentationToFullCube :
    PresGroup (cappedSpinePresentation q) →*
      Pi1 (orderCx (QCube (cmpRel (GenusVertex q))))
        ((markedSpineToFullCube q).onV (markedSpineTree q).root) :=
  QuotientGroup.lift _ (spineFreeToFullCube q) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨m, rfl⟩
    exact spineFreeToFullCube_capped_rel q m)

@[simp] theorem cappedPresentationToFullCube_mk w :
    cappedPresentationToFullCube q (QuotientGroup.mk w) = spineFreeToFullCube q w := rfl

def rootedCappedFullVertex (g : PresGroup (cappedSpinePresentation q))
    (a : (markedSpineCx q).V) :
    UV (orderCx (QCube (cmpRel (GenusVertex q))))
      ((markedSpineToFullCube q).onV (markedSpineTree q).root) :=
  deckV (cappedPresentationToFullCube q g)
    (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q) a)

theorem rootedCappedFullVertex_end g
    a :
    endV (rootedCappedFullVertex q g a) = (markedSpineToFullCube q).onV a := by
  rw [rootedCappedFullVertex, endV_deckV, SpanningTree.mappedTreeReference_end]

/-- Traversing any genuine spine path updates the comparison vertex by its capped-group word. -/
theorem rootedCappedFullVertex_path g
    {a b} {p}
    (hp : IsPath (markedSpineCx q).src (markedSpineCx q).tgt p a b) :
    extendList (mapPath (markedSpineToFullCube q) p) (rootedCappedFullVertex q g a) =
      rootedCappedFullVertex q
        (g * QuotientGroup.mk (SpanningTree.pathWord (markedSpineTree q) p)) b := by
  unfold rootedCappedFullVertex
  rw [extendList_deckV, SpanningTree.mappedTreeReference_path _ _ hp,
    map_mul, cappedPresentationToFullCube_mk, deckV_mul]
  rfl

/-- Comparison edges are actual edges in the full path-class universal cover. -/
def rootedCappedFullEdge (g : PresGroup (cappedSpinePresentation q))
    (e : (markedSpineCx q).E) :
    UE (orderCx (QCube (cmpRel (GenusVertex q))))
      ((markedSpineToFullCube q).onV (markedSpineTree q).root) :=
  ⟨(rootedCappedFullVertex q g ((markedSpineCx q).src e),
    (markedSpineToFullCube q).onE e), by
      rw [rootedCappedFullVertex_end, (markedSpineToFullCube q).src_onE]⟩

def rootedCappedEdgeGerm
    (z : (PresGroup (cappedSpinePresentation q) × (markedSpineCx q).E) × Bool) :
    UE (orderCx (QCube (cmpRel (GenusVertex q))))
      ((markedSpineToFullCube q).onV (markedSpineTree q).root) × Bool :=
  (rootedCappedFullEdge q z.1.1 z.1.2, z.2)


/-- The comparison sends the entire genuine tree-cover lift to the actual path-class lift. -/
theorem rootedCapped_liftPath g
    {a b} {p}
    (hp : IsPath (markedSpineCx q).src (markedSpineCx q).tgt p a b) :
    (SpanningTree.liftK (cappedSpineTree q) (relSub (cappedSpinePresentation q)) p g).map
      (rootedCappedEdgeGerm q) =
      uLiftPath (mapPath (markedSpineToFullCube q) p) (rootedCappedFullVertex q g a) := by
  induction p generalizing a g with
  | nil => rfl
  | cons eb p ih =>
      obtain ⟨ha, hp⟩ := hp
      subst a
      have hs : endV (rootedCappedFullVertex q g
          (germSrc (markedSpineCx q).src (markedSpineCx q).tgt eb)) =
          germSrc (orderCx (QCube (cmpRel (GenusVertex q)))).src
            (orderCx (QCube (cmpRel (GenusVertex q)))).tgt
            ((markedSpineToFullCube q).onE eb.1, eb.2) := by
        rw [rootedCappedFullVertex_end, germSrc_onE]
      have he : extend ((markedSpineToFullCube q).onE eb.1, eb.2)
          (rootedCappedFullVertex q g
            (germSrc (markedSpineCx q).src (markedSpineCx q).tgt eb)) =
          rootedCappedFullVertex q
            (g * QuotientGroup.mk (SpanningTree.germWord (markedSpineTree q) eb))
            (germTgt (markedSpineCx q).src (markedSpineCx q).tgt eb) := by
        have h := rootedCappedFullVertex_path q g (isPath_single (X := markedSpineCx q) eb)
        simpa [mapPath, List.map_cons, List.map_nil, extendList_cons, extendList_nil,
          SpanningTree.pathWord_cons, SpanningTree.pathWord_nil, mul_one, germSrc, germTgt, ite_false, Bool.false_eq_true] using h
      rw [SpanningTree.liftK_cons, List.map_cons]
      erw [uLiftPath_cons hs, he]
      apply congrArg₂ List.cons
      · obtain ⟨e, b⟩ := eb
        cases b with
        | true => rfl
        | false =>
            have h := rootedCappedFullVertex_path q g
              (isPath_single (X := markedSpineCx q) (e, false))
            have he : extend ((markedSpineToFullCube q).onE e, false)
                (rootedCappedFullVertex q g ((markedSpineCx q).tgt e)) =
                rootedCappedFullVertex q
                  (g * QuotientGroup.mk (SpanningTree.germWord (markedSpineTree q) (e, false)))
                  ((markedSpineCx q).src e) := by
              simpa [mapPath, List.map_cons, List.map_nil, extendList_cons, extendList_nil,
                SpanningTree.pathWord_cons, SpanningTree.pathWord_nil, mul_one, germSrc, germTgt, ite_false, Bool.false_eq_true] using h
            apply Prod.ext
            · apply Subtype.ext
              apply Prod.ext
              · exact he.symm
              · rfl
            · rfl
      · exact ih _ hp

theorem oldToFullCube_face_ne_corner
    f :
    ((oldToFullCube q).onF f).1.1 ≠ positiveCorner (cmpRel (GenusVertex q)) := by
  intro h
  apply f.1.1.2
  exact ⟨congrArg QCube.spx h, congrArg QCube.sgn h⟩


/-- Every actual finite old-spine face chain maps into full-cube triangles whose top
cube has dimension at most two. -/
theorem markedSpineToFullCube_chain_dimension d
    t
    (ht : t ∈ (chain2 (markedSpineToFullCube q) d).support) :
    t.1.2.2.spx.card ≤ 2 := by
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  exact (fun f => genusSpineCellToOld_dimension_le_two q f.1.1.2.2) f

/-- Normalization preserves the actual maximum cube dimension of the marked-spine image. -/
theorem markedSpineToFullCube_normalized_dimension d
    t
    (ht : t ∈ (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d)).support) :
    t.1.2.2.spx.card ≤ 2 := by
  by_contra hdim
  have hzero : normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) t = 0 := by
    rw [normalizeOrdChain2, Finsupp.linearCombination_apply, Finsupp.sum_apply]
    apply Finset.sum_eq_zero
    intro a ha
    have hn : normalizeOrdTriangle a t = 0 := by
      unfold normalizeOrdTriangle
      split_ifs with h
      · by_cases he : (⟨a.1, h⟩ : StrictOrdTri _) = t
        · have hd := markedSpineToFullCube_chain_dimension q d a ha
          have htop := congrArg (fun x =>
            x.1.2.2) he
          rw [htop] at hd
          exact False.elim (hdim hd)
        · simp [he]
      · simp
    change (((chain2 (markedSpineToFullCube q) d) a) • normalizeOrdTriangle a) t = 0
    rw [Finsupp.smul_apply, hn, smul_zero]
  simp_all


theorem markedSpineToFullCube_chain_avoids_origin d
    t
    (ht : t ∈ (chain2 (markedSpineToFullCube q) d).support) :
    ¬ (t.1.1.spx = ∅ ∧ t.1.1.sgn = 0) := by
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  exact (fun f => (genusSpineCellToOld q f.1.1.1).2) f

/-- Normalization creates no coefficient at a flag through the removed positive vertex. -/
theorem markedSpineToFullCube_normalized_zero_at_origin d
    t
    (ht : t.1.1.spx = ∅ ∧ t.1.1.sgn = 0) :
    normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) t = 0 := by
  rw [normalizeOrdChain2, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have hn : normalizeOrdTriangle a t = 0 := by
    unfold normalizeOrdTriangle
    split_ifs with h
    · by_cases he : (⟨a.1, h⟩ : StrictOrdTri _) = t
      · have hfirst := congrArg (fun x =>
          x.1.1) he
        have hnot := markedSpineToFullCube_chain_avoids_origin q d a ha
        rw [hfirst] at hnot
        exact False.elim (hnot ht)
      · simp [he]
    · simp
  simp_all

end

end FiniteChains.Davis.Genus

/-! The actual capped spine and the Fox complex of its genuine presentation agree. -/

namespace FiniteChains.Comb

 theorem coverCycles_cockcroft_iff {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]
    (ρ : J → FreeGroup α) :
    (∀ c : (univCover ρ).F →₀ ℤ, bdry2 (univCover ρ) c = 0 →
      Finsupp.mapDomain Prod.snd c = 0) ↔ _root_.FiniteChains.IsCockcroft ρ := by
  constructor
  · intro h v hv j
    let c := (coords (relSub ρ) J).symm v
    have hcoords : coords (relSub ρ) J c = v := LinearEquiv.apply_symm_apply _ v
    have hcycle : bdry2 (univCover ρ) c = 0 := by
      apply (univCover_bdry2_eq_zero_iff ρ c).mpr
      intro i
      rw [hcoords]
      exact hv i
    have hz := h c hcycle
    have ha := augQ_coords ρ c j
    rw [hcoords, hz] at ha
    exact ha
  · intro h c hc
    have hv := (univCover_bdry2_eq_zero_iff ρ c).mp hc
    apply Finsupp.ext
    intro j
    rw [← augQ_coords ρ c j]
    exact h _ hv j
end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
variable (q : ℕ) [NeZero q]

instance : Fintype (SpinePresentationGen q) := Fintype.ofFinite _
instance : Fintype (SpinePresentationRel q) := Fintype.ofFinite _
instance : Fintype (SpinePresentationRel q ⊕ (Fin q × Bool)) := Fintype.ofFinite _

end FiniteChains.Davis.Genus

/-! Genuine cap fillings in the path-class universal cover of the full cube quotient. -/

namespace FiniteChains.Comb
variable {X : Complex2.{u}} {a : X.V}

/-- A null-homotopic loop has a finite chain filling after lifting at any cover vertex. -/
theorem exists_lifted_boundary_of_null {v}
    {p}
    (hp : IsPath X.src X.tgt p (endV v) (endV v))
    (hn : Htpy X (endV v) (endV v) p []) :
    ∃ c,
      bdry2 (uCover X a) c = pathChain (uLiftPath p v) := by
  have he : extendList p v = v := by
    simpa using extendList_htpy hp hn
  have hl : IsPath (uCover X a).src (uCover X a).tgt (uLiftPath p v) v v := by
    have h := isPath_uLiftPath p v (endV v) hp
    rwa [he] at h
  simpa using (simplyConnected_univCover v _ hl).exists_boundary

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb
variable (q : ℕ) [NeZero q]

/-- Every exact marked cap loop has a filling at every vertex over its base point. -/
theorem fullCubeCover_cap_filling {a}
    x v
    (hv : endV v = (markedSpineToFullCube q).onV (markedSpineBase q)) :
    ∃ c : (uCover (orderCx (QCube (cmpRel (GenusVertex q)))) a).F →₀ ℤ,
      Comb.bdry2 _ c = pathChain
        (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1) v) := by
  apply exists_lifted_boundary_of_null
  · grind [isPath_mapPath]
  · simp_all [markedSpineToFullCube_mark_null]

/-- A chosen filling uses actual universal-cover faces and their actual cellular boundary. -/
def fullCubeCoverCapChain {a : QCube (cmpRel (GenusVertex q))}
    (x : Fin q × Bool) (v : UV (orderCx (QCube (cmpRel (GenusVertex q)))) a)
    (hv : endV v = (markedSpineToFullCube q).onV (markedSpineBase q)) :
    (uCover (orderCx (QCube (cmpRel (GenusVertex q)))) a).F →₀ ℤ :=
  Classical.choose (fullCubeCover_cap_filling q x v hv)

theorem fullCubeCoverCapChain_boundary {a : QCube (cmpRel (GenusVertex q))}
    (x : Fin q × Bool) (v : UV (orderCx (QCube (cmpRel (GenusVertex q)))) a)
    (hv : endV v = (markedSpineToFullCube q).onV (markedSpineBase q)) :
    Comb.bdry2 _ (fullCubeCoverCapChain q x v hv) = pathChain
      (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1) v) :=
  Classical.choose_spec (fullCubeCover_cap_filling q x v hv)

end FiniteChains.Davis.Genus

/-! The constructed two-chain comparison from the genuine capped tree cover. -/

namespace FiniteChains.Comb
variable {X Y : Complex2.{u}}
theorem pathChain_map_edges (f : X.E → Y.E) p :
    pathChain (p.map (fun eb => (f eb.1, eb.2))) = Finsupp.mapDomain f (pathChain p) := by
  induction p with
  | nil => simp
  | cons e p ih =>
      rw [List.map_cons, pathChain_cons, pathChain_cons, ih, Finsupp.mapDomain_add]
      congr 1
      by_cases hb : e.2
      · simp [hb]
      · have hn : Finsupp.mapDomain f (-Finsupp.single e.1 (1 : ℤ)) =
            -Finsupp.mapDomain f (Finsupp.single e.1 (1 : ℤ)) := by
          simpa using (Finsupp.lmapDomain ℤ ℤ f).map_neg (Finsupp.single e.1 (1 : ℤ))
        simp [hb, hn]
end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb
variable (q : ℕ) [NeZero q]

abbrev rootedFullCover := uCover (orderCx (QCube (cmpRel (GenusVertex q))))
  ((markedSpineToFullCube q).onV (markedSpineTree q).root)
abbrev cappedTreeCover := SpanningTree.treeCover (cappedSpineTree q)
  (relSub (cappedSpinePresentation q)) (by
    intro f
    rw [cappedSpineTree_rel]
    exact rel_mem_relSub (cappedSpinePresentation q) f)

def rootedOldFace (g : PresGroup (cappedSpinePresentation q))
    (f : (markedSpineCx q).F) : (rootedFullCover q).F :=
  ⟨(rootedCappedFullVertex q g ((markedSpineCx q).base f),
    (markedSpineToFullCube q).onF f), by
      rw [rootedCappedFullVertex_end, (markedSpineToFullCube q).base_onF]⟩

def rootedCoverChain1 :
    ((cappedTreeCover q).E →₀ ℤ) →ₗ[ℤ] ((rootedFullCover q).E →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun ge => rootedCappedFullEdge q ge.1 ge.2)

theorem rootedOldFace_boundary g
    f :
    Comb.bdry2 _ (Finsupp.single (rootedOldFace q g f) 1) =
      rootedCoverChain1 q (Comb.bdry2 _ (Finsupp.single (g, Sum.inl f) 1)) := by
  rw [bdry2_single, one_smul, bdry2_single, one_smul]
  change pathChain (uLiftPath ((orderCx (QCube (cmpRel (GenusVertex q)))).att
    ((markedSpineToFullCube q).onF f))
    (rootedCappedFullVertex q g ((markedSpineCx q).base f))) =
      Finsupp.mapDomain (fun ge => rootedCappedFullEdge q ge.1 ge.2)
        (pathChain (SpanningTree.liftK (cappedSpineTree q)
          (relSub (cappedSpinePresentation q)) ((markedSpineCx q).att f) g))
  rw [(markedSpineToFullCube q).att_onF]
  have hp := rootedCapped_liftPath q g ((markedSpineCx q).att_isLoop f)
  simp [mapPath] at hp
  rw [← hp]
  exact pathChain_map_edges (X := cappedTreeCover q) (Y := rootedFullCover q)
    (fun ge => rootedCappedFullEdge q ge.1 ge.2) _

def rootedBaseCapFilling (x : Fin q × Bool) : (rootedFullCover q).F →₀ ℤ :=
  fullCubeCoverCapChain q x
    (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q)
      (markedSpineBase q))
    (SpanningTree.mappedTreeReference_end _ _ _)

def rootedCapFilling (g : PresGroup (cappedSpinePresentation q))
    (x : Fin q × Bool) : (rootedFullCover q).F →₀ ℤ :=
  (univDeck _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)).faceChains
    (cappedPresentationToFullCube q g) (rootedBaseCapFilling q x)

theorem rootedCapFilling_boundary (g : PresGroup (cappedSpinePresentation q))
    (x : Fin q × Bool) :
    Comb.bdry2 _ (rootedCapFilling q g x) =
      rootedCoverChain1 q (Comb.bdry2 _ (Finsupp.single (g, Sum.inr x) 1)) := by
  have hb := fullCubeCoverCapChain_boundary q x
    (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q)
      (markedSpineBase q)) (SpanningTree.mappedTreeReference_end _ _ _)
  have ht := (univDeck _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)).transport_filling
    (cappedPresentationToFullCube q g) (rootedBaseCapFilling q x) _ hb
  have he := uLiftPath_deckV (cappedPresentationToFullCube q g)
    (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
    (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q)
      (markedSpineBase q)) ((markedSpineToFullCube q).onV (markedSpineBase q))
    (by rw [SpanningTree.mappedTreeReference_end]
        exact isPath_mapPath _ (markedSpineLoop q x).2)
  change Comb.bdry2 _ (rootedCapFilling q g x) = pathChain
    ((uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
      (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q)
        (markedSpineBase q))).map
      (fun Eb => (deckE (cappedPresentationToFullCube q g) Eb.1, Eb.2))) at ht
  rw [← he] at ht
  rw [ht, bdry2_single, one_smul]
  erw [← rootedCapped_liftPath q g (markedSpineLoop q x).2]
  exact pathChain_map_edges (X := cappedTreeCover q) (Y := rootedFullCover q)
    (fun ge => rootedCappedFullEdge q ge.1 ge.2) _

def rootedFaceComparison (gf : (cappedTreeCover q).F) :
    (rootedFullCover q).F →₀ ℤ :=
  match gf.2 with
  | .inl f => Finsupp.single (rootedOldFace q gf.1 f) 1
  | .inr x => rootedCapFilling q gf.1 x

def rootedCoverChain2 :
    ((cappedTreeCover q).F →₀ ℤ) →ₗ[ℤ] ((rootedFullCover q).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (rootedFaceComparison q)

/-- The constructed comparison commutes with the boundary on every actual cover two-chain. -/
theorem rootedCoverChain2_boundary c :
    Comb.bdry2 _ (rootedCoverChain2 q c) = rootedCoverChain1 q (Comb.bdry2 _ c) := by
  induction c using Finsupp.induction_linear with
  | single gf n =>
      have hb : Comb.bdry2 _ (rootedFaceComparison q gf) =
          rootedCoverChain1 q (Comb.bdry2 _ (Finsupp.single gf 1)) := by
        obtain ⟨g, f | x⟩ := gf
        · exact rootedOldFace_boundary q g f
        · exact rootedCapFilling_boundary q g x
      simp_all [rootedCoverChain2, Finsupp.linearCombination_single, map_smul]

  | _ => simp_all
/-- Every genuine capped-cover cycle has a degree-three filling after this comparison. -/
theorem rootedCoverCycle_fullCube_filling c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ y,
      uOrdBoundary3 y = rootedCoverChain2 q c := by
  apply exists_universal_bdry3_of_cycle_qCube
  rw [rootedCoverChain2_boundary, hc, map_zero]

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis.Genus
section
open Mirror Comb
variable (q : ℕ) [NeZero q]
def rootedAugmentedFace : (cappedSpineCx q).F →
    (orderCx (QCube (cmpRel (GenusVertex q)))).F →₀ ℤ
  | .inl f => Finsupp.single ((markedSpineToFullCube q).onF f) 1
  | .inr x => hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedBaseCapFilling q x)

def rootedAugmentedChain2 :
    ((cappedSpineCx q).F →₀ ℤ) →ₗ[ℤ]
      ((orderCx (QCube (cmpRel (GenusVertex q)))).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (rootedAugmentedFace q)

/-- The constructed full comparison commutes with forgetting the actual deck coordinate. -/
theorem rootedCoverChain2_hurewicz c :
    hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedCoverChain2 q c) = rootedAugmentedChain2 q (Finsupp.mapDomain Prod.snd c) := by
  induction c using Finsupp.induction_linear with
  | single gf n =>
      rw [rootedCoverChain2, Finsupp.linearCombination_single, map_smul,
        Finsupp.mapDomain_single, rootedAugmentedChain2, Finsupp.linearCombination_single]
      congr 1
      obtain ⟨g, f | x⟩ := gf
      · change Finsupp.mapDomain (univProj _ _).onF
          (Finsupp.single (rootedOldFace q g f) 1) =
          Finsupp.single ((markedSpineToFullCube q).onF f) 1
        rw [Finsupp.mapDomain_single]
        rfl
      · exact hurewicz_deck_faceChains _ _ _

  | _ => simp_all [map_add, Finsupp.mapDomain_add]
/-- The augmented comparison of a genuine capped-cover cycle is an actual three-boundary. -/
theorem rootedAugmentedCycle_boundary3 c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ y,
      ordBoundary3 y = rootedAugmentedChain2 q (Finsupp.mapDomain Prod.snd c) := by
  obtain ⟨z, hz⟩ := rootedCoverCycle_fullCube_filling q c hc
  grind [hurewicz_uOrdBoundary3, rootedCoverChain2_hurewicz, Finsupp.mapDomain]
end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]
abbrev fullCubeMarkBase := (markedSpineToFullCube q).onV (markedSpineBase q)
abbrev fullCubeMarkCover := uCover (orderCx (QCube (cmpRel (GenusVertex q)))) (fullCubeMarkBase q)

def fullCubeBaseCapChain (x : Fin q × Bool) : (fullCubeMarkCover q).F →₀ ℤ :=
  fullCubeCoverCapChain q x (UV.base _ (fullCubeMarkBase q)) rfl
abbrev markingOldCover :=
  uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q))

/-- The marking correction is supported on actual old-block cover faces. -/
theorem exists_lifted_marking_correction x :
    ∃ d,
      Comb.bdry2 (fullCubeMarkCover q)
        (chain2 (univLift _ (oldToFullCube q) (posQCube (gBase q))) d) =
      pathChain (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
        (UV.base _ (fullCubeMarkBase q))) -
      pathChain (uLiftPath (mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
        (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)))
        (UV.base _ (fullCubeMarkBase q))) := by
  have hp := (spineMarkedLoop_toOld_htpy q x).symm.isPath
    (isPath_mapPath (surfCx _) (isPath_gSig q (x.1.val, x.2)))
  obtain ⟨d, hd⟩ := @exists_mapped_lifted_homotopy_chain
    (orderCx (QOld (cmpRel (GenusVertex q)))) (orderCx (QCube (cmpRel (GenusVertex q))))
    (posQCube (gBase q)) (oldToFullCube q)
    (UV.base (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q)))
    (mapPath (genusSpineToOld q) (spineMarkedLoop q x).1)
    (mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2)))
    (posQCube (gBase q)) hp (spineMarkedLoop_toOld_htpy q x)
  refine ⟨d, ?_⟩
  have he1 : mapPath (oldToFullCube q)
      (mapPath (genusSpineToOld q) (spineMarkedLoop q x).1) =
      mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1 := by
    convert congrArg (fun p => mapPath (oldToFullCube q)
      (mapPath (genusSpineToOld q) p)) (markedSpineLoop_inclusion q x).symm using 1 <;>
      simp only [markedSpineToFullCube, mapPath, Hom.comp, List.map_map, Function.comp_def] <;> rfl
  have he2 : mapPath (oldToFullCube q)
      (mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2))) =
      mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
        (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)) := by
    simp only [mapPath, List.map_map]
    rfl
  aesop

def liftedMarkingCorrection (x : Fin q × Bool) :
    (markingOldCover q).F →₀ ℤ :=
  Classical.choose (exists_lifted_marking_correction q x)

theorem liftedMarkingCorrection_boundary x :
    Comb.bdry2 (fullCubeMarkCover q)
      (chain2 (univLift _ (oldToFullCube q) (posQCube (gBase q)))
        (liftedMarkingCorrection q x)) =
    pathChain (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
      (UV.base _ (fullCubeMarkBase q))) -
    pathChain (uLiftPath (mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
      (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)))
      (UV.base _ (fullCubeMarkBase q))) :=
  Classical.choose_spec (exists_lifted_marking_correction q x)

def markingCornerLift :
    UV (orderCx (QCube (cmpRel (GenusVertex q)))) (fullCubeMarkBase q) :=
  extend (coneRadial (surfaceFullCube (cmpRel (GenusVertex q)))
    (positiveCorner _) (positiveCorner_le_surface _) (gBase q), false)
    (UV.base _ (fullCubeMarkBase q))


theorem markingCornerLift_reference_base :
    coneCoverReference (surfaceFullCube (cmpRel (GenusVertex q)))
      (positiveCorner _) (positiveCorner_le_surface _) (markingCornerLift q) (gBase q) =
      UV.base _ (fullCubeMarkBase q) := by
  have h := extend_revGerm (X := orderCx (QCube (cmpRel (GenusVertex q))))
    (c := UV.base _ (fullCubeMarkBase q))
    (eb := (coneRadial (surfaceFullCube (cmpRel (GenusVertex q)))
      (positiveCorner _) (positiveCorner_le_surface _) (gBase q), false)) rfl
  exact h

def markingCoverConeFan (x : Fin q × Bool) : (fullCubeMarkCover q).F →₀ ℤ :=
  coneCoverFan (surfaceFullCube (cmpRel (GenusVertex q))) (surfaceFullCube_monotone _)
    (positiveCorner _) (positiveCorner_le_surface _) (markingCornerLift q)
    ((fun q => endV_extend (by rfl)) q) (pathChain (gSig q (x.1.val, x.2)))

theorem markingCoverConeFan_boundary x :
    Comb.bdry2 (fullCubeMarkCover q) (markingCoverConeFan q x) =
      pathChain (uLiftPath (mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
        (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)))
        (UV.base _ (fullCubeMarkBase q))) := by
  rw [markingCoverConeFan, coneCoverFan_loop_lift_boundary _ _ _ _ _ _
    (isPath_gSig q (x.1.val, x.2)), markingCornerLift_reference_base]

def markingOldImage (x : Fin q × Bool) : (fullCubeMarkCover q).F →₀ ℤ :=
  chain2 (univLift _ (oldToFullCube q) (posQCube (gBase q))) (liftedMarkingCorrection q x)

def controlledCoverCap (x : Fin q × Bool) : (fullCubeMarkCover q).F →₀ ℤ :=
  markingOldImage q x + markingCoverConeFan q x

/-- The old-cover correction and the controlled cone fan fill the exact lifted cap loop. -/
theorem controlledCoverCap_boundary x :
    Comb.bdry2 (fullCubeMarkCover q) (controlledCoverCap q x) =
      pathChain (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
        (UV.base _ (fullCubeMarkBase q))) := by
  rw [controlledCoverCap, map_add, markingOldImage, liftedMarkingCorrection_boundary, markingCoverConeFan_boundary]
  abel

/-- Its projection splits into old-block faces and the explicit positive-corner cone fan. -/
theorem controlledCoverCap_hurewicz x :
    hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x) =
      chain2 (oldToFullCube q) (hurewicz _ (posQCube (gBase q)) (liftedMarkingCorrection q x)) +
        surfaceCornerFan (cmpRel (GenusVertex q)) (pathChain (gSig q (x.1.val, x.2))) := by
  rw [controlledCoverCap, map_add]
  apply congrArg₂ (· + ·)
  · exact hurewicz_univLift_chain2 (posQCube (gBase q)) (oldToFullCube q)
      (liftedMarkingCorrection q x)
  · rw [markingCoverConeFan, coneCoverFan_hurewicz]
    rfl

theorem rootedBaseCapFilling_hurewicz_eq x :
    hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedBaseCapFilling q x) =
    hurewicz _ (fullCubeMarkBase q) (fullCubeBaseCapChain q x) := by
  have haux (a : QCube (cmpRel (GenusVertex q)))
      (ha : endV (UV.base (orderCx (QCube (cmpRel (GenusVertex q)))) a) =
        fullCubeMarkBase q) :
      hurewicz _ a (fullCubeCoverCapChain q x (UV.base (orderCx (QCube (cmpRel (GenusVertex q)))) a) ha) =
        hurewicz _ (fullCubeMarkBase q) (fullCubeBaseCapChain q x) := by
    have he : a = fullCubeMarkBase q := ha
    subst a
    rfl
  unfold rootedBaseCapFilling SpanningTree.mappedTreeReference
  simp only [← markedSpineTree_root q, SpanningTree.treePath_root, mapPath,
    List.map_nil, extendList_nil]
  exact haux _ _


theorem rootedCap_controlled_difference_boundary3 x :
    ∃ y,
      ordBoundary3 y = rootedAugmentedFace q (.inr x) -
        hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x) := by
  change ∃ y, ordBoundary3 y =
    hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedBaseCapFilling q x) - _
  rw [rootedBaseCapFilling_hurewicz_eq]
  apply projected_fillings_difference_boundary3
  rw [fullCubeBaseCapChain, fullCubeCoverCapChain_boundary, controlledCoverCap_boundary]

def controlledAugmentedFace : (cappedSpineCx q).F →
    (orderCx (QCube (cmpRel (GenusVertex q)))).F →₀ ℤ
  | .inl f => Finsupp.single ((markedSpineToFullCube q).onF f) 1
  | .inr x => hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x)

def controlledAugmentedChain2 :
    ((cappedSpineCx q).F →₀ ℤ) →ₗ[ℤ]
      ((orderCx (QCube (cmpRel (GenusVertex q)))).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (controlledAugmentedFace q)

/-- Replacing all chosen cap fillings by controlled fillings changes the comparison
only by an ordinary three-boundary. -/
theorem augmentedComparison_difference_boundary3 c :
    ∃ y,
      ordBoundary3 y = rootedAugmentedChain2 q c - controlledAugmentedChain2 q c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add c d hc hd =>
      obtain ⟨y, hy⟩ := hc
      obtain ⟨z, hz⟩ := hd
      refine ⟨y + z, ?_⟩
      rw [map_add, hy, hz, map_add, map_add]
      abel
  | single f n =>
      obtain f | x := f
      · refine ⟨0, ?_⟩
        simp [rootedAugmentedChain2, controlledAugmentedChain2,
          rootedAugmentedFace, controlledAugmentedFace]
      · obtain ⟨y, hy⟩ := rootedCap_controlled_difference_boundary3 q x
        refine ⟨n • y, ?_⟩
        rw [map_smul, hy, rootedAugmentedChain2, controlledAugmentedChain2,
          Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_sub]
        rfl

/-- The controlled comparison of every actual capped-cover cycle is a three-boundary. -/
theorem controlledAugmentedCycle_boundary3 c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ y,
      ordBoundary3 y = controlledAugmentedChain2 q (Finsupp.mapDomain Prod.snd c) := by
  obtain ⟨y, hy⟩ := rootedAugmentedCycle_boundary3 q c hc
  obtain ⟨z, hz⟩ := augmentedComparison_difference_boundary3 q
    (Finsupp.mapDomain Prod.snd c)
  refine ⟨y - z, ?_⟩
  simp_all

theorem cornerSurfaceChain2_oldToFullCube
    c :
    cornerSurfaceChain2 (cmpRel (GenusVertex q)) (chain2 (oldToFullCube q) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | single f n =>
      have hn := oldToFullCube_face_ne_corner q f
      change chain1 (cornerSurfaceMap _) (cornerChain2 (positiveCorner _)
        (Finsupp.mapDomain (oldToFullCube q).onF (Finsupp.single f n))) = 0
      rw [Finsupp.mapDomain_single, cornerChain2, Finsupp.linearCombination_single]
      simp [cornerTriangleEdge, hn]

  | _ => simp_all
theorem cornerSurfaceChain2_controlledCoverCap x :
    cornerSurfaceChain2 (cmpRel (GenusVertex q))
      (hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x)) =
        pathChain (gSig q (x.1.val, x.2)) := by
  rw [controlledCoverCap_hurewicz, map_add, cornerSurfaceChain2_oldToFullCube,
    cornerSurfaceChain2_surfaceCornerFan, zero_add]

def capSurfaceFace : (cappedSpineCx q).F →
    (orderCx (NeSpx (cmpRel (GenusVertex q)))).E →₀ ℤ
  | .inl _ => 0
  | .inr x => pathChain (gSig q (x.1.val, x.2))

def capSurfaceChain2 : ((cappedSpineCx q).F →₀ ℤ) →ₗ[ℤ]
    ((orderCx (NeSpx (cmpRel (GenusVertex q)))).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (capSurfaceFace q)

theorem cornerSurfaceChain2_controlledAugmentedChain2 c :
    cornerSurfaceChain2 (cmpRel (GenusVertex q)) (controlledAugmentedChain2 q c) =
      capSurfaceChain2 q c := by
  induction c using Finsupp.induction_linear with
  | single f n =>
      rw [controlledAugmentedChain2, Finsupp.linearCombination_single, map_smul,
        capSurfaceChain2, Finsupp.linearCombination_single]
      apply congrArg (n • ·)
      obtain f | x := f
      · change cornerSurfaceChain2 _ (Finsupp.single ((markedSpineToFullCube q).onF f) 1) = 0
        have h := cornerSurfaceChain2_oldToFullCube q
          (Finsupp.single (((genusSpineToOld q).comp (componentIncl (genusSpineCx q) (spineBase q))).onF f) 1)
        change cornerSurfaceChain2 _ (Finsupp.mapDomain (oldToFullCube q).onF
          (Finsupp.single (((genusSpineToOld q).comp
            (componentIncl (genusSpineCx q) (spineBase q))).onF f) 1)) = 0 at h
        rw [Finsupp.mapDomain_single] at h
        exact h
      · exact cornerSurfaceChain2_controlledCoverCap q x

  | _ => simp_all
/-- The actual augmented capping loops of every capped-cover cycle form a surface boundary. -/
theorem capSurfaceCycle_boundary c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d,
      Comb.bdry2 _ d = capSurfaceChain2 q (Finsupp.mapDomain Prod.snd c) := by
  obtain ⟨y, hy⟩ := controlledAugmentedCycle_boundary3 q c hc
  refine ⟨-cornerSurfaceChain3 _ y, ?_⟩
  rw [map_neg, ← cornerSurfaceChain2_ordBoundary3, hy,
    cornerSurfaceChain2_controlledAugmentedChain2]

end

section
open Mirror Comb PresModel
variable (q : ℕ) [NeZero q]
def characterRel : Empty ⊕ PUnit → FreeGroup (ℕ × Bool) := fun _ => 1
def characterA (h : ℕ) : ℕ × Bool := (h, false)
def characterB (h : ℕ) : ℕ × Bool := (h, true)
def characterGen (x : ℕ × Bool) : Multiplicative ((ℕ × Bool) →₀ ℤ) :=
  Multiplicative.ofAdd (Finsupp.single x 1)

theorem characterRel_read j :
    wordVal characterGen (genusW characterRel characterA characterB q j) = 1 := by
  obtain j | j := j
  · exact j.elim
  · rw [genusW_inr, wordVal, mk_surfWord, map_commWord]
    simp [commWord, mul_comm]

def surfaceCharacterCocycle :
    OrdCocycle (NeSpx (cmpRel (GenusVertex q))) (Multiplicative ((ℕ × Bool) →₀ ℤ)) :=
  (presCoc (genusW characterRel characterA characterB q) characterGen
    (characterRel_read q)).pullback
      (genusAtt characterRel characterA characterB q)
      (genusAtt characterRel characterA characterB q).monotone

/-- This explicit surface cocycle evaluates each actual marking to its distinct basis vector. -/
theorem surfaceCharacterCocycle_gSig (x : Fin q × Bool) :
    (surfaceCharacterCocycle q).readPath (gSig q (x.1.val, x.2)) =
      Multiplicative.ofAdd (Finsupp.single (x.1.val, x.2) (1 : ℤ)) := by
  rw [surfaceCharacterCocycle, OrdCocycle.pullback_readPath]
  have h := (presCoc (genusW characterRel characterA characterB q) characterGen
    (characterRel_read q)).readPath_htpy
      (genus_hread characterRel characterA characterB q PUnit.unit.{1} (x.1.val, x.2))
  simp at h
  rw [h]
  have hl : genusLw characterA characterB q PUnit.unit.{1} (x.1.val, x.2) =
      [((x.1.val, x.2), true)] := by
    obtain ⟨i, b⟩ := x
    cases b <;>
      simp [genusLw, sLet, Nat.mod_eq_of_lt i.isLt, characterA, characterB,
        show (4 * i.val + 1) / 4 = i.val from by omega]
  rw [hl]
  exact reading_genClass _ _ _ _

/-- Evaluating this character extracts precisely the coefficient of each actual cap face. -/
theorem surfaceCharacter_capSurfaceChain2 c
    x :
    (surfaceCharacterCocycle q).chain1 (capSurfaceChain2 q c) (x.1.val, x.2) =
      c (.inr x) := by
  induction c using Finsupp.induction_linear with
  | single f n =>
      rw [capSurfaceChain2, Finsupp.linearCombination_single, LinearMap.map_smul]
      obtain f | z := f
      · simp [capSurfaceFace]
      · change (n • (surfaceCharacterCocycle q).chain1
          (pathChain (gSig q (z.1.val, z.2)))) (x.1.val, x.2) = _
        rw [OrdCocycle.chain1_pathChain, surfaceCharacterCocycle_gSig]
        change (n • Finsupp.single (z.1.val, z.2) (1 : ℤ)) (x.1.val, x.2) =
          (Finsupp.single (Sum.inr z) n :
            ((markedSpineCx q).F ⊕ (Fin q × Bool)) →₀ ℤ) (Sum.inr x)
        simp [Finsupp.single_apply, Prod.ext_iff, Fin.ext_iff]

  | _ => simp_all
/-- Every actual capped-cover cycle has zero augmented coefficient on every cap face. -/
theorem cappedCoverCycle_cap_augmentation_zero c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) x :
    Finsupp.mapDomain Prod.snd c (.inr x) = 0 := by
  obtain ⟨d, hd⟩ := capSurfaceCycle_boundary q c hc
  have h := (surfaceCharacterCocycle q).chain1_bdry2 d
  rw [hd] at h
  simpa [surfaceCharacter_capSurfaceChain2, Finsupp.zero_apply] using congrArg (fun z => z (x.1.val, x.2)) h
end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]
theorem exists_oldFaceChain_of_caps_zero (c : (cappedSpineCx q).F →₀ ℤ)
    (hc : ∀ x, c (.inr x) = 0) :
    ∃ d, Finsupp.mapDomain Sum.inl d = c := by
  refine ⟨c.comapDomain Sum.inl Sum.inl_injective.injOn, ?_⟩
  apply Finsupp.mapDomain_comapDomain _ Sum.inl_injective
  intro f hf
  obtain f | x := f
  · exact ⟨f, rfl⟩
  · exact False.elim ((Finsupp.mem_support_iff.mp hf) (hc x))

theorem controlledAugmentedChain2_old d :
    controlledAugmentedChain2 q (Finsupp.mapDomain Sum.inl d) =
      chain2 (markedSpineToFullCube q) d := by
  induction d using Finsupp.induction_linear with
  | single f n =>
      rw [Finsupp.mapDomain_single, controlledAugmentedChain2,
        Finsupp.linearCombination_single]
      change n • Finsupp.single ((markedSpineToFullCube q).onF f) 1 =
        Finsupp.mapDomain (markedSpineToFullCube q).onF (Finsupp.single f n)
      simp

  | _ => simp_all [Finsupp.mapDomain_add, map_add]
/-- Every actual capped-cover cycle augments entirely into old spine faces, whose
full-cube image is an actual ordinary three-boundary. -/
theorem cappedCoverCycle_old_augmentation (c : (cappedTreeCover q).F →₀ ℤ)
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
      ∃ y,
        ordBoundary3 y = chain2 (markedSpineToFullCube q) d := by
  obtain ⟨d, hd⟩ := exists_oldFaceChain_of_caps_zero q (Finsupp.mapDomain Prod.snd c)
    (cappedCoverCycle_cap_augmentation_zero q c hc)
  obtain ⟨y, hy⟩ := controlledAugmentedCycle_boundary3 q c hc
  refine ⟨d, hd, y, ?_⟩
  rw [← hd, controlledAugmentedChain2_old] at hy
  exact hy

theorem cappedCoverCycle_old_augmentation_cycle c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
      Comb.bdry2 (markedSpineCx q) d = 0 ∧
      ∃ y,
        ordBoundary3 y = chain2 (markedSpineToFullCube q) d := by
  obtain ⟨d, hd, y, hy⟩ := cappedCoverCycle_old_augmentation q c hc
  have hp : Comb.bdry2 (cappedSpineCx q) (Finsupp.mapDomain Prod.snd c) = 0 := by
    let f : Hom (cappedTreeCover q) (cappedSpineCx q) :=
      SpanningTree.treeCoverProj (cappedSpineTree q) (relSub (cappedSpinePresentation q)) _
    change Comb.bdry2 (cappedSpineCx q) (chain2 f c) = 0
    rw [bdry2_chain2, hc, map_zero]
  rw [← hd] at hp
  change Comb.bdry2 (cappedSpineCx q) (chain2 (cappedSpineIncl q) d) = 0 at hp
  rw [bdry2_chain2] at hp
  have hzero : Comb.bdry2 (markedSpineCx q) d = 0 := by
    convert hp using 1 <;>
      simp only [chain1, cappedSpineIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_id]
  tauto
theorem markedSpineCycle_positive_square_zero d
    (hd : Comb.bdry2 (markedSpineCx q) d = 0)
    s (hs : s.1.sgn = 0) :
    qSquareCycleCoefficients (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d)) s = 0 := by
  have hcycle : Comb.bdry2 (orderCx (QCube (cmpRel (GenusVertex q))))
      (chain2 (markedSpineToFullCube q) d) = 0 := by
    rw [bdry2_chain2, hd, map_zero]
  exact qSquareCycleCoefficients_positive_zero _
    (markedSpineToFullCube_normalized_dimension q d)
    (normalizeOrdChain2_cycle _ hcycle)
    (markedSpineToFullCube_normalized_zero_at_origin q d) s hs

/-- Every capped-cover cycle has an actual old-spine augmentation whose recovered
ordinary coordinate chain is killed by the chosen geometric genus collapse. -/
theorem cappedCoverCycle_oldCoordinate_collapse_zero
    (c : (cappedTreeCover q).F →₀ ℤ) (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
      Comb.bdry2 (markedSpineCx q) d = 0 ∧
      CollapseChain.cmap (cubeBdry (V := GenusVertex q)) (genusChainCollapse q)
        (Finsupp.lmapDomain ℤ ℤ Sum.inl
          (Finsupp.lmapDomain ℤ ℤ
            (fun s => qCubeToCoordinate s.1)
            (qSquareCycleCoefficients
              (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d))))) = 0 := by
  obtain ⟨d, hd, hcycle, y, hy⟩ := cappedCoverCycle_old_augmentation_cycle q c hc
  obtain ⟨z, hz⟩ := normalized_boundary3 _ ⟨y, hy⟩
  obtain ⟨r, hr⟩ := qCube_three_coordinate_boundary_reconstruction z
    (fun t _ => genus_chain_card_le_three q (genus_simplex_mem_faces q t.1.2.2.2.isSimplex))
    (fun s hs => markedSpineToFullCube_normalized_dimension q d s (hz ▸ hs))
  rw [hz] at hr
  have hcut : CollapseChain.cmap (cubeBdry (V := GenusVertex q)) (genusChainCollapse q)
      (Sum.elim 0 (fun σ => -qThreeCutFaceChain r σ)) = 0 :=
    genusChainCollapse_cutSurface_eq_zero q (qThreeCutFaceChain r)
      (qThreeCutFaceChain_cycle r fun σ => hr ▸ qSquareCoordinate_positive_zero _ (markedSpineCycle_positive_square_zero q d hcycle) σ)
      (fun σ hnot => by by_contra hn; exact hnot (qThreeCutFaceChain_support r σ hn).1)
      (fun σ hnot => by by_contra hn; exact hnot (genus_simplex_mem_faces q (qThreeCutFaceChain_support r σ hn).2))
  let x := Finsupp.lmapDomain ℤ ℤ
    (Sum.inl : Cube (GenusVertex q) → Cube (GenusVertex q) ⊕ Finset (GenusVertex q))
    (Finsupp.linearCombination ℤ (fun t => qCubeCoordinateFacetChain t.1) r)
  have hsplit : (qThreeTruncatedCoordinateBoundary r : (Cube (GenusVertex q) ⊕ Finset (GenusVertex q)) → ℤ) =
      (x : _ → ℤ) + Sum.elim (0 : Cube (GenusVertex q) → ℤ) (fun σ => -qThreeCutFaceChain r σ) := by
    funext f; rw [qThreeTruncatedCoordinateBoundary_split, Finsupp.sub_apply]
    cases f with
    | inl g =>
        have hz : Finsupp.mapDomain (Sum.inr : Finset (GenusVertex q) → Cube (GenusVertex q) ⊕ Finset (GenusVertex q))
            (qThreeCutFaceChain r) (Sum.inl g) = 0 := Finsupp.mapDomain_notin_range _ _ (by rintro ⟨σ, h⟩; cases h)
        aesop
    | inr σ =>
        have hc : Finsupp.mapDomain (Sum.inr : Finset (GenusVertex q) → Cube (GenusVertex q) ⊕ Finset (GenusVertex q))
            (qThreeCutFaceChain r) (Sum.inr σ) = qThreeCutFaceChain r σ :=
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ σ
        tauto
  have hz' := genus_truncated_three_boundary_collapse_zero q r
  rw [hsplit, CollapseChain.cmap_add, hcut, add_zero] at hz'
  refine ⟨d, hd, hcycle, ?_⟩
  grind

theorem markedSpineFace_top_dimension_two (f : (markedSpineCx q).F) :
    truncatedCellDimension f.1.1.2.2.1 = 2 := by
  have h01 := genusSpineCellDimension_strictMono q f.1.2.1
  have h12 := genusSpineCellDimension_strictMono q f.1.2.2
  grind [genusSpineCell_dimension_le_two]

/-- Every genuine two-flag of the surviving spine ends at an ordinary retained square,
not at a cut cell (all cut triangles were removed). -/
theorem markedSpineFace_top_old (f : (markedSpineCx q).F) :
    ∃ a, f.1.1.2.2.1 = Sum.inl a := by
  have hd := markedSpineFace_top_dimension_two q f
  cases hc : f.1.1.2.2.1 with
  | inl a => exact ⟨a, rfl⟩
  | inr σ =>
      have hs := f.1.1.2.2.2
      rw [hc] at hs
      have hcard := genusSpine_cut_card_le_two q σ hs
      rw [hc] at hd
      change σ.1.card - 1 = 2 at hd
      omega

/-- A nonzero recovered square coefficient comes from an actual ordinary two-cell
surviving the chosen genus collapse. -/
theorem markedSpine_square_coefficient_support d
    s
    (hs : qSquareCycleCoefficients
      (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d)) s ≠ 0) :
    ∃ a,
      (Sum.inl a : GenusTruncatedCell q) ∈ genusSpineCellSet q ∧ a.1 = s.1 := by
  change normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d)
    (squareFlag s.1 (qSquareLeft s) (qSquareRight s) (qSquare_directions_ne s)
      (qSquare_free_directions s) (false, 0, false)) ≠ 0 at hs
  obtain ⟨t, ht, he⟩ := normalizeOrdChain2_support _ _ (Finsupp.mem_support_iff.mpr hs)
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  have htop := congrArg (fun t => t.2.2) he
  simp [squareFlag_top] at htop
  rw [← hf] at htop
  obtain ⟨a, ha⟩ := markedSpineFace_top_old q f
  have hmem := f.1.1.2.2.2
  rw [ha] at hmem
  refine ⟨a, hmem, ?_⟩
  change (genusSpineCellToOld q f.1.1.2.2).1 = s.1 at htop
  simpa [genusSpineCellToOld, truncatedCellRetraction, ha] using htop

def markedSpineSquareCoefficients : ((markedSpineCx q).F →₀ ℤ) →ₗ[ℤ]
    (QSquare (cmpRel (GenusVertex q)) →₀ ℤ) :=
  qSquareCycleCoefficients.comp (normalizeOrdChain2.comp (chain2 (markedSpineToFullCube q)))

def markedSpineCoordinateChain : ((markedSpineCx q).F →₀ ℤ) →ₗ[ℤ]
    (Cube (GenusVertex q) →₀ ℤ) :=
  (Finsupp.lmapDomain ℤ ℤ
    (fun s => qCubeToCoordinate s.1)).comp
      (markedSpineSquareCoefficients q)

def markedSpineExtendedCoordinateChain : ((markedSpineCx q).F →₀ ℤ) →ₗ[ℤ]
    ((Cube (GenusVertex q) ⊕ Finset (GenusVertex q)) →₀ ℤ) :=
  (Finsupp.lmapDomain ℤ ℤ Sum.inl).comp (markedSpineCoordinateChain q)

theorem markedSpineCoordinateChain_zero_on_removed_square
    d g
    (hg : Sum.inl g ∈ (genusChainCollapse q).map Prod.snd) :
    markedSpineCoordinateChain q d g = 0 := by
  by_contra hn
  have hmem := Finsupp.mem_support_iff.mpr hn
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
  obtain ⟨a, ha, hae⟩ := markedSpine_square_coefficient_support q d s
    (Finsupp.mem_support_iff.mp hs)
  have hnot := ha.2
  change Sum.inl (qCubeToCoordinate a.1) ∉ (genusChainCollapse q).map Prod.snd at hnot
  simp_all

theorem markedSpineExtendedCoordinateChain_zero_on_removed_face
    d f
    (hf : f ∈ (genusChainCollapse q).map Prod.snd) :
    markedSpineExtendedCoordinateChain q d f = 0 := by
  cases f with
  | inl g =>
      erw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      exact markedSpineCoordinateChain_zero_on_removed_square q d g hf
  | inr σ =>
      exact Finsupp.mapDomain_notin_range _ _ (by rintro ⟨g, he⟩; cases he)

/-- The actual recovered coordinate chain of every old-spine two-chain is fixed by the
chosen geometric collapse because it has no coefficient on a removed face. -/
theorem markedSpineExtendedCoordinateChain_fixed d :
    CollapseChain.cmap (cubeBdry (V := GenusVertex q)) (genusChainCollapse q)
      (markedSpineExtendedCoordinateChain q d) = markedSpineExtendedCoordinateChain q d := by
  apply CollapseChain.cmap_of_forall_eq_zero
  intro p hp
  exact markedSpineExtendedCoordinateChain_zero_on_removed_face q d p.2
    (List.mem_map.mpr ⟨p, hp, rfl⟩)

theorem markedSpineSquareCoefficients_zero_of_collapse d
    (hd : CollapseChain.cmap (cubeBdry (V := GenusVertex q)) (genusChainCollapse q)
      (markedSpineExtendedCoordinateChain q d) = 0) :
    markedSpineSquareCoefficients q d = 0 := by
  have hfun : (markedSpineExtendedCoordinateChain q d :
      (Cube (GenusVertex q) ⊕ Finset (GenusVertex q)) → ℤ) = 0 := by
    rw [← markedSpineExtendedCoordinateChain_fixed q d]
    exact hd
  have hfin : markedSpineExtendedCoordinateChain q d = 0 := by simp_all
  have hcoord : markedSpineCoordinateChain q d = 0 := by
    apply Finsupp.mapDomain_injective
      (Sum.inl_injective : Function.Injective
        (Sum.inl : Cube (GenusVertex q) → Cube (GenusVertex q) ⊕ Finset (GenusVertex q)))
    rw [Finsupp.mapDomain_zero]
    exact hfin
  apply Finsupp.mapDomain_injective
    (show Function.Injective
      (fun s => qCubeToCoordinate s.1) from
      fun _ _ h => Subtype.ext (qCubeToCoordinate_injective h))
  rw [Finsupp.mapDomain_zero]
  exact hcoord

/-- For an actual old-spine cycle, zero recovered square coefficients imply its normalized
full-cube image is the zero chain by the proved two-cycle subdivision dictionary. -/
theorem markedSpine_normalized_image_zero_of_coefficients d
    (hd : Comb.bdry2 (markedSpineCx q) d = 0)
    (hcoeff : markedSpineSquareCoefficients q d = 0) :
    normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) = 0 := by
  have hcycle : Comb.bdry2 (orderCx (QCube (cmpRel (GenusVertex q))))
      (chain2 (markedSpineToFullCube q) d) = 0 := by
    rw [bdry2_chain2, hd, map_zero]
  have he := qCube_twoCycle_reconstruction _
    (markedSpineToFullCube_normalized_dimension q d) (normalizeOrdChain2_cycle _ hcycle)
  change qSquareChainSubdivision (markedSpineSquareCoefficients q d) = _ at he
  simp_all

/-- Every actual capped-cover cycle augments into an old-spine cycle whose normalized
full-cube chain image is exactly zero. -/
theorem cappedCoverCycle_old_normalized_image_zero
    c (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
      Comb.bdry2 (markedSpineCx q) d = 0 ∧
      normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) = 0 := by
  obtain ⟨d, hd, hcycle, hcollapse⟩ := cappedCoverCycle_oldCoordinate_collapse_zero q c hc
  exact ⟨d, hd, hcycle, markedSpine_normalized_image_zero_of_coefficients q d hcycle
    (markedSpineSquareCoefficients_zero_of_collapse q d hcollapse)⟩

end

section
variable (q : ℕ) [NeZero q]
theorem genus_positive_old_cell_survives c
    (hsgn : c.1.sgn = 0) (hdim : c.1.spx.card ≤ 2) :
    (Sum.inl c : GenusTruncatedCell q) ∈ genusSpineCellSet q := by
  refine ⟨hdim, ?_⟩
  intro hremoved
  obtain ⟨⟨t, f⟩, hp, he⟩ := List.mem_map.mp hremoved
  change f = Sum.inl (qCubeToCoordinate c.1) at he
  subst f
  have hi := (genusChainCollapse_isPairCollapse q).pair_inc hp
  by_cases htwo : c.1.spx.card = 2
  · simp [spineInc, freeSet_qCubeToCoordinate, htwo] at hi
    rw [qCubeToCoordinate_sgn_zero c.1 hsgn] at hi
    obtain ⟨j, _, _, ht⟩ := mem_cofaces.mp hi
    have hpos : t = posCube (freeSet t) := by
      rw [ht, update_posCube, freeSet_posCube]
    exact genusChainCollapse_old_face_nonpositive q t (qCubeToCoordinate c.1) hp hpos
  · simp [spineInc, freeSet_qCubeToCoordinate, htwo] at hi

theorem genusSpine_retraction_survives (c : GenusSpineCell q) :
    oldCellIncl (truncatedCellRetraction c.1) ∈ genusSpineCellSet q := by
  cases hc : c.1 with
  | inl a => simpa [oldCellIncl, truncatedCellRetraction, hc] using c.2
  | inr σ =>
      have hs := c.2
      rw [hc] at hs
      have hcard := genusSpine_cut_card_le_two q σ hs
      apply genus_positive_old_cell_survives q (posQCube ⟨σ.1, σ.2⟩) rfl hcard

/-- The retained-cube retraction is an actual endomorphism of the surviving spine. -/
def genusSpineRetraction (c : GenusSpineCell q) : GenusSpineCell q :=
  ⟨oldCellIncl (truncatedCellRetraction c.1), genusSpine_retraction_survives q c⟩

theorem genusSpineRetraction_monotone : Monotone (genusSpineRetraction q) :=
  fun _ _ h => oldCellIncl_monotone (truncatedCellRetraction_monotone h)

theorem genusSpine_le_retraction c : c ≤ genusSpineRetraction q c :=
  truncatedCell_le_retraction c.1
end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]
theorem genusSpine_strict_three_flags_empty : IsEmpty (StrictOrdTet (GenusSpineCell q)) := by
  refine ⟨fun t => ?_⟩
  have h01 := genusSpineCellDimension_strictMono q t.2.1
  have h12 := genusSpineCellDimension_strictMono q t.2.2.1
  have h23 := genusSpineCellDimension_strictMono q t.2.2.2
  grind [genusSpineCell_dimension_le_two]

/-- The actual pointwise order comparison supplies a finite full-nerve homotopy chain. -/
theorem genusSpine_cycle_retraction_boundary c
    (hc : Comb.bdry2 (orderCx (GenusSpineCell q)) c = 0) :
    ∃ y, ordBoundary3 y =
      chain2 (orderCxMap (genusSpineRetraction q) (genusSpineRetraction_monotone q)) c - c := by
  let g := genusSpineRetraction q
  let p := Nerve.prism id g (ordNerveChain2 c)
  have hp :=
    Nerve.prism_mem_inc monotone_id (genusSpineRetraction_monotone q)
      (genusSpine_le_retraction q) (ordNerveChain2_mem_inc c)
  have hd := (ordNerveChain2_cycle_iff c).mpr hc
  have hb : Nerve.bdry p = Nerve.cmap g (ordNerveChain2 c) - ordNerveChain2 c := by
    simpa [p, hd] using Nerve.bdry_prism_add_prism_bdry id g (ordNerveChain2 c)
  let b := Nerve.lengthProjection 4 p
  have hbi : b ∈ Nerve.Inc (GenusSpineCell q) := Nerve.lengthProjection_mem_inc _ hp
  have hdeg : Nerve.lengthProjection 4 b = b := Nerve.lengthProjection_idempotent _ _
  have hbdry : Nerve.bdry b = Nerve.lengthProjection 3
      (Nerve.cmap g (ordNerveChain2 c)) - ordNerveChain2 c := by
    rw [← Nerve.lengthProjection_bdry, hb, map_sub, ordNerveChain2_lengthProjection]
  refine ⟨decodeOrdNerve3 b, ?_⟩
  apply ordNerveChain2_injective
  rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hbi, hdeg, map_sub, hbdry]
  rw [← ordNerveChain2_chain2 g (genusSpineRetraction_monotone q),
    ordNerveChain2_lengthProjection]

/-- On the actual two-dimensional surviving spine, the retained-cube retraction fixes
normalized two-cycles exactly because there are no nondegenerate three-flags. -/
theorem genusSpine_normalized_retraction_cycle c
    (hc : Comb.bdry2 (orderCx (GenusSpineCell q)) c = 0) :
    normalizeOrdChain2
      (chain2 (orderCxMap (genusSpineRetraction q) (genusSpineRetraction_monotone q)) c) =
      normalizeOrdChain2 c := by
  obtain ⟨y, hy⟩ := genusSpine_cycle_retraction_boundary q c hc
  haveI := genusSpine_strict_three_flags_empty q
  have hzero : normalizeOrdChain3 y = 0 := by
    ext t
    exact isEmptyElim t
  have he := congrArg normalizeOrdChain2 hy
  rw [normalizeOrdChain2_ordBoundary3, hzero, map_zero, map_sub] at he
  exact (sub_eq_zero.mp he.symm)
def genusSpineOrdinaryCells : Set (GenusSpineCell q) :=
  {c | ∃ a, c.1 = Sum.inl a}

def genusSpineCellToFullCube (c : GenusSpineCell q) : QCube (cmpRel (GenusVertex q)) :=
  (genusSpineCellToOld q c).1

theorem genusSpineCellToFullCube_monotone : Monotone (genusSpineCellToFullCube q) :=
  fun _ _ h => genusSpineCellToOld_monotone q h


theorem genusSpineRetraction_ordinary c :
    genusSpineRetraction q c ∈ genusSpineOrdinaryCells q :=
  ⟨truncatedCellRetraction c.1, rfl⟩

theorem genusSpine_normalized_retraction_support
    z
    t
    (ht : t ∈ (normalizeOrdChain2 (chain2
      (orderCxMap (genusSpineRetraction q) (genusSpineRetraction_monotone q)) z)).support) :
    t.1.1 ∈ genusSpineOrdinaryCells q ∧ t.1.2.1 ∈ genusSpineOrdinaryCells q ∧
      t.1.2.2 ∈ genusSpineOrdinaryCells q := by
  obtain ⟨a, ha, he⟩ := normalizeOrdChain2_support _ _ ht
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  rw [← he, ← hb]
  exact ⟨genusSpineRetraction_ordinary q b.1.1,
    genusSpineRetraction_ordinary q b.1.2.1, genusSpineRetraction_ordinary q b.1.2.2⟩

/-- Every actual strict two-cycle of the surviving spine is supported on retained
ordinary cells, by the proved dimension-two retraction homotopy. -/
theorem genusSpine_cycle_ordinary_support d
    (hd : Comb.bdry2 (genusSpineCx q) d = 0) t
    (ht : t ∈ d.support) :
    t.1.1 ∈ genusSpineOrdinaryCells q ∧ t.1.2.1 ∈ genusSpineOrdinaryCells q ∧
      t.1.2.2 ∈ genusSpineOrdinaryCells q := by
  let z := chain2 (strictOrderIncl (GenusSpineCell q)) d
  have hcycle : Comb.bdry2 (orderCx (GenusSpineCell q)) z = 0 := by
    erw [bdry2_chain2, hd, map_zero]
  have he := genusSpine_normalized_retraction_cycle q z hcycle
  have hnorm := normalizeOrdChain2_inclusion d
  erw [hnorm] at he
  apply genusSpine_normalized_retraction_support q z t
  rwa [he]

/-- The actual normalized map to full quotient cubes is faithful on surviving-spine
cycles; this is proved from ordinary-cell injectivity and the actual spine retraction. -/
theorem genusSpine_cycle_zero_of_normalized_full_image d
    (hd : Comb.bdry2 (genusSpineCx q) d = 0)
    (hz : normalizedStrictChain2 (genusSpineCellToFullCube q)
      (genusSpineCellToFullCube_monotone q) d = 0) : d = 0 :=
  normalizedStrictChain2_zero_of_injOn _ _ (genusSpineOrdinaryCells q)
    ((by
       rintro c ⟨a, ha⟩ d ⟨b, hb⟩ he
       have hab := Subtype.ext (by
         simpa [genusSpineCellToFullCube, genusSpineCellToOld, truncatedCellRetraction, ha, hb] using he)
       apply Subtype.ext
       rw [ha, hb, hab])) d
    (genusSpine_cycle_ordinary_support q d hd) hz

theorem markedSpine_cycle_zero_of_normalized_full_image d
    (hd : Comb.bdry2 (markedSpineCx q) d = 0)
    (hz : normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) = 0) : d = 0 := by
  let c := chain2 (componentIncl (genusSpineCx q) (spineBase q)) d
  have hcycle : Comb.bdry2 (genusSpineCx q) c = 0 := by
    erw [bdry2_chain2, hd, map_zero]
  have he : normalizedStrictChain2 (genusSpineCellToFullCube q)
      (genusSpineCellToFullCube_monotone q) c =
      normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) := by
    change normalizeOrdChain2 (Finsupp.mapDomain
        (orderCxMap (genusSpineCellToFullCube q) (genusSpineCellToFullCube_monotone q)).onF
        (Finsupp.mapDomain (strictOrderIncl (GenusSpineCell q)).onF
          (Finsupp.mapDomain (componentIncl (genusSpineCx q) (spineBase q)).onF d))) =
      normalizeOrdChain2 (Finsupp.mapDomain (markedSpineToFullCube q).onF d)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  have hc := genusSpine_cycle_zero_of_normalized_full_image q c hcycle (he.trans hz)
  apply Finsupp.mapDomain_injective
    (componentIncl_injective_onF (X := genusSpineCx q) (spineBase q))
  rw [Finsupp.mapDomain_zero]
  exact hc

/-- Every actual capped-cover cycle has zero old-spine augmentation. -/
theorem cappedCoverCycle_old_augmentation_zero
    c (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧ d = 0 := by
  obtain ⟨d, hd, hcycle, hz⟩ := cappedCoverCycle_old_normalized_image_zero q c hc
  simp_all [markedSpine_cycle_zero_of_normalized_full_image]

/-- The complete augmentation of every actual capped-cover two-cycle is zero. This
includes all old spine faces as well as the previously proved cap coefficients. -/
theorem cappedCoverCycle_total_augmentation_zero
    c (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    Finsupp.mapDomain Prod.snd c = 0 := by
  obtain ⟨d, hd, rfl⟩ := cappedCoverCycle_old_augmentation_zero q c hc
  tauto

end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]
theorem cappedPresentationCycle_treeCycle
    c
    (hc : Comb.bdry2 (univCover (cappedSpinePresentation q)) c = 0) :
    Comb.bdry2 (cappedTreeCover q) c = 0 := by
  let T := cappedSpineTree q
  let N := relSub (cappedSpinePresentation q)
  have hN : ∀ f, SpanningTree.treeRel T f ∈ N := by
    intro f
    rw [cappedSpineTree_rel]
    exact rel_mem_relSub (cappedSpinePresentation q) f
  have hp : SpanningTree.piE T N (Comb.bdry2 (cappedTreeCover q) c) = 0 := by
    rw [SpanningTree.piE_bdry2 (hN := hN)]
    have hrel :=
      cappedSpineTree_rel q
    change Finsupp.linearCombination ℤ
      (fun f => pathChain (liftPath
        (FreeGroup.toWord (SpanningTree.treeRel (cappedSpineTree q) f.2)) f.1)) c = 0
    rw [hrel]
    exact hc
  exact SpanningTree.treeChain_eq_zero (T := T) (N := N) (hN := hN)
    (SpanningTree.support_isTree_of_piE_eq_zero (T := T) (N := N) hp)
    (Comb.bdry1_bdry2 (X := cappedTreeCover q) c)

/-- The genuine capped presentation is Cockcroft. -/
theorem cappedSpinePresentation_isCockcroft :
    _root_.FiniteChains.IsCockcroft (cappedSpinePresentation q) := by
  apply (coverCycles_cockcroft_iff (cappedSpinePresentation q)).mp
  intro c hc
  exact cappedCoverCycle_total_augmentation_zero q c
    (cappedPresentationCycle_treeCycle q c hc)
end

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis.SurfaceSection
section
open Mirror Comb
variable {κ ι : Type u} {M : ℕ} [NeZero M]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  {G : Type v} [Group G] {Ω : Type w} [MulAction G Ω]
  (c : OrdCocycle (SCell vc ec hc) G) (rv : κ → Ω) (re : ι → Ω)
  (hb : ∀ p : Fin M,
    c.val (cV hc p) (cE hc p) • re (ec p) = rv (vc p) ∧
    c.val (cV hc (p + 1)) (cE hc p) • re (ec p) = rv (vc (p + 1)))

def radialValue (p : Fin M) : Ω :=
  c.val (cC hc) (cR hc p) • ((c.val (cW hc p) (cR hc p))⁻¹ • collarValue hc c rv p)

def centreValue : Ω := radialValue hc c rv (cyc M 0)

include hb in
/-- No new monodromy is introduced by the collar and the interior fan. All
flat boundary data extend for an arbitrary group action. -/
theorem exists_flat_section : ∃ s,
    c.IsFlatSection s ∧
    (∀ v, s (toS vc ec hc (.vtx v)) = rv v) ∧
    (∀ e, s (toS vc ec hc (.bed e)) = re e) := by
  let s := surfaceSection hc c rv re (centreValue hc c rv)
  have hvd p : c.val (cV hc p) (cD hc p) • s (cD hc p) = s (cV hc p) := smul_inv_smul _ _
  have hwd p : c.val (cW hc p) (cD hc p) • s (cD hc p) = s (cW hc p) := rfl
  have hvg p : c.val (cV hc p) (cG hc p) • s (cG hc p) = s (cV hc p) := smul_inv_smul _ _
  have hwf p : c.val (cW hc p) (cF hc p) • s (cF hc p) = s (cW hc p) := smul_inv_smul _ _
  have het1 p : c.val (cE hc p) (cT1 hc p) • s (cT1 hc p) = s (cE hc p) := smul_inv_smul _ _
  have hvt2 p : c.val (cV hc p) (cT2 hc p) • s (cT2 hc p) = s (cV hc p) := smul_inv_smul _ _
  have hvt1 p := c.flat_edge_trans s (cV_le_cE hc p) (cE_le_cT1 hc p) (hb p).1 (het1 p)
  have hv1t1 p := c.flat_edge_trans s (cV1_le_cE hc p) (cE_le_cT1 hc p) (hb p).2 (het1 p)
  have hd1t1 p := c.flat_edge_of_bottom s (cV_le_cD hc (p + 1)) (cD1_le_cT1 hc p) (hvd (p + 1)) (hv1t1 p)
  have hw1t1 p := c.flat_edge_trans s (cW_le_cD hc (p + 1)) (cD1_le_cT1 hc p) (hwd (p + 1)) (hd1t1 p)
  have hgt1 p := c.flat_edge_of_bottom s (cV_le_cG hc p) (cG_le_cT1 hc p) (hvg p) (hvt1 p)
  have hw1g p := c.flat_edge_of_top s (cW1_le_cG hc p) (cG_le_cT1 hc p) (hw1t1 p) (hgt1 p)
  have hdt2 p := c.flat_edge_of_bottom s (cV_le_cD hc p) (cD_le_cT2 hc p) (hvd p) (hvt2 p)
  have hwt2 p := c.flat_edge_trans s (cW_le_cD hc p) (cD_le_cT2 hc p) (hwd p) (hdt2 p)
  have hgt2 p := c.flat_edge_of_bottom s (cV_le_cG hc p) (cG_le_cT2 hc p) (hvg p) (hvt2 p)
  have hw1t2 p := c.flat_edge_trans s (cW1_le_cG hc p) (cG_le_cT2 hc p) (hw1g p) (hgt2 p)
  have hft2 p := c.flat_edge_of_bottom s (cW_le_cF hc p) (cF_le_cT2 hc p) (hwf p) (hwt2 p)
  have hw1f p := c.flat_edge_of_top s (cW1_le_cF hc p) (cF_le_cT2 hc p) (hw1t2 p) (hft2 p)
  have hstep p : radialValue hc c rv p = radialValue hc c rv (p + 1) := by
    have bridge {a b r t} (har : a ≤ r) (hbr : b ≤ r) (hrt : r ≤ t) :
        c.val a r * (c.val b r)⁻¹ = c.val a t * (c.val b t)⁻¹ := by
      rw [← c.comp har hrt, ← c.comp hbr hrt]; group
    have h1 : radialValue hc c rv p = (c.val (cC hc) (cI hc p) * (c.val (cF hc p) (cI hc p))⁻¹) • s (cF hc p) := by
      rw [radialValue, ← mul_smul, bridge (cC_le_cR hc p) (cW_le_cR hc p) (cR_le_cI hc p),
        show collarValue hc c rv p = s (cW hc p) from rfl, ← hwf p, ← c.comp (cW_le_cF hc p) (cF_le_cI hc p), mul_inv_rev]
      simp [mul_smul, inv_smul_smul]
    have h2 : radialValue hc c rv (p + 1) = (c.val (cC hc) (cI hc p) * (c.val (cF hc p) (cI hc p))⁻¹) • s (cF hc p) := by
      rw [radialValue, ← mul_smul, bridge (cC_le_cR hc (p + 1)) (cW_le_cR hc (p + 1)) (cR1_le_cI hc p),
        show collarValue hc c rv (p + 1) = s (cW hc (p + 1)) from rfl, ← hw1f p, ← c.comp (cW1_le_cF hc p) (cF_le_cI hc p), mul_inv_rev]
      simp [mul_smul, inv_smul_smul]
    exact h1.trans h2.symm
  have hrad p : radialValue hc c rv p = centreValue hc c rv := by
    have hn : ∀ n, radialValue hc c rv (cyc M n) = centreValue hc c rv := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [cyc_succ, ← hstep, ih]
    have hp : cyc M p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
    simpa [hp] using hn p.val
  have hcr p : c.val (cC hc) (cR hc p) • s (cR hc p) = s (cC hc) := smul_inv_smul _ _
  have hci p : c.val (cC hc) (cI hc p) • s (cI hc p) = s (cC hc) := smul_inv_smul _ _
  have hwr p : c.val (cW hc p) (cR hc p) • s (cR hc p) = s (cW hc p) := by
    change c.val _ _ • ((c.val _ _)⁻¹ • centreValue hc c rv) = collarValue hc c rv p
    rw [← hrad p, radialValue, inv_smul_smul, smul_inv_smul]
  have hri p := c.flat_edge_of_bottom s (cC_le_cR hc p) (cR_le_cI hc p) (hcr p) (hci p)
  have hr1i p := c.flat_edge_of_bottom s (cC_le_cR hc (p + 1)) (cR1_le_cI hc p) (hcr (p + 1)) (hci p)
  have hwi p := c.flat_edge_trans s (cW_le_cR hc p) (cR_le_cI hc p) (hwr p) (hri p)
  have hw1i p := c.flat_edge_trans s (cW_le_cR hc (p + 1)) (cR1_le_cI hc p) (hwr (p + 1)) (hr1i p)
  have hfi p := c.flat_edge_of_bottom s (cW_le_cF hc p) (cF_le_cI hc p) (hwf p) (hwi p)
  refine ⟨s, fun {a b} hab => ?_, fun _ => rfl, fun _ => rfl⟩
  rcases hab with rfl | h; · simp
  cases a <;> cases b <;> simp [plt] at h
  case vtx.bed v e => obtain ⟨p, rfl, rfl | rfl⟩ := h; exact (hb p).1; exact (hb p).2
  case vtx.dia v p => subst v; exact hvd p
  case vtx.gdi v p => subst v; exact hvg p
  case cvx.ced x p => rcases h with h | h <;> subst x; exact hwf p; exact hw1f p
  case cvx.dia x p => subst x; exact hwd p
  case cvx.gdi x p => subst x; exact hw1g p
  case cvx.rad x p => subst x; exact hwr p
  case ctr.rad p => exact hcr p
  case bed.tr1 e p => subst e; exact het1 p
  case ced.tr2 x p => subst x; exact hft2 p
  case ced.inn x p => subst x; exact hfi p
  case dia.tr1 x p => subst x; exact hd1t1 p
  case dia.tr2 x p => subst x; exact hdt2 p
  case gdi.tr1 x p => subst x; exact hgt1 p
  case gdi.tr2 x p => subst x; exact hgt2 p
  case rad.inn x p => rcases h with h | h <;> subst x; exact hri p; exact hr1i p
  case vtx.tr1 v p => rcases h with h | h <;> subst v; exact hvt1 p; exact hv1t1 p
  case vtx.tr2 v p => subst v; exact hvt2 p
  case cvx.tr1 x p => subst x; exact hw1t1 p
  case cvx.tr2 x p => rcases h with h | h <;> subst x; exact hwt2 p; exact hw1t2 p
  case cvx.inn x p => rcases h with h | h <;> subst x; exact hwi p; exact hw1i p
  case ctr.inn p => exact hci p
end
end FiniteChains.Davis.SurfaceSection

namespace FiniteChains.Davis
open Mirror Comb
variable {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  {G : Type v} [Group G] {Ω : Type w} [MulAction G Ω]
  (c : OrdCocycle (NeSpx (cmpRel (SCell vc ec hc))) G)
  (rv : κ → Ω) (re : ι → Ω)

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
section
open Mirror Comb
variable (q : ℕ) [NeZero q] {G : Type v} [Group G]
  {Ω : Type w} [MulAction G Ω]
  (d : OrdCocycle (SCell (gvc q) (gec q) (gc q)) G) (x₀ : Ω)
def boundaryVertexSection : KVtx q → Ω
  | none => x₀
  | some x => d.val (.vtx (some x)) (.bed (x.1, x.2, false)) •
      ((d.val (.vtx none) (.bed (x.1, x.2, false)))⁻¹ • x₀)

def boundaryEdgeSection (e : IEdg q) : Ω := (d.val (.vtx none) (.bed e))⁻¹ • x₀

theorem boundarySection_none e :
    d.val (.vtx none) (.bed e) • boundaryEdgeSection q d x₀ e =
      boundaryVertexSection q d x₀ none :=
  smul_inv_smul _ _

theorem boundarySection_midpoint
    (hm : ∀ x, boundaryMarkValue q d x • x₀ = x₀) e :
    d.val (.vtx (some (e.1, e.2.1))) (.bed e) • boundaryEdgeSection q d x₀ e =
      boundaryVertexSection q d x₀ (some (e.1, e.2.1)) := by
  obtain ⟨h, b, t⟩ := e
  cases t with
  | false => rfl
  | true =>
    have he := congrArg (fun z => d.val (.vtx (some (h, b))) (.bed (h, b, false)) •
      ((d.val (.vtx none) (.bed (h, b, false)))⁻¹ • z)) (hm (h, b))
    simpa [boundaryMarkValue, boundaryVertexSection, boundaryEdgeSection,
      mul_smul, inv_smul_smul, smul_inv_smul] using he

theorem boundarySection_incident
    (hm : ∀ x, boundaryMarkValue q d x • x₀ = x₀)
    v e (hv : v = none ∨ v = some (e.1, e.2.1)) :
    d.val (.vtx v) (.bed e) • boundaryEdgeSection q d x₀ e = boundaryVertexSection q d x₀ v := by
  rcases hv with rfl | rfl
  · simp [boundarySection_none]
  · simp_all [boundarySection_midpoint]

theorem boundarySection_compatible
    (hm : ∀ x, boundaryMarkValue q d x • x₀ = x₀) p :
    d.val (cV (gc q) p) (cE (gc q) p) • boundaryEdgeSection q d x₀ (gec q p) =
      boundaryVertexSection q d x₀ (gvc q p) ∧
    d.val (cV (gc q) (p + 1)) (cE (gc q) p) • boundaryEdgeSection q d x₀ (gec q p) =
      boundaryVertexSection q d x₀ (gvc q (p + 1)) :=
  ⟨boundarySection_incident q d x₀ hm _ _ (gvc_endpoint q p),
    boundarySection_incident q d x₀ hm _ _ (gvc_succ_endpoint q p)⟩

variable (c : OrdCocycle (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q)))) G)

/-- A point fixed by the actual marked loops extends to a flat section on the
actual subdivided surface. This is a statement for every group action. -/
theorem genus_exists_flat_section
    (hm : ∀ x : Fin q × Bool, c.readPath (gSig q (x.1.val, x.2)) • x₀ = x₀) :
    ∃ s : NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) → Ω,
      c.IsFlatSection s ∧ s (gBase q) = x₀ := by
  let d := barycentricCocycle c
  have hd : ∀ x : Fin q × Bool, boundaryMarkValue q d x • x₀ = x₀ := by
    intro x
    rw [← read_gSig_boundaryMarkValue q c x]
    exact hm x
  obtain ⟨s, hs, hv, _⟩ := SurfaceSection.exists_flat_section (gc q) d
    (boundaryVertexSection q d x₀) (boundaryEdgeSection q d x₀)
    (boundarySection_compatible q d x₀ hd)
  refine ⟨barycentricSection c s, barycentricSection_flat c s hs, ?_⟩
  rw [gBase, barycentricSection_spx1]
  change s (toS (gvc q) (gec q) (gc q) (.vtx (gvc q (cyc (8 * q) 0)))) = x₀
  rw [gvc_even q (k := 0) rfl]
  exact hv none
end

section
open Mirror Comb
variable (q : ℕ) [NeZero q] {G : Type v} [Group G]
  (c d : OrdCocycle (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q)))) G)
theorem genus_cocycle_gauge_of_marked
    (hm : ∀ x : Fin q × Bool,
      c.readPath (gSig q (x.1.val, x.2)) = d.readPath (gSig q (x.1.val, x.2))) :
    ∃ k : NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) → G,
      k (gBase q) = 1 ∧ ∀ {a b}, a ≤ b → c.val a b * k b = k a * d.val a b := by
  have hf : ∀ x : Fin q × Bool, (OrdCocycle.product c d).readPath (gSig q (x.1.val, x.2)) •
      (OrdCocycle.comparisonOne : OrdCocycle.ComparisonPoint G) = OrdCocycle.comparisonOne := by
    intro x
    rw [OrdCocycle.product_readPath, OrdCocycle.comparisonOne_fixed_iff]
    exact hm x
  obtain ⟨s, hs, hb⟩ := genus_exists_flat_section q
    (OrdCocycle.comparisonOne : OrdCocycle.ComparisonPoint G) (OrdCocycle.product c d) hf
  refine ⟨fun a => (s a).val, congrArg OrdCocycle.ComparisonPoint.val hb, ?_⟩
  intro a b hab
  have h := congrArg OrdCocycle.ComparisonPoint.val (hs hab)
  exact (mul_inv_eq_iff_eq_mul).mp h
end

end FiniteChains.Davis.Genus

/-! Explicit nonabelian cocycle gluing on the actual quotient Q.

The transition function comes from the marked surface theorem, not an assumed
presentation of its fundamental group. This is the geometric construction
needed for the reverse substituted-group comparison.
-/


namespace FiniteChains.Comb.OrdCocycle
variable {P Q : Type u} [Preorder P] [Preorder Q]
  {G : Type v} [Group G] {H : Type w} [Group H]

theorem eq_of_val_eq {c d : OrdCocycle P G} (h : ∀ a b, c.val a b = d.val a b) :
    c = d := by
  cases c with
  | mk cv cc =>
    cases d with
    | mk dv dc => aesop

theorem comap_readPath (c : OrdCocycle Q G) (f : P → Q) hf
    p :
    (c.comap f hf).readPath p = c.readPath (mapPath (orderCxMap f hf) p) := by
  induction p with
  | nil => rfl
  | cons e p ih => aesop

def postcompose (c : OrdCocycle P G) (φ : G →* H) : OrdCocycle P H where
  val a b := φ (c.val a b)
  comp hab hbc := by rw [← map_mul, c.comp hab hbc]

theorem postcompose_readPath (c : OrdCocycle P G) (φ : G →* H)
    p :
    (c.postcompose φ).readPath p = φ (c.readPath p) := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [readPath_cons, readPath_cons, map_mul, ih]
    congr 1
    obtain ⟨e, b⟩ := e
    cases b <;> simp [readGerm, postcompose]

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Davis
open RACG Comb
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
  · rfl
  · tauto

theorem positiveOldSimplex_posQCube (s : NeSpx A) :
    positiveOldSimplex (posQCube s) rfl = s := by
  ext
  rfl

theorem positiveOld_upward {d e : QOld A} (hde : d ≤ e) (hd : d.1.sgn = 0) :
    e.1.sgn = 0 := by
  funext z
  by_cases hz : z ∈ e.1.spx
  · exact e.1.sgn_eq_zero z hz
  · rw [← hde.2 z hz]
    exact congrFun hd z

theorem new_le_positiveOld {x} {d}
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

theorem quotientCocycleValue_mixed x e he :
    quotientCocycleValue (att := att) old base k (.inr x) (.inl e) =
      base.val x (att (positiveOldSimplex e he)) * (k (positiveOldSimplex e he))⁻¹ := by simp_all [quotientCocycleValue]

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
      | inr z => exact False.elim hbc
    | inr y => exact False.elim hab
  | inr x =>
    cases b with
    | inl e =>
      cases c with
      | inr z => exact False.elim hbc
      | inl f =>
        have he := hab.1
        have hf := positiveOld_upward hbc he
        have hef : positiveOldSimplex e he ≤ positiveOldSimplex f hf := hbc.1
        have hx := new_le_positiveOld hab
        have hg := hk hef
        rw [posQCube_positiveOldSimplex, posQCube_positiveOldSimplex] at hg
        have ht : (k (positiveOldSimplex e he))⁻¹ * old.val e f =
            base.val (att (positiveOldSimplex e he)) (att (positiveOldSimplex f hf)) *
              (k (positiveOldSimplex f hf))⁻¹ := by
          calc
            _ = (k (positiveOldSimplex e he))⁻¹ *
                (old.val e f * k (positiveOldSimplex f hf)) *
                  (k (positiveOldSimplex f hf))⁻¹ := by group
            _ = _ := by rw [hg]; group
        rw [quotientCocycleValue_mixed old base k x e he,
          quotientCocycleValue_mixed old base k x f hf]
        change (base.val x (att (positiveOldSimplex e he)) *
            (k (positiveOldSimplex e he))⁻¹) * old.val e f = _
        rw [mul_assoc, ht, ← mul_assoc, base.comp hx (att.monotone hef)]
    | inr y =>
      cases c with
      | inr z => exact base.comp hab hbc
      | inl f =>
        have hf : f.1.sgn = 0 := hbc.1
        have hy : y ≤ att (positiveOldSimplex f hf) := new_le_positiveOld hbc
        rw [quotientCocycleValue_mixed old base k y f hf,
          quotientCocycleValue_mixed old base k x f hf]
        change base.val x y * (base.val y (att (positiveOldSimplex f hf)) * _) = _
        rw [← mul_assoc, base.comp hab hy]

def gluedQuotientCocycle : OrdCocycle (Qpos A X att) G where
  val := quotientCocycleValue old base k
  comp := quotientCocycleValue_comp old base k hk

theorem gluedQuotientCocycle_old d e :
    (gluedQuotientCocycle old base k hk).val
      (qOldIncl (att := att) d) (qOldIncl e) = old.val d e := rfl

theorem gluedQuotientCocycle_base x y :
    (gluedQuotientCocycle old base k hk).val
      (qNew (att := att) x) (qNew y) = base.val x y := rfl

theorem gluedQuotientCocycle_cylinder s :
    (gluedQuotientCocycle old base k hk).val
      (qNew (att := att) (att s)) (qOldIncl (posQCube s)) = (k s)⁻¹ := by
  change quotientCocycleValue old base k (.inr (att s)) (.inl (posQCube s)) = _
  rw [quotientCocycleValue_mixed old base k (att s) (posQCube s) rfl,
    positiveOldSimplex_posQCube, base.val_refl, one_mul]

def quotientOldBasedInclusion s :
    Pi1 (orderCx (QOld A)) (posQCube s) →*
      Pi1 (orderCx (Qpos A X att)) (qNew (att := att) (att s)) :=
  (pi1Conj (isPath_ordPos (qNew_att_le_qOldIncl (att := att) s))).comp
    (pi1Map (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone) (posQCube s))

/-- The normalized cylinder edge makes the reverse reading on the based old
inclusion equal to the original old reading, without a conjugation factor. -/
theorem monodromy_quotientOldBasedInclusion s
    (c : OrdCocycle (Qpos A X att) G) (χ : Pi1 (orderCx (QOld A)) (posQCube s) →* G)
    (hcyl : c.val (qNew (att s)) (qOldIncl (posQCube s)) = 1)
    (hread : ∀ p,
      c.readPath (mapPath (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone) p.1) =
        χ (Pi1.mk p)) :
    (c.monodromy (qNew (att s))).comp (quotientOldBasedInclusion (att := att) s) = χ := by
  apply MonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro p
  change c.readPath
    (([ordPos (qNew_att_le_qOldIncl (att := att) s)] ++
      mapPath (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone) p.1) ++
      revPath [ordPos (qNew_att_le_qOldIncl (att := att) s)]) = _
  simp [OrdCocycle.readPath_append, OrdCocycle.readPath_cons, OrdCocycle.readPath_nil, OrdCocycle.readGerm_ordPos, hcyl, one_mul, mul_one, inv_one]
  exact hread p

theorem monodromy_quotientBaseInclusion (x : X)
    (c : OrdCocycle (Qpos A X att) G) (d : OrdCocycle X G)
    (hd : ∀ a b, c.val (qNew a) (qNew b) = d.val a b) :
    (c.monodromy (qNew (A := A) (att := att) x)).comp
      (pi1Map (orderCxMap (qNew (A := A) (att := att)) qNew_monotone) x) =
        d.monodromy x := by
  have he : c.comap (qNew (A := A) (att := att)) qNew_monotone = d :=
    OrdCocycle.eq_of_val_eq hd
  apply MonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro p
  change c.readPath (mapPath (orderCxMap (qNew (A := A) (att := att)) qNew_monotone) p.1) = _
  rw [← OrdCocycle.comap_readPath, he]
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
  have hm' : ∀ x : Fin q × Bool,
      (old.comap posQCube posQCube_monotone).readPath (gSig q (x.1.val, x.2)) =
      (base.comap att att.monotone).readPath (gSig q (x.1.val, x.2)) := by
    intro x
    simpa only [OrdCocycle.comap_readPath, surfCx] using hm x
  obtain ⟨k, hb, hk⟩ := genus_cocycle_gauge_of_marked q
    (old.comap posQCube posQCube_monotone) (base.comap att att.monotone) hm'
  refine ⟨gluedQuotientCocycle old base k hk, ?_, ?_, ?_⟩
  · exact gluedQuotientCocycle_old old base k hk
  · exact gluedQuotientCocycle_base old base k hk
  · rw [gluedQuotientCocycle_cylinder, hb, inv_one]

end FiniteChains.Davis.Genus

namespace FiniteChains.NamedPresentation
section
variable {α J I : Type} (ρ : J → FreeGroup α) (w : I → FreeGroup α)
def rel : J ⊕ I → FreeGroup (α ⊕ I)
  | .inl j => FreeGroup.map Sum.inl (ρ j)
  | .inr i => FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹

theorem name_eq_word i :
    (QuotientGroup.mk (FreeGroup.of (Sum.inr i)) : PresGroup (rel ρ w)) =
      QuotientGroup.mk (FreeGroup.map Sum.inl (w i)) := by
  have h : (QuotientGroup.mk
      (FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹) : PresGroup (rel ρ w)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inr i, rfl⟩)
  change (QuotientGroup.mk' (relSub (rel ρ w)))
    (FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹) = 1 at h
  rw [map_mul, map_inv] at h
  exact (mul_inv_eq_one.mp h)

def inclusion : PresGroup ρ →* PresGroup (rel ρ w) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (relSub (rel ρ w))).comp (FreeGroup.map Sum.inl)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩))

theorem folded_relator_eq_one j :
    (QuotientGroup.mk (SurfaceWordExpansion.foldNames w (rel ρ w j)) : PresGroup ρ) = 1 := by
  cases j with
  | inl j =>
    erw [SurfaceWordExpansion.foldNames_map_inl]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩)
  | inr i =>
    erw [map_mul, map_inv, SurfaceWordExpansion.foldNames_map_inl]
    simp [SurfaceWordExpansion.foldNames]

def elimination : PresGroup (rel ρ w) →* PresGroup ρ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (relSub ρ)).comp (SurfaceWordExpansion.foldNames w)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact folded_relator_eq_one ρ w j)

theorem elimination_inclusion g :
    elimination ρ w (inclusion ρ w g) = g := by
  induction g using QuotientGroup.induction_on with
  | H v =>
    change (QuotientGroup.mk (SurfaceWordExpansion.foldNames w (FreeGroup.map Sum.inl v)) :
      PresGroup ρ) = _
    rw [SurfaceWordExpansion.foldNames_map_inl]

theorem inclusion_elimination g :
    inclusion ρ w (elimination ρ w g) = g := by
  have h : ((QuotientGroup.mk' (relSub (rel ρ w))).comp
      (FreeGroup.map (Sum.inl (β := I)))).comp (SurfaceWordExpansion.foldNames w) =
        QuotientGroup.mk' (relSub (rel ρ w)) := by
    apply FreeGroup.ext_hom
    rintro (a | i)
    · simp [SurfaceWordExpansion.foldNames]
    · simp [SurfaceWordExpansion.foldNames, name_eq_word]
  induction g using QuotientGroup.induction_on with
  | H v => exact DFunLike.congr_fun h v

def groupEquiv : PresGroup ρ ≃* PresGroup (rel ρ w) where
  toFun := inclusion ρ w
  invFun := elimination ρ w
  left_inv := elimination_inclusion ρ w
  right_inv := inclusion_elimination ρ w
  map_mul' := map_mul _
end

section
variable {α J I : Type} [DecidableEq α] [DecidableEq I]
  (ρ : J → FreeGroup α) (w : I → FreeGroup α)
def wordCoefficientMap :
    FreeGroupRing α →+* MonoidAlgebra ℤ (PresGroup (rel ρ w)) :=
  (quotRingHom ℤ (relSub (rel ρ w))).comp (freeRingMap Sum.inl)

theorem matrix_internal_relator a j :
    foxMatrixPres (rel ρ w) (Sum.inl a) (Sum.inl j) =
      wordCoefficientMap ρ w (fox a (ρ j)) := by
  change quotRingHom ℤ _ (fox (Sum.inl a) (FreeGroup.map Sum.inl (ρ j))) = _
  rw [fox_map Sum.inl Sum.inl_injective]
  rfl

theorem matrix_marked_relator i j :
    foxMatrixPres (rel ρ w) (Sum.inr i) (Sum.inl j) = 0 := by
  change quotRingHom ℤ _ (fox (Sum.inr i) (FreeGroup.map Sum.inl (ρ j))) = 0
  rw [fox_map_of_not_mem_range Sum.inl (fun _ => Sum.inr_ne_inl), map_zero]

theorem matrix_internal_name a i :
    foxMatrixPres (rel ρ w) (Sum.inl a) (Sum.inr i) =
      -wordCoefficientMap ρ w (fox a (w i)) := by
  have hf : fox (Sum.inl a) (rel ρ w (Sum.inr i)) =
      -(grp (rel ρ w (Sum.inr i)) * freeRingMap Sum.inl (fox a (w i))) := by
    change fox (Sum.inl a) (FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹) = _
    rw [fox_mul, fox_of, if_neg Sum.inl_ne_inr, zero_add, fox_inv,
      fox_map Sum.inl Sum.inl_injective, mul_neg, ← mul_assoc, ← grp_mul]
    rfl
  have hg : quotRingHom ℤ (relSub (rel ρ w)) (grp (rel ρ w (Sum.inr i))) = 1 := by
    have he : (QuotientGroup.mk (rel ρ w (Sum.inr i)) : PresGroup (rel ρ w)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inr i, rfl⟩)
    change quotRingHom ℤ _ (MonoidAlgebra.single _ 1) = _
    rw [quotRingHom_single, he]
    rfl
  rw [foxMatrixPres, hf, map_neg, map_mul, hg, one_mul]
  rfl

theorem matrix_marked_name i k :
    foxMatrixPres (rel ρ w) (Sum.inr i) (Sum.inr k) = if i = k then 1 else 0 := by
  have hz : fox (Sum.inr i) (FreeGroup.map Sum.inl (w k)) = 0 :=
    fox_map_of_not_mem_range Sum.inl (fun _ => Sum.inr_ne_inl) _
  by_cases h : i = k <;> simp_all [foxMatrixPres, rel, fox_mul, fox_inv]
end

section
variable {α J I G : Type} [DecidableEq α] [DecidableEq I] [Fintype J] [Fintype I]
  [Group G] (ρ : J → FreeGroup α) (w : I → FreeGroup α)
  (φ : PresGroup (rel ρ w) →* G)
def receivedWordCoefficientMap : FreeGroupRing α →+* MonoidAlgebra ℤ G :=
  (MonoidAlgebra.mapDomainRingHom ℤ φ).comp (wordCoefficientMap ρ w)

def receivedFoxBoundary (β : J ⊕ I → MonoidAlgebra ℤ G)
    (g : α ⊕ I) : MonoidAlgebra ℤ G :=
  ∑ m, β m * MonoidAlgebra.mapDomainRingHom ℤ φ (foxMatrixPres (rel ρ w) g m)

/-- Vanishing at the internal generators is an equality between the old
two-boundary and the chain of the marked word paths, not an absolute cycle. -/
theorem receivedFoxBoundary_internal (β : J ⊕ I → MonoidAlgebra ℤ G) a :
    receivedFoxBoundary ρ w φ β (Sum.inl a) =
      (∑ j, β (Sum.inl j) * receivedWordCoefficientMap ρ w φ (fox a (ρ j))) -
      ∑ i, β (Sum.inr i) * receivedWordCoefficientMap ρ w φ (fox a (w i)) := by
  rw [receivedFoxBoundary, Fintype.sum_sum_type]
  simp [matrix_internal_relator, matrix_internal_name, map_neg, mul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

theorem receivedFoxBoundary_internal_zero_iff (β : J ⊕ I → MonoidAlgebra ℤ G) :
    (∀ a, receivedFoxBoundary ρ w φ β (Sum.inl a) = 0) ↔
      ∀ a, (∑ j, β (Sum.inl j) * receivedWordCoefficientMap ρ w φ (fox a (ρ j))) =
        ∑ i, β (Sum.inr i) * receivedWordCoefficientMap ρ w φ (fox a (w i)) := by
  simp [receivedFoxBoundary_internal, sub_eq_zero]
end

end FiniteChains.NamedPresentation

namespace FiniteChains.Davis.Genus
section
open Mirror Comb
variable (q : ℕ) [NeZero q]
abbrev NamedSpineGen := SpinePresentationGen q ⊕ (Fin q × Bool)
abbrev NamedSpineRel := SpinePresentationRel q ⊕ (Fin q × Bool)

instance : Finite (NamedSpineRel q) := inferInstance

def namedSpinePresentation : NamedSpineRel q → FreeGroup (NamedSpineGen q) :=
  NamedPresentation.rel (spinePresentation q) (spinePresentationMarkedWord q)

def namedSpineGroupEquiv :
    PresGroup (spinePresentation q) ≃* PresGroup (namedSpinePresentation q) :=
  NamedPresentation.groupEquiv (spinePresentation q) (spinePresentationMarkedWord q)

/-- Each distinguished generator represents its actual geometric marking word. -/
theorem namedSpine_generator x :
    (QuotientGroup.mk (FreeGroup.of (Sum.inr x)) : PresGroup (namedSpinePresentation q)) =
      namedSpineGroupEquiv q
        (QuotientGroup.mk (spinePresentationMarkedWord q x)) :=
  NamedPresentation.name_eq_word (spinePresentation q) (spinePresentationMarkedWord q) x

/-- The formal surface word fills in the genuine finite marked block presentation. -/
theorem namedSpine_surface_filling :
    commWord (fun x =>
      (QuotientGroup.mk (FreeGroup.of (Sum.inr x)) : PresGroup (namedSpinePresentation q)))
      (finitePairs q) = 1 := by
  rw [commWord_congr (namedSpine_generator q)]
  change commWord (fun x => (namedSpineGroupEquiv q).toMonoidHom
    (QuotientGroup.mk (spinePresentationMarkedWord q x))) (finitePairs q) = 1
  rw [← map_commWord]
  exact (congrArg (namedSpineGroupEquiv q).toMonoidHom
    (spinePresentationMarkedWord_hfilling q)).trans (map_one _)

def namedSpinePi1Equiv :
    Pi1 (markedSpineCx q) (markedSpineTree q).root ≃* PresGroup (namedSpinePresentation q) :=
  (spinePresentationPi1Equiv q).trans (namedSpineGroupEquiv q)
end

end FiniteChains.Davis.Genus

/-! The genuine finite marked presentation compared with the previously verified block. -/
namespace FiniteChains.Comb
variable {X : Complex2} {a b : X.V}

 def pi1BaseEqEquiv (h : a = b) : Pi1 X a ≃* Pi1 X b := by
  subst b
  exact MulEquiv.refl _

 theorem pi1BaseEqEquiv_mk (h : a = b) (p : Loop X a) (q : Loop X b)
    (hpq : p.1 = q.1) : pi1BaseEqEquiv h (Pi1.mk p) = Pi1.mk q := by
  subst b
  have he := Subtype.ext hpq
  subst q
  rfl
end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb
variable (q : ℕ) [NeZero q]

def namedSpineToOldEquiv :
    PresGroup (namedSpinePresentation q) ≃*
      Pi1 (orderCx (QOld (cmpRel (GenusVertex q))))
        ((genusSpineToOld q).onV (spineBase q)) :=
  (namedSpinePi1Equiv q).symm.trans
    ((pi1BaseEqEquiv (markedSpineTree_root q)).trans
      ((markedSpinePi1Equiv q).trans (genusSpineToOldPi1Equiv q)))

def treeMarkedSpineLoop (x : Fin q × Bool) :
    Loop (markedSpineCx q) (markedSpineTree q).root :=
  ⟨(markedSpineLoop q x).1, by rw [markedSpineTree_root]; exact (markedSpineLoop q x).2⟩

theorem namedSpinePi1Equiv_marked x :
    namedSpinePi1Equiv q (Pi1.mk (treeMarkedSpineLoop q x)) =
      (QuotientGroup.mk (FreeGroup.of (Sum.inr x)) : PresGroup (namedSpinePresentation q)) := by
  exact (namedSpine_generator q x).symm

/-- The distinguished names correspond exactly to the verified old block marking. -/
theorem namedSpineToOld_marked x :
    namedSpineToOldEquiv q (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      pi1Map (genusSpineToOld q) (spineBase q) (Pi1.mk (spineMarkedLoop q x)) := by
  rw [← namedSpinePi1Equiv_marked q x]
  change (genusSpineToOldPi1Equiv q)
    ((markedSpinePi1Equiv q)
      (pi1BaseEqEquiv (markedSpineTree_root q)
        ((namedSpinePi1Equiv q).symm
          ((namedSpinePi1Equiv q) (Pi1.mk (treeMarkedSpineLoop q x)))))) = _
  rw [MulEquiv.symm_apply_apply,
    pi1BaseEqEquiv_mk (markedSpineTree_root q) (treeMarkedSpineLoop q x)
      (markedSpineLoop q x) rfl]
  change pi1Map (genusSpineToOld q) (spineBase q)
    (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)
      (Pi1.mk (markedSpineLoop q x))) = _
  rw [markedSpineLoop_inclusion_class]

end FiniteChains.Davis.Genus

/-! The full pulled-back spine in the universal old cover has actual named
tree-cover coordinates before substitution. Pending final Lean verification.
-/



namespace FiniteChains.Comb
variable {K Y Z : Complex2.{u}}

theorem universal_pi1Map_comp (f : Hom K Y) (g : Hom Y Z) (a : K.V)
    (z : Pi1 K a) :
    pi1Map (g.comp f) a z = pi1Map g (f.onV a) (pi1Map f a z) := by
  refine Quotient.inductionOn z ?_
  intro p
  apply congrArg Pi1.mk
  apply Subtype.ext
  simp [mapPath, Hom.comp, List.map_map, Function.comp_def]

theorem universal_chain2_comp (f : Hom K Y) (g : Hom Y Z) (c : K.F →₀ ℤ) :
    chain2 (g.comp f) c = chain2 g (chain2 f c) := by
  change Finsupp.mapDomain (g.onF ∘ f.onF) c =
    Finsupp.mapDomain g.onF (Finsupp.mapDomain f.onF c)
  rw [Finsupp.mapDomain_comp]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb
variable (q : ℕ) [NeZero q]

def universalSpineToOld :
    Hom (markedSpineCx q) (orderCx (QOld (cmpRel (GenusVertex q)))) :=
  (genusSpineToOld q).comp (componentIncl (genusSpineCx q) (spineBase q))

abbrev universalSpineOldBase :=
  (universalSpineToOld q).onV (markedSpineTree q).root

theorem universalSpineToOld_pi1_bijective :
    Function.Bijective (pi1Map (universalSpineToOld q) (markedSpineTree q).root) := by
  rw [markedSpineTree_root]
  have he : pi1Map (universalSpineToOld q) (markedSpineBase q) =
      (genusSpineToOldPi1Equiv q).toMonoidHom.comp (markedSpinePi1Equiv q).toMonoidHom := by
    apply MonoidHom.ext
    intro z
    exact universal_pi1Map_comp (componentIncl (genusSpineCx q) (spineBase q))
      (genusSpineToOld q) (markedSpineBase q) z
  rw [he]
  exact (genusSpineToOldPi1Equiv q).bijective.comp (markedSpinePi1Equiv q).bijective

/-- The receiver is the actual geometric fundamental-group equivalence,
with named generators folded back to the tree presentation. -/
def universalSpineOldReceiver :
    PresGroup (namedSpinePresentation q) →*
      Pi1 (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q) :=
  (ReceivedTree.canonicalReceiver (markedSpineTree q) (universalSpineToOld q)).comp
    (namedSpineGroupEquiv q).symm.toMonoidHom

theorem universalSpineOldReceiver_bijective :
    Function.Bijective (universalSpineOldReceiver q) :=
  (universalSpineToOld_pi1_bijective q).comp
    ((spinePresentationPi1Equiv q).symm.bijective.comp (namedSpineGroupEquiv q).symm.bijective)

def universalSpineWordReceiver :
    PresGroup (spinePresentation q) →* PresGroup (namedSpinePresentation q) :=
  (namedSpineGroupEquiv q).toMonoidHom

theorem universalSpineOldReceiver_compatible :
    (universalSpineOldReceiver q).comp (universalSpineWordReceiver q) =
      (pi1Map (universalSpineToOld q) (markedSpineTree q).root).comp
        (SpanningTree.presToPi1 (markedSpineTree q)) := by aesop

abbrev universalNamedSpineCover :=
  ReceivedTree.cover (markedSpineTree q) (universalSpineWordReceiver q)

def universalNamedSpineComparison :
    Hom (universalNamedSpineCover q)
      (uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q)) :=
  ReceivedTree.comparison (markedSpineTree q) (universalSpineToOld q)
    (universalSpineWordReceiver q) (universalSpineOldReceiver q)
    (universalSpineOldReceiver_compatible q)

abbrev universalOldOrder :=
  UOrder (QOld (cmpRel (GenusVertex q))) (universalSpineOldBase q)

theorem universalOldEnd_isPosetCover :
    IsPosetCover (uOrderEnd (P := QOld (cmpRel (GenusVertex q)))
      (a := universalSpineOldBase q)) := by
  letI : Nonempty (GenusVertex q) := ⟨cV (gc q) (cyc (8 * q) 0)⟩
  exact uOrderEnd_isPosetCover isConnected_orderCx_qOld

def universalReceivedOrderMap :
    Hom (universalNamedSpineCover q) (orderCx (universalOldOrder q)) :=
  uOrderHomInv.comp (universalNamedSpineComparison q)

def universalReceivedStrictSpine :
    Hom (universalNamedSpineCover q) (strictOrderCx (GenusSpineCell q)) :=
  (componentIncl (genusSpineCx q) (spineBase q)).comp
    (ReceivedTree.projection (markedSpineTree q) (universalSpineWordReceiver q))


abbrev universalSpinePullback :=
  PosetCoverPullback (uOrderEnd (P := QOld (cmpRel (GenusVertex q)))
    (a := universalSpineOldBase q)) (genusSpineCellToOld q)

def universalReceivedToPullback :
    Hom (universalNamedSpineCover q) (strictOrderCx (universalSpinePullback q)) :=
  strictOrderPullbackHom uOrderEnd (universalOldEnd_isPosetCover q)
    (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)
    (universalReceivedOrderMap q) (universalReceivedStrictSpine q)
    ((by
       apply Hom.ext'
       · funext a
         change uOrderEnd (uOrderHomInv.onV
           (ReceivedTree.receiverVertex (markedSpineTree q) (universalSpineToOld q)
             (universalSpineOldReceiver q) a.1 a.2)) = _
         rw [uOrderHomInv_vertex]
         exact ReceivedTree.receiverVertex_end _ _ _ _ _
       · funext e
         exact uOrderHomInv_edge_projection
           (ReceivedTree.receiverEdge (markedSpineTree q) (universalSpineToOld q)
             (universalSpineOldReceiver q) e.1 e.2)
       · funext t
         exact uOrderHomInv_face_projection
           (ReceivedTree.receiverFace (markedSpineTree q) (universalSpineToOld q)
             (universalSpineOldReceiver q) t.1 t.2)))

theorem universalPullbackFace_ext
    t s
    (hp : (strictPullbackOriginal uOrderEnd (genusSpineCellToOld q)).onF t =
      (strictPullbackOriginal uOrderEnd (genusSpineCellToOld q)).onF s)
    (hs : (strictPullbackProjection uOrderEnd (universalOldEnd_isPosetCover q)
        (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).onF t =
      (strictPullbackProjection uOrderEnd (universalOldEnd_isPosetCover q)
        (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).onF s) : t = s := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun t => t.1.1) hp) (congrArg (fun t => t.1.1) hs)
  · apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (congrArg (fun t => t.1.2.1) hp) (congrArg (fun t => t.1.2.1) hs)
    · apply Subtype.ext
      exact Prod.ext (congrArg (fun t => t.1.2.2) hp) (congrArg (fun t => t.1.2.2) hs)

/-- Every actual pulled-back spine face has named tree-cover coordinates.
The two ingredients are full-spine connectivity and the pre-substitution
geometric receiver equivalence. -/
theorem universalReceivedToPullback_onF_surjective :
    Function.Surjective (universalReceivedToPullback q).onF := by
  intro t
  let original := strictPullbackOriginal
    (uOrderEnd (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q))
    (genusSpineCellToOld q)
  let projection := strictPullbackProjection
    (uOrderEnd (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q))
    (universalOldEnd_isPosetCover q) (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)
  obtain ⟨s, hs⟩ := markedSpine_component_onF_surjective q (projection.onF t)
  have ht : (uOrderFace (original.onF t)).1.2 =
      (universalSpineToOld q).onF s := by
    have hpair : (uOrderFace (original.onF t)).1.2 =
        (genusSpineToOld q).onF (projection.onF t) := by
      apply Subtype.ext
      exact Prod.ext t.1.1.2 (Prod.ext t.1.2.1.2 t.1.2.2.2)
    exact hpair.trans (congrArg (genusSpineToOld q).onF hs).symm
  obtain ⟨g, hg⟩ := ReceivedTree.receiverFace_fiber_surjective
    (markedSpineTree q) (universalSpineToOld q) (universalSpineOldReceiver q)
    (universalSpineOldReceiver_bijective q).2 s (uOrderFace (original.onF t)) ht
  refine ⟨(g, s), universalPullbackFace_ext q _ t ?_ ?_⟩
  · change (universalReceivedOrderMap q).onF (g, s) = original.onF t
    apply uOrderFace_injective
    exact (homInv_onF_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ _).trans hg
  · exact hs

def universalSpinePullbackOldOrderIso :
    universalSpinePullback q ≃o OldCoveredSpine q
      (uOrderEnd (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q)) where
  toFun x := ⟨⟨(x.1.1, x.1.2.1), x.2⟩, x.1.2.2⟩
  invFun x := ⟨(x.1.1.1, ⟨x.1.1.2, x.2⟩), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def universalReceivedToCoveredSpine :
    Hom (universalNamedSpineCover q)
      (strictOrderCx (OldCoveredSpine q
        (uOrderEnd (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q)))) :=
  (strictOrderCxMap (universalSpinePullbackOldOrderIso q)
    (universalSpinePullbackOldOrderIso q).strictMono).comp (universalReceivedToPullback q)

theorem universalReceivedToCoveredSpine_onF_surjective :
    Function.Surjective (universalReceivedToCoveredSpine q).onF := by
  intro t
  obtain ⟨c, hc⟩ := universalReceivedToPullback_onF_surjective q
    ((strictOrderCxMap (universalSpinePullbackOldOrderIso q).symm
      (universalSpinePullbackOldOrderIso q).symm.strictMono).onF t)
  refine ⟨c, ?_⟩
  change (strictOrderCxMap (universalSpinePullbackOldOrderIso q)
    (universalSpinePullbackOldOrderIso q).strictMono).onF
      ((universalReceivedToPullback q).onF c) = t
  rw [hc]
  apply Subtype.ext
  simp [strictOrderCxMap, OrderIso.apply_symm_apply]

/-- This is the concrete pre-substitution chain lift needed for the normalized
marked reference filling. It applies to every finite chain on the full geometric spine. -/
theorem universalReceivedToCoveredSpine_chain2_surjective :
    Function.Surjective (chain2 (universalReceivedToCoveredSpine q)) :=
  Finsupp.mapDomain_surjective (universalReceivedToCoveredSpine_onF_surjective q)

/-- Keeping the underlying spine edge and its actual initial lift retains
both coordinates of a received edge. -/
def universalCoveredSpineToStrictSpine :
    Hom (strictOrderCx (OldCoveredSpine q
      (uOrderEnd (P := QOld (cmpRel (GenusVertex q)))
        (a := universalSpineOldBase q)))) (strictOrderCx (GenusSpineCell q)) :=
  (strictPullbackProjection uOrderEnd (universalOldEnd_isPosetCover q)
    (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).comp
      (strictOrderCxMap (universalSpinePullbackOldOrderIso q).symm
        (universalSpinePullbackOldOrderIso q).symm.strictMono)

theorem universalReceivedToCoveredSpine_vertex_old
    a :
    oldCoveredSpineToOld q uOrderEnd ((universalReceivedToCoveredSpine q).onV a) =
      (universalNamedSpineComparison q).onV a :=
  uOrderHomInv_vertex _

theorem universalReceivedToCoveredSpine_onE_injective :
    Function.Injective (universalReceivedToCoveredSpine q).onE := by
  rintro ⟨g, e⟩ ⟨h, d⟩ he
  have hed : e = d := Subtype.ext
    (congrArg (universalCoveredSpineToStrictSpine q).onE he)
  subst d
  have hv : (universalReceivedToCoveredSpine q).onV
      ((universalNamedSpineCover q).src (g, e)) =
      (universalReceivedToCoveredSpine q).onV
        ((universalNamedSpineCover q).src (h, e)) := by
    rw [← (universalReceivedToCoveredSpine q).src_onE,
      ← (universalReceivedToCoveredSpine q).src_onE, he]
  have hv' := congrArg (oldCoveredSpineToOld q uOrderEnd) hv
  rw [universalReceivedToCoveredSpine_vertex_old,
    universalReceivedToCoveredSpine_vertex_old] at hv'
  have hg := ReceivedTree.receiverVertex_fiber_injective
    (markedSpineTree q) (universalSpineToOld q) (universalSpineOldReceiver q)
    (universalSpineOldReceiver_bijective q).1 ((markedSpineCx q).src e) hv'
  exact Prod.ext hg rfl

theorem universalReceivedToCoveredSpine_chain1_injective :
    Function.Injective (chain1 (universalReceivedToCoveredSpine q)) :=
  Finsupp.mapDomain_injective (universalReceivedToCoveredSpine_onE_injective q)

theorem universalReceivedCoveredChain_nerve_image
    (d : (universalNamedSpineCover q).F →₀ ℤ) :
    Nerve.cmap (oldCoveredSpineToOld q uOrderEnd)
      (ordNerveChain2 (ordStrictInclusion2
        (chain2 (universalReceivedToCoveredSpine q) d))) =
      universalNerveChain2 (chain2 (universalNamedSpineComparison q) d) := by
  have hfirst :
      (orderCxMap (oldCoveredSpineToOld q uOrderEnd)
        (oldCoveredSpineToOld_monotone q uOrderEnd)).comp
        ((strictOrderIncl _).comp (universalReceivedToCoveredSpine q)) =
        universalReceivedOrderMap q := by
    apply Hom.ext' <;> rfl
  change Nerve.cmap _ (ordNerveChain2 (chain2 (strictOrderIncl _)
    (chain2 (universalReceivedToCoveredSpine q) d))) =
    ordNerveChain2 (chain2 uOrderHomInv (chain2 (universalNamedSpineComparison q) d))
  rw [← ordNerveChain2_chain2 _ (oldCoveredSpineToOld_monotone q uOrderEnd)]
  apply congrArg ordNerveChain2
  simpa [universal_chain2_comp, universalReceivedOrderMap] using congrArg (fun k => chain2 k d) hfirst

theorem universalSpine_adjust_to_chain
    d
    z
    (hz : Comb.bdry2 _ z = chain1 (universalNamedSpineComparison q)
      (Comb.bdry2 (universalNamedSpineCover q) d)) :
    ∃ d',
      Comb.bdry2 (universalNamedSpineCover q) d' = Comb.bdry2 (universalNamedSpineCover q) d ∧
      ∃ y ∈ Nerve.Inc (universalOldOrder q),
        universalNerveChain2 z = universalNerveChain2
          (chain2 (universalNamedSpineComparison q) d') + Nerve.bdry y := by
  obtain ⟨c, hcb, y, hy, hzy⟩ := genus_old_cover_spine_adjust_filling q
    (uOrderEnd (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q))
    (universalOldEnd_isPosetCover q) (chain2 (universalReceivedToCoveredSpine q) d)
    (universalNerveChain2 z) (universalNerveChain2_mem_inc z) (universalNerveChain2_lengthProjection z)
    (by rw [universalReceivedCoveredChain_nerve_image, universalNerveChain2_bdry,
        universalNerveChain2_bdry, bdry2_chain2, hz])
  obtain ⟨d', hd'⟩ := universalReceivedToCoveredSpine_chain2_surjective q c
  refine ⟨d', universalReceivedToCoveredSpine_chain1_injective q (by rw [← bdry2_chain2, ← bdry2_chain2, hd']; exact hcb),
    y, hy, by grind [universalReceivedCoveredChain_nerve_image]⟩

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis.Genus
section
open Mirror Comb
variable (q : ℕ) [NeZero q]
abbrev MarkedSpineGen := (Fin q × Bool) ⊕ SpinePresentationGen q

def markedSpineBeta (m : NamedSpineRel q) : FreeGroup (MarkedSpineGen q) :=
  FreeGroup.map Sum.swap (namedSpinePresentation q m)

theorem freeGroup_map_swap_swap {α β : Type} (z : FreeGroup (α ⊕ β)) :
    FreeGroup.map Sum.swap (FreeGroup.map Sum.swap z) = z := by
  have h : (FreeGroup.map (Sum.swap : β ⊕ α → α ⊕ β)).comp
      (FreeGroup.map (Sum.swap : α ⊕ β → β ⊕ α)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (a | b) <;> simp
  exact DFunLike.congr_fun h z

def markedSpineToOldHom :
    FreeGroup (MarkedSpineGen q) →*
      Pi1 (orderCx (QOld (cmpRel (GenusVertex q))))
        ((genusSpineToOld q).onV (spineBase q)) :=
  (namedSpineToOldEquiv q).toMonoidHom.comp
    ((QuotientGroup.mk' (relSub (namedSpinePresentation q))).comp (FreeGroup.map Sum.swap))

/-- All genuine marked block relators die under the constructed geometric block map. -/
theorem markedSpineToOldHom_rel (m : NamedSpineRel q) :
    markedSpineToOldHom q (markedSpineBeta q m) = 1 := by
  change (namedSpineToOldEquiv q).toMonoidHom
    (QuotientGroup.mk (FreeGroup.map Sum.swap
      (FreeGroup.map Sum.swap (namedSpinePresentation q m)))) = 1
  rw [freeGroup_map_swap_swap]
  have h : (QuotientGroup.mk (namedSpinePresentation q m) :
      PresGroup (namedSpinePresentation q)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨m, rfl⟩)
  rw [h, map_one]

/-- The distinguished generators have exactly the actual geometric marking. -/
theorem markedSpineToOldHom_mark x :
    markedSpineToOldHom q (FreeGroup.of (Sum.inl x)) =
      pi1Map (genusSpineToOld q) (spineBase q) (Pi1.mk (spineMarkedLoop q x)) := by
  change namedSpineToOldEquiv q
    (QuotientGroup.mk (FreeGroup.map Sum.swap (FreeGroup.of (Sum.inl x)))) = _
  simp
  exact namedSpineToOld_marked q x

/-- The surface word is a consequence of the actual reordered finite spine relators. -/
theorem markedSpine_surface_mem :
    commWord (fun x => FreeGroup.of (Sum.inl x : MarkedSpineGen q))
      (finitePairs q) ∈ relSub (markedSpineBeta q) := by
  have h : commWord (fun x =>
      FreeGroup.of (Sum.inr x : NamedSpineGen q)) (finitePairs q) ∈
      relSub (namedSpinePresentation q) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' (relSub (namedSpinePresentation q)))
      (commWord (fun x => FreeGroup.of (Sum.inr x)) (finitePairs q)) = 1
    rw [map_commWord]
    exact namedSpine_surface_filling q
  have hm := map_mem_normalClosure (FreeGroup.map Sum.swap)
    (N := Set.range (markedSpineBeta q)) (fun z hz => by
      obtain ⟨m, rfl⟩ := hz
      exact Subgroup.subset_normalClosure ⟨m, rfl⟩) h
  simp_all [relSub, map_commWord, FreeGroup.map.of]

/-- Simultaneous replacement by genuine finite spine relators fills each replaced word. -/
theorem markedSpine_filled {α Jr Sx : Type}
    (ρ : Jr ⊕ Sx → FreeGroup α) u
    (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs q)) :
    BlockFamily.FilledF ρ (fun s m =>
      BlockFamily.blockSubst (Zt := fun _ => SpinePresentationGen q) u s
        (markedSpineBeta q m)) := by
  apply BlockFamily.filledF_of_block_consequences
  intro s
  have h := map_mem_normalClosure
    (BlockFamily.blockSubst (Zt := fun _ => SpinePresentationGen q) u s)
    (N := Set.range (fun m => BlockFamily.blockSubst
      (Zt := fun _ => SpinePresentationGen q) u s (markedSpineBeta q m)))
    (fun z hz => by
      obtain ⟨m, rfl⟩ := hz
      exact Subgroup.subset_normalClosure ⟨m, rfl⟩) (markedSpine_surface_mem q)
  simp_all [map_commWord, BlockFamily.blockSubst_of_inl]

end

section
open Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)
def finiteSpineWordBlock (s : PUnit.{1}) (m : NamedSpineRel q) :
    FreeGroup (α ⊕ SpinePresentationGen q) :=
  blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen q) (fun _ => u) s
    (markedSpineBeta q m)

variable (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

include hrho in
theorem finiteSpineWordBlock_filled : FilledF ρ (finiteSpineWordBlock q u) :=
  markedSpine_filled q ρ (fun _ => u) (fun s => by cases s; exact hrho)

/-- The structural inclusion is injective for the actual finite spine and arbitrary words. -/
theorem finiteSpineWordBlock_injective :
    Function.Injective (substHomF ρ (finiteSpineWordBlock q u)
      (finiteSpineWordBlock_filled ρ q u hrho)) := by
  let ep := namedPres ρ q u
  let aa := namedA (α := α) q
  let bb := namedB (α := α) q
  have he := namedPres_surface ρ q u
  let ww := genusW ep aa bb q
  let att := genusAtt ep aa bb q
  let hh := mk_genusW ep aa bb q he
  let base := baseToQuotientW ep ww hh att
  let j := base.comp (SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho)
  have hj := (baseToQuotientW_injective ep ww hh att).comp
    (SurfaceWordExpansion.groupEquiv ρ u (finitePairs q) hrho).injective
  letI : Nonempty (GenusVertex q) := ⟨cV (gc q) (cyc (8 * q) 0)⟩
  obtain ⟨T, _⟩ := exists_spanningTree_qOld (A := cmpRel (GenusVertex q)) (posQCube (gBase q))
  let recv := (blockToQW ww att (gBase q) [] T (genus_hcb ep aa bb q)).comp
    (pi1Conj (T.treePath_isPath (posQCube (gBase q))))
  apply BlockFamily.injective_substHomF_of_markedBlock (fun _ : PUnit.{1} => u)
    (fun _ => markedSpineBeta q) (finiteSpineWordBlock_filled ρ q u hrho) j hj
    (fun _ => recv.comp (markedSpineToOldHom q))
  · intro s x
    erw [MonoidHom.comp_apply, markedSpineToOldHom_mark, spineMarkedLoop_toOld_class]
    erw [blockToQW_surfLoop ww att (gBase q) [] T (genus_hcb ep aa bb q)
      (isPath_gSig q (x.1.val, x.2))]
    let lw := finiteLw aa bb q PUnit.unit
    have hbase : pi1Conj (genus_hcb ep aa bb q)
        (Pi1.mk ⟨mapPath (orderCxMap att att.monotone) (gSig q (x.1.val, x.2)),
          isPath_mapPath _ (isPath_gSig q (x.1.val, x.2))⟩) =
        alphaHomW ep ww hh (QuotientGroup.mk (FreeGroup.mk (lw x))) := by
      rw [alphaHomW_mk, alphaFree_mk]
      exact Quotient.sound (genus_hread ep aa bb q PUnit.unit.{1} (x.1.val, x.2))
    rw [hbase, show FreeGroup.mk (lw x) = FreeGroup.of (Sum.inr x) from by
      rw [show lw x = [(Sum.inr x, true)] from namedLw_eq q PUnit.unit x]; rfl]
    exact congrArg base (SurfaceWordExpansion.name_eq_word ρ u (finitePairs q) x)
  · intro _ m; erw [MonoidHom.comp_apply, markedSpineToOldHom_rel, map_one]
end

section
open Mirror PresModel BlockFamily
variable {α Jr Sx : Type} (ρ : Jr ⊕ Sx → FreeGroup α)
  (q : Sx → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)
def familyFiniteSpineWordBlock s :
    NamedSpineRel (q s) → FreeGroup (α ⊕ SpinePresentationGen (q s)) :=
  finiteSpineWordBlock (q s) (u s) PUnit.unit

variable (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

include hrho in
/-- Each replaced word follows from its own genuine finite spine relators. -/
theorem familyFiniteSpineWordBlock_consequence s :
    FreeGroup.map (Sum.inl (β := SpinePresentationGen (q s))) (ρ (Sum.inr s)) ∈
      Subgroup.normalClosure (Set.range (familyFiniteSpineWordBlock q u s)) := by
  let φ := blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen (q s))
    (fun _ => u s) PUnit.unit
  have hv : φ (commWord (fun x => FreeGroup.of (Sum.inl x)) (finitePairs (q s))) =
      FreeGroup.map (Sum.inl (β := SpinePresentationGen (q s))) (ρ (Sum.inr s)) := by
    rw [map_commWord]
    simp [φ, blockSubst_of_inl]
    rw [← map_commWord, hrho s]
  rw [← hv]
  apply map_mem_normalClosure φ ?_ (markedSpine_surface_mem (q s))
  rintro v ⟨m, rfl⟩
  exact Subgroup.subset_normalClosure ⟨m, rfl⟩

include hrho in
theorem familyFiniteSpineWordBlock_filled : FilledF ρ (familyFiniteSpineWordBlock q u) :=
  filledF_of_block_consequences ρ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_consequence ρ q u hrho)

/-- The actual finite-spine structural inclusion is injective for every family,
including infinite families and independently varying genera. -/
theorem familyFiniteSpineWordBlock_injective : Function.Injective
    (substHomF ρ (familyFiniteSpineWordBlock q u)
      (familyFiniteSpineWordBlock_filled ρ q u hrho)) := by
  apply injective_substHomF_of_individual ρ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled ρ q u hrho)
    (fun s => finiteSpineWordBlock_filled (oneRel ρ s) (q s) (u s) (hrho s))
  intro s
  exact finiteSpineWordBlock_injective (oneRel ρ s) (q s) (u s) (hrho s)
end

section
open Mirror BlockFamily
variable (q₀ : ℕ) [NeZero q₀]
def spineReorderHom : PresGroup (namedSpinePresentation q₀) →*
    PresGroup (markedSpineBeta q₀) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (markedSpineBeta q₀))).comp (FreeGroup.map Sum.swap)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨m, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨m, rfl⟩))

theorem spineReorderHom_coeff x :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q₀)
      (quotRingHom ℤ (relSub (namedSpinePresentation q₀)) x) =
    quotRingHom ℤ (relSub (markedSpineBeta q₀)) (freeRingMap Sum.swap x) := by
  change MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q₀)
      (MonoidAlgebra.mapDomainRingHom ℤ
        (QuotientGroup.mk' (relSub (namedSpinePresentation q₀))) x) =
    MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub (markedSpineBeta q₀)))
      (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map Sum.swap) x)
  simp only [BlockMor.mapDomainRingHom_comp']
  congr 1

theorem spineReorderHom_fox_internal z m :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q₀)
      (foxMatrixPres (namedSpinePresentation q₀) (Sum.inl z) m) =
    foxMatrixPres (markedSpineBeta q₀) (Sum.inr z) m := by
  rw [foxMatrixPres, spineReorderHom_coeff, foxMatrixPres]
  change _ = quotRingHom ℤ _
    (fox (Sum.swap (Sum.inl z)) (FreeGroup.map Sum.swap (namedSpinePresentation q₀ m)))
  rw [fox_map Sum.swap (Equiv.sumComm _ _).injective]

variable {A Jr S : Type} (ρ : Jr ⊕ S → FreeGroup A)
  (q : S → ℕ) [∀ s, NeZero (q s)] (u : ∀ s, Fin (q s) × Bool → FreeGroup A)

/-- The constructed receiver from the genuine named spine into the actual
simultaneously substituted group. No injectivity of this receiver is asserted. -/
def familySpineHom s : PresGroup (namedSpinePresentation (q s)) →*
    PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)) :=
  (markedBlockHom ρ u (fun s => markedSpineBeta (q s)) s).comp (spineReorderHom (q s))

set_option maxHeartbeats 500000 in
theorem familySpine_matrix_internal s z
    m :
    foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
    MonoidAlgebra.mapDomainRingHom ℤ (familySpineHom ρ q u s)
      (foxMatrixPres (namedSpinePresentation (q s)) (Sum.inl z) m) := by
  have h := foxMatrix_markedBlock_internal (Z := fun s => SpinePresentationGen (q s))
    ρ u (fun s => markedSpineBeta (q s)) s z m
  rw [← spineReorderHom_fox_internal, BlockMor.mapDomainRingHom_comp'] at h
  convert h using 1 <;>
    simp [blockSubst, familySpineHom] <;> rfl

/-- The actual internal Fox boundary equals the boundary of the named spine
over precisely the group ring of the simultaneous substitution. -/
theorem familySpine_internalBoundary s
    (β : NamedSpineRel (q s) → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))))
    z :
    (∑ m, β m * foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) =
    NamedPresentation.receivedFoxBoundary (spinePresentation (q s))
      (spinePresentationMarkedWord (q s)) (familySpineHom ρ q u s) β (Sum.inl z) := by
  exact Finset.sum_congr (by ext; simp) (fun m _ => congrArg (β m * ·)
    (familySpine_matrix_internal ρ q u s z m))
end

section
open Mirror Comb BlockFamily
variable {A Jr S : Type} (ρ : Jr ⊕ S → FreeGroup A)
  (q : S → ℕ) [∀ s, NeZero (q s)] (u : ∀ s, Fin (q s) × Bool → FreeGroup A)
def receivedSpineWordReceiver s : PresGroup (spinePresentation (q s)) →*
    PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)) :=
  (familySpineHom ρ q u s).comp
    (NamedPresentation.inclusion (spinePresentation (q s)) (spinePresentationMarkedWord (q s)))

abbrev receivedSpineCover (s : S) : Complex2 :=
  ReceivedTree.cover (markedSpineTree (q s)) (receivedSpineWordReceiver ρ q u s)

/-- Its word coefficients are exactly the coefficient map in the relative Fox
boundary already proved for the substituted family. -/
theorem receivedSpineWordReceiver_coeff s x :
    MonoidAlgebra.mapDomainRingHom ℤ (receivedSpineWordReceiver ρ q u s)
      (quotRingHom ℤ (relSub (spinePresentation (q s))) x) =
    NamedPresentation.receivedWordCoefficientMap (spinePresentation (q s))
      (spinePresentationMarkedWord (q s)) (familySpineHom ρ q u s) x := by
  change MonoidAlgebra.mapDomainRingHom ℤ (receivedSpineWordReceiver ρ q u s)
      (MonoidAlgebra.mapDomainRingHom ℤ
        (QuotientGroup.mk' (relSub (spinePresentation (q s)))) x) =
    MonoidAlgebra.mapDomainRingHom ℤ (familySpineHom ρ q u s)
      (MonoidAlgebra.mapDomainRingHom ℤ
        (QuotientGroup.mk' (relSub (namedSpinePresentation (q s))))
        (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map Sum.inl) x))
  simp only [BlockMor.mapDomainRingHom_comp']
  congr 1

set_option maxHeartbeats 500000 in
theorem familySpineHom_marked s i :
    familySpineHom ρ q u s (QuotientGroup.mk (FreeGroup.of (Sum.inr i))) =
      QuotientGroup.mk (FreeGroup.map (Sum.inl (β := Σ s, SpinePresentationGen (q s))) (u s i)) := by
  change QuotientGroup.mk (FreeGroup.map (genEmb s)
      (blockSubst u s (FreeGroup.map Sum.swap (FreeGroup.of (Sum.inr i))))) = _
  rw [FreeGroup.map.of, Sum.swap_inr, blockSubst_of_inl]
  have h : (FreeGroup.map (genEmb (α := A) (Zt := fun s => SpinePresentationGen (q s)) s)).comp
      (FreeGroup.map (Sum.inl (β := SpinePresentationGen (q s)))) =
      FreeGroup.map (Sum.inl (β := Σ s, SpinePresentationGen (q s))) := by
    apply FreeGroup.ext_hom
    intro a
    simp [genEmb]
  exact congrArg QuotientGroup.mk (DFunLike.congr_fun h (u s i))

/-- The old-face part of a named coefficient vector as an actual finite chain
in the constructed cover, with every group coefficient retained. -/
def receivedSpineFaceChain s
    (β : NamedSpineRel (q s) → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)))) :
    (receivedSpineCover ρ q u s).F →₀ ℤ :=
  (ReceivedTree.cellCoordinates (SpinePresentationRel (q s))).symm (fun j => β (Sum.inl j))

theorem receivedSpineFaceChain_coefficient s
    (β : NamedSpineRel (q s) → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)))) j :
    ReceivedTree.cellCoefficient j (receivedSpineFaceChain ρ q u s β) = β (Sum.inl j) :=
  ReceivedTree.cellCoefficient_coordinates_symm _ _ _

/-- The actual two-boundary of the old face chain has the prescribed marked-word
coordinates whenever the genuine B2 internal-coordinate condition holds. -/
theorem receivedSpineFaceChain_relative_boundary s
    (β : NamedSpineRel (q s) → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))))
    (hβ : ∀ z,
      (∑ m, β m * foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
        (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0)
    z :
    ReceivedTree.cellCoefficient z.1
      (Comb.bdry2 (receivedSpineCover ρ q u s) (receivedSpineFaceChain ρ q u s β)) =
      ∑ i, β (Sum.inr i) * NamedPresentation.receivedWordCoefficientMap
        (spinePresentation (q s)) (spinePresentationMarkedWord (q s))
        (familySpineHom ρ q u s) (fox z (spinePresentationMarkedWord (q s) i)) := by
  rw [ReceivedTree.cellCoefficient_bdry2]
  simp only [receivedSpineFaceChain_coefficient, ReceivedTree.coefficientMap,
    RingHom.comp_apply]
  change (∑ j, β (Sum.inl j) * MonoidAlgebra.mapDomainRingHom ℤ
    (receivedSpineWordReceiver ρ q u s)
    (quotRingHom ℤ (relSub (spinePresentation (q s)))
      (fox z (spinePresentation (q s) j)))) = _
  simp only [receivedSpineWordReceiver_coeff]
  exact ((NamedPresentation.receivedFoxBoundary_internal_zero_iff
    (spinePresentation (q s)) (spinePresentationMarkedWord (q s)) (familySpineHom ρ q u s) β).mp
    (fun z => (familySpine_internalBoundary ρ q u s β z).symm.trans (hβ z))) z
end

end FiniteChains.Davis.Genus

