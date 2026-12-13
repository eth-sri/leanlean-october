module

public import RequestProject.PresentationReading

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped Classical

namespace FiniteChains.Comb.ReceivedTree

open SpanningTree

section
variable {K : Complex2.{u}} (T : SpanningTree K) {G : Type u} [Group G]
  (φ : PresGroup (treeRel T) →* G)

/-! Actual lifted paths with coefficients in an arbitrary receiving group. -/

def germValue e :=
  φ (QuotientGroup.mk (germWord T e))

def wordValue p :=
  φ (QuotientGroup.mk (pathWord T p))

@[simp] theorem wordValue_nil : wordValue T φ [] = 1 := by
  simp [wordValue, pathWord_nil]

theorem wordValue_cons e p :
    wordValue T φ (e :: p) = germValue T φ e * wordValue T φ p := by
  rw [wordValue, pathWord_cons, QuotientGroup.mk_mul, map_mul]
  rfl

theorem germValue_revGerm e :
    germValue T φ (revGerm e) = (germValue T φ e)⁻¹ := by
  simp [germValue, germWord_revGerm, QuotientGroup.mk_inv]

theorem germValue_false_eq_inv e :
    germValue T φ (e, false) = (germValue T φ (e, true))⁻¹ := germValue_revGerm T φ (e, true)

theorem germValue_false_mul_true e :
    germValue T φ (e, false) * germValue T φ (e, true) = 1 := by
  rw [germValue_false_eq_inv, inv_mul_cancel]

theorem wordValue_att f : wordValue T φ (K.att f) = 1 := by
  have h : (QuotientGroup.mk (treeRel T f) : PresGroup (treeRel T)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self f))
  change φ (QuotientGroup.mk (treeRel T f)) = 1
  rw [h, map_one]

def src (x : G × K.E) := (x.1, K.src x.2)

def tgt (x : G × K.E) :=
  (x.1 * germValue T φ (x.2, true), K.tgt x.2)

def liftGerm g (e : K.E × Bool) :=
  if e.2 then ((g, e.1), true) else ((g * germValue T φ e, e.1), false)

def liftPath : List (K.E × Bool) → G → List ((G × K.E) × Bool)
  | [], _ => []
  | e :: p, g => liftGerm T φ g e :: liftPath p (g * germValue T φ e)

@[simp] theorem liftPath_cons e p g :
    liftPath T φ (e :: p) g = liftGerm T φ g e :: liftPath T φ p (g * germValue T φ e) := rfl

@[simp] theorem liftGerm_projection g e :
    ((liftGerm T φ g e).1.2, (liftGerm T φ g e).2) = e := by
  grind [liftGerm]

theorem germSrc_liftGerm g e :
    germSrc src (tgt T φ) (liftGerm T φ g e) = (g, germSrc K.src K.tgt e) := by
  obtain ⟨e, b⟩ := e
  cases b
  · change (g * germValue T φ (e, false) * germValue T φ (e, true), K.tgt e) = _
    simp [mul_assoc, germValue_false_mul_true, mul_one]
  · rfl

theorem germTgt_liftGerm g e :
    germTgt src (tgt T φ) (liftGerm T φ g e) =
      (g * germValue T φ e, germTgt K.src K.tgt e) := by
  obtain ⟨e, b⟩ := e
  cases b <;> rfl

theorem liftPath_projection p g :
    (liftPath T φ p g).map (fun eb => (eb.1.2, eb.2)) = p := by
  induction p generalizing g with
  | nil => rfl
  | cons e p ih => simp [ih]

theorem liftPath_translate p h g :
    liftPath T φ p (h * g) =
      (liftPath T φ p g).map fun eb => ((h * eb.1.1, eb.1.2), eb.2) := by
  induction p generalizing g with
  | nil => rfl
  | cons e p ih =>
    grind [liftGerm, liftPath_cons]

theorem liftPath_isPath {p : List (K.E × Bool)} {a b : K.V}
    (hp : IsPath K.src K.tgt p a b) g :
    IsPath src (tgt T φ) (liftPath T φ p g)
      (g, a) (g * wordValue T φ p, b) := by
  induction p generalizing a g with
  | nil =>
    aesop
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    subst a
    refine ⟨?_, ?_⟩
    · rw [germSrc_liftGerm]
    · grind [germTgt_liftGerm, wordValue_cons]

/-! A genuine regular cover on all sheets of the receiving group. -/

/-- This cover has precisely the coefficient group's sheets. It can be
disconnected when the receiver is not surjective; no connectedness is asserted. -/
def cover : Complex2 where
  V := G × K.V
  E := G × K.E
  F := G × K.F
  src := src
  tgt := tgt T φ
  base f := (f.1, K.base f.2)
  att f := liftPath T φ (K.att f.2) f.1
  att_isLoop f := by
    have h := liftPath_isPath T φ (K.att_isLoop f.2) f.1
    simp_all [wordValue_att]

def projection : Hom (cover T φ) K where
  onV := Prod.snd
  onE := Prod.snd
  onF := Prod.snd
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := (liftPath_projection T φ (K.att f.2) f.1).symm

def deck : DeckAction (cover T φ) G where
  smulV h x := (h * x.1, x.2)
  smulE h x := (h * x.1, x.2)
  smulF h x := (h * x.1, x.2)
  one_smulV _ := by simp
  mul_smulV _ _ _ := by simp [mul_assoc]
  one_smulE _ := by simp
  mul_smulE _ _ _ := by simp [mul_assoc]
  one_smulF _ := by simp
  mul_smulF _ _ _ := by simp [mul_assoc]
  src_smul _ _ := rfl
  tgt_smul h x := by
    change (h * x.1 * germValue T φ (x.2, true), K.tgt x.2) =
      (h * (x.1 * germValue T φ (x.2, true)), K.tgt x.2)
    rw [mul_assoc]
  base_smul _ _ := rfl
  att_smul h f := liftPath_translate T φ (K.att f.2) h f.1

end

section
variable {G : Type u} [Group G]

/-! Fox coordinates of the actual cover over the receiving group. -/

/-- Read one cell coordinate while retaining its full group-ring coefficient. -/
def cellCoefficient {E : Type u} (e : E) :
    ((G × E) →₀ ℤ) →ₗ[ℤ] MonoidAlgebra ℤ G := Finsupp.linearCombination ℤ (fun x =>
    if x.2 = e then MonoidAlgebra.single x.1 1 else 0)

theorem cellCoefficient_single {E : Type u} e (g : G) (j : E) n :
    cellCoefficient e (Finsupp.single (g, j) n) =
      if j = e then MonoidAlgebra.single g n else 0 := by
  simp [cellCoefficient]

theorem cellCoefficient_apply {E : Type u} (e : E) c (g : G) :
    (cellCoefficient e c).coeff g = c (g, e) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp_all
  | single x n =>
    obtain ⟨h, j⟩ := x
    rw [cellCoefficient_single]
    by_cases hj : j = e <;> by_cases hg : h = g <;> simp [hj, hg]

/-- Assemble arbitrary group-ring coefficients into the actual finite cell chain. -/
def cellCoordinates (E : Type u) [Fintype E] :=
  (Finsupp.domLCongr (Equiv.prodComm G E)).trans
    ((Finsupp.curryLinearEquiv (R := ℤ)).trans
      ((Finsupp.linearEquivFunOnFinite ℤ (G →₀ ℤ) E).trans
        (LinearEquiv.piCongrRight fun _ => (MonoidAlgebra.coeffLinearEquiv ℤ).symm)))

omit [Group G] in
theorem cellCoordinates_apply E [Fintype E]
    c e (g : G) :
    (cellCoordinates E c e).coeff g = c (g, e) := rfl

theorem cellCoefficient_eq_coordinates E [Fintype E]
    (c : (G × E) →₀ ℤ) e :
    cellCoefficient e c = cellCoordinates E c e := by
  ext g
  rw [cellCoefficient_apply, cellCoordinates_apply]

theorem cellCoefficient_coordinates_symm E [Fintype E]
    (v : E → MonoidAlgebra ℤ G) e :
    cellCoefficient e ((cellCoordinates E).symm v) = v e := by
  rw [cellCoefficient_eq_coordinates, LinearEquiv.apply_symm_apply]

variable {K : Complex2.{u}} (T : SpanningTree K) (φ : PresGroup (treeRel T) →* G)

def coefficientMap :=
  (MonoidAlgebra.mapDomainRingHom ℤ φ).comp (quotRingHom ℤ (relSub (treeRel T)))

theorem coefficientMap_grp w :
    coefficientMap T φ (grp w) = MonoidAlgebra.single (φ (QuotientGroup.mk w)) 1 := by
  change MonoidAlgebra.mapDomain φ
    (quotRingHom ℤ (relSub (treeRel T)) (MonoidAlgebra.single w 1)) = _
  simp

variable [DecidableEq (NonTree T)]

/-- The signed contribution of one genuinely lifted oriented edge. -/
theorem cellCoefficient_liftGerm i g e :
    cellCoefficient i.1 (pathChain [liftGerm T φ g e]) =
      MonoidAlgebra.single g 1 * coefficientMap T φ (fox i (germWord T e)) := by
  obtain ⟨e, b⟩ := e
  by_cases ht : T.isTree e
  · have hne : e ≠ i.1 := fun h => i.2 (h ▸ ht)
    cases b <;>
      simp [liftGerm, germValue, germWord, ht, pathChain, cellCoefficient_single, hne]
  · by_cases hi : e = i.1
    · subst e
      cases b <;>
        simp [liftGerm, germValue, germWord, ht, pathChain, cellCoefficient_single,
          fox_inv, coefficientMap_grp, MonoidAlgebra.single_mul_single]
    · have hni : i ≠ (⟨e, ht⟩ : NonTree T) := fun h => hi (congrArg Subtype.val h).symm
      cases b <;>
        simp [liftGerm, germValue, germWord, ht, pathChain, cellCoefficient_single,
          fox_inv, hni, hi]

/-- The whole lifted marked path has the translated Fox coefficient of its
actual tree word. No quotient of G or augmentation is taken. -/
theorem cellCoefficient_liftPath i g p :
    cellCoefficient i.1 (pathChain (liftPath T φ p g)) =
      MonoidAlgebra.single g 1 * coefficientMap T φ (fox i (pathWord T p)) := by
  induction p generalizing g with
  | nil => simp [liftPath]
  | cons e p ih =>
    rw [liftPath_cons]
    have hc : pathChain (liftGerm T φ g e :: liftPath T φ p (g * germValue T φ e)) =
        pathChain [liftGerm T φ g e] + pathChain (liftPath T φ p (g * germValue T φ e)) :=
      by simp [pathChain]
    rw [hc, map_add, cellCoefficient_liftGerm, ih, pathWord_cons, fox_mul,
      map_add, map_mul, coefficientMap_grp, mul_add, ← mul_assoc,
      MonoidAlgebra.single_mul_single, mul_one]
    rfl

variable [Fintype K.F] in
/-- The actual cellular two-boundary has exactly the received Fox coordinates. -/
theorem cellCoefficient_bdry2 i (c : (G × K.F) →₀ ℤ) :
    cellCoefficient i.1 (bdry2 (cover T φ) c) =
      ∑ t : K.F, cellCoefficient t c * coefficientMap T φ (fox i (treeRel T t)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add, hc, hd, add_mul, Finset.sum_add_distrib]
  | single x n =>
    obtain ⟨g, t⟩ := x
    rw [bdry2_single, map_smul]
    erw [cellCoefficient_liftPath]
    rw [← smul_mul_assoc, MonoidAlgebra.smul_single]
    simp [cellCoefficient_single, treeRel]

end

variable {K : Complex2.{u}} (T : SpanningTree K) {G : Type u} [Group G]
  (φ : PresGroup (treeRel T) →* G)

/-! Edge chains are determined by their non-tree coordinates and off-root boundary. -/

theorem cover_tgt_of_isTree {e : K.E} (h : T.isTree e) g :
    (cover T φ).tgt (g, e) = (g, K.tgt e) := by
  simp_all [cover, tgt, germValue, germWord]

/-- A finite chain supported on the tree cannot have boundary only at the
root in each sheet. The maximal-height argument is independent of the receiver. -/
theorem treeChain_eq_zero_off_root {z : (G × K.E) →₀ ℤ}
    (hsupp : ∀ x ∈ z.support, T.isTree x.2)
    (hz : ∀ g v, v ≠ T.root → bdry1 (cover T φ) z (g, v) = 0) : z = 0 := by
  refine tree_sum_zero (cover T φ).tgt (fun x h => cover_tgt_of_isTree T φ h x.1) hsupp ?_
  exact fun g v h => (bdry1_apply (cover T φ) z (g, v)).symm.trans (hz g v h)

theorem edgeChain_eq_zero_of_nonTree_coordinates c
    (hc : ∀ i : NonTree T, cellCoefficient i.1 c = 0)
    (hb : ∀ g v, v ≠ T.root → bdry1 (cover T φ) c (g, v) = 0) : c = 0 := by
  apply treeChain_eq_zero_off_root T φ _ hb
  intro x hx
  by_contra ht
  have h := congrArg (fun a : MonoidAlgebra ℤ G => a.coeff x.1) (hc ⟨x.2, ht⟩)
  change (cellCoefficient (⟨x.2, ht⟩ : NonTree T).1 c).coeff x.1 = 0 at h
  rw [cellCoefficient_apply] at h
  exact (Finsupp.mem_support_iff.mp hx) h

/-- In particular, one-chains with boundary supported over the root are
determined by their non-tree Fox coordinates, even if they are not cycles. -/
theorem edgeChains_eq_of_nonTree_coordinates c d
    (hc : ∀ i : NonTree T, cellCoefficient i.1 c = cellCoefficient i.1 d)
    (hb : ∀ g v, v ≠ T.root →
      bdry1 (cover T φ) c (g, v) = bdry1 (cover T φ) d (g, v)) : c = d := by
  apply sub_eq_zero.mp
  apply edgeChain_eq_zero_of_nonTree_coordinates T φ
  · intro i
    rw [map_sub, hc, sub_self]
  · intro g v hv
    rw [map_sub, Finsupp.sub_apply, hb g v hv, sub_self]

variable {I : Type u}

/-! Exact marked relative boundaries in the actual receiving-group cover. -/

/-- The actual sum of the lifted marked paths, before choosing coordinates. -/
def markedChainMap (p : I → List (K.E × Bool)) :
    ((G × I) →₀ ℤ) →ₗ[ℤ] ((G × K.E) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => pathChain (liftPath T φ (p x.2) x.1)

theorem markedChainMap_single p g (i : I) n :
    markedChainMap T φ p (Finsupp.single (g, i) n) =
      n • pathChain (liftPath T φ (p i) g) :=
  Finsupp.linearCombination_single ℤ n (g, i)

/-- A lifted root loop may end on another sheet, but its chain boundary is
supported entirely over the root. No closedness assumption is needed. -/
theorem markedChainMap_boundary_off_root (p : I → Loop K T.root)
    c g v (hv : v ≠ T.root) :
    bdry1 (cover T φ) (markedChainMap T φ (fun i => (p i).1) c) (g, v) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single x n =>
    obtain ⟨h, i⟩ := x
    rw [markedChainMap_single, map_smul,
      bdry1_pathChain_of_isPath (liftPath_isPath T φ (p i).2 h)]
    have h₁ : (g, v) ≠ (h * wordValue T φ (p i).1, T.root) :=
      fun he => hv (congrArg Prod.snd he)
    have h₂ : (g, v) ≠ (h, T.root) := fun he => hv (congrArg Prod.snd he)
    rw [Finsupp.smul_apply, Finsupp.sub_apply]
    grind

variable [Fintype I] [DecidableEq (NonTree T)]

theorem cellCoefficient_markedChainMap p
    (c : (G × I) →₀ ℤ) z :
    cellCoefficient z.1 (markedChainMap T φ p c) =
      ∑ i, cellCoefficient i c * coefficientMap T φ (fox z (pathWord T (p i))) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [map_add, add_mul, Finset.sum_add_distrib]
  | single x n =>
    obtain ⟨g, i⟩ := x
    rw [markedChainMap_single, map_smul, cellCoefficient_liftPath,
      ← smul_mul_assoc, MonoidAlgebra.smul_single]
    simp [cellCoefficient_single]

/-- Assemble the full group-ring marked coefficients into genuine edge chains. -/
def markedChain (p : I → Loop K T.root) γ :=
  markedChainMap T φ (fun i => (p i).1) ((cellCoordinates I).symm γ)

theorem cellCoefficient_markedChain p
    (γ : I → MonoidAlgebra ℤ G) z :
    cellCoefficient z.1 (markedChain T φ p γ) =
      ∑ i, γ i * coefficientMap T φ (fox z (pathWord T (p i).1)) := by
  simp [markedChain, cellCoefficient_markedChainMap, cellCoefficient_coordinates_symm]

omit [DecidableEq (NonTree T)] in
theorem markedChain_boundary_off_root p
    (γ : I → MonoidAlgebra ℤ G) g v (hv : v ≠ T.root) :
    bdry1 (cover T φ) (markedChain T φ p γ) (g, v) = 0 :=
  markedChainMap_boundary_off_root T φ p _ g v hv

/-- Equality of the non-tree Fox coordinates of a two-boundary and a marked
chain implies exact equality of the edge chains, including every tree edge. -/
theorem bdry2_eq_markedChain_of_coordinates p
    (γ : I → MonoidAlgebra ℤ G) c
    (hc : ∀ z : NonTree T, cellCoefficient z.1 (bdry2 (cover T φ) c) =
      ∑ i, γ i * coefficientMap T φ (fox z (pathWord T (p i).1))) :
    bdry2 (cover T φ) c = markedChain T φ p γ := by
  apply edgeChains_eq_of_nonTree_coordinates T φ
  · intro z
    rw [cellCoefficient_markedChain]
    exact hc z
  · simp_all [bdry1_bdry2, markedChain_boundary_off_root]

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Comb

variable {X : Complex2.{u}} {o a b : X.V}

/-! Path-class identities for comparing covers with chosen reference paths. -/

/-- Path extension commutes with every actual deck transformation. -/
theorem extendList_deckV g p (v : UV X o) :
    extendList p (deckV g v) = deckV g (extendList p v) := by
  induction p generalizing v <;> simp_all [extendList_cons, extend_deckV]

/-- A loop acting on the base cover vertex is its actual lifted endpoint. -/
theorem deckV_loop_base l :
    deckV (Pi1.mk l) (UV.base X o) = extendList l.1 (UV.base X o) := by
  let r : PathFrom X o := ⟨l.1, by rw [endpt_eq_of_isPath l.2]; exact l.2⟩
  have h : extendList l.1 (UV.base X o) = UV.mk r :=
    extendList_mk l.2 rfl
  rw [h]
  apply Quotient.sound
  change Htpy X o (endpt X o (l.1 ++ [])) (l.1 ++ []) l.1
  simpa using Htpy.refl _

/-- The endpoint after a path is the translated reference endpoint at its target. -/
theorem extendList_reference_gauge
    {r p s : List (X.E × Bool)}
    (hr : IsPath X.src X.tgt r o a) hp
    (hs : IsPath X.src X.tgt s o b) :
    extendList p (extendList r (UV.base X o)) =
      deckV (Pi1.mk ⟨r ++ p ++ revPath s, (hr.append hp).append (isPath_revPath hs)⟩)
        (extendList s (UV.base X o)) := by
  rw [← extendList_deckV, deckV_loop_base, ← extendList_append, ← extendList_append]
  have h : Htpy X o b (r ++ p) ((r ++ p ++ revPath s) ++ s) := by
    have hc := Htpy.append_congr (hr.append hp)
      ((isPath_revPath hs).append hs) (Htpy.refl (r ++ p)) (htpy_revPath_append hs)
    simpa using hc.symm
  exact extendList_htpy (hr.append hp) h

end FiniteChains.Comb

namespace FiniteChains.Comb.SpanningTree

variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)

/-! The actual path-class cover gauge determined by a spanning tree and a cellular map. -/

def mappedTreeReference a :=
  extendList (mapPath f (T.treePath a)) (UV.base Y (f.onV T.root))

theorem mappedTreeReference_end a :
    endV (mappedTreeReference T f a) = f.onV a :=
  endV_extendList (isPath_mapPath f (T.treePath_isPath a))

/-- The geometric comparison reference paths have exactly the translation read by the tree. -/
theorem mappedTreeReference_path {a b : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a b) :
    extendList (mapPath f p) (mappedTreeReference T f a) =
      deckV (pi1Map f T.root (freeToPi1 T (pathWord T p)))
        (mappedTreeReference T f b) := by
  rw [freeToPi1_pathWord T hp]
  have h := extendList_reference_gauge
    (isPath_mapPath f (T.treePath_isPath a)) (isPath_mapPath f hp)
    (isPath_mapPath f (T.treePath_isPath b))
  have he : mapPath f (conjPath T p a b) =
      mapPath f (T.treePath a) ++ mapPath f p ++ revPath (mapPath f (T.treePath b)) := by
    simp [conjPath, mapPath_append, mapPath_revPath]
  have hv : pi1Map f T.root (loopOf T hp) =
      Pi1.mk ⟨mapPath f (T.treePath a) ++ mapPath f p ++ revPath (mapPath f (T.treePath b)),
        ((isPath_mapPath f (T.treePath_isPath a)).append (isPath_mapPath f hp)).append
          (isPath_revPath (isPath_mapPath f (T.treePath_isPath b)))⟩ := by
    apply congrArg Pi1.mk
    apply Subtype.ext
    exact he
  rw [hv]
  exact h

end FiniteChains.Comb.SpanningTree

namespace FiniteChains.Comb.ReceivedTree

open SpanningTree
variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y) {G : Type u} [Group G]

section
variable (φ : PresGroup (treeRel T) →* G) (ψ : G →* Pi1 Y (f.onV T.root))

/-! Exact geometric reference paths for the cover over a receiving group. -/

def receiverVertex g a :=
  deckV (ψ g) (mappedTreeReference T f a)

theorem receiverVertex_end g a :
    endV (receiverVertex T f ψ g a) = f.onV a := by
  rw [receiverVertex, endV_deckV, mappedTreeReference_end]

variable (hψ : ψ.comp φ = (pi1Map f T.root).comp (SpanningTree.presToPi1 T))

section

include hψ

theorem receiver_word w :
    ψ (φ (QuotientGroup.mk w)) = pi1Map f T.root (SpanningTree.freeToPi1 T w) :=
  DFunLike.congr_fun hψ (QuotientGroup.mk w)

/-- The actual geometric endpoint changes by exactly the received tree word. -/
theorem receiverVertex_path g {a b : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a b) :
    extendList (mapPath f p) (receiverVertex T f ψ g a) =
      receiverVertex T f ψ (g * wordValue T φ p) b := by
  grind [receiverVertex, extendList_deckV, mappedTreeReference_path, deckV_mul, wordValue, receiver_word]

end

def receiverEdge (g : G) (e : K.E) : UE Y (f.onV T.root) :=
  ⟨(receiverVertex T f ψ g (K.src e), f.onE e), by
    rw [receiverVertex_end, f.src_onE]⟩

include hψ in
theorem receiverEdge_tgt g e :
    uTgt (receiverEdge T f ψ g e) =
      receiverVertex T f ψ (g * germValue T φ (e, true)) (K.tgt e) := by
  have h := receiverVertex_path T f φ ψ hψ g (isPath_single (e, true))
  simp_all [mapPath, extendList_cons, extendList_nil, wordValue_cons, wordValue_nil, receiverEdge, uTgt, germSrc, germTgt, if_true]

def receiverFace (g : G) (t : K.F) : UF Y (f.onV T.root) :=
  ⟨(receiverVertex T f ψ g (K.base t), f.onF t), by
    rw [receiverVertex_end, f.base_onF]⟩

end

section
variable (ψ : G →* Pi1 Y (f.onV T.root))

/-! Exact sheet coordinates over each cell when the geometric receiver is
surjective. -/

/-- Every actual lift of the image of a vertex has a receiving-group sheet. -/
theorem receiverVertex_fiber_surjective (hψ : Function.Surjective ψ)
    a v (hv : endV v = f.onV a) :
    ∃ g : G, receiverVertex T f ψ g a = v := by
  have he :=
    (mappedTreeReference_end T f a).trans hv.symm
  obtain ⟨d, hd, _⟩ := isRegular_univProj.simply_transitive
    (mappedTreeReference T f a) v he
  obtain ⟨g, rfl⟩ := hψ d
  exact ⟨g, hd⟩

theorem receiverVertex_fiber_injective (hψ : Function.Injective ψ) a :
    Function.Injective fun g : G => receiverVertex T f ψ g a := by
  intro g h hgh
  apply hψ
  obtain ⟨d, _, hd⟩ := isRegular_univProj.simply_transitive
    (mappedTreeReference T f a) (receiverVertex T f ψ g a)
    ((mappedTreeReference_end T f a).trans (receiverVertex_end T f ψ g a).symm)
  exact (hd (ψ g) rfl).trans (hd (ψ h) hgh.symm).symm

/-- The based-face coordinate is also exact, not merely a homology class. -/
theorem receiverFace_fiber_surjective (hψ : Function.Surjective ψ)
    t v (hv : v.1.2 = f.onF t) :
    ∃ g : G, receiverFace T f ψ g t = v := by
  have he :=
    v.2.trans ((congrArg Y.base hv).trans (f.base_onF t))
  obtain ⟨g, hg⟩ := receiverVertex_fiber_surjective T f ψ hψ (K.base t) v.1.1 he
  refine ⟨g, Subtype.ext ?_⟩
  exact Prod.ext hg hv.symm

end

variable (φ : PresGroup (treeRel T) →* G) (ψ : G →* Pi1 Y (f.onV T.root))
  (hψ : ψ.comp φ = (pi1Map f T.root).comp (SpanningTree.presToPi1 T))

/-! A constructed cellular comparison, including the lifted attaching paths. -/

def receiverGerm (e : (G × K.E) × Bool) :=
  (receiverEdge T f ψ e.1.1 e.1.2, e.2)

section

include hψ

theorem comparison_liftGerm g e :
    receiverGerm T f ψ (liftGerm T φ g e) =
      Comb.liftGerm (receiverVertex T f ψ g (germSrc K.src K.tgt e))
        (f.onE e.1, e.2) (by rw [receiverVertex_end, germSrc_onE]) := by
  obtain ⟨e, b⟩ := e
  cases b with
  | true => rfl
  | false =>
    have h := receiverVertex_path T f φ ψ hψ g (isPath_single (e, false))
    have he : extend (f.onE e, false) (receiverVertex T f ψ g (K.tgt e)) =
        receiverVertex T f ψ (g * germValue T φ (e, false)) (K.src e) := by
      simp_all [mapPath, extendList_cons, extendList_nil, wordValue_cons, wordValue_nil, germSrc, germTgt, Bool.false_eq_true, if_false]
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact he.symm
      · rfl
    · rfl

/-- Every actual lifted edge path has the claimed geometric image. -/
theorem comparison_liftPath g {a b : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a b) :
    (liftPath T φ p g).map (receiverGerm T f ψ) =
      uLiftPath (mapPath f p) (receiverVertex T f ψ g a) := by
  induction p generalizing a g with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    subst a
    have hs : endV (receiverVertex T f ψ g (germSrc K.src K.tgt e)) =
        germSrc Y.src Y.tgt (f.onE e.1, e.2) := by
      rw [receiverVertex_end, germSrc_onE]
    have he : extend (f.onE e.1, e.2)
        (receiverVertex T f ψ g (germSrc K.src K.tgt e)) =
        receiverVertex T f ψ (g * germValue T φ e) (germTgt K.src K.tgt e) := by
      have h := receiverVertex_path T f φ ψ hψ g (isPath_single e)
      simp_all [mapPath, extendList_cons, extendList_nil, wordValue_cons, wordValue_nil, germSrc, germTgt, Bool.false_eq_true, if_false]
    rw [liftPath_cons, List.map_cons]
    erw [uLiftPath_cons, he]
    apply congrArg₂ List.cons
    · exact comparison_liftGerm T f φ ψ hψ g e
    · exact ih _ hp

end

/-- The comparison is an actual cellular map, not a postulated chain map. -/
def comparison : Hom (cover T φ) (uCover Y (f.onV T.root)) where
  onV x := receiverVertex T f ψ x.1 x.2
  onE x := receiverEdge T f ψ x.1 x.2
  onF x := receiverFace T f ψ x.1 x.2
  src_onE _ := rfl
  tgt_onE x := receiverEdge_tgt T f φ ψ hψ x.1 x.2
  base_onF _ := rfl
  att_onF x := by
    change uLiftPath (Y.att (f.onF x.2)) (receiverVertex T f ψ x.1 (K.base x.2)) =
      (liftPath T φ (K.att x.2) x.1).map (receiverGerm T f ψ)
    rw [f.att_onF]
    exact (comparison_liftPath T f φ ψ hψ x.1 (K.att_isLoop x.2)).symm

theorem comparison_bdry2 c :
    bdry2 (uCover Y (f.onV T.root)) (chain2 (comparison T f φ ψ hψ) c) =
      chain1 (comparison T f φ ψ hψ) (bdry2 (cover T φ) c) :=
  bdry2_chain2 (comparison T f φ ψ hψ) c

/-- For the receiving group pi1(Y), the compatibility triangle is an identity.
This gives the genuine comparison without an extra mathematical assumption. -/
def canonicalReceiver :=
  (pi1Map f T.root).comp (SpanningTree.presToPi1 T)

/-! Geometric images of exact marked relative boundaries. -/

theorem comparison_pathChain g {a b : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a b) :
    chain1 (comparison T f φ ψ hψ) (pathChain (liftPath T φ p g)) =
      pathChain (uLiftPath (mapPath f p) (receiverVertex T f ψ g a)) := by
  change Finsupp.mapDomain (comparison T f φ ψ hψ).onE
    (pathChain (liftPath T φ p g)) = _
  erw [← pathChain_map]
  exact congrArg pathChain (comparison_liftPath T f φ ψ hψ g hp)

variable {I : Type u}

/-- The translated marked paths in the actual path-class universal cover of Y. -/
def geometricMarkedChainMap (p : I → Loop K T.root) :
    ((G × I) →₀ ℤ) →ₗ[ℤ] ((uCover Y (f.onV T.root)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => pathChain
    (uLiftPath (mapPath f (p x.2).1) (receiverVertex T f ψ x.1 T.root))

theorem comparison_markedChainMap (p : I → Loop K T.root) c :
    chain1 (comparison T f φ ψ hψ) (markedChainMap T φ (fun i => (p i).1) c) =
      geometricMarkedChainMap T f ψ p c := by
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd => simp_all
  | single x n =>
    obtain ⟨g, i⟩ := x
    erw [markedChainMap_single, map_smul, comparison_pathChain T f φ ψ hψ g (p i).2,
      geometricMarkedChainMap, Finsupp.linearCombination_single]

variable [Fintype I] [DecidableEq (NonTree T)] in
/-- The coordinate condition alone gives a genuine two-chain with exactly the
specified translated marked boundary in the geometric universal cover. The
receiver compatibility is explicit; injectivity is not inferred from it. -/
theorem comparison_relative_boundary p
    γ c
    (hc : ∀ z : NonTree T, cellCoefficient z.1 (bdry2 (cover T φ) c) =
      ∑ i, γ i * coefficientMap T φ (fox z (pathWord T (p i).1))) :
    bdry2 (uCover Y (f.onV T.root)) (chain2 (comparison T f φ ψ hψ) c) =
      geometricMarkedChainMap T f ψ p ((cellCoordinates I).symm γ) := by
  erw [comparison_bdry2, bdry2_eq_markedChain_of_coordinates T φ p γ c hc]
  exact comparison_markedChainMap T f φ ψ hψ p _

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Comb

section

open MonoidAlgebra

/-! ### The Cockcroft property: the topological definition and the Fox one agree -/

variable {α J : Type u} [Fintype J] [DecidableEq J] (ρ : J → FreeGroup α) in
/-- **The augmentation of the coordinates is the pushforward to the base.**  Summing the
coefficients of a cellular two-chain of the cover over a fibre is the same as augmenting its
coordinate vector. -/
theorem augQ_coords v j :
    augQ (relSub ρ) (coords (relSub ρ) J v j) = Finsupp.mapDomain Prod.snd v j := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
      rw [map_add, Finsupp.mapDomain_add]
      simp only [Finsupp.add_apply, Pi.add_apply, map_add] at *
      rw [hv, hw]
  | single qj n =>
      obtain ⟨q, j₀⟩ := qj
      rw [coords_single, Finsupp.mapDomain_single]
      by_cases h : j = j₀
      · subst h
        simp
      · rw [Pi.single_eq_of_ne h, Finsupp.single_apply, if_neg (Ne.symm h), map_zero]

/-! ### The condition "the inclusion is zero on `π₂`" in cellular and in Fox coordinates -/

variable {α : Type u} {J : Type u} {Nsub : Subgroup (FreeGroup α)} [Nsub.Normal] {Q : Type u}
  [Group Q] {K : Type u} in
/-- The same statement in Fox coordinates: the image of a coefficient vector vanishes iff
each coefficient dies in the group ring of the next stage. -/
theorem mapDomain_mapRange_eq_zero_iff (Φ : (FreeGroup α ⧸ Nsub) →* Q) (g : J → K)
    (hg : Function.Injective g) v :
    Finsupp.mapDomain g
        (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _) v) = 0 ↔
      ∀ j, MonoidAlgebra.mapDomainRingHom ℤ Φ (v j) = 0 := by
  constructor
  · intro h j
    have h0 : Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _) v = 0 := by
      refine Finsupp.mapDomain_injective hg ?_
      rw [h, Finsupp.mapDomain_zero]
    have := congrArg (fun w : J →₀ MonoidAlgebra ℤ Q => w j) h0
    exact this
  · intro h
    have h0 : Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _) v = 0 := by
      refine Finsupp.ext fun j => ?_
      exact h j
    rw [h0, Finsupp.mapDomain_zero]

end

/-! Exact coefficient recovery from distinct first edges of actual lifted
marking paths. -/

theorem pathChain_apply_zero_of_edge_absent {E : Type u} p
    (e : E) (hp : ∀ b ∈ p, b.1 ≠ e) : pathChain p e = 0 := by
  induction p with
  | nil => simp
  | cons b p ih =>
      have hb := hp b (List.mem_cons_self ..)
      have ht := fun c hc => hp c (List.mem_cons_of_mem b hc)
      rw [pathChain_cons, Finsupp.add_apply, ih ht]
      cases b.2 <;> simp [hb]

section
variable {X : Complex2.{u}} {a : X.V}

theorem liftedPathChain_apply_zero_of_edge_absent
    v {p : List (X.E × Bool)} {b : X.V}
    (hp : IsPath X.src X.tgt p (endV v) b) (e : UE X a)
    (he : ∀ c ∈ p, c.1 ≠ e.1.2) : pathChain (uLiftPath p v) e = 0 := by
  apply pathChain_apply_zero_of_edge_absent
  intro c hc hce
  have hm : (c.1.1.2, c.2) ∈ p := by
    rw [← map_uLiftPath p v b hp]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  exact he _ hm (congrArg (fun e : UE X a => e.1.2) hce)

variable {I J : Type u} (b : X.V) (edge : I → X.E) (tail : I → List (X.E × Bool))
  (hp : ∀ i, IsPath X.src X.tgt ((edge i, true) :: tail i) b b) (v : J → UV X a)
  (hv : ∀ j, endV (v j) = b)

include hp in
theorem markedFirstEdge_src i : X.src (edge i) = b := (hp i).1.symm

def liftedMarkedFirstEdge (j : J) (i : I) : UE X a :=
  ⟨(v j, edge i), (hv j).trans (markedFirstEdge_src b edge tail hp i).symm⟩

theorem liftedMarkedFirstEdge_injective (he : Function.Injective edge)
    (hv' : Function.Injective v) :
    Function.Injective fun x : J × I => liftedMarkedFirstEdge b edge tail hp v hv x.1 x.2 := fun x y hxy => Prod.ext (hv' (congrArg (fun e : UE X a => e.1.1) hxy))
    (he (congrArg (fun e : UE X a => e.1.2) hxy))

/-- No occurrence later in any marking contributes to the distinguished
lifted first-edge coefficient, regardless of its sheet. -/
theorem liftedMarking_first_coefficient
    (he : Function.Injective edge) (hv' : Function.Injective v)
    (ht : ∀ i k c, c ∈ tail k → c.1 ≠ edge i) j k i l :
    pathChain (uLiftPath ((edge l, true) :: tail l) (v k))
      (liftedMarkedFirstEdge b edge tail hp v hv j i) =
        if (k, l) = (j, i) then 1 else 0 := by
  have hstart :=
    (hv k).trans (markedFirstEdge_src b edge tail hp l).symm
  have hrest : IsPath X.src X.tgt (tail l) (endV (extend (edge l, true) (v k))) b := by
    rw [endV_extend hstart]
    exact (hp l).2
  have hzero := liftedPathChain_apply_zero_of_edge_absent (extend (edge l, true) (v k))
    hrest (liftedMarkedFirstEdge b edge tail hp v hv j i) (ht i l)
  rw [uLiftPath_cons, liftGerm_true, pathChain_cons]
  simp only [↓reduceIte, Finsupp.add_apply, hzero, add_zero]
  have hinj := liftedMarkedFirstEdge_injective b edge tail hp v hv he hv'
  change Finsupp.single (liftedMarkedFirstEdge b edge tail hp v hv k l) 1
    (liftedMarkedFirstEdge b edge tail hp v hv j i) = _
  have hsame :
      liftedMarkedFirstEdge b edge tail hp v hv k l =
        liftedMarkedFirstEdge b edge tail hp v hv j i ↔ (k, l) = (j, i) :=
    ⟨@hinj (k, l) (j, i),
      fun h => congrArg (fun x : J × I => liftedMarkedFirstEdge b edge tail hp v hv x.1 x.2) h⟩
  simp only [Finsupp.single_apply, hsame]

def liftedMarkingChainMap : ((J × I) →₀ ℤ) →ₗ[ℤ] (UE X a →₀ ℤ) :=
  Finsupp.linearCombination ℤ
    fun x => pathChain (uLiftPath ((edge x.2, true) :: tail x.2) (v x.1))

/-- This recovers the original finite coefficient function, with no
augmentation or sum over sheets. -/
theorem liftedMarkingChainMap_coefficient
    (he : Function.Injective edge) (hv' : Function.Injective v)
    (ht : ∀ i k c, c ∈ tail k → c.1 ≠ edge i)
    c j i :
    liftedMarkingChainMap edge tail v c (liftedMarkedFirstEdge b edge tail hp v hv j i) =
      c (j, i) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]
  | single x n =>
      rw [liftedMarkingChainMap, Finsupp.linearCombination_single, Finsupp.smul_apply,
        liftedMarking_first_coefficient b edge tail hp v hv he hv' ht]
      by_cases h : x = (j, i) <;> simp [h]

include hp hv in
theorem liftedMarkingChainMap_injective
    (he : Function.Injective edge) (hv' : Function.Injective v)
    (ht : ∀ i k c, c ∈ tail k → c.1 ≠ edge i) :
    Function.Injective (liftedMarkingChainMap edge tail v) := by
  intro c d hcd
  ext x
  have h := congrArg (fun z : UE X a →₀ ℤ =>
    z (liftedMarkedFirstEdge b edge tail hp v hv x.1 x.2)) hcd
  simpa only [liftedMarkingChainMap_coefficient b edge tail hp v hv he hv' ht] using h

end

/-! A finitely supported chain can be split by incidence labels. -/

theorem finsupp_filter_of_constant_label {I : Type u} {J : Type v}
    (label : I → J) j (c : I →₀ ℤ) k
    (hc : ∀ i, c i ≠ 0 → label i = j) :
    c.filter fun i => label i = k = if j = k then c else 0 := by
  grind [Finsupp.filter_apply]

theorem supported_label_boundary {I : Type u} {J : Type v} {T : Type w}
    (d : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (labelI : I → T) (labelJ : J → T)
    (old : I → Prop)
    (hd : ∀ i, old i → ∀ j, d (Finsupp.single i 1) j ≠ 0 → labelJ j = labelI i)
    c (hc : ∀ i ∈ c.support, old i) k :
    d (c.filter fun i => labelI i = k) = (d c).filter fun j => labelJ j = k := by
  have hs i (hi : i ∈ c.support) :
      d ((Finsupp.single i (c i)).filter fun i => labelI i = k) =
        (d (Finsupp.single i (c i))).filter fun j => labelJ j = k := by
    have hm : ∀ j, d (Finsupp.single i (c i)) j ≠ 0 → labelJ j = labelI i := by
      intro j hj
      apply hd i (hc i hi) j
      intro hz
      apply hj
      have hsingle : Finsupp.single i (c i) = (c i) • Finsupp.single i 1 := by simp
      rw [hsingle, map_smul]
      simp [hz]
    rw [finsupp_filter_of_constant_label labelJ (labelI i) _ k hm]
    by_cases hik : labelI i = k
    · rw [Finsupp.filter_single_of_pos (fun i => labelI i = k) hik, if_pos hik]
    · rw [Finsupp.filter_single_of_neg (fun i => labelI i = k) hik, if_neg hik, map_zero]
  calc
    d (c.filter fun i => labelI i = k) =
        d ((∑ i ∈ c.support, Finsupp.single i (c i)).filter fun i => labelI i = k) := by
          rw [show (∑ i ∈ c.support, Finsupp.single i (c i)) = c from c.sum_single]
    _ = ∑ i ∈ c.support,
        d ((Finsupp.single i (c i)).filter fun i => labelI i = k) := by
          rw [Finsupp.filter_sum, map_sum]
    _ = ∑ i ∈ c.support,
        (d (Finsupp.single i (c i))).filter fun j => labelJ j = k :=
          Finset.sum_congr rfl hs
    _ = (d c).filter fun j => labelJ j = k := by
          rw [← Finsupp.filter_sum, ← map_sum]
          rw [show (∑ i ∈ c.support, Finsupp.single i (c i)) = c from c.sum_single]

theorem finsupp_sum_label_filters {I : Type u} {J : Type v}
    (label : I → J) (c : I →₀ ℤ) :
    ∑ j ∈ c.support.image label, c.filter fun i => label i = j = c := by
  ext i
  by_cases hi : c i = 0
  · simp [Finsupp.filter_apply, hi]
  · have hm : label i ∈ c.support.image label :=
      Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩
    simp only [Finsupp.finset_sum_apply, Finsupp.filter_apply]
    rw [Finset.sum_eq_single (label i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · exact fun h => False.elim (h hm)

section
variable {X : Complex2.{u}}

/-! Integral chain witnesses for edge-path homotopies in arbitrary cellular two-complexes. -/

theorem pathChain_revPath (p : List (X.E × Bool)) :
    pathChain (revPath p) = -pathChain p := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [revPath_cons, pathChain_append, ih, pathChain_cons]
    obtain ⟨e, b⟩ := e
    cases b <;> simp [revGerm, pathChain_cons]

/-- An elementary path cancellation has an explicit cellular two-chain witness. -/
theorem Cancels.exists_boundary {p q : List (X.E × Bool)} (h : Cancels X p q) :
    ∃ c : X.F →₀ ℤ, bdry2 X c = pathChain p - pathChain q := by
  rcases h with ⟨l, r, e, rfl, rfl⟩ | ⟨l, r, f, rfl, rfl⟩
  · refine ⟨0, ?_⟩
    obtain ⟨e, b⟩ := e
    cases b <;> simp [pathChain_append, pathChain_cons, revGerm]
  · refine ⟨Finsupp.single f 1, ?_⟩
    simp [bdry2_single, pathChain_append]

/-- Homotopic paths differ by the boundary of a finitely supported integral two-chain. -/
theorem Htpy.exists_boundary {a b : X.V} {p q : List (X.E × Bool)}
    (h : Htpy X a b p q) :
    ∃ c : X.F →₀ ℤ, bdry2 X c = pathChain p - pathChain q := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @tail q r h hstep ih =>
    obtain ⟨c, hc⟩ := ih
    have hs : ∃ d : X.F →₀ ℤ, bdry2 X d = pathChain q - pathChain r := by
      rcases hstep with hs | hs
      · exact hs.2.2.exists_boundary
      · obtain ⟨d, hd⟩ := hs.2.2.exists_boundary
        exact ⟨-d, by simp_all⟩
    obtain ⟨d, hd⟩ := hs
    refine ⟨c + d, ?_⟩
    simp_all

end

section
variable (X : Complex2.{u})

/-- Edge chains modulo actual finite face boundaries. -/
abbrev EdgeBoundaryQuotient := (X.E →₀ ℤ) ⧸ LinearMap.range (bdry2 X)

/-- The chain of a based loop, in the actual cellular boundary quotient. -/
def loopBoundaryClass a :
    Pi1 X a →* Multiplicative (EdgeBoundaryQuotient X) where
  toFun := Quotient.lift (fun p : Loop X a =>
    Multiplicative.ofAdd (Submodule.Quotient.mk (pathChain p.val))) (by
      intro p q h
      apply congrArg Multiplicative.ofAdd
      apply (Submodule.Quotient.eq _).mpr
      exact h.exists_boundary)
  map_one' := rfl
  map_mul' g h := by
    induction g using Quotient.inductionOn with
    | h p =>
      induction h using Quotient.inductionOn with
      | h q =>
        change Multiplicative.ofAdd (Submodule.Quotient.mk (pathChain (p.val ++ q.val))) = _
        rw [pathChain_append, Submodule.Quotient.mk_add]
        rfl

/-- A commutator loop has a genuine finite integral face filling. -/
theorem loop_bounds_of_mem_commutator a p
    (hp : Pi1.mk p ∈ commutator (Pi1 X a)) :
    ∃ d : X.F →₀ ℤ, bdry2 X d = pathChain p.val := by
  have hz := Abelianization.commutator_subset_ker (loopBoundaryClass X a) hp
  change Multiplicative.ofAdd (Submodule.Quotient.mk (pathChain p.val)) = 1 at hz
  simp_all

/-- Actual loop fillings give actual finite one-cycle fillings in a connected complex. -/
theorem oneCycle_filling_of_loop_fillings a (hX : IsConnected X)
    (hloop : ∀ p : Loop X a, ∃ d : X.F →₀ ℤ, bdry2 X d = pathChain p.val)
    c (hc : bdry1 X c = 0) :
    ∃ d : X.F →₀ ℤ, bdry2 X d = c := by
  choose p hp using hX a
  have hface e : ∃ y : X.F →₀ ℤ,
      bdry2 X y = Finsupp.single e 1 + pathChain (p (X.src e)) -
        pathChain (p (X.tgt e)) := by
    let l := p (X.src e) ++ [(e, true)] ++ revPath (p (X.tgt e))
    have hl :=
      ((hp _).append (show IsPath X.src X.tgt [(e, true)] (X.src e) (X.tgt e)
        from ⟨rfl, rfl⟩)).append (isPath_revPath (hp _))
    obtain ⟨y, hy⟩ := hloop ⟨l, hl⟩
    refine ⟨y, ?_⟩
    simpa [l, pathChain_append, pathChain_cons, pathChain_revPath,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hy
  choose f hf using hface
  let s :=
    Finsupp.linearCombination ℤ fun v => pathChain (p v)
  let t := Finsupp.linearCombination ℤ f
  have hs v : s (Finsupp.single v 1) = pathChain (p v) := by simp [s]
  have ht z : bdry2 X (t z) = z - s (bdry1 X z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]; abel
    | single e n =>
      erw [Finsupp.linearCombination_single, map_smul, hf, bdry1_single,
        map_smul, map_sub, hs, hs, smul_sub, smul_add, smul_sub]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  exact ⟨t c, by rw [ht, hc, map_zero, sub_zero]⟩

/-- Perfect fundamental group kills every actual finite one-cycle. -/
theorem oneCycle_filling_of_perfect_pi1 a (hX : IsConnected X)
    (hperfect : commutator (Pi1 X a) = ⊤)
    c (hc : bdry1 X c = 0) :
    ∃ d : X.F →₀ ℤ, bdry2 X d = c := by
  apply oneCycle_filling_of_loop_fillings X a hX _ c hc
  intro p
  exact loop_bounds_of_mem_commutator X a p (by simp_all)

end

section
variable {X Y : Complex2.{u}} (a : X.V) (f : Hom X Y)

/-! Lifted finite chain witnesses for actual path homotopies and their cellular images. -/

/-- Projection of an actual lifted two-chain agrees with the ordinary cellular image. -/
theorem hurewicz_univLift_chain2 d :
    hurewicz Y (f.onV a) (chain2 (univLift X f a) d) =
      chain2 f (hurewicz X a d) := by
  change Finsupp.mapDomain (univProj Y (f.onV a)).onF
    (Finsupp.mapDomain (univLift X f a).onF d) =
      Finsupp.mapDomain f.onF (Finsupp.mapDomain (univProj X a).onF d)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- A homotopy lifts to a finite chain correction, whose cellular image has the exact boundary. -/
theorem exists_mapped_lifted_homotopy_chain {v : UV X a} {p q : List (X.E × Bool)} {b : X.V}
    (hp : IsPath X.src X.tgt p (endV v) b) (h : Htpy X (endV v) b p q) :
    ∃ d : (uCover X a).F →₀ ℤ,
      bdry2 (uCover Y (f.onV a)) (chain2 (univLift X f a) d) =
        pathChain (uLiftPath (mapPath f p) (univLiftV a f v)) -
          pathChain (uLiftPath (mapPath f q) (univLiftV a f v)) := by
  obtain ⟨d, hd⟩ := (htpy_uLiftPath hp h).exists_boundary
  refine ⟨d, ?_⟩
  rw [bdry2_chain2, hd, map_sub]
  have key r (hr : IsPath X.src X.tgt r (endV v) b) :
      chain1 (univLift X f a) (pathChain (uLiftPath r v)) =
        pathChain (uLiftPath (mapPath f r) (univLiftV a f v)) := by
    change Finsupp.mapDomain (univLift X f a).onE (pathChain _) = _
    rw [← pathChain_map]
    exact congrArg pathChain (uLiftPath_univLiftV a f r v b hr).symm
  rw [key p hp, key q (h.isPath hp)]

end

section
variable {P : Type u} [PartialOrder P]

/-! Finite one-cycle fillings when every component has trivial edge-path pi1. -/

/-- A componentwise path contraction gives actual finite cellular fillings.
Connectedness or finiteness of the whole poset is not required. -/
theorem order_oneCycle_filling_of_simplyConnected (hsc : SimplyConnected (orderCx P))
    c (hc : bdry1 (orderCx P) c = 0) :
    ∃ y : OrdTri P →₀ ℤ, bdry2 (orderCx P) y = c := by
  let r := fun v => Quotient.out (orderComponentLabel P v)
  have hr (e : OrdEdge P) : r e.1.1 = r e.1.2 :=
    congrArg Quotient.out (orderComponentLabel_eq_of_le e.2)
  have hreach v : Reach (orderCx P) (r v) v :=
    (orderComponentLabel_eq_iff ..).mp (Quotient.out_eq _)
  choose p hp using hreach
  have hface e : ∃ y : OrdTri P →₀ ℤ,
      bdry2 (orderCx P) y = Finsupp.single e 1 + pathChain (p e.1.1) -
        pathChain (p e.1.2) := by
    let l := p e.1.1 ++ [(e, true)] ++ revPath (p e.1.2)
    have hrev : IsPath (orderCx P).src (orderCx P).tgt (revPath (p e.1.2))
        e.1.2 (r e.1.1) := by
      rw [hr]
      exact isPath_revPath (hp e.1.2)
    have hl :=
      ((hp e.1.1).append (show IsPath (orderCx P).src (orderCx P).tgt
        [(e, true)] e.1.1 e.1.2 from ⟨rfl, rfl⟩)).append hrev
    obtain ⟨y, hy⟩ := (hsc _ l hl).exists_boundary
    refine ⟨y, ?_⟩
    simpa [l, pathChain_append, pathChain_cons, pathChain_revPath,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hy
  choose f hf using hface
  let s : (P →₀ ℤ) →ₗ[ℤ] (OrdEdge P →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun v => pathChain (p v)
  let t :=
    Finsupp.linearCombination ℤ f
  have hs v : s (Finsupp.single v 1) = pathChain (p v) := by
    simp [s]
  have ht (z : OrdEdge P →₀ ℤ) : bdry2 (orderCx P) (t z) =
      z - s (bdry1 (orderCx P) z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]; abel
    | single e n =>
      erw [Finsupp.linearCombination_single, map_smul, hf, bdry1_single,
        map_smul, map_sub, hs, hs, smul_sub, smul_add, smul_sub]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      simp only [orderCx]
      abel
  exact ⟨t c, by rw [ht, hc, map_zero, sub_zero]⟩

theorem nerve_oneCycle_filling_of_simplyConnected (hsc : SimplyConnected (orderCx P))
    c (hi : c ∈ Nerve.Inc P)
    (hd : Nerve.lengthProjection 2 c = c) (hc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc P, Nerve.bdry y = c := by
  have he : ordNerveChain1 (decodeOrdNerve1 c) = c := by
    simp_all [ordNerveChain1_decode]
  have hcyc :=
    (ordNerveChain1_cycle_iff _).mp (by rw [he]; exact hc)
  obtain ⟨y, hy⟩ := order_oneCycle_filling_of_simplyConnected hsc _ hcyc
  refine ⟨ordNerveChain2 y, ordNerveChain2_mem_inc y, ?_⟩
  rw [← ordNerveChain1_bdry2, hy, he]

end

variable {X : Complex2.{u}} {a : X.V} {I : Type u} (N : Subgroup (FreeGroup I)) [N.Normal]
  (p : I → Loop X a) (ψ : (FreeGroup I ⧸ N) →* Pi1 X a) (hψ : ∀ i, ψ (qof N i) = Pi1.mk (p i))

/-! Exact Fox expansion for a word of actual lifted loops. -/

def loopCoefficientVertex g :=
  deckV (ψ g) (UV.base X a)

theorem loopCoefficientVertex_end g :
    endV (loopCoefficientVertex N ψ g) = a := by
  rw [loopCoefficientVertex, endV_deckV, endV_base]

section

include hψ

theorem extendList_loopCoefficientVertex i g :
    extendList (p i).1 (loopCoefficientVertex N ψ g) =
      loopCoefficientVertex N ψ (g * qof N i) := by
  simp_all [loopCoefficientVertex, extendList_deckV, deckV_loop_base, deckV_mul]

theorem extendList_rev_loopCoefficientVertex i g :
    extendList (revPath (p i).1) (loopCoefficientVertex N ψ g) =
      loopCoefficientVertex N ψ (g * (qof N i)⁻¹) := by
  rw [loopCoefficientVertex, extendList_deckV]
  rw [← deckV_loop_base (⟨revPath (p i).1, isPath_revPath (p i).2⟩ : Loop X a)]
  change deckV (ψ g) (deckV ((Pi1.mk (p i))⁻¹) (UV.base X a)) = _
  rw [← hψ, ← map_inv, ← deckV_mul, ← map_mul]
  rfl

theorem lifted_loop_reverse_chain i g :
    pathChain (uLiftPath (revPath (p i).1) (loopCoefficientVertex N ψ g)) =
      -pathChain (uLiftPath (p i).1 (loopCoefficientVertex N ψ (g * (qof N i)⁻¹))) := by
  have hp : IsPath X.src X.tgt (p i).1
      (endV (loopCoefficientVertex N ψ (g * (qof N i)⁻¹))) a := by
    rw [loopCoefficientVertex_end]
    exact (p i).2
  have hl := isPath_uLiftPath (p i).1 (loopCoefficientVertex N ψ (g * (qof N i)⁻¹)) a hp
  have hcancel : (g * (qof N i)⁻¹) * qof N i = g := by group
  rw [extendList_loopCoefficientVertex N p ψ hψ, hcancel] at hl
  have hr := eq_uLiftPath_of_isPath _ _ _ (isPath_revPath hl)
  have hproj : mapPath (univProj X a)
      (uLiftPath (p i).1 (loopCoefficientVertex N ψ (g * (qof N i)⁻¹))) = (p i).1 :=
    map_uLiftPath (p i).1 _ a hp
  rw [mapPath_revPath, hproj] at hr
  rw [← hr, pathChain_revPath]

end

def loopCoefficientChainMap : ((FreeGroup I ⧸ N) × I →₀ ℤ) →ₗ[ℤ] (UE X a →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x =>
    pathChain (uLiftPath (p x.2).1 (loopCoefficientVertex N ψ x.1))

include hψ in
/-- Replace each formal generator edge by its actual lifted loop. Negative
letters contribute the reverse path at the preceding sheet, exactly as Fox
differentiation requires. -/
theorem loopCoefficientChainMap_liftPath l g :
    loopCoefficientChainMap N p ψ (pathChain (liftPath l g)) =
      pathChain (uLiftPath (wordPath p l) (loopCoefficientVertex N ψ g)) := by
  induction l generalizing g with
  | nil => simp [liftPath, wordPath_nil]
  | cons ib l ih =>
      obtain ⟨i, b⟩ := ib
      cases b with
      | true =>
          have hp : IsPath X.src X.tgt (p i).1 (endV (loopCoefficientVertex N ψ g)) a := by
            rw [loopCoefficientVertex_end]
            exact (p i).2
          rw [liftPath_cons_true, pathChain_cons, wordPath_cons, germLoopPath_pos,
            uLiftPath_append _ _ _ a hp, pathChain_append,
            extendList_loopCoefficientVertex N p ψ hψ, map_add, ih]
          simp only [↓reduceIte, loopCoefficientChainMap,
            Finsupp.linearCombination_single, one_smul]
      | false =>
          have hp : IsPath X.src X.tgt (revPath (p i).1)
              (endV (loopCoefficientVertex N ψ g)) a := by
            rw [loopCoefficientVertex_end]
            exact isPath_revPath (p i).2
          rw [liftPath_cons_false, pathChain_cons, wordPath_cons, germLoopPath_neg,
            uLiftPath_append _ _ _ a hp, pathChain_append,
            extendList_rev_loopCoefficientVertex N p ψ hψ, map_add, ih,
            lifted_loop_reverse_chain N p ψ hψ]
          simp only [Bool.false_eq_true, ↓reduceIte, map_neg,
            loopCoefficientChainMap, Finsupp.linearCombination_single, one_smul]

variable [Fintype I] [DecidableEq I] in
include hψ in
/-- The full coefficient vector is the projected Fox gradient of the word;
the result keeps each individual translated generator-loop chain. -/
theorem lifted_wordPath_fox l :
    pathChain (uLiftPath (wordPath p l) (UV.base X a)) =
      loopCoefficientChainMap N p ψ
        ((coords N I).symm (fun i => proj N (fox i (FreeGroup.mk l)))) := by
  have hcoords : coords N I (pathChain (liftPath (Nsub := N) l 1)) =
      fun i => proj N (fox i (FreeGroup.mk l)) := by
    simpa only [show (MonoidAlgebra.single (1 : FreeGroup I ⧸ N) (1 : ℤ)) = 1 from rfl,
      one_mul] using coords_pathChain_liftPath (Nsub := N) l 1
  grind [LinearEquiv.symm_apply_apply, loopCoefficientChainMap_liftPath, loopCoefficientVertex, deckV_one]

end FiniteChains.Comb
