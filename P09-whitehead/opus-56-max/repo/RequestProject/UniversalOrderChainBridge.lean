module

public import RequestProject.OrderNerveTwoComplex
public import RequestProject.GenusLoops

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! Ordinary punctured cube boundaries inside the actual truncated-cell face poset. -/
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}

def OldPuncturedBoundary f t :=
  {c : TruncatedCell A // c < Sum.inl t ∧ c ≠ Sum.inl f}

instance (f t : QOld A) : PartialOrder (OldPuncturedBoundary f t) := Subtype.partialOrder _

def boundaryOldCell {f t : QOld A} (ht : t.1.sgn ≠ 0)
    (c : OldPuncturedBoundary f t) : QOld A := by
  rcases c with ⟨c, hc⟩
  cases c with
  | inl d => exact d
  | inr σ => exact False.elim (ht hc.1.le.2)

omit [Fintype V] in
theorem boundaryOldCell_eq {f t : QOld A} ht
    (c : OldPuncturedBoundary f t) : c.1 = Sum.inl (boundaryOldCell ht c) := by
  rcases c with ⟨c, hc⟩
  cases c with
  | inl d => rfl
  | inr σ => exact False.elim (ht hc.1.le.2)

def ordinaryBoundaryToCoordinate {f t : QOld A} (ht : t.1.sgn ≠ 0)
    j b (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1))
    (c : OldPuncturedBoundary f t) : PuncturedCubeFace (qCubeToCoordinate t.1) j b := by
  let d := boundaryOldCell ht c
  have hd := boundaryOldCell_eq ht c
  have hle : d.1 ≤ t.1 := by
    have h := c.2.1.le
    aesop
  refine ⟨qCubeToCoordinate d.1, (qCubeToCoordinate_face_iff d.1 t.1).mp hle, ?_, ?_⟩
  · intro he
    have hdt  := Subtype.ext
      (qCubeCoordinateEquiv.injective (Subtype.ext he))
    grind
  · intro he
    have hdf  := Subtype.ext
      (qCubeCoordinateEquiv.injective (Subtype.ext (he.trans hf.symm)))
    grind

def coordinateBoundaryToOrdinary {f t : QOld A} (ht : t.1.sgn ≠ 0)
    j b (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1))
    (c : PuncturedCubeFace (qCubeToCoordinate t.1) j b) : OldPuncturedBoundary f t := by
  have hs : freeSet c.1 ⊆ t.1.spx := by
    grind [freeSet, qCubeToCoordinate, CoordinateFace]
  let d : QCube A := coordinateToQCube ⟨c.1, isSimplex_subset A hs t.1.isSimplex⟩
  have hd : qCubeToCoordinate d = c.1 := coordinateToQCube_toCoordinate _
  have hdt : d ≤ t.1 := (qCubeToCoordinate_face_iff d t.1).mpr (hd ▸ c.2.1)
  have hold : ¬ (d.spx = ∅ ∧ d.sgn = 0) := by
    intro hh
    exact ht (qCube_sgn_zero_of_face hdt hh.2)
  let w : QOld A := ⟨d, hold⟩
  refine ⟨Sum.inl w, lt_of_le_of_ne hdt ?_, ?_⟩
  · grind
  · grind

theorem coordinateBoundaryToOrdinary_coordinate {f t : QOld A} ht
    j b (hf : qCubeToCoordinate f.1 = coordinateFix j b _)
    (c : PuncturedCubeFace (qCubeToCoordinate t.1) j b) :
    qCubeToCoordinate (boundaryOldCell ht (coordinateBoundaryToOrdinary ht j b hf c)).1 = c.1 :=
  coordinateToQCube_toCoordinate _

/-- The actual boundary of a cube away from the cut corner has exactly the ordinary
coordinate faces, with their actual incidence order. -/
def ordinaryTruncatedBoundaryOrderIso {f t : QOld A} (ht : t.1.sgn ≠ 0)
    j b (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1)) :
    OldPuncturedBoundary f t ≃o PuncturedCubeFace (qCubeToCoordinate t.1) j b where
  toFun := ordinaryBoundaryToCoordinate ht j b hf
  invFun := coordinateBoundaryToOrdinary ht j b hf
  left_inv c := by
    apply Subtype.ext
    rw [boundaryOldCell_eq ht _, boundaryOldCell_eq ht c]
    apply congrArg Sum.inl
    apply Subtype.ext
    apply qCubeCoordinateEquiv.injective
    grind [coordinateBoundaryToOrdinary_coordinate, ordinaryBoundaryToCoordinate, qCubeCoordinateEquiv]
  right_inv c := by
    apply Subtype.ext
    apply coordinateBoundaryToOrdinary_coordinate
  map_rel_iff' := by
    intro c d
    change CoordinateFace (qCubeToCoordinate _)
      (qCubeToCoordinate _) ↔ c.1 ≤ d.1
    rw [boundaryOldCell_eq ht c, boundaryOldCell_eq ht d]
    exact (qCubeToCoordinate_face_iff _ _).symm

theorem ordinaryTruncatedBoundary_connected {f t : QOld A} (ht : t.1.sgn ≠ 0)
    j b (hb : b ≠ CubeCoord.free)
    (htj : qCubeToCoordinate t.1 j = CubeCoord.free)
    (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1)) :
    IsConnected (orderCx (OldPuncturedBoundary f t)) :=
  isConnected_orderCx_of_orderIso (ordinaryTruncatedBoundaryOrderIso ht j b hf)
    (ordinary_puncturedCubeBoundary_connected _ j b hb htj)

theorem ordinaryTruncatedBoundary_simplyConnected {f t : QOld A} (ht : t.1.sgn ≠ 0)
    j b (hb : b ≠ CubeCoord.free)
    (htj : qCubeToCoordinate t.1 j = CubeCoord.free)
    (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1)) :
    SimplyConnected (orderCx (OldPuncturedBoundary f t)) :=
  simplyConnected_orderCx_of_orderIso (ordinaryTruncatedBoundaryOrderIso ht j b hf)
    (ordinary_puncturedCubeBoundary_simplyConnected _ j b hb htj)

theorem exists_facet_coordinates_of_inc  (f t : QOld A)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    ∃ j : V, ∃ b : CubeCoord, b ≠ CubeCoord.free ∧
      qCubeToCoordinate t.1 j = CubeCoord.free ∧
      qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1) := by
  classical
  obtain ⟨j, hj, _, he⟩ := mem_cofaces.mp (by
    grind [spineInc] : qCubeToCoordinate t.1 ∈ cofaces L (qCubeToCoordinate f.1))
  refine ⟨j, qCubeToCoordinate f.1 j, hj, ?_, ?_⟩
  · simp_all
  simp_all [coordinateFix]

theorem ordinaryTruncatedBoundary_connected_of_inc  {f t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    IsConnected (orderCx (OldPuncturedBoundary f t)) := by
  grind [exists_facet_coordinates_of_inc, ordinaryTruncatedBoundary_connected]

def swappedBoundaryOrderIso f t :
    {x : TruncatedCell A // x ≠ Sum.inl f ∧ x < Sum.inl t} ≃o OldPuncturedBoundary f t where
  toFun x := ⟨x.1, x.2.2, x.2.1⟩
  invFun x := ⟨x.1, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intros; rfl

theorem ordinaryTruncatedBoundary_connectedIn  {f t}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    ConnectedIn fun x : TruncatedCell A => x ≠ Sum.inl f ∧ x < Sum.inl t := by
  apply connectedIn_of_isConnected
  exact isConnected_orderCx_of_orderIso (swappedBoundaryOrderIso f t)
    (ordinaryTruncatedBoundary_connected_of_inc ht hi)

theorem ordinaryTruncatedBoundary_simplyConnectedIn {L : ASC V} {f t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    SimplyConnectedIn (fun x : TruncatedCell A => x ≠ Sum.inl f ∧ x < Sum.inl t) := by
  refine simplyConnectedIn_of_simplyConnected (isConnected_orderCx_of_orderIso (swappedBoundaryOrderIso f t)
    (ordinaryTruncatedBoundary_connected_of_inc ht hi)) ?_
  exact simplyConnected_orderCx_of_orderIso (swappedBoundaryOrderIso f t)
    (by
      grind [exists_facet_coordinates_of_inc, ordinaryTruncatedBoundary_simplyConnected])

/-! Coordinate restriction and extension on a positive three-cube's retained boundary. -/
omit [Fintype V] in
theorem retainedBoundary_coordinate_outside (t : QOld A) (ht : t.1.sgn = 0)
    (c : RetainedProperBoundary t) {v} (hv : v ∉ t.1.spx) :
    qCubeToCoordinate c.1.1 v = CubeCoord.pos := by
  have hc  := fun h => hv (c.2.le.1 h)
  have hs  := (c.2.le.2 v hv).trans (congrFun ht v)
  simp_all [qCubeToCoordinate]

def positiveBoundaryRestriction (t : QOld A) (ht : t.1.sgn = 0)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : RetainedProperBoundary t) :
    VertexPuncturedCube := by
  let f : Cube (Fin 3) := fun i => qCubeToCoordinate c.1.1 (e i).1
  refine ⟨f, ?_, ?_⟩
  · intro he
    exact c.2.ne (Subtype.ext (qCubeCoordinateEquiv.injective (Subtype.ext (by
      funext v
      by_cases hv : v ∈ t.1.spx
      · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
        have hh := congrFun he i
        grind [qCubeToCoordinate]
      · rw [retainedBoundary_coordinate_outside t ht c hv]
        simp_all [qCubeToCoordinate] : qCubeToCoordinate c.1.1 = qCubeToCoordinate t.1))))
  · intro he
    apply (by
      intro he
      have hspx : c.1.1.spx = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hh := congrFun he v
        simp_all [qCubeToCoordinate]
      have hs : c.1.1.sgn = 0 := by
        funext v
        have hh := qCubeToCoordinate_parity c.1.1 v
        simp_all
      grind : qCubeToCoordinate c.1.1 ≠ (fun _ => CubeCoord.pos))
    funext v
    by_cases hv : v ∈ t.1.spx
    · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      have hh := congrFun he i
      grind
    grind [retainedBoundary_coordinate_outside]

def extendPositiveCoordinates (t : QOld A)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : Cube (Fin 3)) : Cube V :=
  fun v => if hv : v ∈ t.1.spx then c (e.symm ⟨v, hv⟩) else CubeCoord.pos

omit [Fintype V] in
theorem extendPositiveCoordinates_inside (t : QOld A)
    e c i :
    extendPositiveCoordinates t e c (e i).1 = c i := by
  simp [extendPositiveCoordinates]

def positiveBoundaryExtension (t : QOld A) (ht : t.1.sgn = 0)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : VertexPuncturedCube) :
    RetainedProperBoundary t := by
  classical
  let f := extendPositiveCoordinates t e c.1
  have hsub : freeSet f ⊆ t.1.spx := by
    intro v hv
    by_contra hn
    have hh := mem_freeSet.mp hv
    grind [extendPositiveCoordinates]
  let d : QCube A := coordinateToQCube ⟨f, isSimplex_subset A hsub t.1.isSimplex⟩
  have hd : qCubeToCoordinate d = f := coordinateToQCube_toCoordinate _
  have hdt : d ≤ t.1 := by
    apply (qCubeToCoordinate_face_iff d t.1).mpr
    intro v
    rw [hd, qCubeToCoordinate_sgn_zero t.1 ht]
    grind [extendPositiveCoordinates, posCube]
  have hold : ¬ (d.spx = ∅ ∧ d.sgn = 0) := by
    intro hh
    apply c.2.2
    funext i
    have hi := extendPositiveCoordinates_inside t e c.1 i
    change f _ = c.1 i at hi
    rw [← hd] at hi
    simp_all [qCubeToCoordinate]
  let w : QOld A := ⟨d, hold⟩
  refine ⟨w, lt_of_le_of_ne hdt ?_⟩
  intro he
  apply c.2.1
  funext i
  have hi := extendPositiveCoordinates_inside t e c.1 i
  change f (e i).1 = c.1 i at hi
  rw [← hd] at hi
  have hraw : d = t.1 := congrArg Subtype.val he
  rw [hraw] at hi
  rw [← hi]
  simp [qCubeToCoordinate, (e i).2]

theorem positiveBoundaryExtension_coordinates (t : QOld A) ht
    e c :
    qCubeToCoordinate (positiveBoundaryExtension t ht e c).1.1 =
      extendPositiveCoordinates t e c.1 := coordinateToQCube_toCoordinate _

def positiveBoundaryOrderIso (t : QOld A) (ht : t.1.sgn = 0)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) :
    RetainedProperBoundary t ≃o VertexPuncturedCube where
  toFun := positiveBoundaryRestriction t ht e
  invFun := positiveBoundaryExtension t ht e
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    apply qCubeCoordinateEquiv.injective
    apply Subtype.ext
    funext v
    change qCubeToCoordinate _ v = qCubeToCoordinate c.1.1 v
    rw [positiveBoundaryExtension_coordinates]
    grind [retainedBoundary_coordinate_outside, extendPositiveCoordinates, positiveBoundaryRestriction]
  right_inv c := by
    apply Subtype.ext
    funext i
    change qCubeToCoordinate _ _ = c.1 i
    rw [positiveBoundaryExtension_coordinates, extendPositiveCoordinates_inside]
  map_rel_iff' := by
    intro c d
    change CoordinateFace (positiveBoundaryRestriction t ht e c).1
      (positiveBoundaryRestriction t ht e d).1 ↔ c.1.1 ≤ d.1.1
    rw [qCubeToCoordinate_face_iff]
    constructor
    · intro h v
      by_cases hv : v ∈ t.1.spx
      · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
        have hiv  := congrArg Subtype.val hi
        aesop
      grind [retainedBoundary_coordinate_outside]
    · intro h i
      aesop

def positiveThreeCubeCoordinates (t : QOld A) (hcard : t.1.spx.card = 3) :
    Fin 3 ≃ {v : V // v ∈ t.1.spx} :=
  (Fintype.equivFinOfCardEq (by simpa using hcard)).symm

theorem positiveRetainedBoundary_simplyConnected (t : QOld A)
    (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    SimplyConnected (orderCx (RetainedProperBoundary t)) :=
  simplyConnected_orderCx_of_orderIso
    (positiveBoundaryOrderIso t ht (positiveThreeCubeCoordinates t hcard))
    vertexPuncturedCube_simplyConnected

theorem positiveRetainedBoundary_connected (t : QOld A)
    (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    IsConnected (orderCx (RetainedProperBoundary t)) :=
  isConnected_orderCx_of_orderIso
    (positiveBoundaryOrderIso t ht (positiveThreeCubeCoordinates t hcard))
    vertexPuncturedCube_connected

theorem positiveCutPuncturedBoundary_connected (t : QOld A)
    hne (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    IsConnected (orderCx (CutPuncturedBoundary t hne)) :=
  by grind [cutPuncturedBoundary_connected_of_retained, positiveRetainedBoundary_connected]

def swappedCutBoundaryOrderIso t hne :
    {x : TruncatedCell A // x ≠ Sum.inr (fullCutCell t hne) ∧ x < Sum.inl t} ≃o
      CutPuncturedBoundary t hne where
  toFun x := ⟨x.1, x.2.2, x.2.1⟩
  invFun x := ⟨x.1, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intros; rfl

theorem positiveCutPuncturedBoundary_connectedIn t
    hne (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    ConnectedIn fun x : TruncatedCell A =>
      x ≠ Sum.inr (fullCutCell t hne) ∧ x < Sum.inl t := by
  apply connectedIn_of_isConnected
  exact isConnected_orderCx_of_orderIso (swappedCutBoundaryOrderIso t hne)
    (positiveCutPuncturedBoundary_connected t hne ht hcard)

theorem positiveCutPuncturedBoundary_simplyConnectedIn (t : QOld A)
    (hne : t.1.spx.Nonempty) (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    SimplyConnectedIn (fun x : TruncatedCell A =>
      x ≠ Sum.inr (fullCutCell t hne) ∧ x < Sum.inl t) := by
  refine simplyConnectedIn_of_simplyConnected (isConnected_orderCx_of_orderIso (swappedCutBoundaryOrderIso t hne)
    (positiveCutPuncturedBoundary_connected t hne ht hcard)) ?_
  exact simplyConnected_orderCx_of_orderIso (swappedCutBoundaryOrderIso t hne)
    (by grind [cutPuncturedBoundary_simplyConnected_of_retained, positiveRetainedBoundary_simplyConnected])

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! Base-cycle generation in the genuine path-class universal-cover cells. -/
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] [Nonempty X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! Genuine universal-cover two-cycle generation in the quotient chamber model. -/
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] [Nonempty X] {att : NeSpx A →o X}

def InQBase (q : Qpos A X att) : Prop := ∃ x : X, qNew   x = q

omit [Fintype V] [Nonempty X] in
theorem inQBase_zProj {z : Zpos A X _ att} (hz : InZBase z) :
    InQBase (zProj z) := by
  cases z with
  | inl p => exact hz.elim
  | inr wx => exact ⟨wx.2, rfl⟩

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! The quotient is an unmixed union of its actual old cells and the inserted-base star. -/
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

def InQOld : Qpos A X att → Prop
  | .inl _ => True
  | .inr _ => False

def InQBaseStar : Qpos A X att → Prop
  | .inl c => c.1.sgn = 0
  | .inr _ => True

omit [DecidableEq V] in
theorem inQBase_in_star {p : Qpos A X att} (hp : InQBase p) : InQBaseStar p := by
  obtain ⟨x, rfl⟩ := hp
  trivial

theorem qOld_baseStar_unmixed (p r : Qpos A X att) (h : p ≤ r) :
    InQOld p ∧ InQOld r ∨ InQBaseStar p ∧ InQBaseStar r := by
  cases p with
  | inl c =>
    cases r with
    | inl d => simp [InQOld]
    | inr y => trivial
  | inr x =>
    cases r with
    | inl d => exact Or.inr ⟨trivial, h.1⟩
    | inr y => simp [InQBaseStar]

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! The actual lifted inserted base covers the original base poset. -/
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

def qBaseOrderIso : {q : Qpos A X att // InQBase q} ≃o X where
  toFun q := Classical.choose q.2
  invFun x := ⟨qNew x, ⟨x, rfl⟩⟩
  left_inv q := Subtype.ext (Classical.choose_spec q.2)
  right_inv x := Sum.inr.inj (Classical.choose_spec (show InQBase _ from ⟨x, rfl⟩))
  map_rel_iff' {q r} := by
    have h : qNew   (Classical.choose q.2) ≤
        qNew  (att := att) (Classical.choose r.2) ↔ q.1 ≤ r.1 := by
      grind
    exact h

abbrev QLiftedBase a :=
  {p : UOrder (Qpos A X att) a // InQBase (uOrderEnd p)}

def qBaseCoverEnd (a : Qpos A X att) (p : QLiftedBase a) : X :=
  qBaseOrderIso ⟨uOrderEnd p.1, p.2⟩

omit [Fintype V] in
theorem qBaseCoverEnd_isPosetCover (a : Qpos A X att)
    (hc : IsConnected (orderCx (Qpos A X att))) : IsPosetCover (qBaseCoverEnd a) := by
  let S : Set (Qpos A X att) := {q | InQBase q}
  exact (IsPosetCover.restriction _ S
    (uOrderEnd_isPosetCover hc)).postcomp_orderIso qBaseOrderIso

omit [Fintype V] in
theorem qBaseCoverEnd_spec (a : Qpos A X att) p :
    qNew (qBaseCoverEnd a p) = uOrderEnd p.1 := Classical.choose_spec p.2

/-! Each actual lifted base component is simply connected, proved from the
genuine covering and the proved injection of the base fundamental group. -/
omit [Fintype V] in
theorem qBaseCover_path_projection a
    hc
    l :
    mapPath (orderCxMap _ qNew_monotone)
      (mapPath (orderCxMap _ (qBaseCoverEnd_isPosetCover a hc).mono) l) =
    mapPath (orderCxMap _ uOrderEnd_monotone)
      (mapPath (orderCxMap (Subtype.val : QLiftedBase a → UOrder (Qpos A X att) a)
        fun _ _ h => h) l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [mapPath, List.map_cons] at ih ⊢
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (qBaseCoverEnd_spec a e.1.1.1) (qBaseCoverEnd_spec a e.1.1.2)
    · rfl

/-! Actual quotient cycles are generated modulo genuine three-boundaries by
deck translates of genuine universal-cover cycles of the chosen base. -/
def qLiftedBaseTriangleMap a :
    OrdTri (QLiftedBase a) → OrdTri (UOrder (Qpos A X att) a) :=
  fun t => ⟨(t.1.1.1, t.1.2.1.1, t.1.2.2.1), t.2⟩

def qLiftedBaseFaceMap (a : Qpos A X att) :
    OrdTri (QLiftedBase a) → UF (orderCx (Qpos A X att)) a :=
  uOrderFace ∘ qLiftedBaseTriangleMap a

theorem qpos_isConnected_of_zpos
    (hconn : IsConnected (orderCx (Zpos A X (IsGamma A) att))) :
    IsConnected (orderCx (Qpos A X att)) := by
  intro q r
  obtain ⟨v, hv⟩ := zProj_surjective   (att := att) q
  obtain ⟨w, hw⟩ := zProj_surjective   (att := att) r
  obtain ⟨l, hl⟩ := hconn v w
  let p := orderCxMap (zProj   (att := att)) zProj_monotone
  have h := isPath_mapPath p hl
  aesop

omit [Fintype V] in
theorem exists_qCover_base_cycle_preimage {a : Qpos A X att}
    (c : UF (orderCx (Qpos A X att)) a →₀ ℤ)
    (hs : ∀ t ∈ c.support, InQBase t.1.2.1.1 ∧ InQBase t.1.2.1.2.1 ∧
      InQBase t.1.2.1.2.2)
    (hc : Comb.bdry2 (uCover (orderCx (Qpos A X att)) a) c = 0) :
    ∃ d : OrdTri _ →₀ ℤ,
      Comb.bdry2 (orderCx _) d = 0 ∧
      Finsupp.mapDomain (qLiftedBaseFaceMap a) d = c := by
  classical
  obtain ⟨e, ⟨he, hecyc⟩, _⟩ := exists_unique_uOrder_cycle c hc
  have he' : Finsupp.mapDomain uOrderFace e = c := he
  let S : Set (UOrder _ a) := {p | InQBase (uOrderEnd p)}
  have hes : ∀ t ∈ e.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
    intro t ht
    have ht' : uOrderFace t ∈ c.support := by
      erw [← he', Finsupp.mapDomain_support_of_injective uOrderFace_injective]
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    exact hs _ ht'
  obtain ⟨d, hd, hdcyc⟩ := exists_ordSubposet_cycle S e hes hecyc
  refine ⟨d, hdcyc, ?_⟩
  erw [Finsupp.mapDomain_comp]
  change Finsupp.mapDomain uOrderFace (chain2 (ordSubposetIncl S) d) = c
  grind

variable [Nonempty X]

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! The actual intersection cover is a cover of the original attaching simplex poset. -/
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

abbrev QPositiveOld := {p : Qpos A X att // InQOld p ∧ InQBaseStar p}

def qPositiveOldSimplex (p : QPositiveOld (att := att)) : NeSpx A := by
  rcases p with ⟨p, hp⟩
  cases p with
  | inl c =>
    exact ⟨c.1.spx, Finset.nonempty_iff_ne_empty.mpr fun h => c.2 ⟨h, hp.2⟩, c.1.isSimplex⟩
  | inr x => exact False.elim hp.1

def qPositiveOldPoint (s : NeSpx A) : QPositiveOld (att := att) :=
  ⟨Sum.inl (posQCube s), trivial, rfl⟩

def qPositiveOldOrderIso : QPositiveOld (att := att) ≃o NeSpx A where
  toFun := qPositiveOldSimplex
  invFun := qPositiveOldPoint
  left_inv p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | inl c =>
      apply Subtype.ext
      apply congrArg Sum.inl
      apply Subtype.ext
      apply QCube.ext'
      · rfl
      · intro v _
        exact (congrFun hp.2 v).symm
    | inr x => exact False.elim hp.1
  right_inv s := rfl
  map_rel_iff' := by
    rintro ⟨p, hp⟩ ⟨r, hr⟩
    cases p with
    | inr x => exact False.elim hp.1
    | inl c =>
      cases r with
      | inr x => exact False.elim hr.1
      | inl d =>
        constructor
        · intro h
          refine ⟨h, ?_⟩
          intro v _
          exact (congrFun hp.2 v).trans (congrFun hr.2 v).symm
        · exact fun h => h.1

abbrev QLiftedAttaching a :=
  {p : UOrder (Qpos A X att) a // InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p)}

def qAttachingCoverEnd (a : Qpos A X att) (p : QLiftedAttaching a) : NeSpx A :=
  qPositiveOldSimplex ⟨uOrderEnd p.1, p.2⟩

variable [Fintype V]

/-- The cycles extracted by the old/star gluing lie on an actual covering of
the original attaching locus; no abstract surface identification is assumed. -/
theorem qAttachingCoverEnd_isPosetCover x (hx : IsConnected (orderCx X)) :
    IsPosetCover (qAttachingCoverEnd (qNew  (att := att) x)) := by
  letI : Nonempty X := ⟨x⟩
  exact ((uOrderEnd_isPosetCover (qpos_isConnected_of_zpos (zpos_isConnected hx) : IsConnected (orderCx (Qpos A X att)))).restriction
    (f := _)
    {p | _}).postcomp_orderIso qPositiveOldOrderIso

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! The whole base star retracts down onto the actual inserted base. -/
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

abbrev QBaseStar := {p : Qpos A X att // InQBaseStar p}

def qBaseStarToBase : QBaseStar (att := att) → X
  | ⟨.inl c, hp⟩ => att (qPositiveOldSimplex ⟨.inl c, trivial, hp⟩)
  | ⟨.inr x, _⟩ => x

def qBaseStarRetraction (p : QBaseStar (att := att)) : Qpos A X att :=
  qNew (qBaseStarToBase p)

theorem qBaseStarRetraction_monotone : Monotone (qBaseStarRetraction (att := att)) :=
  qNew_monotone.comp (by
    rintro ⟨p, hp⟩ ⟨r, hr⟩ h
    cases p with
    | inl c =>
      cases r with
      | inl d => exact att.monotone h.1
      | inr y => trivial
    | inr x =>
      cases r with
      | inl d =>
        obtain ⟨_, hn, hh⟩ := h
        exact hh
      | inr y => exact h)

theorem qBaseStarRetraction_le (p : QBaseStar (att := att)) :
    qBaseStarRetraction p ≤ p.1 := by
  rcases p with ⟨p, hp⟩
  cases p with
  | inl c =>
    exact ⟨hp, Finset.nonempty_iff_ne_empty.mpr fun h => c.2 ⟨h, hp⟩, le_refl _⟩
  | inr x => rfl

omit [DecidableEq V] in
theorem qBaseStarRetraction_mem_base (p : QBaseStar (att := att)) :
    InQBase (qBaseStarRetraction p) := ⟨qBaseStarToBase p, rfl⟩

omit [DecidableEq V] in
@[simp] theorem qBaseStarRetraction_new x :
    qBaseStarRetraction (att := att) ⟨qNew x, trivial⟩ = qNew x := rfl

/-! Lift the actual downward star retraction in the chosen universal-cover sheet. -/
abbrev QLiftedBaseStar a :=
  {p : UOrder (Qpos A X att) a // InQBaseStar (uOrderEnd p)}

def qBaseIntoStar (a : Qpos A X att) (p : QLiftedBase a) : QLiftedBaseStar a :=
  ⟨p.1, inQBase_in_star p.2⟩

variable (a : Qpos A X att) (hc : IsConnected (orderCx (Qpos A X att)))

def qLiftedStarRetraction (p : QLiftedBaseStar a) : QLiftedBase a :=
  ⟨(uOrderEnd_isPosetCover hc).lowerMapLift Subtype.val
    (fun p : QLiftedBaseStar a => qBaseStarRetraction ⟨uOrderEnd p.1, p.2⟩)
    (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) p, by
      rw [((uOrderEnd_isPosetCover hc).lowerMapLift_spec Subtype.val
        _
        _ p).2]
      exact qBaseStarRetraction_mem_base _⟩

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb Nerve
/-! Genuine quotient universal-cover generation in the full homogeneous nerve. -/
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

theorem qUniversal_generatesDegreeIn_base (x : X) (hx : IsConnected (orderCx X)) :
    GeneratesDegreeIn (fun _ : UOrder (Qpos A X att) (qNew x) => True)
      (fun p => InQBase (uOrderEnd p)) 3 := by
  letI : Nonempty X := ⟨x⟩
  let a : Zpos A X _ att := zNew ⟨1, isGamma_one⟩ x
  let S : Set (UOrder (Qpos A X att) (qNew x)) := {p | InQBase (uOrderEnd p)}
  intro c hc hd hcyc
  let z := decodeOrdNerve2 c
  have hz : ordNerveChain2 z = c := by
    erw [ordNerveChain2_decode (incOn_le_inc _ hc), hd]
  have hzc : Comb.bdry2 (orderCx (UOrder (Qpos A X att) (qNew x))) z = 0 :=
    (ordNerveChain2_cycle_iff z).mp (by erw [hz]; exact hcyc)
  have hgen := (by
    classical
    let p := orderCxMap (zProj   (att := att)) zProj_monotone
    have hp : IsCovering p := isCovering_orderCxMap_zProj
    obtain ⟨d, ⟨hd, hdc⟩, _⟩ := exists_unique_cycle_lift_of_covering hp a (chain2 uOrderHom z) ((uOrderHom_cycle_iff z).mpr hzc)
    obtain ⟨c, hc, hcc, y, he⟩ := (by
      classical
      obtain ⟨d, ⟨hd, hdc⟩, _⟩ := exists_unique_uOrder_cycle d hdc
      obtain ⟨c, hc, hcc, y, he⟩ := exists_cover_base_cellular_cycle
        (uOrderEnd_isPosetCover (zpos_isConnected hx)) d hdc
      refine ⟨Finsupp.mapDomain uOrderFace c, ?_, ?_, Finsupp.mapDomain uOrderTet y, ?_⟩
      · intro t ht
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
        have hb := (Finsupp.mem_supported ℤ c).mp hc hs
        exact hb
      · exact (uOrderHom_cycle_iff c).mpr hcc
      · have h := congrArg (chain2 uOrderHom) he
        erw [hd, map_add, uOrderHom_ordBoundary3] at h
        exact h : ∃ c : UF (orderCx (Zpos A X (IsGamma A) att)) a →₀ ℤ,
        (∀ t ∈ c.support, InZBase t.1.2.1.1 ∧ InZBase t.1.2.1.2.1 ∧
          InZBase t.1.2.1.2.2) ∧
        Comb.bdry2 (uCover (orderCx (Zpos A X (IsGamma A) att)) a) c = 0 ∧
        ∃ y : UOrdTet (Zpos A X (IsGamma A) att) a →₀ ℤ, d = c + uOrdBoundary3 y)
    refine ⟨Finsupp.mapDomain (@univLiftF _
      _ a p) c, ?_, ?_,
      Finsupp.mapDomain (uOrdTetMap zProj zProj_monotone a) y, ?_⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
      obtain ⟨h₀, h₁, h₂⟩ := hc s hs
      exact ⟨inQBase_zProj h₀, inQBase_zProj h₁, inQBase_zProj h₂⟩
    · exact (univLift_cycle_iff_of_covering hp a c).mpr hcc
    · have h := congrArg (chain2 (univLift _ p a)) he
      rw [hd, map_add, univLift_uOrdBoundary3] at h
      exact h : ∃ c : UF (orderCx (Qpos A X att)) (zProj a) →₀ ℤ,
      (∀ t ∈ c.support, InQBase t.1.2.1.1 ∧ InQBase t.1.2.1.2.1 ∧
        InQBase t.1.2.1.2.2) ∧
      Comb.bdry2 (uCover (orderCx (Qpos A X att)) (zProj a)) c = 0 ∧
      ∃ y : UOrdTet (Qpos A X att) (zProj a) →₀ ℤ, (chain2 uOrderHom z) = c + uOrdBoundary3 y)
  simp only [a, zProj_zNew] at hgen
  obtain ⟨d, hds, hdc, y, he⟩ := hgen
  obtain ⟨b, hbc, hbd⟩ := exists_qCover_base_cycle_preimage d hds hdc
  change (OrdTri S →₀ ℤ) at b
  have hbcN  :=
    (ordNerveChain2_cycle_iff  b).mpr hbc
  obtain ⟨v, hv⟩ := exists_uOrder_three_chain y
  have hbd' : chain2 uOrderHom (chain2 (ordSubposetIncl S) b) = d := by
    change Finsupp.mapDomain uOrderFace (Finsupp.mapDomain (ordSubposetIncl S).onF b) = d
    erw [← Finsupp.mapDomain_comp]
    exact hbd
  let b' : OrdTri _ →₀ ℤ :=
    chain2 (ordSubposetIncl S) b
  have hb' : chain2 uOrderHom b' = d := hbd'
  have hze : z = b' + ordBoundary3 v := by
    apply uOrderHom_chain2_injective
    erw [map_add, hb', uOrderHom_ordBoundary3, hv]
    exact he
  refine ⟨cmap Subtype.val (ordNerveChain2 b),
    cmap_val_mem_incOn _ (ordNerveChain2_mem_inc b), ordNerveChain3 v, ?_, ?_, ?_⟩
  · simpa only [cmap_id] using cmap_mem_incOn_of_maps (f := id) monotone_id
      (fun _ => True.intro) (ordNerveChain3_mem_inc v)
  · erw [← cmap_bdry, hbcN, map_zero]
  · erw [← hz, hze, map_add, ordNerveChain2_ordBoundary3]
    congr 1
    exact ordNerveChain2_chain2 Subtype.val monotone_subtypeVal b

/-! Every one-cycle of the actual lifted base star has a finite filling there. -/
theorem qLiftedBaseStar_oneCycle_filling (a : Qpos A X att)
    (hc : IsConnected (orderCx (Qpos A X att)))
    (c : Ch (QLiftedBaseStar a)) (hi : c ∈ Inc _)
    (hd : lengthProjection 2 c = c) (hcyc : Nerve.bdry c = 0) :
    ∃ y ∈ Inc (QLiftedBaseStar a), Nerve.bdry y = c :=
  filling_of_lower_composite _ _
    (show Monotone (qLiftedStarRetraction a hc) from fun p r h => (uOrderEnd_isPosetCover hc).lowerMapLift_monotone Subtype.val
        (fun p  => qBaseStarRetraction ⟨uOrderEnd p.1, p.2⟩)
        monotone_subtypeVal (fun _ _ h => qBaseStarRetraction_monotone (uOrderEnd_monotone h))
        (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) h) (show Monotone (qBaseIntoStar a) from fun _ _ h => h)
    (fun p => ((uOrderEnd_isPosetCover hc).lowerMapLift_spec Subtype.val
        _
        (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) p).1) 2
    (nerve_oneCycle_filling_of_simplyConnected (by
      let beta := orderCxMap _ (qBaseCoverEnd_isPosetCover a hc).mono
      let incl := orderCxMap (Subtype.val : QLiftedBase a → _)
        (fun _ _ h => h)
      let proj := orderCxMap (uOrderEnd  (a := a)) uOrderEnd_monotone
      intro b p hp
      have hq : Htpy _ (qNew  (att := att) (qBaseCoverEnd  a b))
          (qNew  (att := att) (qBaseCoverEnd  a b))
          (mapPath (orderCxMap (qNew   (att := att)) qNew_monotone)
            (mapPath beta p)) [] := by
        erw [qBaseCover_path_projection a hc, qBaseCoverEnd_spec]
        exact (mapPath_htpy proj (uOrder_complex_simplyConnected  
        b.1 _ (isPath_mapPath incl hp)))
      let l : Loop _ (qBaseCoverEnd (X := X) a b) := ⟨mapPath beta p, isPath_mapPath beta hp⟩
      obtain ⟨m, _, hmap, hpm⟩ := lift_htpy (isCovering_orderCxMap (qBaseCoverEnd_isPosetCover a hc)) hp (Quotient.exact (by
        apply pi1Map_qNew_injective  (att := att) _
        exact Quotient.sound hq : Pi1.mk l = 1))
      have hm  := List.map_eq_nil_iff.mp hmap
      grind))
    c hi hd hcyc

/-! Actual relative degree-two vanishing for the old/attaching pair in the Q cover. -/
/-- An old two-chain whose boundary is on the attaching locus is an attaching
two-chain modulo an old three-boundary, with exactly the same boundary.
In particular, the original chain is not assumed to be an absolute cycle. -/
theorem qUniversal_old_relative_filling (x : X) (hx : IsConnected (orderCx X))
    (z : Ch (UOrder (Qpos A X att) (qNew x)))
    (hz : z ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (hd : lengthProjection 3 z = z)
    (hdz : Nerve.bdry z ∈ IncOn
      (fun p => InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p))) :
    ∃ t ∈ IncOn (fun p => InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p)),
      lengthProjection 3 t = t ∧ Nerve.bdry t = Nerve.bdry z ∧
      ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
        lengthProjection 4 y = y ∧ z = t + Nerve.bdry y := relative_filling_intersection_of_ambient 
    (fun _ _ => True.intro) (fun _ _ => True.intro)
    (fun a b hab _ _ => qOld_baseStar_unmixed _ _ (uOrderEnd_monotone hab))
    (by
    intro c hc hdc hcyc
    obtain ⟨b, hb, y, hy, hbc, he⟩ := qUniversal_generatesDegreeIn_base x hx c hc hdc hcyc
    exact ⟨b, incOn_mono (fun _ h => inQBase_in_star h) hb, y, hy, hbc, he⟩) (by
      letI : Nonempty X := ⟨x⟩
      have hc : IsConnected (orderCx (Qpos A X att)) :=
        qpos_isConnected_of_zpos (zpos_isConnected hx)
      apply fillsDegreeIn_of_subtype
      · obtain ⟨p, hp⟩ := (uOrderEnd_isPosetCover (a := qNew x) hc).surj (qNew x) <;> grind [qNew, InQBaseStar]
      grind [qLiftedBaseStar_oneCycle_filling]) z hz hd
    (incOn_mono (fun _ h => h.2) hdz)

/-! Relative old-cell fillings with the prescribed boundary in the actual attaching cover. -/
/-- A relative old two-chain is replaced by a two-chain on the genuine
attaching cover, with its prescribed boundary there. No zero-boundary input
is imposed on the original chain. -/
theorem qUniversal_old_relative_chain_from_attaching (x : X)
    (hx : IsConnected (orderCx X)) (σ : NeSpx A)
    (z : Ch (UOrder (Qpos A X att) (qNew x)))
    (hz : z ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (hd : lengthProjection 3 z = z)
    (b : Ch (QLiftedAttaching (qNew (A := A) (att := att) x))) (hb : b ∈ Inc _)
    (hbz : Nerve.bdry z = cmap Subtype.val b) :
    ∃ c : Ch (QLiftedAttaching (qNew (A := A) (att := att) x)),
      c ∈ Inc _ ∧ lengthProjection 3 c = c ∧ Nerve.bdry c = b ∧
      ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
        lengthProjection 4 y = y ∧ z = cmap Subtype.val c + Nerve.bdry y := by
  letI : Nonempty X := ⟨x⟩
  let J := fun p : UOrder (Qpos A X att) (qNew x) =>
    InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p)
  have hnonempty : ∃ p, J p := by
    obtain ⟨p, hp⟩ := (uOrderEnd_isPosetCover (a := qNew x) (qpos_isConnected_of_zpos (zpos_isConnected hx))).surj
      (Sum.inl (posQCube σ))
    refine ⟨p, ?_⟩
    change _ ∧ _
    rw [hp]
    exact ⟨trivial, rfl⟩
  obtain ⟨t, ht, htd, hdt, y, hy, hyd, he⟩ :=
    qUniversal_old_relative_filling x hx z hz hd (by
    rw [hbz]
    exact cmap_val_mem_incOn J hb)
  obtain ⟨c, hc, hct⟩ := exists_preimage_of_mem_incOn J ht
  refine ⟨c, hc, ?_, ?_, y, hy, hyd, ?_⟩
  · apply cmap_val_injective J hnonempty
    rw [← lengthProjection_cmap, hct, htd]
  · apply cmap_val_injective J hnonempty
    rw [cmap_bdry, hct, hdt, hbz]
  aesop

end FiniteChains.Davis
namespace FiniteChains.Davis
open Comb Nerve
/-! An explicit contraction of the actual seven-cell intersection path. -/
abbrev VertexIntersection :=
  {c : VertexPuncturedCube // vertexPunctureLeft c ∧ vertexPunctureRight c}

def vertexIntersectionPoint (i : Fin 7) : VertexIntersection :=
  ⟨vertexIntersectionCell i, vertexIntersectionCell_mem i⟩

theorem vertexIntersectionPoint_injective : Function.Injective vertexIntersectionPoint := fun i j h => (by decide : Function.Injective vertexIntersectionCoordinates) (congrArg (fun c  => c.1.1) h)

theorem vertexIntersectionPoint_surjective : Function.Surjective vertexIntersectionPoint := by
  intro c
  obtain ⟨i, hi⟩ := vertexIntersection_classify c.1 c.2 <;> aesop

def vertexIntersectionIndex (c : VertexIntersection) : Fin 7 :=
  Classical.choose (vertexIntersectionPoint_surjective c)

@[simp] theorem vertexIntersectionIndex_point (i : Fin 7) :
    vertexIntersectionIndex (vertexIntersectionPoint i) = i :=
  vertexIntersectionPoint_injective (Classical.choose_spec (vertexIntersectionPoint_surjective (vertexIntersectionPoint i)))

def vertexIntersectionLowerIndex : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 3, 2]
def vertexIntersectionUpperIndex : Fin 7 → Fin 7 := ![0, 1, 1, 4, 4, 4, 1]

def vertexIntersectionLower (c : VertexIntersection) : VertexIntersection :=
  vertexIntersectionPoint (vertexIntersectionLowerIndex (vertexIntersectionIndex c))

def vertexIntersectionUpper (c : VertexIntersection) : VertexIntersection :=
  vertexIntersectionPoint (vertexIntersectionUpperIndex (vertexIntersectionIndex c))

@[simp] theorem vertexIntersectionLower_point (i : Fin 7) :
    vertexIntersectionLower (vertexIntersectionPoint i) =
      vertexIntersectionPoint (vertexIntersectionLowerIndex i) := by
  simp [vertexIntersectionLower]

@[simp] theorem vertexIntersectionUpper_point (i : Fin 7) :
    vertexIntersectionUpper (vertexIntersectionPoint i) =
      vertexIntersectionPoint (vertexIntersectionUpperIndex i) := by
  simp [vertexIntersectionUpper]

theorem vertexIntersectionPoint_zero_le_upper (c : VertexIntersection) :
    vertexIntersectionPoint 0 ≤ vertexIntersectionUpper c := by
  have h : ∀ i , CoordinateFace (vertexIntersectionCoordinates 0)
      (vertexIntersectionCoordinates (vertexIntersectionUpperIndex i)) := by unfold CoordinateFace; decide
  aesop

/-! Augmented acyclicity of the actual punctured three-cube boundary. -/

open RACG Mirror
/-! Actual augmented fillings on the boundary after its cut facet is removed. -/
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}

theorem positiveRetainedBoundary_acyclic (t : QOld A)
    (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    ∀ c ∈ Inc (RetainedProperBoundary t), Nerve.bdry c = 0 →
      ∃ y ∈ Inc (RetainedProperBoundary t), Nerve.bdry y = c :=
  exists_bdry_eq_of_cycle_of_orderIso
    (positiveBoundaryOrderIso t ht (positiveThreeCubeCoordinates t hcard))
    (by
      intro c hc hcyc
      obtain ⟨y, hy, hdy⟩ := (acyclicIn_union_of_unmixed (fun c => ⟨fun _ => vertexPuncture_cover c, fun _ => trivial⟩)
          (fun c d h _ _ => vertexPuncture_unmixed c d h)
          (by
            apply acyclicIn_of_subtype _ ⟨vertexPunctureLeftPole.1, vertexPunctureLeftPole.2⟩
            intro c hc hcyc
            exact exists_bdry_eq_of_cycle vertexPunctureLeftProjection vertexPunctureLeftPole
              vertexPunctureLeftProjection_monotone vertexPunctureLeftProjection_le
              vertexPunctureLeftProjection_le_pole hc hcyc) (by
            apply acyclicIn_of_subtype _ ⟨vertexPunctureRightPole.1, vertexPunctureRightPole.2⟩
            intro c hc hcyc
            exact exists_bdry_eq_of_cycle vertexPunctureRightProjection vertexPunctureRightPole
              vertexPunctureRightProjection_monotone vertexPunctureRightProjection_le
              vertexPunctureRightProjection_le_pole hc hcyc)
          (by
            apply acyclicIn_of_subtype _ ⟨vertexIntersectionCell 0, vertexIntersectionCell_mem 0⟩
            intro c hc hcyc
            exact exists_bdry_eq_of_cycle_threeLeg vertexIntersectionLower vertexIntersectionUpper
              _ (by
                have h : ∀ i j ,
                    CoordinateFace (vertexIntersectionCoordinates i) (vertexIntersectionCoordinates j) →
                    CoordinateFace (vertexIntersectionCoordinates (vertexIntersectionLowerIndex i))
                      (vertexIntersectionCoordinates (vertexIntersectionLowerIndex j)) := by unfold CoordinateFace; decide
                intro c d hcd
                obtain ⟨i, rfl⟩ := vertexIntersectionPoint_surjective c
                obtain ⟨j, rfl⟩ := vertexIntersectionPoint_surjective d <;> aesop) (by
                have h : ∀ i j ,
                    CoordinateFace (vertexIntersectionCoordinates i) (vertexIntersectionCoordinates j) →
                    CoordinateFace (vertexIntersectionCoordinates (vertexIntersectionUpperIndex i))
                      (vertexIntersectionCoordinates (vertexIntersectionUpperIndex j)) := by unfold CoordinateFace; decide
                intro c d hcd
                obtain ⟨i, rfl⟩ := vertexIntersectionPoint_surjective c
                obtain ⟨j, rfl⟩ := vertexIntersectionPoint_surjective d <;> aesop)
              fun c => by
                have h : ∀ i , CoordinateFace
                    (vertexIntersectionCoordinates (vertexIntersectionLowerIndex i))
                    (vertexIntersectionCoordinates i) := by unfold CoordinateFace; decide
                obtain ⟨i, rfl⟩ := vertexIntersectionPoint_surjective c <;> aesop fun c => by
                have h : ∀ i , CoordinateFace
                    (vertexIntersectionCoordinates (vertexIntersectionLowerIndex i))
                    (vertexIntersectionCoordinates (vertexIntersectionUpperIndex i)) := by unfold CoordinateFace; decide
                aesop
              vertexIntersectionPoint_zero_le_upper c hc hcyc)) c (by
        simpa using
          cmap_mem_incOn_of_maps  monotone_id (fun _ => True.intro) hc) hcyc
      exact ⟨y, incOn_le_inc _ hy, hdy⟩)

/-- The order homotopy to the retained proper faces supplies the missing prism. -/
theorem positiveCutPuncturedBoundary_acyclic (t : QOld A)
    (hne : t.1.spx.Nonempty) (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    ∀ c ∈ Inc (CutPuncturedBoundary t hne), Nerve.bdry c = 0 →
      ∃ y ∈ Inc (CutPuncturedBoundary t hne), Nerve.bdry y = c := by
  let r := cutBoundaryRetraction t hne
  let s := cutBoundarySection t hne
  have hr := cutBoundaryRetraction_monotone t hne
  have hs := cutBoundarySection_monotone t hne
  intro c hc hcyc
  obtain ⟨y, hy, hdy⟩ := positiveRetainedBoundary_acyclic t ht hcard
    (cmap r c) (cmap_mem_inc_of_monotone hr hc)
    (by rw [← cmap_bdry, hcyc, map_zero])
  have hp := bdry_prism_add_prism_bdry id (s ∘ r) c
  rw [hcyc, map_zero, add_zero, cmap_id] at hp
  refine ⟨cmap s y - prism id (s ∘ r) c,
    AddSubgroup.sub_mem _ (cmap_mem_inc_of_monotone hs hy)
      (prism_mem_inc monotone_id (hs.comp hr)
        (cutBoundary_le_section_retraction t hne) hc), ?_⟩
  rw [map_sub, ← cmap_bdry, hdy, cmap_comp, hp]
  abel

end FiniteChains.Davis
section
/-! Convert genuine universal-cover cellular chains into lifted-order nerve chains.
The conversion preserves coefficients, boundaries, projection, and subposet support.

-/

namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P] {a : P}

/-- The actual cover edges, expressed in lifted-order nerve coordinates. -/
def universalNerveChain1 :
    (UE (orderCx P) a →₀ ℤ) →ₗ[ℤ] Nerve.Ch (UOrder P a) :=
  ordNerveChain1.comp (chain1 uOrderHomInv)

/-- The actual cover faces, expressed in lifted-order nerve coordinates. -/
def universalNerveChain2 :
    (UF (orderCx P) a →₀ ℤ) →ₗ[ℤ] Nerve.Ch (UOrder P a) :=
  ordNerveChain2.comp (chain2 uOrderHomInv)

theorem uOrderHomInv_edge_projection (e : UE (orderCx P) a) :
    (orderCxMap uOrderEnd uOrderEnd_monotone).onE (uOrderHomInv.onE e) = e.1.2 := congrArg (fun e  => e.1.2)
    (homInv_onE_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ e)

theorem uOrderHomInv_face_projection (t : UF (orderCx P) a) :
    (orderCxMap uOrderEnd uOrderEnd_monotone).onF (uOrderHomInv.onF t) = t.1.2 := congrArg (fun t  => t.1.2)
    (homInv_onF_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ t)

/-- This is an equality for arbitrary chains, including relative chains. -/
theorem universalNerveChain2_bdry (c : UF (orderCx P) a →₀ ℤ) :
    Nerve.bdry (universalNerveChain2 c) =
      universalNerveChain1 (Comb.bdry2 (uCover (orderCx P) a) c) := by
  change Nerve.bdry (ordNerveChain2 (chain2 uOrderHomInv c)) =
    ordNerveChain1 (chain1 uOrderHomInv _)
  rw [← ordNerveChain1_bdry2, bdry2_chain2]

theorem universalNerveChain2_lengthProjection (c : UF (orderCx P) a →₀ ℤ) :
    Nerve.lengthProjection 3 (universalNerveChain2 c) = universalNerveChain2 c :=
  ordNerveChain2_lengthProjection _

theorem universalNerveChain2_mem_inc (c : UF (orderCx P) a →₀ ℤ) :
    universalNerveChain2 c ∈ Nerve.Inc (UOrder P a) :=
  ordNerveChain2_mem_inc _

theorem universalNerveChain2_single (t : UF (orderCx P) a) (n : ℤ) :
    universalNerveChain2 (Finsupp.single t n) =
      n • FreeAbelianGroup.of [(uOrderHomInv.onF t).1.1,
        (uOrderHomInv.onF t).1.2.1, (uOrderHomInv.onF t).1.2.2] := by
  change ordNerveChain2 (Finsupp.mapDomain uOrderHomInv.onF _) = _
  simp [ordNerveChain2]

/-- A face whose projection lies in a subposet has all lifted vertices over that subposet. -/
theorem universalNerveChain2_single_mem_incOn (S : P → Prop)
    (t : UF (orderCx P) a) (n : ℤ) (ht : t.1.2 ∈ ordTriOn S) :
    universalNerveChain2 (Finsupp.single t n) ∈
      Nerve.IncOn (fun v => S (uOrderEnd v)) := by
  rw [universalNerveChain2_single]
  apply AddSubgroup.zsmul_mem
  apply Nerve.of_mem_incOn
  · grind
  · rw [← uOrderHomInv_face_projection t] at ht
    change S (uOrderEnd _) ∧
      S (uOrderEnd _) ∧
      S (uOrderEnd _) at ht
    all_goals grind

end FiniteChains.Comb

namespace FiniteChains.Davis
open RACG Mirror Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

/-- The relative attaching-chain theorem applied to the actual supported cellular chain
in the quotient's universal cover. Its boundary is prescribed through the exact
degree-one conversion; the original chain need not be a cycle. -/
theorem qUniversal_old_cellular_relative_chain_from_attaching (x : X)
    (hx : IsConnected (orderCx X)) (σ : NeSpx A)
    (z : UF (orderCx (Qpos A X att)) (qNew x) →₀ ℤ)
    (hz : ∀ t ∈ z.support, t.1.2 ∈ ordTriOn InQOld)
    (b : Ch (QLiftedAttaching (qNew (A := A) (att := att) x))) (hb : b ∈ Inc _)
    (hbz : universalNerveChain1 (Comb.bdry2 (uCover (orderCx (Qpos A X att)) (qNew x)) z) =
      cmap Subtype.val b) :
    ∃ c : Ch (QLiftedAttaching (qNew (A := A) (att := att) x)),
      c ∈ Inc _ ∧ lengthProjection 3 c = c ∧ Nerve.bdry c = b ∧
      ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
        lengthProjection 4 y = y ∧
          universalNerveChain2 z = cmap Subtype.val c + Nerve.bdry y := by
  apply qUniversal_old_relative_chain_from_attaching x hx σ _
    (by
      classical
      have he : z = ∑ t ∈ z.support, Finsupp.single t (z t) :=
        (Finsupp.sum_single z).symm
      rw [he, map_sum]
      apply AddSubgroup.sum_mem
      grind [universalNerveChain2_single_mem_incOn])
    (universalNerveChain2_lengthProjection z) b hb
  grind [universalNerveChain2_bdry]

end FiniteChains.Davis

end
