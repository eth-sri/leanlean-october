module

public import RequestProject.Retractions
public import RequestProject.Spines
public import RequestProject.StrictLink

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.Davis

section

open Comb

def vertexIntersectionCoordinates i :=
  ![![CubeCoord.free, .neg, .neg], ![CubeCoord.free, .neg, .free],
    ![CubeCoord.free, .neg, .pos], ![CubeCoord.free, .pos, .neg],
    ![CubeCoord.free, .free, .neg], ![CubeCoord.free, .pos, .free],
    ![CubeCoord.free, .free, .pos]] i

def vertexIntersectionCell (i : Fin 7) : VertexPuncturedCube :=
  ⟨vertexIntersectionCoordinates i, by fin_cases i <;> decide⟩

theorem vertexIntersectionCell_mem i :
    vertexPunctureLeft (vertexIntersectionCell i) ∧
      vertexPunctureRight (vertexIntersectionCell i) := by
  unfold vertexPunctureLeft vertexPunctureRight
  fin_cases i <;> decide

theorem vertexIntersection_classify c
    (hc : vertexPunctureLeft c ∧ vertexPunctureRight c) :
    ∃ i : Fin 7, c = vertexIntersectionCell i := by
  obtain ⟨h0, hne⟩ := (vertexPuncture_intersection_iff c).mp hc
  have hv : c.1 = ![CubeCoord.free, c.1 1, c.1 2] := by
    funext v
    fin_cases v <;> simp_all
  cases h1 : c.1 1 <;> cases h2 : c.1 2 <;> rw [h1, h2] at hv
  case free.free =>
    exact False.elim (c.2.1 (hv.trans (by decide)))
  case free.pos => exact ⟨6, Subtype.ext hv⟩
  case free.neg => exact ⟨4, Subtype.ext hv⟩
  case pos.free => exact ⟨5, Subtype.ext hv⟩
  case pos.pos => exact False.elim (hne (hv.trans (by decide)))
  case pos.neg => exact ⟨3, Subtype.ext hv⟩
  case neg.free => exact ⟨1, Subtype.ext hv⟩
  case neg.pos => exact ⟨2, Subtype.ext hv⟩
  case neg.neg => exact ⟨0, Subtype.ext hv⟩

def vertexIntersectionAdjacent i j :=
  CoordinateFace (vertexIntersectionCoordinates i) (vertexIntersectionCoordinates j) ∨
    CoordinateFace (vertexIntersectionCoordinates j) (vertexIntersectionCoordinates i)

instance (i j : Fin 7) : Decidable (vertexIntersectionAdjacent i j) := by
  unfold vertexIntersectionAdjacent CoordinateFace
  infer_instance

/-- A finite, kernel-checked reachability certificate for the seven actual intersection cells. -/
theorem vertexIntersection_links : ∀ i : Fin 7, ∃ j k : Fin 7,
    vertexIntersectionAdjacent i j ∧ vertexIntersectionAdjacent j k ∧
      vertexIntersectionAdjacent k 0 := by decide

theorem intersection_path_of_adjacent i j
    (h : vertexIntersectionAdjacent i j) :
    ∃ p, IsPath (orderCx VertexPuncturedCube).src (orderCx VertexPuncturedCube).tgt
      p (vertexIntersectionCell i) (vertexIntersectionCell j) ∧
      PathIn (fun c => vertexPunctureLeft c ∧ vertexPunctureRight c) p := by
  rcases h with h | h
  · exact ⟨[ordPos h], isPath_ordPos h,
      pathIn_cons ⟨vertexIntersectionCell_mem i, vertexIntersectionCell_mem j⟩ (pathIn_nil _)⟩
  · exact ⟨[ordNeg h], isPath_ordNeg h,
      pathIn_cons ⟨vertexIntersectionCell_mem j, vertexIntersectionCell_mem i⟩ (pathIn_nil _)⟩

theorem vertexPuncture_intersection_connected :
    ConnectedIn fun c : VertexPuncturedCube => vertexPunctureLeft c ∧ vertexPunctureRight c := by
  have reach i : ∃ p,
      IsPath (orderCx VertexPuncturedCube).src (orderCx VertexPuncturedCube).tgt
        p (vertexIntersectionCell i) (vertexIntersectionCell 0) ∧
      PathIn (fun c => vertexPunctureLeft c ∧ vertexPunctureRight c) p := by
    obtain ⟨j, k, hij, hjk, hk0⟩ := vertexIntersection_links i
    obtain ⟨p, hp, hpin⟩ := intersection_path_of_adjacent i j hij
    obtain ⟨r, hr, hrin⟩ := intersection_path_of_adjacent j k hjk
    obtain ⟨s, hs, hsin⟩ := intersection_path_of_adjacent k 0 hk0
    exact ⟨p ++ r ++ s, (hp.append hr).append hs,
      pathIn_append (pathIn_append hpin hrin) hsin⟩
  intro a b ha hb
  obtain ⟨i, rfl⟩ := vertexIntersection_classify a ha
  obtain ⟨j, rfl⟩ := vertexIntersection_classify b hb
  obtain ⟨p, hp, hpin⟩ := reach i
  obtain ⟨r, hr, hrin⟩ := reach j
  exact ⟨p ++ revPath r, hp.append (isPath_revPath hr),
    pathIn_append hpin (pathIn_revPath hrin)⟩

theorem vertexPuncturedCube_simplyConnected : SimplyConnected (orderCx VertexPuncturedCube) := by
  have hnull := htpy_nil_of_pathIn_union
    (fun c => ⟨fun _ => vertexPuncture_cover c, fun _ => trivial⟩)
    (fun c d h _ _ => vertexPuncture_unmixed c d h)
    (nullIn_of_simplyConnected vertexPunctureLeft_simplyConnected)
    (nullIn_of_simplyConnected vertexPunctureRight_simplyConnected)
    (connectedIn_of_isConnected vertexPunctureLeft_connected)
    (connectedIn_of_isConnected vertexPunctureRight_connected)
    vertexPuncture_intersection_connected (vertexIntersectionCell_mem 0)
  intro a p hp
  exact hnull a p trivial hp fun _ _ => ⟨trivial, trivial⟩

theorem vertexPuncturedCube_connected : IsConnected (orderCx VertexPuncturedCube) := by
  have reach c : ∃ p,
      IsPath (orderCx VertexPuncturedCube).src (orderCx VertexPuncturedCube).tgt
        p c (vertexIntersectionCell 0) := by
    rcases vertexPuncture_cover c with hc | hc
    · obtain ⟨p, hp, _⟩ := (connectedIn_of_isConnected vertexPunctureLeft_connected)
        c (vertexIntersectionCell 0) hc (vertexIntersectionCell_mem 0).1
      exact ⟨p, hp⟩
    · obtain ⟨p, hp, _⟩ := (connectedIn_of_isConnected vertexPunctureRight_connected)
        c (vertexIntersectionCell 0) hc (vertexIntersectionCell_mem 0).2
      exact ⟨p, hp⟩
  intro a b
  obtain ⟨p, hp⟩ := reach a
  obtain ⟨r, hr⟩ := reach b
  exact ⟨p ++ revPath r, hp.append (isPath_revPath hr)⟩

end

section

open Comb Nerve

/-! An explicit contraction of the actual seven-cell intersection path. -/

abbrev VertexIntersection :=
  {c : VertexPuncturedCube // vertexPunctureLeft c ∧ vertexPunctureRight c}

def vertexIntersectionPoint (i : Fin 7) : VertexIntersection :=
  ⟨vertexIntersectionCell i, vertexIntersectionCell_mem i⟩

theorem vertexIntersectionPoint_injective : Function.Injective vertexIntersectionPoint := by
  have hi : Function.Injective vertexIntersectionCoordinates := by decide
  intro i j h
  exact hi (congrArg (fun c : VertexIntersection => c.1.1) h)

theorem vertexIntersectionPoint_surjective : Function.Surjective vertexIntersectionPoint := by
  intro c
  obtain ⟨i, hi⟩ := vertexIntersection_classify c.1 c.2
  exact ⟨i, Subtype.ext hi.symm⟩

def vertexIntersectionIndex c :=
  Classical.choose (vertexIntersectionPoint_surjective c)

theorem vertexIntersectionPoint_index c :
    vertexIntersectionPoint (vertexIntersectionIndex c) = c :=
  Classical.choose_spec (vertexIntersectionPoint_surjective c)

@[simp] theorem vertexIntersectionIndex_point i :
    vertexIntersectionIndex (vertexIntersectionPoint i) = i :=
  vertexIntersectionPoint_injective (vertexIntersectionPoint_index (vertexIntersectionPoint i))

def vertexIntersectionLowerIndex : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 3, 2]

def vertexIntersectionUpperIndex : Fin 7 → Fin 7 := ![0, 1, 1, 4, 4, 4, 1]

def vertexIntersectionLower c :=
  vertexIntersectionPoint (vertexIntersectionLowerIndex (vertexIntersectionIndex c))

def vertexIntersectionUpper c :=
  vertexIntersectionPoint (vertexIntersectionUpperIndex (vertexIntersectionIndex c))

@[simp] theorem vertexIntersectionLower_point i :
    vertexIntersectionLower (vertexIntersectionPoint i) =
      vertexIntersectionPoint (vertexIntersectionLowerIndex i) := by
  simp [vertexIntersectionLower]

@[simp] theorem vertexIntersectionUpper_point i :
    vertexIntersectionUpper (vertexIntersectionPoint i) =
      vertexIntersectionPoint (vertexIntersectionUpperIndex i) := by
  simp [vertexIntersectionUpper]

theorem vertexIntersectionLower_monotone : Monotone vertexIntersectionLower := by
  have h : ∀ i j : Fin 7,
      CoordinateFace (vertexIntersectionCoordinates i) (vertexIntersectionCoordinates j) →
      CoordinateFace (vertexIntersectionCoordinates (vertexIntersectionLowerIndex i))
        (vertexIntersectionCoordinates (vertexIntersectionLowerIndex j)) := by unfold CoordinateFace; decide
  intro c d hcd
  obtain ⟨i, rfl⟩ := vertexIntersectionPoint_surjective c
  obtain ⟨j, rfl⟩ := vertexIntersectionPoint_surjective d
  rw [vertexIntersectionLower_point, vertexIntersectionLower_point]
  exact h i j hcd

theorem vertexIntersectionUpper_monotone : Monotone vertexIntersectionUpper := by
  have h : ∀ i j : Fin 7,
      CoordinateFace (vertexIntersectionCoordinates i) (vertexIntersectionCoordinates j) →
      CoordinateFace (vertexIntersectionCoordinates (vertexIntersectionUpperIndex i))
        (vertexIntersectionCoordinates (vertexIntersectionUpperIndex j)) := by unfold CoordinateFace; decide
  intro c d hcd
  obtain ⟨i, rfl⟩ := vertexIntersectionPoint_surjective c
  obtain ⟨j, rfl⟩ := vertexIntersectionPoint_surjective d
  rw [vertexIntersectionUpper_point, vertexIntersectionUpper_point]
  exact h i j hcd

theorem vertexIntersectionLower_le c : vertexIntersectionLower c ≤ c := by
  have h : ∀ i : Fin 7, CoordinateFace
      (vertexIntersectionCoordinates (vertexIntersectionLowerIndex i))
      (vertexIntersectionCoordinates i) := by unfold CoordinateFace; decide
  obtain ⟨i, rfl⟩ := vertexIntersectionPoint_surjective c
  rw [vertexIntersectionLower_point]
  exact h i

theorem vertexIntersectionLower_le_upper c :
    vertexIntersectionLower c ≤ vertexIntersectionUpper c := by
  have h : ∀ i : Fin 7, CoordinateFace
      (vertexIntersectionCoordinates (vertexIntersectionLowerIndex i))
      (vertexIntersectionCoordinates (vertexIntersectionUpperIndex i)) := by unfold CoordinateFace; decide
  solve_by_elim

theorem vertexIntersectionPoint_zero_le_upper c :
    vertexIntersectionPoint 0 ≤ vertexIntersectionUpper c := by
  have h : ∀ i : Fin 7, CoordinateFace (vertexIntersectionCoordinates 0)
      (vertexIntersectionCoordinates (vertexIntersectionUpperIndex i)) := by unfold CoordinateFace; decide
  solve_by_elim

/-- The actual intersection is acyclic in all augmented nerve degrees. -/
theorem vertexPuncture_intersection_acyclic :
    AcyclicIn fun c : VertexPuncturedCube => vertexPunctureLeft c ∧ vertexPunctureRight c := by
  apply acyclicIn_of_subtype _ ⟨vertexIntersectionCell 0, vertexIntersectionCell_mem 0⟩
  intro c hc hcyc
  exact exists_bdry_eq_of_cycle_threeLeg vertexIntersectionLower vertexIntersectionUpper
    (vertexIntersectionPoint 0) vertexIntersectionLower_monotone vertexIntersectionUpper_monotone
    vertexIntersectionLower_le vertexIntersectionLower_le_upper
    vertexIntersectionPoint_zero_le_upper c hc hcyc

/-! Augmented acyclicity of the actual punctured three-cube boundary. -/

theorem vertexPuncture_left_acyclic : AcyclicIn vertexPunctureLeft := by
  apply acyclicIn_of_subtype _ ⟨vertexPunctureLeftPole.1, vertexPunctureLeftPole.2⟩
  intro c hc hcyc
  exact exists_bdry_eq_of_cycle vertexPunctureLeftProjection vertexPunctureLeftPole
    vertexPunctureLeftProjection_monotone vertexPunctureLeftProjection_le
    vertexPunctureLeftProjection_le_pole hc hcyc

theorem vertexPuncture_right_acyclic : AcyclicIn vertexPunctureRight := by
  apply acyclicIn_of_subtype _ ⟨vertexPunctureRightPole.1, vertexPunctureRightPole.2⟩
  intro c hc hcyc
  exact exists_bdry_eq_of_cycle vertexPunctureRightProjection vertexPunctureRightPole
    vertexPunctureRightProjection_monotone vertexPunctureRightProjection_le
    vertexPunctureRightProjection_le_pole hc hcyc

/-- The two actual coordinate pieces glue along the seven-cell path. -/
theorem vertexPuncturedCube_acyclic :
    ∀ c ∈ Inc VertexPuncturedCube, Nerve.bdry c = 0 →
      ∃ y ∈ Inc VertexPuncturedCube, Nerve.bdry y = c := by
  have h :=
    acyclicIn_union_of_unmixed (fun c => ⟨fun _ => vertexPuncture_cover c, fun _ => trivial⟩)
      (fun c d h _ _ => vertexPuncture_unmixed c d h)
      vertexPuncture_left_acyclic vertexPuncture_right_acyclic
      vertexPuncture_intersection_acyclic
  intro c hc hcyc
  have hc' : c ∈ IncOn fun _ : VertexPuncturedCube => True := by
    simpa using cmap_mem_incOn_of_maps monotone_id (fun _ => True.intro) hc
  obtain ⟨y, hy, hdy⟩ := h c hc' hcyc
  exact ⟨y, incOn_le_inc _ hy, hdy⟩

end

section

open RACG Mirror Comb
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}

/-! Coordinate restriction and extension on a positive three-cube's retained boundary. -/

omit [Fintype V] in
theorem retainedBoundary_coordinate_outside (t : QOld A) (ht : t.1.sgn = 0)
    (c : RetainedProperBoundary t) {v : V} (hv : v ∉ t.1.spx) :
    qCubeToCoordinate c.1.1 v = CubeCoord.pos := by
  have hc := fun h => hv (c.2.le.1 h)
  have hs := (c.2.le.2 v hv).trans (congrFun ht v)
  simp_all [qCubeToCoordinate]

theorem old_coordinate_not_all_positive (c : QOld A) :
    qCubeToCoordinate c.1 ≠ (fun _ => CubeCoord.pos) := by
  intro he
  have hspx : c.1.spx = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hh := congrFun he v
    simp only [qCubeToCoordinate, if_pos hv] at hh
    cases hh
  have hs : c.1.sgn = 0 := by
    funext v
    have hh := qCubeToCoordinate_parity c.1 v
    rw [he] at hh
    exact hh.symm
  exact c.2 ⟨hspx, hs⟩

def positiveBoundaryRestriction (t : QOld A) (ht : t.1.sgn = 0)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : RetainedProperBoundary t) :
    VertexPuncturedCube := by
  let f := fun i => qCubeToCoordinate c.1.1 (e i).1
  refine ⟨f, ?_, ?_⟩
  · intro he
    have hc : qCubeToCoordinate c.1.1 = qCubeToCoordinate t.1 := by
      funext v
      by_cases hv : v ∈ t.1.spx
      · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
        have hh := congrFun he i
        have hiv := congrArg Subtype.val hi
        change qCubeToCoordinate c.1.1 (e i).1 = CubeCoord.free at hh
        rw [hiv] at hh
        simpa only [qCubeToCoordinate, if_pos hv] using hh
      · rw [retainedBoundary_coordinate_outside t ht c hv]
        simp [qCubeToCoordinate, hv, ht]
    exact c.2.ne (Subtype.ext (qCubeCoordinateEquiv.injective (Subtype.ext hc)))
  · intro he
    apply old_coordinate_not_all_positive c.1
    funext v
    by_cases hv : v ∈ t.1.spx
    · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      have hh := congrFun he i
      have hiv := congrArg Subtype.val hi
      change qCubeToCoordinate c.1.1 (e i).1 = CubeCoord.pos at hh
      rwa [hiv] at hh
    · exact retainedBoundary_coordinate_outside t ht c hv

def extendPositiveCoordinates (t : QOld A)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : Cube (Fin 3)) :=
  fun v => if hv : v ∈ t.1.spx then c (e.symm ⟨v, hv⟩) else CubeCoord.pos

omit [Fintype V] in
theorem extendPositiveCoordinates_inside (t : QOld A)
    e c i :
    extendPositiveCoordinates t e c (e i).1 = c i := by
  simp [extendPositiveCoordinates]

def positiveBoundaryExtension (t : QOld A) (ht : t.1.sgn = 0)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : VertexPuncturedCube) :
    RetainedProperBoundary t := by
  let f := extendPositiveCoordinates t e c.1
  have hsub : freeSet f ⊆ t.1.spx := by
    intro v hv
    by_contra hn
    have hh := mem_freeSet.mp hv
    simp only [f, extendPositiveCoordinates, dif_neg hn] at hh
    cases hh
  let d := coordinateToQCube ⟨f, isSimplex_subset A hsub t.1.isSimplex⟩
  have hd : qCubeToCoordinate d = f := coordinateToQCube_toCoordinate _
  have hdt : d ≤ t.1 := by
    apply (qCubeToCoordinate_face_iff d t.1).mpr
    intro v
    rw [hd, qCubeToCoordinate_sgn_zero t.1 ht]
    by_cases hv : v ∈ t.1.spx
    · left
      simp [posCube, hv]
    · right
      simp [f, extendPositiveCoordinates, posCube, hv]
  have hold : ¬ (d.spx = ∅ ∧ d.sgn = 0) := by
    rintro ⟨hspx, hs⟩
    apply c.2.2
    funext i
    have hi := extendPositiveCoordinates_inside t e c.1 i
    change f (e i).1 = c.1 i at hi
    rw [← hd] at hi
    rw [← hi]
    simp [qCubeToCoordinate, hspx, hs]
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
    change qCubeToCoordinate (positiveBoundaryExtension t ht e
      (positiveBoundaryRestriction t ht e c)).1.1 v = qCubeToCoordinate c.1.1 v
    rw [positiveBoundaryExtension_coordinates]
    by_cases hv : v ∈ t.1.spx
    · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      have hiv : (e i).1 = v := congrArg Subtype.val hi
      rw [← hiv, extendPositiveCoordinates_inside]
      rfl
    · rw [retainedBoundary_coordinate_outside t ht c hv]
      simp [extendPositiveCoordinates, hv]
  right_inv c := by
    apply Subtype.ext
    funext i
    change qCubeToCoordinate (positiveBoundaryExtension t ht e c).1.1 (e i).1 = c.1 i
    rw [positiveBoundaryExtension_coordinates, extendPositiveCoordinates_inside]
  map_rel_iff' := by
    intro c d
    erw [qCubeToCoordinate_face_iff]
    constructor
    · intro h v
      by_cases hv : v ∈ t.1.spx
      · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
        have hh := h i
        have hiv := congrArg Subtype.val hi
        change qCubeToCoordinate d.1.1 (e i).1 = CubeCoord.free ∨
          qCubeToCoordinate c.1.1 (e i).1 = qCubeToCoordinate d.1.1 (e i).1 at hh
        rwa [hiv] at hh
      · right
        rw [retainedBoundary_coordinate_outside t ht c hv,
          retainedBoundary_coordinate_outside t ht d hv]
    · intro h i
      exact h (e i).1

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

theorem positiveCutPuncturedBoundary_simplyConnected (t : QOld A)
    hne (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    SimplyConnected (orderCx (CutPuncturedBoundary t hne)) :=
  cutPuncturedBoundary_simplyConnected_of_retained t hne
    (positiveRetainedBoundary_simplyConnected t ht hcard)

theorem positiveCutPuncturedBoundary_connected (t : QOld A)
    hne (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    IsConnected (orderCx (CutPuncturedBoundary t hne)) :=
  cutPuncturedBoundary_connected_of_retained t hne
    (positiveRetainedBoundary_connected t ht hcard)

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

theorem positiveCutPuncturedBoundary_simplyConnectedIn t
    hne (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    SimplyConnectedIn fun x : TruncatedCell A =>
      x ≠ Sum.inr (fullCutCell t hne) ∧ x < Sum.inl t := by
  apply simplyConnectedIn_of_simplyConnected
  exact simplyConnected_orderCx_of_orderIso (swappedCutBoundaryOrderIso t hne)
    (positiveCutPuncturedBoundary_simplyConnected t hne ht hcard)

end

section

open RACG Mirror Comb Nerve
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}

/-! Actual augmented fillings on the boundary after its cut facet is removed. -/

theorem positiveRetainedBoundary_acyclic (t : QOld A)
    (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    ∀ c ∈ Inc (RetainedProperBoundary t), Nerve.bdry c = 0 →
      ∃ y ∈ Inc (RetainedProperBoundary t), Nerve.bdry y = c :=
  exists_bdry_eq_of_cycle_of_orderIso
    (positiveBoundaryOrderIso t ht (positiveThreeCubeCoordinates t hcard))
    vertexPuncturedCube_acyclic

/-- The order homotopy to the retained proper faces supplies the missing prism. -/
theorem positiveCutPuncturedBoundary_acyclic (t : QOld A)
    hne (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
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

end

section

open RACG Mirror Comb

section
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}

/-! Ordinary punctured cube boundaries inside the actual truncated-cell face poset. -/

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
  rcases c with ⟨c, hc⟩ <;> cases c with | inl d => rfl | inr σ => exact False.elim (ht hc.1.le.2)

def ordinaryBoundaryToCoordinate {f t : QOld A} (ht : t.1.sgn ≠ 0)
    j b (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1))
    (c : OldPuncturedBoundary f t) : PuncturedCubeFace (qCubeToCoordinate t.1) j b := by
  let d := boundaryOldCell ht c
  have hd := boundaryOldCell_eq ht c
  have hle : d.1 ≤ t.1 := by
    have h := c.2.1.le
    rw [hd] at h
    exact h
  refine ⟨qCubeToCoordinate d.1, (qCubeToCoordinate_face_iff d.1 t.1).mp hle, ?_, ?_⟩
  · intro he
    have hdt := Subtype.ext
      (qCubeCoordinateEquiv.injective (Subtype.ext he))
    exact c.2.1.ne (hd.trans (congrArg Sum.inl hdt))
  · intro he
    have hdf := Subtype.ext
      (qCubeCoordinateEquiv.injective (Subtype.ext (he.trans hf.symm)))
    exact c.2.2 (hd.trans (congrArg Sum.inl hdf))

def coordinateBoundaryToOrdinary {f t : QOld A} (ht : t.1.sgn ≠ 0)
    j b (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1))
    (c : PuncturedCubeFace (qCubeToCoordinate t.1) j b) : OldPuncturedBoundary f t := by
  have hs : freeSet c.1 ⊆ t.1.spx := by
    intro v hv
    have hvc := mem_freeSet.mp hv
    have hvt : v ∈ freeSet (qCubeToCoordinate t.1) := by
      rcases c.2.1 v with he | he
      · exact mem_freeSet.mpr he
      · exact mem_freeSet.mpr (he.symm.trans hvc)
    simpa using hvt
  let d : QCube A := coordinateToQCube ⟨c.1, isSimplex_subset A hs t.1.isSimplex⟩
  have hd : qCubeToCoordinate d = c.1 := coordinateToQCube_toCoordinate _
  have hdt : d ≤ t.1 := (qCubeToCoordinate_face_iff d t.1).mpr (hd ▸ c.2.1)
  have hold : ¬ (d.spx = ∅ ∧ d.sgn = 0) := by
    rintro ⟨_, hz⟩
    exact ht (qCube_sgn_zero_of_face hdt hz)
  let w : QOld A := ⟨d, hold⟩
  refine ⟨Sum.inl w, lt_of_le_of_ne hdt ?_, ?_⟩
  · intro he
    have hw : w = t := Sum.inl.inj he
    have hh : c.1 = qCubeToCoordinate t.1 := hd.symm.trans
      (congrArg (fun x : QOld A => qCubeToCoordinate x.1) hw)
    exact c.2.2.1 hh
  · grind

theorem coordinateBoundaryToOrdinary_coordinate {f t : QOld A} ht
    j b (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1))
    c :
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
    rw [boundaryOldCell_eq, boundaryOldCell_eq]
    apply congrArg Sum.inl
    apply Subtype.ext
    apply qCubeCoordinateEquiv.injective
    apply Subtype.ext
    exact coordinateBoundaryToOrdinary_coordinate ht j b hf
      (ordinaryBoundaryToCoordinate ht j b hf c)
  right_inv c := by
    apply Subtype.ext
    exact coordinateBoundaryToOrdinary_coordinate ht j b hf c
  map_rel_iff' := by
    intro c d
    change CoordinateFace (qCubeToCoordinate (boundaryOldCell ht c).1)
      (qCubeToCoordinate (boundaryOldCell ht d).1) ↔ c.1 ≤ d.1
    rw [boundaryOldCell_eq, boundaryOldCell_eq]
    exact (qCubeToCoordinate_face_iff (boundaryOldCell ht c).1 (boundaryOldCell ht d).1).symm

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

theorem exists_facet_coordinates_of_inc {L : ASC V} (f t : QOld A)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    ∃ j : V, ∃ b : CubeCoord, b ≠ CubeCoord.free ∧
      qCubeToCoordinate t.1 j = CubeCoord.free ∧
      qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1) := by
  have hm : qCubeToCoordinate t.1 ∈ cofaces L (qCubeToCoordinate f.1) := by
    simp only [spineInc] at hi
    split at hi
    · exact hi
    · simp at hi
  obtain ⟨j, hj, _, he⟩ := mem_cofaces.mp hm
  refine ⟨j, qCubeToCoordinate f.1 j, hj, ?_, ?_⟩
  · rw [he]
    exact Function.update_self ..
  · funext v
    by_cases hv : v = j
    · subst v
      change qCubeToCoordinate f.1 j =
        Function.update (qCubeToCoordinate t.1) j (qCubeToCoordinate f.1 j) j
      exact (Function.update_self j (qCubeToCoordinate f.1 j) (qCubeToCoordinate t.1)).symm
    · simp only [coordinateFix, Function.update_of_ne hv, he]

theorem ordinaryTruncatedBoundary_connected_of_inc {L : ASC V} {f t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    IsConnected (orderCx (OldPuncturedBoundary f t)) := by
  obtain ⟨j, b, hb, htj, hf⟩ := exists_facet_coordinates_of_inc f t hi
  exact ordinaryTruncatedBoundary_connected ht j b hb htj hf

theorem ordinaryTruncatedBoundary_simplyConnected_of_inc {L : ASC V} {f t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    SimplyConnected (orderCx (OldPuncturedBoundary f t)) := by
  obtain ⟨j, b, hb, htj, hf⟩ := exists_facet_coordinates_of_inc f t hi
  exact ordinaryTruncatedBoundary_simplyConnected ht j b hb htj hf

def swappedBoundaryOrderIso f t :
    {x : TruncatedCell A // x ≠ Sum.inl f ∧ x < Sum.inl t} ≃o OldPuncturedBoundary f t where
  toFun x := ⟨x.1, x.2.2, x.2.1⟩
  invFun x := ⟨x.1, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intros; rfl

theorem ordinaryTruncatedBoundary_connectedIn {L : ASC V} {f t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    ConnectedIn fun x : TruncatedCell A => x ≠ Sum.inl f ∧ x < Sum.inl t := by
  apply connectedIn_of_isConnected
  exact isConnected_orderCx_of_orderIso (swappedBoundaryOrderIso f t)
    (ordinaryTruncatedBoundary_connected_of_inc ht hi)

theorem ordinaryTruncatedBoundary_simplyConnectedIn {L : ASC V} {f t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    SimplyConnectedIn fun x : TruncatedCell A => x ≠ Sum.inl f ∧ x < Sum.inl t := by
  apply simplyConnectedIn_of_simplyConnected
  exact simplyConnected_orderCx_of_orderIso (swappedBoundaryOrderIso f t)
    (ordinaryTruncatedBoundary_simplyConnected_of_inc ht hi)

end

variable {V P : Type} [DecidableEq V] [PartialOrder P]

/-! Finite one- and two-cycle fillings in the actual covered punctured cube boundaries. -/

theorem puncturedCubeBoundary_cover_fillings t (j : V) b z
    (hb : b ≠ CubeCoord.free) (hz : z ≠ CubeCoord.free) (hbz : b ≠ z)
    (ht : t j = CubeCoord.free) {f : P → PuncturedCubeFace t j b} (hf : IsPosetCover f) :
    (∀ c : StrictOrdEdge P →₀ ℤ, Comb.bdry1 (strictOrderCx P) c = 0 →
      ∃ d : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) d = c) ∧
    (∀ c : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) c = 0 →
      ∃ d : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 d = c) := by
  have hupper : ∀ c : PuncturedCubeFace t j b,
      c ≤ punctureOpen t j b z hb hz hbz ht c :=
    fun c => coordinate_face_open j z c.1
  have hmiddle : ∀ c : PuncturedCubeFace t j b,
      punctureProject t j b z hz hbz ht c ≤ punctureOpen t j b z hb hz hbz ht c :=
    fun c => coordinate_fix_face_open j z c.1
  have hend : ∀ c : PuncturedCubeFace t j b,
      punctureProject t j b z hz hbz ht c ≤ punctureOpposite t j b z hz hbz ht :=
    fun c => coordinateFix_face_opposite_facet j z c.2.1
  exact ⟨strict_oneCycle_cover_zigzag hf _ _
    (punctureProject_monotone t j b z hz hbz ht)
    (punctureOpen_monotone t j b z hb hz hbz ht) hupper hmiddle _ hend,
    strict_twoCycle_cover_zigzag hf _ _
    (punctureProject_monotone t j b z hz hbz ht)
    (punctureOpen_monotone t j b z hb hz hbz ht) hupper hmiddle _ hend⟩

/-- A genuine facet puncture supplies its own contraction, with no filling input. -/
theorem ordinary_puncturedCubeBoundary_cover_fillings t (j : V) b
    (hb : b ≠ CubeCoord.free) (ht : t j = CubeCoord.free)
    {f : P → PuncturedCubeFace t j b} (hf : IsPosetCover f) :
    (∀ c : StrictOrdEdge P →₀ ℤ, Comb.bdry1 (strictOrderCx P) c = 0 →
      ∃ d : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) d = c) ∧
    (∀ c : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) c = 0 →
      ∃ d : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 d = c) := by
  cases b with
  | free => exact False.elim (hb rfl)
  | pos =>
      exact puncturedCubeBoundary_cover_fillings t j .pos .neg hb
        (by decide) (by decide) ht hf
  | neg =>
      exact puncturedCubeBoundary_cover_fillings t j .neg .pos hb
        (by decide) (by decide) ht hf

variable [Fintype V] {A : CommRel V} in
/-- The actual ordinary truncated-cell boundary has the same covered fillings. -/
theorem ordinaryTruncatedBoundary_cover_fillings {L : ASC V} {s t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate s.1)))
    {f : P → OldPuncturedBoundary s t} (hf : IsPosetCover f) :
    (∀ c : StrictOrdEdge P →₀ ℤ, Comb.bdry1 (strictOrderCx P) c = 0 →
      ∃ d : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) d = c) ∧
    (∀ c : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) c = 0 →
      ∃ d : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 d = c) := by
  obtain ⟨j, b, hb, htj, hs⟩ := exists_facet_coordinates_of_inc s t hi
  exact ordinary_puncturedCubeBoundary_cover_fillings _ j b hb htj
    (hf.postcomp_orderIso (ordinaryTruncatedBoundaryOrderIso ht j b hs))

end

section

open RACG Mirror
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}

/-! Read actual codimension-one face incidences in the collapse's coordinate indices. -/

theorem mem_cofaces_of_coordinateFace {L : ASC V} {c d : Cube V}
    (hface : CoordinateFace c d) (hc : (freeSet c).card = 2)
    (hd : (freeSet d).card = 3) (hL : freeSet d ∈ L.faces) : d ∈ cofaces L c := by
  have hsub : freeSet c ⊆ freeSet d := by
    intro v hv
    have hvf := mem_freeSet.mp hv
    rcases hface v with h | h
    · exact mem_freeSet.mpr h
    · exact mem_freeSet.mpr (h.symm.trans hvf)
  have hcard : (freeSet d \ freeSet c).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc, hd]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  have hjd := (Finset.mem_sdiff.mp
    (hj ▸ Finset.mem_singleton_self j)).1
  have hjc := (Finset.mem_sdiff.mp
    (hj ▸ Finset.mem_singleton_self j)).2
  have hset : freeSet d = insert j (freeSet c) := by
    ext v
    constructor
    · intro hv
      by_cases hvc : v ∈ freeSet c
      · exact Finset.mem_insert_of_mem hvc
      · have hm := Finset.mem_sdiff.mpr ⟨hv, hvc⟩
        simp_all
    · grind
  apply mem_cofaces.mpr
  refine ⟨j, (fun h => hjc (mem_freeSet.mpr h)), hset ▸ hL, ?_⟩
  funext v
  by_cases hvj : v = j
  · subst v
    simpa using mem_freeSet.mp hjd
  · rw [Function.update_of_ne hvj]
    by_cases hvd : v ∈ freeSet d
    · have hvc : v ∈ freeSet c := by
        simp_all
      exact (mem_freeSet.mp hvd).trans (mem_freeSet.mp hvc).symm
    · exact ((hface v).resolve_left fun h => hvd (mem_freeSet.mpr h)).symm

theorem truncatedCell_inc_of_le {L : ASC V} c (d : QOld A)
    (hcd : c ≤ Sum.inl d) (hc : truncatedCellDimension c = 2)
    (hd : d.1.spx.card = 3) (hL : d.1.spx ∈ L.faces) :
    qCubeToCoordinate d.1 ∈ spineInc L (truncatedFaceIndex c) := by
  cases c with
  | inl c =>
    have hf := (qCubeToCoordinate_face_iff c.1 d.1).mp hcd
    have hdim : (freeSet (qCubeToCoordinate c.1)).card = 2 := by
      simpa [truncatedCellDimension] using hc
    have hc' : c.1.spx.card = 2 := hc
    simpa [spineInc, truncatedFaceIndex, hc'] using
      mem_cofaces_of_coordinateFace hf hdim
        (by simpa using hd) (by simpa using hL)
  | inr σ =>
    have hsub := hcd.1
    have hσ : σ.1.card = 3 := by
      have hp := Finset.card_pos.mpr σ.2.1
      change σ.1.card - 1 = 2 at hc
      omega
    have he :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have ht : IsTri L σ.1 := ⟨he ▸ hL, hσ⟩
    have ht' := he ▸ ht
    have hz := qCubeToCoordinate_sgn_zero d.1 hcd.2
    simp [spineInc, truncatedFaceIndex, ht', hz, he]

theorem truncatedCell_le_of_inc {L : ASC V} c (d : QOld A)
    (hi : qCubeToCoordinate d.1 ∈ spineInc L (truncatedFaceIndex c)) :
    c ≤ Sum.inl d := by
  cases c with
  | inl c =>
    have hm : qCubeToCoordinate d.1 ∈ cofaces L (qCubeToCoordinate c.1) := by
      simp only [spineInc, truncatedFaceIndex] at hi
      split at hi
      · exact hi
      · simp at hi
    obtain ⟨j, _, _, he⟩ := mem_cofaces.mp hm
    apply (qCubeToCoordinate_face_iff c.1 d.1).mpr
    intro v
    rw [he]
    by_cases hv : v = j
    · left
      subst v
      exact Function.update_self ..
    · right
      simp [hv]
  | inr σ =>
    have he : qCubeToCoordinate d.1 = posCube σ.1 := by
      simp only [spineInc, truncatedFaceIndex] at hi
      split at hi
      · exact Finset.mem_singleton.mp hi
      · simp at hi
    have hs : d.1.spx = σ.1 := by
      have hh := congrArg freeSet he
      simpa using hh
    apply (cut_le_old_coordinate_iff σ d).mpr
    exact ⟨by simp [hs], by simpa [hs] using he⟩

end

section

open RACG Mirror Comb
variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-! Explicit cone-edge fans for the actual cut-surface inclusion. -/

/-- The explicit positive-corner fan on a finite surface edge chain. -/
def surfaceCornerFan :=
  coneEdgeChain (surfaceFullCube A) (surfaceFullCube_monotone A)
    (positiveCorner A) (positiveCorner_le_surface A)

/-! The actual link poset of the restored positive corner. -/

theorem positiveCorner_le_iff c :
    positiveCorner A ≤ c ↔ c.sgn = 0 := by
  constructor
  · intro h
    funext v
    by_cases hv : v ∈ c.spx
    · exact c.sgn_eq_zero v hv
    · exact (h.2 v hv).symm
  · intro h
    exact ⟨Finset.empty_subset _, fun v _ => by rw [h]; rfl⟩

theorem le_positiveCorner_iff c :
    c ≤ positiveCorner A ↔ c = positiveCorner A := by
  constructor
  · intro h
    apply QCube.ext'
    · exact Finset.Subset.antisymm h.1 (Finset.empty_subset _)
    · exact h.2
  · simp_all

theorem positiveCorner_lt_iff c :
    positiveCorner A < c ↔ c.spx.Nonempty ∧ c.sgn = 0 := by
  rw [lt_iff_le_and_ne, positiveCorner_le_iff]
  constructor
  · rintro ⟨hs, hn⟩
    refine ⟨Finset.nonempty_iff_ne_empty.mpr ?_, hs⟩
    intro he
    apply hn
    symm
    apply QCube.ext' he
    intro v _
    exact congrFun hs v
  · rintro ⟨hne, hs⟩
    refine ⟨hs, ?_⟩
    intro he
    have hz := congrArg QCube.spx he
    exact (Finset.nonempty_iff_ne_empty.mp hne) hz.symm

/-- The strict upper interval of the actual restored corner is precisely the surface
simplex poset, with its actual face order. -/
def positiveCornerLinkEquiv : Set.Ioi (positiveCorner A) ≃o NeSpx A where
  toFun c := ⟨c.1.spx, (positiveCorner_lt_iff A c.1).mp c.2 |>.1, c.1.isSimplex⟩
  invFun σ := ⟨surfaceFullCube A σ, (positiveCorner_lt_iff A _).mpr ⟨σ.2.1, rfl⟩⟩
  left_inv c := by
    apply Subtype.ext
    change surfaceFullCube A ⟨c.1.spx, ((positiveCorner_lt_iff A c.1).mp c.2).1, c.1.isSimplex⟩ = c.1
    apply QCube.ext' (by rfl)
    intro v _
    exact (congrFun ((positiveCorner_lt_iff A c.1).mp c.2).2 v).symm
  right_inv σ := rfl
  map_rel_iff' := by
    intro c d
    change c.1.spx ⊆ d.1.spx ↔ c.1 ≤ d.1
    constructor
    · intro h
      refine ⟨h, ?_⟩
      intro v _
      rw [((positiveCorner_lt_iff A c.1).mp c.2).2,
        ((positiveCorner_lt_iff A d.1).mp d.2).2]
    · exact fun h => h.1

/-! Actual surface chains extracted from the restored positive corner. -/

def cornerSurfaceMap :=
  orderCxMap (positiveCornerLinkEquiv A) (positiveCornerLinkEquiv A).monotone

def cornerSurfaceChain2 :=
  (chain1 (cornerSurfaceMap A)).comp (cornerChain2 (positiveCorner A))

def cornerSurfaceChain3 :=
  (chain2 (cornerSurfaceMap A)).comp (cornerChain3 (positiveCorner A))

/-- The extracted corner of a full-cube three-boundary is an actual surface boundary. -/
theorem cornerSurfaceChain2_ordBoundary3 c :
    cornerSurfaceChain2 A (ordBoundary3 c) =
      -Comb.bdry2 (orderCx (NeSpx A)) (cornerSurfaceChain3 A c) := by
  change chain1 (cornerSurfaceMap A) (cornerChain2 (positiveCorner A) (ordBoundary3 c)) = _
  rw [cornerChain2_ordBoundary3 _ fun v hv => (le_positiveCorner_iff A v).mp hv, map_neg]
  simp [cornerSurfaceChain3, bdry2_chain2]

/-- Extracting the explicit cone fan recovers exactly its input surface edge chain. -/
theorem cornerSurfaceChain2_surfaceCornerFan c :
    cornerSurfaceChain2 A (surfaceCornerFan A c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
      have hlt : positiveCorner A < surfaceFullCube A e.1.1 :=
        (positiveCorner_lt_iff A _).mpr ⟨e.1.1.2.1, rfl⟩
      rw [surfaceCornerFan, coneEdgeChain, Finsupp.linearCombination_single, map_smul]
      change n • chain1 (cornerSurfaceMap A)
        (cornerChain2 (positiveCorner A)
          (Finsupp.single (coneEdgeTriangle (surfaceFullCube A)
            (surfaceFullCube_monotone A) (positiveCorner A)
            (positiveCorner_le_surface A) e) 1)) = _
      rw [cornerChain2, Finsupp.linearCombination_single, one_smul]
      have h : positiveCorner A = positiveCorner A ∧
          positiveCorner A < surfaceFullCube A e.1.1 := ⟨rfl, hlt⟩
      erw [cornerTriangleEdge, dif_pos h]
      simp [chain1, cornerSurfaceMap, orderCxMap, positiveCornerLinkEquiv,
        surfaceFullCube, posQCube]
      rfl

end

open Comb Cell
variable {κ ι : Type u} {M : ℕ} [NeZero M] {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)

/-! Pole coefficients in genuine covers of the polygon surface. -/

abbrev PolygonPoleLink := StrictAbove (cC hc)

def polygonPoleRadius (p : Fin M) : PolygonPoleLink hc :=
  ⟨cR hc p, ctr_lt_rad hc p⟩

def polygonPoleTriangle (p : Fin M) : PolygonPoleLink hc :=
  ⟨cI hc p, ctr_lt_inn hc p⟩

def polygonPoleEdgePlus (p : Fin M) : StrictOrdEdge (PolygonPoleLink hc) :=
  ⟨(polygonPoleRadius hc p, polygonPoleTriangle hc p),
    (lt_inn_iff hc).2 (Or.inr (Or.inl rfl))⟩

def polygonPoleEdgeMinus (p : Fin M) : StrictOrdEdge (PolygonPoleLink hc) :=
  ⟨(polygonPoleRadius hc (p + 1), polygonPoleTriangle hc p),
    (lt_inn_iff hc).2 (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- All edges of the actual upper link are the two radial incidences of an
actual inner triangle; no presentation of the link is assumed. -/
theorem polygonPoleLink_edge_cases e :
    ∃ p : Fin M, e = polygonPoleEdgePlus hc p ∨ e = polygonPoleEdgeMinus hc p := by
  rcases e with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
  change toS vc ec hc ctr < toS vc ec hc a at ha
  change toS vc ec hc a < toS vc ec hc b at hab
  obtain ⟨p, hp | hp⟩ := (ctr_lt_iff hc).mp ha
  · subst a
    rcases (rad_lt_iff hc).mp hab with hb' | hb'
    · subst b
      exact ⟨p, Or.inl rfl⟩
    · subst b
      refine ⟨fpred p, Or.inr ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · simp [polygonPoleEdgeMinus, polygonPoleRadius, cR, toS, fpred_add_one]
      · rfl
  · subst a
    have hh := (lt_iff_plt hc).mp hab
    simp_all [plt]

@[simp] theorem polygonPoleRadius_eq_iff p r :
    polygonPoleRadius hc p = polygonPoleRadius hc r ↔ p = r := by
  constructor
  · intro h
    exact Cell.rad.inj (congrArg (fun x : PolygonPoleLink hc => x.val) h)
  · rintro rfl
    rfl

@[simp] theorem polygonPoleTriangle_eq_iff p r :
    polygonPoleTriangle hc p = polygonPoleTriangle hc r ↔ p = r := by
  constructor
  · intro h
    exact Cell.inn.inj (congrArg (fun x : PolygonPoleLink hc => x.val) h)
  · rintro rfl
    rfl

@[simp] theorem polygonPoleRadius_ne_triangle p r :
    polygonPoleRadius hc p ≠ polygonPoleTriangle hc r := by
  intro he
  have hh := congrArg Subtype.val he
  cases hh

@[simp] theorem polygonPoleTriangle_ne_radius p r :
    polygonPoleTriangle hc p ≠ polygonPoleRadius hc r :=
  (polygonPoleRadius_ne_triangle hc r p).symm

@[simp] theorem polygonPoleEdgePlus_eq_iff p r :
    polygonPoleEdgePlus hc p = polygonPoleEdgePlus hc r ↔ p = r := by
  constructor
  · intro he
    exact (polygonPoleTriangle_eq_iff hc p r).mp
      (congrArg (fun e : StrictOrdEdge (PolygonPoleLink hc) => e.1.2) he)
  · rintro rfl
    rfl

@[simp] theorem polygonPoleEdgeMinus_eq_iff p r :
    polygonPoleEdgeMinus hc p = polygonPoleEdgeMinus hc r ↔ p = r := by
  constructor
  · intro he
    exact (polygonPoleTriangle_eq_iff hc p r).mp
      (congrArg (fun e : StrictOrdEdge (PolygonPoleLink hc) => e.1.2) he)
  · rintro rfl
    rfl

theorem polygonPoleEdgePlus_ne_minus (hM : 2 ≤ M) p r :
    polygonPoleEdgePlus hc p ≠ polygonPoleEdgeMinus hc r := by
  intro he
  have hpr := (polygonPoleTriangle_eq_iff hc p r).mp
    (congrArg (fun e : StrictOrdEdge (PolygonPoleLink hc) => e.1.2) he)
  subst r
  have hr := (polygonPoleRadius_eq_iff hc p (p + 1)).mp
    (congrArg (fun e : StrictOrdEdge (PolygonPoleLink hc) => e.1.1) he)
  exact fin_succ_ne_self hM p hr.symm

/-- The two actual incidences at an inner-triangle vertex have their genuine
positive boundary signs. -/
theorem polygonPole_boundary_triangle (hM : 2 ≤ M)
    (d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ) p :
    Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d (polygonPoleTriangle hc p) =
      d (polygonPoleEdgePlus hc p) + d (polygonPoleEdgeMinus hc p) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp only [map_add, Finsupp.add_apply, hd, he]; ring
  | single e n =>
    obtain ⟨r, hr | hr⟩ := polygonPoleLink_edge_cases hc e
    · subst e
      erw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc r) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, polygonPoleEdgePlus_ne_minus hc hM]
    · subst e
      have hne := fun r p => (polygonPoleEdgePlus_ne_minus hc hM p r).symm
      erw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc (r + 1)) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, hne]

/-- At a radius, the two actual incidences have their genuine negative signs. -/
theorem polygonPole_boundary_radius (hM : 2 ≤ M)
    (d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ) p :
    Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d (polygonPoleRadius hc (p + 1)) =
      -d (polygonPoleEdgePlus hc (p + 1)) - d (polygonPoleEdgeMinus hc p) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp only [map_add, Finsupp.add_apply, hd, he]; ring
  | single e n =>
    obtain ⟨r, hr | hr⟩ := polygonPoleLink_edge_cases hc e
    · subst e
      erw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc r) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, polygonPoleEdgePlus_ne_minus hc hM]
    · subst e
      have hne := fun r p => (polygonPoleEdgePlus_ne_minus hc hM p r).symm
      erw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc (r + 1)) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, hne]

/-- Every integral one-cycle of the actual polygon-centre link has a single
coefficient.  This is the local coefficient rigidity used at each cover pole. -/
theorem polygonPole_cycle_coefficients (hM : 2 ≤ M)
    d
    (hd : Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d = 0) p :
    d (polygonPoleEdgePlus hc p) = d (polygonPoleEdgePlus hc 0) ∧
      d (polygonPoleEdgeMinus hc p) = -d (polygonPoleEdgePlus hc 0) := by
  have hlocal r :
      d (polygonPoleEdgeMinus hc r) = -d (polygonPoleEdgePlus hc r) ∧
      d (polygonPoleEdgePlus hc (r + 1)) = d (polygonPoleEdgePlus hc r) := by
    have ht := polygonPole_boundary_triangle hc hM d r
    have hr := polygonPole_boundary_radius hc hM d r
    erw [hd, Finsupp.zero_apply] at ht hr
    omega
  have hall : ∀ n hn,
      d (polygonPoleEdgePlus hc ⟨n, hn⟩) = d (polygonPoleEdgePlus hc 0) := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      have hp : n < M := by omega
      have hs : (⟨n, hp⟩ : Fin M) + 1 = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        erw [fin_succ_val]
        exact Nat.mod_eq_of_lt hn
      erw [← hs, (hlocal ⟨n, hp⟩).2]
      exact ih hp
  have he := hall p.val p.isLt
  exact ⟨he, (hlocal p).1.trans (congrArg Neg.neg he)⟩

/-- Agreement at one actual radial incidence determines the entire pole link. -/
theorem polygonPole_cycle_ext (hM : 2 ≤ M)
    (c d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ)
    (hc' : Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) c = 0)
    (hd : Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d = 0)
    (he : c (polygonPoleEdgePlus hc 0) = d (polygonPoleEdgePlus hc 0)) : c = d := by
  ext e
  obtain ⟨p, hp | hp⟩ := polygonPoleLink_edge_cases hc e
  · subst e
    exact (polygonPole_cycle_coefficients hc hM c hc' p).1.trans
      (he.trans (polygonPole_cycle_coefficients hc hM d hd p).1.symm)
  · subst e
    exact (polygonPole_cycle_coefficients hc hM c hc' p).2.trans
      ((congrArg Neg.neg he).trans (polygonPole_cycle_coefficients hc hM d hd p).2.symm)

section
variable {P : Type u} [PartialOrder P] (f : P → SCell vc ec hc) (hf : IsPosetCover f)

theorem polygonCentre_minimal a (ha : a ≤ cC hc) : a = cC hc := by
  change a = cC hc ∨ plt vc ec a ctr at ha
  simp_all [plt]

include hf in
theorem polygonCoverPole_minimal v (hv : f v = cC hc) :
    ∀ a, a ≤ v → a = v := by
  intro a ha
  have hfa := hf.mono ha
  erw [hv] at hfa
  exact hf.down_inj ha (le_refl v) ((polygonCentre_minimal hc (f a) hfa).trans hv.symm)

/-- The actual upper link at each genuine lifted polygon centre. -/
def polygonCoverPoleOrderIso v (hv : f v = cC hc) :=
  (hf.upperIntervalOrderIso v).trans (strictAboveCongr hv)

theorem polygonCoverPoleOrderIso_apply_val v hv
    x :
    (polygonCoverPoleOrderIso hc f hf v hv x).val = f x.val := by
  change (strictAboveCongr hv (hf.upperIntervalOrderIso v x)).val = f x.val
  erw [strictAboveCongr_val]
  rfl

def polygonCoverPoleHom v hv :=
  strictOrderCxMap (polygonCoverPoleOrderIso hc f hf v hv)
    (polygonCoverPoleOrderIso hc f hf v hv).strictMono

def polygonCoverPoleLink (v : P) (hv : f v = cC hc)
    (c : StrictOrdTri P →₀ ℤ) : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ :=
  chain1 (polygonCoverPoleHom hc f hf v hv) (strictBottomLinkChain v c)

/-- A relative chain with boundary on the marked boundary graph gives a cycle
at each lifted pole.  The two-chain itself is not assumed closed. -/
theorem polygonCoverPoleLink_cycle v hv
    c
    (hrel : ∀ e : StrictOrdEdge P,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) c e = 0) :
    Comb.bdry1 (strictOrderCx (PolygonPoleLink hc))
      (polygonCoverPoleLink hc f hf v hv c) = 0 := by
  change Comb.bdry1 _ (chain1 (polygonCoverPoleHom hc f hf v hv)
    (strictBottomLinkChain v c)) = 0
  erw [bdry1_chain1]
  have hlink := strictBottomLink_relative_cycle v
    (polygonCoverPole_minimal hc f hf v hv) c fun e he => hrel e (he.symm ▸ hv)
  simp_all

/-- Projection within one lifted upper interval keeps every actual coefficient. -/
theorem polygonCoverPoleLink_apply v hv
    c e :
    polygonCoverPoleLink hc f hf v hv c
      ((polygonCoverPoleHom hc f hf v hv).onE e) =
        c (strictBottomConeTriangle v e) :=
  (strictOrderCxMap_chain1_apply
    (polygonCoverPoleOrderIso hc f hf v hv)
    (polygonCoverPoleOrderIso hc f hf v hv).strictMono
    (polygonCoverPoleOrderIso hc f hf v hv).injective
    (strictBottomLinkChain v c) e).trans (strictBottomLinkChain_apply v c e)

def polygonCoverPoleFlagPlus v hv
    p :=
  strictBottomConeTriangle v
    ((strictOrderEdgeEquiv (polygonCoverPoleOrderIso hc f hf v hv)).symm
      (polygonPoleEdgePlus hc p))

theorem polygonCoverPoleFlagPlus_projection v hv p :
    f (polygonCoverPoleFlagPlus hc f hf v hv p).1.1 = cC hc ∧
    f (polygonCoverPoleFlagPlus hc f hf v hv p).1.2.1 = cR hc p ∧
    f (polygonCoverPoleFlagPlus hc f hf v hv p).1.2.2 = cI hc p := by
  let iso := polygonCoverPoleOrderIso hc f hf v hv
  let eqv := strictOrderEdgeEquiv iso
  let e := eqv.symm (polygonPoleEdgePlus hc p)
  have he : eqv e = polygonPoleEdgePlus hc p := eqv.apply_symm_apply _
  have h₁ := congrArg (fun z : StrictOrdEdge (PolygonPoleLink hc) => z.1.1.val) he
  have h₂ := congrArg (fun z : StrictOrdEdge (PolygonPoleLink hc) => z.1.2.val) he
  change (iso e.1.1).val = cR hc p at h₁
  change (iso e.1.2).val = cI hc p at h₂
  erw [polygonCoverPoleOrderIso_apply_val] at h₁ h₂
  exact ⟨hv, h₁, h₂⟩

theorem polygonCoverPoleLink_plus v hv
    c p :
    polygonCoverPoleLink hc f hf v hv c (polygonPoleEdgePlus hc p) =
      c (polygonCoverPoleFlagPlus hc f hf v hv p) := by
  let e := strictOrderEdgeEquiv (polygonCoverPoleOrderIso hc f hf v hv)
  have hh := polygonCoverPoleLink_apply hc f hf v hv c
    (e.symm (polygonPoleEdgePlus hc p))
  change polygonCoverPoleLink hc f hf v hv c
    (e (e.symm (polygonPoleEdgePlus hc p))) = _ at hh
  erw [e.apply_symm_apply] at hh
  exact hh

/-- The actual finite set of nonzero coefficients is indexed by actual pole
lifts, even for disconnected covers with arbitrarily many sheets. -/
abbrev PolygonCoverPole := {v : P // f v = cC hc}

def polygonCoverPoleFlag (v : PolygonCoverPole hc f) :=
  polygonCoverPoleFlagPlus hc f hf v.1 v.2 0

theorem polygonCoverPoleFlag_injective :
    Function.Injective (polygonCoverPoleFlag hc f hf) := by
  intro v w h
  apply Subtype.ext
  exact congrArg (fun t : StrictOrdTri P => t.1.1) h

def polygonCoverPoleCoefficients :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] (PolygonCoverPole hc f →₀ ℤ) :=
  (Finsupp.comapDomain.addMonoidHom (polygonCoverPoleFlag_injective hc f hf)).toIntLinearMap

theorem polygonCoverPoleCoefficients_apply c
    v :
    polygonCoverPoleCoefficients hc f hf c v = c (polygonCoverPoleFlag hc f hf v) := rfl

/-- Equality of the finitely supported pole coefficients forces equality on
every actual triangle incident to a pole.  This is relative coefficient
rigidity in a genuine cover, rather than an augmented statement on the base. -/
theorem polygonCoverPole_relative_ext (hM : 2 ≤ M)
    (c d : StrictOrdTri P →₀ ℤ)
    (hc' : ∀ e : StrictOrdEdge P,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) c e = 0)
    (hd : ∀ e : StrictOrdEdge P,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) d e = 0)
    (he : polygonCoverPoleCoefficients hc f hf c = polygonCoverPoleCoefficients hc f hf d)
    t (ht : f t.1.1 = cC hc) : c t = d t := by
  let v : PolygonCoverPole hc f := ⟨t.1.1, ht⟩
  have hp : c (polygonCoverPoleFlag hc f hf v) = d (polygonCoverPoleFlag hc f hf v) :=
    congrArg (fun z => z v) he
  have hlink := polygonPole_cycle_ext hc hM
    (polygonCoverPoleLink hc f hf v.1 v.2 c)
    (polygonCoverPoleLink hc f hf v.1 v.2 d)
    (polygonCoverPoleLink_cycle hc f hf v.1 v.2 c hc')
    (polygonCoverPoleLink_cycle hc f hf v.1 v.2 d hd)
    (by simp_all [polygonCoverPoleLink_plus, polygonCoverPoleFlag])
  let e : StrictOrdEdge (StrictAbove v.1) :=
    ⟨(⟨t.1.2.1, t.2.1⟩, ⟨t.1.2.2, t.2.1.trans t.2.2⟩), t.2.2⟩
  have hh := congrArg (fun z => z ((polygonCoverPoleHom hc f hf v.1 v.2).onE e)) hlink
  convert hh using 1 <;> simp only [polygonCoverPoleLink_apply] <;> rfl

/-- Reindexing the genuine pole lifts by a group gives a full group-ring
coefficient.  The next formula shows explicitly that no sheet is summed away. -/
def polygonCoverGroupCoefficient {G : Type u} [Group G]
    (e : PolygonCoverPole hc f ≃ G) c :=
  MonoidAlgebra.ofCoeff (Finsupp.mapDomain e (polygonCoverPoleCoefficients hc f hf c))

end

/-- The one-dimensional identified boundary of the polygon. -/
def InPolygonBoundary : SCell vc ec hc → Prop
  | .vtx _ => True
  | .bed _ => True
  | _ => False

variable {P : Type u} [PartialOrder P] (f : P → SCell vc ec hc) (hf : IsPosetCover f) in
/-- The relative hypothesis used above follows directly from actual boundary
support on the polygon marking, without a homology or cycle assumption. -/
theorem polygonCover_boundary_vanishes_at_poles
    c
    (hboundary : ∀ e ∈ (Comb.bdry2 (strictOrderCx P) c).support,
      InPolygonBoundary hc (f e.1.1)) :
    ∀ e : StrictOrdEdge P,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) c e = 0 := by
  intro e he
  by_contra hn
  have hh := hboundary e (Finsupp.mem_support_iff.mpr hn)
  erw [he] at hh
  exact hh

end FiniteChains.Davis

namespace FiniteChains.Comb

open ASC
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q} (hf : IsPosetCover f)

/-! Relative coefficient propagation in actual covers of the polygon surface. -/

theorem cover_lt_of_image {a b : P} (hab : a ≤ b) (h : f a < f b) : a < b :=
  lt_of_le_of_ne hab fun he => h.ne (congrArg f he)

/-- All local surface incidences lift through a genuine poset cover. -/
def coveredSurfaceRank (S : SurfaceRank Q) : SurfaceRank P where
  rk a := S.rk (f a)
  rk_lt_of_lt h := S.rk_lt_of_lt (hf.strictMono h)
  rk_le_two a := S.rk_le_two (f a)
  two_vertices e he := by
    obtain ⟨a, b, hab, ha, hb, hall⟩ := S.two_vertices (f e) he
    obtain ⟨a', ⟨ha'e, hfa⟩, _⟩ := hf.down e a ha.le
    obtain ⟨b', ⟨hb'e, hfb⟩, _⟩ := hf.down e b hb.le
    have ha' := cover_lt_of_image ha'e (hfa.symm ▸ ha)
    have hb' := cover_lt_of_image hb'e (hfb.symm ▸ hb)
    refine ⟨a', b', ?_, ha', hb', ?_⟩
    · intro heq
      exact hab (hfa.symm.trans ((congrArg f heq).trans hfb))
    · intro z hz
      rcases hall (f z) (hf.strictMono hz) with hz' | hz'
      · exact Or.inl (hf.down_inj hz.le ha'e (hz'.trans hfa.symm))
      · exact Or.inr (hf.down_inj hz.le hb'e (hz'.trans hfb.symm))
  two_faces e he := by
    obtain ⟨a, b, hab, ha, hb, hall⟩ := S.two_faces (f e) he
    obtain ⟨a', ⟨hea', hfa⟩, _⟩ := hf.up e a ha.le
    obtain ⟨b', ⟨heb', hfb⟩, _⟩ := hf.up e b hb.le
    have ha' := cover_lt_of_image hea' (hfa.symm ▸ ha)
    have hb' := cover_lt_of_image heb' (hfb.symm ▸ hb)
    refine ⟨a', b', ?_, ha', hb', ?_⟩
    · intro heq
      exact hab (hfa.symm.trans ((congrArg f heq).trans hfb))
    · intro z hz
      rcases hall (f z) (hf.strictMono hz) with hz' | hz'
      · exact Or.inl (hf.up_inj hz.le hea' (hz'.trans hfa.symm))
      · exact Or.inr (hf.up_inj hz.le heb' (hz'.trans hfb.symm))
  two_edges v t hv ht hvt := by
    obtain ⟨a, b, hab, ha, hb, hall⟩ := S.two_edges (f v) (f t) hv ht (hf.strictMono hvt)
    obtain ⟨a', hva', ha't, hfa⟩ := hf.exists_interval_lift hvt.le a ha.1.le ha.2.le
    obtain ⟨b', hvb', hb't, hfb⟩ := hf.exists_interval_lift hvt.le b hb.1.le hb.2.le
    have ha' : v < a' ∧ a' < t :=
      ⟨cover_lt_of_image hva' (hfa.symm ▸ ha.1),
        cover_lt_of_image ha't (hfa.symm ▸ ha.2)⟩
    have hb' : v < b' ∧ b' < t :=
      ⟨cover_lt_of_image hvb' (hfb.symm ▸ hb.1),
        cover_lt_of_image hb't (hfb.symm ▸ hb.2)⟩
    refine ⟨a', b', ?_, ha', hb', ?_⟩
    · intro heq
      exact hab (hfa.symm.trans ((congrArg f heq).trans hfb))
    · intro z hz
      rcases hall (f z) ⟨hf.strictMono hz.1, hf.strictMono hz.2⟩ with hz' | hz'
      · exact Or.inl (hf.up_inj hz.1.le hva' (hz'.trans hfa.symm))
      · exact Or.inr (hf.up_inj hz.1.le hvb' (hz'.trans hfb.symm))
  exists_face x := by
    obtain ⟨t, ht, hxt⟩ := S.exists_face (f x)
    obtain ⟨t', ⟨hxt', hft⟩, _⟩ := hf.up x t hxt
    exact ⟨t', hft.symm ▸ ht, hxt'⟩
  exists_vertex t ht := by
    obtain ⟨v, hv, hvt⟩ := S.exists_vertex (f t) ht
    obtain ⟨v', ⟨hv't, hfv⟩, _⟩ := hf.down t v hvt.le
    exact ⟨v', hfv.symm ▸ hv, cover_lt_of_image hv't (hfv.symm ▸ hvt)⟩

/-- Triangular face geometry is preserved in every actual lifted face. -/
theorem coveredSurfaceRank_faceEdges S (hfe : FaceEdges S) :
    FaceEdges (coveredSurfaceRank hf S) := by
  intro v w t hv hw ht hvt hwt hvw
  have hne := fun he => hvw (hf.down_inj hvt.le hwt.le he)
  obtain ⟨e, hve, hwe, het⟩ := hfe (f v) (f w) (f t) hv hw ht
    (hf.strictMono hvt) (hf.strictMono hwt) hne
  obtain ⟨e', hve', he't, hfe'⟩ := hf.exists_interval_lift hvt.le e hve.le het.le
  have hwe' := hf.le_of_le_below hwt.le he't (hfe'.symm ▸ hwe.le)
  exact ⟨e', cover_lt_of_image hve' (hfe'.symm ▸ hve),
    cover_lt_of_image hwe' (hfe'.symm ▸ hwe),
    cover_lt_of_image he't (hfe'.symm ▸ het)⟩

theorem exactlyTwo_exhaust {X : Type} {R : X → Prop} (h : ExactlyTwo R)
    {a b : X} (ha : R a) (hb : R b) (hab : a ≠ b) :
    ∀ x, R x → x = a ∨ x = b := by
  obtain ⟨x, y, _, _, _, hall⟩ := h
  grind

variable (S : SurfaceRank P) (c : StrictOrdTri P →₀ ℤ)
/-- To propagate a vanishing flag across an edge, it suffices to verify on
individual triangles that (up to sign) the boundary counts the two flags. -/
theorem flag_propagation {d : StrictOrdEdge P} {A B : StrictOrdTri P} (sign : ℤ)
    (hd : bdry2 (strictOrderCx P) c d = 0) (hz : c A = 0)
    (h : ∀ x y z hxy hyz (n : ℤ),
      let u := Finsupp.single (⟨(x, y, z), hxy, hyz⟩ : StrictOrdTri P) n
      sign * bdry2 (strictOrderCx P) u d = u A + u B) : c B = 0 := by
  suffices sign * bdry2 (strictOrderCx P) c d = c A + c B by simpa [hd, hz] using this.symm
  clear hd hz
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c e hc he => simp only [map_add, Finsupp.add_apply, mul_add, hc, he]; ring
  | single r n => exact h _ _ _ r.2.1 r.2.2 n

include S

/-- A zero flag coefficient propagates across a vertex change inside a face. -/
theorem surface_zero_change_vertex {a b e t : P}
    (hae : a < e) (hbe : b < e) (het : e < t)
    (hd : Comb.bdry2 (strictOrderCx P) c ⟨(e, t), het⟩ = 0)
    (hz : c ⟨(a, e, t), hae, het⟩ = 0) :
    c ⟨(b, e, t), hbe, het⟩ = 0 := by
  by_cases hab : a = b
  · simp_all
  · have hrk := S.rk_flag hae het
    have hall := exactlyTwo_exhaust (S.two_vertices e hrk.2.1) hae hbe hab
    refine flag_propagation c 1 hd hz ?_
    intro x y z hxy hyz n
    have := S.rk_flag hxy hyz
    dsimp only
    erw [strictTriangle_bdry2_single, Finsupp.sub_apply, Finsupp.add_apply]
    simp [Finsupp.single_apply, strictTriangleEdge01, strictTriangleEdge12, strictTriangleEdge02]
    grind

/-- A zero flag coefficient propagates across an edge change inside a face. -/
theorem surface_zero_change_edge {v a b t : P}
    (hva : v < a) (hat : a < t) (hvb : v < b) hbt
    (hd : Comb.bdry2 (strictOrderCx P) c ⟨(v, t), hva.trans hat⟩ = 0)
    (hz : c ⟨(v, a, t), hva, hat⟩ = 0) :
    c ⟨(v, b, t), hvb, hbt⟩ = 0 := by
  by_cases hab : a = b
  · simp_all
  · have hrk := S.rk_flag hva hat
    have hall := exactlyTwo_exhaust (S.two_edges v t hrk.1 hrk.2.2 (hva.trans hat))
        ⟨hva, hat⟩ ⟨hvb, hbt⟩ hab
    refine flag_propagation c (-1) hd hz ?_
    intro x y z hxy hyz n
    have := S.rk_flag hxy hyz
    dsimp only
    erw [strictTriangle_bdry2_single, Finsupp.sub_apply, Finsupp.add_apply]
    simp [Finsupp.single_apply, strictTriangleEdge01, strictTriangleEdge12, strictTriangleEdge02]
    grind

/-- A zero flag coefficient crosses an actual shared old edge as soon as the
relative boundary vanishes at that edge incidence. -/
theorem surface_zero_change_face {v e a b : P}
    (hve : v < e) (hea : e < a) (heb : e < b)
    (hd : Comb.bdry2 (strictOrderCx P) c ⟨(v, e), hve⟩ = 0)
    (hz : c ⟨(v, e, a), hve, hea⟩ = 0) :
    c ⟨(v, e, b), hve, heb⟩ = 0 := by
  by_cases hab : a = b
  · simp_all
  · have hrk := S.rk_flag hve hea
    have hall := exactlyTwo_exhaust (S.two_faces e hrk.2.1) hea heb hab
    refine flag_propagation c 1 hd hz ?_
    intro x y z hxy hyz n
    have := S.rk_flag hxy hyz
    dsimp only
    erw [strictTriangle_bdry2_single, Finsupp.sub_apply, Finsupp.add_apply]
    simp [Finsupp.single_apply, strictTriangleEdge01, strictTriangleEdge12, strictTriangleEdge02]
    grind

/-- One zero flag coefficient determines all flags of its actual triangular
face.  Only the internal vertex/face and edge/face boundary entries are used. -/
theorem surface_zero_in_face (hfe : FaceEdges S)
    (hrel : ∀ e : StrictOrdEdge P, S.rk e.1.2 = 2 →
      Comb.bdry2 (strictOrderCx P) c e = 0)
    a b (htop : a.1.2.2 = b.1.2.2) (ha : c a = 0) : c b = 0 := by
  rcases a with ⟨⟨v, e, t⟩, hve, het⟩
  rcases b with ⟨⟨w, d, t'⟩, hwd, hdt⟩
  dsimp only at htop
  subst t'
  have hrk := S.rk_flag hve het
  have hrk' := S.rk_flag hwd hdt
  by_cases hvw : v = w
  · subst w
    exact surface_zero_change_edge S c hve het hwd hdt (hrel _ hrk.2.2) ha
  · obtain ⟨r, hvr, hwr, hrt⟩ := hfe v w t hrk.1 hrk'.1 hrk.2.2
      (hve.trans het) (hwd.trans hdt) hvw
    have h₁ :=
      surface_zero_change_edge S c hve het hvr hrt (hrel _ hrk.2.2) ha
    have h₂ :=
      surface_zero_change_vertex S c hvr hwr hrt (hrel _ hrk.2.2) h₁
    exact surface_zero_change_edge S c hwr hrt hwd hdt (hrel _ hrk.2.2) h₂

end FiniteChains.Comb

namespace FiniteChains.Davis

section

open Comb ASC Cell
variable {κ ι P : Type} {M : ℕ} [NeZero M] [PartialOrder P] {vc : Fin M → κ} {ec : Fin M → ι}
  (hc : Compat vc ec) (hd : PolygonData vc ec) (f : P → SCell vc ec hc) (hf : IsPosetCover f)

/-- The boundary of a relative surface chain is supported on the actual
identified polygon boundary, in both endpoints of each edge. -/
def PolygonRelativeChain c :=
  ∀ e ∈ (Comb.bdry2 (strictOrderCx P) c).support,
    InPolygonBoundary hc (f e.1.1) ∧ InPolygonBoundary hc (f e.1.2)

theorem polygonBoundary_rank_le_one {a : SCell vc ec hc}
    (ha : InPolygonBoundary hc a) : Cell.rk a ≤ 1 := by
  cases a <;> simp_all [InPolygonBoundary, Cell.rk]

theorem polygonRelative_boundary_zero_of_target
    c (hrel : PolygonRelativeChain hc f c)
    e (he : ¬ InPolygonBoundary hc (f e.1.2)) :
    Comb.bdry2 (strictOrderCx P) c e = 0 := by
  by_contra hn
  exact he (hrel e (Finsupp.mem_support_iff.mpr hn)).2

theorem polygonRelative_boundary_zero_at_face
    c (hrel : PolygonRelativeChain hc f c)
    e (he : Cell.rk (f e.1.2) = 2) :
    Comb.bdry2 (strictOrderCx P) c e = 0 := by
  apply polygonRelative_boundary_zero_of_target hc f c hrel e
  intro hb
  have hr := polygonBoundary_rank_le_one hc hb
  omega

include hd hf in
theorem polygonRelative_zero_in_face
    c (hrel : PolygonRelativeChain hc f c)
    a b (ht : a.1.2.2 = b.1.2.2) (ha : c a = 0) : c b = 0 :=
  surface_zero_in_face (coveredSurfaceRank hf (surfaceRank_SCell hc hd)) c
    (coveredSurfaceRank_faceEdges hf (surfaceRank_SCell hc hd) (faceEdges_SCell hc hd))
    (polygonRelative_boundary_zero_at_face hc f c hrel) a b ht ha

include hd in
/-- Every flag of every actual lifted inner triangle is forced by the pole
coefficients.  This propagates across all six flags, not only the two centre flags. -/
theorem polygonRelative_zero_inner
    c (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0)
    p t (ht : f t.1.2.2 = cI hc p) : c t = 0 := by
  let S := coveredSurfaceRank hf (surfaceRank_SCell hc hd)
  have hM : 2 ≤ M := by have := hd.three_le; omega
  have hsource :=
    polygonCover_boundary_vanishes_at_poles hc f c fun e he => (hrel e he).1
  have hpole : ∀ a : StrictOrdTri P, f a.1.1 = cC hc → c a = 0 := by
    intro a ha
    have he : polygonCoverPoleCoefficients hc f hf c =
        polygonCoverPoleCoefficients hc f hf 0 := by erw [map_zero]; exact hpoles
    have hh := polygonCoverPole_relative_ext hc f hf hM c 0 hsource
      (by intro e _; simp) he a ha
    exact hh
  obtain ⟨v, ⟨hvt, hfv⟩, _⟩ := hf.down t.1.2.2 (cC hc)
    (by erw [ht]; exact (ctr_lt_inn hc p).le)
  have hvT := lt_of_le_of_ne hvt (by
    intro he
    have hh := hfv.symm.trans ((congrArg f he).trans ht)
    exact (ctr_lt_inn hc p).ne hh)
  have hvrk : S.rk v = 0 := by change Cell.rk (f v) = 0; erw [hfv]; rfl
  have hTrk := (S.rk_flag t.2.1 t.2.2).2.2
  obtain ⟨e, _, _, ⟨hve, heT⟩, _, _⟩ := S.two_edges v t.1.2.2 hvrk hTrk hvT
  let a : StrictOrdTri P := ⟨(v, e, t.1.2.2), hve, heT⟩
  exact polygonRelative_zero_in_face hc hd f hf c hrel a t rfl (hpole a hfv)

include hd hf in
/-- Move a zero coefficient from all flags over one actual face across an
internal edge to all flags over its adjacent actual face. -/
theorem polygonRelative_zero_across
    c (hrel : PolygonRelativeChain hc f c)
    t (e a : SCell vc ec hc)
    (herk : Cell.rk e = 1) (het : e < f t.1.2.2) (hea : e < a)
    (heboundary : ¬ InPolygonBoundary hc e)
    (ha : ∀ z : StrictOrdTri P, f z.1.2.2 = a → c z = 0) : c t = 0 := by
  let S := coveredSurfaceRank hf (surfaceRank_SCell hc hd)
  obtain ⟨d, ⟨hdT, hfd⟩, _⟩ := hf.down t.1.2.2 e het.le
  have hdT' := lt_of_le_of_ne hdT (by
    intro he
    exact het.ne (hfd.symm.trans (congrArg f he)))
  obtain ⟨a', ⟨hda, hfa⟩, _⟩ := hf.up d a (by erw [hfd]; exact hea.le)
  have hda' := lt_of_le_of_ne hda (by
    intro he
    exact hea.ne (hfd.symm.trans ((congrArg f he).trans hfa)))
  have hdrk : S.rk d = 1 := by change Cell.rk (f d) = 1; erw [hfd]; exact herk
  obtain ⟨v, _, _, hvd, _, _⟩ := S.two_vertices d hdrk
  let z : StrictOrdTri P := ⟨(v, d, a'), hvd, hda'⟩
  let w : StrictOrdTri P := ⟨(v, d, t.1.2.2), hvd, hdT'⟩
  have hbd : Comb.bdry2 (strictOrderCx P) c ⟨(v, d), hvd⟩ = 0 :=
    polygonRelative_boundary_zero_of_target hc f c hrel _ (hfd.symm ▸ heboundary)
  have hw := surface_zero_change_face S c hvd hda' hdT' hbd (ha z hfa)
  exact polygonRelative_zero_in_face hc hd f hf c hrel w t rfl hw

section

include hd

/-- The genuine `ced` incidence carries rigidity from the fan into every
lifted inner collar triangle. -/
theorem polygonRelative_zero_inner_collar
    c (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0)
    p t (ht : f t.1.2.2 = cT2 hc p) : c t = 0 := by
  apply polygonRelative_zero_across hc hd f hf c hrel t (cF hc p) (cI hc p) rfl
  · erw [ht]
    exact lt_of_le_of_ne (cF_le_cT2 hc p) (by intro h; cases h)
  · exact lt_of_le_of_ne (cF_le_cI hc p) (by intro h; cases h)
  · exact fun h => h
  · exact polygonRelative_zero_inner hc hd f hf c hrel hpoles p

/-- The genuine `gdi` incidence carries rigidity to every lifted outer
collar triangle.  The identified boundary is never crossed. -/
theorem polygonRelative_zero_outer_collar
    c (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0)
    p t (ht : f t.1.2.2 = cT1 hc p) : c t = 0 := by
  apply polygonRelative_zero_across hc hd f hf c hrel t (cG hc p) (cT2 hc p) rfl
  · erw [ht]
    exact lt_of_le_of_ne (cG_le_cT1 hc p) (by intro h; cases h)
  · exact lt_of_le_of_ne (cG_le_cT2 hc p) (by intro h; cases h)
  · exact fun h => h
  · exact polygonRelative_zero_inner_collar hc hd f hf c hrel hpoles p

/-- The complete relative two-chain in an actual surface cover is detected by
its actual pole coefficients, after propagation through every fan and collar
flag.  No global connectedness or group faithfulness premise is used. -/
theorem polygonRelative_zero_of_pole_coefficients
    c (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0) : c = 0 := by
  ext t
  have hrk := (surfaceRank_SCell hc hd).rk_flag (hf.strictMono t.2.1) (hf.strictMono t.2.2)
  have ht : Cell.rk (f t.1.2.2) = 2 := hrk.2.2
  generalize he : f t.1.2.2 = a at ht
  cases a with
  | inn p => exact polygonRelative_zero_inner hc hd f hf c hrel hpoles p t he
  | tr2 p => exact polygonRelative_zero_inner_collar hc hd f hf c hrel hpoles p t he
  | tr1 p => exact polygonRelative_zero_outer_collar hc hd f hf c hrel hpoles p t he
  | _ => simp [Cell.rk] at ht

end

theorem PolygonRelativeChain.sub {c d : StrictOrdTri P →₀ ℤ}
    (hc' : PolygonRelativeChain hc f c) (hd' : PolygonRelativeChain hc f d) :
    PolygonRelativeChain hc f (c - d) := by
  intro e he
  have hn := Finsupp.mem_support_iff.mp he
  by_cases hce : Comb.bdry2 (strictOrderCx P) c e = 0
  · have hde : Comb.bdry2 (strictOrderCx P) d e ≠ 0 := by
      simp_all
    exact hd' e (Finsupp.mem_support_iff.mpr hde)
  · exact hc' e (Finsupp.mem_support_iff.mpr hce)

theorem PolygonRelativeChain.zero : PolygonRelativeChain hc f 0 := by
  intro e he <;> simp_all

theorem PolygonRelativeChain.add {c d : StrictOrdTri P →₀ ℤ}
    (hc' : PolygonRelativeChain hc f c) (hd' : PolygonRelativeChain hc f d) :
    PolygonRelativeChain hc f (c + d) := by
  intro e he
  have hn := Finsupp.mem_support_iff.mp he
  by_cases hce : Comb.bdry2 (strictOrderCx P) c e = 0
  · have hde : Comb.bdry2 (strictOrderCx P) d e ≠ 0 := by
      simp_all
    exact hd' e (Finsupp.mem_support_iff.mpr hde)
  · exact hc' e (Finsupp.mem_support_iff.mpr hce)

theorem PolygonRelativeChain.smul {c : StrictOrdTri P →₀ ℤ}
    (hc' : PolygonRelativeChain hc f c) (n : ℤ) : PolygonRelativeChain hc f (n • c) := by
  intro e he
  have hn := Finsupp.mem_support_iff.mp he
  have hce : Comb.bdry2 (strictOrderCx P) c e ≠ 0 := by
    simp_all
  exact hc' e (Finsupp.mem_support_iff.mpr hce)

include hd in
/-- Full relative surface-chain reconstruction is unique for its finite family
of pole coefficients, including all six flags and both collar triangles. -/
theorem polygonRelative_ext
    c d
    (hc' : PolygonRelativeChain hc f c) (hd' : PolygonRelativeChain hc f d)
    (hpoles : polygonCoverPoleCoefficients hc f hf c =
      polygonCoverPoleCoefficients hc f hf d) : c = d := by
  apply sub_eq_zero.mp
  apply polygonRelative_zero_of_pole_coefficients hc hd f hf (c - d)
    (PolygonRelativeChain.sub hc f hc' hd')
  simp_all

end

open RACG Mirror Comb PresModel Cell
variable {α J : Type u} {w : J → List (α × Bool)} {j₀ : J} {κ ι : Type u} {M : ℕ} [NeZero M]
  [DecidableEq κ] [DecidableEq ι] {vc : Fin M → κ} {ec : Fin M → ι} {vlab : κ → Rose α}
  {elb : ι → Rose α} (hM : M = 2 * (w j₀).length)
  (hvlab : ∀ p : Fin M, vlab (vc p) = vertLab (w j₀) p.val)
  (helb : ∀ p : Fin M, elb (ec p) = edgeLab (w j₀) p.val) (hc : Compat vc ec)

/-! ### The boundary of the polygon reads the word -/

/-- The loop of a letter, written out; the universe-polymorphic form of
`FiniteChains.Davis.letterLoop_eq`. -/
theorem letterLoop_eq' q :
    letterLoop w q =
      [ordPos ((iRose_monotone w) (Rose.base_le_edg q.1 (!q.2))),
       ordNeg ((iRose_monotone w) (Rose.mid_le_edg q.1 (!q.2))),
       ordPos ((iRose_monotone w) (Rose.mid_le_edg q.1 q.2)),
       ordNeg ((iRose_monotone w) (Rose.base_le_edg q.1 q.2))] := by
  obtain ⟨i, b⟩ := q
  cases b <;> rfl

include hM hvlab helb

/-! ### The values of the attaching map on the boundary -/

theorem att_V p :
    surfAtt hM hvlab helb hc (spx1 (cV hc p)) = iRose w (vertLab (w j₀) p.val) := by
  rw [surfAtt, nerveAtt_spx1]
  show iRose w (vlab (vc p)) = _
  rw [hvlab]

theorem att_E p :
    surfAtt hM hvlab helb hc (spx1 (cE hc p)) = iRose w (edgeLab (w j₀) p.val) := by
  rw [surfAtt, nerveAtt_spx1]
  show iRose w (elb (ec p)) = _
  rw [helb]

theorem att_VE p :
    surfAtt hM hvlab helb hc (spx2 (cV_le_cE hc p)) = iRose w (edgeLab (w j₀) p.val) := by
  rw [surfAtt, nerveAtt_spx2]
  show iRose w (elb (ec p)) = _
  rw [helb]

theorem att_V1E p :
    surfAtt hM hvlab helb hc (spx2 (cV1_le_cE hc p)) = iRose w (edgeLab (w j₀) p.val) := by
  rw [surfAtt, nerveAtt_spx2]
  show iRose w (elb (ec p)) = _
  rw [helb]

/-! ### The image of one boundary edge -/

/-- The image of the two-edge crossing of the boundary edge at `p`. -/
theorem mapPath_bdEdge p
    (h1 : iRose w (vertLab (w j₀) p.val) ≤ iRose w (edgeLab (w j₀) p.val))
    (h0 : iRose w (edgeLab (w j₀) p.val) ≤ iRose w (edgeLab (w j₀) p.val))
    (h2 : iRose w (vertLab (w j₀) (p + 1).val) ≤ iRose w (edgeLab (w j₀) p.val)) :
    mapPath (orderCxMap (surfAtt hM hvlab helb hc) (surfAtt hM hvlab helb hc).monotone)
        (bdEdge hc p)
      = [ordPos h1, ordNeg h0, ordPos h0, ordNeg h2] := by
  have e1 := att_V hM hvlab helb hc p
  have e2 := att_VE hM hvlab helb hc p
  have e3 := att_E hM hvlab helb hc p
  have e4 := att_V hM hvlab helb hc (p + 1)
  have e5 := att_V1E hM hvlab helb hc p
  have c1 := ordPos_congr e1 e2
    ((surfAtt hM hvlab helb hc).monotone (spx1_le_spx2_left (cV_le_cE hc p))) h1
  have c2 := ordNeg_congr e3 e2
    ((surfAtt hM hvlab helb hc).monotone (spx1_le_spx2_right (cV_le_cE hc p))) h0
  have c3 := ordPos_congr e3 e5
    ((surfAtt hM hvlab helb hc).monotone (spx1_le_spx2_right (cV1_le_cE hc p))) h0
  have c4 := ordNeg_congr e4 e5
    ((surfAtt hM hvlab helb hc).monotone (spx1_le_spx2_left (cV1_le_cE hc p))) h2
  exact congrArg₂ List.cons c1 (congrArg₂ List.cons c2 (congrArg₂ List.cons c3
    (congrArg₂ List.cons c4 rfl)))

/-- The two backtrackings in the image of a boundary edge cancel. -/
theorem htpy_mapPath_bdEdge p rv rv' re
    (hv : vertLab (w j₀) p.val = rv) (hv' : vertLab (w j₀) (p + 1).val = rv')
    (he : edgeLab (w j₀) p.val = re)
    (h1 : iRose w rv ≤ iRose w re) (h2 : iRose w rv' ≤ iRose w re) :
    Htpy (orderCx (PresPos w)) (iRose w rv) (iRose w rv')
      (mapPath (orderCxMap (surfAtt hM hvlab helb hc) (surfAtt hM hvlab helb hc).monotone)
        (bdEdge hc p))
      [ordPos h1, ordNeg h2] := by
  subst hv
  subst hv'
  subst he
  rw [mapPath_bdEdge]
  have hcancel := htpy_ordNeg_ordPos (le_refl (iRose w (edgeLab (w j₀) p.val)))
  have hh := hcancel.congr_append
    (isPath_ordPos h1) (isPath_ordNeg h2)
  exact hh

/-! ### The letter read along the boundary -/

/-- **The boundary of the polygon reads the word**: crossing the two boundary edges of the
letter `k` gives the loop of that letter in the model of the presentation complex. -/
theorem htpy_mapPath_letter k (hk : k < (w j₀).length) :
    Htpy (orderCx (PresPos w)) (ptBase w) (ptBase w)
      (mapPath (orderCxMap (surfAtt hM hvlab helb hc) (surfAtt hM hvlab helb hc).monotone)
        (bdEdge hc (cyc M (2 * k)) ++ bdEdge hc (cyc M (2 * k + 1))))
      (letterLoop w ((w j₀)[k]'hk)) := by
  let q := (w j₀)[k]'hk
  have e : (w j₀)[k]? = some q := List.getElem?_eq_getElem hk
  have h₀ : (cyc M (2 * k)).val = 2 * k := Nat.mod_eq_of_lt (by omega)
  have h₁ : (cyc M (2 * k + 1)).val = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
  have e₀ : (w j₀)[(2 * k) / 2]? = some q := by convert e using 2; omega
  have e₁ : (w j₀)[(2 * k + 1) / 2]? = some q := by convert e using 2; omega
  have hm := vertLab_of_odd (show (2 * k + 1) % 2 = 1 by omega) e₁
  have hA := htpy_mapPath_bdEdge hM hvlab helb hc (cyc M (2 * k)) _ _ _
    (by rw [h₀]; exact vertLab_of_even (by omega)) (by rw [← cyc_succ, h₁]; exact hm)
    (by rw [h₀, edgeLab_eq e₀, if_pos (by omega)])
    (iRose_monotone w (Rose.base_le_edg q.1 (!q.2))) (iRose_monotone w (Rose.mid_le_edg q.1 (!q.2)))
  have hB := htpy_mapPath_bdEdge hM hvlab helb hc (cyc M (2 * k + 1)) _ _ _
    (by rw [h₁]; exact hm)
    (by apply vertLab_of_even; rw [fin_succ_val, h₁]
        have : 2 * k + 2 ≤ M := by omega
        rcases this.eq_or_lt with e | h
        · rw [e, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt h]; omega)
    (by rw [h₁, edgeLab_eq e₁, if_neg (by omega)])
    (iRose_monotone w (Rose.mid_le_edg q.1 q.2)) (iRose_monotone w (Rose.base_le_edg q.1 q.2))
  rw [mapPath_append, letterLoop_eq']
  refine (Htpy.append_congr ?_ ?_ hA.symm hB.symm).symm <;> exact ⟨rfl, rfl, rfl⟩

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type}

section
variable (ρ : Jr ⊕ PUnit → FreeGroup α) (a b : ℕ → α) (q : ℕ) [NeZero q]

/-! ### The theorem applied to the block of the article, over the closed surface of genus `q` -/

/-- The words of the presentation: the chosen nonempty words of the retained relators, and the surface
word of genus `q` for the relator of the block. -/
def genusW : Jr ⊕ PUnit → List (α × Bool) :=
  Sum.elim (fun jr => presNonemptyWords ρ (a 0) (Sum.inl jr)) fun _ => surfWord a b q

section

omit [NeZero q]

theorem genusW_inr s : genusW ρ a b q (Sum.inr s) = surfWord a b q := rfl

theorem mk_genusW (hrho : ρ (Sum.inr PUnit.unit) = FreeGroup.mk (surfWord a b q)) :
    ∀ j, FreeGroup.mk (genusW ρ a b q j) = ρ j := by
  rintro (jr | s)
  · exact mk_presNonemptyWords ρ (a 0) (Sum.inl jr)
  · cases s
    exact hrho.symm

end

/-- **The attaching map of the block**: the marking of the surface of genus `q`, which sends the
boundary of the polygon onto the attaching circle of the relator of the block. -/
abbrev genusAtt :=
  surfAtt (w := genusW ρ a b q) (j₀ := Sum.inr PUnit.unit) (genus_hM a b q)
    (genus_hvlab a b q) (genus_helb a b q) (gc q)

/-- The word read by the loop of the distinguished generator `x = (h, i)`: the letter `a_h` for
`i = false`, the letter `b_h` for `i = true`. -/
def genusLw (_ : PUnit) (x : ℕ × Bool) :=
  [sLet a b (4 * (x.1 % q) + (if x.2 then 1 else 0))]

/-! ### The base point -/

theorem genusAtt_base :
    genusAtt ρ a b q (gBase q) = ptBase (genusW ρ a b q) := by
  erw [gBase, att_V, vertLab_of_even rfl]
  rfl

theorem genus_hcb :
    IsPath (orderCx (PresPos (genusW ρ a b q))).src (orderCx (PresPos (genusW ρ a b q))).tgt []
      (ptBase (genusW ρ a b q)) (genusAtt ρ a b q (gBase q)) :=
  (genusAtt_base ρ a b q).symm

/-! ### The reading -/

omit [NeZero q] in
theorem genus_index (x : ℕ × Bool) :
    8 * (x.1 % q) + (if x.2 then 2 else 0)
      = 2 * (4 * (x.1 % q) + (if x.2 then 1 else 0)) := by
  grind

theorem genus_index_lt (x : ℕ × Bool) :
    4 * (x.1 % q) + (if x.2 then 1 else 0) < (surfWord a b q).length := by
  have hq : x.1 % q < q := Nat.mod_lt _ (Nat.pos_of_neZero q)
  grind [surfWord_length]

/-- **The loop of the distinguished generator reads its letter.** -/
theorem genus_hread s x :
    Htpy (orderCx (PresPos (genusW ρ a b q))) (ptBase (genusW ρ a b q))
      (ptBase (genusW ρ a b q))
      ([] ++ mapPath (orderCxMap (genusAtt ρ a b q) (genusAtt ρ a b q).monotone) (gSig q x)
        ++ revPath [])
      (wordLoop (genusW ρ a b q) (genusLw a b q s x)) := by
  set k : ℕ := 4 * (x.1 % q) + (if x.2 then 1 else 0) with hkdef
  have hk := genus_index_lt a b q x
  -- the loop of the generator is the side of the polygon carrying the letter `k`
  have hsig : gSig q x
      = bdEdge (gc q) (cyc (8 * q) (2 * k)) ++ bdEdge (gc q) (cyc (8 * q) (2 * k + 1)) := by
    simpa [gSig_eq, genus_index] using pPath_eq (gc q) (2 * k)
  -- the letter read is the letter `k` of the surface word
  have hlet : (genusW ρ a b q (Sum.inr PUnit.unit))[k]'hk = sLet a b k := by
    have h := surfWord_getElem? a b q k (by
      simpa using genus_index_lt a b q x)
    have h' := h
    rw [List.getElem?_eq_getElem hk] at h'
    exact Option.some.inj h'
  have hmain := htpy_mapPath_letter (w := genusW ρ a b q) (j₀ := Sum.inr PUnit.unit)
    (genus_hM a b q) (genus_hvlab a b q) (genus_helb a b q) (gc q) k hk
  rw [hlet] at hmain
  rw [hsig]
  have hword : wordLoop (genusW ρ a b q) (genusLw a b q s x)
      = letterLoop (genusW ρ a b q) (sLet a b k) := by
    simp [genusLw, wordLoop, hkdef]
  simp_all

end

variable (a b : ℕ → α) (q : ℕ) [NeZero q]

/-! Finite marking of the genus block. The canonical loops are indexed by `Fin q × Bool`,
so there is one marking for each of the paper's `2q` distinguished generators.
This proves the filling and group injectivity for these actual loops; it does not assert
(B2), (B3), or a comparison with topological second homotopy groups. -/

abbrev finiteSig (x : Fin q × Bool) := gSig q (x.1.val, x.2)

def finitePairs q :=
  (List.finRange q).map fun h => ((h, false), (h, true))

omit [NeZero q] in
/-- Reindexing the surface word by the finite set of its handles. -/
theorem commWord_finitePairs {G : Type} [Group G] (f : ℕ × Bool → G) :
    commWord (fun x : Fin q × Bool => f (x.1.val, x.2)) (finitePairs q) =
      commWord f (genPairs q) := by
  simp only [finitePairs, genPairs, commWord, List.map_map]
  have h := List.map_coe_finRange_eq_range (n := q)
  rw [← h, List.map_map]
  rfl

local instance genusPi1Group : Group
    (Pi1 (orderCx (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))))) (gBase q)) :=
  @Pi1.instGroup (orderCx (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))))) (gBase q)

/-- The finite list of marked loops bounds the canonical surface polygon. -/
theorem finite_hfilling :
    commWord (fun x : Fin q × Bool =>
      Pi1.mk ⟨finiteSig q x, isPath_gSig q (x.1.val, x.2)⟩)
      (finitePairs q) = 1 := (commWord_finitePairs q _).trans (genus_hfilling q)

abbrev finiteLw (_ : PUnit.{1}) (x : Fin q × Bool) :=
  genusLw a b q PUnit.unit.{1} (x.1.val, x.2)

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis

open Comb
variable {X : Complex2.{u}} {a : X.V} {ι : Type u}

/-! Cellular filling chains of the actual marked surface words. -/

/-- The edge path spelling a product of commutators of marked loops. -/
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

variable (q : ℕ) [NeZero q] in
def finiteMarkedLoops (x : Fin q × Bool) :
    Loop (sdCx (gc q)) (gBase q) :=
  ⟨finiteSig q x, isPath_gSig q (x.1.val, x.2)⟩

end Genus

end FiniteChains.Davis
