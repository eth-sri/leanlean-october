module

public import RequestProject.Simplex
public import RequestProject.SingularHomotopy
public import RequestProject.Statement

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 40000
universe u v
open scoped Classical

namespace FiniteChains

section
variable {G : Type u} {I : Type v}

/-- Integer coefficients on group/cell pairs are the corresponding group-ring cell coefficients. -/
def groupCellChainEquiv :=
  ((Finsupp.domLCongr (Equiv.prodComm G I)).trans
    (Finsupp.curryLinearEquiv ℤ)).trans
    (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv (S := ℤ) ℤ).symm)

/-- Actual individual incidences keep their group coefficient and cell label under reindexing. -/
theorem groupCellChainEquiv_single (g : G) (i : I) n :
    groupCellChainEquiv (Finsupp.single (g, i) n) =
      Finsupp.single i (MonoidAlgebra.single g n) := by
  simp [groupCellChainEquiv]

end

section

open CategoryTheory CategoryTheory.Limits

/-- The actual free integral module agrees with the categorical coproduct of copies of ℤ. -/
def freeIntegerCoproductIso ι :
    (ModuleCat.free ℤ).obj ι ≅
      (sigmaConst.obj (ModuleCat.of ℤ ℤ)).obj ι :=
  (finsuppLequivDFinsupp ℤ).toModuleIso ≪≫
    (ModuleCat.coprodIsoDirectSum (fun _ : ι => ModuleCat.of ℤ ℤ)).symm

/-- Each actual coproduct injection corresponds to the actual finitely supported generator. -/
theorem freeIntegerCoproductIso_inv_ι ι i n :
    (freeIntegerCoproductIso ι).inv (Sigma.ι (fun _ : ι => ModuleCat.of ℤ ℤ) i n) =
      Finsupp.single i n := by
  change (finsuppLequivDFinsupp ℤ).symm
    ((ModuleCat.coprodIsoDirectSum fun _ : ι => ModuleCat.of ℤ ℤ).hom
      (Sigma.ι (fun _ : ι => ModuleCat.of ℤ ℤ) i n)) = _
  have h := congrArg (fun k : ModuleCat.of ℤ ℤ ⟶
      ModuleCat.of ℤ (Π₀ _ : ι, ℤ) => k n)
    (ModuleCat.ι_coprodIsoDirectSum_hom (fun _ : ι => ModuleCat.of ℤ ℤ) i)
  erw [h]
  exact DFinsupp.toFinsupp_single i n

/-- The inverse coefficient comparison is natural under arbitrary maps of index sets. -/
theorem freeIntegerCoproductIso_inv_natural {ι κ : Type} f :
    (sigmaConst.obj (ModuleCat.of ℤ ℤ)).map (TypeCat.ofHom f) ≫ (freeIntegerCoproductIso κ).inv =
      (freeIntegerCoproductIso ι).inv ≫ (ModuleCat.free ℤ).map (TypeCat.ofHom f) := by
  apply Sigma.hom_ext
  intro i
  apply ModuleCat.hom_ext
  ext
  simp [ModuleCat.free, sigmaConst]
  erw [freeIntegerCoproductIso_inv_ι, freeIntegerCoproductIso_inv_ι,
    Finsupp.mapDomain_single]

/-- The coefficient comparison is a genuine natural isomorphism of functors. -/
def freeIntegerCoproductNatIso :=
  NatIso.ofComponents freeIntegerCoproductIso (by
    intro ι κ f
    apply (cancel_mono (freeIntegerCoproductIso κ).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [show f = TypeCat.ofHom f.hom from rfl, freeIntegerCoproductIso_inv_natural, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp])

end

open CategoryTheory

/-- Free integral chains on the actual singular simplicial set are naturally
isomorphic to the actual Mathlib singular chain complex with integral coefficients. -/
def freeSingularChainComplexIso X :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).mapIso
    (CategoryTheory.Functor.isoWhiskerLeft (TopCat.toSSet.obj X) freeIntegerCoproductNatIso)

/-- Categorical homology of the free singular chains is genuine integral singular homology. -/
def freeSingularHomologyIso X n :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).mapIso
    (freeSingularChainComplexIso X)

/-- The coefficient identification commutes with every actual continuous map. -/
theorem freeSingularChainComplexIso_natural {X Y : TopCat} f :
    AlgebraicTopology.AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map f) (ModuleCat.free ℤ)) ≫
      (freeSingularChainComplexIso Y).hom =
    (freeSingularChainComplexIso X).hom ≫
      (((AlgebraicTopology.singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map f) := by
  change (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _ =
    (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _
  ext <;> simp

/-- Naturality of the identification with integral singular homology in every degree. -/
theorem freeSingularHomologyIso_natural {X Y : TopCat} f n :
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map
      (AlgebraicTopology.AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map f) (ModuleCat.free ℤ))) ≫
      (freeSingularHomologyIso Y n).hom =
    (freeSingularHomologyIso X n).hom ≫
      (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map f) := by
  change (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map _ =
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map _
  rw [← Functor.map_comp, ← Functor.map_comp, freeSingularChainComplexIso_natural]

end FiniteChains

namespace FiniteChains.TopologicalSingular

section

open scoped unitInterval Topology

/-- Coordinate identification used by the actual `GenLoop (Fin 2)` model. -/
def squareCoordinates : C(I × I, Fin 2 → I) where
  toFun z := ![z.1, z.2]
  continuous_toFun := by
    fun_prop

def cubeTriangle0 := squareCoordinates.comp squareTriangle0

def cubeTriangle1 := squareCoordinates.comp squareTriangle1

def cubeEdge (i : Fin 2) (v : I) : Simplex (Fin 2 → I) 1 :=
  ⟨fun z => Whitehead.squareEdge i v (stdSimplexHomeomorphUnitInterval z),
    (Whitehead.squareEdge_continuous i v).comp stdSimplexHomeomorphUnitInterval.continuous⟩

theorem cubeEdge_boundary i v (hv : v = 0 ∨ v = 1) z :
    cubeEdge i v z ∈ Cube.boundary (Fin 2) := by
  refine ⟨i, ?_⟩
  simp_all [cubeEdge, Whitehead.squareEdge]

theorem cubeTriangle_faces :
    face 0 cubeTriangle0 = cubeEdge 1 1 ∧ face 2 cubeTriangle0 = cubeEdge 0 0 ∧
    face 0 cubeTriangle1 = cubeEdge 0 1 ∧ face 2 cubeTriangle1 = cubeEdge 1 0 ∧
    face 1 cubeTriangle0 = face 1 cubeTriangle1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle0 (stdSimplex.map (SimplexCategory.δ 0) z)) = _
    rw [(squareTriangle0_faces z).1]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle0 (stdSimplex.map (SimplexCategory.δ 2) z)) = _
    rw [(squareTriangle0_faces z).2.2]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle1 (stdSimplex.map (SimplexCategory.δ 0) z)) = _
    rw [(squareTriangle1_faces z).1]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle1 (stdSimplex.map (SimplexCategory.δ 2) z)) = _
    rw [(squareTriangle1_faces z).2.2]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle0 (stdSimplex.map (SimplexCategory.δ 1) z)) =
      squareCoordinates (squareTriangle1 (stdSimplex.map (SimplexCategory.δ 1) z))
    rw [(squareTriangle0_faces z).2.1, (squareTriangle1_faces z).2.1]

/-- The two oriented triangles making up the parameter square. -/
def squareFundamentalChain : Chain (Fin 2 → I) 2 :=
  Finsupp.single cubeTriangle1 1 - Finsupp.single cubeTriangle0 1

theorem squareFundamentalChain_boundary : boundary 1 squareFundamentalChain =
    Finsupp.single (cubeEdge 0 1) 1 + Finsupp.single (cubeEdge 1 0) 1 -
      Finsupp.single (cubeEdge 1 1) 1 - Finsupp.single (cubeEdge 0 0) 1 := by
  simp only [squareFundamentalChain, map_sub, boundary_two_single,
    cubeTriangle_faces.1, cubeTriangle_faces.2.1, cubeTriangle_faces.2.2.1,
    cubeTriangle_faces.2.2.2.1, cubeTriangle_faces.2.2.2.2]
  abel

theorem squareFundamentalChain_boundary_supported :
    boundary 1 squareFundamentalChain ∈ subChains (Cube.boundary (Fin 2)) 1 := by
  rw [squareFundamentalChain_boundary]
  apply Submodule.sub_mem
  · apply Submodule.sub_mem
    · apply Submodule.add_mem
      · exact single_mem_subChains _ 1 _ 1 (cubeEdge_boundary 0 1 (Or.inr rfl))
      · exact single_mem_subChains _ 1 _ 1 (cubeEdge_boundary 1 0 (Or.inl rfl))
    · exact single_mem_subChains _ 1 _ 1 (cubeEdge_boundary 1 1 (Or.inr rfl))
  · exact single_mem_subChains _ 1 _ 1 (cubeEdge_boundary 0 0 (Or.inl rfl))

section
variable {X : Type u} [TopologicalSpace X] {x : X}

def squareCycle (p : GenLoop (Fin 2) X x) :=
  map p.val 2 squareFundamentalChain

theorem squareCycle_boundary (p : GenLoop (Fin 2) X x) : boundary 1 (squareCycle p) = 0 := by
  have he i v (hv : v = 0 ∨ v = 1) :
      simplexMap p.val 1 (cubeEdge i v) = ContinuousMap.const (Domain 1) x := by
    apply ContinuousMap.ext
    intro z
    exact GenLoop.boundary p _ (cubeEdge_boundary i v hv z)
  rw [squareCycle, ← map_boundary, squareFundamentalChain_boundary, map_sub, map_sub, map_add,
    map_single, map_single, map_single, map_single,
    he 0 1 (Or.inr rfl), he 1 0 (Or.inl rfl), he 1 1 (Or.inr rfl), he 0 0 (Or.inl rfl)]
  abel

theorem squareCycle_const : squareCycle (GenLoop.const (x := x)) = 0 := by
  rw [squareCycle, squareFundamentalChain, map_sub, map_single, map_single]
  exact sub_self _

end

def squareHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩

def leftRectangle (a : I) : C((Fin 2 → I), Fin 2 → I) where
  toFun z := ![a * z 0, z 1]
  continuous_toFun := by
    fun_prop

def rightRectangle (a : I) : C((Fin 2 → I), Fin 2 → I) where
  toFun z := ![unitInterval.symm (unitInterval.symm a * unitInterval.symm (z 0)), z 1]
  continuous_toFun := by
    fun_prop

def leftRectangleSweep : ContinuousMap.Homotopy (leftRectangle 0) (leftRectangle squareHalf) where
  toFun w := leftRectangle (w.1 * squareHalf) w.2
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact ((continuous_fst.subtype_val.mul continuous_const).mul
        ((continuous_apply 0).comp continuous_snd).subtype_val).subtype_mk _
    · change Continuous fun w : I × (Fin 2 → I) => w.2 1
      fun_prop
  map_zero_left z := by simp
  map_one_left z := by simp

def rightRectangleSweep : ContinuousMap.Homotopy (rightRectangle 0) (rightRectangle squareHalf) where
  toFun w := rightRectangle (w.1 * squareHalf) w.2
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact unitInterval.continuous_symm.comp
        (((unitInterval.continuous_symm.comp
          ((continuous_fst.subtype_val.mul continuous_const).subtype_mk _)).subtype_val.mul
            (unitInterval.continuous_symm.comp
              ((continuous_apply 0).comp continuous_snd)).subtype_val).subtype_mk _)
    · change Continuous fun w : I × (Fin 2 → I) => w.2 1
      fun_prop
  map_zero_left z := by simp
  map_one_left z := by simp

theorem rightRectangle_zero : rightRectangle 0 = ContinuousMap.id (Fin 2 → I) := by
  apply ContinuousMap.ext
  intro z
  funext i
  fin_cases i <;> simp [rightRectangle]

theorem rectangle_common_edge a z :
    leftRectangle a (cubeEdge 0 1 z) = rightRectangle a (cubeEdge 0 0 z) := by
  simp [leftRectangle, rightRectangle, cubeEdge, Whitehead.squareEdge]

theorem leftRectangle_horizontal_boundary a v (hv : v = 0 ∨ v = 1) z :
    leftRectangle a (cubeEdge 1 v z) ∈ Cube.boundary (Fin 2) := by
  refine ⟨1, ?_⟩
  assumption

theorem rightRectangle_horizontal_boundary a v (hv : v = 0 ∨ v = 1) z :
    rightRectangle a (cubeEdge 1 v z) ∈ Cube.boundary (Fin 2) := by
  refine ⟨1, ?_⟩
  assumption

theorem leftRectangle_outer_boundary a z :
    leftRectangle a (cubeEdge 0 0 z) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl (by simp [leftRectangle, cubeEdge, Whitehead.squareEdge])⟩

theorem rightRectangle_outer_boundary a z :
    rightRectangle a (cubeEdge 0 1 z) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inr (by simp [rightRectangle, cubeEdge, Whitehead.squareEdge])⟩

theorem leftRectangle_zero_boundary z :
    leftRectangle 0 z ∈ Cube.boundary (Fin 2) :=
  ⟨0, Or.inl (by simp [leftRectangle])⟩

section
variable {X : Type u} [TopologicalSpace X] {x : X}

theorem transAt_leftRectangle (p q : GenLoop (Fin 2) X x) :
    (GenLoop.transAt 0 p q).val.comp (leftRectangle squareHalf) = p.val := by
  apply ContinuousMap.ext
  intro z
  change (if ((leftRectangle squareHalf z) 0 : ℝ) ≤ 1 / 2
    then p (Function.update (leftRectangle squareHalf z) 0
      (Set.projIcc 0 1 zero_le_one (2 * (leftRectangle squareHalf z) 0)))
    else q (Function.update (leftRectangle squareHalf z) 0
      (Set.projIcc 0 1 zero_le_one (2 * (leftRectangle squareHalf z) 0 - 1)))) = p z
  have hh : ((leftRectangle squareHalf z) 0 : ℝ) ≤ 1 / 2 := by
    change (1 / 2) * (z 0 : ℝ) ≤ 1 / 2
    nlinarith [(z 0).property.2]
  rw [if_pos hh]
  apply congrArg p
  funext i
  fin_cases i
  · simp only [Function.update_apply]
    rw [if_pos (by rfl)]
    have he : 2 * ((leftRectangle squareHalf z) 0) = (z 0 : ℝ) := by
      change 2 * ((1 / 2) * (z 0 : ℝ)) = _
      ring
    rw [he, Set.projIcc_of_mem zero_le_one (z 0).property]
    exact Subtype.ext rfl
  · simp [leftRectangle]

theorem rightRectangle_half_coordinate z :
    ((rightRectangle squareHalf z) 0) = (1 + (z 0 : ℝ)) / 2 := by
  change 1 - ((1 - (1 / 2)) * (1 - (z 0 : ℝ))) = _
  ring

theorem transAt_rightRectangle (p q : GenLoop (Fin 2) X x) :
    (GenLoop.transAt 0 p q).val.comp (rightRectangle squareHalf) = q.val := by
  apply ContinuousMap.ext
  intro z
  change (if ((rightRectangle squareHalf z) 0 : ℝ) ≤ 1 / 2
    then p (Function.update (rightRectangle squareHalf z) 0
      (Set.projIcc 0 1 zero_le_one (2 * (rightRectangle squareHalf z) 0)))
    else q (Function.update (rightRectangle squareHalf z) 0
      (Set.projIcc 0 1 zero_le_one (2 * (rightRectangle squareHalf z) 0 - 1)))) = q z
  split_ifs with h
  · have hz : z 0 = 0 := by
      apply Subtype.ext
      have hr := rightRectangle_half_coordinate z
      change (z 0 : ℝ) = 0
      nlinarith [(z 0).property.1]
    have he : 2 * ((rightRectangle squareHalf z) 0 : ℝ) = 1 := by
      rw [rightRectangle_half_coordinate, hz]
      norm_num
    calc
      _ = x := GenLoop.boundary p _ ⟨0, Or.inr (by
        simp only [Function.update_self]
        rw [he]
        exact Set.projIcc_right _ )⟩
      _ = q z := (GenLoop.boundary q z ⟨0, Or.inl hz⟩).symm
  · apply congrArg q
    funext i
    fin_cases i
    · simp only [Function.update_apply]
      rw [if_pos (by rfl)]
      have he : 2 * ((rightRectangle squareHalf z) 0) - 1 = (z 0 : ℝ) := by
        rw [rightRectangle_half_coordinate]
        ring
      rw [he, Set.projIcc_of_mem zero_le_one (z 0).property]
      exact Subtype.ext rfl
    · simp [rightRectangle]

end

/-- A zero barycentric coordinate identifies an actual point of that face. -/
theorem domain_zero_coordinate_face {n : ℕ} z i
    (hi : z.val i = 0) : ∃ w : Domain n, stdSimplex.map (SimplexCategory.δ i) w = z := by
  let w : Domain n := ⟨fun j => z.val (i.succAbove j), fun j => z.property.1 _, by
    have hs := z.property.2
    simp_all [Fin.sum_univ_succAbove (fun j => z.val j) i, hi, zero_add]⟩
  refine ⟨w, ?_⟩
  apply Subtype.ext
  funext k
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove w.val) k = z.val k
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hk : k = i
  · simp_all
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [w, Finset.sum_filter]

/-- Collapse the upper triangle of the square onto an edge of the standard
triangle. On the lower triangle this map is exactly the identity simplex. -/
def squareToTriangle : C((Fin 2 → I), Domain 2) where
  toFun z := ⟨![1 - (z 0), max ((z 0) - z 1) 0, min (z 0) (z 1)], by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr (z 0).property.2
      · exact le_max_right _ _
      · exact le_min (z 0).property.1 (z 1).property.1
    · rw [Fin.sum_univ_three]
      change 1 - (z 0) + max ((z 0 : ℝ) - z 1) 0 + min (z 0 : ℝ) (z 1) = 1
      rcases le_total (z 0 : ℝ) (z 1 : ℝ) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
        ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const.sub ((continuous_apply 0).subtype_val)
    · exact (((continuous_apply 0).subtype_val).sub ((continuous_apply 1).subtype_val)).max continuous_const
    · exact ((continuous_apply 0).subtype_val).min ((continuous_apply 1).subtype_val)

theorem squareToTriangle_triangle1 z : squareToTriangle (cubeTriangle1 z) = z := by
  have hs : z.val 0 + z.val 1 + z.val 2 = 1 := by
    exact (Fin.sum_univ_three z.val).symm.trans z.property.2
  have h : z.val 2 ≤ 1 - z.val 0 := by linarith [z.property.1 1]
  apply Subtype.ext
  change ![1 - (1 - z.val 0), max ((1 - z.val 0) - z.val 2) 0,
    min (1 - z.val 0) (z.val 2)] = z.val
  funext i
  fin_cases i
  · change 1 - (1 - z.val 0) = z.val 0
    ring
  · change max ((1 - z.val 0) - z.val 2) 0 = z.val 1
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith
  · exact min_eq_right h

theorem squareToTriangle_triangle0_zero z :
    (squareToTriangle (cubeTriangle0 z)).val 1 = 0 := by
  have hs : z.val 0 + z.val 1 + z.val 2 = 1 := by
    exact (Fin.sum_univ_three z.val).symm.trans z.property.2
  change max (z.val 2 - (1 - z.val 0)) 0 = 0
  apply max_eq_right
  linarith [z.property.1 1]

theorem squareToTriangle_boundary z (hz : z ∈ Cube.boundary (Fin 2)) :
    ∃ i : Fin 3, (squareToTriangle z).val i = 0 := by
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  · rcases hi with hi | hi
    · refine ⟨2, ?_⟩
      change z 0 = 0 at hi
      change min (z 0 : ℝ) (z 1) = 0
      rw [hi]
      exact min_eq_left (z 1).property.1
    · refine ⟨0, ?_⟩
      change z 0 = 1 at hi
      change 1 - (z 0 : ℝ) = 0
      rw [hi]
      exact sub_self _
  · rcases hi with hi | hi
    · refine ⟨2, ?_⟩
      change z 1 = 0 at hi
      change min (z 0 : ℝ) (z 1) = 0
      rw [hi]
      exact min_eq_right (z 0).property.1
    · refine ⟨1, ?_⟩
      change z 1 = 1 at hi
      change max ((z 0 : ℝ) - z 1) 0 = 0
      rw [hi]
      exact max_eq_right (sub_nonpos.mpr (z 0).property.2)

end

section

open CategoryTheory AlgebraicTopology
open scoped Topology
variable {X : Type u} [TopologicalSpace X] {x : X}

theorem basedTriangle_eq_of_zero_coordinate tau
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x)
    z i (hi : z.val i = 0) : tau z = x := by
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z i hi
  have he := congrArg (fun f : Simplex X 1 => f w) (h i)
  change tau (stdSimplex.map (SimplexCategory.δ i) w) = x at he
  simp_all

/-- A triangle with all three faces at the basepoint is an actual based
square, by collapsing the upper triangle of the square onto an edge. -/
def basedTriangleSquare tau
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) : GenLoop (Fin 2) X x :=
  ⟨tau.comp squareToTriangle, by
    intro z hz
    obtain ⟨i, hi⟩ := squareToTriangle_boundary z hz
    exact basedTriangle_eq_of_zero_coordinate tau h _ i hi⟩

def basedTriangleCycle (tau : Simplex X 2) (x : X) : Chain X 2 :=
  Finsupp.single tau 1 - Finsupp.single (ContinuousMap.const (Domain 2) x) 1

theorem basedTriangleCycle_boundary tau
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) :
    boundary 1 (basedTriangleCycle tau x) = 0 := by
  rw [basedTriangleCycle, map_sub, boundary_two_single, boundary_constant_two, h, h, h]
  abel

/-- Exact chain identity; no subdivision or comparison hypothesis is used. -/
theorem squareCycle_basedTriangleSquare tau
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) :
    squareCycle (basedTriangleSquare tau h) = basedTriangleCycle tau x := by
  have he1 : simplexMap (basedTriangleSquare tau h).val 2 cubeTriangle1 = tau := by
    apply ContinuousMap.ext
    intro z
    change tau (squareToTriangle (cubeTriangle1 z)) = tau z
    rw [squareToTriangle_triangle1]
  have he0 : simplexMap (basedTriangleSquare tau h).val 2 cubeTriangle0 =
      ContinuousMap.const (Domain 2) x := by
    apply ContinuousMap.ext
    intro z
    exact basedTriangle_eq_of_zero_coordinate tau h _ 1 (squareToTriangle_triangle0_zero z)
  rw [squareCycle, squareFundamentalChain, map_sub, map_single, map_single, he1, he0]
  rfl

end

section

open scoped unitInterval Topology

section
variable {X : Type u} [TopologicalSpace X]

variable {x : X} in
theorem basedTriangleSquare_const
    (h : ∀ i : Fin 3,
      face i (ContinuousMap.const (Domain 2) x) = ContinuousMap.const (Domain 1) x) :
    basedTriangleSquare (ContinuousMap.const (Domain 2) x) h = GenLoop.const := rfl

section
variable {n : ℕ}

theorem simplex_face_coordinate_zero (i : Fin (n + 2)) (z : Domain n) :
    (stdSimplex.map (SimplexCategory.δ i) z).val i = 0 := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove z.val) i = 0
  simp [FunOnFinite.linearMap_apply_apply]

def simplexFaceBoundary (i : Fin (n + 2)) : C(Domain n, simplexBoundary (n + 1)) where
  toFun z := ⟨stdSimplex.map (SimplexCategory.δ i) z, ⟨i, simplex_face_coordinate_zero i z⟩⟩
  continuous_toFun := (stdSimplex.continuous_map _).subtype_mk _

def simplexBoundaryPrismCover n :
    C((Σ _ : Fin (n + 2), I × Domain n), I × simplexBoundary (n + 1)) where
  toFun w := (w.2.1, simplexFaceBoundary w.1 w.2.2)
  continuous_toFun := continuous_sigma fun i =>
    continuous_fst.prodMk ((simplexFaceBoundary i).continuous.comp continuous_snd)

theorem simplexBoundaryPrismCover_surjective n :
    Function.Surjective (simplexBoundaryPrismCover n) := by
  rintro ⟨t, z⟩
  obtain ⟨i, hi⟩ := z.property
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z.val i hi
  refine ⟨⟨i, t, w⟩, ?_⟩
  apply Prod.ext
  · rfl
  · exact Subtype.ext hw

/-- A coherent family of homotopies on the faces glues continuously over
the entire boundary. The target need not be Hausdorff. -/
theorem simplex_boundary_glue (H : Fin (n + 2) → C(I × Domain n, X))
    (hH : ∀ i j t z w,
      stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w →
        H i (t, z) = H j (t, w)) :
    ∃ F : C(I × simplexBoundary (n + 1), X),
      ∀ i t z, F (t, simplexFaceBoundary i z) = H i (t, z) := by
  let q := simplexBoundaryPrismCover n
  have hq := simplexBoundaryPrismCover_surjective n
  obtain ⟨r, hr⟩ := hq.hasRightInverse
  let F := fun w => H (r w).1 (r w).2
  have he : ∀ w : (Σ _ : Fin (n + 2), I × Domain n), F (q w) = H w.1 w.2 := by
    intro w
    have htime := congrArg Prod.fst (hr (q w))
    have hpoint := congrArg (fun v : I × simplexBoundary (n + 1) => v.2.val) (hr (q w))
    change (r (q w)).2.1 = w.2.1 at htime
    change stdSimplex.map (SimplexCategory.δ (r (q w)).1) (r (q w)).2.2 =
      stdSimplex.map (SimplexCategory.δ w.1) w.2.2 at hpoint
    change H (r (q w)).1 ((r (q w)).2.1, (r (q w)).2.2) = H w.1 (w.2.1, w.2.2)
    rw [htime]
    exact hH _ _ _ _ _ hpoint
  have hc : Continuous F := by
    apply (Topology.IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr
    have h : Continuous fun w : (Σ _ : Fin (n + 2), I × Domain n) => H w.1 w.2 :=
      continuous_sigma fun i : Fin (n + 2) => (H i).continuous
    convert h using 1
    funext w
    exact he w
  exact ⟨⟨F, hc⟩, fun i t z => he ⟨i, t, z⟩⟩

/-- Simultaneously extend prescribed homotopies on all faces of a simplex. -/
theorem simplex_face_homotopy_extension f
    (H : Fin (n + 2) → C(I × Domain n, X))
    (hH : ∀ i j t z w,
      stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w →
        H i (t, z) = H j (t, w))
    (h0 : ∀ i z, H i (0, z) = face i f z) :
    ∃ g : C(Domain (n + 1), X), ∃ F : f.Homotopy g,
      ∀ i t z,
        F (t, stdSimplex.map (SimplexCategory.δ i) z) = H i (t, z) := by
  obtain ⟨B, hB⟩ := simplex_boundary_glue H hH
  have hz : ∀ z : simplexBoundary (n + 1), B (0, z) = f z := by
    intro z
    obtain ⟨i, hi⟩ := z.property
    obtain ⟨w, hw⟩ := domain_zero_coordinate_face z.val i hi
    have he : simplexFaceBoundary i w = z := Subtype.ext hw
    rw [← he, hB, h0]
    rfl
  obtain ⟨g, F, hF⟩ := simplex_homotopy_extension f B hz
  refine ⟨g, F, ?_⟩
  intro i t z
  exact (hF t (simplexFaceBoundary i z)).trans (hB i t z)

theorem simplex_face_coordinate_succAbove i (z : Domain n) j :
    (stdSimplex.map (SimplexCategory.δ i) z).val (i.succAbove j) = z.val j := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove z.val) (i.succAbove j) = z.val j
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter]

theorem simplex_face_injective i :
    Function.Injective (stdSimplex.map (SimplexCategory.δ i) : Domain n → Domain (n + 1)) := by
  intro z w h
  apply Subtype.ext
  funext j
  have he := congrArg (fun v : Domain (n + 1) => v.val (i.succAbove j)) h
  simpa only [simplex_face_coordinate_succAbove] using he

/-- A point common to two different faces is on the boundary of each face. -/
theorem simplex_face_intersection_boundary i j (hij : i ≠ j)
    z w
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    z ∈ simplexBoundary n ∧ w ∈ simplexBoundary n := by
  have one i j (hij : i ≠ j) z w
      (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
      z ∈ simplexBoundary n := by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    refine ⟨k, ?_⟩
    rw [← simplex_face_coordinate_succAbove, hk, h]
    exact simplex_face_coordinate_zero j w
  grind

/-- The two orders of inserting the missing coordinates give the same face. -/
theorem simplex_double_face_swap i k (q : Domain n) :
    stdSimplex.map (SimplexCategory.δ i) (stdSimplex.map (SimplexCategory.δ k) q) =
      stdSimplex.map (SimplexCategory.δ (i.succAbove k))
        (stdSimplex.map (SimplexCategory.δ (k.predAbove i)) q) := by
  change stdSimplex.map i.succAbove (stdSimplex.map k.succAbove q) =
    stdSimplex.map (i.succAbove k).succAbove (stdSimplex.map (k.predAbove i).succAbove q)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  have he : i.succAbove ∘ k.succAbove =
      (i.succAbove k).succAbove ∘ (k.predAbove i).succAbove := by
    funext a
    exact (Fin.succAbove_succAbove_succAbove_predAbove i k a).symm
  rw [he]

theorem singular_double_face_swap (tau : Simplex X (n + 2))
    i k :
    face k (face i tau) = face (k.predAbove i) (face (i.succAbove k) tau) := by
  apply ContinuousMap.ext
  intro q
  simp only [face_apply, simplex_double_face_swap i k q]

/-- A point in two different faces comes from one common codimension-two face,
with a single parameter in the lower-dimensional simplex. -/
theorem simplex_face_intersection_factor i j (hij : i ≠ j)
    z w
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    ∃ (k l : Fin (n + 2)) (q : Domain n),
      z = stdSimplex.map (SimplexCategory.δ k) q ∧
      w = stdSimplex.map (SimplexCategory.δ l) q ∧
      ∀ a : Domain n,
        stdSimplex.map (SimplexCategory.δ i) (stdSimplex.map (SimplexCategory.δ k) a) =
          stdSimplex.map (SimplexCategory.δ j) (stdSimplex.map (SimplexCategory.δ l) a) := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  have hz : z.val k = 0 := by
    rw [← simplex_face_coordinate_succAbove, hk, h]
    exact simplex_face_coordinate_zero j w
  obtain ⟨q, hq⟩ := domain_zero_coordinate_face z k hz
  have he a := simplex_double_face_swap i k a
  rw [hk] at he
  refine ⟨k, k.predAbove i, q, hq.symm, ?_, he⟩
  apply simplex_face_injective j
  rw [← h, ← hq]
  exact he q

variable (lo : Simplex X n → Simplex X n) (hi : Simplex X (n + 1) → Simplex X (n + 1))
  (L : ∀ tau : Simplex X n, tau.Homotopy (lo tau))
  (H : ∀ tau : Simplex X (n + 1), tau.Homotopy (hi tau))
  (compat : ∀ (tau : Simplex X (n + 1)) (i : Fin (n + 2)) (t : I) (z : Domain n),
    H tau (t, stdSimplex.map (SimplexCategory.δ i) z) = L (face i tau) (t, z))
include compat

/-- Facewise homotopies that agree with one fixed lower-dimensional family
agree on all intersections, including higher-codimension intersections. -/
theorem compatibleFaceHomotopies_coherent tau
    i j t z w
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    H (face i tau) (t, z) = H (face j tau) (t, w) := by
  by_cases hij : i = j
  · subst j
    rw [simplex_face_injective i h]
  · obtain ⟨k, l, q, hz, hw, he⟩ := simplex_face_intersection_factor i j hij z w h
    have hf : face k (face i tau) = face l (face j tau) := by
      apply ContinuousMap.ext
      intro a
      simp only [face_apply, he]
    rw [hz, hw, compat, compat, hf]

/-- A coherent family through dimension `n+1` extends over every simplex of
dimension `n+2`, while preserving the chosen homotopies on its faces exactly. -/
theorem compatibleSimplexHomotopyExtension_exists tau :
    ∃ g : Simplex X (n + 2), ∃ F : tau.Homotopy g,
      ∀ i t z,
        F (t, stdSimplex.map (SimplexCategory.δ i) z) = H (face i tau) (t, z) :=
  simplex_face_homotopy_extension tau (fun i => (H (face i tau)).toContinuousMap)
    (compatibleFaceHomotopies_coherent lo hi L H compat tau)
    fun i z => (H (face i tau)).apply_zero z

end

variable {x : X} in
theorem basedTetrahedron_eq_of_two_zero_coordinates tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    z i j (hij : i ≠ j) (hi : z.val i = 0) (hj : z.val j = 0) :
    tau z = x := by
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z i hi
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  have hz : w.val k = 0 := by
    grind [simplex_face_coordinate_succAbove]
  obtain ⟨q, hq⟩ := domain_zero_coordinate_face w k hz
  have he := congrArg (fun f : Simplex X 1 => f q) (hedge i k)
  simpa only [face_apply, hq, hw, ContinuousMap.const_apply] using he

variable [PathConnectedSpace X]

def vertexNormalizationHomotopy x (tau : Simplex X 0) :
    tau.Homotopy (ContinuousMap.const (Domain 0) x) where
  toFun w := PathConnectedSpace.somePath (tau (stdSimplex.vertex 0)) x w.1
  continuous_toFun := (PathConnectedSpace.somePath ..).continuous.comp continuous_fst
  map_zero_left z := by
    rw [Path.source]
    apply congrArg tau
    apply Subtype.ext
    funext i
    have hz := z.property.2
    simpa [stdSimplex.vertex, show i = 0 by omega] using hz.symm
  map_one_left _ := Path.target _

theorem vertexNormalizationHomotopy_apply (x : X) tau t z :
    vertexNormalizationHomotopy x tau (t, z) = PathConnectedSpace.somePath (tau z) x t := by
  have hz : stdSimplex.vertex 0 = z :=
    by
      apply Subtype.ext
      funext i
      have hz := z.property.2
      simpa [stdSimplex.vertex, show i = 0 by omega] using hz.symm
  change PathConnectedSpace.somePath (tau (stdSimplex.vertex 0)) x t = _
  rw [hz]

/-- Endpoint motion for every edge is chosen from the original endpoint
itself, so different edges incident at that endpoint move it identically. -/
theorem edgeVertexNormalization_exists x (tau : Simplex X 1) :
    ∃ g : Simplex X 1, ∃ F : tau.Homotopy g,
      ∀ t z, z ∈ simplexBoundary 1 →
        F (t, z) = PathConnectedSpace.somePath (tau z) x t := by
  obtain ⟨g, F, hF⟩ := simplex_face_homotopy_extension tau
    (fun i => (vertexNormalizationHomotopy x (face i tau)).toContinuousMap)
    (by
      intro i j t z w h
      change vertexNormalizationHomotopy x (face i tau) (t, z) =
        vertexNormalizationHomotopy x (face j tau) (t, w)
      simp only [vertexNormalizationHomotopy_apply, face_apply]
      exact congrArg (fun a : X => PathConnectedSpace.somePath a x t) (congrArg tau h))
    fun i z => (vertexNormalizationHomotopy x (face i tau)).apply_zero z
  refine ⟨g, F, ?_⟩
  intro t z hz
  obtain ⟨i, hi⟩ := hz
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z i hi
  rw [← hw, hF]
  exact vertexNormalizationHomotopy_apply x (face i tau) t w

def edgeVertexNormalized x (tau : Simplex X 1) :=
  (edgeVertexNormalization_exists x tau).choose

def edgeVertexHomotopy (x : X) tau :=
  (edgeVertexNormalization_exists x tau).choose_spec.choose

theorem edgeVertexHomotopy_boundary (x : X) tau t
    z (hz : z ∈ simplexBoundary 1) :
    edgeVertexHomotopy x tau (t, z) = PathConnectedSpace.somePath (tau z) x t :=
  (edgeVertexNormalization_exists x tau).choose_spec.choose_spec t z hz

theorem simplexOne_vertex_mem_boundary i :
    stdSimplex.vertex i ∈ simplexBoundary 1 := by
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

theorem edgeVertexNormalized_vertex (x : X) tau i :
    edgeVertexNormalized x tau (stdSimplex.vertex i) = x := by
  have he := edgeVertexHomotopy_boundary x tau 1 (stdSimplex.vertex i) (simplexOne_vertex_mem_boundary i)
  simpa [edgeVertexNormalized] using he

end

section
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- Choose paths to the basepoint, choosing the constant path at the basepoint. -/
def stationaryPath (x a : X) : Path a x := if h : a = x then h.symm ▸ Path.refl x else PathConnectedSpace.somePath a x

@[simp] theorem stationaryPath_self (x : X) : stationaryPath x x = Path.refl x := by
  simp [stationaryPath]

def stationaryVertexPath (x a : X) :=
  (stationaryPath x a).trans (Path.refl x)

@[simp] theorem stationaryVertexPath_self (x : X) t :
    stationaryVertexPath x x t = x := by
  simp [stationaryVertexPath, stationaryPath_self, Path.trans_apply]

def stationaryVertexHomotopy x (tau : Simplex X 0) :
    tau.Homotopy (ContinuousMap.const (Domain 0) x) where
  toFun w := stationaryPath x (tau (stdSimplex.vertex 0)) w.1
  continuous_toFun := (stationaryPath ..).continuous.comp continuous_fst
  map_zero_left z := by
    rw [Path.source]
    apply congrArg tau
    apply Subtype.ext
    funext i
    have hz := z.property.2
    simpa [stdSimplex.vertex, show i = 0 by omega] using hz.symm
  map_one_left _ := Path.target _

theorem stationaryVertexHomotopy_apply (x : X) tau t z :
    stationaryVertexHomotopy x tau (t, z) = stationaryPath x (tau z) t := by
  have hz : stdSimplex.vertex 0 = z :=
    by
      apply Subtype.ext
      funext i
      have hz := z.property.2
      simpa [stdSimplex.vertex, show i = 0 by omega] using hz.symm
  change stationaryPath x (tau (stdSimplex.vertex 0)) t = _
  rw [hz]

theorem stationaryEdgeVertexHomotopy_exists x (tau : Simplex X 1) :
    ∃ g : Simplex X 1, ∃ F : tau.Homotopy g,
      ∀ t z, z ∈ simplexBoundary 1 →
        F (t, z) = stationaryPath x (tau z) t := by
  obtain ⟨g, F, hF⟩ := simplex_face_homotopy_extension tau
    (fun i => (stationaryVertexHomotopy x (face i tau)).toContinuousMap)
    (by
      intro i j t z w h
      change stationaryVertexHomotopy x (face i tau) (t, z) =
        stationaryVertexHomotopy x (face j tau) (t, w)
      simp only [stationaryVertexHomotopy_apply, face_apply]
      exact congrArg (fun a : X => stationaryPath x a t) (congrArg tau h))
    fun i z => (stationaryVertexHomotopy x (face i tau)).apply_zero z
  refine ⟨g, F, ?_⟩
  intro t z hz
  obtain ⟨i, hi⟩ := hz
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z i hi
  rw [← hw, hF]
  exact stationaryVertexHomotopy_apply x (face i tau) t w

/-- Coherent edge contractions can be chosen stationary on the constant edge. -/
theorem stationaryEdgeHomotopy_exists (x : X) tau :
    ∃ F : tau.Homotopy (ContinuousMap.const (Domain 1) x),
      (∀ t z, z ∈ simplexBoundary 1 →
        F (t, z) = stationaryVertexPath x (tau z) t) ∧
      (tau = ContinuousMap.const (Domain 1) x → ∀ t z, F (t, z) = x) := by
  by_cases htau : tau = ContinuousMap.const (Domain 1) x
  · subst tau
    refine ⟨ContinuousMap.Homotopy.refl _, ?_, ?_⟩
    · intro t z _
      exact (stationaryVertexPath_self x t).symm
    · intro _ t z
      rfl
  obtain ⟨g, F, hF⟩ := stationaryEdgeVertexHomotopy_exists x tau
  have hg i : g (stdSimplex.vertex i) = x := by
    have h := hF 1 (stdSimplex.vertex i) (simplexOne_vertex_mem_boundary i)
    rw [F.apply_one, Path.target] at h
    exact h
  obtain ⟨G⟩ := singularEdge_nullhomotopic x g (hg 0) (hg 1)
  refine ⟨F.trans G.toHomotopy, ?_, ?_⟩
  · intro t z hz
    rw [ContinuousMap.Homotopy.trans_apply, stationaryVertexPath, Path.trans_apply]
    split_ifs
    · exact hF _ z hz
    · exact G.eq_snd _ hz
  · exact fun h => (htau h).elim

def stationaryEdgeHomotopy (x : X) tau :=
  (stationaryEdgeHomotopy_exists x tau).choose

theorem stationaryEdgeHomotopy_boundary (x : X) tau t
    z (hz : z ∈ simplexBoundary 1) :
    stationaryEdgeHomotopy x tau (t, z) = stationaryVertexPath x (tau z) t :=
  (stationaryEdgeHomotopy_exists x tau).choose_spec.1 t z hz

@[simp] theorem stationaryEdgeHomotopy_constant (x : X) t z :
    stationaryEdgeHomotopy x (ContinuousMap.const (Domain 1) x) (t, z) = x :=
  (stationaryEdgeHomotopy_exists x (ContinuousMap.const (Domain 1) x)).choose_spec.2 rfl t z

theorem stationaryEdgeHomotopies_coherent (x : X) tau
    i j t z w
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    stationaryEdgeHomotopy x (face i tau) (t, z) =
      stationaryEdgeHomotopy x (face j tau) (t, w) := by
  by_cases hij : i = j
  · subst j
    rw [simplex_face_injective i h]
  · obtain ⟨hz, hw⟩ := simplex_face_intersection_boundary i j hij z w h
    rw [stationaryEdgeHomotopy_boundary x _ _ _ hz,
      stationaryEdgeHomotopy_boundary x _ _ _ hw, face_apply, face_apply, h]

/-- Normalize coherently, choosing the identity homotopy whenever the input
triangle already has constant edges. -/
theorem stationaryTriangle_exists x tau :
    ∃ g : Simplex X 2, ∃ F : tau.Homotopy g,
      (∀ i t z,
        F (t, stdSimplex.map (SimplexCategory.δ i) z) =
          stationaryEdgeHomotopy x (face i tau) (t, z)) ∧
      ((∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) → g = tau) := by
  by_cases htau : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x
  · refine ⟨tau, ContinuousMap.Homotopy.refl tau, ?_, fun _ => rfl⟩
    intro i t z
    erw [htau, stationaryEdgeHomotopy_constant]
    exact congrArg (fun f : Simplex X 1 => f z) (htau i)
  · obtain ⟨g, F, hF⟩ := simplex_face_homotopy_extension tau
      (fun i => (stationaryEdgeHomotopy x (face i tau)).toContinuousMap)
      (stationaryEdgeHomotopies_coherent x tau)
      fun i z => (stationaryEdgeHomotopy x (face i tau)).apply_zero z
    exact ⟨g, F, hF, fun h => (htau h).elim⟩

def stationaryTriangle x (tau : Simplex X 2) :=
  (stationaryTriangle_exists x tau).choose

def stationaryTriangleHomotopy (x : X) tau :=
  (stationaryTriangle_exists x tau).choose_spec.choose

theorem stationaryTriangleHomotopy_face (x : X) tau
    i t z :
    stationaryTriangleHomotopy x tau (t, stdSimplex.map (SimplexCategory.δ i) z) =
      stationaryEdgeHomotopy x (face i tau) (t, z) :=
  (stationaryTriangle_exists x tau).choose_spec.choose_spec.1 i t z

theorem stationaryTriangle_face (x : X) tau i :
    face i (stationaryTriangle x tau) = ContinuousMap.const (Domain 1) x := by
  apply ContinuousMap.ext
  intro z
  have h := stationaryTriangleHomotopy_face x tau i 1 z
  rw [(stationaryTriangleHomotopy x tau).apply_one,
    (stationaryEdgeHomotopy x (face i tau)).apply_one] at h
  exact h

theorem stationaryTriangle_eq_of_based (x : X) tau
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) :
    stationaryTriangle x tau = tau :=
  (stationaryTriangle_exists x tau).choose_spec.choose_spec.2 h

/-- The stationary normalization remains coherent on all four faces of every
singular tetrahedron, by the relative homotopy extension property. -/
theorem stationaryTetrahedron_exists x tau :
    ∃ T : Simplex X 3, ∀ i : Fin 4, face i T = stationaryTriangle x (face i tau) := by
  obtain ⟨T, F, hF⟩ := compatibleSimplexHomotopyExtension_exists
    (fun _ => ContinuousMap.const (Domain 1) x) (stationaryTriangle x)
    (stationaryEdgeHomotopy x) (stationaryTriangleHomotopy x)
    (stationaryTriangleHomotopy_face x) tau
  refine ⟨T, ?_⟩
  intro i
  apply ContinuousMap.ext
  intro z
  have h := hF i 1 z
  rw [F.apply_one, (stationaryTriangleHomotopy x (face i tau)).apply_one] at h
  exact h

end

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

def edgeVertexNullHomotopy (x : X) tau :=
  Classical.choice (singularEdge_nullhomotopic x (edgeVertexNormalized x tau)
    (edgeVertexNormalized_vertex x tau 0) (edgeVertexNormalized_vertex x tau 1))

def normalizedEdgeHomotopy (x : X) tau :=
  (edgeVertexHomotopy x tau).trans (edgeVertexNullHomotopy x tau).toHomotopy

def normalizationVertexPath (x a : X) :=
  (PathConnectedSpace.somePath a x).trans (Path.refl x)

/-- Endpoint motion depends only on the original point, for all singular
edges simultaneously; this is the coherence needed for triangle boundaries. -/
theorem normalizedEdgeHomotopy_boundary (x : X) tau t
    z (hz : z ∈ simplexBoundary 1) :
    normalizedEdgeHomotopy x tau (t, z) = normalizationVertexPath x (tau z) t := by
  rw [normalizedEdgeHomotopy, ContinuousMap.Homotopy.trans_apply,
    normalizationVertexPath, Path.trans_apply]
  split_ifs
  · exact edgeVertexHomotopy_boundary x tau _ z hz
  · exact (edgeVertexNullHomotopy x tau).eq_snd _ hz

theorem normalizedEdgeHomotopies_coherent (x : X) tau
    i j t z w
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    normalizedEdgeHomotopy x (face i tau) (t, z) = normalizedEdgeHomotopy x (face j tau) (t, w) := by
  by_cases hij : i = j
  · subst j
    rw [simplex_face_injective i h]
  · obtain ⟨hz, hw⟩ := simplex_face_intersection_boundary i j hij z w h
    rw [normalizedEdgeHomotopy_boundary x _ _ _ hz, normalizedEdgeHomotopy_boundary x _ _ _ hw,
      face_apply, face_apply, h]

theorem normalizedTriangle_exists x tau :
    ∃ g : Simplex X 2, ∃ F : tau.Homotopy g,
      ∀ i t z,
        F (t, stdSimplex.map (SimplexCategory.δ i) z) = normalizedEdgeHomotopy x (face i tau) (t, z) :=
  simplex_face_homotopy_extension tau
    (fun i => (normalizedEdgeHomotopy x (face i tau)).toContinuousMap)
    (normalizedEdgeHomotopies_coherent x tau)
    fun i z => (normalizedEdgeHomotopy x (face i tau)).apply_zero z

def normalizedTriangle x (tau : Simplex X 2) :=
  (normalizedTriangle_exists x tau).choose

def normalizedTriangleHomotopy (x : X) tau :=
  (normalizedTriangle_exists x tau).choose_spec.choose

theorem normalizedTriangleHomotopy_face (x : X) tau
    i t z :
    normalizedTriangleHomotopy x tau (t, stdSimplex.map (SimplexCategory.δ i) z) =
      normalizedEdgeHomotopy x (face i tau) (t, z) :=
  (normalizedTriangle_exists x tau).choose_spec.choose_spec i t z

theorem normalizedTriangle_face (x : X) tau i :
    face i (normalizedTriangle x tau) = ContinuousMap.const (Domain 1) x := by
  apply ContinuousMap.ext
  intro z
  have he := normalizedTriangleHomotopy_face x tau i 1 z
  rw [(normalizedTriangleHomotopy x tau).apply_one, (normalizedEdgeHomotopy x (face i tau)).apply_one] at he
  exact he

end

open scoped Topology
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

def normalizedTriangleChain (x : X) :=
  simplexFamilyMap 2 (normalizedTriangle x)

theorem normalizedTriangleChain_single (x : X) tau r :
    normalizedTriangleChain x (Finsupp.single tau r) = Finsupp.single (normalizedTriangle x tau) r :=
  simplexFamilyMap_single 2 (normalizedTriangle x) tau r

theorem normalizedTriangleChain_difference_bounds (x : X) c (hc : boundary 1 c = 0) :
    normalizedTriangleChain x c - c ∈ LinearMap.range (boundary 2) :=
  coherentPrism_cycle_difference_bounds 1 (fun _ => ContinuousMap.const (Domain 1) x)
    (normalizedTriangle x) (normalizedEdgeHomotopy x) (normalizedTriangleHomotopy x)
    (normalizedTriangleHomotopy_face x) c hc

theorem normalizedTriangleChain_cycle (x : X) c (hc : boundary 1 c = 0) :
    boundary 1 (normalizedTriangleChain x c) = 0 :=
  coherentPrism_preserves_cycles 1 (fun _ => ContinuousMap.const (Domain 1) x)
    (normalizedTriangle x) (normalizedEdgeHomotopy x) (normalizedTriangleHomotopy x)
    (normalizedTriangleHomotopy_face x) c hc

def normalizedCycleMap (x : X) : Chain X 2 →ₗ[ℤ] LinearMap.ker (boundary (X := X) 1) :=
  Finsupp.linearCombination ℤ fun tau =>
    ⟨basedTriangleCycle (normalizedTriangle x tau) x,
      basedTriangleCycle_boundary _ (normalizedTriangle_face x tau)⟩

theorem normalizedCycleMap_single (x : X) tau r :
    (normalizedCycleMap x (Finsupp.single tau r)).val =
      r • basedTriangleCycle (normalizedTriangle x tau) x := by
  simp [normalizedCycleMap]

def constantTriangleFromEdge (x : X) : Chain X 1 →ₗ[ℤ] Chain X 2 :=
  Finsupp.linearCombination ℤ fun _ => Finsupp.single (ContinuousMap.const (Domain 2) x) 1

omit [SimplyConnectedSpace X] in
theorem constantTriangleFromEdge_single (x : X) tau r :
    constantTriangleFromEdge x (Finsupp.single tau r) = Finsupp.single (ContinuousMap.const (Domain 2) x) r := by
  simp [constantTriangleFromEdge, Finsupp.smul_single]

theorem boundary_normalizedTriangle_single (x : X) tau r :
    boundary 1 (Finsupp.single (normalizedTriangle x tau) r) =
      Finsupp.single (ContinuousMap.const (Domain 1) x) r := by
  simp [boundary_two_single, normalizedTriangle_face]

/-- For a cycle, the constant-triangle correction has zero total coefficient.
The resulting chain is a linear combination of based triangle cycles. -/
theorem normalizedCycleMap_val (x : X) c (hc : boundary 1 c = 0) :
    (normalizedCycleMap x c).val = normalizedTriangleChain x c := by
  have he : (LinearMap.ker (boundary 1)).subtype.comp (normalizedCycleMap x) =
      normalizedTriangleChain x - (constantTriangleFromEdge x).comp
        ((boundary 1).comp (normalizedTriangleChain x)) := by
    apply Finsupp.lhom_ext <;> simp_all [normalizedCycleMap_single, normalizedTriangleChain_single, boundary_normalizedTriangle_single, constantTriangleFromEdge_single, basedTriangleCycle, smul_sub, Finsupp.smul_single]
  have hp := DFunLike.congr_fun he c
  change (normalizedCycleMap x c).val = normalizedTriangleChain x c -
    constantTriangleFromEdge x (boundary 1 (normalizedTriangleChain x c)) at hp
  rwa [normalizedTriangleChain_cycle, map_zero, sub_zero] at hp

theorem normalizedCycleMap_class {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) c hc :
    singularCycleClass 1 (normalizedCycleMap x c).val (normalizedCycleMap x c).property =
      singularCycleClass 1 c hc := by
  apply (singularCycleClass_eq_iff 1 ..).mpr
  rw [normalizedCycleMap_val x c hc]
  exact normalizedTriangleChain_difference_bounds x c hc

end FiniteChains.TopologicalSingular

section

open scoped ContinuousMap

namespace FiniteChains.TopologicalSingular

open CategoryTheory AlgebraicTopology

/-- Removing the universe lift from singular simplices is a simplicial
isomorphism, not merely a degreewise bijection. -/
def simplicesMathlibIso (X : TopCat.{0}) :
    simplices X ≅ TopCat.toSSet.obj X :=
  NatIso.ofComponents (fun n => (((simplexCoordinates n.unop.len).symm.arrowCongr (Homeomorph.refl X)).toEquiv.trans
      (TopCat.toSSetObjEquiv X n).symm).toIso) (by
    intro n m a
    apply ConcreteCategory.hom_ext
    intro σ
    change Simplex X n.unop.len at σ
    apply (TopCat.toSSetObjEquiv X m).injective
    apply ContinuousMap.ext
    intro z
    change σ (stdSimplex.map a.unop (simplexCoordinates m.unop.len z)) =
      σ (simplexCoordinates n.unop.len (Convexity.StdSimplex.map a.unop z))
    exact congrArg σ (simplexCoordinates_map a.unop z).symm)

/-- The explicit integral chains agree with Mathlib's free singular chains. -/
def freeComplexMathlibIso X :=
  (alternatingFaceMapComplex (ModuleCat ℤ)).mapIso
    (Functor.isoWhiskerRight (simplicesMathlibIso X) (ModuleCat.free ℤ))

theorem freeComplexMathlibIso_natural {X Y : TopCat} f :
    chainMap f.hom ≫ (freeComplexMathlibIso Y).hom =
      (freeComplexMathlibIso X).hom ≫ AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map f) (ModuleCat.free ℤ)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro σ r
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single σ r)) =
    Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single σ r))
  simp only [Finsupp.mapDomain_single]
  rfl

/-- The actual explicit singular chain complex computes the coefficients and
singular-homology functor occurring in `Whitehead.Acyclic`. -/
def complexMathlibIso X :=
  freeComplexMathlibIso X ≪≫ FiniteChains.freeSingularChainComplexIso X

theorem complexMathlibIso_natural {X Y : TopCat.{0}} f :
    chainMap f.hom ≫ (complexMathlibIso Y).hom =
      (complexMathlibIso X).hom ≫ ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map f := by
  dsimp only [complexMathlibIso, Iso.trans_hom]
  rw [← Category.assoc, freeComplexMathlibIso_natural, Category.assoc,
    FiniteChains.freeSingularChainComplexIso_natural, Category.assoc]

def homologyMathlibIso X n :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).mapIso
    (complexMathlibIso X)

theorem homologyMathlibIso_natural {X Y : TopCat.{0}} f n :
    HomologicalComplex.homologyMap (chainMap f.hom) n ≫ (homologyMathlibIso Y n).hom =
      (homologyMathlibIso X n).hom ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map f := by
  change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map _ =
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map _
  rw [← Functor.map_comp, ← Functor.map_comp, complexMathlibIso_natural]

/-- Homotopy equivalent spaces have isomorphic actual integral singular homology. -/
def mathlibHomologyIsoOfHomotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] e n :=
  (homologyMathlibIso (TopCat.of X) n).symm ≪≫ homologyIsoOfHomotopyEquiv e n ≪≫
    homologyMathlibIso (TopCat.of Y) n

end FiniteChains.TopologicalSingular

namespace Whitehead

open CategoryTheory in
/-- Acyclicity in the original statement is invariant under homotopy equivalence. -/
theorem acyclic_iff_of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : Acyclic X ↔ Acyclic Y := by
  constructor
  · intro h n hn
    exact (h n hn).of_iso
      (FiniteChains.TopologicalSingular.mathlibHomologyIsoOfHomotopyEquiv e n).symm
  · intro h n hn
    exact (h n hn).of_iso
      (FiniteChains.TopologicalSingular.mathlibHomologyIsoOfHomotopyEquiv e n)

end Whitehead

end

namespace FiniteChains.SingularPrism

open TopologicalSingular
open scoped unitInterval
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
  (H : ContinuousMap.Homotopy f g)

theorem prism_one_single_eq_zero_of_constant tau r y
    (h : ∀ t : I, ∀ z, H (t, tau z) = y) : prism H 1 (Finsupp.single tau r) = 0 := by
  have hs i : simplex H tau i = ContinuousMap.const (Domain 2) y := by
    apply ContinuousMap.ext
    intro z
    exact h ..
  simp_all [prism_single, altSum, pow_zero, pow_one]

theorem prism_one_eq_zero_of_constant_on A y
    (hH : ∀ t : I, ∀ a ∈ A, H (t, a) = y) {c : Chain X 1} (hc : c ∈ subChains A 1) :
    prism H 1 c = 0 := by
  obtain ⟨b, rfl⟩ := hc
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b c hb hc => simp only [map_add, hb, hc, add_zero]
  | single tau r =>
    rw [TopologicalSingular.map_single]
    exact prism_one_single_eq_zero_of_constant H _ r y fun t z => hH t _ (tau z).property

end FiniteChains.SingularPrism

namespace FiniteChains.TopologicalSingular

open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {x : X}

/-- An actual homotopy relative to the square boundary gives an explicit
singular three-chain between the associated two-cycles. -/
theorem squareCycle_homotopic_difference_bounds {p q : GenLoop (Fin 2) X x}
    (h : GenLoop.Homotopic p q) :
    squareCycle q - squareCycle p ∈ LinearMap.range (boundary 2) := by
  obtain ⟨H⟩ := h
  refine ⟨SingularPrism.prism H.toHomotopy 2 squareFundamentalChain, ?_⟩
  have he := SingularPrism.prism_identity_succ H.toHomotopy 1 squareFundamentalChain
  have hz := SingularPrism.prism_one_eq_zero_of_constant_on H.toHomotopy
    (Cube.boundary (Fin 2)) x
    (fun t a ha => (H.eq_fst t ha).trans (GenLoop.boundary p a ha))
    squareFundamentalChain_boundary_supported
  rw [hz, add_zero] at he
  exact he

theorem squareCycle_map {Y : Type} [TopologicalSpace Y] {X : Type} [TopologicalSpace X]
    (f : C(X, Y)) {x : X} (p : GenLoop (Fin 2) X x) :
    squareCycle (Whitehead.mapSquare f p) = map f 2 (squareCycle p) := by
  change map (f.comp p.val) 2 squareFundamentalChain = _
  rw [map_comp, LinearMap.comp_apply]
  rfl

def leftSquareSweep (p : GenLoop (Fin 2) X x) :=
  (ContinuousMap.Homotopy.refl p.val).comp leftRectangleSweep

def rightSquareSweep (p : GenLoop (Fin 2) X x) :=
  (ContinuousMap.Homotopy.refl p.val).comp rightRectangleSweep

theorem squareSweep_common_prism (p : GenLoop (Fin 2) X x) :
    SingularPrism.prism (leftSquareSweep p) 1 (Finsupp.single (cubeEdge 0 1) 1) =
      SingularPrism.prism (rightSquareSweep p) 1 (Finsupp.single (cubeEdge 0 0) 1) := by
  rw [SingularPrism.prism_single, SingularPrism.prism_single, SingularPrism.altSum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply congrArg fun tau => Finsupp.single tau 1
  apply ContinuousMap.ext
  intro z
  change p (leftRectangle ((SingularPrism.prismMap i z).1 * squareHalf)
    (cubeEdge 0 1 (SingularPrism.prismMap i z).2)) =
      p (rightRectangle ((SingularPrism.prismMap i z).1 * squareHalf)
        (cubeEdge 0 0 (SingularPrism.prismMap i z).2))
  rw [rectangle_common_edge]

/-- All six outer-edge prisms vanish. The two copies of the moving internal
edge are equal and have opposite signs. -/
theorem squareSweep_boundary_prisms_cancel (p : GenLoop (Fin 2) X x) :
    SingularPrism.prism (leftSquareSweep p) 1 (boundary 1 squareFundamentalChain) +
      SingularPrism.prism (rightSquareSweep p) 1 (boundary 1 squareFundamentalChain) = 0 := by
  have hlh v hv :
      SingularPrism.prism (leftSquareSweep p) 1 (Finsupp.single (cubeEdge 1 v) 1) = 0 :=
    SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
      fun t z => GenLoop.boundary p _ (leftRectangle_horizontal_boundary (t * squareHalf) v hv z)
  have hrh v hv :
      SingularPrism.prism (rightSquareSweep p) 1 (Finsupp.single (cubeEdge 1 v) 1) = 0 :=
    SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
      fun t z => GenLoop.boundary p _ (rightRectangle_horizontal_boundary (t * squareHalf) v hv z)
  have hlo : SingularPrism.prism (leftSquareSweep p) 1 (Finsupp.single (cubeEdge 0 0) 1) = 0 :=
    SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
      fun t z => GenLoop.boundary p _ (leftRectangle_outer_boundary (t * squareHalf) z)
  have hro : SingularPrism.prism (rightSquareSweep p) 1 (Finsupp.single (cubeEdge 0 1) 1) = 0 :=
    SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
      fun t z => GenLoop.boundary p _ (rightRectangle_outer_boundary (t * squareHalf) z)
  simp only [squareFundamentalChain_boundary, map_sub, map_add,
    hlh 0 (Or.inl rfl), hlh 1 (Or.inr rfl), hrh 0 (Or.inl rfl), hrh 1 (Or.inr rfl), hlo, hro]
  rw [squareSweep_common_prism]
  abel

theorem squareSweep_left_start (p : GenLoop (Fin 2) X x) :
    map (p.val.comp (leftRectangle 0)) 2 squareFundamentalChain = 0 := by
  have he : p.val.comp (leftRectangle 0) = ContinuousMap.const _ x := by
    apply ContinuousMap.ext
    intro z
    exact GenLoop.boundary p _ (leftRectangle_zero_boundary z)
  rw [he, squareFundamentalChain, map_sub, map_single, map_single]
  exact sub_self _

/-- Splitting the parameter square into two rectangles changes its pushed
fundamental chain by an explicit singular boundary. -/
theorem squareCycle_rectangle_sum_difference_bounds (p : GenLoop (Fin 2) X x) :
    map (p.val.comp (leftRectangle squareHalf)) 2 squareFundamentalChain +
      map (p.val.comp (rightRectangle squareHalf)) 2 squareFundamentalChain - squareCycle p ∈
        LinearMap.range (boundary 2) := by
  refine ⟨SingularPrism.prism (leftSquareSweep p) 2 squareFundamentalChain +
    SingularPrism.prism (rightSquareSweep p) 2 squareFundamentalChain, ?_⟩
  have hl := SingularPrism.prism_identity_succ (leftSquareSweep p) 1 squareFundamentalChain
  have hr := SingularPrism.prism_identity_succ (rightSquareSweep p) 1 squareFundamentalChain
  rw [squareSweep_left_start, sub_zero] at hl
  conv_rhs at hr => rw [rightRectangle_zero, ContinuousMap.comp_id]
  have hz := squareSweep_boundary_prisms_cancel p
  rw [map_add]
  change _ = _ - map p.val 2 squareFundamentalChain
  linear_combination (norm := abel) hl + hr - hz

end FiniteChains.TopologicalSingular
