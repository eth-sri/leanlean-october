module

public import RequestProject.Horns
public import RequestProject.TopologicalCovers

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.TopologicalSingular

section

open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {x : X}

theorem simplex_face_eq_faceMap {n : ℕ} i (z : Domain n) :
    stdSimplex.map (SimplexCategory.δ i) z = faceMap i z := by
  apply Subtype.ext
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · exact (simplex_face_coordinate_zero i z).trans (faceMap_coe_same i z).symm
  · exact (simplex_face_coordinate_succAbove i z k).trans (faceMap_coe_succAbove i z k).symm

theorem stickSimplex_two_coordinates z :
    (stickSimplex 2 z).val =
      ![1 - (z 0 : ℝ), (z 0) * (1 - (z 1)), (z 0) * (z 1)] := by
  funext i
  fin_cases i
  · exact stickSimplex_succ_zero 1 z
  · rfl
  · change (z 0) * ((z 1 : ℝ) * (stdSimplex.vertex (0 : Fin 1)).val 0) = _
    simp

/-- The triangulation and stick-coordinate parametrizations have exactly the
same boundary, so their comparison requires no orientation convention. -/
theorem squareToTriangle_eq_stickSimplex_on_boundary z
    (hz : z ∈ Cube.boundary (Fin 2)) : squareToTriangle z = stickSimplex 2 z := by
  obtain ⟨i, hi⟩ := hz
  fin_cases i <;> rcases hi with hi | hi
  all_goals
    dsimp at hi
    apply Subtype.ext
    rw [stickSimplex_two_coordinates]
    funext j
    fin_cases j
    all_goals
      simp [squareToTriangle, hi, (z 0).property.1, (z 0).property.2,
        (z 1).property.1, (z 1).property.2,
        sub_nonneg.mpr, sub_nonpos.mpr]

def basedTriangleStickSquare tau
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) :
    GenLoop (Fin 2) X x :=
  ⟨tau.comp (stickSimplex 2), by
    intro z hz
    obtain ⟨i, hi⟩ := stickSimplex_mem_bdry 2 z hz
    exact basedTriangle_eq_of_zero_coordinate tau h _ i hi⟩

theorem basedTriangleSquare_homotopic_stick tau
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) :
    GenLoop.Homotopic (basedTriangleSquare tau h) (basedTriangleStickSquare tau h) :=
  ⟨(simplexLinearHomotopyRel squareToTriangle (stickSimplex 2) (Cube.boundary (Fin 2))
    squareToTriangle_eq_stickSimplex_on_boundary).compContinuousMap tau⟩

theorem basedTriangleStickSquare_pi2_eq tau
    h :
    (Quotient.mk _ (basedTriangleStickSquare tau h) : HomotopyGroup (Fin 2) X x) =
      Quotient.mk _ (basedTriangleSquare tau h) :=
  (Quotient.sound (basedTriangleSquare_homotopic_stick tau h)).symm

/-
The generic codimension-two stick-coordinate lemma below is adapted from
Vilin97/homotopy-groups-lean, c66523531ff172d7f41913d94e56921e790a1b47,
Hurewicz/CubicalShell.lean, Copyright (c) 2026 Vasily Ilin,
released under Apache 2.0. The remaining constructions connect that geometry
to the singular simplex and based-square models in this project.
-/

theorem stickSimplex_mem_codimTwo_of_mem_cubeCodimTwo {d : ℕ} t
    (ht : t ∈ cubeCodimTwo d) : stickSimplex d t ∈ simplexCodimTwo d := by
  obtain ⟨i, j, hij, hi, hj⟩ := ht
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
      let v := Fin.removeNth i t
      have hv : v ∈ Cube.boundary (Fin m) := by
        refine ⟨k, ?_⟩
        change t (i.succAbove k) = 0 ∨ t (i.succAbove k) = 1
        simp_all
      have hrep :=
        (Fin.insertNth_self_removeNth i t).symm
      rw [hrep]
      exact stickSimplex_cubeFace_mem_codimTwo i (t i) hi v hv

def tetrahedronStickShell tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x) : CubicalShell 2 X x where
  map := tau.comp (stickSimplex 3)
  codimTwo z hz := by
    obtain ⟨i, j, hij, hi, hj⟩ := stickSimplex_mem_codimTwo_of_mem_cubeCodimTwo z hz
    exact basedTetrahedron_eq_of_two_zero_coordinates tau hedge _ i j hij hi hj

theorem tetrahedronStickShell_upperFaceLoop tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x) i :
    (tetrahedronStickShell tau hedge).upperFaceLoop i =
      basedTriangleStickSquare (face i.castSucc tau) (hedge i.castSucc) := by
  apply GenLoop.ext
  intro z
  change tau (stickSimplex 3 (cubeFace i 1 z)) =
    tau (stdSimplex.map (SimplexCategory.δ i.castSucc) (stickSimplex 2 z))
  rw [stickSimplex_cubeFace_one, simplex_face_eq_faceMap]

theorem tetrahedronStickShell_lowerLastFaceLoop tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x) :
    (tetrahedronStickShell tau hedge).lowerFaceLoop 2 =
      basedTriangleStickSquare (face 3 tau) (hedge 3) := by
  apply GenLoop.ext
  intro z
  change tau (stickSimplex 3 (cubeFace (Fin.last 2) 0 z)) =
    tau (stdSimplex.map (SimplexCategory.δ 3) (stickSimplex 2 z))
  rw [stickSimplex_cubeFace_last_zero, simplex_face_eq_faceMap]
  rfl

theorem tetrahedronStickShell_lower_constant tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    i (hi : i ≠ Fin.last 2) :
    (tetrahedronStickShell tau hedge).IsConstantFace i 0 := by
  intro t ht
  have hrep : t = cubeFace i 0 (Fin.removeNth i t) := by
    change t = i.insertNth 0 (Fin.removeNth i t)
    simpa
  rw [hrep]
  obtain ⟨j, k, hjk, hj, hk⟩ :=
    stickSimplex_cubeFace_zero_mem_codimTwo i hi (Fin.removeNth i t)
  exact basedTetrahedron_eq_of_two_zero_coordinates tau hedge _ j k hjk hj hk

theorem tetrahedronStickShell_upper_constant tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    i (hi : face i.castSucc tau = ContinuousMap.const (Domain 2) x) :
    (tetrahedronStickShell tau hedge).IsConstantFace i 1 := by
  intro t ht
  have hrep : t = cubeFace i 1 (Fin.removeNth i t) := by
    change t = i.insertNth 1 (Fin.removeNth i t)
    simpa
  rw [hrep]
  change tau (stickSimplex 3 (cubeFace i 1 (Fin.removeNth i t))) = x
  rw [stickSimplex_cubeFace_one, ← simplex_face_eq_faceMap]
  exact congrArg (fun f : Simplex X 2 => f (stickSimplex 2 (Fin.removeNth i t))) hi

def tetrahedronFacePi2Class tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    (i : Fin 4) : Additive (HomotopyGroup (Fin 2) X x) :=
  Additive.ofMul (Quotient.mk _ (basedTriangleSquare (face i tau) (hedge i)))

theorem tetrahedronStickShell_upperFaceClass tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x) i :
    (tetrahedronStickShell tau hedge).upperFaceClass i =
      tetrahedronFacePi2Class tau hedge i.castSucc := by
  unfold CubicalShell.upperFaceClass tetrahedronFacePi2Class
  rw [tetrahedronStickShell_upperFaceLoop, basedTriangleStickSquare_pi2_eq]

theorem tetrahedronStickShell_lowerLastFaceClass tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x) :
    (tetrahedronStickShell tau hedge).lowerFaceClass 2 =
      tetrahedronFacePi2Class tau hedge 3 := by
  unfold CubicalShell.lowerFaceClass tetrahedronFacePi2Class
  rw [tetrahedronStickShell_lowerLastFaceLoop, basedTriangleStickSquare_pi2_eq]

/-- The genuine pi2 multiplication relation for a tetrahedron whose first
face is constant. This is the final-index simplicial multiplication case. -/
theorem tetrahedronStickShell_face_relation tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    (hzero : face 0 tau = ContinuousMap.const (Domain 2) x) :
    tetrahedronFacePi2Class tau hedge 1 + tetrahedronFacePi2Class tau hedge 3 =
      tetrahedronFacePi2Class tau hedge 2 := by
  let S := tetrahedronStickShell tau hedge
  have hleading : S.LeadingFacesConstant := by
    intro i
    have hi := Fin.eq_zero i
    subst i
    exact ⟨tetrahedronStickShell_lower_constant tau hedge 0 (by decide),
      tetrahedronStickShell_upper_constant tau hedge 0 hzero⟩
  have h := S.lastTwoFaceClass_relation hleading
  change S.upperFaceClass 1 + S.lowerFaceClass 2 = S.upperFaceClass 2 + S.lowerFaceClass 1 at h
  have hlower :=
    S.lowerFaceClass_eq_zero 1 (tetrahedronStickShell_lower_constant tau hedge 1 (by decide))
  rw [hlower, add_zero] at h
  simpa only [S, tetrahedronStickShell_upperFaceClass,
    tetrahedronStickShell_lowerLastFaceClass,
    show (1 : Fin 3).castSucc = 1 by decide,
    show (2 : Fin 3).castSucc = 2 by decide] using h

end

variable {X : Type} [TopologicalSpace X] {n : ℕ} in
/-- Fill a horn using the actual singular-simplex and face operators of this
project. Agreement is required only where the prescribed faces intersect. -/
theorem singular_horn_filler_exists i
    (g : ∀ j : Fin (n + 2), j ≠ i → Simplex X n)
    (hg : ∀ j k hj hk
      z w,
      stdSimplex.map (SimplexCategory.δ j) z = stdSimplex.map (SimplexCategory.δ k) w →
      g j hj z = g k hk w) :
    ∃ tau : Simplex X (n + 1), ∀ j hj, face j tau = g j hj := by
  let faces :=
    fun k => g (i.succAbove k) (Fin.succAbove_ne i k)
  have hfaces : SimplexHornFaceCompatible i faces := by
    intro j k z w h
    apply hg (i.succAbove j) (i.succAbove k)
    simpa only [simplex_face_eq_faceMap] using h
  let tau := simplexHornFiller i faces hfaces
  refine ⟨tau, ?_⟩
  intro j hj
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  apply ContinuousMap.ext
  intro z
  change tau (stdSimplex.map (SimplexCategory.δ (i.succAbove k)) z) = faces k z
  rw [simplex_face_eq_faceMap]
  exact simplexHornFiller_face i faces hfaces k z

section
variable {X : Type u} [TopologicalSpace X] {n : ℕ}

def singularDegeneracy (i : Fin (n + 1)) tau := (simplices X).σ i tau

@[simp] theorem singular_degeneracy_const i (x : X) :
    singularDegeneracy i (ContinuousMap.const (Domain n) x) =
      ContinuousMap.const (Domain (n + 1)) x := rfl

@[simp] theorem singular_face_degeneracy_self i (tau : Simplex X n) :
    face i.castSucc (singularDegeneracy i tau) = tau :=
  CategoryTheory.ConcreteCategory.congr_hom (simplices X).δ_comp_σ_self tau

@[simp] theorem singular_face_degeneracy_succ i (tau : Simplex X n) :
    face i.succ (singularDegeneracy i tau) = tau :=
  CategoryTheory.ConcreteCategory.congr_hom (simplices X).δ_comp_σ_succ tau

theorem singular_face_degeneracy_le i j
    (h : i ≤ j.castSucc) (tau : Simplex X (n + 1)) :
    face i.castSucc (singularDegeneracy j.succ tau) =
      singularDegeneracy j (face i tau) :=
  CategoryTheory.ConcreteCategory.congr_hom ((simplices X).δ_comp_σ_of_le h) tau

theorem singular_face_degeneracy_gt i j
    (h : j.castSucc < i) (tau : Simplex X (n + 1)) :
    face i.succ (singularDegeneracy j.castSucc tau) =
      singularDegeneracy j (face i tau) :=
  CategoryTheory.ConcreteCategory.congr_hom ((simplices X).δ_comp_σ_of_gt h) tau

/-- Algebraic face compatibility suffices for a genuine topological horn filler. -/
theorem singular_horn_filler_of_face_compatible {Y : Type} [TopologicalSpace Y]
    i (g : ∀ j : Fin (n + 3), j ≠ i → Simplex Y (n + 1))
    (hg : ∀ j k
      hj hk,
      face k (g j hj) = face (k.predAbove j) (g (j.succAbove k) hk)) :
    ∃ tau : Simplex Y (n + 2), ∀ j hj,
      face j tau = g j hj := by
  apply singular_horn_filler_exists i g
  intro j k hj hk z w h
  by_cases hjk : j = k
  · subst k
    have hzw := simplex_face_injective j h
    subst w
    rfl
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hjk)
  have hz : z.val a = 0 := by
    rw [← simplex_face_coordinate_succAbove, ha, h]
    exact simplex_face_coordinate_zero k w
  obtain ⟨q, hq⟩ := domain_zero_coordinate_face z a hz
  have hw : w = stdSimplex.map (SimplexCategory.δ (a.predAbove j)) q := by
    apply simplex_face_injective k
    rw [← h, ← hq]
    simpa only [ha] using simplex_double_face_swap j a q
  have hka : j.succAbove a ≠ i := by simpa only [ha] using hk
  have he := congrArg (fun t : Simplex Y n => t q) (hg j a hj hka)
  simpa only [face_apply, ha, hq, hw] using he

end

section
variable {X : Type} [TopologicalSpace X]

/-- The missing face of a four-dimensional horn, with its four faces computed.
This is an existence theorem for actual continuous singular tetrahedra. -/
theorem singular_four_horn_missing_one T0 T2 T3 T4
    (h02 : face 1 T0 = face 0 T2)
    (h03 : face 2 T0 = face 0 T3)
    (h04 : face 3 T0 = face 0 T4)
    (h23 : face 2 T2 = face 2 T3)
    (h24 : face 3 T2 = face 2 T4)
    (h34 : face 3 T3 = face 3 T4) :
    ∃ W : Simplex X 3,
      face 0 W = face 0 T0 ∧ face 1 W = face 1 T2 ∧
      face 2 W = face 1 T3 ∧ face 3 W = face 1 T4 := by
  let g := ![T0, T0, T2, T3, T4]
  have hg : ∀ j k (hj : j ≠ 1) (hk : j.succAbove k ≠ 1),
      face k (g j) = face (k.predAbove j) (g (j.succAbove k)) := by
    intro j k hj hk
    fin_cases j <;> fin_cases k <;>
      simp_all [g, Fin.succAbove, Fin.predAbove] <;> rfl
  obtain ⟨S, hS⟩ := singular_horn_filler_of_face_compatible 1
    (fun j _ => g j) hg
  refine ⟨face 1 S, ?_, ?_, ?_, ?_⟩
  · have h := singular_double_face_swap S 1 0
    simpa [g, show (1 : Fin 5).succAbove 0 = 0 from rfl,
      show (0 : Fin 4).predAbove 1 = 0 from rfl, hS] using h
  · have h := singular_double_face_swap S 1 1
    simpa [g, show (1 : Fin 5).succAbove 1 = 2 from rfl,
      show (1 : Fin 4).predAbove 1 = 1 from rfl, hS] using h
  · have h := singular_double_face_swap S 1 2
    simpa [g, show (1 : Fin 5).succAbove 2 = 3 from rfl,
      show (2 : Fin 4).predAbove 1 = 1 from rfl, hS] using h
  · have h := singular_double_face_swap S 1 3
    simpa [g, show (1 : Fin 5).succAbove 3 = 4 from rfl,
      show (3 : Fin 4).predAbove 1 = 1 from rfl, hS] using h

variable {x : X}

/-- A singular triangle whose three edges are the constant edge at `x`. -/
structure PointedSingularTriangle (X : Type) [TopologicalSpace X] (x : X) where
  map : Simplex X 2
  based : ∀ i : Fin 3, face i map = ContinuousMap.const (Domain 1) x

namespace PointedSingularTriangle

def pi2 (a : PointedSingularTriangle X x) :
    Additive (HomotopyGroup (Fin 2) X x) :=
  Additive.ofMul (Quotient.mk _ (basedTriangleSquare a.map a.based))

def constant x : PointedSingularTriangle X x :=
  ⟨ContinuousMap.const (Domain 2) x, fun _ => rfl⟩

@[simp] theorem constant_pi2 (x : X) : (constant x).pi2 = 0 := rfl

theorem pi2_congr (a b : PointedSingularTriangle X x) (h : a.map = b.map) :
    a.pi2 = b.pi2 := by
  cases a <;> simp_all

theorem degeneracy_zero_faces (a : PointedSingularTriangle X x) i :
    face i (singularDegeneracy 0 a.map) =
      ![a.map, a.map, (constant x).map, (constant x).map] i := by
  fin_cases i
  · exact singular_face_degeneracy_self 0 a.map
  · exact singular_face_degeneracy_succ 0 a.map
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_gt 1 0 (by decide) a.map
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_gt 2 0 (by decide) a.map

theorem degeneracy_one_faces (a : PointedSingularTriangle X x) i :
    face i (singularDegeneracy 1 a.map) =
      ![(constant x).map, a.map, a.map, (constant x).map] i := by
  fin_cases i
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_le 0 0 (by decide) a.map
  · exact singular_face_degeneracy_self 1 a.map
  · exact singular_face_degeneracy_succ 1 a.map
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_gt 2 1 (by decide) a.map

theorem degeneracy_two_faces (a : PointedSingularTriangle X x) i :
    face i (singularDegeneracy 2 a.map) =
      ![(constant x).map, (constant x).map, a.map, a.map] i := by
  fin_cases i
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_le 0 1 (by decide) a.map
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_le 1 1 (by decide) a.map
  · exact singular_face_degeneracy_self 2 a.map
  · exact singular_face_degeneracy_succ 2 a.map

theorem tetrahedron_face_pi2 tau
    hedge
    i (a : PointedSingularTriangle X x) (ha : face i tau = a.map) :
    tetrahedronFacePi2Class tau hedge i = a.pi2 := by
  change (PointedSingularTriangle.mk (face i tau) (hedge i)).pi2 = a.pi2
  exact pi2_congr _ _ ha

/-- Multiplication obtained from the cubical shell when the first face is constant. -/
theorem first_face_constant_relation (a b c : PointedSingularTriangle X x)
    tau
    (hfaces : ∀ i : Fin 4,
      face i tau = ![(constant x).map, a.map, b.map, c.map] i) :
    a.pi2 + c.pi2 = b.pi2 := by
  have hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x := by
    intro i j
    rw [hfaces]
    fin_cases i <;> simp [a.based, b.based, c.based, constant]
    rfl
  have h := tetrahedronStickShell_face_relation tau hedge (hfaces 0)
  rw [tetrahedron_face_pi2 tau hedge 1 a (hfaces 1),
    tetrahedron_face_pi2 tau hedge 3 c (hfaces 3),
    tetrahedron_face_pi2 tau hedge 2 b (hfaces 2)] at h
  exact h

end PointedSingularTriangle

/-- Fill three pointed triangles and verify that every edge of the filler,
including the edges of its missing triangular face, is constant. -/
theorem pointed_triangle_horn_exists i
    (a : Fin 4 → PointedSingularTriangle X x) :
    ∃ tau : Simplex X 3,
      (∀ j (_hj : j ≠ i), face j tau = (a j).map) ∧
      (∀ j k,
        face k (face j tau) = ContinuousMap.const (Domain 1) x) := by
  obtain ⟨tau, htau⟩ := singular_horn_filler_of_face_compatible i
    (fun j _ => (a j).map) (by
      intro j k hj hk
      rw [(a j).based, (a (j.succAbove k)).based])
  refine ⟨tau, htau, ?_⟩
  intro j k
  by_cases hj : j = i
  · subst j
    rw [singular_double_face_swap,
      htau (i.succAbove k) (Fin.succAbove_ne i k), (a (i.succAbove k)).based]
  · rw [htau j hj, (a j).based]

end

open scoped unitInterval Topology
variable {X : Type} [TopologicalSpace X] {x : X}

theorem stickSimplex_isQuotientMap d : Topology.IsQuotientMap (stickSimplex d) :=
  Topology.IsQuotientMap.of_surjective_continuous (stickSimplex_surjective d)
    (stickSimplex d).continuous

/-- The only identifications made by stick coordinates occur on the boundary,
where a based cubical map is constant. -/
theorem genLoop_constant_on_stick_fiber d (p : GenLoop (Fin d) X x)
    t u (h : stickSimplex d t = stickSimplex d u) : p t = p u := by
  have hbd : t ∈ Cube.boundary (Fin d) ↔ u ∈ Cube.boundary (Fin d) := by
    rw [← stickSimplex_mem_bdry_iff, ← stickSimplex_mem_bdry_iff, h]
  by_cases ht : t ∈ Cube.boundary (Fin d)
  · simp_all [GenLoop.boundary]
  · exact congrArg p (stickSimplex_injective_of_not_mem_boundary d t u ht
      (fun hu => ht (hbd.mpr hu)) h)

/-- Every actual based square factors continuously through the stick-coordinate
triangle, exactly rather than merely up to free homotopy. -/
theorem pointed_triangle_stick_represents_square p :
    ∃ a : PointedSingularTriangle X x, basedTriangleStickSquare a.map a.based = p := by
  let f := fun z => p (stickSimplex_surjective 2 z).choose
  have hf t :=
    genLoop_constant_on_stick_fiber 2 p _ t
      (stickSimplex_surjective 2 (stickSimplex 2 t)).choose_spec
  have hc := (stickSimplex_isQuotientMap 2).continuous_iff.mpr (by
    have he : f ∘ stickSimplex 2 = p := funext hf
    rw [he]
    exact p.val.continuous)
  let tau : Simplex X 2 := ⟨f, hc⟩
  have hbased : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x := by
    intro i
    apply ContinuousMap.ext
    intro z
    change p (stickSimplex_surjective 2 (stdSimplex.map (SimplexCategory.δ i) z)).choose = x
    apply GenLoop.boundary p
    apply (stickSimplex_mem_bdry_iff 2 _).mp
    rw [(stickSimplex_surjective 2 (stdSimplex.map (SimplexCategory.δ i) z)).choose_spec]
    exact ⟨i, simplex_face_coordinate_zero i z⟩
  refine ⟨⟨tau, hbased⟩, ?_⟩
  apply GenLoop.ext
  exact hf

theorem pointed_triangle_represents_pi2 p :
    ∃ a : PointedSingularTriangle X x,
      a.pi2 = Additive.ofMul (Quotient.mk _ p) := by
  obtain ⟨a, ha⟩ := pointed_triangle_stick_represents_square p
  refine ⟨a, ?_⟩
  have h := basedTriangleStickSquare_pi2_eq a.map a.based
  rw [ha] at h
  exact congrArg Additive.ofMul h.symm

theorem pointed_triangle_pi2_surjective :
    Function.Surjective (PointedSingularTriangle.pi2 (x := x)) := by
  intro q
  obtain ⟨p, hp⟩ := Quotient.exists_rep q.toMul
  obtain ⟨a, ha⟩ := pointed_triangle_represents_pi2 p
  exact ⟨a, ha.trans (congrArg Additive.ofMul hp)⟩

end FiniteChains.TopologicalSingular

namespace FiniteChains.TopologicalSingular.PointedSingularTriangle

variable {X : Type} [TopologicalSpace X] {x : X} in
/-- Move the constant face from the last index to the first using a genuine
four-dimensional horn filling, and apply the cubical multiplication relation. -/
theorem last_face_constant_relation (a b c : PointedSingularTriangle X x)
    tau
    (hfaces : ∀ i : Fin 4,
      face i tau = ![a.map, b.map, c.map, (constant x).map] i) :
    a.pi2 + c.pi2 = b.pi2 := by
  obtain ⟨W, h0, h1, h2, h3⟩ := singular_four_horn_missing_one
    (singularDegeneracy 2 a.map) (singularDegeneracy 1 c.map)
    tau (singularDegeneracy 0 a.map)
    (by simp [degeneracy_two_faces, degeneracy_one_faces])
    (by simp [degeneracy_two_faces, hfaces])
    (by simp [degeneracy_two_faces, degeneracy_zero_faces])
    (by simp [degeneracy_one_faces, hfaces])
    (by simp [degeneracy_one_faces, degeneracy_zero_faces])
    (by simp [hfaces, degeneracy_zero_faces])
  have hW : ∀ i : Fin 4,
      face i W = ![(constant x).map, c.map, b.map, a.map] i := by
    intro i
    fin_cases i <;> simp_all [degeneracy_two_faces, degeneracy_one_faces,
      degeneracy_zero_faces]
  have h := first_face_constant_relation c b a W hW
  exact (add_comm a.pi2 c.pi2).trans h

end FiniteChains.TopologicalSingular.PointedSingularTriangle

namespace FiniteChains.TopologicalSingular

section
variable {X : Type} [TopologicalSpace X]

section
variable {x : X}

namespace PointedSingularTriangle

/-- The four actual pi2 classes on the boundary of a based-edge tetrahedron
satisfy the alternating relation, without any assumption that a face is constant. -/
theorem tetrahedron_relation (a b c d : PointedSingularTriangle X x)
    tau
    (hfaces : ∀ i : Fin 4, face i tau = ![a.map, b.map, c.map, d.map] i) :
    a.pi2 + c.pi2 = b.pi2 + d.pi2 := by
  obtain ⟨U, hU, hedgeU⟩ := pointed_triangle_horn_exists 1
    ![constant x, constant x, c, d]
  let e : PointedSingularTriangle X x := ⟨face 1 U, hedgeU 1⟩
  have hUfaces : ∀ i : Fin 4,
      face i U = ![(constant x).map, e.map, c.map, d.map] i := by
    intro i
    fin_cases i
    · exact hU 0 (by decide)
    · rfl
    · exact hU 2 (by decide)
    · exact hU 3 (by decide)
  have he := first_face_constant_relation e c d U hUfaces
  obtain ⟨W, h0, h1, h2, h3⟩ := singular_four_horn_missing_one
    (singularDegeneracy 0 a.map) tau U (singularDegeneracy 2 d.map)
    (by simp [degeneracy_zero_faces, hfaces])
    (by simp [degeneracy_zero_faces, hUfaces])
    (by simp [degeneracy_zero_faces, degeneracy_two_faces])
    (by simp [hfaces, hUfaces])
    (by simp [hfaces, degeneracy_two_faces])
    (by simp [hUfaces, degeneracy_two_faces])
  have hWfaces : ∀ i : Fin 4,
      face i W = ![a.map, b.map, e.map, (constant x).map] i := by
    intro i
    fin_cases i <;> simp_all [degeneracy_zero_faces, degeneracy_two_faces]
  have hab := last_face_constant_relation a b e W hWfaces
  calc
    a.pi2 + c.pi2 = a.pi2 + (e.pi2 + d.pi2) := by rw [he]
    _ = (a.pi2 + e.pi2) + d.pi2 := (add_assoc ..).symm
    _ = b.pi2 + d.pi2 := by rw [hab]

end PointedSingularTriangle

theorem tetrahedron_pi2_general_face_relation tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x) :
    tetrahedronFacePi2Class tau hedge 0 + tetrahedronFacePi2Class tau hedge 2 =
      tetrahedronFacePi2Class tau hedge 1 + tetrahedronFacePi2Class tau hedge 3 := by
  let a : Fin 4 → PointedSingularTriangle X x := fun i => ⟨face i tau, hedge i⟩
  exact PointedSingularTriangle.tetrahedron_relation (a 0) (a 1) (a 2) (a 3) tau
    (by intro i; fin_cases i <;> rfl)

/-- The alternating boundary of every singular tetrahedron with constant edges
vanishes in the genuine second homotopy group. -/
theorem tetrahedron_pi2_alternating_sum_eq_zero tau
    (hedge : ∀ i j,
      face j (face i tau) = ContinuousMap.const (Domain 1) x) :
    ∑ i : Fin 4, (-1) ^ (i : ℕ) • tetrahedronFacePi2Class tau hedge i = 0 := by
  have hsum {A : Type} [AddCommGroup A] (f : Fin 4 → A) :
      ∑ i : Fin 4, (-1) ^ (i : ℕ) • f i = (f 0 + f 2) - (f 1 + f 3) := by
    norm_num [Fin.sum_univ_four]
    abel
  simp [hsum, tetrahedron_pi2_general_face_relation]

end

variable [SimplyConnectedSpace X]

def stationaryPointedTriangle x (tau : Simplex X 2) :
    PointedSingularTriangle X x :=
  ⟨stationaryTriangle x tau, stationaryTriangle_face x tau⟩

def stationaryPi2Chain (x : X) :=
  Finsupp.linearCombination ℤ fun tau => (stationaryPointedTriangle x tau).pi2

theorem stationaryPi2Chain_single_of_based x (a : PointedSingularTriangle X x) r :
    stationaryPi2Chain x (Finsupp.single a.map r) = r • a.pi2 := by
  rw [stationaryPi2Chain, Finsupp.linearCombination_single]
  apply congrArg fun v : Additive (HomotopyGroup (Fin 2) X x) => r • v
  apply PointedSingularTriangle.pi2_congr
  exact stationaryTriangle_eq_of_based x a.map a.based

theorem stationaryPi2Chain_basedTriangleCycle x (a : PointedSingularTriangle X x) :
    stationaryPi2Chain x (basedTriangleCycle a.map x) = a.pi2 := by
  rw [basedTriangleCycle, map_sub, stationaryPi2Chain_single_of_based]
  have hc := stationaryPi2Chain_single_of_based x (PointedSingularTriangle.constant x) 1
  change stationaryPi2Chain x (Finsupp.single (ContinuousMap.const (Domain 2) x) 1) =
    1 • (PointedSingularTriangle.constant x).pi2 at hc
  simp_all

theorem stationaryPi2Chain_boundary_single (x : X) tau :
    stationaryPi2Chain x (boundary 2 (Finsupp.single tau 1)) = 0 := by
  obtain ⟨T, hT⟩ := stationaryTetrahedron_exists x tau
  have hedge : ∀ i j,
      face j (face i T) = ContinuousMap.const (Domain 1) x := by
    intro i j
    rw [hT, stationaryTriangle_face]
  have h := tetrahedron_pi2_alternating_sum_eq_zero T hedge
  convert h using 1
  rw [boundary_single, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  simp only [stationaryPi2Chain, Finsupp.linearCombination_single, one_smul]
  apply congrArg fun v : Additive (HomotopyGroup (Fin 2) X x) => (-1) ^ (i : ℕ) • v
  exact (PointedSingularTriangle.tetrahedron_face_pi2 T hedge i
    (stationaryPointedTriangle x (face i tau)) (hT i)).symm

theorem stationaryPi2Chain_comp_boundary (x : X) :
    (stationaryPi2Chain x).comp (boundary 2) = 0 := by
  apply Finsupp.lhom_ext
  intro tau r
  change stationaryPi2Chain x (boundary 2 (Finsupp.single tau r)) = 0
  have hs : Finsupp.single tau r = r • Finsupp.single tau 1 := by simp
  rw [hs, map_smul, map_smul, stationaryPi2Chain_boundary_single, smul_zero]

theorem stationaryPi2Chain_boundary (x : X) b :
    stationaryPi2Chain x (boundary 2 b) = 0 :=
  DFunLike.congr_fun (stationaryPi2Chain_comp_boundary x) b

end

section

open CategoryTheory AlgebraicTopology
open scoped Topology

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homology class obtained from an actual based square. The relative
homotopy proof supplies the required three-dimensional singular filling. -/
def pi2CycleClass x : HomotopyGroup (Fin 2) X x → (complex X).homology 2 :=
  Quotient.lift (fun p => singularCycleClass 1 (squareCycle p) (squareCycle_boundary p))
    fun _ _ h => (singularCycleClass_eq_iff 1 _ _ _ _).mpr
      (squareCycle_homotopic_difference_bounds h.symm)

theorem pi2CycleClass_mk (x : X) p :
    pi2CycleClass x (Quotient.mk _ p) = singularCycleClass 1 (squareCycle p) (squareCycle_boundary p) := rfl

theorem pi2CycleClass_one (x : X) : pi2CycleClass x 1 = 0 := by
  change singularCycleClass 1 (squareCycle GenLoop.const) (squareCycle_boundary _) = 0
  simp [squareCycle_const, singularCycleClass_zero]

theorem pi2CycleClass_natural (f : C(X, Y)) x z :
    (HomologicalComplex.homologyMap (chainMap f) 2) (pi2CycleClass x z) =
      pi2CycleClass (f x) (Whitehead.pi2Map f x z) := by
  induction z using Quotient.inductionOn with
  | h p =>
    change (HomologicalComplex.homologyMap (chainMap f) 2)
      (singularCycleClass 1 (squareCycle p) (squareCycle_boundary p)) = singularCycleClass 1
        (squareCycle (Whitehead.mapSquare f p)) (squareCycle_boundary _)
    simpa only [squareCycle_map] using
      (singularCycleClass_natural f 1 (squareCycle p) (squareCycle_boundary p))

/-- The canonical degree-two Hurewicz function lands in the exact integral
singular homology functor used by Whitehead's statement. Additivity and the
simply-connected isomorphism theorem are separate obligations. -/
def singularHurewicz2 x :=
  fun z => (homologyMathlibIso (TopCat.of X) 2).hom (pi2CycleClass x z)

theorem singularHurewicz2_one (x : X) : singularHurewicz2 x 1 = 0 := by
  rw [singularHurewicz2, pi2CycleClass_one]
  exact map_zero (homologyMathlibIso (TopCat.of X) 2).hom.hom

theorem singularHurewicz2_natural (f : C(X, Y)) x z :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)).hom (singularHurewicz2 x z)) =
        singularHurewicz2 (f x) (Whitehead.pi2Map f x z) := by
  have he := congrArg (fun g => g (pi2CycleClass x z))
    (homologyMathlibIso_natural (TopCat.ofHom f) 2)
  change (homologyMathlibIso (TopCat.of Y) 2).hom
    ((HomologicalComplex.homologyMap (chainMap f) 2) (pi2CycleClass x z)) =
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom (singularHurewicz2 x z)) at he
  rw [pi2CycleClass_natural] at he
  exact he.symm

theorem singularHurewicz2_pushdown_zero_of_killsPi2 (f : C(X, Y)) (hf : Whitehead.KillsPi2 f)
    x z :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)).hom (singularHurewicz2 x z)) = 0 := by
  rw [singularHurewicz2_natural, (Whitehead.killsPi2_iff f).mp hf x z, singularHurewicz2_one]

end

variable {X : Type} [TopologicalSpace X] {x : X}

theorem squareCycle_transAt_difference_bounds (p q : GenLoop (Fin 2) X x) :
    squareCycle p + squareCycle q - squareCycle (GenLoop.transAt 0 p q) ∈
      LinearMap.range (boundary 2) := by
  have he := squareCycle_rectangle_sum_difference_bounds (GenLoop.transAt 0 p q)
  rwa [transAt_leftRectangle, transAt_rightRectangle] at he

theorem squareCycleClass_transAt (p q : GenLoop (Fin 2) X x) :
    singularCycleClass 1 (squareCycle (GenLoop.transAt 0 p q)) (squareCycle_boundary _) =
      singularCycleClass 1 (squareCycle p) (squareCycle_boundary p) +
        singularCycleClass 1 (squareCycle q) (squareCycle_boundary q) := by
  rw [← singularCycleClass_add]
  apply Eq.symm
  exact (singularCycleClass_eq_iff 1 ..).mpr (squareCycle_transAt_difference_bounds p q)

theorem pi2CycleClass_mul (x : X) a b :
    pi2CycleClass x (a * b) = pi2CycleClass x a + pi2CycleClass x b := by
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
      calc
        _ = pi2CycleClass x (Quotient.mk _ (GenLoop.transAt 0 q p)) :=
          congrArg (pi2CycleClass x) HomotopyGroup.mul_spec
        _ = _ := by
          simp [pi2CycleClass_mk, squareCycleClass_transAt, add_comm]

/-- Vanishing of the genuine Hurewicz image is exactly the existence of an
integral singular filling of the square's fundamental cycle. -/
theorem singularHurewicz2_mk_eq_zero_iff p :
    singularHurewicz2 x (Quotient.mk _ p) = 0 ↔
      ∃ b : Chain X 3, boundary 2 b = squareCycle p := by
  have hi := (ModuleCat.mono_iff_injective (homologyMathlibIso (TopCat.of X) 2).hom).mp
    inferInstance
  have he : singularHurewicz2 x (Quotient.mk _ p) = 0 ↔
      singularCycleClass 1 (squareCycle p) (squareCycle_boundary p) = 0 := by
    constructor
    · intro h
      apply hi
      rw [map_zero]
      exact h
    · intro h
      change (homologyMathlibIso (TopCat.of X) 2).hom
        (singularCycleClass 1 (squareCycle p) (squareCycle_boundary p)) = 0
      rw [h, map_zero]
  rw [he]
  constructor
  · intro h
    have hc := (singularCycleClass_eq_iff 1 (squareCycle p) 0 (squareCycle_boundary p) (map_zero _)).mp
      (h.trans (singularCycleClass_zero 1).symm)
    simpa only [sub_zero, LinearMap.mem_range] using hc
  · intro h
    have hc := (singularCycleClass_eq_iff 1 (squareCycle p) 0 (squareCycle_boundary p) (map_zero _)).mpr
      (by simpa only [sub_zero, LinearMap.mem_range] using h)
    exact hc.trans (singularCycleClass_zero 1)

end

variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] in
/-- A vanishing genuine Hurewicz class forces the actual based homotopy class
to be trivial. Every square is first represented by a pointed triangle; the
stationary normalization detects its class and kills its singular filling. -/
theorem singularHurewicz2_eq_zero_iff (x : X) q :
    singularHurewicz2 x q = 0 ↔ q = 1 := by
  constructor
  · intro hq
    obtain ⟨a, ha⟩ := pointed_triangle_pi2_surjective (Additive.ofMul q)
    have hrep : (Quotient.mk _ (basedTriangleSquare a.map a.based) :
        HomotopyGroup (Fin 2) X x) = q := congrArg Additive.toMul ha
    rw [← hrep] at hq
    obtain ⟨b, hb⟩ := (singularHurewicz2_mk_eq_zero_iff
      (basedTriangleSquare a.map a.based)).mp hq
    have hzero := stationaryPi2Chain_boundary x b
    simp_all [squareCycle_basedTriangleSquare, stationaryPi2Chain_basedTriangleCycle]
  · rintro rfl
    exact singularHurewicz2_one x

open CategoryTheory AlgebraicTopology

section

open scoped Topology

section
variable {X : Type} [TopologicalSpace X]

def pi2CycleClassAddHom x :
    Additive (HomotopyGroup (Fin 2) X x) →+ (complex X).homology 2 := {
    toFun := fun a => pi2CycleClass x a.toMul
    map_zero' := pi2CycleClass_one x
    map_add' := fun a b => pi2CycleClass_mul x a.toMul b.toMul }

def pi2CycleClassLinear x :
    Additive (HomotopyGroup (Fin 2) X x) →ₗ[ℤ] (complex X).homology 2 where
  toFun := pi2CycleClassAddHom x
  map_add' := (pi2CycleClassAddHom x).map_add
  map_smul' r a := by
    exact (map_zsmul (pi2CycleClassAddHom x) r a).trans
      (int_smul_eq_zsmul inferInstance r _).symm

variable [SimplyConnectedSpace X]

/-- A finite integral chain is sent to the sum of actual based squares
representing its normalized triangles. -/
def normalizedPi2Chain x :
    Chain X 2 →ₗ[ℤ] Additive (HomotopyGroup (Fin 2) X x) :=
  Finsupp.linearCombination ℤ fun tau => Additive.ofMul
    (Quotient.mk _ (basedTriangleSquare (normalizedTriangle x tau) (normalizedTriangle_face x tau)))

theorem normalizedPi2Chain_class_linear (x : X) :
    (pi2CycleClassLinear x).comp (normalizedPi2Chain x) =
      (singularCycleClassLinear 1).comp (normalizedCycleMap x) := by
  apply Finsupp.lhom_ext
  intro tau r
  simp only [LinearMap.comp_apply, normalizedPi2Chain, normalizedCycleMap,
    Finsupp.linearCombination_single]
  rw [(pi2CycleClassLinear x).map_smul, (singularCycleClassLinear 1).map_smul]
  apply congrArg fun b : (complex X).homology 2 =>
    (inferInstance : Module ℤ ((complex X).homology 2)).smul r b
  change pi2CycleClass x
    (Quotient.mk _ (basedTriangleSquare (normalizedTriangle x tau) (normalizedTriangle_face x tau))) =
      singularCycleClass 1 (basedTriangleCycle (normalizedTriangle x tau) x)
        (basedTriangleCycle_boundary _ (normalizedTriangle_face x tau))
  simp only [pi2CycleClass_mk, squareCycle_basedTriangleSquare]

theorem normalizedPi2Chain_class (x : X) c hc :
    pi2CycleClass x (normalizedPi2Chain x c).toMul = singularCycleClass 1 c hc := by
  have he := DFunLike.congr_fun (normalizedPi2Chain_class_linear x) c
  exact he.trans (normalizedCycleMap_class x c hc)

theorem pi2CycleClass_surjective (x : X) : Function.Surjective (pi2CycleClass x) := by
  intro q
  obtain ⟨c, hc, hq⟩ := singularCycleClass_representative 1 q
  exact ⟨(normalizedPi2Chain x c).toMul, (normalizedPi2Chain_class x c hc).trans hq⟩

/-- Surjectivity of the genuine degree-two Hurewicz homomorphism, with the
actual Mathlib integral singular homology as codomain. -/
theorem singularHurewicz2_surjective (x : X) : Function.Surjective (singularHurewicz2 x) := by
  intro q
  obtain ⟨h, hh⟩ := (ModuleCat.epi_iff_surjective (homologyMathlibIso (TopCat.of X) 2).hom).mp
    inferInstance q
  obtain ⟨a, ha⟩ := pi2CycleClass_surjective x h
  refine ⟨a, ?_⟩
  change (homologyMathlibIso (TopCat.of X) 2).hom (pi2CycleClass x a) = q
  simp_all

end

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]

/-- A map killing actual pi2 kills every H2 class when its domain is simply
connected, since the Hurewicz images exhaust that domain's H2. -/
theorem singularH2_pushdown_zero_of_killsPi2 (x : X) (f : C(X, Y)) (hf : Whitehead.KillsPi2 f)
    q :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom q) = 0 := by
  obtain ⟨a, rfl⟩ := singularHurewicz2_surjective x q
  exact singularHurewicz2_pushdown_zero_of_killsPi2 f hf x a

theorem singularH2_map_eq_zero_of_killsPi2 (x : X) (f : C(X, Y)) (hf : Whitehead.KillsPi2 f) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  exact singularH2_pushdown_zero_of_killsPi2 x f hf q

end

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A zero map on integral H2 kills actual pi2 if the target is simply connected. -/
theorem killsPi2_of_singularH2_map_eq_zero [SimplyConnectedSpace Y]
    (f : C(X, Y))
    (hf : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)) = 0) : Whitehead.KillsPi2 f := by
  apply (Whitehead.killsPi2_iff f).mpr
  intro x q
  apply (singularHurewicz2_eq_zero_iff (f x) _).mp
  rw [← singularHurewicz2_natural f x q, hf]
  rfl

theorem killsPi2_iff_singularH2_map_eq_zero [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (x : X) (f : C(X, Y)) :
    Whitehead.KillsPi2 f ↔
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)) = 0 :=
  ⟨singularH2_map_eq_zero_of_killsPi2 x f, killsPi2_of_singularH2_map_eq_zero f⟩

end FiniteChains.TopologicalSingular
