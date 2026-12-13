module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

namespace FiniteChains.TopologicalSingular

section

open scoped Topology Topology.Homotopy unitInterval

section
variable {d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
Adapted to Lean 4.28.0 from Vilin97/homotopy-groups-lean, commit
c66523531ff172d7f41913d94e56921e790a1b47.
The simplex-specific dependency has been removed; cube-face definitions
are copied from the same revision of Hurewicz/StickSimplex.lean.
-/
/-! ### Cubical shells in a pointed space -/

/-- Insert a fixed coordinate into a cube. -/
def cubeFace {d : ℕ} (i : Fin (d + 1)) (a : I) : C(I^Fin d, I^Fin (d + 1)) where
  toFun t := i.insertNth a t
  continuous_toFun := by
    fun_prop

@[simp]
theorem cubeFace_apply_same {d : ℕ} i a (t : I^Fin d) :
    cubeFace i a t i = a := by
  simp [cubeFace]

@[simp]
theorem cubeFace_apply_succAbove {d : ℕ} i a
    t (j : Fin d) :
    cubeFace i a t (i.succAbove j) = t j := by
  simp [cubeFace]

/-- The codimension-two cubical skeleton: at least two distinct coordinates are endpoints. -/
def cubeCodimTwo d : Set (I^Fin d) :=
  {t | ∃ i j : Fin d, i ≠ j ∧ (t i = 0 ∨ t i = 1) ∧ (t j = 0 ∨ t j = 1)}

theorem cubeFace_mem_cubeCodimTwo {d : ℕ} i a
    (ha : a = 0 ∨ a = 1) t (ht : t ∈ Cube.boundary (Fin d)) :
    cubeFace i a t ∈ cubeCodimTwo (d + 1) := by
  obtain ⟨j, hj⟩ := ht
  refine ⟨i, i.succAbove j, (Fin.succAbove_ne i j).symm, ?_, ?_⟩
  · simpa using ha
  · simpa using hj

/-! ### The two routes around a square -/

/-- The bottom edge of the unit square, directed from left to right. -/
def squareBottom : Path ((0, 0) : I × I) (1, 0) where
  toFun t := (t, 0)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The right edge of the unit square, directed from bottom to top. -/
def squareRight : Path ((1, 0) : I × I) (1, 1) where
  toFun t := (1, t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The left edge of the unit square, directed from bottom to top. -/
def squareLeft : Path ((0, 0) : I × I) (0, 1) where
  toFun t := (0, t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The top edge of the unit square, directed from left to right. -/
def squareTop : Path ((0, 1) : I × I) (1, 1) where
  toFun t := (t, 1)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The bottom-then-right route around the unit square. -/
def squareBottomRight :=
  squareBottom.trans squareRight

/-- The left-then-top route around the unit square. -/
def squareLeftTop :=
  squareLeft.trans squareTop

/-- Convex interpolation across the square gives a path homotopy between its two monotone
edge routes. -/
def squareBoundaryHomotopy :
    Path.Homotopy squareBottomRight squareLeftTop where
  toFun p :=
    (Set.Icc.convexComb (squareBottomRight p.2).1 (squareLeftTop p.2).1 p.1,
      Set.Icc.convexComb (squareBottomRight p.2).2 (squareLeftTop p.2).2 p.1)
  continuous_toFun := by
    fun_prop
  map_zero_left t := by
    simp
  map_one_left t := by
    simp
  prop' s t ht := by
    aesop

@[simp]
theorem cubeFace_last_eq_snoc {m : ℕ} a t :
    cubeFace (Fin.last m) a t = Fin.snoc t a := by
  simp [cubeFace]

@[simp]
theorem cubeFace_penultimate_snoc {m : ℕ} a b t :
    cubeFace (Fin.last m).castSucc a (Fin.snoc t b) = Fin.snoc (Fin.snoc t a) b := by
  funext j
  induction j using Fin.lastCases with
  | last =>
      have hlast : (Fin.last m).castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
        simp
      rw [← hlast, cubeFace_apply_succAbove]
      simp
  | cast j =>
      induction j using Fin.lastCases <;> simp_all [cubeFace, Fin.insertNth_apply_below, Fin.snoc]

@[simp]
theorem update_last_eq_snoc_init {m : ℕ} (t : I^Fin (m + 1)) a :
    Function.update t (Fin.last m) a = Fin.snoc (Fin.init t) a := by
  conv_lhs => rw [← Fin.snoc_init_self t]
  exact Fin.update_snoc_last ..

/-- The convex sweep from the bottom-right route to the left-top route, with `m` passive
coordinates prepended. -/
def squareSweepCube m :
    C(I × (I^Fin (m + 1)), I^Fin (m + 2)) where
  toFun st :=
    Fin.snoc (Fin.snoc (Fin.init st.2) (squareBoundaryHomotopy (st.1, st.2 (Fin.last m))).1)
      (squareBoundaryHomotopy (st.1, st.2 (Fin.last m))).2
  continuous_toFun := by
    fun_prop

/-- Pointwise concatenation formula with the unclamped half-interval coordinates exposed. -/
theorem genLoop_transAt_apply_path {N : Type*} [DecidableEq N] i
    (f g : Ω^ N X x) t :
    (GenLoop.transAt i f g).val t =
      if h : (t i : ℝ) ≤ 1 / 2 then
        f (Function.update t i
          ⟨2 * t i, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨(t i).2.1, h⟩⟩)
      else
        g (Function.update t i
          ⟨2 * t i - 1, unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 h).le, (t i).2.2⟩⟩) := by
  change (if (t i : ℝ) ≤ 1 / 2 then
      f (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i)))
    else g (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i - 1)))) = _
  split_ifs with h
  · rw [Set.projIcc_of_mem]
  · rw [Set.projIcc_of_mem]

/-- A cubical shell is a map on a cube which collapses the codimension-two skeleton to the
chosen basepoint. -/
structure CubicalShell (d : ℕ) (X : Type*) [TopologicalSpace X] (x : X) where
  /-- The map on the ambient `(d+1)`-cube. -/
  map : C(I^Fin (d + 1), X)
  /-- The map is constant on the codimension-two cubical skeleton. -/
  codimTwo (t : I^Fin (d + 1)) (ht : t ∈ cubeCodimTwo (d + 1)) : map t = x

namespace CubicalShell

/-- The facet of a cubical shell at coordinate `i` and endpoint `a`, as a based generalized
loop. -/
def faceLoop (S : CubicalShell d X x) (i : Fin (d + 1)) (a : I)
    (ha : a = 0 ∨ a = 1) : Ω^ (Fin d) X x :=
  ⟨S.map.comp (cubeFace i a), fun t ht ↦ S.codimTwo _
    (cubeFace_mem_cubeCodimTwo i a ha t ht)⟩

/-- The lower facet loop. -/
def lowerFaceLoop (S : CubicalShell d X x) i :=
  S.faceLoop i 0 (Or.inl rfl)

/-- The upper facet loop. -/
def upperFaceLoop (S : CubicalShell d X x) i :=
  S.faceLoop i 1 (Or.inr rfl)

/-- The sweep starts at the concatenation of the last lower face with the penultimate upper
face. -/
theorem squareSweepCube_zero {m : ℕ} (S : CubicalShell (m + 1) X x)
    t :
    S.map (squareSweepCube m (0, t)) =
      (GenLoop.transAt (Fin.last m) (S.lowerFaceLoop (Fin.last (m + 1)))
        (S.upperFaceLoop (Fin.last m).castSucc)).val t := by
  change S.map (Fin.snoc (Fin.snoc (Fin.init t)
    (squareBoundaryHomotopy (0, t (Fin.last m))).1)
    (squareBoundaryHomotopy (0, t (Fin.last m))).2) = _
  rw [ContinuousMap.HomotopyWith.apply_zero, squareBottomRight]
  simp only [Path.coe_toContinuousMap]
  rw [Path.trans_apply, genLoop_transAt_apply_path]
  split_ifs with h
  · change S.map _ = S.map (cubeFace (Fin.last (m + 1)) 0 _)
    apply congrArg S.map
    rw [cubeFace_last_eq_snoc, update_last_eq_snoc_init]
    rfl
  · change S.map _ = S.map (cubeFace (Fin.last m).castSucc 1 _)
    apply congrArg S.map
    rw [update_last_eq_snoc_init, cubeFace_penultimate_snoc]
    rfl

/-- The sweep ends at the concatenation of the penultimate lower face with the last upper
face. -/
theorem squareSweepCube_one {m : ℕ} (S : CubicalShell (m + 1) X x)
    t :
    S.map (squareSweepCube m (1, t)) =
      (GenLoop.transAt (Fin.last m) (S.lowerFaceLoop (Fin.last m).castSucc)
        (S.upperFaceLoop (Fin.last (m + 1)))).val t := by
  change S.map (Fin.snoc (Fin.snoc (Fin.init t)
    (squareBoundaryHomotopy (1, t (Fin.last m))).1)
    (squareBoundaryHomotopy (1, t (Fin.last m))).2) = _
  rw [ContinuousMap.HomotopyWith.apply_one, squareLeftTop]
  simp only [Path.coe_toContinuousMap]
  rw [Path.trans_apply, genLoop_transAt_apply_path]
  split_ifs with h
  · change S.map _ = S.map (cubeFace (Fin.last m).castSucc 0 _)
    apply congrArg S.map
    rw [update_last_eq_snoc_init, cubeFace_penultimate_snoc]
    rfl
  · change S.map _ = S.map (cubeFace (Fin.last (m + 1)) 1 _)
    apply congrArg S.map
    rw [cubeFace_last_eq_snoc, update_last_eq_snoc_init]
    rfl

/-- A facet of the ambient cube is constant at the shell basepoint. -/
def IsConstantFace (S : CubicalShell d X x) (i : Fin (d + 1)) a :=
  ∀ t : I^Fin (d + 1), t i = a → S.map t = x

theorem faceLoop_eq_const (S : CubicalShell d X x) i a
    ha (h : S.IsConstantFace i a) :
    S.faceLoop i a ha = GenLoop.const := by
  aesop

theorem lowerFaceLoop_eq_const (S : CubicalShell d X x) i
    (h : S.IsConstantFace i 0) :
    S.lowerFaceLoop i = GenLoop.const :=
  S.faceLoop_eq_const i 0 (Or.inl rfl) h

/-- All facets in the first `m` directions are constant, leaving only the last two coordinate
pairs potentially nonconstant. -/
def LeadingFacesConstant {m : ℕ} (S : CubicalShell (m + 1) X x) :=
  ∀ i : Fin m,
    S.IsConstantFace i.castSucc.castSucc 0 ∧ S.IsConstantFace i.castSucc.castSucc 1

/-- The square filling relates the two concatenations formed by the last four facets. -/
theorem lastTwoFaceLoops_homotopic {m : ℕ} (S : CubicalShell (m + 1) X x)
    (h : S.LeadingFacesConstant) :
    GenLoop.Homotopic
      (GenLoop.transAt (Fin.last m) (S.lowerFaceLoop (Fin.last (m + 1)))
        (S.upperFaceLoop (Fin.last m).castSucc))
      (GenLoop.transAt (Fin.last m) (S.lowerFaceLoop (Fin.last m).castSucc)
        (S.upperFaceLoop (Fin.last (m + 1)))) := by
  refine ⟨{
    toFun := fun st ↦ S.map (squareSweepCube m st)
    continuous_toFun := S.map.continuous.comp (squareSweepCube m).continuous
    map_zero_left := S.squareSweepCube_zero
    map_one_left := S.squareSweepCube_one
    prop' := fun s t ht ↦ ?_ }⟩
  have hstart := (GenLoop.transAt (Fin.last m) (S.lowerFaceLoop (Fin.last (m + 1)))
    (S.upperFaceLoop (Fin.last m).castSucc)).property t ht
  apply Eq.trans ?_ hstart.symm
  obtain ⟨j, hj⟩ := ht
  obtain ⟨i, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
  · rcases h i with ⟨hi0, hi1⟩
    rcases hj with hj | hj
    · exact hi0 _ (by simpa [squareSweepCube, Fin.init_def] using hj)
    · exact hi1 _ (by simpa [squareSweepCube, Fin.init_def] using hj)
  · rcases hj with hj | hj
    · apply S.codimTwo
      refine ⟨(Fin.last m).castSucc, Fin.last (m + 1),
        Fin.castSucc_ne_last (Fin.last m), Or.inl ?_, Or.inl ?_⟩
      · simp [squareSweepCube, hj]
      · simp [squareSweepCube, hj]
    · apply S.codimTwo
      refine ⟨(Fin.last m).castSucc, Fin.last (m + 1),
        Fin.castSucc_ne_last (Fin.last m), Or.inr ?_, Or.inr ?_⟩
      · simp [squareSweepCube, hj]
      · simp [squareSweepCube, hj]

/-- The additive homotopy class of a lower facet. -/
def lowerFaceClass (S : CubicalShell d X x) (i : Fin (d + 1)) : Additive (HomotopyGroup (Fin d) X x) :=
  Additive.ofMul ⟦S.lowerFaceLoop i⟧

/-- The additive homotopy class of an upper facet. -/
def upperFaceClass (S : CubicalShell d X x) (i : Fin (d + 1)) : Additive (HomotopyGroup (Fin d) X x) :=
  Additive.ofMul ⟦S.upperFaceLoop i⟧

theorem lowerFaceClass_eq_zero [Nonempty (Fin d)] (S : CubicalShell d X x)
    i (h : S.IsConstantFace i 0) :
    S.lowerFaceClass i = 0 := by
  simp_all [lowerFaceClass, S.lowerFaceLoop_eq_const, HomotopyGroup.one_def]

/-- The four face classes around the last-coordinate square satisfy the square boundary
relation. -/
theorem lastTwoFaceClass_relation {m : ℕ} [Nontrivial (Fin (m + 1))]
    (S : CubicalShell (m + 1) X x) (h : S.LeadingFacesConstant) :
    S.upperFaceClass (Fin.last m).castSucc + S.lowerFaceClass (Fin.last (m + 1)) =
      S.upperFaceClass (Fin.last (m + 1)) + S.lowerFaceClass (Fin.last m).castSucc := by
  have hq :
      ((· * ·) : HomotopyGroup (Fin (m + 1)) X x →
          HomotopyGroup (Fin (m + 1)) X x → HomotopyGroup (Fin (m + 1)) X x)
        ⟦S.upperFaceLoop (Fin.last m).castSucc⟧ ⟦S.lowerFaceLoop (Fin.last (m + 1))⟧ =
      ((· * ·) : HomotopyGroup (Fin (m + 1)) X x →
          HomotopyGroup (Fin (m + 1)) X x → HomotopyGroup (Fin (m + 1)) X x)
        ⟦S.upperFaceLoop (Fin.last (m + 1))⟧ ⟦S.lowerFaceLoop (Fin.last m).castSucc⟧ := by
    simpa [HomotopyGroup.mul_spec (i := Fin.last m)] using Quotient.sound (S.lastTwoFaceLoops_homotopic h)
  exact congrArg Additive.ofMul hq

end CubicalShell

end

variable {j : ℕ}

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
Adapted from Vilin97/homotopy-groups-lean, commit
c66523531ff172d7f41913d94e56921e790a1b47, Hurewicz/StickSimplex.lean
and elementary face definitions from Hurewicz/SimplexGlue.lean.
The heavy singular-homology imports are replaced by local cubical geometry.
-/
/-! ### The stick-breaking cube-to-simplex map -/

/-- The boundary of the standard `j`-simplex: the points with a vanishing coordinate. -/
def bdry j : Set (stdSimplex ℝ (Fin (j + 1))) := {x | ∃ i, x.1 i = 0}

/-- The `i`-th face inclusion `|Δ^j| → |Δ^{j+1}|`, inserting a zero in slot `i`. -/
def faceMap (i : Fin (j + 2)) (x : stdSimplex ℝ (Fin (j + 1))) : stdSimplex ℝ (Fin (j + 2)) :=
  ⟨i.insertNth 0 x.1, by
    refine ⟨(Fin.forall_iff_succAbove i).2 ⟨?_, fun k => ?_⟩, ?_⟩
    · simp
    · simpa using x.2.1 k
    · simp [Fin.sum_univ_succAbove, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add, x.2.2]⟩

@[simp]
theorem faceMap_coe_same (i : Fin (j + 2)) x :
    (faceMap i x).1 i = 0 := by
  simp [faceMap]

@[simp]
theorem faceMap_coe_succAbove i x (k : Fin (j + 1)) :
    (faceMap i x).1 (i.succAbove k) = x.1 k := by
  simp [faceMap]

theorem faceMap_mem_bdry i x :
    faceMap i x ∈ bdry (j + 1) := ⟨i, faceMap_coe_same i x⟩

/-- The stick-breaking map from the `d`-cube to the standard `d`-simplex. -/
def stickSimplex : (d : ℕ) → C(I^Fin d, stdSimplex ℝ (Fin (d + 1)))
  | 0 => ContinuousMap.const _ (stdSimplex.vertex 0)
  | d + 1 =>
      { toFun := fun t =>
          ⟨Fin.cons (1 - (t 0))
              fun i => (t 0) * stickSimplex d (fun j => t j.succ) i, by
            constructor
            · intro i
              refine Fin.cases ?_ (fun j => ?_) i
              · exact sub_nonneg.mpr (t 0).2.2
              · exact mul_nonneg (t 0).2.1
                  ((stickSimplex d fun j => t j.succ).property.1 j)
            · rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              rw [← Finset.mul_sum, stdSimplex.sum_eq_one]
              ring⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          apply continuous_pi
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero]
            fun_prop
          · simp only [Fin.cons_succ]
            have htail : Continuous fun t : I^Fin (d + 1) => fun k : Fin d => t k.succ := by
              fun_prop
            have hrec :=
              (stickSimplex d).continuous.comp htail
            exact (by fun_prop : Continuous fun t : I^Fin (d + 1) => (t 0 : ℝ)).mul
              (((continuous_apply j).comp continuous_subtype_val).comp hrec) }

@[simp]
theorem stickSimplex_succ_zero d t :
    stickSimplex (d + 1) t 0 = 1 - (t 0) :=
  rfl

@[simp]
theorem stickSimplex_succ_succ d t i :
    stickSimplex (d + 1) t i.succ =
      (t 0) * stickSimplex d (fun j => t j.succ) i :=
  rfl

theorem stickSimplex_succ_val d t :
    (⇑(stickSimplex (d + 1) t)) =
      (Fin.cons (1 - (t 0 : ℝ))
        fun i => (t 0 : ℝ) * stickSimplex d (fun j => t j.succ) i) :=
  rfl

theorem stickSimplex_cons_val d a t :
    (⇑(stickSimplex (d + 1) (Fin.cons a t))) =
      (Fin.cons (1 - (a : ℝ))
        fun i => (a : ℝ) * stickSimplex d t i) := rfl

/-! ### Cubical faces -/

theorem cubeFace_zero_eq_cons {d : ℕ} a t :
    cubeFace 0 a t = (Fin.cons a t : I^Fin (d + 1)) := Fin.insertNth_zero' a t

theorem cubeFace_succ_eq_cons {d : ℕ} i a
    t :
    cubeFace i.succ a t =
      (Fin.cons (t 0) (cubeFace i a (Fin.tail t)) : I^Fin (d + 2)) := by
  change i.succ.insertNth a t =
    (Fin.cons (t 0) (i.insertNth a (Fin.tail t)) : I^Fin (d + 2))
  simpa using Fin.insertNth_succ_cons i a (t 0) (Fin.tail t)

/-! ### Compatibility with simplex faces -/

theorem faceMap_zero_val {d : ℕ} s :
    (⇑(faceMap (0 : Fin (d + 2)) s)) =
      (Fin.cons (0 : ℝ) (⇑s : Fin (d + 1) → ℝ)) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · rfl

theorem faceMap_succ_val {d : ℕ} (i : Fin (d + 1))
    s :
    (⇑(faceMap i.succ s)) =
      (Fin.cons (s 0)
        (i.insertNth (0 : ℝ) fun j : Fin d => s j.succ)) := by
  change (@Fin.insertNth (d + 1) (fun _ : Fin (d + 2) => ℝ) i.succ
      0 (⇑s)) = _
  rw [← Fin.cons_self_tail (⇑s : Fin (d + 1) → ℝ), Fin.insertNth_succ_cons]
  rfl

theorem mul_insertNth_zero {d : ℕ} i a f :
    (fun j : Fin (d + 1) => a *
        (@Fin.insertNth d (fun _ : Fin (d + 1) => ℝ) i 0 f) j) =
      @Fin.insertNth d (fun _ : Fin (d + 1) => ℝ) i 0
        fun j : Fin d => a * f j := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp
  · simp

/-- The stick-breaking map sends every upper cube face to the simplex face with the same
index. -/
theorem stickSimplex_cubeFace_one : ∀ d i t,
    stickSimplex (d + 1) (cubeFace i 1 t) = faceMap i.castSucc (stickSimplex d t) := by
  intro d
  induction d with
  | zero =>
      intro i t
      have hi := Fin.eq_zero i
      subst i
      have hinput : cubeFace 0 1 t =
          (Fin.cons 1 t) := by
        change Fin.insertNth 0 1 t = (Fin.cons 1 t : I^Fin 1)
        exact Fin.insertNth_zero' 1 t
      rw [hinput]
      apply stdSimplex.ext
      rw [stickSimplex_cons_val,
        show (0 : Fin 1).castSucc = 0 by rfl, faceMap_zero_val]
      norm_num
  | succ d ih =>
      intro i t
      refine Fin.cases ?_ (fun i => ?_) i
      · have hinput : cubeFace 0 1 t =
            (Fin.cons 1 t) := by
          change Fin.insertNth 0 1 t = (Fin.cons 1 t : I^Fin (d + 2))
          exact Fin.insertNth_zero' 1 t
        rw [hinput]
        apply stdSimplex.ext
        rw [stickSimplex_cons_val,
          show (0 : Fin (d + 2)).castSucc = 0 by rfl,
          faceMap_zero_val]
        norm_num
      · have hinput : cubeFace i.succ 1 t =
            (Fin.cons (t 0) (cubeFace i 1 (Fin.tail t))) := by
          erw [← Fin.cons_self_tail t]
          exact Fin.insertNth_succ_cons i 1 (t 0) (Fin.tail t)
        rw [hinput]
        apply stdSimplex.ext
        rw [stickSimplex_cons_val,
          show i.succ.castSucc = i.castSucc.succ by rfl,
          faceMap_succ_val]
        simp only [stickSimplex_succ_zero, stickSimplex_succ_succ]
        apply congrArg fun f : Fin (d + 2) → ℝ =>
          (Fin.cons (1 - (t 0 : ℝ)) f : Fin (d + 3) → ℝ)
        rw [ih]
        change (fun j : Fin (d + 2) => (t 0) *
            (@Fin.insertNth (d + 1) (fun _ : Fin (d + 2) => ℝ) i.castSucc 0
              (⇑(stickSimplex d (Fin.tail t)))) j) =
          @Fin.insertNth (d + 1) (fun _ : Fin (d + 2) => ℝ) i.castSucc 0
            fun j : Fin (d + 1) => (t 0) *
              stickSimplex d (Fin.tail t) j
        exact mul_insertNth_zero i.castSucc (t 0)
          (⇑(stickSimplex d (Fin.tail t)))

/-- The final lower cube face is the final simplex face. -/
theorem stickSimplex_cubeFace_last_zero : ∀ d t,
    stickSimplex (d + 1) (cubeFace (Fin.last d) 0 t) =
      faceMap (Fin.last (d + 1)) (stickSimplex d t) := by
  intro d
  induction d with
  | zero =>
      intro t
      have hinput : cubeFace (Fin.last 0) 0 t = (Fin.cons 0 t) := by
        change Fin.insertNth 0 0 t = (Fin.cons 0 t : I^Fin 1)
        exact Fin.insertNth_zero' 0 t
      rw [hinput]
      apply stdSimplex.ext
      rw [stickSimplex_cons_val,
        show Fin.last 1 = (0 : Fin 1).succ by rfl,
        faceMap_succ_val]
      funext j
      fin_cases j <;> norm_num [stickSimplex]
  | succ d ih =>
      intro t
      have hinput : cubeFace (Fin.last (d + 1)) 0 t =
          (Fin.cons (t 0) (cubeFace (Fin.last d) 0 (Fin.tail t))) := by
        erw [← Fin.cons_self_tail t]
        exact Fin.insertNth_succ_cons (Fin.last d) 0 (t 0) (Fin.tail t)
      rw [hinput]
      apply stdSimplex.ext
      rw [stickSimplex_cons_val,
        show Fin.last (d + 2) = (Fin.last (d + 1)).succ by rfl,
        faceMap_succ_val]
      simp only [stickSimplex_succ_zero, stickSimplex_succ_succ]
      apply congrArg fun f : Fin (d + 2) → ℝ =>
        (Fin.cons (1 - (t 0 : ℝ)) f : Fin (d + 3) → ℝ)
      rw [ih]
      change (fun j : Fin (d + 2) => (t 0) *
          (@Fin.insertNth (d + 1) (fun _ : Fin (d + 2) => ℝ) (Fin.last (d + 1)) 0
            (⇑(stickSimplex d (Fin.tail t)))) j) =
        @Fin.insertNth (d + 1) (fun _ : Fin (d + 2) => ℝ) (Fin.last (d + 1)) 0
          fun j : Fin (d + 1) => (t 0) * stickSimplex d (Fin.tail t) j
      exact mul_insertNth_zero (Fin.last (d + 1)) (t 0)
        (⇑(stickSimplex d (Fin.tail t)))

/-- On the lower face in cube coordinate `i`, stick-breaking barycentric coordinate `i+1`
vanishes. -/
theorem stickSimplex_cubeFace_zero_succ : ∀ d i t,
    stickSimplex (d + 1) (cubeFace i 0 t) i.succ = 0 := by
  intro d
  induction d with
  | zero =>
      intro i t
      have hi := Fin.eq_zero i
      subst i
      rw [cubeFace_zero_eq_cons]
      change 0 * stickSimplex 0 t 0 = 0
      ring
  | succ d ih =>
      intro i t
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [cubeFace_zero_eq_cons]
        change 0 * stickSimplex (d + 1) t 0 = 0
        ring
      · rw [cubeFace_succ_eq_cons]
        change (t 0) *
            stickSimplex (d + 1) (cubeFace i 0 (Fin.tail t)) i.succ = 0
        rw [ih]
        ring

/-- Every lower cube face is sent into the final simplex face. -/
theorem stickSimplex_cubeFace_zero_last : ∀ d i t,
    stickSimplex (d + 1) (cubeFace i 0 t) (Fin.last (d + 1)) = 0 := by
  intro d
  induction d with
  | zero =>
      intro i t
      simpa only [show i = 0 by exact Fin.eq_zero i,
        show Fin.last 1 = (0 : Fin 1).succ by rfl] using
          stickSimplex_cubeFace_zero_succ 0 0 t
  | succ d ih =>
      intro i t
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [cubeFace_zero_eq_cons]
        change 0 * stickSimplex (d + 1) t (Fin.last (d + 1)) = 0
        ring
      · rw [cubeFace_succ_eq_cons]
        change (t 0) *
            stickSimplex (d + 1) (cubeFace i 0 (Fin.tail t)) (Fin.last (d + 1)) = 0
        rw [ih]
        ring

/-- The codimension-two skeleton of a standard simplex, expressed by two distinct vanishing
barycentric coordinates. -/
def simplexCodimTwo d : Set (stdSimplex ℝ (Fin (d + 1))) :=
  {z | ∃ i j, i ≠ j ∧ z i = 0 ∧ z j = 0}

/-- A simplex face applied to a boundary point lands in the codimension-two skeleton. -/
theorem faceMap_mem_simplexCodimTwo {d : ℕ} i
    z (hz : z ∈ bdry d) :
    faceMap i z ∈ simplexCodimTwo (d + 1) := by
  obtain ⟨j, hj⟩ := hz
  refine ⟨i, i.succAbove j, (Fin.succAbove_ne i j).symm,
    faceMap_coe_same i z, ?_⟩
  change (faceMap i z).1 (i.succAbove j) = 0
  simpa

/-- Every nonfinal lower cube face lands in the codimension-two skeleton. -/
theorem stickSimplex_cubeFace_zero_mem_codimTwo {d : ℕ} i
    (hi : i ≠ Fin.last d) t :
    stickSimplex (d + 1) (cubeFace i 0 t) ∈ simplexCodimTwo (d + 1) := by
  have hlt := Fin.lt_last_iff_ne_last.mpr hi
  have hsucc : i.succ ≠ Fin.last (d + 1) := by
    simpa
  exact ⟨i.succ, Fin.last (d + 1), hsucc,
    stickSimplex_cubeFace_zero_succ d i t,
    stickSimplex_cubeFace_zero_last d i t⟩

/-- Stick-breaking carries the boundary of the cube into the boundary of the simplex. -/
theorem stickSimplex_mem_bdry d t
    (ht : t ∈ Cube.boundary (Fin d)) : stickSimplex d t ∈ bdry d := by
  cases d with
  | zero =>
      obtain ⟨i, _⟩ := ht
      exact Fin.elim0 i
  | succ d =>
      obtain ⟨i, hi | hi⟩ := ht
      · have hrep : t = cubeFace i 0 (Fin.removeNth i t) := by
          calc
            t = i.insertNth (t i) (Fin.removeNth i t) :=
              (Fin.insertNth_self_removeNth i t).symm
            _ = i.insertNth 0 (Fin.removeNth i t) := by simp_all
            _ = cubeFace i 0 (Fin.removeNth i t) := rfl
        rw [hrep]
        exact ⟨i.succ, stickSimplex_cubeFace_zero_succ d i (Fin.removeNth i t)⟩
      · have hrep : t = cubeFace i 1 (Fin.removeNth i t) := by
          calc
            t = i.insertNth (t i) (Fin.removeNth i t) :=
              (Fin.insertNth_self_removeNth i t).symm
            _ = i.insertNth 1 (Fin.removeNth i t) := by simp_all
            _ = cubeFace i 1 (Fin.removeNth i t) := rfl
        rw [hrep, stickSimplex_cubeFace_one]
        exact faceMap_mem_bdry i.castSucc (stickSimplex d (Fin.removeNth i t))

/-- Stick-breaking reflects the boundary: an interior cube point has no vanishing
barycentric coordinate. -/
theorem mem_cube_boundary_of_stickSimplex_mem_bdry : ∀ d t,
    stickSimplex d t ∈ bdry d → t ∈ Cube.boundary (Fin d) := by
  intro d
  induction d with
  | zero =>
      intro t ht
      obtain ⟨i, hi⟩ := ht
      have hi0 := Fin.eq_zero i
      subst i
      norm_num [stickSimplex, stdSimplex.vertex] at hi
  | succ d ih =>
      intro t ht
      obtain ⟨i, hi⟩ := ht
      cases i using Fin.cases with
      | zero =>
        change 1 - (t 0 : ℝ) = 0 at hi
        have ht0 : (t 0 : ℝ) = 1 := by linarith
        exact ⟨0, Or.inr (Subtype.ext ht0)⟩
      | succ j =>
        change (t 0) * stickSimplex d (fun k => t k.succ) j = 0 at hi
        rcases mul_eq_zero.mp hi with ht0 | htail
        · exact ⟨0, Or.inl (Subtype.ext ht0)⟩
        · obtain ⟨k, hk⟩ := ih (fun j => t j.succ) ⟨j, htail⟩
          exact ⟨k.succ, hk⟩

/-- Stick-breaking identifies precisely the cubical and simplicial boundaries. -/
theorem stickSimplex_mem_bdry_iff d t :
    stickSimplex d t ∈ bdry d ↔ t ∈ Cube.boundary (Fin d) :=
  ⟨mem_cube_boundary_of_stickSimplex_mem_bdry d t, stickSimplex_mem_bdry d t⟩

/-- Stick-breaking is injective away from the cubical boundary. -/
theorem stickSimplex_injective_of_not_mem_boundary : ∀ d t u,
    t ∉ Cube.boundary (Fin d) → u ∉ Cube.boundary (Fin d) →
      stickSimplex d t = stickSimplex d u → t = u := by
  intro d
  induction d with
  | zero =>
      intro t u _ _ _
      funext i
      exact Fin.elim0 i
  | succ d ih =>
      intro t u ht hu hstick
      have hheadReal : (t 0) = (u 0 : ℝ) := by
        have hzero := congrArg (fun z : stdSimplex ℝ (Fin (d + 2)) => z 0) hstick
        simp only [stickSimplex_succ_zero] at hzero
        linarith
      have hhead := Subtype.ext hheadReal
      have ht0 : (t 0 : ℝ) ≠ 0 := fun ht0 => ht ⟨0, Or.inl (Subtype.ext ht0)⟩
      have httail : (fun j : Fin d => t j.succ) ∉ Cube.boundary (Fin d) := by
        rintro ⟨j, hj⟩
        exact ht ⟨j.succ, hj⟩
      have hutail : (fun j : Fin d => u j.succ) ∉ Cube.boundary (Fin d) := by
        rintro ⟨j, hj⟩
        exact hu ⟨j.succ, hj⟩
      have htailStick : stickSimplex d (fun j => t j.succ) =
          stickSimplex d fun j => u j.succ := by
        apply stdSimplex.ext
        funext j
        have hsucc := congrArg (fun z : stdSimplex ℝ (Fin (d + 2)) => z j.succ) hstick
        simp only [stickSimplex_succ_succ] at hsucc
        rw [← hheadReal] at hsucc
        exact mul_left_cancel₀ ht0 hsucc
      have htail := ih (fun j => t j.succ) (fun j => u j.succ)
        httail hutail htailStick
      change Fin.tail t = Fin.tail u at htail
      rw [← Fin.cons_self_tail t, ← Fin.cons_self_tail u, hhead, htail]

/-- Every point of the standard simplex has stick-breaking coordinates. -/
theorem stickSimplex_surjective : ∀ d : ℕ, Function.Surjective (stickSimplex d) := by
  intro d
  induction d with
  | zero =>
      intro z
      refine ⟨default, ?_⟩
      apply stdSimplex.ext
      funext i
      have hi := Fin.eq_zero i
      subst i
      simp [stickSimplex, stdSimplex.vertex]
  | succ d ih =>
      intro z
      let a := 1 - z.1 0
      have ha0 := sub_nonneg.mpr (stdSimplex.le_one z 0)
      have ha1 : a ≤ 1 := by
        dsimp [a]
        exact sub_le_self 1 (z.property.1 0)
      by_cases ha : a = 0
      · let t : I^Fin (d + 1) := Fin.cons 0 fun _ => 0
        have hz0one : z.1 0 = 1 := by
          dsimp [a] at ha
          linarith
        refine ⟨t, ?_⟩
        apply stdSimplex.ext
        funext i
        cases i using Fin.cases with
        | zero =>
            change 1 - (t 0) = z.1 0
            simp [t, hz0one]
        | succ j =>
            change (t 0) * stickSimplex d (fun k => t k.succ) j = z.1 j.succ
            have hzsum := z.property.2
            rw [Fin.sum_univ_succ] at hzsum
            change z.1 0 + ∑ k : Fin (d + 1), z.1 k.succ = 1 at hzsum
            have hzj_le :=
              Finset.single_le_sum (fun k _ => z.property.1 k.succ) (Finset.mem_univ j)
            have htailsum : ∑ k : Fin (d + 1), z.1 k.succ = 0 := by
              have htailform : ∑ k : Fin (d + 1), z.1 k.succ = 1 - z.1 0 :=
                eq_sub_iff_add_eq.2 (by simpa [add_comm] using hzsum)
              rw [hz0one] at htailform
              simpa using htailform
            rw [htailsum] at hzj_le
            have hzjzero :=
              le_antisymm hzj_le (z.property.1 j.succ)
            simp [t, hzjzero]
      · let ai : I := ⟨a, ha0, ha1⟩
        let y : stdSimplex ℝ (Fin (d + 1)) :=
          ⟨fun i => z.1 i.succ / a,
            fun i => div_nonneg (z.property.1 i.succ) ha0,
            by
              have hzsum := z.property.2
              rw [Fin.sum_univ_succ] at hzsum
              erw [← Finset.sum_div]
              have hsum : ∑ i : Fin (d + 1), z.1 i.succ = a := by
                have htailform : ∑ i : Fin (d + 1), z.1 i.succ = 1 - z.1 0 :=
                  eq_sub_iff_add_eq.2 (by simpa [add_comm] using hzsum)
                exact htailform
              rw [hsum, div_self ha]⟩
        obtain ⟨u, hu⟩ := ih y
        refine ⟨Fin.cons ai u, ?_⟩
        apply stdSimplex.ext
        funext i
        cases i using Fin.cases with
        | zero =>
            change 1 - ai = z.1 0
            dsimp [ai, a]
            ring
        | succ j =>
            change ai * stickSimplex d u j = z.1 j.succ
            rw [hu]
            change a * (z.1 j.succ / a) = z.1 j.succ
            exact mul_div_cancel₀ _ ha

/-- Every parameterized simplex face takes the cubical boundary into the codimension-two
skeleton of the ambient simplex. -/
theorem faceMap_stickSimplex_mem_codimTwo {d : ℕ} i
    t (ht : t ∈ Cube.boundary (Fin d)) :
    faceMap i (stickSimplex d t) ∈ simplexCodimTwo (d + 1) :=
  faceMap_mem_simplexCodimTwo i _ (stickSimplex_mem_bdry d t ht)

/-- A parameterized cubical face, restricted to its own boundary, lands in the codimension-two
skeleton of the simplex. -/
theorem stickSimplex_cubeFace_mem_codimTwo {d : ℕ} i a
    (ha : a = 0 ∨ a = 1) t (ht : t ∈ Cube.boundary (Fin d)) :
    stickSimplex (d + 1) (cubeFace i a t) ∈ simplexCodimTwo (d + 1) := by
  rcases ha with rfl | rfl
  · by_cases hi : i = Fin.last d
    · subst i
      rw [stickSimplex_cubeFace_last_zero]
      exact faceMap_stickSimplex_mem_codimTwo _ t ht
    · exact stickSimplex_cubeFace_zero_mem_codimTwo i hi t
  · rw [stickSimplex_cubeFace_one]
    exact faceMap_stickSimplex_mem_codimTwo _ t ht

end

section

open scoped unitInterval Topology
variable {j : ℕ}

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
Adapted from Vilin97/homotopy-groups-lean, commit
c66523531ff172d7f41913d94e56921e790a1b47; isolated geometry for Lean 4.28.0.
-/

theorem faceMap_injective i : Function.Injective (faceMap (j := j) i) := by
  intro x y h
  refine Subtype.ext (funext fun k => ?_)
  have := congrArg (fun z : stdSimplex ℝ (Fin (j + 2)) => z.1 (i.succAbove k)) h
  simpa using this

/-- The inverse of the `i`-th face inclusion, deleting the `i`-th coordinate. -/
def dropMap i {x : stdSimplex ℝ (Fin (j + 2))} (hx : x.1 i = 0) :
    stdSimplex ℝ (Fin (j + 1)) :=
  ⟨Fin.removeNth i x.1, fun k => x.2.1 _, by
    have h := x.2.2
    rw [Fin.sum_univ_succAbove, hx, zero_add] at h
    exact h⟩

theorem faceMap_dropMap i {x : stdSimplex ℝ (Fin (j + 2))} (hx : x.1 i = 0) :
    faceMap i (dropMap i hx) = x := by
  refine Subtype.ext (funext fun k => ?_)
  refine Fin.succAboveCases i ?_ (fun k => ?_) k
  · simp_all
  · rw [faceMap_coe_succAbove]
    rfl

end

section

open scoped Topology Topology.Homotopy unitInterval
variable {d : ℕ}

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
Adapted from Vilin97/homotopy-groups-lean, commit
c66523531ff172d7f41913d94e56921e790a1b47; isolated geometry for Lean 4.28.0.
-/
/-! ### Retraction of a simplex onto a horn -/

/-- The least barycentric coordinate away from `i`. -/
def simplexHornMin (i : Fin (d + 2)) (z : stdSimplex ℝ (Fin (d + 2))) :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin (d + 1) ↦ z.1 (i.succAbove j)

theorem simplexHornMin_nonneg (i : Fin (d + 2))
    z : 0 ≤ simplexHornMin i z := by
  apply Finset.le_inf' Finset.univ_nonempty
  intro j hj
  exact z.2.1 _

theorem simplexHornMin_le i
    z (j : Fin (d + 1)) :
    simplexHornMin i z ≤ z.1 (i.succAbove j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem exists_simplexHornMin_eq i
    z :
    ∃ j : Fin (d + 1), simplexHornMin i z = z.1 (i.succAbove j) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun j ↦ z.1 (i.succAbove j)
  exact ⟨j, hj⟩

/-- The least coordinate away from the chosen face varies continuously. -/
theorem continuous_simplexHornMin (i : Fin (d + 2)) :
    Continuous (simplexHornMin i) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty
    fun j _ ↦ (continuous_apply (i.succAbove j)).comp continuous_subtype_val

/-- Barycentric coordinates of the retraction onto the horn opposite face `i`. -/
def simplexHornRetractCoords (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 2))) : Fin (d + 2) → ℝ :=
  i.insertNth (z.1 i + (d + 1) * simplexHornMin i z)
    fun j ↦ z.1 (i.succAbove j) - simplexHornMin i z

@[simp]
theorem simplexHornRetractCoords_same (i : Fin (d + 2))
    z :
    simplexHornRetractCoords i z i = z.1 i + (d + 1) * simplexHornMin i z := by
  simp [simplexHornRetractCoords]

@[simp]
theorem simplexHornRetractCoords_succAbove i
    z (j : Fin (d + 1)) :
    simplexHornRetractCoords i z (i.succAbove j) =
      z.1 (i.succAbove j) - simplexHornMin i z := by
  simp [simplexHornRetractCoords]

theorem simplexHornRetractCoords_nonneg i
    z (k : Fin (d + 2)) :
    0 ≤ simplexHornRetractCoords i z k := by
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · rw [simplexHornRetractCoords_same]
    have hd : 0 ≤ (d : ℝ) + 1 := by positivity
    exact add_nonneg (z.2.1 i)
      (mul_nonneg hd (simplexHornMin_nonneg i z))
  · simpa using sub_nonneg.mpr (simplexHornMin_le i z j)

theorem sum_simplexHornRetractCoords (i : Fin (d + 2))
    z :
    ∑ k, simplexHornRetractCoords i z k = 1 := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [simplexHornRetractCoords_same, simplexHornRetractCoords_succAbove,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hz := z.2.2
  simp_all [Fin.sum_univ_succAbove _ i]

/-- The explicit retraction of a simplex onto the horn obtained by deleting face `i`. -/
def simplexHornRetract (i : Fin (d + 2)) :
    C(stdSimplex ℝ (Fin (d + 2)), stdSimplex ℝ (Fin (d + 2))) where
  toFun z := ⟨simplexHornRetractCoords i z,
    simplexHornRetractCoords_nonneg i z, sum_simplexHornRetractCoords i z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
    · simp only [simplexHornRetractCoords_same]
      apply Continuous.add
      · exact (continuous_apply i).comp continuous_subtype_val
      · exact continuous_const.mul (continuous_simplexHornMin i)
    · simp only [simplexHornRetractCoords_succAbove]
      exact ((continuous_apply (i.succAbove j)).comp continuous_subtype_val).sub
        (continuous_simplexHornMin i)

@[simp]
theorem simplexHornRetract_apply_coe i
    z (k : Fin (d + 2)) :
    (simplexHornRetract i z).1 k = simplexHornRetractCoords i z k :=
  rfl

/-- The horn opposite `i`, described as the points having a zero coordinate away from `i`. -/
def simplexHorn (i : Fin (d + 2)) : Set (stdSimplex ℝ (Fin (d + 2))) :=
  {z | ∃ j : Fin (d + 1), z.1 (i.succAbove j) = 0}

theorem simplexHornMin_eq_zero_of_mem i
    {z : stdSimplex ℝ (Fin (d + 2))} (hz : z ∈ simplexHorn i) :
    simplexHornMin i z = 0 := by
  obtain ⟨j, hj⟩ := hz
  apply le_antisymm
  · simpa [hj] using simplexHornMin_le i z j
  · exact simplexHornMin_nonneg i z

theorem simplexHornRetract_eq_self_of_mem i
    {z : stdSimplex ℝ (Fin (d + 2))} (hz : z ∈ simplexHorn i) :
    simplexHornRetract i z = z := by
  apply Subtype.ext
  funext k
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · simp_all [simplexHornRetractCoords, simplexHornMin_eq_zero_of_mem]
  · simp_all [simplexHornRetractCoords, simplexHornMin_eq_zero_of_mem]

end

section

open scoped Topology
variable {d : ℕ} {X : Type} [TopologicalSpace X]

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
Adapted from Vilin97/homotopy-groups-lean, commit
c66523531ff172d7f41913d94e56921e790a1b47; isolated geometry for Lean 4.28.0.
-/

/-- The closed region of the ambient simplex on which coordinate `j`, away from the missing
face `i`, realizes the least such coordinate. -/
def simplexHornFillRegion i (j : Fin (d + 1)) :=
  {z | simplexHornMin i z = z.1 (i.succAbove j)}

theorem isClosed_simplexHornFillRegion i (j : Fin (d + 1)) :
    IsClosed (simplexHornFillRegion i j) := by
  apply isClosed_eq
  · exact continuous_simplexHornMin i
  · exact (continuous_apply (i.succAbove j)).comp continuous_subtype_val

/-- The minimum regions cover the entire ambient simplex. -/
theorem exists_mem_simplexHornFillRegion i
    z :
    ∃ j : Fin (d + 1), z ∈ simplexHornFillRegion i j :=
  exists_simplexHornMin_eq i z

/-- On fill region `j`, the horn retraction lands on face `i.succAbove j`. -/
theorem simplexHornRetract_coord_eq_zero_of_mem_fillRegion
    i (j : Fin (d + 1))
    z (hz : z ∈ simplexHornFillRegion i j) :
    (simplexHornRetract i z).1 (i.succAbove j) = 0 := by
  simpa using sub_eq_zero.mpr hz.symm

/-- Coordinates on the remaining face obtained after applying the horn retraction. -/
def simplexHornFillFaceMap i (j : Fin (d + 1)) :
    C({z // z ∈ simplexHornFillRegion i j}, stdSimplex ℝ (Fin (d + 1))) where
  toFun z := dropMap (i.succAbove j)
    (simplexHornRetract_coord_eq_zero_of_mem_fillRegion i j z.1 z.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    exact ((continuous_apply ((i.succAbove j).succAbove k)).comp continuous_subtype_val).comp ((simplexHornRetract i).continuous.comp continuous_subtype_val)

/-- The local face coordinates reconstruct the horn retraction. -/
theorem faceMap_simplexHornFillFaceMap i (j : Fin (d + 1))
    z :
    faceMap (i.succAbove j) (simplexHornFillFaceMap i j z) = simplexHornRetract i z.1 :=
  faceMap_dropMap (i.succAbove j)
    (simplexHornRetract_coord_eq_zero_of_mem_fillRegion i j z.1 z.2)

/-- A canonical index of a minimum region containing an ambient simplex point. -/
def simplexHornFillIdx i
    (z : stdSimplex ℝ (Fin (d + 2))) :=
  (exists_mem_simplexHornFillRegion i z).choose

theorem simplexHornFillIdx_spec (i : Fin (d + 2))
    z :
    z ∈ simplexHornFillRegion i (simplexHornFillIdx i z) :=
  (exists_mem_simplexHornFillRegion i z).choose_spec

/-- The pointwise horn filler obtained by selecting a minimum-coordinate face. -/
def simplexHornFillFun i
    (g : Fin (d + 1) → C(stdSimplex ℝ (Fin (d + 1)), X))
    (z : stdSimplex ℝ (Fin (d + 2))) :=
  g (simplexHornFillIdx i z)
    (simplexHornFillFaceMap i (simplexHornFillIdx i z)
      ⟨z, simplexHornFillIdx_spec i z⟩)

/-- Compatibility of maps prescribed on all faces other than `i`. -/
def SimplexHornFaceCompatible (i : Fin (d + 2))
    (g : Fin (d + 1) → C(stdSimplex ℝ (Fin (d + 1)), X)) :=
  ∀ j k y z,
    faceMap (i.succAbove j) y = faceMap (i.succAbove k) z → g j y = g k z

/-- The selected-index definition of the filler agrees with any minimum region containing the
point. -/
theorem simplexHornFillFun_eq i
    (g : Fin (d + 1) → C(stdSimplex ℝ (Fin (d + 1)), X))
    (hg : SimplexHornFaceCompatible i g) z
    j hj :
    simplexHornFillFun i g z = g j (simplexHornFillFaceMap i j ⟨z, hj⟩) := by
  apply hg
  simp [faceMap_simplexHornFillFaceMap]

/-- Compatible maps on the faces of a topological horn extend continuously over the full
simplex. -/
def simplexHornFiller i
    (g : Fin (d + 1) → C(stdSimplex ℝ (Fin (d + 1)), X))
    (hg : SimplexHornFaceCompatible i g) :
    C(stdSimplex ℝ (Fin (d + 2)), X) where
  toFun := simplexHornFillFun i g
  continuous_toFun := by
    let S :=
      fun j ↦ simplexHornFillRegion i j
    refine (locallyFinite_of_finite S).continuous ?_ (fun j ↦ ?_) fun j ↦ ?_
    · refine Set.eq_univ_of_forall fun z ↦ ?_
      obtain ⟨j, hj⟩ := exists_mem_simplexHornFillRegion i z
      exact Set.mem_iUnion.2 ⟨j, hj⟩
    · exact isClosed_simplexHornFillRegion i j
    · rw [continuousOn_iff_continuous_restrict]
      have heq : (S j).domRestrict (simplexHornFillFun i g) =
          fun z : S j ↦ g j (simplexHornFillFaceMap i j z) := by
        funext z
        exact simplexHornFillFun_eq i g hg z.1 j z.2
      rw [heq]
      fun_prop

/-- On every prescribed face, the topological horn filler recovers the given map. -/
theorem simplexHornFiller_face i
    (g : Fin (d + 1) → C(stdSimplex ℝ (Fin (d + 1)), X))
    hg j
    y :
    simplexHornFiller i g hg (faceMap (i.succAbove j) y) = g j y := by
  have hmem : faceMap (i.succAbove j) y ∈ simplexHorn i :=
    ⟨j, faceMap_coe_same (i.succAbove j) y⟩
  have hregion : faceMap (i.succAbove j) y ∈ simplexHornFillRegion i j := by
    change simplexHornMin i (faceMap (i.succAbove j) y) =
      (faceMap (i.succAbove j) y).1 (i.succAbove j)
    simp_all [simplexHornMin_eq_zero_of_mem, faceMap_coe_same]
  rw [show simplexHornFiller i g hg (faceMap (i.succAbove j) y) =
      simplexHornFillFun i g (faceMap (i.succAbove j) y) from rfl,
    simplexHornFillFun_eq i g hg _ j hregion]
  apply congrArg (g j)
  apply faceMap_injective (i.succAbove j)
  simp_all [faceMap_simplexHornFillFaceMap, simplexHornRetract_eq_self_of_mem]

end

open CategoryTheory

/-- Representatives up to actual boundaries suffice to prove surjectivity
of Mathlib's canonical homology map. -/
theorem shortComplex_homologyMap_surjective_of_representatives
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c : T.X₂, T.g c = 0 →
      ∃ z : S.X₂, S.g z = 0 ∧ ∃ b : T.X₁, T.f b = c - φ.τ₂ z) :
    Function.Surjective (ShortComplex.homologyMap φ) := by
  intro q
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective T.homologyπ).mp inferInstance q
  have hyz : T.g (T.iCycles y) = 0 := by
    exact congrArg (fun f => f y) T.iCycles_g
  obtain ⟨z, hz, b, hb⟩ := h (T.iCycles y) hyz
  let z' := S.moduleCatCyclesIso.inv ⟨z, hz⟩
  have hzi : S.iCycles z' = z := by
    exact congrArg (fun f => f ⟨z, hz⟩) S.moduleCatCyclesIso_inv_iCycles
  refine ⟨S.homologyπ z', ?_⟩
  apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
  rw [← hy]
  have hmap := congrArg (fun f => f z') (ShortComplex.π_homologyMap_ι φ)
  change T.homologyι ((ShortComplex.homologyMap φ) (S.homologyπ z')) =
    T.pOpcycles (φ.τ₂ (S.iCycles z')) at hmap
  have hπ := congrArg (fun f => f y) T.homology_π_ι
  change T.homologyι (T.homologyπ y) = T.pOpcycles (T.iCycles y) at hπ
  rw [hmap, hπ, hzi]
  apply (T.moduleCat_pOpcycles_eq_iff ..).mpr
  refine ⟨-b, ?_⟩
  rw [map_neg, hb]
  abel

theorem shortComplex_homologyMap_epi_of_representatives
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c : T.X₂, T.g c = 0 →
      ∃ z : S.X₂, S.g z = 0 ∧ ∃ b : T.X₁, T.f b = c - φ.τ₂ z) :
    Epi (ShortComplex.homologyMap φ) :=
  (ModuleCat.epi_iff_surjective _).mpr (shortComplex_homologyMap_surjective_of_representatives φ h)

/-- A chain map is injective on homology when every cycle whose image bounds
already bounds in the source complex. -/
theorem shortComplex_homologyMap_injective_of_reflects_boundaries
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c : S.X₂, S.g c = 0 →
      (∃ b : T.X₁, T.f b = φ.τ₂ c) → ∃ a : S.X₁, S.f a = c) :
    Function.Injective (ShortComplex.homologyMap φ) := by
  have hzero : ∀ q : S.homology, (ShortComplex.homologyMap φ) q = 0 → q = 0 := by
    intro q hq
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance q
    have hy := congrArg (fun f => f y) S.iCycles_g
    have ht : T.pOpcycles (φ.τ₂ (S.iCycles y)) = 0 := by
      have he := congrArg (fun f => f y) (ShortComplex.π_homologyMap_ι φ)
      change T.homologyι ((ShortComplex.homologyMap φ) (S.homologyπ y)) =
        T.pOpcycles (φ.τ₂ (S.iCycles y)) at he
      rw [hq, map_zero] at he
      exact he.symm
    obtain ⟨a, ha⟩ := h (S.iCycles y) hy ((T.moduleCat_pOpcycles_eq_zero_iff _).mp ht)
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    rw [map_zero]
    have he := congrArg (fun f => f y) S.homology_π_ι
    erw [he]
    exact (S.moduleCat_pOpcycles_eq_zero_iff _).mpr ⟨a, ha⟩
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hab, sub_self]

theorem shortComplex_homologyMap_mono_of_reflects_boundaries
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c : S.X₂, S.g c = 0 →
      (∃ b : T.X₁, T.f b = φ.τ₂ c) → ∃ a : S.X₁, S.f a = c) :
    Mono (ShortComplex.homologyMap φ) :=
  (ModuleCat.mono_iff_injective _).mpr (shortComplex_homologyMap_injective_of_reflects_boundaries φ h)

end FiniteChains.TopologicalSingular
