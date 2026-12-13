module

public import PottsDiscontinuity.Torus.RibbonHandleIntersection

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Torus

open Finset SixVertex Module
open scoped Classical

variable {N M : ℕ}

/-!
# Explicit horizontal and vertical full-torus flows

The all-one indexed flow and the checker-sign indexed flow are conserved. Their
corner tables will identify intersection coordinates with lifted displacement.
-/

theorem ribbonHalfFlow_raw (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : OpenDiamondEdge A → ℚ) (d : DirectedDart (checkerArrows N M)) :
    ribbonHalfFlow hN hM A f d =
      if ribbonEndSide d.val.2 then -extendDiamondChain A f d.val.1
        else extendDiamondChain A f d.val.1 := rfl

theorem sum_ribbonHalfFlow_corners_eq_neg_boundary (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ) (v : FaceVertex N M true) :
    ∑ p : Port, ribbonHalfFlow hN hM A f (ribbonCornerEquiv hN hM (v, p)) =
      -diamondBoundary hN hM A f v := by
  have he := sum_ribbonHalfFlow_pairing hN hM A f (fun w => if v = w then 1 else 0)
  rw [← (ribbonCornerEquiv hN hM).sum_comp, Fintype.sum_prod_type] at he
  have hx : ∀ (w : FaceVertex N M true) (p : Port),
      ribbonFace hN hM (ribbonCornerEquiv hN hM (w, p)) = w :=
    fun w p => Subtype.ext (leftFace_faceCorner w.val p)
  simpa [hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using he

theorem diamondCycleSpace_mem_iff_corners (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ) :
    f ∈ diamondCycleSpace hN hM A ↔
      ∀ v : FaceVertex N M true,
        ∑ p : Port, ribbonHalfFlow hN hM A f (ribbonCornerEquiv hN hM (v, p)) = 0 := by
  constructor
  · intro hf v
    exact sum_ribbonHalfFlow_corners hN hM A ⟨f, hf⟩ v
  · intro h
    funext v
    have he := sum_ribbonHalfFlow_corners_eq_neg_boundary hN hM A f v
    rw [h] at he
    simp [Pi.zero_apply]
    linarith

/-- The indexed flow pointing downward on every oriented primal edge. -/
def verticalDiamondFlow (N M : ℕ) : OpenDiamondEdge (openRCConfig N M) → ℚ := fun _ => 1

/-- The checker-sign indexed flow, with pure horizontal total displacement. -/
def horizontalDiamondFlow (N M : ℕ) : OpenDiamondEdge (openRCConfig N M) → ℚ :=
  fun e => if checker e.val then 1 else -1

def verticalCornerFlow : Port → ℚ
  | .west | .south => -1
  | .east | .north => 1

def horizontalCornerFlow : Port → ℚ
  | .west | .north => -1
  | .east | .south => 1

theorem verticalDiamondFlow_corner (hN : Even N) (hM : Even M)
    (v : FaceVertex N M true) (p : Port) :
    ribbonHalfFlow hN hM (openRCConfig N M) (verticalDiamondFlow N M)
      (ribbonCornerEquiv hN hM (v, p)) = verticalCornerFlow p := by
  cases p <;> simp only [ribbonHalfFlow_raw, ribbonCornerEquiv_val, faceCorner,
    ribbonEndSide, extendDiamondChain, openRCConfig, verticalDiamondFlow,
    Bool.false_eq_true, ite_false, ite_true, verticalCornerFlow]
  all_goals rfl

theorem horizontalDiamondFlow_corner (hN : Even N) (hM : Even M)
    (v : FaceVertex N M true) (p : Port) :
    ribbonHalfFlow hN hM (openRCConfig N M) (horizontalDiamondFlow N M)
      (ribbonCornerEquiv hN hM (v, p)) = horizontalCornerFlow p := by
  rcases v with ⟨⟨i, j⟩, hv⟩
  cases p <;> simp only [ribbonHalfFlow_raw, ribbonCornerEquiv_val, faceCorner,
    ribbonEndSide, extendDiamondChain, openRCConfig, dite_true, horizontalDiamondFlow,
    checker_nxt_x hN, checker_nxt_y hM, hv, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, horizontalCornerFlow, neg_neg]

theorem verticalDiamondFlow_mem (hN : Even N) (hM : Even M) :
    verticalDiamondFlow N M ∈ diamondCycleSpace hN hM (openRCConfig N M) := by
  simp [diamondCycleSpace_mem_iff_corners, verticalDiamondFlow_corner, sum_port, verticalCornerFlow]

theorem horizontalDiamondFlow_mem (hN : Even N) (hM : Even M) :
    horizontalDiamondFlow N M ∈ diamondCycleSpace hN hM (openRCConfig N M) := by
  simp [diamondCycleSpace_mem_iff_corners, horizontalDiamondFlow_corner, sum_port, horizontalCornerFlow]

def verticalDiamondCycle (hN : Even N) (hM : Even M) :
    diamondCycleSpace hN hM (openRCConfig N M) :=
  ⟨verticalDiamondFlow N M, verticalDiamondFlow_mem hN hM⟩

def horizontalDiamondCycle (hN : Even N) (hM : Even M) :
    diamondCycleSpace hN hM (openRCConfig N M) :=
  ⟨horizontalDiamondFlow N M, horizontalDiamondFlow_mem hN hM⟩

/-!
# Intersection coordinates are lifted displacement

With the endpoint-false to endpoint-true orientation, every primal edge has vertical
increment minus one; its horizontal increment is minus one at a black midpoint and
plus one at a white midpoint. The explicit full-torus flows recover these coordinates
through the cellular intersection pairing.
-/

/-- Horizontal displacement of an indexed primal chain in the integer-lattice lift. -/
def diamondHorizontalDisplacement (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ) : ℚ :=
  ∑ e, (if checker e.val then -1 else 1) * f e

/-- Vertical displacement of an indexed primal chain in the integer-lattice lift. -/
def diamondVerticalDisplacement (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ) : ℚ :=
  -(∑ e, f e)

theorem verticalDiamondCycle_primitive (hN : Even N) (hM : Even M)
    (d : DirectedDart (checkerArrows N M)) :
    ribbonCornerPrimitive hN hM (openRCConfig N M) (verticalDiamondCycle hN hM) d =
      cornerPrimitiveValue verticalCornerFlow d.val.2 := rfl

theorem horizontalDiamondCycle_primitive (hN : Even N) (hM : Even M)
    (d : DirectedDart (checkerArrows N M)) :
    ribbonCornerPrimitive hN hM (openRCConfig N M) (horizontalDiamondCycle hN hM) d =
      cornerPrimitiveValue horizontalCornerFlow d.val.2 := by
  obtain ⟨⟨v, p⟩, rfl⟩ := (ribbonCornerEquiv hN hM).surjective d
  rw [ribbonCornerPrimitive_corner]
  change cornerPrimitiveValue (fun q => ribbonHalfFlow hN hM (openRCConfig N M)
    (horizontalDiamondFlow N M) (ribbonCornerEquiv hN hM (v, q))) p =
      _
  simp_rw [horizontalDiamondFlow_corner]
  cases p <;> rfl

theorem ribbonIntersectionCoefficient_vertical (hN : Even N) (hM : Even M)
    (e : OpenDiamondEdge (openRCConfig N M)) :
    ribbonIntersectionCoefficient hN hM (openRCConfig N M) (verticalDiamondCycle hN hM) e =
      if checker e.val then -1 else 1 := by
  unfold ribbonIntersectionCoefficient
  rw [verticalDiamondCycle_primitive, verticalDiamondCycle_primitive]
  simp [ribbonEndEquiv_val, verticalDiamondCycle, verticalDiamondFlow]
  cases hc : checker e.val <;> simp only [ribbonEnd, hc, Bool.false_eq_true,
    ite_false, ite_true, cornerPrimitiveValue, verticalCornerFlow] <;> norm_num

theorem ribbonIntersectionCoefficient_horizontal (hN : Even N) (hM : Even M)
    (e : OpenDiamondEdge (openRCConfig N M)) :
    ribbonIntersectionCoefficient hN hM (openRCConfig N M) (horizontalDiamondCycle hN hM) e = 1 := by
  unfold ribbonIntersectionCoefficient
  rw [horizontalDiamondCycle_primitive, horizontalDiamondCycle_primitive]
  simp [ribbonEndEquiv_val, horizontalDiamondCycle, horizontalDiamondFlow]
  cases hc : checker e.val <;> simp only [ribbonEnd, hc, Bool.false_eq_true,
    ite_false, ite_true, cornerPrimitiveValue, horizontalCornerFlow] <;> norm_num

theorem ribbonIntersection_vertical_eq_displacement (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M)) :
    ribbonIntersection hN hM (openRCConfig N M) (verticalDiamondCycle hN hM) f =
      diamondHorizontalDisplacement (openRCConfig N M) f.val := by
  simp [ribbonIntersection, ribbonIntersectionCoefficient_vertical, diamondHorizontalDisplacement]

theorem ribbonIntersection_horizontal_eq_displacement (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M)) :
    ribbonIntersection hN hM (openRCConfig N M) (horizontalDiamondCycle hN hM) f =
      -diamondVerticalDisplacement (openRCConfig N M) f.val := by
  simp [ribbonIntersection, ribbonIntersectionCoefficient_horizontal, one_mul,
    diamondVerticalDisplacement, neg_neg]

theorem verticalDiamondCycle_displacement_x (hN : Even N) (hM : Even M) :
    diamondHorizontalDisplacement (openRCConfig N M) (verticalDiamondCycle hN hM).val = 0 := by
  rw [← ribbonIntersection_vertical_eq_displacement, ribbonIntersection_self]

theorem verticalDiamondCycle_displacement_y (hN : Even N) (hM : Even M) :
    diamondVerticalDisplacement (openRCConfig N M) (verticalDiamondCycle hN hM).val = -(N * M) := by
  simp [diamondVerticalDisplacement, verticalDiamondCycle, verticalDiamondFlow,
    Finset.sum_const, Finset.card_univ, card_openDiamondEdge, openCount_open,
    nsmul_eq_mul, mul_one, Nat.cast_mul]

theorem horizontalDiamondCycle_displacement_x (hN : Even N) (hM : Even M) :
    diamondHorizontalDisplacement (openRCConfig N M) (horizontalDiamondCycle hN hM).val = -(N * M) := by
  rw [← ribbonIntersection_vertical_eq_displacement, ribbonIntersection_antisymm,
    ribbonIntersection_horizontal_eq_displacement, neg_neg, verticalDiamondCycle_displacement_y]

theorem horizontalDiamondCycle_displacement_y (hN : Even N) (hM : Even M) :
    diamondVerticalDisplacement (openRCConfig N M) (horizontalDiamondCycle hN hM).val = 0 := by
  have he := ribbonIntersection_self hN hM (openRCConfig N M) (horizontalDiamondCycle hN hM)
  rw [ribbonIntersection_horizontal_eq_displacement] at he
  exact neg_eq_zero.mp he

/-!
# Primal winding as algebraic intersection with fixed torus cuts

The vertical reference cut lies between columns minus one and zero, and the
horizontal cut lies between rows minus one and zero. Endpoint coordinate potentials
show that these signed crossing sums equal lifted displacement divided by the period.
-/

/-- Signed primal-edge crossing of the fixed vertical reference cut. -/
def diamondSeamCrossX (v : Fin N × Fin M) : ℚ :=
  if v.1.val = 0 then (if checker v then -1 else 1) else 0

/-- Signed primal-edge crossing of the fixed horizontal reference cut. -/
def diamondSeamCrossY (v : Fin N × Fin M) : ℚ := if v.2.val = 0 then -1 else 0

/-- Algebraic intersection of an indexed primal chain with the vertical cut. -/
def diamondWindingX (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ) : ℚ :=
  ∑ e, diamondSeamCrossX e.val * f e

/-- Algebraic intersection of an indexed primal chain with the horizontal cut. -/
def diamondWindingY (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ) : ℚ :=
  ∑ e, diamondSeamCrossY e.val * f e

theorem prv_coordinate_step (i : Fin N) :
    (i.val : ℚ) - (prv i).val = 1 - N * (if i.val = 0 then 1 else 0) := by
  by_cases hi : i.val = 0
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
    simp_all
  · have hp := prv_val_of_pos i (by omega)
    have hq : ((prv i).val : ℚ) + 1 = i.val := by exact_mod_cast by omega
    grind

theorem diamondCoordinateX_coboundary (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (e : OpenDiamondEdge A) :
    diamondCoboundary hN hM A (fun u => u.val.1.val) e =
      (if checker e.val then -1 else 1) - N * diamondSeamCrossX e.val := by
  have he := prv_coordinate_step e.val.1
  cases hc : checker e.val <;> by_cases hx : e.val.1.val = 0 <;>
    simp only [diamondCoboundary_apply, faceEndpoint, faceEndpointRaw, hc,
      Bool.false_eq_true, ite_true, ite_false, diamondSeamCrossX, hx] at * <;> linarith

theorem diamondCoordinateY_coboundary (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (e : OpenDiamondEdge A) :
    diamondCoboundary hN hM A (fun u => u.val.2.val) e =
      -1 - M * diamondSeamCrossY e.val := by
  have he := prv_coordinate_step e.val.2
  cases hc : checker e.val <;> by_cases hy : e.val.2.val = 0 <;>
    simp only [diamondCoboundary_apply, faceEndpoint, faceEndpointRaw, hc,
      Bool.false_eq_true, ite_true, ite_false, diamondSeamCrossY, hy] at * <;> linarith

theorem diamondWindingX_mul_period (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) :
    N * diamondWindingX A f.val = diamondHorizontalDisplacement A f.val := by
  have he := diamondBoundary_pairing hN hM A (fun u => u.val.1.val) f.val
  rw [f.property] at he
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at he
  simp_rw [diamondCoordinateX_coboundary, sub_mul, mul_assoc] at he
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem diamondWindingY_mul_period (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) :
    M * diamondWindingY A f.val = diamondVerticalDisplacement A f.val := by
  have he := diamondBoundary_pairing hN hM A (fun u => u.val.2.val) f.val
  rw [f.property] at he
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at he
  simp_rw [diamondCoordinateY_coboundary, sub_mul, mul_assoc, neg_one_mul] at he
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] at he
  exact (sub_eq_zero.mp he.symm).symm

/-!
# Displacement coordinates of full torus homology

Intersection with the two explicit conserved flows gives the two lifted displacement
coordinates. They descend through actual cellular boundaries and identify the full
capped first homology with the rational coordinate plane.
-/

/-- The full-torus displacement map, expressed by its two intersection coordinates. -/
def fullDiamondDisplacementMap (hN : Even N) (hM : Even M) :
    diamondCycleSpace hN hM (openRCConfig N M) →ₗ[ℚ] (ℚ × ℚ) where
  toFun f := (ribbonIntersection hN hM (openRCConfig N M) (verticalDiamondCycle hN hM) f,
    -ribbonIntersection hN hM (openRCConfig N M) (horizontalDiamondCycle hN hM) f)
  map_add' f g := by
    apply Prod.ext
    · exact ribbonIntersection_add_right hN hM _ _ f g
    · change -ribbonIntersection hN hM _ _ (f + g) =
        -ribbonIntersection hN hM _ _ f + -ribbonIntersection hN hM _ _ g
      rw [ribbonIntersection_add_right]
      ring
  map_smul' c f := by
    apply Prod.ext
    · exact ribbonIntersection_smul_right hN hM _ _ f c
    · change -ribbonIntersection hN hM _ _ (c • f) = c * -ribbonIntersection hN hM _ _ f
      rw [ribbonIntersection_smul_right]
      ring

theorem fullDiamondDisplacementMap_apply (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M)) :
    fullDiamondDisplacementMap hN hM f =
      (diamondHorizontalDisplacement (openRCConfig N M) f.val,
        diamondVerticalDisplacement (openRCConfig N M) f.val) := by
  apply Prod.ext
  · exact ribbonIntersection_vertical_eq_displacement hN hM f
  · change -ribbonIntersection hN hM _ _ f = _
    simp [ribbonIntersection_horizontal_eq_displacement]

theorem fullDiamondDisplacementMap_vertical (hN : Even N) (hM : Even M) :
    fullDiamondDisplacementMap hN hM (verticalDiamondCycle hN hM) = (0, -(N * M : ℚ)) := by
  rw [fullDiamondDisplacementMap_apply, verticalDiamondCycle_displacement_x,
    verticalDiamondCycle_displacement_y]

theorem fullDiamondDisplacementMap_horizontal (hN : Even N) (hM : Even M) :
    fullDiamondDisplacementMap hN hM (horizontalDiamondCycle hN hM) = (-(N * M : ℚ), 0) := by
  rw [fullDiamondDisplacementMap_apply, horizontalDiamondCycle_displacement_x,
    horizontalDiamondCycle_displacement_y]

theorem ribbonBoundarySpace_le_ker_displacement (hN : Even N) (hM : Even M) :
    ribbonBoundarySpace hN hM (openRCConfig N M) ≤ LinearMap.ker (fullDiamondDisplacementMap hN hM) := by
  intro f hf
  apply Prod.ext
  · change ribbonIntersection hN hM _ _ f = 0
    rw [ribbonIntersection_antisymm,
      ribbonIntersection_zero_of_mem_boundary hN hM _ f _ hf, neg_zero]
  · change -ribbonIntersection hN hM _ _ f = 0
    grind [ribbonIntersection_antisymm, ribbonIntersection_zero_of_mem_boundary]

/-- Actual displacement descends through the full torus cellular boundary subspace. -/
def fullHomologyDisplacementMap (hN : Even N) (hM : Even M) :
    CappedRibbonHomology hN hM (openRCConfig N M) →ₗ[ℚ] (ℚ × ℚ) :=
  (ribbonBoundarySpace hN hM (openRCConfig N M)).liftQ (fullDiamondDisplacementMap hN hM)
    (ribbonBoundarySpace_le_ker_displacement hN hM)

@[simp] theorem fullHomologyDisplacementMap_mk (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M)) :
    fullHomologyDisplacementMap hN hM ((ribbonBoundarySpace hN hM (openRCConfig N M)).mkQ f) =
      fullDiamondDisplacementMap hN hM f := rfl

theorem fullHomologyDisplacementMap_surjective (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) : Function.Surjective (fullHomologyDisplacementMap hN hM) := by
  have hn : N * M ≠ 0 := by positivity
  rintro ⟨x, y⟩
  refine ⟨(ribbonBoundarySpace hN hM (openRCConfig N M)).mkQ
    ((-y / (N * M)) • verticalDiamondCycle hN hM +
      (-x / (N * M)) • horizontalDiamondCycle hN hM), ?_⟩
  rw [fullHomologyDisplacementMap_mk, map_add, map_smul, map_smul,
    fullDiamondDisplacementMap_vertical, fullDiamondDisplacementMap_horizontal]
  simp_all

theorem fullHomologyDisplacementMap_injective (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) : Function.Injective (fullHomologyDisplacementMap hN hM) := 
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_cappedRibbonHomology_open hN hM hNp hMp, Module.finrank_prod, finrank_self])).mpr
    (fullHomologyDisplacementMap_surjective hN hM hNp hMp)

/-!
# Intersection is the determinant of lifted displacement

Zero displacement is exactly a full-torus cellular boundary. Subtracting the two
explicit displacement classes therefore reduces any cycle to a boundary, giving
the determinant formula for the alternating intersection pairing.
-/

theorem fullDiamondDisplacement_eq_zero_iff (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (f : diamondCycleSpace hN hM (openRCConfig N M)) :
    fullDiamondDisplacementMap hN hM f = 0 ↔ f ∈ ribbonBoundarySpace hN hM (openRCConfig N M) := by
  constructor
  · intro hf
    have he : (ribbonBoundarySpace hN hM (openRCConfig N M)).mkQ f = 0 :=
      fullHomologyDisplacementMap_injective hN hM hNp hMp (by
        rw [fullHomologyDisplacementMap_mk, hf, map_zero])
    simpa using he
  · intro hf
    exact ribbonBoundarySpace_le_ker_displacement hN hM hf

/-- The full-torus cyclic-order form is the displacement determinant divided by NM. -/
theorem ribbonIntersection_mul_area (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (f g : diamondCycleSpace hN hM (openRCConfig N M)) :
    (N * M) * ribbonIntersection hN hM (openRCConfig N M) f g =
      diamondHorizontalDisplacement (openRCConfig N M) f.val *
        diamondVerticalDisplacement (openRCConfig N M) g.val -
      diamondVerticalDisplacement (openRCConfig N M) f.val *
        diamondHorizontalDisplacement (openRCConfig N M) g.val := by
  let X := diamondHorizontalDisplacement (openRCConfig N M) f.val
  let Y := diamondVerticalDisplacement (openRCConfig N M) f.val
  let L : ℚ := N * M
  have hn : L ≠ 0 := by positivity
  let r := f + (Y / L) • verticalDiamondCycle hN hM + (X / L) • horizontalDiamondCycle hN hM
  have hr : fullDiamondDisplacementMap hN hM r = 0 := by
    rw [map_add, map_add, map_smul, map_smul, fullDiamondDisplacementMap_apply, fullDiamondDisplacementMap_vertical, fullDiamondDisplacementMap_horizontal]; apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, Prod.fst_zero, Prod.snd_zero]; all_goals dsimp [X, Y, L]; field_simp; ring
  have he := ribbonIntersection_zero_of_mem_boundary hN hM (openRCConfig N M) r g
    ((fullDiamondDisplacement_eq_zero_iff hN hM hNp hMp r).mp hr)
  dsimp [r] at he
  rw [ribbonIntersection_add_left, ribbonIntersection_add_left,
    ribbonIntersection_smul_left, ribbonIntersection_smul_left,
    ribbonIntersection_vertical_eq_displacement, ribbonIntersection_horizontal_eq_displacement] at he
  have hm := congrArg (fun z : ℚ => L * z) he
  have hx : L * (Y / L * diamondHorizontalDisplacement (openRCConfig N M) g.val) =
      Y * diamondHorizontalDisplacement (openRCConfig N M) g.val := by field_simp
  have hy : L * (X / L * -diamondVerticalDisplacement (openRCConfig N M) g.val) =
      -(X * diamondVerticalDisplacement (openRCConfig N M) g.val) := by field_simp
  rw [mul_add, mul_add, hx, hy, mul_zero] at hm
  dsimp [X, Y, L] at hm
  linarith

/-!
# Extending subgraph cycles to the full torus

The inclusion extends indexed chains by zero on closed edges. It preserves vertex
conservation, the normalized corner primitives, the cyclic-order intersection form,
and both lifted displacement coordinates.
-/

/-- The fully open edge subtype is explicitly the full indexed edge carrier. -/
def fullDiamondEdgeEquiv (N M : ℕ) : OpenDiamondEdge (openRCConfig N M) ≃ Fin N × Fin M where
  toFun e := e.val
  invFun v := ⟨v, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extend a chain to all primal edges, with coefficient zero on absent edges. -/
def fullDiamondChainExtension (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ) :
    OpenDiamondEdge (openRCConfig N M) → ℚ := fun e => extendDiamondChain A f e.val

theorem ribbonHalfFlow_fullExtension (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : OpenDiamondEdge A → ℚ) (d : DirectedDart (checkerArrows N M)) :
    ribbonHalfFlow hN hM (openRCConfig N M) (fullDiamondChainExtension A f) d =
      ribbonHalfFlow hN hM A f d := rfl

theorem fullDiamondChainExtension_mem (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) :
    fullDiamondChainExtension A f.val ∈ diamondCycleSpace hN hM (openRCConfig N M) := by
  simp [diamondCycleSpace_mem_iff_corners, ribbonHalfFlow_fullExtension, sum_ribbonHalfFlow_corners]

/-- The actual inclusion of conserved indexed flows into the full torus cycle space. -/
def fullDiamondCycleExtension (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) : diamondCycleSpace hN hM (openRCConfig N M) :=
  ⟨fullDiamondChainExtension A f.val, fullDiamondChainExtension_mem hN hM A f⟩

theorem ribbonCornerPrimitive_fullExtension (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (d : DirectedDart (checkerArrows N M)) :
    ribbonCornerPrimitive hN hM (openRCConfig N M) (fullDiamondCycleExtension hN hM A f) d =
      ribbonCornerPrimitive hN hM A f d := rfl

theorem ribbonIntersectionCoefficient_fullExtension (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (e : OpenDiamondEdge A) :
    ribbonIntersectionCoefficient hN hM (openRCConfig N M)
      (fullDiamondCycleExtension hN hM A f) ⟨e.val, rfl⟩ =
        ribbonIntersectionCoefficient hN hM A f e := by
  unfold ribbonIntersectionCoefficient
  rw [ribbonCornerPrimitive_fullExtension, ribbonCornerPrimitive_fullExtension]
  change _ - _ - extendDiamondChain A f.val e.val = _
  simpa using extendDiamondChain_open A f.val e.val e.property

theorem sum_fullDiamondChainExtension (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ)
    (c : Fin N × Fin M → ℚ) :
    ∑ e : OpenDiamondEdge (openRCConfig N M), c e.val * fullDiamondChainExtension A f e =
      ∑ e : OpenDiamondEdge A, c e.val * f e := by
  rw [← (fullDiamondEdgeEquiv N M).symm.sum_comp]
  change ∑ v : Fin N × Fin M, c v * extendDiamondChain A f v = _
  have he : ∑ e : OpenDiamondEdge A, c e.val * f e =
      ∑ e : OpenDiamondEdge A, c e.val * extendDiamondChain A f e.val :=
    Finset.sum_congr rfl (fun e _ => by rw [extendDiamondChain_open])
  rw [he, ← Finset.sum_subtype (univ.filter fun v => A v = true)
    (by intro v; simp) (fun v => c v * extendDiamondChain A f v), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  cases ha : A v
  · simp [*]
  · rfl

/-- Cellular intersection is preserved by the actual subgraph inclusion. -/
theorem ribbonIntersection_fullExtension (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : diamondCycleSpace hN hM A) :
    ribbonIntersection hN hM (openRCConfig N M)
      (fullDiamondCycleExtension hN hM A f) (fullDiamondCycleExtension hN hM A g) =
        ribbonIntersection hN hM A f g := by
  unfold ribbonIntersection
  change ∑ e : OpenDiamondEdge (openRCConfig N M),
    ribbonIntersectionCoefficient hN hM (openRCConfig N M) (fullDiamondCycleExtension hN hM A f) e *
      fullDiamondChainExtension A g.val e = _
  rw [sum_fullDiamondChainExtension A g.val
    (fun v => ribbonIntersectionCoefficient hN hM (openRCConfig N M)
      (fullDiamondCycleExtension hN hM A f) ⟨v, rfl⟩)]; exact Finset.sum_congr rfl (fun e _ => by rw [ribbonIntersectionCoefficient_fullExtension])

theorem diamondHorizontalDisplacement_fullExtension (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : diamondCycleSpace hN hM A) :
    diamondHorizontalDisplacement (openRCConfig N M) (fullDiamondCycleExtension hN hM A f).val =
      diamondHorizontalDisplacement A f.val :=
  sum_fullDiamondChainExtension A f.val (fun v => if checker v then -1 else 1)

theorem diamondVerticalDisplacement_fullExtension (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : diamondCycleSpace hN hM A) :
    diamondVerticalDisplacement (openRCConfig N M) (fullDiamondCycleExtension hN hM A f).val =
      diamondVerticalDisplacement A f.val := by
  have he := sum_fullDiamondChainExtension A f.val (fun _ => 1)
  simp [one_mul] at he
  exact congrArg Neg.neg he

/-!
# Projecting conserved flows to individual open clusters

The incidence endpoints of an open indexed edge belong to one cluster. Restricting
a chain to that cluster preserves conservation, since every corner of each primal
vertex has the same cluster label.
-/

theorem ribbonIntersection_mul_area_subgraph (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) (f g : diamondCycleSpace hN hM A) :
    (N * M) * ribbonIntersection hN hM A f g =
      diamondHorizontalDisplacement A f.val * diamondVerticalDisplacement A g.val -
        diamondVerticalDisplacement A f.val * diamondHorizontalDisplacement A g.val := by
  have he := ribbonIntersection_mul_area hN hM hNp hMp
    (fullDiamondCycleExtension hN hM A f) (fullDiamondCycleExtension hN hM A g)
  simpa [ribbonIntersection_fullExtension, diamondHorizontalDisplacement_fullExtension, diamondVerticalDisplacement_fullExtension] using he

/-- The actual open cluster carrying an indexed open edge. -/
def diamondEdgeCluster (hN : Even N) (hM : Even M) (A : RCConfig N M) (e : OpenDiamondEdge A) :
    (diamondOpenGraph hN hM true A).ConnectedComponent :=
  (diamondOpenGraph hN hM true A).connectedComponentMk (faceEndpoint hN hM true e.val false)

/-- The open primal cluster incident to a ribbon corner. -/
def ribbonCornerCluster (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (d : DirectedDart (checkerArrows N M)) :
    (diamondOpenGraph hN hM true A).ConnectedComponent :=
  (diamondOpenGraph hN hM true A).connectedComponentMk (ribbonFace hN hM d)

theorem ribbonCornerCluster_end (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (e : OpenDiamondEdge A) (b : Bool) :
    ribbonCornerCluster hN hM A (ribbonEndEquiv hN hM (e.val, b)) = diamondEdgeCluster hN hM A e := by
  unfold ribbonCornerCluster
  rw [ribbonFace_end]
  cases b
  · rfl
  · exact (SimpleGraph.ConnectedComponent.sound
      (diamond_endpoints_reachable hN hM A e.val e.property)).symm

theorem ribbonCornerCluster_corner (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (v : FaceVertex N M true) (p : Port) :
    ribbonCornerCluster hN hM A (ribbonCornerEquiv hN hM (v, p)) =
      (diamondOpenGraph hN hM true A).connectedComponentMk v := by
  unfold ribbonCornerCluster
  congr 1
  exact Subtype.ext (leftFace_faceCorner v.val p)

/-- Restrict an indexed chain to the edges of one actual open cluster. -/
def diamondClusterChain (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f : OpenDiamondEdge A → ℚ) :
    OpenDiamondEdge A → ℚ := fun e => if diamondEdgeCluster hN hM A e = c then f e else 0

theorem diamondClusterChain_apply (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f : OpenDiamondEdge A → ℚ)
    (e : OpenDiamondEdge A) : diamondClusterChain hN hM A c f e =
      if diamondEdgeCluster hN hM A e = c then f e else 0 := rfl

theorem ribbonHalfFlow_clusterChain (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f : OpenDiamondEdge A → ℚ)
    (d : DirectedDart (checkerArrows N M)) :
    ribbonHalfFlow hN hM A (diamondClusterChain hN hM A c f) d =
      if ribbonCornerCluster hN hM A d = c then ribbonHalfFlow hN hM A f d else 0 := by
  obtain ⟨⟨v, b⟩, rfl⟩ := (ribbonEndEquiv hN hM).surjective d
  rw [ribbonHalfFlow_end, ribbonHalfFlow_end]
  cases ha : A v
  · simp_all
  · rw [extendDiamondChain_open A _ v ha, extendDiamondChain_open A _ v ha,
      diamondClusterChain_apply, ribbonCornerCluster_end hN hM A ⟨v, ha⟩ b]
    grind

theorem diamondClusterChain_mem (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f : diamondCycleSpace hN hM A) :
    diamondClusterChain hN hM A c f.val ∈ diamondCycleSpace hN hM A := by
  simp [diamondCycleSpace_mem_iff_corners, ribbonHalfFlow_clusterChain, ribbonCornerCluster_corner, Finset.sum_ite_irrel, sum_ribbonHalfFlow_corners, Finset.sum_const_zero]

/-- The conserved flow carried by one component of an actual conserved flow. -/
def diamondClusterCycle (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f : diamondCycleSpace hN hM A) :
    diamondCycleSpace hN hM A :=
  ⟨diamondClusterChain hN hM A c f.val, diamondClusterChain_mem hN hM A c f⟩

/-!
# Intersection localizes to one open cluster

Corner primitives and edge coefficients restrict with the cluster of their vertex.
Hence the global intersection is the sum of pairings within individual clusters.
-/

@[simp] theorem diamondClusterCycle_apply (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f : diamondCycleSpace hN hM A)
    (e : OpenDiamondEdge A) : (diamondClusterCycle hN hM A c f).val e =
      if diamondEdgeCluster hN hM A e = c then f.val e else 0 := rfl

theorem ribbonCornerPrimitive_clusterCycle (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f : diamondCycleSpace hN hM A)
    (d : DirectedDart (checkerArrows N M)) :
    ribbonCornerPrimitive hN hM A (diamondClusterCycle hN hM A c f) d =
      if ribbonCornerCluster hN hM A d = c then ribbonCornerPrimitive hN hM A f d else 0 := by
  obtain ⟨⟨v, p⟩, rfl⟩ := (ribbonCornerEquiv hN hM).surjective d
  rw [ribbonCornerPrimitive_corner, ribbonCornerPrimitive_corner]
  change cornerPrimitiveValue (fun q => ribbonHalfFlow hN hM A
    (diamondClusterChain hN hM A c f.val) (ribbonCornerEquiv hN hM (v, q))) p = _
  simp_rw [ribbonHalfFlow_clusterChain, ribbonCornerCluster_corner]
  by_cases hc : (diamondOpenGraph hN hM true A).connectedComponentMk v = c
  · simp_all
  · simp [hc, ite_false]
    cases p <;> simp only [cornerPrimitiveValue, neg_zero, sub_zero]

theorem ribbonIntersectionCoefficient_clusterCycle (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (f : diamondCycleSpace hN hM A) (e : OpenDiamondEdge A) :
    ribbonIntersectionCoefficient hN hM A (diamondClusterCycle hN hM A c f) e =
      if diamondEdgeCluster hN hM A e = c then ribbonIntersectionCoefficient hN hM A f e else 0 := by
  unfold ribbonIntersectionCoefficient
  rw [ribbonCornerPrimitive_clusterCycle, ribbonCornerPrimitive_clusterCycle,
    ribbonCornerCluster_end, ribbonCornerCluster_end,
    diamondClusterCycle_apply]
  by_cases hc : diamondEdgeCluster hN hM A e = c
  · simp_all
  · simp_all

theorem ribbonIntersection_clusterCycles (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f g : diamondCycleSpace hN hM A) :
    ribbonIntersection hN hM A (diamondClusterCycle hN hM A c f) (diamondClusterCycle hN hM A c g) =
      ∑ e : OpenDiamondEdge A, if diamondEdgeCluster hN hM A e = c then
        ribbonIntersectionCoefficient hN hM A f e * g.val e else 0 := by
  unfold ribbonIntersection
  apply Finset.sum_congr rfl
  simp_all [ribbonIntersectionCoefficient_clusterCycle, diamondClusterCycle_apply]

/-- A nonzero intersection is witnessed by two conserved flows within a single actual cluster. -/
theorem exists_cluster_intersection_nonzero (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : diamondCycleSpace hN hM A) (hfg : ribbonIntersection hN hM A f g ≠ 0) :
    ∃ c : (diamondOpenGraph hN hM true A).ConnectedComponent,
      ribbonIntersection hN hM A (diamondClusterCycle hN hM A c f) (diamondClusterCycle hN hM A c g) ≠ 0 := by
  have hs : ∑ c : (diamondOpenGraph hN hM true A).ConnectedComponent,
      ribbonIntersection hN hM A (diamondClusterCycle hN hM A c f) (diamondClusterCycle hN hM A c g) =
        ribbonIntersection hN hM A f g := by
    simp_rw [ribbonIntersection_clusterCycles]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ribbonIntersection]
  by_contra hn
  push Not at hn
  apply hfg
  rw [← hs]
  exact Finset.sum_eq_zero (fun c _ => hn c)

/-- A conserved flow is carried entirely by the specified actual open cluster. -/
def SupportedOnDiamondCluster (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f : diamondCycleSpace hN hM A) : Prop :=
  ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e ≠ c → f.val e = 0

theorem diamondClusterCycle_supported (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f : diamondCycleSpace hN hM A) :
    SupportedOnDiamondCluster hN hM A c (diamondClusterCycle hN hM A c f) := by
  intro e he
  simp_all

end PottsDiscontinuity.Torus
