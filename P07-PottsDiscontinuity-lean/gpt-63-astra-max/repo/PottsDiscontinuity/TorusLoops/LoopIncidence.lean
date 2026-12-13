module

public import PottsDiscontinuity.Torus.DiamondIntersectionLocality

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusLoops

open Finset SixVertex Torus
open scoped Classical

section

variable {N M : ℕ}

/-!
# Duality as an actual translation of indexed torus configurations

Translation by one column exchanges the primal and dual face colours. Complement
the edge states at the same time. Reversing the directed medial edges then
identifies the boundary loops, with their directions reversed.
-/

def columnShift : Equiv.Perm (Fin N × Fin M) :=
  Equiv.prodCongr (finRotate N) (Equiv.refl _)

def dartColumnShift : Equiv.Perm (Dart N M) :=
  Equiv.prodCongr columnShift (Equiv.refl _)

/-- The dual indexed configuration, translated back to the primal face colour. -/
def translatedDual (A : RCConfig N M) : RCConfig N M :=
  fun v => !A (prv v.1, v.2)

@[simp] theorem translatedDual_shift (A : RCConfig N M) (v : Fin N × Fin M) :
    translatedDual A (columnShift v) = !A v := by
  rcases v with ⟨i, j⟩
  change (!A ((finRotate N).symm (finRotate N i), j)) = _
  rw [Equiv.symm_apply_apply]

theorem smoothing_translatedDual_shift (hN : Even N) (A : RCConfig N M)
    (v : Fin N × Fin M) :
    rcSmoothing (translatedDual A) (columnShift v) = rcSmoothing A v := by
  simp only [rcSmoothing]
  rw [translatedDual_shift]
  change Bool.xor (checker (nxt v.1, v.2)) (!A v) = _
  rw [checker_nxt_x hN]
  simp

theorem edgeReverse_columnShift (d : Dart N M) :
    edgeReverse (dartColumnShift d) = dartColumnShift (edgeReverse d) := by
  rcases d with ⟨⟨i, j⟩, p⟩
  cases p <;> simp only [dartColumnShift, columnShift, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, edgeReverse, nxt, prv, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

theorem leftFace_columnShift (d : Dart N M) :
    leftFace (dartColumnShift d) = columnShift (leftFace d) := by
  rcases d with ⟨⟨i, j⟩, p⟩
  cases p <;> simp only [dartColumnShift, columnShift, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, leftFace, prv, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

theorem step_columnShift (hN : Even N) (A : RCConfig N M) (d : Dart N M) :
    stepPerm (rcSmoothing (translatedDual A)) (dartColumnShift d) =
      dartColumnShift (stepPerm (rcSmoothing A) d) := by
  rw [stepPerm_apply, edgeReverse_columnShift]
  change (columnShift (edgeReverse d).1,
    pairedPort (rcSmoothing (translatedDual A) (columnShift (edgeReverse d).1))
      (edgeReverse d).2) = _
  rw [smoothing_translatedDual_shift hN]
  rfl

theorem dartOut_columnShift (hN : Even N) (hM : Even M) (d : Dart N M) :
    dartOut (checkerArrows N M) (dartColumnShift d) =
      !dartOut (checkerArrows N M) d := by
  rcases d with ⟨⟨i, j⟩, p⟩
  change dartOut (checkerArrows N M) ((nxt i, j), p) = _
  rw [dartOut_checker_at hN hM, dartOut_checker_at hN hM, checker_nxt_x hN]
  cases p <;> simp

/-- Reverse an edge and translate it into the canonical dual orientation. -/
def dualDartEquiv (hN : Even N) (hM : Even M) :
    Equiv.Perm (DirectedDart (checkerArrows N M)) :=
  ((edgePerm N M).trans dartColumnShift).subtypeEquiv (fun d => by
    change _ ↔
      dartOut (checkerArrows N M) (dartColumnShift (edgeReverse d)) = true
    rw [dartOut_columnShift hN hM, dartOut_edgeReverse, Bool.not_not])

@[simp] theorem dualDartEquiv_val (hN : Even N) (hM : Even M)
    (d : DirectedDart (checkerArrows N M)) :
    (dualDartEquiv hN hM d).val = dartColumnShift (edgeReverse d.val) := rfl

theorem dualDartEquiv_step (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (d : DirectedDart (checkerArrows N M)) :
    dualDartEquiv hN hM (directedStep _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) d) =
      (directedStep _ _ (checkerArrows_compatible hN hM
        (rcSmoothing (translatedDual A)))).symm (dualDartEquiv hN hM d) := by
  apply (directedStep _ _ (checkerArrows_compatible hN hM
    (rcSmoothing (translatedDual A)))).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change stepPerm (rcSmoothing (translatedDual A))
      (dartColumnShift (edgeReverse (stepPerm (rcSmoothing A) d.val))) =
    dartColumnShift (edgeReverse d.val)
  rw [step_columnShift hN, edgeReverse_step, Equiv.apply_symm_apply]

/-- Dual translation identifies the loop partitions, reversing their traversal. -/
def translatedDualLoopEquiv (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Loop hN hM (rcSmoothing A) ≃ Loop hN hM (rcSmoothing (translatedDual A)) := by
  let P := directedStep _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
  let Q := directedStep _ _ (checkerArrows_compatible hN hM
    (rcSmoothing (translatedDual A)))
  let g := dualDartEquiv hN hM
  have he : g * P * g⁻¹ = Q⁻¹ := by
    apply Equiv.ext
    intro d
    calc
      _ = Q.symm (g (g.symm d)) := dualDartEquiv_step hN hM A _
      _ = Q.symm d := by rw [Equiv.apply_symm_apply]
  exact Quotient.congr g (fun d e => by
    change P.SameCycle d e ↔ Q.SameCycle (g d) (g e)
    have hc := Equiv.Perm.sameCycle_conj (f := P) (g := g) (x := g d) (y := g e)
    rw [he] at hc
    simpa using hc.symm)

@[simp] theorem translatedDualLoopEquiv_loopOf (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (d : DirectedDart (checkerArrows N M)) :
    translatedDualLoopEquiv hN hM A (directedLoopOf _ _
      (checkerArrows_compatible hN hM (rcSmoothing A)) d) =
      directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing (translatedDual A)))
        (dualDartEquiv hN hM d) := rfl

theorem loopSum_translatedDual (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : Dart N M → ℤ) (q : Loop hN hM (rcSmoothing A)) :
    loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing (translatedDual A))) f
      (translatedDualLoopEquiv hN hM A q) =
      loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
        (fun d => f (dartColumnShift (edgeReverse d))) q := by
  unfold loopSum
  rw [Finset.sum_filter, ← Equiv.sum_comp (dualDartEquiv hN hM), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  rw [← translatedDualLoopEquiv_loopOf]
  simp only [Equiv.apply_eq_iff_eq, dualDartEquiv_val]

/-- The two primal ribbon ends become the two dual endpoints, with the
checkerboard-dependent endpoint order. -/
theorem ribbonFace_dualDart_end (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) (b : Bool) :
    ribbonFace hN hM (dualDartEquiv hN hM (ribbonEndEquiv hN hM (v, b))) =
      faceEndpoint hN hM true (columnShift v) (Bool.xor (checker v) b) := by
  apply Subtype.ext
  change leftFace (dartColumnShift (edgeReverse (ribbonEnd v b))) =
    faceEndpointRaw true (columnShift v) (Bool.xor (checker v) b)
  rw [leftFace_columnShift]
  rcases v with ⟨i, j⟩
  cases hc : checker (i, j) <;> cases b <;>
    simp only [ribbonEnd, Bool.false_eq_true, ite_true, ite_false, edgeReverse,
      leftFace, faceEndpointRaw, checker_nxt_x hN, hc, Bool.not_true, Bool.not_false,
      Bool.false_xor, Bool.true_xor,
      columnShift, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      nxt, prv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem rcLoopCount_translatedDual (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    rcLoopCount hN hM (translatedDual A) = rcLoopCount hN hM A :=
  (Fintype.card_congr (translatedDualLoopEquiv hN hM A)).symm

theorem openCount_translatedDual (A : RCConfig N M) :
    openCount (translatedDual A) = closedCount A := by
  have hf : univ.filter fun v => translatedDual A v = true =
      (univ.filter fun v => A v = false).image columnShift := by
    ext v
    constructor
    · intro hv
      refine Finset.mem_image.mpr ⟨columnShift.symm v, ?_, by simp⟩
      have ht := translatedDual_shift A (columnShift.symm v)
      grind
    · intro hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      simp [translatedDual_shift, (Finset.mem_filter.mp hw).2]
  unfold openCount closedCount
  rw [hf, Finset.card_image_of_injective _ columnShift.injective]

/-- The primal/dual cluster incidence graph has at most one independent cycle:
its edge count (the loop count) does not exceed its vertex count. -/
theorem rcLoopCount_le_primal_dual_clusters (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    rcLoopCount hN hM A ≤
      clusterCount hN hM true A + clusterCount hN hM true (translatedDual A) := by
  grind [rcLoopCount_translatedDual, openCount_translatedDual, euler_ribbonHandleCount, openCount_add_closedCount, Nat.mul_div_cancel']

/-!
# Horizontal intersection numbers of smoothed loops

This is the coordinate-swapped counterpart of the existing vertical homology
calculation. It records horizontal seam intersections and their lifted
displacement without assuming a topological classification of loop classes.
-/

/-- Signed intersection of a directed dart with the vertical seam at column `i`. -/
def horizontalCross (i : Fin N) : Dart N M → ℤ
  | ((k, _), .east) => if k = i then 1 else 0
  | ((k, _), .west) => if prv k = i then -1 else 0
  | _ => 0

/-- A column-indicator potential on the initial vertex of a dart. -/
def columnPotential (i : Fin N) (d : Dart N M) : ℤ :=
  if d.1.1 = i then 1 else 0

/-- Adjacent vertical-seam cocycles differ by a vertex coboundary. -/
theorem horizontalCross_sub_prv (s : Smoothing N M) (i : Fin N) (d : Dart N M) :
    horizontalCross i d - horizontalCross (prv i) d =
      columnPotential i d - columnPotential i (stepPerm s d) := by
  rcases d with ⟨⟨k, j⟩, p⟩
  have hn : nxt k = i ↔ k = prv i := by
    grind
  cases p <;>
    simp only [horizontalCross, columnPotential, stepPerm_apply, strandReverse,
      edgeReverse, hn, (finRotate N).symm.injective.eq_iff, sub_self]
  all_goals
    omega

/-- A closed loop has equal intersection with two adjacent vertical seams. -/
theorem loopHorizontal_prv (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (i : Fin N) (q : DirectedLoop ω s h) :
    loopSum ω s h (horizontalCross i) q =
      loopSum ω s h (horizontalCross (prv i)) q := by
  have hb : loopSum ω s h
      (fun d => horizontalCross i d - horizontalCross (prv i) d) q = 0 := by
    simp_rw [horizontalCross_sub_prv s i]
    rw [loopSum_sub, loopSum_step, sub_self]
  rw [loopSum_sub] at hb
  exact sub_eq_zero.mp hb

/-- The horizontal intersection number is independent of the chosen vertical seam. -/
theorem loopHorizontal_eq (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (i k : Fin N) (q : DirectedLoop ω s h) :
    loopSum ω s h (horizontalCross i) q =
      loopSum ω s h (horizontalCross k) q := by
  have hz : ∀ l : Fin N,
      loopSum ω s h (horizontalCross l) q =
        loopSum ω s h (horizontalCross ⟨0, Fin.pos i⟩) q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
    intro l
    induction l using Fin.induction with
    | zero => rfl
    | succ l ih =>
      rw [loopHorizontal_prv, prv_succ]
      exact ih
  grind

/-- Horizontal displacement of one directed dart in the integer lift. -/
def horizontalIncrement : Dart N M → ℤ
  | (_, .east) => 1
  | (_, .west) => -1
  | (_, .south) => 0
  | (_, .north) => 0

theorem sum_horizontalCross_columns (d : Dart N M) :
    ∑ i : Fin N, horizontalCross i d = horizontalIncrement d := by
  rcases d with ⟨⟨k, j⟩, p⟩
  cases p <;> simp [horizontalCross, horizontalIncrement]

/-- Summing seam intersections gives the lifted horizontal displacement. -/
theorem loop_horizontal_displacement (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (i : Fin N) (q : DirectedLoop ω s h) :
    loopSum ω s h horizontalIncrement q =
      N * loopSum ω s h (horizontalCross i) q := by
  calc
    _ =
        ∑ k : Fin N, loopSum ω s h (horizontalCross k) q := by
      unfold loopSum
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => (sum_horizontalCross_columns d.val).symm
    _ = ∑ _k : Fin N, loopSum ω s h (horizontalCross i) q :=
      Finset.sum_congr rfl fun k _ => loopHorizontal_eq ω s h k i q
    _ = _ := by simp

/-!
# Projection of a medial boundary loop to its incident primal cluster

The lifted medial displacement equals the displacement of the open-ribbon
traversals, up to an explicit corner coboundary. This supplies a combinatorial
bridge from the fixed winding statistic to actual open clusters.
-/

/-- The actual primal cluster incident to a canonically oriented loop. -/
def loopPrimalCluster (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Loop hN hM (rcSmoothing A) →
      (diamondOpenGraph hN hM true A).ConnectedComponent :=
  Quotient.lift (fun d =>
    (diamondOpenGraph hN hM true A).connectedComponentMk (ribbonFace hN hM d))
    (fun _ _ h => SimpleGraph.ConnectedComponent.sound
      (ribbonConnected_reachable hN hM A
        (ribbonConnected_of_boundary_sameCycle hN hM A (by
          rwa [ribbonBoundary_eq_directedStep]))))

@[simp] theorem loopPrimalCluster_loopOf (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (d : DirectedDart (checkerArrows N M)) :
    loopPrimalCluster hN hM A (directedLoopOf _ _
        (checkerArrows_compatible hN hM (rcSmoothing A)) d) =
      (diamondOpenGraph hN hM true A).connectedComponentMk (ribbonFace hN hM d) := rfl

/-- Horizontal offset of the incident primal face from a medial vertex. -/
def primalCornerOffsetX : Dart N M → ℤ
  | (_, .west) | (_, .north) => -1
  | _ => 0

/-- Vertical offset of the incident primal face from a medial vertex. -/
def primalCornerOffsetY : Dart N M → ℤ
  | (_, .west) | (_, .south) => -1
  | _ => 0

/-- Horizontal displacement of the ribbon traversal arriving at this end. -/
def arrivingRibbonX (A : RCConfig N M) (d : Dart N M) : ℤ :=
  if A d.1 then
    (if ribbonEndSide d.2 then 1 else -1) * (if checker d.1 then -1 else 1)
  else 0

/-- Vertical displacement of the ribbon traversal arriving at this end. -/
def arrivingRibbonY (A : RCConfig N M) (d : Dart N M) : ℤ :=
  if A d.1 then (if ribbonEndSide d.2 then -1 else 1) else 0

theorem horizontalIncrement_ribbon (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (d : DirectedDart (checkerArrows N M)) :
    horizontalIncrement d.val =
      arrivingRibbonX A (stepPerm (rcSmoothing A) d.val) + primalCornerOffsetX d.val -
        primalCornerOffsetX (stepPerm (rcSmoothing A) d.val) := by
  rcases d with ⟨⟨⟨i, j⟩, p⟩, hd⟩
  rw [dartOut_checker_at hN hM] at hd
  have hx₁ := checker_prv_x hN i j
  have hx₂ := checker_nxt_x hN i j
  have hy₁ := checker_prv_y hM i j
  have hy₂ := checker_nxt_y hM i j
  cases ha : A (edgeReverse ((i, j), p)).1 <;> cases p <;>
    cases hc : checker (i, j) <;>
    simp_all [horizontalIncrement, arrivingRibbonX, primalCornerOffsetX,
      stepPerm_apply, strandReverse, rcSmoothing, edgeReverse,
      ribbonEndSide, pairedPort]

theorem verticalIncrement_ribbon (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (d : DirectedDart (checkerArrows N M)) :
    verticalIncrement d.val =
      arrivingRibbonY A (stepPerm (rcSmoothing A) d.val) + primalCornerOffsetY d.val -
        primalCornerOffsetY (stepPerm (rcSmoothing A) d.val) := by
  rcases d with ⟨⟨⟨i, j⟩, p⟩, hd⟩
  rw [dartOut_checker_at hN hM] at hd
  have hx₁ := checker_prv_x hN i j
  have hx₂ := checker_nxt_x hN i j
  have hy₁ := checker_prv_y hM i j
  have hy₂ := checker_nxt_y hM i j
  cases ha : A (edgeReverse ((i, j), p)).1 <;> cases p <;>
    cases hc : checker (i, j) <;>
    simp_all [verticalIncrement, arrivingRibbonY, primalCornerOffsetY,
      stepPerm_apply, strandReverse, rcSmoothing, edgeReverse,
      ribbonEndSide, pairedPort]

private theorem loopSum_add (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (f g : Dart N M → ℤ) (q : DirectedLoop ω s h) :
    loopSum ω s h (fun d => f d + g d) q =
      loopSum ω s h f q + loopSum ω s h g q := Finset.sum_add_distrib

theorem loop_horizontal_arrivingRibbon (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) horizontalIncrement q =
      loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) (arrivingRibbonX A) q := by
  have he : loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
      horizontalIncrement q =
      loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
        (fun d => arrivingRibbonX A (stepPerm (rcSmoothing A) d) +
          primalCornerOffsetX d - primalCornerOffsetX (stepPerm (rcSmoothing A) d)) q := Finset.sum_congr rfl (fun d _ => horizontalIncrement_ribbon hN hM A d)
  rw [he, loopSum_sub, loopSum_add, loopSum_step, loopSum_step]
  omega

theorem loop_vertical_arrivingRibbon (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) verticalIncrement q =
      loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) (arrivingRibbonY A) q := by
  have he : loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
      verticalIncrement q =
      loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
        (fun d => arrivingRibbonY A (stepPerm (rcSmoothing A) d) +
          primalCornerOffsetY d - primalCornerOffsetY (stepPerm (rcSmoothing A) d)) q := Finset.sum_congr rfl (fun d _ => verticalIncrement_ribbon hN hM A d)
  rw [he, loopSum_sub, loopSum_add, loopSum_step, loopSum_step]
  omega

/-- Characteristic function of a specified medial loop on the ribbon boundaries. -/
def loopBoundaryFunction (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    RibbonBoundaryComponent hN hM A → ℚ := by
  refine Quotient.lift (fun d => if directedLoopOf _ _
      (checkerArrows_compatible hN hM (rcSmoothing A)) d = q then 1 else 0) ?_
  intro d e h
  have he : directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) d =
      directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) e := by
    apply Quotient.sound
    rwa [ribbonBoundary_eq_directedStep] at h
  rw [he]

@[simp] theorem loopBoundaryFunction_corner (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A))
    (d : DirectedDart (checkerArrows N M)) :
    loopBoundaryFunction hN hM A q (ribbonBoundaryOf hN hM A d) =
      if directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) d = q
      then 1 else 0 := rfl

/-- A loop's boundary chain, supported on the actual open indexed edges. -/
def loopBoundaryCycle (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    diamondCycleSpace hN hM A :=
  ⟨ribbonFaceBoundary hN hM A (loopBoundaryFunction hN hM A q),
    ribbonFaceBoundary_mem_cycleSpace hN hM A _⟩

@[simp] theorem arrivingRibbonX_end (A : RCConfig N M) (v : Fin N × Fin M) (b : Bool) :
    arrivingRibbonX A (ribbonEnd v b) =
      if A v then (if b then 1 else -1) * (if checker v then -1 else 1) else 0 := by
  cases hc : checker v <;> cases b <;> cases ha : A v <;>
    simp [arrivingRibbonX, ribbonEnd, ribbonEndSide, hc, ha]

@[simp] theorem arrivingRibbonY_end (A : RCConfig N M) (v : Fin N × Fin M) (b : Bool) :
    arrivingRibbonY A (ribbonEnd v b) = if A v then (if b then -1 else 1) else 0 := by
  cases hc : checker v <;> cases b <;> cases ha : A v <;>
    simp [arrivingRibbonY, ribbonEnd, ribbonEndSide, hc, ha]

private theorem sum_arrivingRibbonX (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : DirectedDart (checkerArrows N M) → ℚ) :
    ∑ e : OpenDiamondEdge A, (if checker e.val then (-1) else 1) *
      (f (ribbonEndEquiv hN hM (e.val, true)) -
        f (ribbonEndEquiv hN hM (e.val, false))) =
      ∑ d : DirectedDart (checkerArrows N M), f d * arrivingRibbonX A d.val := by
  rw [← Finset.sum_subtype (univ.filter fun v => A v = true)
    (by intro v; simp) (fun v => (if checker v then (-1) else 1) *
      (f (ribbonEndEquiv hN hM (v, true)) - f (ribbonEndEquiv hN hM (v, false)))),
    Finset.sum_filter, ← (ribbonEndEquiv hN hM).sum_comp]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  cases ha : A v <;> cases hc : checker v <;>
    simp [arrivingRibbonX_end, ha, hc] <;> ring

private theorem sum_arrivingRibbonY (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : DirectedDart (checkerArrows N M) → ℚ) :
    ∑ e : OpenDiamondEdge A, (-1) *
      (f (ribbonEndEquiv hN hM (e.val, true)) -
        f (ribbonEndEquiv hN hM (e.val, false))) =
      ∑ d : DirectedDart (checkerArrows N M), f d * arrivingRibbonY A d.val := by
  rw [← Finset.sum_subtype (univ.filter fun v => A v = true)
    (by intro v; simp) (fun v => (-1) *
      (f (ribbonEndEquiv hN hM (v, true)) - f (ribbonEndEquiv hN hM (v, false)))),
    Finset.sum_filter, ← (ribbonEndEquiv hN hM).sum_comp]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  cases ha : A v <;>
    simp [arrivingRibbonY_end, ha]; ring

private theorem sum_loopBoundaryFunction (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) (g : Dart N M → ℤ) :
    ∑ d : DirectedDart (checkerArrows N M),
      loopBoundaryFunction hN hM A q (ribbonBoundaryOf hN hM A d) * g d.val =
      loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) g q := by
  unfold loopSum
  rw [Int.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  simp

/-- The projected conserved primal chain carries exactly the horizontal medial displacement. -/
theorem loopBoundaryCycle_displacement_x (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    diamondHorizontalDisplacement A (loopBoundaryCycle hN hM A q).val =
      loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) horizontalIncrement q := by
  rw [loop_horizontal_arrivingRibbon]
  exact (sum_arrivingRibbonX hN hM A
    (fun d => loopBoundaryFunction hN hM A q (ribbonBoundaryOf hN hM A d))).trans
      (sum_loopBoundaryFunction hN hM A q (arrivingRibbonX A))

/-- The projected conserved primal chain carries exactly the vertical medial displacement. -/
theorem loopBoundaryCycle_displacement_y (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    diamondVerticalDisplacement A (loopBoundaryCycle hN hM A q).val =
      loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) verticalIncrement q := by
  change -(∑ e : OpenDiamondEdge A,
    (loopBoundaryFunction hN hM A q (ribbonBoundaryOf hN hM A
        (ribbonEndEquiv hN hM (e.val, true))) -
      loopBoundaryFunction hN hM A q (ribbonBoundaryOf hN hM A
        (ribbonEndEquiv hN hM (e.val, false))))) = _
  rw [loop_vertical_arrivingRibbon]
  simpa [neg_one_mul, Finset.sum_neg_distrib] using
    (sum_arrivingRibbonY hN hM A
      (fun d => loopBoundaryFunction hN hM A q (ribbonBoundaryOf hN hM A d))).trans
        (sum_loopBoundaryFunction hN hM A q (arrivingRibbonY A))

theorem loopPrimalCluster_end (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (e : OpenDiamondEdge A) (b : Bool) :
    loopPrimalCluster hN hM A (directedLoopOf _ _
      (checkerArrows_compatible hN hM (rcSmoothing A))
      (ribbonEndEquiv hN hM (e.val, b))) = diamondEdgeCluster hN hM A e :=
  ribbonCornerCluster_end hN hM A e b

/-- A medial boundary loop projects entirely into its incident actual primal cluster. -/
theorem loopBoundaryCycle_supported (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    SupportedOnDiamondCluster hN hM A (loopPrimalCluster hN hM A q)
      (loopBoundaryCycle hN hM A q) := by
  intro e he
  have hn (b : Bool) : directedLoopOf _ _
      (checkerArrows_compatible hN hM (rcSmoothing A))
      (ribbonEndEquiv hN hM (e.val, b)) ≠ q := by
    intro hq
    simp_all [← loopPrimalCluster_end hN hM A e b, hq]
  change loopBoundaryFunction hN hM A q
      (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val, true))) -
    loopBoundaryFunction hN hM A q
      (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val, false))) = 0
  simp_all

end

section

variable {N M : ℕ}

/-!
# Incidence of loops with their primal and dual clusters

Each medial loop has one incident cluster of each colour. The joint incidence
relation is connected: at every indexed edge its two ends are connected either
through the open primal edge or through the open dual edge.
-/

/-- The actual dual cluster incident to a loop, in translated primal coordinates. -/
def loopDualCluster (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (q : Loop hN hM (rcSmoothing A)) :
    (diamondOpenGraph hN hM true (translatedDual A)).ConnectedComponent :=
  loopPrimalCluster hN hM (translatedDual A) (translatedDualLoopEquiv hN hM A q)

@[simp] theorem loopDualCluster_loopOf (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (d : DirectedDart (checkerArrows N M)) :
    loopDualCluster hN hM A (directedLoopOf _ _
        (checkerArrows_compatible hN hM (rcSmoothing A)) d) =
      (diamondOpenGraph hN hM true (translatedDual A)).connectedComponentMk
        (ribbonFace hN hM (dualDartEquiv hN hM d)) := rfl

theorem loopDualCluster_ends_of_closed (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) (hv : A v = false) :
    loopDualCluster hN hM A (directedLoopOf _ _
      (checkerArrows_compatible hN hM (rcSmoothing A)) (ribbonEndEquiv hN hM (v, false))) =
    loopDualCluster hN hM A (directedLoopOf _ _
      (checkerArrows_compatible hN hM (rcSmoothing A)) (ribbonEndEquiv hN hM (v, true))) := by
  rw [loopDualCluster_loopOf, loopDualCluster_loopOf,
    ribbonFace_dualDart_end, ribbonFace_dualDart_end]
  have hr := diamond_endpoints_reachable hN hM (translatedDual A) (columnShift v) (by simp_all)
  apply SimpleGraph.ConnectedComponent.sound
  cases hc : checker v
  · assumption
  · exact hr.symm

/-- Any labels agreeing across each loop agree between the two ends of every
indexed ribbon, using the primal edge when open and the dual edge when closed. -/
theorem compatible_cluster_labels_ends {β : Type*} (hN : Even N) (hM : Even M)
    (A : RCConfig N M)
    (f : (diamondOpenGraph hN hM true A).ConnectedComponent → β)
    (g : (diamondOpenGraph hN hM true (translatedDual A)).ConnectedComponent → β)
    (hfg : ∀ q, f (loopPrimalCluster hN hM A q) = g (loopDualCluster hN hM A q))
    (v : Fin N × Fin M) :
    f ((diamondOpenGraph hN hM true A).connectedComponentMk
      (faceEndpoint hN hM true v false)) =
    f ((diamondOpenGraph hN hM true A).connectedComponentMk
      (faceEndpoint hN hM true v true)) := by
  cases hv : A v
  · let q₀ := directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
      (ribbonEndEquiv hN hM (v, false))
    let q₁ := directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
      (ribbonEndEquiv hN hM (v, true))
    have h₀ := hfg q₀
    have h₁ := hfg q₁
    rw [← loopDualCluster_ends_of_closed hN hM A v hv] at h₁
    simpa [q₀, q₁, loopPrimalCluster_loopOf, ribbonFace_end] using h₀.trans h₁.symm
  · exact congrArg f (SimpleGraph.ConnectedComponent.sound
      (diamond_endpoints_reachable hN hM A v hv))

/-- The loop–cluster incidence relation is connected, expressed without
choosing representatives of either cluster quotient. -/
theorem compatible_cluster_labels_constant {β : Type*} (hN : Even N) (hM : Even M)
    (A : RCConfig N M)
    (f : (diamondOpenGraph hN hM true A).ConnectedComponent → β)
    (g : (diamondOpenGraph hN hM true (translatedDual A)).ConnectedComponent → β)
    (hfg : ∀ q, f (loopPrimalCluster hN hM A q) = g (loopDualCluster hN hM A q))
    (c c' : (diamondOpenGraph hN hM true A).ConnectedComponent) : f c = f c' := by
  induction c using Quot.inductionOn with
  | h u =>
    induction c' using Quot.inductionOn with
    | h v =>
      have hr := diamondOpenGraph_open_preconnected hN hM u v
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => rfl
      | @tail w z hr hadj ih =>
        apply ih.trans
        rw [diamondOpenGraph, SimpleGraph.fromEdgeSet_adj] at hadj
        obtain ⟨⟨e, _, he⟩, _⟩ := hadj
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · apply compatible_cluster_labels_ends <;> assumption
        · exact (compatible_cluster_labels_ends hN hM A f g hfg e).symm

theorem loopPrimalCluster_surjective (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Function.Surjective (loopPrimalCluster hN hM A) := by
  intro c
  induction c using Quot.inductionOn with
  | h v =>
    refine ⟨directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
      (ribbonVertexDart hN hM v), ?_⟩
    rfl

theorem loopDualCluster_surjective (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Function.Surjective (loopDualCluster hN hM A) :=
  (loopPrimalCluster_surjective hN hM (translatedDual A)).comp
    (translatedDualLoopEquiv hN hM A).surjective

local instance primalClusterFintype (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Fintype (diamondOpenGraph hN hM true A).ConnectedComponent := Fintype.ofFinite _

abbrev LoopIncidenceVertex (hN : Even N) (hM : Even M) (A : RCConfig N M) :=
  (diamondOpenGraph hN hM true A).ConnectedComponent ⊕
    (diamondOpenGraph hN hM true (translatedDual A)).ConnectedComponent

/-- The actual signed incidence matrix; loops remain distinct indexed edges. -/
def loopIncidenceMatrix (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Matrix (LoopIncidenceVertex hN hM A) (Loop hN hM (rcSmoothing A)) ℚ := 
  fun v q => (if v = Sum.inl (loopPrimalCluster hN hM A q) then 1 else 0) -
    (if v = Sum.inr (loopDualCluster hN hM A q) then 1 else 0)

def loopIncidenceBoundary (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    (Loop hN hM (rcSmoothing A) → ℚ) →ₗ[ℚ] (LoopIncidenceVertex hN hM A → ℚ) := 
  Matrix.toLin' (loopIncidenceMatrix hN hM A)

def loopIncidenceCoboundary (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    (LoopIncidenceVertex hN hM A → ℚ) →ₗ[ℚ] (Loop hN hM (rcSmoothing A) → ℚ) where
  toFun f q := f (.inl (loopPrimalCluster hN hM A q)) - f (.inr (loopDualCluster hN hM A q))
  map_add' _ _ := by ext; simp [Pi.add_apply]; ring
  map_smul' _ _ := by ext; simp [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem incidenceKernel_constant (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : LinearMap.ker (loopIncidenceCoboundary hN hM A))
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (v : LoopIncidenceVertex hN hM A) : f.val v = f.val (.inl c) := by
  have hfg (q : Loop hN hM (rcSmoothing A)) := sub_eq_zero.mp (congrFun f.property q)
  cases v with
  | inl c' =>
      exact compatible_cluster_labels_constant hN hM A
        (fun c => f.val (.inl c)) (fun c => f.val (.inr c)) hfg c' c
  | inr d =>
      obtain ⟨q, rfl⟩ := loopDualCluster_surjective hN hM A d
      exact (hfg q).symm.trans (compatible_cluster_labels_constant hN hM A
        (fun c => f.val (.inl c)) (fun c => f.val (.inr c)) hfg _ c)

/-- The only potentials with zero incidence coboundary are constant potentials. -/
def incidenceKernelConstantEquiv (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) :
    LinearMap.ker (loopIncidenceCoboundary hN hM A) ≃ₗ[ℚ] ℚ where
  toFun f := f.val (.inl ((diamondOpenGraph hN hM true A).connectedComponentMk
    (originFace hNp hMp)))
  invFun a := ⟨fun _ => a, by ext; exact sub_self a⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    exact (incidenceKernel_constant hN hM A f _ v).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem loopIncidenceCoboundary_eq_transpose (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    loopIncidenceCoboundary hN hM A = Matrix.toLin' (loopIncidenceMatrix hN hM A).transpose := by
  apply LinearMap.ext
  intro f
  funext q
  change f (.inl (loopPrimalCluster hN hM A q)) - f (.inr (loopDualCluster hN hM A q)) =
    ∑ v, loopIncidenceMatrix hN hM A v q * f v
  simp [loopIncidenceMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The incidence circulation space has dimension at most one. This is the
algebraic form of the torus incidence graph being a tree or a unicyclic graph. -/
theorem finrank_loopIncidenceCycleSpace_le_one (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) :
    Module.finrank ℚ (LinearMap.ker (loopIncidenceBoundary hN hM A)) ≤ 1 := by
  have hk : Module.finrank ℚ (LinearMap.ker (loopIncidenceCoboundary hN hM A)) = 1 := by
    rw [(incidenceKernelConstantEquiv hN hM hNp hMp A).finrank_eq, Module.finrank_self]
  have hr : Module.finrank ℚ (LinearMap.range (loopIncidenceBoundary hN hM A)) =
      Module.finrank ℚ (LinearMap.range (loopIncidenceCoboundary hN hM A)) := by
    rw [loopIncidenceCoboundary_eq_transpose]
    exact (Matrix.rank_transpose _).symm
  have hb := LinearMap.finrank_range_add_finrank_ker (loopIncidenceBoundary hN hM A)
  have hc := LinearMap.finrank_range_add_finrank_ker (loopIncidenceCoboundary hN hM A)
  have hv : Fintype.card (LoopIncidenceVertex hN hM A) =
      clusterCount hN hM true A + clusterCount hN hM true (translatedDual A) := by
    rw [Fintype.card_sum]
    simp [clusterCount, Nat.card_eq_fintype_card]
  rw [Module.finrank_pi, hr] at hb
  rw [Module.finrank_pi, hk, hv] at hc
  have hl := rcLoopCount_le_primal_dual_clusters hN hM A
  change Fintype.card (Loop hN hM (rcSmoothing A)) ≤ _ at hl
  omega

end

end PottsDiscontinuity.TorusLoops
