module

public import PottsDiscontinuity.Torus.LoopRotationNumber

@[expose] public section

namespace PottsDiscontinuity.Torus

open SixVertex

variable {N M : ℕ}

/-!
# Corners of the primal ribbon vertices

The canonically directed medial edges are exactly the four boundary corners of every
black face. With all primal edges closed, their boundary permutation rotates these
four corners counterclockwise. This identifies the ribbon vertices without assuming
an Euler formula or a classification of embedded curves.
-/

/-- The face to the left of a directed medial edge slot. -/
def leftFace : Dart N M → Fin N × Fin M
  | ((i, j), .east) => (i, j)
  | ((i, j), .north) => (prv i, j)
  | ((i, j), .west) => (prv i, prv j)
  | ((i, j), .south) => (i, prv j)

/-- The counterclockwise boundary dart of a face with the specified direction. -/
def faceCorner (v : Fin N × Fin M) : Port → Dart N M
  | .east => (v, .east)
  | .north => ((nxt v.1, v.2), .north)
  | .west => ((nxt v.1, nxt v.2), .west)
  | .south => ((v.1, nxt v.2), .south)

@[simp] theorem leftFace_faceCorner (v : Fin N × Fin M) (p : Port) :
    leftFace (faceCorner v p) = v := by
  cases p <;> simp only [faceCorner, leftFace, nxt, prv, Equiv.symm_apply_apply]

@[simp] theorem faceCorner_leftFace (d : Dart N M) :
    faceCorner (leftFace d) d.2 = d := by
  rcases d with ⟨⟨i, j⟩, p⟩
  cases p <;> simp only [faceCorner, leftFace, nxt, prv, Equiv.apply_symm_apply]

/-- The reference arrows are precisely those with a black face on the left. -/
theorem dartOut_checker_eq_leftFace (hN : Even N) (hM : Even M) (d : Dart N M) :
    dartOut (checkerArrows N M) d = checker (leftFace d) := by
  rcases d with ⟨⟨i, j⟩, p⟩
  cases p <;> simp only [dartOut, localOut, checkerArrows, ArrowConfig.left,
    ArrowConfig.right, ArrowConfig.below, ArrowConfig.above, leftFace,
    checker_prv_x hN, checker_prv_y hM, Bool.not_not]

/-- The actual ribbon-corner parametrization of canonical directed medial edges. -/
def ribbonCornerEquiv (hN : Even N) (hM : Even M) :
    FaceVertex N M true × Port ≃ DirectedDart (checkerArrows N M) where
  toFun x := ⟨faceCorner x.1.val x.2, by
    rw [dartOut_checker_eq_leftFace hN hM, leftFace_faceCorner, x.1.property]⟩
  invFun d := (⟨leftFace d.val, by
    rw [← dartOut_checker_eq_leftFace hN hM]
    exact d.property⟩, d.val.2)
  left_inv x := by
    rcases x with ⟨v, p⟩
    apply Prod.ext
    · exact Subtype.ext (leftFace_faceCorner v.val p)
    · cases p <;> rfl
  right_inv d := Subtype.ext (faceCorner_leftFace d.val)

@[simp] theorem ribbonCornerEquiv_val (hN : Even N) (hM : Even M)
    (v : FaceVertex N M true) (p : Port) :
    (ribbonCornerEquiv hN hM (v, p)).val = faceCorner v.val p := rfl

/-- Counterclockwise rotation of boundary directions around a black face. -/
def ccwPort : Port → Port
  | .east => .north
  | .north => .west
  | .west => .south
  | .south => .east

/-- Clockwise rotation, the inverse direction. -/
def cwPort : Port → Port
  | .east => .south
  | .south => .west
  | .west => .north
  | .north => .east

def ccwPortPerm : Equiv.Perm Port :=
  ⟨ccwPort, cwPort, by intro p; cases p <;> rfl, by intro p; cases p <;> rfl⟩

/-- The boundary of the disjoint primal vertex discs, before any open ribbon is attached. -/
def faceRotation (hN : Even N) (hM : Even M) :
    Equiv.Perm (DirectedDart (checkerArrows N M)) :=
  directedStep (checkerArrows N M) checker
    (checkerArrows_compatible hN hM _)

theorem faceRotation_corner (hN : Even N) (hM : Even M)
    (v : FaceVertex N M true) (p : Port) :
    faceRotation hN hM (ribbonCornerEquiv hN hM (v, p)) =
      ribbonCornerEquiv hN hM (v, ccwPort p) := by
  apply Subtype.ext
  change stepPerm (fun v : Fin N × Fin M => checker v) (faceCorner v.val p) =
    faceCorner v.val (ccwPort p)
  rcases v with ⟨⟨i, j⟩, hv⟩
  cases p <;> simp only [faceCorner, stepPerm_apply, strandReverse, edgeReverse,
    nxt, prv, Equiv.symm_apply_apply, checker_nxt_x hN, checker_nxt_y hM,
    hv, Bool.not_true, Bool.not_false, ccwPort, pairedPort]

theorem faceRotation_pow_corner (hN : Even N) (hM : Even M)
    (v : FaceVertex N M true) (p : Port) (n : ℕ) :
    (faceRotation hN hM ^ n) (ribbonCornerEquiv hN hM (v, p)) =
      ribbonCornerEquiv hN hM (v, (ccwPortPerm ^ n) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, faceRotation_corner, pow_succ', Equiv.Perm.mul_apply]
    rfl

/-- The vertex cycles of the ribbon rotation are exactly the primal face vertices. -/
theorem sameCycle_faceRotation (hN : Even N) (hM : Even M)
    (d e : DirectedDart (checkerArrows N M)) :
    (faceRotation hN hM).SameCycle d e ↔ leftFace d.val = leftFace e.val := by
  constructor
  · apply sameCycle_invariant (faceRotation hN hM)
    intro x
    obtain ⟨⟨v, p⟩, rfl⟩ := (ribbonCornerEquiv hN hM).surjective x
    simp [faceRotation_corner]
  · intro hde
    obtain ⟨⟨v, p⟩, rfl⟩ := (ribbonCornerEquiv hN hM).surjective d
    obtain ⟨⟨w, q⟩, rfl⟩ := (ribbonCornerEquiv hN hM).surjective e
    have hvw : v = w := Subtype.ext (by
      simp_all)
    subst w
    have hc : ∀ p q : Port, ∃ n : Fin 4, (ccwPortPerm ^ n.val) p = q := by decide
    obtain ⟨n, hn⟩ := hc p q
    refine ⟨n.val, ?_⟩
    rw [zpow_natCast, faceRotation_pow_corner, hn]

/-!
# The cellular boundary permutation

Open primal ribbons interchange the two corner slots at their medial midpoint.
Composing this edge pairing with the vertex rotation gives exactly the smoothing
permutation, including small periods and parallel indexed edges.
-/

/-- Switching from closed to open ribbons at their indexed medial midpoints. -/
def ribbonSwitch (A : RCConfig N M) (d : Dart N M) : Dart N M :=
  strandReverse (rcSmoothing A) (strandReverse checker d)

theorem ribbonSwitch_involutive (A : RCConfig N M) :
    Function.Involutive (ribbonSwitch A) := by
  have ht : ∀ (c a : Bool) (p : Port),
      pairedPort (Bool.xor c a) (pairedPort c
        (pairedPort (Bool.xor c a) (pairedPort c p))) = p := by decide
  rintro ⟨v, p⟩
  solve_by_elim [Prod.ext]

theorem ribbonSwitch_eq_self_iff (A : RCConfig N M) (d : Dart N M) :
    ribbonSwitch A d = d ↔ A d.1 = false := by
  have ht : ∀ (c a : Bool) (p : Port),
      pairedPort (Bool.xor c a) (pairedPort c p) = p ↔ a = false := by decide
  rcases d with ⟨v, p⟩
  simpa [ribbonSwitch, strandReverse, rcSmoothing] using ht (checker v) (A v) p

theorem dartOut_ribbonSwitch (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (d : Dart N M) :
    dartOut (checkerArrows N M) (ribbonSwitch A d) =
      dartOut (checkerArrows N M) d := by
  unfold ribbonSwitch
  simp [dartOut_strandReverse (checkerArrows_compatible hN hM _), Bool.not_not]

/-- The edge pairing fixes closed slots and interchanges the two sides of each open ribbon. -/
def ribbonEdgePairing (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Equiv.Perm (DirectedDart (checkerArrows N M)) :=
  let e : Equiv.Perm (Dart N M) :=
    ⟨ribbonSwitch A, ribbonSwitch A,
      ribbonSwitch_involutive A, ribbonSwitch_involutive A⟩
  e.subtypeEquiv (fun d => by
    change _ ↔
      dartOut (checkerArrows N M) (ribbonSwitch A d) = true
    rw [dartOut_ribbonSwitch hN hM])

@[simp] theorem ribbonEdgePairing_val (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (d : DirectedDart (checkerArrows N M)) :
    (ribbonEdgePairing hN hM A d).val = ribbonSwitch A d.val := rfl

theorem ribbonEdgePairing_involutive (hN : Even N) (hM : Even M)
    (A : RCConfig N M) : Function.Involutive (ribbonEdgePairing hN hM A) := by
  intro d
  exact Subtype.ext (ribbonSwitch_involutive A d.val)

theorem ribbonEdgePairing_eq_self_iff (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (d : DirectedDart (checkerArrows N M)) :
    ribbonEdgePairing hN hM A d = d ↔ A d.val.1 = false := by
  rw [Subtype.ext_iff, ribbonEdgePairing_val, ribbonSwitch_eq_self_iff]

/-- Boundary traversal of the primal vertex discs with their open ribbons attached. -/
def ribbonBoundary (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Equiv.Perm (DirectedDart (checkerArrows N M)) :=
  (faceRotation hN hM).trans (ribbonEdgePairing hN hM A)

/-- The ribbon boundary and the medial smoothing agree as permutations, not merely in count. -/
theorem ribbonBoundary_eq_directedStep (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    ribbonBoundary hN hM A = directedStep (checkerArrows N M) (rcSmoothing A)
      (checkerArrows_compatible hN hM _) := by
  apply Equiv.ext
  intro d
  apply Subtype.ext
  change strandReverse (rcSmoothing A)
      (strandReverse checker
        (strandReverse checker (edgeReverse d.val))) =
    strandReverse (rcSmoothing A) (edgeReverse d.val)
  rw [strandReverse_involutive]

/-- Boundary components of the actual open ribbon subgraph. -/
abbrev RibbonBoundaryComponent (hN : Even N) (hM : Even M) (A : RCConfig N M) :=
  Quotient (Equiv.Perm.SameCycle.setoid (ribbonBoundary hN hM A))

/-- Identification of every boundary component with its RC loop. -/
def ribbonBoundaryLoopEquiv (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    RibbonBoundaryComponent hN hM A ≃ Loop hN hM (rcSmoothing A) := by
  unfold RibbonBoundaryComponent Loop DirectedLoop
  rw [ribbonBoundary_eq_directedStep]

theorem card_ribbonBoundaryComponent (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    Nat.card (RibbonBoundaryComponent hN hM A) = rcLoopCount hN hM A := by
  rw [Nat.card_congr (ribbonBoundaryLoopEquiv hN hM A), Nat.card_eq_fintype_card]
  rfl

/-!
# Indexed ribbon ends and diamond endpoints

Each medial midpoint carries two canonical outgoing slots. These are the two
ends of its primal ribbon, even when the period identifies their face labels.
-/

/-- The two primal ribbon ends at an indexed diamond edge. -/
def ribbonEnd (v : Fin N × Fin M) (b : Bool) : Dart N M :=
  (v, if checker v then (if b then .west else .east)
    else (if b then .south else .north))

theorem dartOut_checker_at (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) (p : Port) :
    dartOut (checkerArrows N M) (v, p) =
      match p with
      | .west | .east => checker v
      | .south | .north => !checker v := by
  cases p <;> simp only [dartOut, localOut, checkerArrows, ArrowConfig.left,
    ArrowConfig.right, ArrowConfig.below, ArrowConfig.above,
    checker_prv_x hN, checker_prv_y hM, Bool.not_not]

theorem ribbonEnd_out (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) (b : Bool) :
    dartOut (checkerArrows N M) (ribbonEnd v b) = true := by
  unfold ribbonEnd
  cases hc : checker v <;> cases b <;>
    simp only [hc, Bool.false_eq_true, ite_false, ite_true, dartOut_checker_at hN hM,
      Bool.not_false]

/-- Which of the two ends a slot occupies. -/
def ribbonEndSide : Port → Bool
  | .west | .south => true
  | .east | .north => false

@[simp] theorem ribbonEnd_side (v : Fin N × Fin M) (b : Bool) :
    ribbonEndSide (ribbonEnd v b).2 = b := by
  cases hc : checker v <;> cases b <;> simp [ribbonEnd, hc, ribbonEndSide]

theorem ribbonEnd_recover (hN : Even N) (hM : Even M)
    (d : DirectedDart (checkerArrows N M)) :
    ribbonEnd d.val.1 (ribbonEndSide d.val.2) = d.val := by
  rcases d with ⟨⟨v, p⟩, hd⟩
  rw [dartOut_checker_at hN hM] at hd
  cases p <;> cases hc : checker v <;>
    simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ribbonEnd,
      ribbonEndSide, ite_false, ite_true]

/-- The two-end parametrization retains the full indexed edge set. -/
def ribbonEndEquiv (hN : Even N) (hM : Even M) :
    (Fin N × Fin M) × Bool ≃ DirectedDart (checkerArrows N M) where
  toFun x := ⟨ribbonEnd x.1 x.2, ribbonEnd_out hN hM x.1 x.2⟩
  invFun d := (d.val.1, ribbonEndSide d.val.2)
  left_inv x := by
    apply Prod.ext
    · rfl
    · exact ribbonEnd_side x.1 x.2
  right_inv d := Subtype.ext (ribbonEnd_recover hN hM d)

@[simp] theorem ribbonEndEquiv_val (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) (b : Bool) :
    (ribbonEndEquiv hN hM (v, b)).val = ribbonEnd v b := rfl

/-- The face incident to each ribbon end is the corresponding diamond endpoint. -/
theorem leftFace_ribbonEnd (v : Fin N × Fin M) (b : Bool) :
    leftFace (ribbonEnd v b) = faceEndpointRaw true v b := by
  cases hc : checker v <;> cases b <;>
    simp only [ribbonEnd, hc, Bool.false_eq_true, ite_false, ite_true,
      leftFace, faceEndpointRaw]

/-- An open indexed ribbon exchanges its two ends; a closed ribbon fixes them. -/
theorem ribbonSwitch_ribbonEnd (A : RCConfig N M) (v : Fin N × Fin M) (b : Bool) :
    ribbonSwitch A (ribbonEnd v b) = ribbonEnd v (Bool.xor (A v) b) := by
  cases hc : checker v <;> cases ha : A v <;> cases b <;>
    simp only [ribbonSwitch, strandReverse, rcSmoothing, ribbonEnd, hc, ha,
      Bool.false_eq_true, ite_false, ite_true, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, pairedPort]

theorem ribbonEdgePairing_end (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) (b : Bool) :
    ribbonEdgePairing hN hM A (ribbonEndEquiv hN hM (v, b)) =
      ribbonEndEquiv hN hM (v, Bool.xor (A v) b) := by
  apply Subtype.ext
  exact ribbonSwitch_ribbonEnd ..

/-!
# Attaching one indexed ribbon

Changing one primal edge composes the boundary permutation with the transposition
of its two ends. This is the combinatorial cut-and-join operation needed to count
boundary components under ribbon attachment.
-/

/-- Toggle one indexed primal edge. -/
def toggleEdge (A : RCConfig N M) (v : Fin N × Fin M) : RCConfig N M :=
  Function.update A v (!A v)

@[simp] theorem toggleEdge_at (A : RCConfig N M) (v : Fin N × Fin M) :
    toggleEdge A v v = !A v := by simp [toggleEdge, Function.update_self]

theorem toggleEdge_away (A : RCConfig N M) {v w : Fin N × Fin M} (h : w ≠ v) :
    toggleEdge A v w = A w := Function.update_of_ne h _ _

/-- The transposition of the two distinct slots of one indexed ribbon. -/
def ribbonEndSwap (hN : Even N) (hM : Even M) (v : Fin N × Fin M) :
    Equiv.Perm (DirectedDart (checkerArrows N M)) :=
  Equiv.swap (ribbonEndEquiv hN hM (v, false)) (ribbonEndEquiv hN hM (v, true))

theorem ribbonEndSwap_end (hN : Even N) (hM : Even M)
    (v w : Fin N × Fin M) (b : Bool) :
    ribbonEndSwap hN hM v (ribbonEndEquiv hN hM (w, b)) =
      ribbonEndEquiv hN hM (w, if w = v then !b else b) := by
  by_cases hw : w = v
  · subst w
    cases b <;> simp only [ribbonEndSwap, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ite_true, Bool.not_false, Bool.not_true]
  · simp [ribbonEndSwap, Equiv.swap_apply_of_ne_of_ne, hw]

theorem ribbonEdgePairing_toggle (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) :
    ribbonEdgePairing hN hM (toggleEdge A v) =
      ribbonEndSwap hN hM v * ribbonEdgePairing hN hM A := by
  apply Equiv.ext
  intro d
  obtain ⟨⟨w, b⟩, rfl⟩ := (ribbonEndEquiv hN hM).surjective d
  rw [Equiv.Perm.mul_apply, ribbonEdgePairing_end, ribbonEdgePairing_end,
    ribbonEndSwap_end]
  by_cases hw : w = v
  · simp_all
  · simp [toggleEdge_away, hw]

/-- Toggling an indexed primal edge cuts or joins its two boundary strands. -/
theorem ribbonBoundary_toggle (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) :
    ribbonBoundary hN hM (toggleEdge A v) =
      ribbonEndSwap hN hM v * ribbonBoundary hN hM A := by
  apply Equiv.ext
  intro d
  change ribbonEdgePairing hN hM (toggleEdge A v) (faceRotation hN hM d) = _
  rw [ribbonEdgePairing_toggle]
  rfl

/-!
# Ribbon components are the open primal clusters

Connectivity is generated by rotations within a vertex disc and crossings of an
open ribbon. The resulting quotient is identified with the existing diamond graph
connected components; no topological classification is assumed.
-/

/-- The primal vertex incident to a canonical corner. -/
def ribbonFace (hN : Even N) (hM : Even M)
    (d : DirectedDart (checkerArrows N M)) : FaceVertex N M true :=
  ⟨leftFace d.val, by rw [← dartOut_checker_eq_leftFace hN hM]; exact d.property⟩

@[simp] theorem ribbonFace_end (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) (b : Bool) :
    ribbonFace hN hM (ribbonEndEquiv hN hM (v, b)) =
      faceEndpoint hN hM true v b :=
  Subtype.ext (leftFace_ribbonEnd v b)

/-- Generating moves within a ribbon vertex or across an attached ribbon. -/
def ribbonAdjacent (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (d e : DirectedDart (checkerArrows N M)) : Prop :=
  (faceRotation hN hM).SameCycle d e ∨ ribbonEdgePairing hN hM A d = e

/-- Connectivity of the actual rotation-and-edge-pairing combinatorial map. -/
def RibbonConnected (hN : Even N) (hM : Even M) (A : RCConfig N M) :=
  Relation.EqvGen (ribbonAdjacent hN hM A)

theorem ribbonConnected_of_face_eq (hN : Even N) (hM : Even M) (A : RCConfig N M)
    {d e : DirectedDart (checkerArrows N M)}
    (h : ribbonFace hN hM d = ribbonFace hN hM e) : RibbonConnected hN hM A d e := by
  apply Relation.EqvGen.rel
  exact Or.inl ((sameCycle_faceRotation hN hM d e).mpr (congrArg Subtype.val h))

theorem diamond_endpoints_reachable (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) (hv : A v = true) :
    (diamondOpenGraph hN hM true A).Reachable
      (faceEndpoint hN hM true v false) (faceEndpoint hN hM true v true) := by
  by_cases he : faceEndpoint hN hM true v false = faceEndpoint hN hM true v true
  · simp_all
  · apply SimpleGraph.Adj.reachable
    exact ⟨⟨v, hv, rfl⟩, he⟩

theorem ribbonEdgePairing_reachable (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (d : DirectedDart (checkerArrows N M)) :
    (diamondOpenGraph hN hM true A).Reachable (ribbonFace hN hM d)
      (ribbonFace hN hM (ribbonEdgePairing hN hM A d)) := by
  obtain ⟨⟨v, b⟩, rfl⟩ := (ribbonEndEquiv hN hM).surjective d
  rw [ribbonEdgePairing_end, ribbonFace_end, ribbonFace_end]
  cases ha : A v
  · simp
  · cases b
    · apply diamond_endpoints_reachable <;> assumption
    · exact (diamond_endpoints_reachable hN hM A v ha).symm

theorem ribbonConnected_reachable (hN : Even N) (hM : Even M) (A : RCConfig N M)
    {d e : DirectedDart (checkerArrows N M)} (h : RibbonConnected hN hM A d e) :
    (diamondOpenGraph hN hM true A).Reachable (ribbonFace hN hM d)
      (ribbonFace hN hM e) := by
  induction h with
  | rel d e h =>
    rcases h with h | rfl
    · have he : ribbonFace hN hM d = ribbonFace hN hM e :=
        Subtype.ext ((sameCycle_faceRotation hN hM d e).mp h)
      simp_all
    · exact ribbonEdgePairing_reachable ..
  | refl d => exact SimpleGraph.Reachable.refl _
  | symm d e _ ih => exact ih.symm
  | trans d e f _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A specified corner of each primal vertex, used only to construct the quotient inverse. -/
def ribbonVertexDart (hN : Even N) (hM : Even M) (v : FaceVertex N M true) :
    DirectedDart (checkerArrows N M) := ribbonCornerEquiv hN hM (v, .east)

@[simp] theorem ribbonFace_vertexDart (hN : Even N) (hM : Even M)
    (v : FaceVertex N M true) : ribbonFace hN hM (ribbonVertexDart hN hM v) = v :=
  Subtype.ext (leftFace_faceCorner v.val .east)

theorem ribbonConnected_endpoints (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) (hv : A v = true) :
    RibbonConnected hN hM A
      (ribbonVertexDart hN hM (faceEndpoint hN hM true v false))
      (ribbonVertexDart hN hM (faceEndpoint hN hM true v true)) := by
  have he : RibbonConnected hN hM A
      (ribbonEndEquiv hN hM (v, false)) (ribbonEndEquiv hN hM (v, true)) := by
    apply Relation.EqvGen.rel
    right
    simp [ribbonEdgePairing_end, hv]
  exact Relation.EqvGen.trans _ _ _
    (ribbonConnected_of_face_eq hN hM A (by simp))
    (Relation.EqvGen.trans _ _ _ he (ribbonConnected_of_face_eq hN hM A (by simp)))

theorem ribbonConnected_vertices_of_adj (hN : Even N) (hM : Even M)
    (A : RCConfig N M) {u v : FaceVertex N M true}
    (h : (diamondOpenGraph hN hM true A).Adj u v) :
    RibbonConnected hN hM A (ribbonVertexDart hN hM u) (ribbonVertexDart hN hM v) := by
  rw [diamondOpenGraph, SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨w, hw, he⟩, _⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply ribbonConnected_endpoints <;> assumption
  · exact Relation.EqvGen.symm _ _ (ribbonConnected_endpoints hN hM A w hw)

theorem ribbonConnected_vertices_of_reachable (hN : Even N) (hM : Even M)
    (A : RCConfig N M) {u v : FaceVertex N M true}
    (h : (diamondOpenGraph hN hM true A).Reachable u v) :
    RibbonConnected hN hM A (ribbonVertexDart hN hM u) (ribbonVertexDart hN hM v) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ ha ih =>
    exact Relation.EqvGen.trans _ _ _ ih (ribbonConnected_vertices_of_adj hN hM A ha)

/-- Rotation-and-ribbon connectivity is precisely open diamond connectivity. -/
theorem ribbonConnected_iff_reachable (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (d e : DirectedDart (checkerArrows N M)) :
    RibbonConnected hN hM A d e ↔
      (diamondOpenGraph hN hM true A).Reachable (ribbonFace hN hM d)
        (ribbonFace hN hM e) := by
  constructor
  · exact ribbonConnected_reachable hN hM A
  · intro h
    exact Relation.EqvGen.trans _ _ _
      (ribbonConnected_of_face_eq hN hM A (by simp))
      (Relation.EqvGen.trans _ _ _ (ribbonConnected_vertices_of_reachable hN hM A h)
        (ribbonConnected_of_face_eq hN hM A (by simp)))

/-- Components of the primal ribbon subgraph, defined from its generating permutations. -/
abbrev RibbonComponent (hN : Even N) (hM : Even M) (A : RCConfig N M) :=
  Quotient (Relation.EqvGen.setoid (ribbonAdjacent hN hM A))

/-- The cellular ribbon components and the actual open clusters are canonically equivalent. -/
def ribbonComponentEquiv (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    RibbonComponent hN hM A ≃ (diamondOpenGraph hN hM true A).ConnectedComponent where
  toFun := Quotient.lift (fun d =>
    (diamondOpenGraph hN hM true A).connectedComponentMk (ribbonFace hN hM d))
    (fun _ _ h => SimpleGraph.ConnectedComponent.sound (ribbonConnected_reachable hN hM A h))
  invFun := Quot.lift (fun v => Quotient.mk _ (ribbonVertexDart hN hM v))
    (fun _ _ h => Quotient.sound (ribbonConnected_vertices_of_reachable hN hM A h))
  left_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro d
    exact Quotient.sound (ribbonConnected_of_face_eq hN hM A (by simp))
  right_inv := by
    intro x
    refine Quot.inductionOn x ?_
    intro v
    change (diamondOpenGraph hN hM true A).connectedComponentMk
      (ribbonFace hN hM (ribbonVertexDart hN hM v)) = _
    rw [ribbonFace_vertexDart]
    rfl

theorem card_ribbonComponent (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Nat.card (RibbonComponent hN hM A) = clusterCount hN hM true A :=
  Nat.card_congr (ribbonComponentEquiv hN hM A)

end PottsDiscontinuity.Torus
