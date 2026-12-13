module

public import PottsDiscontinuity.Torus.EdgeOrder

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Torus

open Finset Matrix SixVertex Module
open scoped Classical

variable {N M : ℕ}

/-!
# The boundary-of-boundary identity

Incidence pairing is discrete integration by parts. Reindexing corner sums by the
boundary permutation then proves that every capped ribbon face has zero divergence.
-/

theorem diamondBoundary_pairing (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (g : FaceVertex N M true → ℚ) (f : OpenDiamondEdge A → ℚ) :
    ∑ u, g u * diamondBoundary hN hM A f u =
      ∑ e, diamondCoboundary hN hM A g e * f e := by
  change ∑ u, g u * ∑ e, diamondIncidence hN hM A u e * f e = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ =
        (∑ u, diamondIncidence hN hM A u e * g u) * f e := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      simp [diamondIncidence, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, diamondCoboundary_apply]

theorem ribbon_corner_pairing (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (g : FaceVertex N M true → ℚ) (f : RibbonBoundaryComponent hN hM A → ℚ) :
    ∑ e : OpenDiamondEdge A,
      diamondCoboundary hN hM A g e * ribbonFaceBoundary hN hM A f e =
      ∑ d : DirectedDart (checkerArrows N M),
        (g (ribbonFace hN hM d) -
          g (ribbonFace hN hM (ribbonEdgePairing hN hM A d))) *
          f (ribbonBoundaryOf hN hM A d) := by
  change ∑ e : OpenDiamondEdge A,
    (g (faceEndpoint hN hM true e.val true) - g (faceEndpoint hN hM true e.val false)) *
      (f (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val, true))) -
        f (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val, false)))) = _
  rw [← Finset.sum_subtype (univ.filter fun v => A v = true)
    (by intro v; simp) (fun v =>
      (g (faceEndpoint hN hM true v true) - g (faceEndpoint hN hM true v false)) *
        (f (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (v, true))) -
          f (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (v, false))))),
    Finset.sum_filter, ← (ribbonEndEquiv hN hM).sum_comp]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  simp [Fintype.sum_bool, ribbonEdgePairing_end, ribbonFace_end]
  cases A v <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  all_goals ring

theorem sum_ribbon_corner_pairing_eq_zero (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (g : FaceVertex N M true → ℚ) (f : RibbonBoundaryComponent hN hM A → ℚ) :
    ∑ d : DirectedDart (checkerArrows N M),
      (g (ribbonFace hN hM d) -
        g (ribbonFace hN hM (ribbonEdgePairing hN hM A d))) *
        f (ribbonBoundaryOf hN hM A d) = 0 := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Fintype.sum_equiv (ribbonBoundary hN hM A) _ _ ?_
  intro d
  rw [ribbonBoundaryOf_step]
  have hp : ribbonEdgePairing hN hM A (ribbonBoundary hN hM A d) = faceRotation hN hM d :=
    ribbonEdgePairing_involutive hN hM A _
  rw [hp]
  have hr : ribbonFace hN hM (faceRotation hN hM d) = ribbonFace hN hM d :=
    Subtype.ext ((sameCycle_faceRotation hN hM _ _).mp Equiv.Perm.SameCycle.rfl.apply_left)
  simp_all

/-- A capped ribbon face boundary is a conserved chain on the actual open graph. -/
theorem ribbonFaceBoundary_mem_cycleSpace (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : RibbonBoundaryComponent hN hM A → ℚ) :
    ribbonFaceBoundary hN hM A f ∈ diamondCycleSpace hN hM A := by
  funext u
  simp [Pi.zero_apply]
  have he := diamondBoundary_pairing hN hM A (fun v => if u = v then 1 else 0)
    (ribbonFaceBoundary hN hM A f)
  rw [ribbon_corner_pairing] at he
  simpa [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using he.trans
    (sum_ribbon_corner_pairing_eq_zero hN hM A (fun v => if u = v then 1 else 0) f)

/-!
# Conserved flows on ribbon ends

Extend an open-edge chain by zero on the closed indexed edges and assign opposite
outward flows to its two ends. Vertex conservation becomes a zero sum at the four
corners of each primal face.
-/

/-- Extension of an indexed open-edge chain by zero on precisely the closed edges. -/
def extendDiamondChain (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ)
    (v : Fin N × Fin M) : ℚ := if h : A v = true then f ⟨v, h⟩ else 0

@[simp] theorem extendDiamondChain_open (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ)
    (v : Fin N × Fin M) (hv : A v = true) : extendDiamondChain A f v = f ⟨v, hv⟩ := by
  simp [extendDiamondChain, hv, dite_true]

@[simp] theorem extendDiamondChain_closed (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ)
    (v : Fin N × Fin M) (hv : A v = false) : extendDiamondChain A f v = 0 := by
  simp [extendDiamondChain, hv, Bool.false_eq_true, dite_false]

/-- Outward half-edge flow at a canonical ribbon corner. -/
def ribbonHalfFlow (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : OpenDiamondEdge A → ℚ) (d : DirectedDart (checkerArrows N M)) : ℚ :=
  let x := (ribbonEndEquiv hN hM).symm d
  if x.2 then -extendDiamondChain A f x.1 else extendDiamondChain A f x.1

@[simp] theorem ribbonHalfFlow_end (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : OpenDiamondEdge A → ℚ) (v : Fin N × Fin M) (b : Bool) :
    ribbonHalfFlow hN hM A f (ribbonEndEquiv hN hM (v, b)) =
      if b then -extendDiamondChain A f v else extendDiamondChain A f v := by
  simp [ribbonHalfFlow, Equiv.symm_apply_apply]

theorem sum_ribbonHalfFlow_pairing (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : OpenDiamondEdge A → ℚ) (g : FaceVertex N M true → ℚ) :
    ∑ d : DirectedDart (checkerArrows N M),
      g (ribbonFace hN hM d) * ribbonHalfFlow hN hM A f d =
      -(∑ u, g u * diamondBoundary hN hM A f u) := by
  rw [diamondBoundary_pairing, ← (ribbonEndEquiv hN hM).sum_comp]
  conv_lhs => rw [Fintype.sum_prod_type]
  have hc : ∑ e, diamondCoboundary hN hM A g e * f e =
      ∑ e : OpenDiamondEdge A,
        (g (faceEndpoint hN hM true e.val true) - g (faceEndpoint hN hM true e.val false)) *
          extendDiamondChain A f e.val := Finset.sum_congr rfl (fun e _ => by rw [extendDiamondChain_open]; rfl)
  rw [hc,
    ← Finset.sum_subtype (univ.filter fun v => A v = true)
    (by intro v; simp) (fun v =>
      (g (faceEndpoint hN hM true v true) - g (faceEndpoint hN hM true v false)) *
        extendDiamondChain A f v), Finset.sum_filter, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp [Fintype.sum_bool, ribbonFace_end, ribbonHalfFlow_end,
    Bool.false_eq_true, ite_true, ite_false]
  cases ha : A v
  · simp [*]
  · grind

/-- Vertex conservation is the four-corner zero-sum identity on every primal disc. -/
theorem sum_ribbonHalfFlow_corners (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (v : FaceVertex N M true) :
    ∑ p : Port, ribbonHalfFlow hN hM A f.val (ribbonCornerEquiv hN hM (v, p)) = 0 := by
  have he := sum_ribbonHalfFlow_pairing hN hM A f.val (fun w => if v = w then 1 else 0)
  rw [f.property] at he
  simp [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] at he
  rw [← (ribbonCornerEquiv hN hM).sum_comp, Fintype.sum_prod_type] at he
  have hx : ∀ (w : FaceVertex N M true) (p : Port),
      ribbonFace hN hM (ribbonCornerEquiv hN hM (w, p)) = w :=
    fun w p => Subtype.ext (leftFace_faceCorner w.val p)
  simp [hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
  exact he

/-!
# Cyclic-order primitives of conserved half-edge flows

On each primal vertex disc the four outward flows sum to zero. Integrating around
its ordered corners therefore gives a primitive, normalized to zero at the east
corner. This normalization is explicit and uses no selected existence witness.
-/

theorem sum_port (t : Port → ℚ) :
    ∑ p : Port, t p = t .west + t .east + t .south + t .north := by
  have hu : (univ : Finset Port) = {.west, .east, .south, .north} := by decide
  simp [hu, add_assoc]

/-- The zero-east-corner primitive of a four-component zero-sum flow. -/
def cornerPrimitiveValue (t : Port → ℚ) : Port → ℚ
  | .east => 0
  | .north => -t .north
  | .west => -t .north - t .west
  | .south => t .east

theorem cornerPrimitiveValue_cw_sub (t : Port → ℚ) (ht : ∑ p : Port, t p = 0) (p : Port) :
    cornerPrimitiveValue t (cwPort p) - cornerPrimitiveValue t p = t p := by
  rw [sum_port] at ht
  cases p <;> simp only [cwPort, cornerPrimitiveValue] <;> linarith

theorem faceRotation_symm_corner (hN : Even N) (hM : Even M)
    (v : FaceVertex N M true) (p : Port) :
    (faceRotation hN hM).symm (ribbonCornerEquiv hN hM (v, p)) =
      ribbonCornerEquiv hN hM (v, cwPort p) := by
  apply (faceRotation hN hM).injective
  rw [Equiv.apply_symm_apply, faceRotation_corner]
  cases p <;> rfl

/-- The normalized primitive on every actual primal ribbon vertex. -/
def ribbonCornerPrimitive (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (d : DirectedDart (checkerArrows N M)) : ℚ :=
  let x := (ribbonCornerEquiv hN hM).symm d
  cornerPrimitiveValue
    (fun p => ribbonHalfFlow hN hM A f.val (ribbonCornerEquiv hN hM (x.1, p))) x.2

@[simp] theorem ribbonCornerPrimitive_corner (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (v : FaceVertex N M true) (p : Port) :
    ribbonCornerPrimitive hN hM A f (ribbonCornerEquiv hN hM (v, p)) =
      cornerPrimitiveValue
        (fun q => ribbonHalfFlow hN hM A f.val (ribbonCornerEquiv hN hM (v, q))) p := by
  simp [ribbonCornerPrimitive, Equiv.symm_apply_apply]

/-- Differentiation around the cyclic vertex order recovers the actual half-edge flow. -/
theorem ribbonCornerPrimitive_rotation_sub (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (d : DirectedDart (checkerArrows N M)) :
    ribbonCornerPrimitive hN hM A f ((faceRotation hN hM).symm d) -
      ribbonCornerPrimitive hN hM A f d = ribbonHalfFlow hN hM A f.val d := by
  obtain ⟨⟨v, p⟩, rfl⟩ := (ribbonCornerEquiv hN hM).surjective d
  rw [faceRotation_symm_corner, ribbonCornerPrimitive_corner, ribbonCornerPrimitive_corner]
  exact cornerPrimitiveValue_cw_sub _ (sum_ribbonHalfFlow_corners hN hM A f v) p

/-!
# Euler counting by cellular ribbon attachment

A handle-creating attachment joins two different boundary cycles of the same
component. Count these events in an explicit edge order and prove the Euler
identity by the three possible attachment cases. This count is not yet identified
with the winding-based net statistic of the paper.
-/

/-- A ribbon joins different boundaries of one component, thereby creating a handle. -/
def IsHandleAttachment (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (v : Fin N × Fin M) : Prop :=
  RibbonConnected hN hM A (ribbonEndEquiv hN hM (v, false))
    (ribbonEndEquiv hN hM (v, true)) ∧
  ¬(ribbonBoundary hN hM A).SameCycle (ribbonEndEquiv hN hM (v, false))
    (ribbonEndEquiv hN hM (v, true))

/-- Number of handle-creating attachments, reading the list from right to left.
Repeated indices do not attach an already present ribbon again. -/
def attachmentHandleCount (hN : Even N) (hM : Even M)
    (L : List (Fin N × Fin M)) : ℕ := L.rec 0 (fun v L g => g +
    if v ∈ L then 0 else if IsHandleAttachment hN hM (configOfList L) v then 1 else 0)

@[simp] theorem attachmentHandleCount_nil (hN : Even N) (hM : Even M) :
    attachmentHandleCount hN hM [] = 0 := rfl

theorem attachmentHandleCount_cons (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) (L : List (Fin N × Fin M)) :
    attachmentHandleCount hN hM (v :: L) = attachmentHandleCount hN hM L +
      if v ∈ L then 0 else if IsHandleAttachment hN hM (configOfList L) v then 1 else 0 := rfl

/-- The cellular Euler identity for any duplicate-free ribbon attachment order. -/
theorem euler_attachmentHandleCount (hN : Even N) (hM : Even M)
    (L : List (Fin N × Fin M)) (hL : L.Nodup) :
    2 * clusterCount hN hM true (configOfList L) + L.length =
      rcLoopCount hN hM (configOfList L) + Fintype.card (FaceVertex N M true) +
        2 * attachmentHandleCount hN hM L := by
  induction L with
  | nil =>
    rw [configOfList_nil, clusterCount_closed, rcLoopCount_closed, attachmentHandleCount_nil]
    grind
  | cons v L ih =>
    obtain ⟨hv, ht⟩ := List.nodup_cons.mp hL
    have hc : configOfList L v = false := by simp [configOfList, hv, decide_false]
    rw [configOfList_cons v L hv, List.length_cons]
    by_cases hconn : RibbonConnected hN hM (configOfList L)
        (ribbonEndEquiv hN hM (v, false)) (ribbonEndEquiv hN hM (v, true))
    · have hk := clusterCount_toggle_of_connected hN hM (configOfList L) v hc hconn
      by_cases hbound : (ribbonBoundary hN hM (configOfList L)).SameCycle
          (ribbonEndEquiv hN hM (v, false)) (ribbonEndEquiv hN hM (v, true))
      · have hl := rcLoopCount_toggle_split hN hM (configOfList L) v hbound
        have hh : ¬IsHandleAttachment hN hM (configOfList L) v := fun h => h.2 hbound
        rw [attachmentHandleCount_cons]
        grind
      · have hl := rcLoopCount_toggle_join hN hM (configOfList L) v hbound
        have hh : IsHandleAttachment hN hM (configOfList L) v := ⟨hconn, hbound⟩
        rw [attachmentHandleCount_cons]
        grind
    · have hk := clusterCount_toggle_of_not_connected hN hM (configOfList L) v hc hconn
      have hbound : ¬(ribbonBoundary hN hM (configOfList L)).SameCycle
          (ribbonEndEquiv hN hM (v, false)) (ribbonEndEquiv hN hM (v, true)) :=
        fun h => hconn (ribbonConnected_of_boundary_sameCycle hN hM (configOfList L) h)
      have hl := rcLoopCount_toggle_join hN hM (configOfList L) v hbound
      have hh : ¬IsHandleAttachment hN hM (configOfList L) v := fun h => hconn h.1
      rw [attachmentHandleCount_cons]
      grind

/-- The handle count in the explicit coordinate order, rather than an Euler-defect definition. -/
def ribbonHandleCount (hN : Even N) (hM : Even M) (A : RCConfig N M) : ℕ :=
  attachmentHandleCount hN hM (openEdgeList A)

/-- The genuine RC statistics satisfy Euler counting with the attachment handle count.
Identifying this count with the winding-defined net indicator is a separate obligation. -/
theorem euler_ribbonHandleCount (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    2 * clusterCount hN hM true A + openCount A =
      rcLoopCount hN hM A + N * M / 2 + 2 * ribbonHandleCount hN hM A := by
  simpa [configOfList_openEdgeList, length_openEdgeList, card_faceVertex hN,
    ribbonHandleCount] using euler_attachmentHandleCount hN hM (openEdgeList A) (openEdgeList_nodup A)

/-- Handle counting is independent of the duplicate-free order of the same open edges. -/
theorem attachmentHandleCount_order_independent (hN : Even N) (hM : Even M)
    (L K : List (Fin N × Fin M)) (hL : L.Nodup) (hK : K.Nodup)
    (h : configOfList L = configOfList K) :
    attachmentHandleCount hN hM L = attachmentHandleCount hN hM K := by
  have hl := euler_attachmentHandleCount hN hM L hL
  have hk := euler_attachmentHandleCount hN hM K hK
  have hn : L.length = K.length := by
    rw [← openCount_configOfList_of_nodup L hL, h, openCount_configOfList_of_nodup K hK]
  grind

/-!
# Monotonicity of the attachment handle count

Extend any order of the old open edges by the newly open edges. Handle events
cannot be lost. Order independence transfers this to the coordinate-defined count.
-/

@[simp] theorem mem_openEdgeList_iff (A : RCConfig N M) (v : Fin N × Fin M) :
    v ∈ openEdgeList A ↔ A v = true := by
  simp [openEdgeList, List.mem_filter, mem_diamondEdgeOrder, true_and]

theorem attachmentHandleCount_le_cons (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) (L : List (Fin N × Fin M)) :
    attachmentHandleCount hN hM L ≤ attachmentHandleCount hN hM (v :: L) := Nat.le_add_right ..

theorem attachmentHandleCount_le_append (hN : Even N) (hM : Even M)
    (L K : List (Fin N × Fin M)) :
    attachmentHandleCount hN hM K ≤ attachmentHandleCount hN hM (L ++ K) := by
  induction L with
  | nil => exact le_rfl
  | cons v L ih => exact ih.trans (attachmentHandleCount_le_cons hN hM v (L ++ K))

theorem attachmentHandleCount_eq_ribbonHandleCount (hN : Even N) (hM : Even M)
    (L : List (Fin N × Fin M)) (hL : L.Nodup) :
    attachmentHandleCount hN hM L = ribbonHandleCount hN hM (configOfList L) := by
  apply attachmentHandleCount_order_independent hN hM L _ hL (openEdgeList_nodup _)
  simp

/-- Opening additional indexed edges cannot decrease the number of handles. -/
theorem ribbonHandleCount_mono (hN : Even N) (hM : Even M) (A B : RCConfig N M)
    (hAB : ∀ v, A v = true → B v = true) :
    ribbonHandleCount hN hM A ≤ ribbonHandleCount hN hM B := by
  let E := fun v => B v && !A v
  let L := openEdgeList E
  let K := openEdgeList A
  have hdis : List.Disjoint L K := by
    apply List.disjoint_left.mpr
    intro v hv hk
    have he := (mem_openEdgeList_iff E v).mp hv
    have ha := (mem_openEdgeList_iff A v).mp hk
    grind
  have hcfg : configOfList (L ++ K) = B := by
    funext v
    change decide (v ∈ openEdgeList E ++ openEdgeList A) = B v
    simp [List.mem_append, mem_openEdgeList_iff]
    change decide (B v && Bool.not (A v) = true ∨ A v = true) = B v
    cases ha : A v <;> cases hb : B v <;>
      simp_all only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, or_true, or_false,
        decide_true, decide_false]
  have hm := attachmentHandleCount_le_append hN hM L K
  rw [attachmentHandleCount_eq_ribbonHandleCount hN hM (L ++ K)
    ((openEdgeList_nodup E).append (openEdgeList_nodup A) hdis), hcfg] at hm
  exact hm

/-!
# At most one handle on the cellular torus

The full primal ribbon graph has one handle by the proved Euler count, connectivity,
and white-face boundary count. Monotonicity bounds every open subgraph by it.
The winding-based characterization of that handle remains a separate theorem.
-/

theorem ribbonHandleCount_closed (hN : Even N) (hM : Even M) :
    ribbonHandleCount hN hM (closedRCConfig N M) = 0 := by
  have he := euler_ribbonHandleCount hN hM (closedRCConfig N M)
  rw [clusterCount_closed, rcLoopCount_closed, openCount_closed, card_faceVertex hN] at he
  omega

theorem ribbonHandleCount_open (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M) :
    ribbonHandleCount hN hM (openRCConfig N M) = 1 := by
  grind [clusterCount_open, rcLoopCount_open, openCount_open, euler_ribbonHandleCount, Nat.mul_div_cancel']

/-- The total number of handles of any primal sub-ribbon graph is zero or one. -/
theorem ribbonHandleCount_le_one (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    ribbonHandleCount hN hM A ≤ 1 := by
  by_cases hn : N = 0
  · subst N
    have ha : A = closedRCConfig 0 M := by funext v; exact Fin.elim0 v.1
    simp [ha, ribbonHandleCount_closed]
  · by_cases hm : M = 0
    · subst M
      positivity
    · have hb := ribbonHandleCount_mono hN hM A (openRCConfig N M) (fun _ _ => rfl)
      simp_all [ribbonHandleCount_open hN hM (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm)]

/-!
# Homology of the capped ribbon subgraph

Take conserved indexed flows modulo the actual capped face boundaries. Its dimension
is twice the independently counted attachment handles. This makes the cellular genus
content explicit while keeping the comparison with torus winding classes separate.
-/

/-- Capped face boundaries, with the proved zero divergence recorded in the codomain. -/
def ribbonFaceCycleBoundary (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    (RibbonBoundaryComponent hN hM A → ℚ) →ₗ[ℚ] diamondCycleSpace hN hM A :=
  (ribbonFaceBoundary hN hM A).codRestrict (diamondCycleSpace hN hM A)
    (ribbonFaceBoundary_mem_cycleSpace hN hM A)

/-- The actual cellular boundary subspace inside conserved flows. -/
def ribbonBoundarySpace (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Submodule ℚ (diamondCycleSpace hN hM A) :=
  LinearMap.range (ribbonFaceCycleBoundary hN hM A)

/-- First rational homology after capping each boundary component by a disc. -/
abbrev CappedRibbonHomology (hN : Even N) (hM : Even M) (A : RCConfig N M) :=
  diamondCycleSpace hN hM A ⧸ ribbonBoundarySpace hN hM A

theorem finrank_ribbonBoundarySpace (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    finrank ℚ (ribbonBoundarySpace hN hM A) =
      finrank ℚ (LinearMap.range (ribbonFaceBoundary hN hM A)) := by
  have hm : (ribbonBoundarySpace hN hM A).map (diamondCycleSpace hN hM A).subtype =
      LinearMap.range (ribbonFaceBoundary hN hM A) := by
    rw [ribbonBoundarySpace, ← LinearMap.range_comp]
    rfl
  rw [← Submodule.finrank_map_subtype_eq, hm]

/-- Cellular Euler homology: the first capped Betti number is twice the handle count. -/
theorem finrank_cappedRibbonHomology (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    finrank ℚ (CappedRibbonHomology hN hM A) = 2 * ribbonHandleCount hN hM A := by
  have hq := (ribbonBoundarySpace hN hM A).finrank_quotient_add_finrank
  have hb := finrank_range_ribbonFaceBoundary hN hM A
  have hc := finrank_diamondCycleSpace hN hM A
  have he := euler_ribbonHandleCount hN hM A
  rw [finrank_ribbonBoundarySpace] at hq
  grind

theorem finrank_cappedRibbonHomology_open (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) :
    finrank ℚ (CappedRibbonHomology hN hM (openRCConfig N M)) = 2 := by
  rw [finrank_cappedRibbonHomology, ribbonHandleCount_open hN hM hNp hMp]

end PottsDiscontinuity.Torus
