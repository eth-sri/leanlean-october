module

public import PottsDiscontinuity.Torus.DiamondCycleRank

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Torus

open Equiv Equiv.Perm Module SixVertex
open scoped Classical

section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-!
# Counting all permutation cycles, including fixed points

The cyclic-orbit quotient is the disjoint union of fixed points and nontrivial
cycle factors. In particular its cardinality controls the sign of a permutation.
-/

/-- All cyclic orbits of a permutation, including the singleton orbits. -/
abbrev PermutationCycle (p : Perm α) := Quotient (SameCycle.setoid p)

/-- The actual number of cyclic orbits. -/
def permutationCycleCount (p : Perm α) : ℕ := Nat.card (PermutationCycle p)

/-- A point records either its singleton orbit or its nontrivial cycle factor. -/
def permutationCycleTag (p : Perm α) (x : α) :
    Function.fixedPoints p ⊕ {c // c ∈ p.cycleFactorsFinset} :=
  if hx : p x = x then Sum.inl ⟨x, hx⟩
  else Sum.inr ⟨p.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)⟩

theorem permutationCycleTag_eq_iff (p : Perm α) (x y : α) :
    permutationCycleTag p x = permutationCycleTag p y ↔ p.SameCycle x y := by
  by_cases hx : p x = x
  · have hs : p.SameCycle x y ↔ x = y :=
      ⟨fun h => h.eq_of_left hx, fun h => h.sameCycle p⟩
    by_cases hy : p y = y
    · simpa [permutationCycleTag, hx, hy, dite_true, Sum.inl.injEq, Subtype.ext_iff] using hs.symm
    · simp [permutationCycleTag, hx, hy, dite_true, dite_false, Sum.inl_ne_inr,
        false_iff, hs]
      grind
  · by_cases hy : p y = y
    · have hs : ¬p.SameCycle x y := by
        intro h
        exact hx (h.apply_eq_self_iff.mpr hy)
      simp [permutationCycleTag, hx, hy, dite_true, dite_false, Sum.inr_ne_inl, hs]
    · simpa [permutationCycleTag, hx, hy, dite_false, Sum.inr.injEq] using (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hx) (mem_support.mpr hy)).symm

theorem permutationCycleTag_surjective (p : Perm α) :
    Function.Surjective (permutationCycleTag p) := by
  intro z
  rcases z with x | ⟨c, hc⟩
  · have hx : p x.val = x.val := x.property
    exact ⟨x.val, by simp [permutationCycleTag, hx, dite_true]⟩
  · obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    refine ⟨x, ?_⟩
    simp [permutationCycleTag,
      mem_support.mp (mem_cycleFactorsFinset_support_le hc hx), dite_false, Sum.inr.injEq, Subtype.mk.injEq]
    exact (cycle_is_cycleOf hx hc).symm

/-- The inverse is unique at the level of cyclic orbits; no cycle representative is selected. -/
def permutationCycleEquiv (p : Perm α) :
    PermutationCycle p ≃ Function.fixedPoints p ⊕ {c // c ∈ p.cycleFactorsFinset} :=
  Equiv.ofBijective
    (Quotient.lift (permutationCycleTag p)
      (fun x y => (permutationCycleTag_eq_iff p x y).mpr)) (by
    constructor
    · intro x y h
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound ((permutationCycleTag_eq_iff p _ _).mp h)
    · intro z
      obtain ⟨x, hx⟩ := permutationCycleTag_surjective p z
      exact ⟨Quotient.mk _ x, hx⟩)

theorem permutationCycleCount_eq (p : Perm α) :
    permutationCycleCount p = Fintype.card (Function.fixedPoints p) +
      p.cycleFactorsFinset.card := by
  rw [permutationCycleCount, Nat.card_congr (permutationCycleEquiv p), Nat.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Sign parity for the complete cycle count, with singleton cycles included. -/
theorem sign_eq_pow_permutationCycleCount (p : Perm α) :
    p.sign = (-1) ^ (Fintype.card α + permutationCycleCount p) := by
  have hc : p.cycleType.card = p.cycleFactorsFinset.card := by
    simp [cycleType_def]
  have hf := card_fixedPoints p
  have hn := sum_cycleType_le p
  rw [permutationCycleCount_eq]
  have he : Fintype.card α +
      (Fintype.card (Function.fixedPoints p) + p.cycleFactorsFinset.card) =
      (p.cycleType.sum + p.cycleType.card) +
        2 * Fintype.card (Function.fixedPoints p) := by omega
  rw [he, pow_add, pow_mul]
  norm_num [neg_one_sq, one_pow, mul_one]
  exact sign_of_cycleType p

end

section

variable {α β : Type*}

/-!
# Transport of cyclic orbits under reversed traversal

A bijection intertwining one path step with the inverse step on another carrier
induces an explicit equivalence of cyclic orbits. No orbit representative is selected.
-/

theorem inverseIntertwining_symm (p : Perm α) (q : Perm β) (e : α ≃ β)
    (he : ∀ x, e (p x) = q.symm (e x)) (y : β) :
    e.symm (q y) = p.symm (e.symm y) := by
  apply e.injective
  grind

variable [Finite α] [Finite β]

/-- Reversed-step transport of the actual cyclic-orbit quotients. -/
def permutationCycleEquivOfInverseIntertwining (p : Perm α) (q : Perm β) (e : α ≃ β)
    (he : ∀ x, e (p x) = q.symm (e x)) : PermutationCycle p ≃ PermutationCycle q where
  toFun := Quotient.lift (fun x => Quotient.mk _ (e x)) (fun _ _ =>
    sameCycle_invariant p (fun x => Quotient.mk _ (e x)) (fun x => by
      rw [he]
      exact Quotient.sound SameCycle.rfl.symm_apply_left))
  invFun := Quotient.lift (fun y => Quotient.mk _ (e.symm y)) (fun _ _ =>
    sameCycle_invariant q (fun y => Quotient.mk _ (e.symm y)) (fun y => by
      rw [inverseIntertwining_symm p q e he]
      exact Quotient.sound SameCycle.rfl.symm_apply_left))
  left_inv x := by
    refine Quotient.inductionOn x ?_
    intro a
    change Quotient.mk _ (e.symm (e a)) = _
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    refine Quotient.inductionOn y ?_
    intro b
    change Quotient.mk _ (e (e.symm b)) = _
    rw [Equiv.apply_symm_apply]

end

section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-!
# Cycle counts as dimensions of invariant functions

Functions invariant under a permutation are exactly functions on its cyclic orbits.
For a transposition surgery, the subspace whose two marked values agree is the same
before and after surgery. Its codimension is at most one on either side.
-/

/-- Rational functions invariant on the cycles of a permutation. -/
def cycleFunctions (p : Perm α) : Submodule ℚ (α → ℚ) where
  carrier := {f | ∀ x, f (p x) = f x}
  zero_mem' := by intro x; rfl
  add_mem' := by intro f g hf hg x; change f (p x) + g (p x) = _; rw [hf, hg]; rfl
  smul_mem' := by intro c f hf x; change c • f (p x) = _; rw [hf]; rfl

/-- An invariant function is precisely a function on the actual orbit quotient. -/
def cycleFunctionEquiv (p : Perm α) :
    (PermutationCycle p → ℚ) ≃ₗ[ℚ] cycleFunctions p where
  toFun f := ⟨fun x => f (Quotient.mk _ x), by
    intro x
    exact congrArg f (Quotient.sound ((SameCycle.refl p x).apply_left))⟩
  invFun f := Quotient.lift f.val (fun _ _ => sameCycle_invariant p f.val f.property)
  left_inv f := by
    funext q
    exact Quotient.inductionOn q (fun _ => rfl)
  right_inv f := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

omit [DecidableEq α] in
theorem finrank_cycleFunctions (p : Perm α) :
    finrank ℚ (cycleFunctions p) = permutationCycleCount p := by
  rw [← (cycleFunctionEquiv p).finrank_eq, Module.finrank_pi]; exact Nat.card_eq_fintype_card.symm

/-- The difference of the two marked values on invariant functions. -/
def cycleDifference (p : Perm α) (a b : α) : cycleFunctions p →ₗ[ℚ] ℚ :=
  ((LinearMap.proj a : (α → ℚ) →ₗ[ℚ] ℚ) - LinearMap.proj b).comp (cycleFunctions p).subtype

omit [Fintype α] in
theorem function_swap_eq_of_eq (f : α → ℚ) {a b : α} (hab : f a = f b) (x : α) :
    f (swap a b x) = f x := by
  grind

omit [Fintype α] in
theorem cycleFunctions_swap_mul_iff (p : Perm α) (a b : α) (f : α → ℚ)
    (hab : f a = f b) : f ∈ cycleFunctions (swap a b * p) ↔ f ∈ cycleFunctions p := by
  change (∀ x, f (swap a b (p x)) = f x) ↔ ∀ x, f (p x) = f x
  simp [function_swap_eq_of_eq f hab]

/-- The common equal-value invariant space on the two sides of a transposition surgery. -/
def cycleDifferenceKernelEquiv (p : Perm α) (a b : α) :
    LinearMap.ker (cycleDifference p a b) ≃ₗ[ℚ]
      LinearMap.ker (cycleDifference (swap a b * p) a b) where
  toFun f := ⟨⟨f.val.val, (cycleFunctions_swap_mul_iff p a b f.val.val
    (sub_eq_zero.mp f.property)).mpr f.val.property⟩, f.property⟩
  invFun f := ⟨⟨f.val.val, (cycleFunctions_swap_mul_iff p a b f.val.val
    (sub_eq_zero.mp f.property)).mp f.val.property⟩, f.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Subtype.ext rfl)

omit [Fintype α] [DecidableEq α] in
theorem finrank_cycleDifference_range_le (p : Perm α) (a b : α) :
    finrank ℚ (LinearMap.range (cycleDifference p a b)) ≤ 1 := by
  simpa using Submodule.finrank_le (LinearMap.range (cycleDifference p a b))

/-- A transposition can change the number of cyclic orbits by at most one. -/
theorem permutationCycleCount_swap_bounds (p : Perm α) (a b : α) :
    permutationCycleCount (swap a b * p) ≤ permutationCycleCount p + 1 ∧
      permutationCycleCount p ≤ permutationCycleCount (swap a b * p) + 1 := by
  have hp := LinearMap.finrank_range_add_finrank_ker (cycleDifference p a b)
  have hq := LinearMap.finrank_range_add_finrank_ker (cycleDifference (swap a b * p) a b)
  have he := (cycleDifferenceKernelEquiv p a b).finrank_eq
  have hpr := finrank_cycleDifference_range_le p a b
  have hqr := finrank_cycleDifference_range_le (swap a b * p) a b
  rw [finrank_cycleFunctions] at hp hq
  omega

/-!
# Exact split-and-join counts

A transposition splits one cyclic orbit if its ends lie on that orbit, and joins
two orbits otherwise. The proof uses invariant-function dimensions and sign parity.
-/

theorem permutationCycleCount_swap_ne (p : Perm α) {a b : α} (hab : a ≠ b) :
    permutationCycleCount (swap a b * p) ≠ permutationCycleCount p := by
  intro hc
  have he : (swap a b * p).sign = p.sign := by
    rw [sign_eq_pow_permutationCycleCount, hc, ← sign_eq_pow_permutationCycleCount]
  simp_all

omit [DecidableEq α] in
theorem cycleDifference_eq_zero_of_sameCycle (p : Perm α) {a b : α}
    (h : p.SameCycle a b) : cycleDifference p a b = 0 := by
  apply LinearMap.ext
  intro f
  exact sub_eq_zero.mpr (sameCycle_invariant p f.val f.property h)

theorem cycleDifference_ne_zero_of_not_sameCycle (p : Perm α) {a b : α}
    (h : ¬p.SameCycle a b) : cycleDifference p a b ≠ 0 := by
  intro hz
  have he := LinearMap.congr_fun hz ⟨fun x => if p.SameCycle a x then 1 else 0, by
    intro x
    simp⟩
  change (if p.SameCycle a a then (1 : ℚ) else 0) -
    (if p.SameCycle a b then 1 else 0) = 0 at he
  simp [SameCycle.rfl, h, ite_true, ite_false, sub_zero, one_ne_zero] at he

/-- Two distinct marked ends on one boundary cycle split that cycle into two. -/
theorem permutationCycleCount_swap_split (p : Perm α) {a b : α}
    (hab : a ≠ b) (h : p.SameCycle a b) :
    permutationCycleCount (swap a b * p) = permutationCycleCount p + 1 := by
  have hp : finrank ℚ (LinearMap.ker (cycleDifference p a b)) = permutationCycleCount p := by
    rw [cycleDifference_eq_zero_of_sameCycle p h, LinearMap.ker_zero, finrank_top, finrank_cycleFunctions]
  have hq := LinearMap.finrank_range_add_finrank_ker (cycleDifference (swap a b * p) a b)
  have he := (cycleDifferenceKernelEquiv p a b).finrank_eq
  have hb := permutationCycleCount_swap_bounds p a b
  have hn := permutationCycleCount_swap_ne p hab
  rw [finrank_cycleFunctions] at hq
  omega

/-- Marked ends on different boundary cycles join those cycles into one. -/
theorem permutationCycleCount_swap_join (p : Perm α) {a b : α}
    (h : ¬p.SameCycle a b) :
    permutationCycleCount (swap a b * p) + 1 = permutationCycleCount p := by
  have hp := Module.Dual.finrank_ker_add_one_of_ne_zero (cycleDifference_ne_zero_of_not_sameCycle p h)
  have hq := LinearMap.finrank_range_add_finrank_ker (cycleDifference (swap a b * p) a b)
  have he := (cycleDifferenceKernelEquiv p a b).finrank_eq
  have hn := permutationCycleCount_swap_ne p (fun he => h (he.sameCycle p))
  have hr := finrank_cycleDifference_range_le (swap a b * p) a b
  rw [finrank_cycleFunctions] at hp hq
  omega

end

section

variable {N M : ℕ}

/-!
# The actual primal/dual loop correspondence

Reverse a medial dart and translate it horizontally. This preserves the canonical
directed carrier and intertwines primal boundary traversal with inverse translated
dual traversal. It identifies the individual boundary loops, not just their count.
-/

/-- Horizontal translation of medial incident-edge slots. -/
def shiftDart (d : Dart N M) : Dart N M := ((nxt d.1.1, d.1.2), d.2)

def unshiftDart (d : Dart N M) : Dart N M := ((prv d.1.1, d.1.2), d.2)

def dartShiftPerm (N M : ℕ) : Equiv.Perm (Dart N M) where
  toFun := shiftDart
  invFun := unshiftDart
  left_inv d := by simp only [shiftDart, unshiftDart, nxt, prv, Equiv.symm_apply_apply]
  right_inv d := by simp only [shiftDart, unshiftDart, nxt, prv, Equiv.apply_symm_apply]

theorem shiftDart_edgeReverse (d : Dart N M) :
    shiftDart (edgeReverse d) = edgeReverse (shiftDart d) := by
  rcases d with ⟨⟨i, j⟩, p⟩
  cases p <;> simp only [shiftDart, edgeReverse, nxt, prv, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]

theorem dartOut_shiftDart (hN : Even N) (hM : Even M) (d : Dart N M) :
    dartOut (checkerArrows N M) (shiftDart d) = !dartOut (checkerArrows N M) d := by
  rcases d with ⟨⟨i, j⟩, p⟩
  change dartOut (checkerArrows N M) ((nxt i, j), p) =
    _
  cases p <;> simp only [dartOut_checker_at hN hM, checker_nxt_x hN, Bool.not_not]

theorem rcSmoothing_translatedDual_shift (hN : Even N) (A : RCConfig N M) (v : Fin N × Fin M) :
    rcSmoothing (translatedDualConfig A) (nxt v.1, v.2) = rcSmoothing A v := by
  unfold rcSmoothing translatedDualConfig
  rw [checker_nxt_x hN, shiftRCConfig_nxt]
  change Bool.xor (!checker v) (!A v) = _
  simp

theorem shiftDart_strandReverse_dual (hN : Even N) (A : RCConfig N M) (d : Dart N M) :
    shiftDart (strandReverse (rcSmoothing A) d) =
      strandReverse (rcSmoothing (translatedDualConfig A)) (shiftDart d) := by
  rcases d with ⟨v, p⟩
  change ((nxt v.1, v.2), pairedPort (rcSmoothing A v) p) =
    ((nxt v.1, v.2), pairedPort (rcSmoothing (translatedDualConfig A) (nxt v.1, v.2)) p)
  rw [rcSmoothing_translatedDual_shift hN]

/-- Reversal followed by horizontal translation of all medial darts. -/
def dualDartTransport (N M : ℕ) : Equiv.Perm (Dart N M) :=
  (edgePerm N M).trans (dartShiftPerm N M)

theorem dartOut_dualDartTransport (hN : Even N) (hM : Even M) (d : Dart N M) :
    dartOut (checkerArrows N M) (dualDartTransport N M d) = dartOut (checkerArrows N M) d := by
  change dartOut (checkerArrows N M) (shiftDart (edgeReverse d)) = _
  rw [dartOut_shiftDart hN hM, dartOut_edgeReverse, Bool.not_not]

/-- The primal/dual dart correspondence on the actual canonical outgoing edges. -/
def dualDirectedEquiv (hN : Even N) (hM : Even M) :
    Equiv.Perm (DirectedDart (checkerArrows N M)) :=
  (dualDartTransport N M).subtypeEquiv (fun d => by rw [dartOut_dualDartTransport hN hM])

theorem dualDartTransport_step (hN : Even N) (A : RCConfig N M) (d : Dart N M) :
    dualDartTransport N M (stepPerm (rcSmoothing A) d) =
      (stepPerm (rcSmoothing (translatedDualConfig A))).symm (dualDartTransport N M d) := by
  change shiftDart (edgeReverse (stepPerm (rcSmoothing A) d)) =
    (stepPerm (rcSmoothing (translatedDualConfig A))).symm (shiftDart (edgeReverse d))
  simp [edgeReverse_step, stepPerm_symm_apply, shiftDart_edgeReverse, shiftDart_strandReverse_dual hN]

theorem dualDirectedEquiv_boundary (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (d : DirectedDart (checkerArrows N M)) :
    dualDirectedEquiv hN hM (ribbonBoundary hN hM A d) =
      (ribbonBoundary hN hM (translatedDualConfig A)).symm (dualDirectedEquiv hN hM d) := by
  rw [ribbonBoundary_eq_directedStep, ribbonBoundary_eq_directedStep]
  apply Subtype.ext
  exact dualDartTransport_step hN A d.val

/-- Individual primal boundary loops are the reversed translated dual boundary loops. -/
def dualBoundaryLoopEquiv (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    RibbonBoundaryComponent hN hM A ≃ RibbonBoundaryComponent hN hM (translatedDualConfig A) :=
  permutationCycleEquivOfInverseIntertwining _ _ (dualDirectedEquiv hN hM)
    (dualDirectedEquiv_boundary hN hM A)

theorem rcLoopCount_translatedDual (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    rcLoopCount hN hM A = rcLoopCount hN hM (translatedDualConfig A) := by
  calc
    _ = Nat.card (RibbonBoundaryComponent hN hM A) := (card_ribbonBoundaryComponent hN hM A).symm
    _ = Nat.card (RibbonBoundaryComponent hN hM (translatedDualConfig A)) :=
      Nat.card_congr (dualBoundaryLoopEquiv hN hM A)
    _ = _ := card_ribbonBoundaryComponent hN hM _

/-!
# Boundary counts under ribbon surgery

The general permutation cut-and-join theorem applies to the actual RC loops.
Every boundary lies within a single ribbon component, so joining two components
necessarily joins two distinct boundary cycles.
-/

theorem ribbonEnds_ne (hN : Even N) (hM : Even M) (v : Fin N × Fin M) :
    ribbonEndEquiv hN hM (v, false) ≠ ribbonEndEquiv hN hM (v, true) := by
  simp

theorem permutationCycleCount_ribbonBoundary (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    permutationCycleCount (ribbonBoundary hN hM A) = rcLoopCount hN hM A :=
  card_ribbonBoundaryComponent hN hM A

theorem ribbonConnected_boundary_step (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (d : DirectedDart (checkerArrows N M)) :
    RibbonConnected hN hM A d (ribbonBoundary hN hM A d) := Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ (Or.inl Equiv.Perm.SameCycle.rfl.apply_right))
    (Relation.EqvGen.rel _ _ (Or.inr rfl))

/-- Each boundary cycle is contained in a connected component of the open ribbon subgraph. -/
theorem ribbonConnected_of_boundary_sameCycle (hN : Even N) (hM : Even M)
    (A : RCConfig N M) {d e : DirectedDart (checkerArrows N M)}
    (h : (ribbonBoundary hN hM A).SameCycle d e) : RibbonConnected hN hM A d e := by
  have he : (Quotient.mk _ d : RibbonComponent hN hM A) = Quotient.mk _ e :=
    sameCycle_invariant (ribbonBoundary hN hM A) (Quotient.mk _)
      (fun x => Quotient.sound
        (Relation.EqvGen.symm _ _ (ribbonConnected_boundary_step hN hM A x))) h
  exact Quotient.exact he

theorem rcLoopCount_toggle_split (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M)
    (h : (ribbonBoundary hN hM A).SameCycle
      (ribbonEndEquiv hN hM (v, false)) (ribbonEndEquiv hN hM (v, true))) :
    rcLoopCount hN hM (toggleEdge A v) = rcLoopCount hN hM A + 1 := by
  rw [← permutationCycleCount_ribbonBoundary, ribbonBoundary_toggle]
  exact (permutationCycleCount_swap_split _ (ribbonEnds_ne hN hM v) h).trans
    (congrArg (· + 1) (permutationCycleCount_ribbonBoundary hN hM A))

theorem rcLoopCount_toggle_join (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M)
    (h : ¬(ribbonBoundary hN hM A).SameCycle
      (ribbonEndEquiv hN hM (v, false)) (ribbonEndEquiv hN hM (v, true))) :
    rcLoopCount hN hM (toggleEdge A v) + 1 = rcLoopCount hN hM A := by
  rw [← permutationCycleCount_ribbonBoundary, ribbonBoundary_toggle]
  exact (permutationCycleCount_swap_join _ h).trans
    (permutationCycleCount_ribbonBoundary hN hM A)

/-!
# The empty ribbon subgraph

Every primal vertex is an isolated disc, with one boundary component. These
identifications provide the base case for the cellular attachment argument.
-/

/-- The configuration with every indexed primal edge closed. -/
def closedRCConfig (N M : ℕ) : RCConfig N M := fun _ => false

theorem diamondOpenGraph_closed (hN : Even N) (hM : Even M) (c : Bool) :
    diamondOpenGraph hN hM c (closedRCConfig N M) = ⊥ := by
  ext u v
  simp [diamondOpenGraph, SimpleGraph.fromEdgeSet_adj, closedRCConfig,
    Bool.false_eq_true, false_and, exists_false, Set.mem_ofPred_eq, SimpleGraph.bot_adj]

/-- The components of the empty indexed graph are its actual vertices. -/
def closedClusterEquiv (hN : Even N) (hM : Even M) (c : Bool) :
    (diamondOpenGraph hN hM c (closedRCConfig N M)).ConnectedComponent ≃
      FaceVertex N M c where
  toFun := Quot.lift id (fun u v h => by
    rw [diamondOpenGraph_closed, SimpleGraph.reachable_bot] at h
    exact h)
  invFun := (diamondOpenGraph hN hM c (closedRCConfig N M)).connectedComponentMk
  left_inv x := Quot.inductionOn x (fun _ => rfl)
  right_inv _ := rfl

theorem clusterCount_closed (hN : Even N) (hM : Even M) (c : Bool) :
    clusterCount hN hM c (closedRCConfig N M) = Fintype.card (FaceVertex N M c) := by
  rw [clusterCount, Nat.card_congr (closedClusterEquiv hN hM c), Nat.card_eq_fintype_card]

theorem ribbonBoundary_closed (hN : Even N) (hM : Even M) :
    ribbonBoundary hN hM (closedRCConfig N M) = faceRotation hN hM := by
  have he : ribbonEdgePairing hN hM (closedRCConfig N M) = 1 := by
    apply Equiv.ext
    intro d
    exact (ribbonEdgePairing_eq_self_iff hN hM _ d).mpr rfl
  rw [ribbonBoundary, he]
  rfl

/-- Empty-subgraph boundary cycles correspond individually to primal vertex discs. -/
def faceRotationCycleEquiv (hN : Even N) (hM : Even M) :
    PermutationCycle (faceRotation hN hM) ≃ FaceVertex N M true where
  toFun := Quotient.lift (ribbonFace hN hM) (fun d e h =>
    Subtype.ext ((sameCycle_faceRotation hN hM d e).mp h))
  invFun v := Quotient.mk _ (ribbonVertexDart hN hM v)
  left_inv x := by
    refine Quotient.inductionOn x ?_
    intro d
    apply Quotient.sound
    apply (sameCycle_faceRotation hN hM _ _).mpr
    exact congrArg Subtype.val (ribbonFace_vertexDart hN hM (ribbonFace hN hM d))
  right_inv v := ribbonFace_vertexDart hN hM v

theorem rcLoopCount_closed (hN : Even N) (hM : Even M) :
    rcLoopCount hN hM (closedRCConfig N M) = Fintype.card (FaceVertex N M true) := by
  rw [← permutationCycleCount_ribbonBoundary, ribbonBoundary_closed,
    permutationCycleCount, Nat.card_congr (faceRotationCycleEquiv hN hM),
    Nat.card_eq_fintype_card]

@[simp] theorem openCount_closed : openCount (closedRCConfig N M) = 0 := by
  simp [openCount, closedRCConfig, Bool.false_eq_true, Finset.filter_false,
    Finset.card_empty]

/-!
# Invariant functions on ribbon components

Functions invariant under both vertex rotation and open-edge pairing are exactly
functions on the components of the actual ribbon subgraph.
-/

/-- Rational functions on corners, invariant under both generating permutations. -/
def ribbonFunctions (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Submodule ℚ (DirectedDart (checkerArrows N M) → ℚ) :=
  cycleFunctions (faceRotation hN hM) ⊓ cycleFunctions (ribbonEdgePairing hN hM A)

theorem ribbonFunctions_invariant (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : ribbonFunctions hN hM A) {d e : DirectedDart (checkerArrows N M)}
    (h : RibbonConnected hN hM A d e) : f.val d = f.val e := by
  induction h with
  | rel d e h =>
    rcases h with h | rfl
    · exact sameCycle_invariant _ f.val f.property.1 h
    · exact (f.property.2 d).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Invariant corner functions descend to components and pull back uniquely. -/
def ribbonFunctionEquiv (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    (RibbonComponent hN hM A → ℚ) ≃ₗ[ℚ] ribbonFunctions hN hM A where
  toFun f := ⟨fun d => f (Quotient.mk _ d), by
    constructor
    · intro d
      exact congrArg f (Quotient.sound (Relation.EqvGen.rel _ _
        (Or.inl (Equiv.Perm.SameCycle.rfl.apply_left))))
    · intro d
      exact congrArg f (Quotient.sound (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (Or.inr rfl))))⟩
  invFun f := Quotient.lift f.val (fun _ _ => ribbonFunctions_invariant hN hM A f)
  left_inv f := by
    funext q
    exact Quotient.inductionOn q (fun _ => rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The invariant-function dimension is the actual primal cluster count. -/
theorem finrank_ribbonFunctions (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    finrank ℚ (ribbonFunctions hN hM A) = clusterCount hN hM true A := by
  rw [← (ribbonFunctionEquiv hN hM A).finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card, card_ribbonComponent]

/-- Evaluation difference of the two ends of an indexed ribbon on component functions. -/
def ribbonDifference (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (v : Fin N × Fin M) : ribbonFunctions hN hM A →ₗ[ℚ] ℚ :=
  ((LinearMap.proj (ribbonEndEquiv hN hM (v, false)) :
      (DirectedDart (checkerArrows N M) → ℚ) →ₗ[ℚ] ℚ) -
    LinearMap.proj (ribbonEndEquiv hN hM (v, true))).comp
      (ribbonFunctions hN hM A).subtype

theorem ribbonDifference_eq_zero_of_connected (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M)
    (h : RibbonConnected hN hM A (ribbonEndEquiv hN hM (v, false))
      (ribbonEndEquiv hN hM (v, true))) : ribbonDifference hN hM A v = 0 := by
  apply LinearMap.ext
  intro f
  exact sub_eq_zero.mpr (ribbonFunctions_invariant hN hM A f h)

theorem ribbonDifference_ne_zero_of_not_connected (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M)
    (h : ¬RibbonConnected hN hM A (ribbonEndEquiv hN hM (v, false))
      (ribbonEndEquiv hN hM (v, true))) : ribbonDifference hN hM A v ≠ 0 := by
  let q : RibbonComponent hN hM A := Quotient.mk _ (ribbonEndEquiv hN hM (v, false))
  intro hz
  have he := LinearMap.congr_fun hz (ribbonFunctionEquiv hN hM A (fun z => if q = z then 1 else 0))
  change (if q = q then (1 : ℚ) else 0) -
    (if q = Quotient.mk _ (ribbonEndEquiv hN hM (v, true)) then 1 else 0) = 0 at he
  have hq : q ≠ Quotient.mk _ (ribbonEndEquiv hN hM (v, true)) :=
    fun he => h (Quotient.exact he)
  simp_all

/-!
# Boundaries of the capped ribbon faces

The coefficient on an indexed ribbon is the difference of the values assigned to
the boundary cycles on its two sides. The kernel consists exactly of one value per
ribbon component, so the image has dimension ell minus k.
-/

/-- The actual ribbon boundary component containing a corner. -/
def ribbonBoundaryOf (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (d : DirectedDart (checkerArrows N M)) : RibbonBoundaryComponent hN hM A :=
  Quotient.mk _ d

@[simp] theorem ribbonBoundaryOf_step (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (d : DirectedDart (checkerArrows N M)) :
    ribbonBoundaryOf hN hM A (ribbonBoundary hN hM A d) = ribbonBoundaryOf hN hM A d := Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left

/-- Signed boundary chains of the capped ribbon faces, on the indexed open edges. -/
def ribbonFaceBoundary (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    (RibbonBoundaryComponent hN hM A → ℚ) →ₗ[ℚ] (OpenDiamondEdge A → ℚ) where
  toFun f e := f (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val, true))) -
    f (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val, false)))
  map_add' f g := by ext e; simp [Pi.add_apply]; ring
  map_smul' c f := by ext e; simp [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem ribbonFaceBoundary_kernel_pairing (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : LinearMap.ker (ribbonFaceBoundary hN hM A))
    (d : DirectedDart (checkerArrows N M)) :
    f.val (ribbonBoundaryOf hN hM A (ribbonEdgePairing hN hM A d)) =
      f.val (ribbonBoundaryOf hN hM A d) := by
  obtain ⟨⟨v, b⟩, rfl⟩ := (ribbonEndEquiv hN hM).surjective d
  rw [ribbonEdgePairing_end]
  cases ha : A v
  · simp
  · have he := congrFun f.property ⟨v, ha⟩
    change f.val (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (v, true))) -
      f.val (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (v, false))) = 0 at he
    cases b
    · exact sub_eq_zero.mp he
    · grind

/-- Zero face boundaries are precisely functions on the connected ribbon components. -/
def ribbonFaceBoundaryKernelEquiv (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    LinearMap.ker (ribbonFaceBoundary hN hM A) ≃ₗ[ℚ] ribbonFunctions hN hM A where
  toFun f := ⟨fun d => f.val (ribbonBoundaryOf hN hM A d), by
    constructor
    · intro d
      calc
        _ =
            f.val (ribbonBoundaryOf hN hM A
              (ribbonEdgePairing hN hM A (faceRotation hN hM d))) :=
          (ribbonFaceBoundary_kernel_pairing hN hM A f _).symm
        _ = _ :=
          congrArg f.val (ribbonBoundaryOf_step hN hM A d)
    · exact ribbonFaceBoundary_kernel_pairing hN hM A f⟩
  invFun f := ⟨Quotient.lift f.val (fun _ _ h => ribbonFunctions_invariant hN hM A f
    (ribbonConnected_of_boundary_sameCycle hN hM A h)), by
    funext e
    have he := f.property.2 (ribbonEndEquiv hN hM (e.val, false))
    rw [ribbonEdgePairing_end, e.property] at he
    exact sub_eq_zero.mpr he⟩
  left_inv f := by
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn q (fun _ => rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem finrank_ker_ribbonFaceBoundary (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    finrank ℚ (LinearMap.ker (ribbonFaceBoundary hN hM A)) = clusterCount hN hM true A := by
  rw [(ribbonFaceBoundaryKernelEquiv hN hM A).finrank_eq, finrank_ribbonFunctions]

/-- The capped boundary image has dimension ell minus k, expressed without subtraction. -/
theorem finrank_range_ribbonFaceBoundary (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    finrank ℚ (LinearMap.range (ribbonFaceBoundary hN hM A)) + clusterCount hN hM true A =
      rcLoopCount hN hM A := by
  have he := LinearMap.finrank_range_add_finrank_ker (ribbonFaceBoundary hN hM A)
  rw [finrank_ker_ribbonFaceBoundary, Module.finrank_pi,
    ← Nat.card_eq_fintype_card, card_ribbonBoundaryComponent] at he
  exact he

/-!
# Component counts under attachment of a closed edge

An attached ribbon imposes equality of the values at its two ends on component
functions. Rank-nullity then gives the exact cluster-count change.
-/

theorem ribbonFunctions_toggle_iff (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) (hv : A v = false)
    (f : DirectedDart (checkerArrows N M) → ℚ) :
    f ∈ ribbonFunctions hN hM (toggleEdge A v) ↔
      f ∈ ribbonFunctions hN hM A ∧
        f (ribbonEndEquiv hN hM (v, false)) = f (ribbonEndEquiv hN hM (v, true)) := by
  let a := ribbonEndEquiv hN hM (v, false)
  let b := ribbonEndEquiv hN hM (v, true)
  have hpa : ribbonEdgePairing hN hM A a = a := by
    rw [ribbonEdgePairing_end, hv]
    rfl
  have hs : ribbonEdgePairing hN hM (toggleEdge A v) =
      Equiv.swap a b * ribbonEdgePairing hN hM A := ribbonEdgePairing_toggle hN hM A v
  constructor
  · intro hf
    have hfq : f ∈ cycleFunctions (Equiv.swap a b * ribbonEdgePairing hN hM A) := by
      rw [← hs]
      exact hf.2
    have hab : f a = f b := by
      have he := hfq a
      simp_all
    exact ⟨⟨hf.1, (cycleFunctions_swap_mul_iff _ a b f hab).mp hfq⟩, hab⟩
  · rintro ⟨hf, hab⟩
    refine ⟨hf.1, ?_⟩
    rw [hs]
    exact (cycleFunctions_swap_mul_iff _ a b f hab).mpr hf.2

/-- Component functions after attachment are the kernel of the old end-value difference. -/
def ribbonAttachmentKernelEquiv (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) (hv : A v = false) :
    ribbonFunctions hN hM (toggleEdge A v) ≃ₗ[ℚ]
      LinearMap.ker (ribbonDifference hN hM A v) where
  toFun f := ⟨⟨f.val, ((ribbonFunctions_toggle_iff hN hM A v hv f.val).mp f.property).1⟩,
    sub_eq_zero.mpr ((ribbonFunctions_toggle_iff hN hM A v hv f.val).mp f.property).2⟩
  invFun f := ⟨f.val.val, (ribbonFunctions_toggle_iff hN hM A v hv f.val.val).mpr
    ⟨f.val.property, sub_eq_zero.mp f.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Subtype.ext rfl)

theorem clusterCount_toggle_of_connected (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) (hv : A v = false)
    (h : RibbonConnected hN hM A (ribbonEndEquiv hN hM (v, false))
      (ribbonEndEquiv hN hM (v, true))) :
    clusterCount hN hM true (toggleEdge A v) = clusterCount hN hM true A := by
  rw [← finrank_ribbonFunctions, (ribbonAttachmentKernelEquiv hN hM A v hv).finrank_eq,
    ribbonDifference_eq_zero_of_connected hN hM A v h, LinearMap.ker_zero,
    finrank_top, finrank_ribbonFunctions]

theorem clusterCount_toggle_of_not_connected (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) (hv : A v = false)
    (h : ¬RibbonConnected hN hM A (ribbonEndEquiv hN hM (v, false))
      (ribbonEndEquiv hN hM (v, true))) :
    clusterCount hN hM true (toggleEdge A v) + 1 = clusterCount hN hM true A := by
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero
    (ribbonDifference_ne_zero_of_not_connected hN hM A v h)
  rw [← (ribbonAttachmentKernelEquiv hN hM A v hv).finrank_eq,
    finrank_ribbonFunctions, finrank_ribbonFunctions] at hd
  exact hd

theorem clusterCount_toggle_of_reachable (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) (hv : A v = false)
    (h : (diamondOpenGraph hN hM true A).Reachable
      (faceEndpoint hN hM true v false) (faceEndpoint hN hM true v true)) :
    clusterCount hN hM true (toggleEdge A v) = clusterCount hN hM true A := by
  apply clusterCount_toggle_of_connected hN hM A v hv
  apply (ribbonConnected_iff_reachable hN hM A _ _).mpr
  simpa

theorem clusterCount_toggle_of_not_reachable (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (v : Fin N × Fin M) (hv : A v = false)
    (h : ¬(diamondOpenGraph hN hM true A).Reachable
      (faceEndpoint hN hM true v false) (faceEndpoint hN hM true v true)) :
    clusterCount hN hM true (toggleEdge A v) + 1 = clusterCount hN hM true A := by
  apply clusterCount_toggle_of_not_connected hN hM A v hv
  intro he
  apply h
  simpa using ribbonConnected_reachable hN hM A he

/-!
# Explicit finite orders for indexed edge attachment

Configurations are represented by lists of their open indexed edges. A fixed
coordinate enumeration supplies a canonical list without choosing an arbitrary order.
-/

/-- Open exactly the indexed edges appearing in a list. -/
def configOfList (L : List (Fin N × Fin M)) : RCConfig N M := fun v => decide (v ∈ L)

@[simp] theorem configOfList_nil : configOfList ([]) = closedRCConfig N M := rfl

theorem configOfList_cons (v : Fin N × Fin M) (L : List (Fin N × Fin M))
    (hv : v ∉ L) : configOfList (v :: L) = toggleEdge (configOfList L) v := by
  funext w
  by_cases hw : w = v
  · simp_all [configOfList, List.mem_cons, decide_true, toggleEdge_at, hv, decide_false, Bool.not_false]
  · simp [toggleEdge_away, configOfList, List.mem_cons, hw]

theorem openCount_configOfList (L : List (Fin N × Fin M)) :
    openCount (configOfList L) = L.toFinset.card := by
  unfold openCount
  congr 1
  ext v
  simp [Finset.mem_filter, Finset.mem_univ, configOfList, decide_eq_true_eq,
    true_and, List.mem_toFinset]

theorem openCount_configOfList_of_nodup (L : List (Fin N × Fin M)) (hL : L.Nodup) :
    openCount (configOfList L) = L.length := by
  rw [openCount_configOfList, List.toFinset_card_of_nodup hL]

/-- Coordinate order of every indexed diamond edge. -/
def diamondEdgeOrder (N M : ℕ) : List (Fin N × Fin M) :=
  List.ofFn finProdFinEquiv.symm

theorem diamondEdgeOrder_nodup : (diamondEdgeOrder N M).Nodup := List.nodup_ofFn.mpr finProdFinEquiv.symm.injective

@[simp] theorem mem_diamondEdgeOrder (v : Fin N × Fin M) : v ∈ diamondEdgeOrder N M := 
  List.mem_ofFn.mpr ⟨finProdFinEquiv v, finProdFinEquiv.symm_apply_apply v⟩

/-- The open indexed edges in the specified coordinate order. -/
def openEdgeList (A : RCConfig N M) : List (Fin N × Fin M) :=
  (diamondEdgeOrder N M).filter A

theorem openEdgeList_nodup (A : RCConfig N M) : (openEdgeList A).Nodup :=
  diamondEdgeOrder_nodup.filter A

@[simp] theorem configOfList_openEdgeList (A : RCConfig N M) :
    configOfList (openEdgeList A) = A := by
  funext v
  simp [configOfList, openEdgeList, List.mem_filter, mem_diamondEdgeOrder,
    true_and, Bool.decide_eq_true]

theorem length_openEdgeList (A : RCConfig N M) : (openEdgeList A).length = openCount A := by
  rw [← openCount_configOfList_of_nodup _ (openEdgeList_nodup A), configOfList_openEdgeList]

end

end PottsDiscontinuity.Torus
