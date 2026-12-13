module

public import PottsDiscontinuity.Torus.RibbonHomology

@[expose] public section

namespace PottsDiscontinuity.Torus

open Finset SixVertex Module
open scoped Classical

variable {N M : ℕ}

/-!
# The cyclic-order intersection coefficient

The corner primitive measures the separation between the two sides of an indexed
ribbon. Subtracting its own flow gives the intersection coefficient. A coefficient
annihilating every conserved flow is a vertex potential, and correcting by that
potential reconstructs an actual capped boundary.
-/

/-- The edge coefficient of the cyclic-order intersection form. -/
def ribbonIntersectionCoefficient (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (e : OpenDiamondEdge A) : ℚ :=
  ribbonCornerPrimitive hN hM A f (ribbonEndEquiv hN hM (e.val, true)) -
    ribbonCornerPrimitive hN hM A f (ribbonEndEquiv hN hM (e.val, false)) - f.val e

/-- The cyclic-order intersection pairing on actual conserved indexed flows. -/
def ribbonIntersection (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : diamondCycleSpace hN hM A) : ℚ :=
  ∑ e, ribbonIntersectionCoefficient hN hM A f e * g.val e

/-- Compatible corner primitives along vertices and ribbons descend to boundary cycles. -/
theorem exists_ribbonFaceFunction_of_primitive (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : diamondCycleSpace hN hM A)
    (D : DirectedDart (checkerArrows N M) → ℚ)
    (hR : ∀ d, D ((faceRotation hN hM).symm d) - D d = ribbonHalfFlow hN hM A f.val d)
    (hE : ∀ d, D (ribbonEdgePairing hN hM A d) - D d = ribbonHalfFlow hN hM A f.val d) :
    ∃ F : RibbonBoundaryComponent hN hM A → ℚ, ribbonFaceBoundary hN hM A F = f.val := by
  have hp : ∀ d, D (ribbonBoundary hN hM A d) = D d := by
    intro d
    have hr := hR (faceRotation hN hM d)
    have he := hE (faceRotation hN hM d)
    rw [Equiv.symm_apply_apply] at hr
    change D (ribbonEdgePairing hN hM A (faceRotation hN hM d)) = D d
    linarith
  refine ⟨Quotient.lift D (fun _ _ => sameCycle_invariant _ D hp), ?_⟩
  funext e
  have he := hE (ribbonEndEquiv hN hM (e.val, false))
  rw [ribbonEdgePairing_end, e.property, ribbonHalfFlow_end,
    extendDiamondChain_open] at he
  exact he

/-- A potential intersection coefficient can be removed by shifting each vertex primitive. -/
theorem exists_ribbonFaceFunction_of_intersection_potential (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : diamondCycleSpace hN hM A) (g : FaceVertex N M true → ℚ)
    (hg : diamondCoboundary hN hM A g = ribbonIntersectionCoefficient hN hM A f) :
    ∃ F : RibbonBoundaryComponent hN hM A → ℚ, ribbonFaceBoundary hN hM A F = f.val := by
  let D := fun d => ribbonCornerPrimitive hN hM A f d - g (ribbonFace hN hM d)
  apply exists_ribbonFaceFunction_of_primitive hN hM A f D
  · intro d
    have he := ribbonCornerPrimitive_rotation_sub hN hM A f d
    have hf : ribbonFace hN hM ((faceRotation hN hM).symm d) = ribbonFace hN hM d :=
      Subtype.ext ((sameCycle_faceRotation hN hM _ _).mp
        (Equiv.Perm.SameCycle.rfl.symm_apply_left))
    dsimp [D]
    simp_all
  · intro d
    obtain ⟨⟨v, b⟩, rfl⟩ := (ribbonEndEquiv hN hM).surjective d
    rw [ribbonEdgePairing_end, ribbonHalfFlow_end]
    cases ha : A v
    · simp_all
    · have he := congrFun hg ⟨v, ha⟩
      change g (faceEndpoint hN hM true v true) - g (faceEndpoint hN hM true v false) =
        ribbonCornerPrimitive hN hM A f (ribbonEndEquiv hN hM (v, true)) -
          ribbonCornerPrimitive hN hM A f (ribbonEndEquiv hN hM (v, false)) - f.val ⟨v, ha⟩ at he
      rw [extendDiamondChain_open A f.val v ha]
      cases b <;> simp only [Bool.true_xor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true]
      all_goals dsimp [D]; simp [ribbonFace_end]; linarith

/-- The radical of the intersection pairing is contained in the actual cellular boundaries. -/
theorem mem_ribbonBoundarySpace_of_intersection_zero (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : diamondCycleSpace hN hM A)
    (h : ∀ g : diamondCycleSpace hN hM A, ribbonIntersection hN hM A f g = 0) :
    f ∈ ribbonBoundarySpace hN hM A := by
  obtain ⟨g, hg⟩ := exists_diamondPotential_of_cycle_annihilator hN hM A
    (ribbonIntersectionCoefficient hN hM A f) h
  obtain ⟨F, hF⟩ := exists_ribbonFaceFunction_of_intersection_potential hN hM A f g hg
  exact ⟨F, Subtype.ext hF⟩

/-!
# Cellular boundaries are the intersection radical

For a capped boundary, its corner primitive differs from the boundary-cycle value
by one potential per primal vertex. Its intersection coefficient is therefore a
vertex coboundary and pairs to zero with every conserved flow.
-/

theorem ribbonBoundaryOf_pairing (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (d : DirectedDart (checkerArrows N M)) :
    ribbonBoundaryOf hN hM A (ribbonEdgePairing hN hM A d) =
      ribbonBoundaryOf hN hM A ((faceRotation hN hM).symm d) := by
  have he := ribbonBoundaryOf_step hN hM A ((faceRotation hN hM).symm d)
  change ribbonBoundaryOf hN hM A
    (ribbonEdgePairing hN hM A (faceRotation hN hM ((faceRotation hN hM).symm d))) = _ at he
  simp_all

theorem ribbonHalfFlow_faceBoundary (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (F : RibbonBoundaryComponent hN hM A → ℚ) (d : DirectedDart (checkerArrows N M)) :
    ribbonHalfFlow hN hM A (ribbonFaceBoundary hN hM A F) d =
      F (ribbonBoundaryOf hN hM A (ribbonEdgePairing hN hM A d)) -
        F (ribbonBoundaryOf hN hM A d) := by
  obtain ⟨⟨v, b⟩, rfl⟩ := (ribbonEndEquiv hN hM).surjective d
  rw [ribbonHalfFlow_end, ribbonEdgePairing_end]
  cases ha : A v
  · simp_all
  · rw [extendDiamondChain_open A _ v ha]
    have hc : ribbonFaceBoundary hN hM A F ⟨v, ha⟩ =
        F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (v, true))) -
          F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (v, false))) := rfl
    rw [hc]
    cases b <;> simp only [Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false]
    simp

theorem exists_intersection_potential_of_faceBoundary (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : diamondCycleSpace hN hM A)
    (F : RibbonBoundaryComponent hN hM A → ℚ) (hF : ribbonFaceBoundary hN hM A F = f.val) :
    ∃ g : FaceVertex N M true → ℚ,
      diamondCoboundary hN hM A g = ribbonIntersectionCoefficient hN hM A f := by
  let H := fun d => ribbonCornerPrimitive hN hM A f d - F (ribbonBoundaryOf hN hM A d)
  have hi : ∀ d, H ((faceRotation hN hM).symm d) = H d := by
    intro d
    have hr := ribbonCornerPrimitive_rotation_sub hN hM A f d
    have hb := ribbonHalfFlow_faceBoundary hN hM A F d
    rw [hF, ribbonBoundaryOf_pairing] at hb
    linarith
  have hs : ∀ d, H (faceRotation hN hM d) = H d := by
    intro d
    have he := hi (faceRotation hN hM d)
    simpa using he.symm
  let g := fun v => H (ribbonVertexDart hN hM v)
  have hg : ∀ d, H d = g (ribbonFace hN hM d) := by
    intro d
    apply sameCycle_invariant (faceRotation hN hM) H hs
    apply (sameCycle_faceRotation hN hM _ _).mpr
    rfl
  refine ⟨g, ?_⟩
  funext e
  have h₀ := hg (ribbonEndEquiv hN hM (e.val, false))
  have h₁ := hg (ribbonEndEquiv hN hM (e.val, true))
  simp [ribbonFace_end] at h₀ h₁
  have he := congrFun hF e
  change F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val, true))) -
    F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val, false))) = f.val e at he
  change g (faceEndpoint hN hM true e.val true) - g (faceEndpoint hN hM true e.val false) =
    ribbonCornerPrimitive hN hM A f (ribbonEndEquiv hN hM (e.val, true)) -
      ribbonCornerPrimitive hN hM A f (ribbonEndEquiv hN hM (e.val, false)) - f.val e
  linarith

/-- Every actual capped boundary pairs to zero with every conserved indexed flow. -/
theorem ribbonIntersection_zero_of_mem_boundary (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f g : diamondCycleSpace hN hM A)
    (hf : f ∈ ribbonBoundarySpace hN hM A) : ribbonIntersection hN hM A f g = 0 := by
  obtain ⟨F, he⟩ := hf
  obtain ⟨p, hp⟩ := exists_intersection_potential_of_faceBoundary hN hM A f F (congrArg Subtype.val he)
  unfold ribbonIntersection
  rw [← hp]
  have he := diamondBoundary_pairing hN hM A p g.val
  rw [g.property] at he
  simp [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at he
  exact he.symm

/-!
# Bilinearity of the cyclic-order intersection pairing

The normalized primitive is given by explicit linear combinations of corner flows.
Consequently the induced edge coefficient and the intersection pairing are linear.
-/

theorem extendDiamondChain_add (A : RCConfig N M) (f g : OpenDiamondEdge A → ℚ)
    (v : Fin N × Fin M) :
    extendDiamondChain A (f + g) v = extendDiamondChain A f v + extendDiamondChain A g v := by
  by_cases hv : A v = true
  · simp_all
  · simp_all

theorem extendDiamondChain_smul (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ)
    (c : ℚ) (v : Fin N × Fin M) :
    extendDiamondChain A (c • f) v = c * extendDiamondChain A f v := by
  by_cases hv : A v = true
  · simp_all
  · simp_all

theorem ribbonHalfFlow_add (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : OpenDiamondEdge A → ℚ) (d : DirectedDart (checkerArrows N M)) :
    ribbonHalfFlow hN hM A (f + g) d =
      ribbonHalfFlow hN hM A f d + ribbonHalfFlow hN hM A g d := by
  simp [ribbonHalfFlow, extendDiamondChain_add]
  split <;> ring

theorem ribbonHalfFlow_smul (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : OpenDiamondEdge A → ℚ) (c : ℚ) (d : DirectedDart (checkerArrows N M)) :
    ribbonHalfFlow hN hM A (c • f) d = c * ribbonHalfFlow hN hM A f d := by
  simp [ribbonHalfFlow, extendDiamondChain_smul]

theorem ribbonCornerPrimitive_add (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : diamondCycleSpace hN hM A) (d : DirectedDart (checkerArrows N M)) :
    ribbonCornerPrimitive hN hM A (f + g) d =
      ribbonCornerPrimitive hN hM A f d + ribbonCornerPrimitive hN hM A g d := by
  obtain ⟨⟨v, p⟩, rfl⟩ := (ribbonCornerEquiv hN hM).surjective d
  simp [ribbonCornerPrimitive_corner, Submodule.coe_add, ribbonHalfFlow_add]
  cases p <;> simp only [cornerPrimitiveValue] <;> ring

theorem ribbonCornerPrimitive_smul (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (c : ℚ) (d : DirectedDart (checkerArrows N M)) :
    ribbonCornerPrimitive hN hM A (c • f) d = c * ribbonCornerPrimitive hN hM A f d := by
  obtain ⟨⟨v, p⟩, rfl⟩ := (ribbonCornerEquiv hN hM).surjective d
  simp [ribbonCornerPrimitive_corner, Submodule.coe_smul, ribbonHalfFlow_smul]
  cases p <;> simp only [cornerPrimitiveValue] <;> ring

theorem ribbonIntersectionCoefficient_add (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : diamondCycleSpace hN hM A) (e : OpenDiamondEdge A) :
    ribbonIntersectionCoefficient hN hM A (f + g) e =
      ribbonIntersectionCoefficient hN hM A f e + ribbonIntersectionCoefficient hN hM A g e := by
  simp [ribbonIntersectionCoefficient, ribbonCornerPrimitive_add, Submodule.coe_add, Pi.add_apply]
  ring

theorem ribbonIntersectionCoefficient_smul (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (c : ℚ) (e : OpenDiamondEdge A) :
    ribbonIntersectionCoefficient hN hM A (c • f) e =
      c * ribbonIntersectionCoefficient hN hM A f e := by
  simp [ribbonIntersectionCoefficient, ribbonCornerPrimitive_smul,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem ribbonIntersection_add_left (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g h : diamondCycleSpace hN hM A) :
    ribbonIntersection hN hM A (f + g) h =
      ribbonIntersection hN hM A f h + ribbonIntersection hN hM A g h := by
  simp [ribbonIntersection, ribbonIntersectionCoefficient_add, add_mul, Finset.sum_add_distrib]

theorem ribbonIntersection_add_right (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g h : diamondCycleSpace hN hM A) :
    ribbonIntersection hN hM A f (g + h) =
      ribbonIntersection hN hM A f g + ribbonIntersection hN hM A f h := by
  simp [ribbonIntersection, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ribbonIntersection_smul_left (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : diamondCycleSpace hN hM A) (c : ℚ) :
    ribbonIntersection hN hM A (c • f) g = c * ribbonIntersection hN hM A f g := by
  simp [ribbonIntersection, ribbonIntersectionCoefficient_smul, mul_assoc, Finset.mul_sum]

theorem ribbonIntersection_smul_right (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : diamondCycleSpace hN hM A) (c : ℚ) :
    ribbonIntersection hN hM A f (c • g) = c * ribbonIntersection hN hM A f g := by
  simp [ribbonIntersection, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-!
# Alternation of the cellular intersection pairing

Finite summation by parts around the vertex rotations shows antisymmetry. The
diagonal pairing is therefore zero over the rational coefficient field.
-/

theorem sum_ribbonHalfFlow_weight (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : OpenDiamondEdge A → ℚ) (H : DirectedDart (checkerArrows N M) → ℚ) :
    ∑ d, H d * ribbonHalfFlow hN hM A f d =
      ∑ e : OpenDiamondEdge A,
        (H (ribbonEndEquiv hN hM (e.val, false)) -
          H (ribbonEndEquiv hN hM (e.val, true))) * f e := by
  rw [← (ribbonEndEquiv hN hM).sum_comp]
  conv_lhs => rw [Fintype.sum_prod_type]
  have hc : ∑ e : OpenDiamondEdge A,
      (H (ribbonEndEquiv hN hM (e.val, false)) -
        H (ribbonEndEquiv hN hM (e.val, true))) * f e =
      ∑ e : OpenDiamondEdge A,
        (H (ribbonEndEquiv hN hM (e.val, false)) -
          H (ribbonEndEquiv hN hM (e.val, true))) * extendDiamondChain A f e.val := Finset.sum_congr rfl (fun e _ => by rw [extendDiamondChain_open])
  rw [hc, ← Finset.sum_subtype (univ.filter fun v => A v = true)
    (by intro v; simp) (fun v =>
      (H (ribbonEndEquiv hN hM (v, false)) - H (ribbonEndEquiv hN hM (v, true))) *
        extendDiamondChain A f v), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  simp [Fintype.sum_bool, ribbonHalfFlow_end, Bool.false_eq_true, ite_false, ite_true]
  cases ha : A v
  · simp [*]
  · grind

theorem sum_ribbonHalfFlow_mul (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : OpenDiamondEdge A → ℚ) :
    ∑ d, ribbonHalfFlow hN hM A f d * ribbonHalfFlow hN hM A g d =
      2 * ∑ e, f e * g e := by
  rw [sum_ribbonHalfFlow_weight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [ribbonHalfFlow_end, extendDiamondChain_open A f e.val e.property, Bool.false_eq_true, ite_false, ite_true] <;> ring

theorem ribbonIntersection_corner_formula (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : diamondCycleSpace hN hM A) :
    ribbonIntersection hN hM A f g =
      -(∑ d, ribbonCornerPrimitive hN hM A f d * ribbonHalfFlow hN hM A g.val d) -
        ∑ e, f.val e * g.val e := by
  rw [sum_ribbonHalfFlow_weight, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  unfold ribbonIntersection ribbonIntersectionCoefficient
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem sum_ribbon_primitive_products (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : diamondCycleSpace hN hM A) :
    (∑ d, ribbonCornerPrimitive hN hM A f d * ribbonHalfFlow hN hM A g.val d) +
      (∑ d, ribbonCornerPrimitive hN hM A g d * ribbonHalfFlow hN hM A f.val d) +
        (∑ d, ribbonHalfFlow hN hM A f.val d * ribbonHalfFlow hN hM A g.val d) = 0 := by
  have hl (d : DirectedDart (checkerArrows N M)) :
      ribbonCornerPrimitive hN hM A f d * ribbonHalfFlow hN hM A g.val d +
        ribbonCornerPrimitive hN hM A g d * ribbonHalfFlow hN hM A f.val d +
          ribbonHalfFlow hN hM A f.val d * ribbonHalfFlow hN hM A g.val d =
      ribbonCornerPrimitive hN hM A f ((faceRotation hN hM).symm d) *
        ribbonCornerPrimitive hN hM A g ((faceRotation hN hM).symm d) -
          ribbonCornerPrimitive hN hM A f d * ribbonCornerPrimitive hN hM A g d := by
    grind [ribbonCornerPrimitive_rotation_sub]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ d, (ribbonCornerPrimitive hN hM A f ((faceRotation hN hM).symm d) *
        ribbonCornerPrimitive hN hM A g ((faceRotation hN hM).symm d) -
          ribbonCornerPrimitive hN hM A f d * ribbonCornerPrimitive hN hM A g d) :=
      Finset.sum_congr rfl (fun d _ => hl d)
    _ = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((faceRotation hN hM).symm.sum_comp
        (fun d => ribbonCornerPrimitive hN hM A f d * ribbonCornerPrimitive hN hM A g d))

/-- The cyclic-order intersection pairing is antisymmetric. -/
theorem ribbonIntersection_antisymm (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f g : diamondCycleSpace hN hM A) :
    ribbonIntersection hN hM A f g = -ribbonIntersection hN hM A g f := by
  have hf := ribbonIntersection_corner_formula hN hM A f g
  have hg := ribbonIntersection_corner_formula hN hM A g f
  have hp := sum_ribbon_primitive_products hN hM A f g
  rw [sum_ribbonHalfFlow_mul] at hp
  grind

/-- Every conserved indexed flow has zero intersection with itself. -/
theorem ribbonIntersection_self (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) : ribbonIntersection hN hM A f f = 0 := by
  have he := ribbonIntersection_antisymm hN hM A f f
  linarith

/-!
# Handles and nonzero cellular intersection

The capped homology dimension and the exact radical theorem characterize the
presence of a handle by two conserved flows with nonzero cyclic-order intersection.
The comparison of this criterion with the torus winding determinant is separate.
-/

theorem ribbonBoundarySpace_eq_top_iff (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    ribbonBoundarySpace hN hM A = ⊤ ↔ ribbonHandleCount hN hM A = 0 := by
  have hq := (ribbonBoundarySpace hN hM A).finrank_quotient_add_finrank
  have he := finrank_cappedRibbonHomology hN hM A
  change finrank ℚ (CappedRibbonHomology hN hM A) +
    finrank ℚ (ribbonBoundarySpace hN hM A) = _ at hq
  constructor
  · intro ht
    have hb : finrank ℚ (ribbonBoundarySpace hN hM A) = finrank ℚ (diamondCycleSpace hN hM A) := by
      rw [ht, finrank_top]
    omega
  · intro hz
    apply Submodule.eq_top_of_finrank_eq
    omega

theorem ribbonHandleCount_zero_iff_intersection_zero (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    ribbonHandleCount hN hM A = 0 ↔
      ∀ f g : diamondCycleSpace hN hM A, ribbonIntersection hN hM A f g = 0 := by
  constructor
  · intro hz f g
    apply ribbonIntersection_zero_of_mem_boundary hN hM A f g
    simp [(ribbonBoundarySpace_eq_top_iff hN hM A).mpr hz]
  · intro h
    apply (ribbonBoundarySpace_eq_top_iff hN hM A).mp
    solve_by_elim [top_unique, mem_ribbonBoundarySpace_of_intersection_zero]

/-- A handle exists exactly when two actual conserved flows have nonzero intersection. -/
theorem ribbonHandleCount_one_iff_intersection_nonzero (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    ribbonHandleCount hN hM A = 1 ↔
      ∃ f g : diamondCycleSpace hN hM A, ribbonIntersection hN hM A f g ≠ 0 := by
  grind [ribbonHandleCount_zero_iff_intersection_zero, ribbonHandleCount_le_one]

end PottsDiscontinuity.Torus
