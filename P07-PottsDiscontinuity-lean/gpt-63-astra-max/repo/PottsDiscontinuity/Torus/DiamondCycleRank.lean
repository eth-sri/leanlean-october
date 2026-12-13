module

public import PottsDiscontinuity.SixVertex.BlockPerronFrobenius
public import PottsDiscontinuity.Torus.RibbonConnectivity

@[expose] public section

namespace PottsDiscontinuity.Torus

open Finset Matrix SixVertex Module
open scoped Classical

variable {N M : ℕ}

/-!
# Indexed primal chains on the torus

The incidence matrix retains each indexed open edge, including parallel edges and
edges with identified endpoints. Its kernel is the actual space of conserved flows.
This is the chain model for the forthcoming winding-based net characterization.
-/

/-- The full indexed open-edge carrier; no quotient by endpoint pairs is taken. -/
abbrev OpenDiamondEdge (A : RCConfig N M) := {v : Fin N × Fin M // A v = true}

theorem card_openDiamondEdge (A : RCConfig N M) :
    Fintype.card (OpenDiamondEdge A) = openCount A := Fintype.card_subtype _

/-- Signed incidence: each indexed edge points from endpoint false to endpoint true. -/
def diamondIncidence (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Matrix (FaceVertex N M true) (OpenDiamondEdge A) ℚ :=
  fun u e => (if faceEndpoint hN hM true e.val true = u then 1 else 0) -
    if faceEndpoint hN hM true e.val false = u then 1 else 0

/-- Boundary of an indexed rational one-chain. -/
def diamondBoundary (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    (OpenDiamondEdge A → ℚ) →ₗ[ℚ] (FaceVertex N M true → ℚ) :=
  Matrix.toLin' (diamondIncidence hN hM A)

/-- The potential difference across each open indexed edge. -/
def diamondCoboundary (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    (FaceVertex N M true → ℚ) →ₗ[ℚ] (OpenDiamondEdge A → ℚ) where
  toFun f e := f (faceEndpoint hN hM true e.val true) - f (faceEndpoint hN hM true e.val false)
  map_add' f g := by ext e; simp [Pi.add_apply]; ring
  map_smul' c f := by ext e; simp [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem diamondCoboundary_apply (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : FaceVertex N M true → ℚ) (e : OpenDiamondEdge A) :
    diamondCoboundary hN hM A f e =
      f (faceEndpoint hN hM true e.val true) - f (faceEndpoint hN hM true e.val false) := rfl

/-- Conserved indexed flows on the actual open primal subgraph. -/
def diamondCycleSpace (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    Submodule ℚ (OpenDiamondEdge A → ℚ) := LinearMap.ker (diamondBoundary hN hM A)

/-!
# Sizes of the actual diamond-torus vertex and indexed edge carriers
-/

/-- One horizontal translation exchanges the two face colours. -/
def faceFlipEquiv (hN : Even N) (c : Bool) : FaceVertex N M c ≃ FaceVertex N M (!c) where
  toFun v := ⟨(nxt v.val.1, v.val.2), by rw [checker_nxt_x hN, v.property]⟩
  invFun v := ⟨(prv v.val.1, v.val.2), by rw [checker_prv_x hN, v.property, Bool.not_not]⟩
  left_inv v := by
    apply Subtype.ext
    simp only [nxt, prv, Equiv.symm_apply_apply]
  right_inv v := by
    apply Subtype.ext
    simp only [nxt, prv, Equiv.apply_symm_apply]

/-- Each of the primal and dual graphs has exactly NM/2 face vertices. -/
theorem card_faceVertex (hN : Even N) (c : Bool) :
    Fintype.card (FaceVertex N M c) = N * M / 2 := by
  have heq : Fintype.card (FaceVertex N M true) = Fintype.card (FaceVertex N M false) :=
    Fintype.card_congr (faceFlipEquiv hN true)
  have hc : Fintype.card (FaceVertex N M false) =
      N * M - Fintype.card (FaceVertex N M true) := by
    simpa [Bool.not_eq_true, FaceVertex, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_subtype_compl (fun v : Fin N × Fin M => checker v = true)
  cases c
  · omega
  · exact by omega

/-!
# Dimension of the actual indexed cycle space

Zero edge differences mean a potential has one value on each open cluster. The
transpose incidence matrix has the same rank, giving the indexed cycle-rank formula.
-/

theorem diamondPotential_eq_of_adj (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : LinearMap.ker (diamondCoboundary hN hM A)) {u v : FaceVertex N M true}
    (h : (diamondOpenGraph hN hM true A).Adj u v) : f.val u = f.val v := by
  rw [diamondOpenGraph, SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨w, hw, he⟩, _⟩ := h
  have hd := congrFun f.property ⟨w, hw⟩
  change f.val (faceEndpoint hN hM true w true) -
    f.val (faceEndpoint hN hM true w false) = 0 at hd
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · grind
  · exact sub_eq_zero.mp hd

theorem diamondPotential_eq_of_reachable (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : LinearMap.ker (diamondCoboundary hN hM A)) {u v : FaceVertex N M true}
    (h : (diamondOpenGraph hN hM true A).Reachable u v) : f.val u = f.val v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ ha ih => exact ih.trans (diamondPotential_eq_of_adj hN hM A f ha)

/-- Zero-difference potentials are precisely functions on the actual open clusters. -/
def diamondPotentialEquiv (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    ((diamondOpenGraph hN hM true A).ConnectedComponent → ℚ) ≃ₗ[ℚ]
      LinearMap.ker (diamondCoboundary hN hM A) where
  toFun f := ⟨fun v => f ((diamondOpenGraph hN hM true A).connectedComponentMk v), by
    apply funext
    intro e
    apply sub_eq_zero.mpr
    apply congrArg f
    exact (SimpleGraph.ConnectedComponent.sound
      (diamond_endpoints_reachable hN hM A e.val e.property)).symm⟩
  invFun f := Quot.lift f.val (fun _ _ => diamondPotential_eq_of_reachable hN hM A f)
  left_inv f := by
    funext q
    exact Quot.inductionOn q (fun _ => rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem finrank_ker_diamondCoboundary (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    finrank ℚ (LinearMap.ker (diamondCoboundary hN hM A)) = clusterCount hN hM true A := by
  rw [← (diamondPotentialEquiv hN hM A).finrank_eq, Module.finrank_pi]; exact Nat.card_eq_fintype_card.symm

theorem diamondCoboundary_eq_transpose (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    diamondCoboundary hN hM A = Matrix.toLin' (diamondIncidence hN hM A).transpose := by
  apply LinearMap.ext
  intro f
  funext e
  change f (faceEndpoint hN hM true e.val true) - f (faceEndpoint hN hM true e.val false) =
    ∑ u, diamondIncidence hN hM A u e * f u
  simp [diamondIncidence, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem finrank_range_diamondBoundary_eq_coboundary (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    finrank ℚ (LinearMap.range (diamondBoundary hN hM A)) =
      finrank ℚ (LinearMap.range (diamondCoboundary hN hM A)) := by
  rw [diamondCoboundary_eq_transpose]
  exact (Matrix.rank_transpose _).symm

/-- The cycle-rank identity counts indexed edges, not distinct endpoint pairs. -/
theorem finrank_diamondCycleSpace (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    finrank ℚ (diamondCycleSpace hN hM A) + N * M / 2 =
      openCount A + clusterCount hN hM true A := by
  have hb := LinearMap.finrank_range_add_finrank_ker (diamondBoundary hN hM A)
  have hc := LinearMap.finrank_range_add_finrank_ker (diamondCoboundary hN hM A)
  rw [Module.finrank_pi, card_openDiamondEdge,
    finrank_range_diamondBoundary_eq_coboundary] at hb
  rw [Module.finrank_pi, card_faceVertex hN, finrank_ker_diamondCoboundary] at hc
  change finrank ℚ (LinearMap.ker (diamondBoundary hN hM A)) + N * M / 2 = _
  omega

/-!
# Potentials characterize the annihilator of conserved flows

An edge coefficient vanishing on every actual cycle is an endpoint potential
difference. This is finite linear duality for the indexed incidence map.
-/

/-- Pairing an indexed coefficient vector with indexed one-chains. -/
def edgePairFunctional (A : RCConfig N M) (c : OpenDiamondEdge A → ℚ) :
    (OpenDiamondEdge A → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ e, c e * f e
  map_add' f g := by
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

@[simp] theorem edgePairFunctional_single (A : RCConfig N M) (c : OpenDiamondEdge A → ℚ)
    (e : OpenDiamondEdge A) : edgePairFunctional A c (Pi.single e 1) = c e := by
  simp [edgePairFunctional, Pi.single_apply, mul_ite]

theorem diamondBoundary_single (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (e : OpenDiamondEdge A) :
    diamondBoundary hN hM A (Pi.single e 1) =
      Pi.single (faceEndpoint hN hM true e.val true) 1 -
        Pi.single (faceEndpoint hN hM true e.val false) 1 := by
  funext u
  change (diamondIncidence hN hM A *ᵥ Pi.single e 1) u = _
  simp [Matrix.mulVec_single_one, Matrix.col_apply, diamondIncidence, Pi.sub_apply, Pi.single_apply, eq_comm]

/-- Every coefficient annihilating conserved indexed flows is an actual vertex coboundary. -/
theorem exists_diamondPotential_of_cycle_annihilator (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (c : OpenDiamondEdge A → ℚ)
    (h : ∀ f : diamondCycleSpace hN hM A, ∑ e, c e * f.val e = 0) :
    ∃ g : FaceVertex N M true → ℚ, diamondCoboundary hN hM A g = c := by
  have ht : edgePairFunctional A c ∈ (LinearMap.ker (diamondBoundary hN hM A)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro f hf
    exact h ⟨f, hf⟩
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at ht
  obtain ⟨H, hH⟩ := ht
  refine ⟨fun u => H (Pi.single u 1), ?_⟩
  funext e
  have he := LinearMap.congr_fun hH (Pi.single e 1)
  change H (diamondBoundary hN hM A (Pi.single e 1)) =
    _ at he
  rw [diamondBoundary_single, map_sub, edgePairFunctional_single] at he
  exact he

/-!
# Boundary components of the fully open primal torus

The complementary white faces are exactly the clockwise boundary cycles. This
counts them directly, without using the Euler relation to define a face count.
-/

/-- The configuration with every indexed primal edge open. -/
def openRCConfig (N M : ℕ) : RCConfig N M := fun _ => true

@[simp] theorem edgeReverse_twice (d : Dart N M) : edgeReverse (edgeReverse d) = d :=
  edgeReverse_involutive d

/-- White-face boundary corners oriented with the white face on the right. -/
def whiteCornerEquiv (hN : Even N) (hM : Even M) :
    FaceVertex N M false × Port ≃ DirectedDart (checkerArrows N M) where
  toFun x := ⟨edgeReverse (faceCorner x.1.val x.2), by
    rw [dartOut_edgeReverse, dartOut_checker_eq_leftFace hN hM,
      leftFace_faceCorner, x.1.property]
    rfl⟩
  invFun d := (⟨leftFace (edgeReverse d.val), by
    rw [← dartOut_checker_eq_leftFace hN hM, dartOut_edgeReverse, d.property]
    rfl⟩, (edgeReverse d.val).2)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      change leftFace (edgeReverse (edgeReverse (faceCorner x.1.val x.2))) = x.1.val
      rw [edgeReverse_twice, leftFace_faceCorner]
    · change (edgeReverse (edgeReverse (faceCorner x.1.val x.2))).2 = x.2
      rw [edgeReverse_twice]
      cases x.2 <;> rfl
  right_inv d := Subtype.ext (by
    change edgeReverse (faceCorner (leftFace (edgeReverse d.val)) (edgeReverse d.val).2) = d.val
    rw [faceCorner_leftFace, edgeReverse_twice])

@[simp] theorem whiteCornerEquiv_val (hN : Even N) (hM : Even M)
    (v : FaceVertex N M false) (p : Port) :
    (whiteCornerEquiv hN hM (v, p)).val = edgeReverse (faceCorner v.val p) := rfl

theorem ribbonBoundary_open_corner (hN : Even N) (hM : Even M)
    (v : FaceVertex N M false) (p : Port) :
    ribbonBoundary hN hM (openRCConfig N M) (whiteCornerEquiv hN hM (v, p)) =
      whiteCornerEquiv hN hM (v, cwPort p) := by
  rw [ribbonBoundary_eq_directedStep]
  apply Subtype.ext
  change strandReverse (rcSmoothing (openRCConfig N M))
    (edgeReverse (edgeReverse (faceCorner v.val p))) = edgeReverse (faceCorner v.val (cwPort p))
  rw [edgeReverse_involutive]
  rcases v with ⟨⟨i, j⟩, hv⟩
  cases p <;> simp only [faceCorner, strandReverse, rcSmoothing, openRCConfig,
    Bool.xor_true, checker_nxt_x hN, checker_nxt_y hM, hv, Bool.not_false,
    Bool.not_true, pairedPort, edgeReverse, cwPort, nxt, prv, Equiv.symm_apply_apply]

theorem ribbonBoundary_open_pow_corner (hN : Even N) (hM : Even M)
    (v : FaceVertex N M false) (p : Port) (n : ℕ) :
    (ribbonBoundary hN hM (openRCConfig N M) ^ n) (whiteCornerEquiv hN hM (v, p)) =
      whiteCornerEquiv hN hM (v, (ccwPortPerm.symm ^ n) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, ribbonBoundary_open_corner,
      pow_succ', Equiv.Perm.mul_apply]
    rfl

theorem sameCycle_ribbonBoundary_open (hN : Even N) (hM : Even M)
    (d e : DirectedDart (checkerArrows N M)) :
    (ribbonBoundary hN hM (openRCConfig N M)).SameCycle d e ↔
      leftFace (edgeReverse d.val) = leftFace (edgeReverse e.val) := by
  constructor
  · apply sameCycle_invariant (ribbonBoundary hN hM (openRCConfig N M))
    intro x
    obtain ⟨⟨v, p⟩, rfl⟩ := (whiteCornerEquiv hN hM).surjective x
    simp [ribbonBoundary_open_corner]
  · intro hde
    obtain ⟨⟨v, p⟩, rfl⟩ := (whiteCornerEquiv hN hM).surjective d
    obtain ⟨⟨w, q⟩, rfl⟩ := (whiteCornerEquiv hN hM).surjective e
    have hvw : v = w := Subtype.ext (by
      simp_all)
    subst w
    have hc : ∀ p q : Port, ∃ n : Fin 4, (ccwPortPerm.symm ^ n.val) p = q := by decide
    obtain ⟨n, hn⟩ := hc p q
    refine ⟨n.val, ?_⟩
    rw [zpow_natCast, ribbonBoundary_open_pow_corner, hn]

/-- Each full-primal boundary component is a specific white face. -/
def openBoundaryFaceEquiv (hN : Even N) (hM : Even M) :
    RibbonBoundaryComponent hN hM (openRCConfig N M) ≃ FaceVertex N M false where
  toFun := Quotient.lift (fun d => ⟨leftFace (edgeReverse d.val), by
    rw [← dartOut_checker_eq_leftFace hN hM, dartOut_edgeReverse, d.property]
    rfl⟩) (fun _ _ h => Subtype.ext ((sameCycle_ribbonBoundary_open hN hM _ _).mp h))
  invFun v := Quotient.mk _ (whiteCornerEquiv hN hM (v, .east))
  left_inv x := by
    refine Quotient.inductionOn x ?_
    intro d
    apply Quotient.sound
    apply (sameCycle_ribbonBoundary_open hN hM _ _).mpr
    change leftFace (edgeReverse (edgeReverse
      (faceCorner (leftFace (edgeReverse d.val)) .east))) = _
    rw [edgeReverse_twice, leftFace_faceCorner]
  right_inv v := Subtype.ext (by
    change leftFace (edgeReverse (edgeReverse (faceCorner v.val .east))) = v.val
    rw [edgeReverse_twice, leftFace_faceCorner])

theorem rcLoopCount_open (hN : Even N) (hM : Even M) :
    rcLoopCount hN hM (openRCConfig N M) = N * M / 2 := by
  rw [← card_ribbonBoundaryComponent,
    Nat.card_congr (openBoundaryFaceEquiv hN hM), Nat.card_eq_fintype_card, card_faceVertex hN]

@[simp] theorem openCount_open : openCount (openRCConfig N M) = N * M := by
  simp [openCount, openRCConfig, Finset.filter_true, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]

/-!
# Connectivity of the fully open primal diamond torus

Diagonal steps generate the black checkerboard faces. A descent in the ordinary
coordinate sum gives an explicit finite connectivity proof, including period two.
-/

/-- One southwest diagonal move between primal face vertices. -/
def faceDownLeft (hN : Even N) (hM : Even M) (v : FaceVertex N M true) :
    FaceVertex N M true :=
  ⟨(prv v.val.1, prv v.val.2), by
    rw [checker_prv_x hN, checker_prv_y hM, Bool.not_not, v.property]⟩

/-- One southeast diagonal move between primal face vertices. -/
def faceDownRight (hN : Even N) (hM : Even M) (v : FaceVertex N M true) :
    FaceVertex N M true :=
  ⟨(nxt v.val.1, prv v.val.2), by
    rw [checker_nxt_x hN, checker_prv_y hM, Bool.not_not, v.property]⟩

/-- One northwest diagonal move between primal face vertices. -/
def faceUpLeft (hN : Even N) (hM : Even M) (v : FaceVertex N M true) :
    FaceVertex N M true :=
  ⟨(prv v.val.1, nxt v.val.2), by
    rw [checker_prv_x hN, checker_nxt_y hM, Bool.not_not, v.property]⟩

theorem full_reachable_downLeft (hN : Even N) (hM : Even M) (v : FaceVertex N M true) :
    (diamondOpenGraph hN hM true (openRCConfig N M)).Reachable v (faceDownLeft hN hM v) := by
  simpa [faceEndpoint, faceEndpointRaw, v.property, Bool.false_eq_true, faceDownLeft] using
    diamond_endpoints_reachable hN hM (openRCConfig N M) v.val rfl

theorem full_reachable_downRight (hN : Even N) (hM : Even M) (v : FaceVertex N M true) :
    (diamondOpenGraph hN hM true (openRCConfig N M)).Reachable v (faceDownRight hN hM v) := by
  simpa only [faceEndpoint, faceEndpointRaw, checker_nxt_x hN, v.property,
    Bool.not_true, Bool.false_eq_true, ite_true, ite_false, nxt, prv,
    Equiv.symm_apply_apply, faceDownRight] using
      diamond_endpoints_reachable hN hM (openRCConfig N M) (nxt v.val.1, v.val.2) rfl

theorem full_reachable_upLeft (hN : Even N) (hM : Even M) (v : FaceVertex N M true) :
    (diamondOpenGraph hN hM true (openRCConfig N M)).Reachable v (faceUpLeft hN hM v) := by
  have he := full_reachable_downRight hN hM (faceUpLeft hN hM v)
  have hv : faceDownRight hN hM (faceUpLeft hN hM v) = v := by
    simp only [faceDownRight, faceUpLeft, nxt, prv, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [hv] at he
  exact he.symm

/-- The face at the coordinate origin, when the torus has positive periods. -/
def originFace (hNp : 0 < N) (hMp : 0 < M) : FaceVertex N M true :=
  ⟨(⟨0, hNp⟩, ⟨0, hMp⟩), by simp [checker, Nat.zero_add, Nat.zero_mod, decide_true]⟩

theorem full_reachable_origin (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (v : FaceVertex N M true) :
    (diamondOpenGraph hN hM true (openRCConfig N M)).Reachable v (originFace hNp hMp) := by
  have hall : ∀ n : ℕ, ∀ v : FaceVertex N M true, v.val.1.val + v.val.2.val = n →
      (diamondOpenGraph hN hM true (openRCConfig N M)).Reachable v (originFace hNp hMp) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hn
      have hp := of_decide_eq_true v.property
      by_cases hx : v.val.1.val = 0
      · by_cases hy : v.val.2.val = 0
        · have hv : v = originFace hNp hMp := Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy))
          rw [hv]
        · let w := faceDownRight hN hM (faceDownLeft hN hM v)
          have hwx : w.val.1 = v.val.1 := (finRotate N).apply_symm_apply _
          have hy₁ := prv_val_of_pos v.val.2 (by omega)
          have hy₂ := prv_val_of_pos (prv v.val.2) (by omega)
          have hlt : w.val.1.val + w.val.2.val < n := by
            rw [hwx]
            change v.val.1.val + (prv (prv v.val.2)).val < n
            omega
          exact ((full_reachable_downLeft hN hM v).trans
            (full_reachable_downRight hN hM (faceDownLeft hN hM v))).trans
              (ih _ hlt w rfl)
      · by_cases hy : v.val.2.val = 0
        · let w := faceUpLeft hN hM (faceDownLeft hN hM v)
          have hwy : w.val.2 = v.val.2 := (finRotate M).apply_symm_apply _
          have hx₁ := prv_val_of_pos v.val.1 (by omega)
          have hx₂ := prv_val_of_pos (prv v.val.1) (by omega)
          have hlt : w.val.1.val + w.val.2.val < n := by
            rw [hwy]
            change (prv (prv v.val.1)).val + v.val.2.val < n
            omega
          exact ((full_reachable_downLeft hN hM v).trans
            (full_reachable_upLeft hN hM (faceDownLeft hN hM v))).trans
              (ih _ hlt w rfl)
        · have hx₁ := prv_val_of_pos v.val.1 (by omega)
          have hy₁ := prv_val_of_pos v.val.2 (by omega)
          exact (full_reachable_downLeft hN hM v).trans (ih _ (by
            change (prv v.val.1).val + (prv v.val.2).val < n
            omega) (faceDownLeft hN hM v) rfl)
  exact hall _ v rfl

/-- The fully open primal graph is preconnected for every pair of even periods. -/
theorem diamondOpenGraph_open_preconnected (hN : Even N) (hM : Even M) :
    (diamondOpenGraph hN hM true (openRCConfig N M)).Preconnected := by
  intro v w
  have hNp := Fin.pos v.val.1
  have hMp := Fin.pos v.val.2
  exact (full_reachable_origin hN hM hNp hMp v).trans
    (full_reachable_origin hN hM hNp hMp w).symm

theorem clusterCount_open (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M) :
    clusterCount hN hM true (openRCConfig N M) = 1 := by
  let G := diamondOpenGraph hN hM true (openRCConfig N M)
  let : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (originFace hNp hMp)⟩
  let := (diamondOpenGraph_open_preconnected hN hM).subsingleton_connectedComponent
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

end PottsDiscontinuity.Torus
