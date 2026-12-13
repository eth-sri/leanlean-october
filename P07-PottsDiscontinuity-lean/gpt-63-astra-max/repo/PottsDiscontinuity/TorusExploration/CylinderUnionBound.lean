module

public import PottsDiscontinuity.TorusExploration.DistinctProduct
public import PottsDiscontinuity.TorusExploration.ExteriorWinding

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusExploration

open Torus CorrLength FK TorusRC MeasureTheory
open scoped Classical

variable {N M : ℕ}

/-! Integer potentials for horizontal cuts with no winding cycles. -/

/-- The integer horizontal-seam crossing coefficient. -/
def integerSeamCrossX (e : Fin N × Fin M) : ℤ :=
  if e.1.val=0 then (if checker e then -1 else 1) else 0

lemma integerSeamCrossX_cast (e : Fin N × Fin M) :
    integerSeamCrossX e=diamondSeamCrossX e := by
  unfold integerSeamCrossX diamondSeamCrossX
  simp

/-- Flooring a rational potential preserves its integer edge increments. -/
theorem exists_int_horizontalPotential (hN : Even N) (hM : Even M)
    (A : RCConfig N M)
    (h : ∀ f : diamondCycleSpace hN hM A, diamondWindingX A f.val=0) :
    ∃ F : FaceVertex N M true → ℤ, ∀ e : OpenDiamondEdge A,
      F (faceEndpoint hN hM true e.val true) - F (faceEndpoint hN hM true e.val false) =
        integerSeamCrossX e.val := by
  obtain ⟨G,hG⟩ := exists_diamondPotential_of_cycle_annihilator hN hM A
    (fun e => diamondSeamCrossX e.val) h
  refine ⟨fun v => ⌊G v⌋,?_⟩
  intro e
  have he := congrFun hG e
  change G (faceEndpoint hN hM true e.val true) -
    G (faceEndpoint hN hM true e.val false) = diamondSeamCrossX e.val at he
  rw [← integerSeamCrossX_cast] at he
  have he' : G (faceEndpoint hN hM true e.val true) =
      G (faceEndpoint hN hM true e.val false) + integerSeamCrossX e.val := by linarith
  simp_all

/-! Unrolling a horizontally exact cylinder into the rotated square lattice. -/

/-- Integer coordinates of the lift associated with an integer seam potential. -/
def potentialLiftCoordinates (F : FaceVertex N M true → ℤ) (v : FaceVertex N M true) : ℤ × ℤ :=
  (v.val.1.val+N*F v,v.val.2.val)

lemma potentialLiftCoordinates_even (hN : Even N)
    (F : FaceVertex N M true → ℤ) (v : FaceVertex N M true) :
    Even ((potentialLiftCoordinates F v).1+(potentialLiftCoordinates F v).2) := by
  have hv : Even (v.val.1.val+v.val.2.val) := by
    apply Nat.even_iff.mpr
    simpa [checker] using v.property
  have hv' : Even ((v.val.1.val : ℤ)+v.val.2.val) := by exact_mod_cast hv
  have hN' : Even (N : ℤ) := by exact_mod_cast hN
  convert hv'.add (hN'.mul_right (F v)) using 1; dsimp [potentialLiftCoordinates]; ring

/-- An actual rotated-lattice vertex, with unchanged cylinder height. -/
def potentialLift (hN : Even N) (F : FaceVertex N M true → ℤ)
    (v : FaceVertex N M true) : RotatedVertex :=
  ⟨potentialLiftCoordinates F v,potentialLiftCoordinates_even hN F v⟩

/-- Distinct cylinder vertices remain distinct after unrolling. -/
theorem potentialLift_injective (hN : Even N) (F : FaceVertex N M true → ℤ) :
    Function.Injective (potentialLift hN F) := by
  intro u v huv
  have hx := congrArg (fun w : RotatedVertex => w.val.1 % N) huv
  have hy := congrArg (fun w : RotatedVertex => w.val.2) huv
  have hmod (w : FaceVertex N M true) :
      (potentialLift hN F w).val.1 % N = w.val.1.val := by
    change (w.val.1.val+N*F w) % N = _
    aesop (add safe apply Int.emod_eq_of_lt)
  rw [hmod,hmod] at hx
  apply Subtype.ext
  apply Prod.ext
  · omega
  · apply Fin.ext
    change (u.val.2.val : ℤ) = v.val.2.val at hy
    exact_mod_cast hy

/-! Horizontal seam potentials give genuine nearest-neighbour lifts. -/

/-- The horizontal lifted increment is the original diagonal unit step. -/
theorem potentialLift_edge_x (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (F : FaceVertex N M true → ℤ)
    (hF : ∀ e : OpenDiamondEdge A,
      F (faceEndpoint hN hM true e.val true) - F (faceEndpoint hN hM true e.val false) =
        integerSeamCrossX e.val) (e : OpenDiamondEdge A) :
    (potentialLift hN F (faceEndpoint hN hM true e.val true)).val.1 -
      (potentialLift hN F (faceEndpoint hN hM true e.val false)).val.1 =
        if checker e.val then -1 else 1 := by
  have hf : F (faceEndpoint hN hM true e.val true) -
      F (faceEndpoint hN hM true e.val false) = diamondSeamCrossX e.val := by
    rw [← integerSeamCrossX_cast]
    exact_mod_cast hF e
  have hx := diamondCoordinateX_coboundary hN hM A e
  rw [diamondCoboundary_apply] at hx
  apply Int.cast_injective (α := ℚ)
  simp [potentialLift,potentialLiftCoordinates,Int.cast_sub,Int.cast_add,
    Int.cast_natCast,Int.cast_mul]
  cases hc : checker e.val <;> simp only [hc,Bool.false_eq_true,ite_true,ite_false,Int.cast_neg,Int.cast_one] at * <;>
    linear_combination hx + N*hf

/-- Away from the seam, the lifted height decreases by exactly one. -/
theorem potentialLift_edge_y (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (F : FaceVertex N M true → ℤ) (e : OpenDiamondEdge A) (he : e.val.2.val ≠ 0) :
    (potentialLift hN F (faceEndpoint hN hM true e.val true)).val.2 -
      (potentialLift hN F (faceEndpoint hN hM true e.val false)).val.2 = -1 := by
  have hy := diamondCoordinateY_coboundary hN hM A e
  simp [diamondSeamCrossY,he,ite_false,mul_zero,sub_zero,diamondCoboundary_apply] at hy
  change ((faceEndpoint hN hM true e.val true).val.2.val : ℤ) -
    (faceEndpoint hN hM true e.val false).val.2.val = _
  exact_mod_cast hy

/-- Every retained cylinder edge maps to a rotated-lattice edge. -/
theorem potentialLift_edge_adj (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (F : FaceVertex N M true → ℤ)
    (hF : ∀ e : OpenDiamondEdge A,
      F (faceEndpoint hN hM true e.val true) - F (faceEndpoint hN hM true e.val false) =
        integerSeamCrossX e.val) (e : OpenDiamondEdge A) (he : e.val.2.val ≠ 0) :
    rotatedLattice.Adj (potentialLift hN F (faceEndpoint hN hM true e.val false))
      (potentialLift hN F (faceEndpoint hN hM true e.val true)) := by
  suffices h : rotatedLattice.Adj
      (potentialLift hN F (faceEndpoint hN hM true e.val true))
      (potentialLift hN F (faceEndpoint hN hM true e.val false)) from h.symm
  change _ ∧ _
  rw [potentialLift_edge_x hN hM A F hF e,potentialLift_edge_y hN hM A F e he]
  cases hc : checker e.val <;> norm_num [hc]

/-! The full unexplored cylinder graph, including its currently closed edges. -/

/-- All nonseam edges with both endpoints outside the explored cluster.
The original state of an edge between unexplored vertices is immaterial. -/
def unexploredCylinderConfig (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (u : FaceVertex N M true) : RCConfig N M := fun e =>
  decide (e.2.val ≠ 0 ∧ ∀ b : Bool,
    (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).connectedComponentMk
      (faceEndpoint hN hM true e b) ≠
    (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).connectedComponentMk u)

/-- The full graph remaining after a crossing cluster is explored admits an
integer horizontal seam potential. -/
theorem unexploredCylinder_integerPotential (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMlarge : 1 < M) {A : RCConfig N M}
    {u v : FaceVertex N M true} (hu : u.val.2.val=0) (hv : v.val.2.val+1=M)
    (hp : (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).Reachable u v) :
    ∃ F : FaceVertex N M true → ℤ,
      ∀ e : OpenDiamondEdge (unexploredCylinderConfig hN hM A u),
        F (faceEndpoint hN hM true e.val true) -
          F (faceEndpoint hN hM true e.val false) = integerSeamCrossX e.val := by
  apply exists_int_horizontalPotential
  intro g
  apply cylinderExterior_windingX_zero hN hM hNp hMlarge hu hv hp _ _ g
  intro e
  simpa [unexploredCylinderConfig,decide_eq_true_eq] using e.property

/-! The full unexplored cylinder embeds in the planar rotated lattice. -/

/-- The lift as an injective map of the entire finite vertex carrier. -/
def potentialLiftEmbedding (hN : Even N) (F : FaceVertex N M true → ℤ) :
    FaceVertex N M true ↪ RotatedVertex :=
  ⟨potentialLift hN F,potentialLift_injective hN F⟩

theorem potentialLift_adj (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (F : FaceVertex N M true → ℤ)
    (hF : ∀ e : OpenDiamondEdge A,
      F (faceEndpoint hN hM true e.val true) - F (faceEndpoint hN hM true e.val false) =
        integerSeamCrossX e.val)
    (hseam : ∀ e : OpenDiamondEdge A, e.val.2.val ≠ 0)
    {u v : FaceVertex N M true} (huv : (diamondOpenGraph hN hM true A).Adj u v) :
    rotatedLattice.Adj (potentialLift hN F u) (potentialLift hN F v) := by
  rw [diamondOpenGraph,SimpleGraph.fromEdgeSet_adj] at huv
  obtain ⟨⟨e,he,hep⟩,_⟩ := huv
  have h := potentialLift_edge_adj hN hM A F hF ⟨e,he⟩ (hseam ⟨e,he⟩)
  rcases Sym2.eq_iff.1 hep with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact h.symm

/-- No extra topology hypothesis: the entire remaining cylinder graph embeds
in the plane after the first bottom-to-top cluster has been exposed. -/
theorem exists_unexploredCylinder_embedding (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMlarge : 1 < M) {A : RCConfig N M}
    {u v : FaceVertex N M true} (hu : u.val.2.val=0) (hv : v.val.2.val+1=M)
    (hp : (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).Reachable u v) :
    ∃ f : FaceVertex N M true ↪ RotatedVertex,
      (∀ w, (f w).val.2 = w.val.2.val) ∧
      ∀ a b, (diamondOpenGraph hN hM true (unexploredCylinderConfig hN hM A u)).Adj a b →
        rotatedLattice.Adj (f a) (f b) := by
  obtain ⟨F,hF⟩ := unexploredCylinder_integerPotential hN hM hNp hMlarge hu hv hp
  refine ⟨potentialLiftEmbedding hN F,fun _ => rfl,?_⟩
  intro a b hab
  apply potentialLift_adj hN hM _ F hF _ hab
  intro e
  have hh := e.property
  simp [unexploredCylinderConfig,decide_eq_true_eq] at hh
  exact hh.1

/-! Restricting the planar unrolling to complements of several explored clusters. -/

/-- The entire seam-closed cylinder, including edges closed by a sample. -/
def fullCylinderGraph (hN : Even N) (hM : Even M) : SimpleGraph (FaceVertex N M true) :=
  diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed (openRCConfig N M))

/-- A finite FK cluster complement embeds after any one of its removed clusters
crosses the cylinder. The only bridge premises are literal graph equalities and
inclusions; no probability estimate or topological conclusion is assumed. -/
theorem multiComplement_embedding (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMlarge : 1 < M) (G : SimpleGraph (FaceVertex N M true))
    (hG : G ≤ fullCylinderGraph hN hM) (C : Configuration G)
    (A : RCConfig N M)
    (hopen : openGraph G C=diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A))
    (S : Finset (FaceVertex N M true)) {s t : FaceVertex N M true}
    (hs : s ∈ S) (hsbottom : s.val.2.val=0) (httop : t.val.2.val+1=M)
    (hst : ActualConnected G C s t) :
    ∃ f : actualMultiClusterComplementSet G S C ↪ RotatedVertex,
      (∀ w, (f w).val.2 = w.val.val.2.val) ∧
      (G.induce (actualMultiClusterComplementSet G S C)).map f ≤ rotatedLattice := by
  obtain ⟨f,hfy,hf⟩ := exists_unexploredCylinder_embedding hN hM hNp hMlarge hsbottom httop (by
    rwa [← hopen])
  refine ⟨(actualMultiClusterComplementEmbedding G S C).trans f,fun w => hfy w.val,?_⟩
  have hn (w : actualMultiClusterComplementSet G S C) :
      (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).connectedComponentMk w.val ≠
        (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).connectedComponentMk s := by
    intro he
    apply w.property
    refine ⟨s,hs,?_⟩
    have hh := SimpleGraph.ConnectedComponent.exact he.symm
    rwa [← hopen] at hh
  intro a b hab
  obtain ⟨u,v,huv,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hab
  apply hf u.val v.val
  have hfull := hG huv
  rw [fullCylinderGraph,diamondOpenGraph,SimpleGraph.fromEdgeSet_adj] at hfull
  obtain ⟨⟨e,he,hep⟩,hne⟩ := hfull
  have hend : ∀ b : Bool,
      (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).connectedComponentMk
        (faceEndpoint hN hM true e b) ≠
      (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).connectedComponentMk s := by
    rcases Sym2.eq_iff.1 hep with ⟨he0,he1⟩ | ⟨he0,he1⟩
    · intro b
      cases b
      · rw [← he0]; exact hn u
      · rw [← he1]; exact hn v
    · intro b
      cases b
      · rw [← he1]; exact hn v
      · rw [← he0]; exact hn u
  exact ⟨⟨e,decide_eq_true ⟨by
    intro hz
    simp [TorusRC.torusRCSeamClosed,hz] at he,hend⟩,hep⟩,hne⟩

/-! Exact original-edge bridge for the full seam-closed cylinder. -/

lemma fullCylinderGraph_le_full (hN : Even N) (hM : Even M) :
    fullCylinderGraph hN hM ≤ fullDiamondGraph hN hM := by
  intro u v huv
  obtain ⟨⟨e,_,he⟩,hne⟩ := huv; rw [fullDiamondGraph,diamondOpenGraph,SimpleGraph.fromEdgeSet_adj]; exact ⟨⟨e,rfl,he⟩,hne⟩

lemma indexedEdge_mem_cylinder_iff (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (e : Fin N × Fin M) :
    (torusIndexedEdgeEmbedding hN hM hN4 hM4 e).val ∈ (fullCylinderGraph hN hM).edgeSet ↔
      e.2.val ≠ 0 := by
  rw [fullCylinderGraph,diamondOpenGraph,SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨⟨d,hd,hpair⟩,_⟩
    have heq := (torusIndexedEdgeEmbedding hN hM hN4 hM4).injective (Subtype.ext hpair.symm)
    subst d
    intro he0
    simp [TorusRC.torusRCSeamClosed,he0] at hd
  · intro he0
    refine ⟨⟨e,?_,rfl⟩,?_⟩
    · simp [TorusRC.torusRCSeamClosed,he0,openRCConfig]
    · intro hd
      have hneq := (fullDiamondGraph hN hM).mem_edgeSet.1
        (torusIndexedEdgeEmbedding hN hM hN4 hM4 e).property
      exact hneq.ne (Sym2.mk_isDiag_iff.1 (Sym2.mem_diagSet.1 hd))

/-- The indexed sample of the genuine finite cylinder FK configuration,
with its absent seam edges closed. -/
def cylinderIndexedConfiguration (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (C : Configuration (fullCylinderGraph hN hM)) : RCConfig N M :=
  (torusRCConfigurationEquiv hN hM hN4 hM4).symm
    (subgraphConfigurationEmbedding (fullCylinderGraph_le_full hN hM) C)

lemma cylinderIndexedConfiguration_seam (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (C : Configuration (fullCylinderGraph hN hM))
    (e : Fin N × Fin M) (he : e.2.val=0) :
    cylinderIndexedConfiguration hN hM hN4 hM4 C e=false := by
  cases hc : cylinderIndexedConfiguration hN hM hN4 hM4 C e with
  | false => rfl
  | true =>
    have hm := (mem_torusRCConfigurationEquiv hN hM hN4 hM4
      (cylinderIndexedConfiguration hN hM hN4 hM4 C) e).2 hc
    change _ ∈
      torusRCConfigurationEquiv hN hM hN4 hM4
        ((torusRCConfigurationEquiv hN hM hN4 hM4).symm _) at hm
    rw [Equiv.apply_symm_apply] at hm
    obtain ⟨d,_,hd⟩ := Finset.mem_map.1 hm
    exact ((indexedEdge_mem_cylinder_iff hN hM hN4 hM4 e).1 (congrArg Subtype.val hd ▸ d.property) he).elim

lemma cylinderIndexedConfiguration_eq_seamClosed (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (C : Configuration (fullCylinderGraph hN hM)) :
    TorusRC.torusRCSeamClosed (cylinderIndexedConfiguration hN hM hN4 hM4 C) =
      cylinderIndexedConfiguration hN hM hN4 hM4 C := by
  funext e
  by_cases he : e.2.val=0
  · simp [TorusRC.torusRCSeamClosed, he, cylinderIndexedConfiguration_seam]
  · simp [TorusRC.torusRCSeamClosed,he]

lemma openGraph_cylinderIndexedConfiguration (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (C : Configuration (fullCylinderGraph hN hM)) :
    openGraph (fullCylinderGraph hN hM) C = diamondOpenGraph hN hM true
      (TorusRC.torusRCSeamClosed (cylinderIndexedConfiguration hN hM hN4 hM4 C)) := by
  rw [cylinderIndexedConfiguration_eq_seamClosed,← openGraph_simpleConfiguration,
    simpleConfiguration_eq_torusRCConfigurationEquiv hN hM hN4 hM4]
  simp [cylinderIndexedConfiguration, openGraph_subgraphConfigurationEmbedding]

/-! The cylinder distinct-crossing product bound with its geometric premise proved. -/

/-- The source exploration estimate and its r-1-fold iteration, for arbitrary
fixed bottom and top endpoints on the seam-closed cylinder. -/
theorem cylinder_distinctConnections_le (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (θ : Parameters)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (x y : ℕ → FaceVertex N M true)
    (hbottom : ∀ i, (x i).val.2.val=0) (htop : ∀ i, (y i).val.2.val+1=M)
    (r : ℕ) (hr : 1 ≤ r) :
    (measure (fullCylinderGraph hN hM) θ (BoundaryCondition.free ∅)
      (distinctConnections (fullCylinderGraph hN hM) x y r)).toReal ≤
      Real.sqrt (μ.real (CorrLength.connectionEvent (0,0) (diagonalSite (2*(M-1)))))^(r-1) := by
  let G := fullCylinderGraph hN hM
  apply distinctConnections_probability_le_pow G θ x y _ (Real.sqrt_nonneg _) _ r hr
  intro j hj C hC hx hy
  let : DecidableEq (FaceVertex N M true) := Classical.decEq _
  obtain ⟨f,hfy,hf⟩ := multiComplement_embedding hN hM (by omega) (by omega) G
    le_rfl C (cylinderIndexedConfiguration hN hM hN4 hM4 C) (openGraph_cylinderIndexedConfiguration hN hM hN4 hM4 C)
    (prefixSeeds x j)
      (Finset.mem_image.2 ⟨0,Finset.mem_range.2 (by omega),rfl⟩) (hbottom 0) (htop 0) (hC.1 0 (by omega))
  have hk : (f ⟨y j,hy⟩).val.2-(f ⟨x j,hx⟩).val.2=(M-1 : ℕ) := by
    rw [hfy,hfy,hbottom,Nat.cast_zero,sub_zero]
    exact_mod_cast (show (y j).val.2.val=M-1 by have := htop j; omega)
  exact Real.le_sqrt_of_sq_le (finiteFree_connectivity_sq_le_diagonal
    (G.induce (actualMultiClusterComplementSet G (prefixSeeds x j) C)) θ μ hμ f hf
    ⟨x j,hx⟩ ⟨y j,hy⟩ (M-1) hk)

/-! Union over actual bottom and top endpoints of distinct cylinder crossings. -/

abbrev BottomVertex (N M : ℕ) := {v : FaceVertex N M true // v.val.2.val=0}
abbrev TopVertex (N M : ℕ) := {v : FaceVertex N M true // v.val.2.val+1=M}

lemma card_bottomVertex_le : Fintype.card (BottomVertex N M) ≤ N := by
  suffices h : Fintype.card (BottomVertex N M) ≤ Fintype.card (Fin N) by simpa using h
  apply Fintype.card_le_of_injective (fun v : BottomVertex N M => v.val.val.1)
  intro u v h
  grind

lemma card_topVertex_le : Fintype.card (TopVertex N M) ≤ N := by
  suffices h : Fintype.card (TopVertex N M) ≤ Fintype.card (Fin N) by simpa using h
  apply Fintype.card_le_of_injective (fun v : TopVertex N M => v.val.val.1)
  intro u v h
  grind

/-- Periodic continuation of a finite list, with no distinguished default vertex. -/
def periodicEndpoints {V : Type*} {r : ℕ} (hr : 0 < r) (x : Fin r → V) : ℕ → V :=
  fun n => x ⟨n%r,Nat.mod_lt n hr⟩

/-- The choices include both endpoints; allowing all top endpoints gives a
rigorous upper union bound without the informal fixed-endpoint equality in (af). -/
def cylinderEndpointEvent (hN : Even N) (hM : Even M) (r : ℕ) (hr : 0 < r)
    (z : (Fin r → BottomVertex N M) × (Fin r → TopVertex N M)) :
    Set (Configuration (fullCylinderGraph hN hM)) :=
  distinctConnections (fullCylinderGraph hN hM)
    (fun n => (periodicEndpoints hr z.1 n).val)
    (fun n => (periodicEndpoints hr z.2 n).val) r

lemma cylinderCrossings_subset_endpoint_union (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (r : ℕ) (hr : 0 < r) :
    {C | TorusRC.torusRCSeamClosedCylinderCrossings hN hM r
      (cylinderIndexedConfiguration hN hM hN4 hM4 C)} ⊆
      ⋃ z, cylinderEndpointEvent hN hM r hr z := by
  intro C hC
  obtain ⟨x,hx,hy,hd⟩ := hC
  choose y hyTop hyConn using hy
  let z : (Fin r → BottomVertex N M) × (Fin r → TopVertex N M) :=
    (fun i => ⟨x i,hx i⟩,fun i => ⟨y i,hyTop i⟩)
  apply Set.mem_iUnion.2 ⟨z,?_⟩
  have hg := openGraph_cylinderIndexedConfiguration hN hM hN4 hM4 C
  rw [cylinderIndexedConfiguration_eq_seamClosed] at hg
  constructor
  · simp [hg, FK.ActualConnected, z, periodicEndpoints, Nat.mod_eq_of_lt, hyConn]
  · simp_all [hg, FK.ActualConnected, z, periodicEndpoints, Nat.mod_eq_of_lt]

/-- Union bound over at most N^(2r) bottom/top endpoint choices. -/
theorem cylinderCrossings_probability_le (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (θ : Parameters)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (r : ℕ) (hr : 1 ≤ r) :
    (measure (fullCylinderGraph hN hM) θ (BoundaryCondition.free ∅)
      {C | TorusRC.torusRCSeamClosedCylinderCrossings hN hM r
        (cylinderIndexedConfiguration hN hM hN4 hM4 C)}).toReal ≤
      N^(2*r) *
        Real.sqrt (μ.real (CorrLength.connectionEvent (0,0) (diagonalSite (2*(M-1)))))^(r-1) := by
  let ν := measure (fullCylinderGraph hN hM) θ (BoundaryCondition.free ∅)
  let Z := (Fin r → BottomVertex N M) × (Fin r → TopVertex N M)
  let c := Real.sqrt (μ.real (CorrLength.connectionEvent (0,0) (diagonalSite (2*(M-1)))))
  have hcard : Fintype.card Z ≤ N^(2*r) := by
    simp [Z,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    calc
      _ ≤ N^r*N^r := Nat.mul_le_mul
        (Nat.pow_le_pow_left card_bottomVertex_le r) (Nat.pow_le_pow_left card_topVertex_le r)
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ ν.real (⋃ z : Z, cylinderEndpointEvent hN hM r (by omega) z) :=
      measureReal_mono (cylinderCrossings_subset_endpoint_union hN hM hN4 hM4 r (by omega))
    _ ≤ ∑ z : Z, ν.real (cylinderEndpointEvent hN hM r (by omega) z) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _z : Z, c^(r-1) := by
      apply Finset.sum_le_sum
      intro z _
      exact cylinder_distinctConnections_le hN hM hN4 hM4 θ μ hμ
        (fun n => (periodicEndpoints (by omega) z.1 n).val)
        (fun n => (periodicEndpoints (by omega) z.2 n).val)
        (fun n => (periodicEndpoints (by omega) z.1 n).property)
        (fun n => (periodicEndpoints (by omega) z.2 n).property) r hr
    _ = Fintype.card Z*c^(r-1) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end PottsDiscontinuity.TorusExploration
