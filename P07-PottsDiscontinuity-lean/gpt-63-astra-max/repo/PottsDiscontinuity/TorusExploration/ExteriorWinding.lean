module

public import PottsDiscontinuity.TorusTopology.CylinderCount

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusExploration

open Torus SixVertex Finset TorusTopology
open scoped Classical

variable {N M : ℕ}

/-! Local intersection coefficients for cutting a cylinder along a crossing cluster. -/

/-- Read an actual full-torus indexed chain coefficient. -/
def fullFlowAt (f : OpenDiamondEdge (openRCConfig N M) → ℚ) (v : Fin N × Fin M) : ℚ :=
  f ⟨v,rfl⟩

lemma full_halfFlow_corner (hN : Even N) (hM : Even M)
    (f : OpenDiamondEdge (openRCConfig N M) → ℚ)
    (v : FaceVertex N M true) (p : Port) :
    ribbonHalfFlow hN hM (openRCConfig N M) f (ribbonCornerEquiv hN hM (v,p)) =
      match p with
      | .east => fullFlowAt f v.val
      | .north => fullFlowAt f (nxt v.val.1,v.val.2)
      | .west => -fullFlowAt f (nxt v.val.1,nxt v.val.2)
      | .south => -fullFlowAt f (v.val.1,nxt v.val.2) := by
  cases p <;> simp only [ribbonHalfFlow_raw,ribbonCornerEquiv_val,faceCorner,
    ribbonEndSide,extendDiamondChain,openRCConfig,fullFlowAt,
    Bool.false_eq_true,ite_true,ite_false] <;> rfl

lemma full_primitive_raw (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M))
    (d : DirectedDart (checkerArrows N M)) :
    ribbonCornerPrimitive hN hM (openRCConfig N M) f d =
      match d.val.2 with
      | .east => 0
      | .north => -fullFlowAt f.val (nxt (leftFace d.val).1,(leftFace d.val).2)
      | .west => -fullFlowAt f.val (nxt (leftFace d.val).1,(leftFace d.val).2) +
          fullFlowAt f.val (nxt (leftFace d.val).1,nxt (leftFace d.val).2)
      | .south => fullFlowAt f.val (leftFace d.val) := by
  obtain ⟨⟨v,p⟩,rfl⟩ := (ribbonCornerEquiv hN hM).surjective d
  rw [ribbonCornerPrimitive_corner]
  simp_rw [full_halfFlow_corner]
  cases p <;> simp only [cornerPrimitiveValue,ribbonCornerEquiv_val,faceCorner,leftFace,
    nxt,prv,Equiv.symm_apply_apply,sub_neg_eq_add]

/-- The coefficient only samples the indexed edge immediately below e. -/
theorem full_intersectionCoefficient_eq_below (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M))
    (e : OpenDiamondEdge (openRCConfig N M)) :
    ribbonIntersectionCoefficient hN hM (openRCConfig N M) f e =
      (if checker e.val then -1 else 1) * fullFlowAt f.val (e.val.1,prv e.val.2) := by
  unfold ribbonIntersectionCoefficient
  rw [full_primitive_raw,full_primitive_raw]
  cases hc : checker e.val <;>
    simp only [ribbonEndEquiv_val,ribbonEnd,hc,Bool.false_eq_true,ite_false,ite_true,
      leftFace,fullFlowAt,nxt,prv,Equiv.apply_symm_apply,
      neg_one_mul,one_mul] <;> ring

/-! A seam-band return has zero algebraic intersection with every cycle
avoiding the explored crossing cluster in the cylinder interior. -/

/-- The explicit vertex correction supported on the cylinder's bottom row. -/
def bottomSeamPotential (f : OpenDiamondEdge (openRCConfig N M) → ℚ)
    (v : FaceVertex N M true) : ℚ :=
  if v.val.2.val=0 then fullFlowAt f v.val else 0

lemma full_eastFlow_eq_bottomPotential
    (f : OpenDiamondEdge (openRCConfig N M) → ℚ) (v : FaceVertex N M true)
    (hf : ∀ p : Port, (faceCorner v.val p).1.2.val ≠ 0 →
      fullFlowAt f (faceCorner v.val p).1=0) :
    fullFlowAt f v.val=bottomSeamPotential f v := by
  by_cases hy : v.val.2.val=0
  · simp [bottomSeamPotential,hy]
  · simpa [bottomSeamPotential,hy,faceCorner] using hf .east hy

lemma full_northFlow_eq_neg_bottomPotential (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M)) (v : FaceVertex N M true)
    (hf : ∀ p : Port, (faceCorner v.val p).1.2.val ≠ 0 →
      fullFlowAt f.val (faceCorner v.val p).1=0)
    (hnxt : (nxt v.val.2).val ≠ 0) :
    -fullFlowAt f.val (nxt v.val.1,v.val.2)=bottomSeamPotential f.val v := by
  by_cases hy : v.val.2.val=0
  · have hw := hf .west hnxt
    have hs := hf .south hnxt
    have hc := sum_ribbonHalfFlow_corners hN hM (openRCConfig N M) f v
    rw [sum_port] at hc
    simp only [full_halfFlow_corner] at hc
    change fullFlowAt f.val (nxt v.val.1,nxt v.val.2)=0 at hw
    change fullFlowAt f.val (v.val.1,nxt v.val.2)=0 at hs
    simp only [bottomSeamPotential,hy,ite_true]; linarith
  · have hh := hf .north hy
    simp only [faceCorner] at hh
    simp only [bottomSeamPotential,hy,ite_false,hh,neg_zero]

lemma full_intersectionCoefficient_eq_bottomCoboundary
    (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M))
    (e : OpenDiamondEdge (openRCConfig N M)) (he : e.val.2.val ≠ 0)
    (hf : ∀ b : Bool, ∀ p : Port,
      (faceCorner (faceEndpoint hN hM true e.val b).val p).1.2.val ≠ 0 →
      fullFlowAt f.val (faceCorner (faceEndpoint hN hM true e.val b).val p).1=0) :
    ribbonIntersectionCoefficient hN hM (openRCConfig N M) f e =
      diamondCoboundary hN hM (openRCConfig N M) (bottomSeamPotential f.val) e := by
  have hyf : (faceEndpoint hN hM true e.val false).val.2.val ≠ 0 := by
    cases hc : checker e.val <;>
      simpa only [faceEndpoint,faceEndpointRaw,hc,Bool.false_eq_true,ite_true,ite_false] using he
  have hyt : nxt (faceEndpoint hN hM true e.val true).val.2=e.val.2 := by
    cases hc : checker e.val <;>
      simp only [faceEndpoint,faceEndpointRaw,hc,Bool.false_eq_true,ite_true,ite_false,
        nxt,prv,Equiv.apply_symm_apply]
  rw [full_intersectionCoefficient_eq_below,diamondCoboundary_apply]
  simp only [bottomSeamPotential,hyf,ite_false,sub_zero]
  cases hc : checker e.val
  · simpa [bottomSeamPotential, hc, faceEndpoint, faceEndpointRaw, Bool.false_eq_true] using
    full_eastFlow_eq_bottomPotential f.val
      (faceEndpoint hN hM true e.val true) (hf true)
  · simpa only [bottomSeamPotential,hc,ite_true,neg_one_mul,faceEndpoint,faceEndpointRaw,hc,
      Bool.false_eq_true,ite_true,ite_false,nxt,prv,Equiv.apply_symm_apply] using
        full_northFlow_eq_neg_bottomPotential hN hM f
          (faceEndpoint hN hM true e.val true) (hf true) (by omega)

/-- A conserved cylinder cycle outside the nonseam support of f has zero
intersection with f, even if the seam return touches boundary vertices. -/
theorem cylinder_exterior_intersection_zero
    (hN : Even N) (hM : Even M)
    (f g : diamondCycleSpace hN hM (openRCConfig N M))
    (hg : ∀ e : OpenDiamondEdge (openRCConfig N M), g.val e ≠ 0 →
      e.val.2.val ≠ 0 ∧ ∀ b : Bool, ∀ p : Port,
        (faceCorner (faceEndpoint hN hM true e.val b).val p).1.2.val ≠ 0 →
        fullFlowAt f.val (faceCorner (faceEndpoint hN hM true e.val b).val p).1=0) :
    ribbonIntersection hN hM (openRCConfig N M) f g=0 := by
  have heq : ribbonIntersection hN hM (openRCConfig N M) f g =
      ∑ e, diamondCoboundary hN hM (openRCConfig N M) (bottomSeamPotential f.val) e*g.val e := by
    apply Finset.sum_congr rfl
    intro e he
    by_cases hz : g.val e=0
    · simp [hz]
    · rw [full_intersectionCoefficient_eq_bottomCoboundary hN hM f e (hg e hz).1 (hg e hz).2]
  rw [heq]
  have hp := diamondBoundary_pairing hN hM (openRCConfig N M) (bottomSeamPotential f.val) g.val
  rw [g.property] at hp
  simpa [Pi.zero_apply,mul_zero,Finset.sum_const_zero] using hp.symm

/-! The seam band is one connected cycle through the bottom and top rows.
It supplies a return chain outside the seam-closed cylinder's interior. -/

/-- Precisely the indexed seam edges, with every other edge closed. -/
def seamOnlyConfig (N M : ℕ) : RCConfig N M := fun e => decide (e.2.val=0)

/-- The seam boundary vertex in column i; bottom and top alternate. -/
def seamCycleVertex (hN : Even N) (hM : Even M) (hMp : 0 < M) (i : Fin N) :
    FaceVertex N M true :=
  if checker (i,⟨0,hMp⟩) then
    faceEndpoint hN hM true (i,⟨0,hMp⟩) false
  else faceEndpoint hN hM true (i,⟨0,hMp⟩) true

lemma seamCycleVertex_reachable_prv (hN : Even N) (hM : Even M) (hMp : 0 < M) (i : Fin N) :
    (diamondOpenGraph hN hM true (seamOnlyConfig N M)).Reachable
      (seamCycleVertex hN hM hMp i) (seamCycleVertex hN hM hMp (prv i)) := by
  have hh := diamond_endpoints_reachable hN hM (seamOnlyConfig N M) (i,⟨0,hMp⟩)
    rfl
  have hpc := checker_prv_x hN i ⟨0,hMp⟩
  cases hc : checker (i,⟨0,hMp⟩)
  · have hp : checker (prv i,⟨0,hMp⟩)=true := by simp_all
    simpa only [seamCycleVertex,hc,hp,faceEndpoint,faceEndpointRaw,Bool.false_eq_true,ite_true,ite_false] using hh.symm
  · simp_all [seamCycleVertex, hc, faceEndpoint, faceEndpointRaw, Bool.false_eq_true]

lemma seamCycleVertex_reachable (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (i j : Fin N) :
    (diamondOpenGraph hN hM true (seamOnlyConfig N M)).Reachable
      (seamCycleVertex hN hM hMp i) (seamCycleVertex hN hM hMp j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNp.ne'
  have hroot (i : Fin (n+1)) :
      (diamondOpenGraph hN hM true (seamOnlyConfig (n+1) M)).Reachable
        (seamCycleVertex hN hM hMp i) (seamCycleVertex hN hM hMp 0) := by
    induction i using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      have hp : prv i.succ=i.castSucc := by
        apply Fin.ext
        rw [prv_val_of_pos i.succ (by simp)]
        simp
      have hs := seamCycleVertex_reachable_prv hN hM hMp i.succ
      rw [hp] at hs
      exact hs.trans ih
  exact (hroot i).trans (hroot j).symm

lemma seamCycleVertex_eq_bottom (hN : Even N) (hM : Even M) (hMp : 0 < M)
    (u : FaceVertex N M true) (hu : u.val.2.val=0) :
    seamCycleVertex hN hM hMp u.val.1=u := by
  grind [seamCycleVertex, faceEndpoint, faceEndpointRaw]

lemma seamCycleVertex_eq_top (hN : Even N) (hM : Even M) (hMp : 0 < M)
    (u : FaceVertex N M true) (hu : u.val.2.val+1=M) :
    seamCycleVertex hN hM hMp u.val.1=u := by
  have hy : u.val.2=prv ⟨0,hMp⟩ := by
    grind [Fin.ext, prv_val_zero]
  grind [seamCycleVertex, faceEndpoint, faceEndpointRaw, checker_prv_y, Prod.ext]

/-- Every top vertex can return to any bottom vertex using only seam edges. -/
theorem top_bottom_seam_reachable (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (u v : FaceVertex N M true)
    (hu : u.val.2.val=0) (hv : v.val.2.val+1=M) :
    (diamondOpenGraph hN hM true (seamOnlyConfig N M)).Reachable v u := by
  simpa [seamCycleVertex_eq_bottom hN hM hMp u hu,
    seamCycleVertex_eq_top hN hM hMp v hv] using
      seamCycleVertex_reachable hN hM hNp hMp v.val.1 u.val.1

/-! Closing an indexed cylinder path through the seam band. -/

/-- Extension by zero preserves the entire boundary, also for nonclosed chains. -/
theorem boundary_fullChainExtension (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ) :
    diamondBoundary hN hM (openRCConfig N M) (fullDiamondChainExtension A f) =
      diamondBoundary hN hM A f := by
  funext v
  have h := sum_ribbonHalfFlow_corners_eq_neg_boundary hN hM (openRCConfig N M)
    (fullDiamondChainExtension A f) v
  simp_rw [ribbonHalfFlow_fullExtension] at h
  rw [sum_ribbonHalfFlow_corners_eq_neg_boundary] at h
  exact neg_injective h.symm

/-- A path and any reverse-endpoint path, in possibly different edge sets,
produce a genuine conserved full-torus chain. -/
def closedWalkPair (hN : Even N) (hM : Even M)
    {A B : RCConfig N M} {u v : FaceVertex N M true}
    (p : IndexedWalk hN hM A u v) (s : IndexedWalk hN hM B v u) :
    diamondCycleSpace hN hM (openRCConfig N M) :=
  ⟨fullDiamondChainExtension A p.chain + fullDiamondChainExtension B s.chain, by
    change _ = 0
    rw [map_add,boundary_fullChainExtension,boundary_fullChainExtension,
      IndexedWalk.boundary_chain,IndexedWalk.boundary_chain]
    ext w
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply]
    ring⟩

/-- Every bottom-to-top cylinder path admits a conserved closure using only
seam edges for its return. -/
theorem exists_seamClosure (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) {A : RCConfig N M}
    {u v : FaceVertex N M true} (hu : u.val.2.val=0) (hv : v.val.2.val+1=M)
    (p : IndexedWalk hN hM A u v) :
    ∃ s : IndexedWalk hN hM (seamOnlyConfig N M) v u,
      (closedWalkPair hN hM p s).val =
        fullDiamondChainExtension A p.chain +
          fullDiamondChainExtension (seamOnlyConfig N M) s.chain := by
  obtain ⟨s⟩ := exists_indexedWalk_of_reachable hN hM _
    (top_bottom_seam_reachable hN hM hNp hMp u v hu hv)
  solve_by_elim

/-! The closure of a bottom-to-top cylinder path winds once vertically. -/

lemma windingY_fullChainExtension (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ) :
    diamondWindingY (openRCConfig N M) (fullDiamondChainExtension A f) =
      diamondWindingY A f := sum_fullDiamondChainExtension A f diamondSeamCrossY

lemma windingY_seamClosed (A : RCConfig N M)
    (f : OpenDiamondEdge (TorusRC.torusRCSeamClosed A) → ℚ) :
    diamondWindingY (TorusRC.torusRCSeamClosed A) f = 0 := by
  apply sum_eq_zero
  intro e _
  have he : e.val.2.val ≠ 0 := by
    intro h
    have := e.property
    simp [TorusRC.torusRCSeamClosed,h] at this
  simp [diamondSeamCrossY,he]

lemma seamOnly_row (e : OpenDiamondEdge (seamOnlyConfig N M)) : e.val.2.val=0 := by
  simpa [seamOnlyConfig] using e.property

/-- A seam-only return from the top to the bottom has signed winding one. -/
theorem seamReturn_windingY (hN : Even N) (hM : Even M) (hMlarge : 1 < M)
    {u v : FaceVertex N M true} (hu : u.val.2.val=0) (hv : v.val.2.val+1=M)
    (s : IndexedWalk hN hM (seamOnlyConfig N M) v u) :
    diamondWindingY (seamOnlyConfig N M) s.chain = 1 := by
  have hb := diamondBoundary_pairing hN hM (seamOnlyConfig N M)
    (fun w => w.val.2.val) s.chain
  rw [IndexedWalk.boundary_chain] at hb
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,Pi.single_apply,mul_ite,mul_one,
    mul_zero,sum_ite_eq',mem_univ,ite_true] at hb
  have hc (e : OpenDiamondEdge (seamOnlyConfig N M)) :
      diamondCoboundary hN hM (seamOnlyConfig N M) (fun w => w.val.2.val) e =
        M-1 := by
    rw [diamondCoordinateY_coboundary]
    simp [diamondSeamCrossY, seamOnly_row] <;> ring
  simp_rw [hc] at hb
  rw [← mul_sum] at hb
  have hyv : (v.val.2.val : ℚ)+1=M := by exact_mod_cast hv
  have hMu : (M : ℚ)-1 ≠ 0 := by exact_mod_cast (show (M : ℤ)-1 ≠ 0 by omega)
  have hs : ∑ e, s.chain e = -1 := by
    rw [hu,Nat.cast_zero] at hb
    grind
  unfold diamondWindingY
  simp_rw [diamondSeamCrossY,seamOnly_row,ite_true,neg_one_mul]
  rw [sum_neg_distrib,hs]
  norm_num

/-- The closed chain winds once, independently of the horizontal meander of
both the cylinder path and the seam return. -/
theorem closedWalkPair_windingY (hN : Even N) (hM : Even M) (hMlarge : 1 < M)
    {A : RCConfig N M} {u v : FaceVertex N M true}
    (hu : u.val.2.val=0) (hv : v.val.2.val+1=M)
    (p : IndexedWalk hN hM (TorusRC.torusRCSeamClosed A) u v)
    (s : IndexedWalk hN hM (seamOnlyConfig N M) v u) :
    diamondWindingY (openRCConfig N M) (closedWalkPair hN hM p s).val = 1 := by
  change ∑ e : OpenDiamondEdge (openRCConfig N M), diamondSeamCrossY e.val *
    (fullDiamondChainExtension _ p.chain e + fullDiamondChainExtension _ s.chain e) = 1
  simp_rw [mul_add]
  rw [sum_add_distrib]
  change diamondWindingY _ (fullDiamondChainExtension _ p.chain) +
    diamondWindingY _ (fullDiamondChainExtension _ s.chain) = 1
  simp [windingY_fullChainExtension, windingY_seamClosed, seamReturn_windingY hN hM hMlarge hu hv s, zero_add]

/-! Removing an entire actual cluster from an indexed configuration. -/

lemma corner_edgeCluster (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (v : FaceVertex N M true) (p : Port)
    (he : A (faceCorner v.val p).1 = true) :
    diamondEdgeCluster hN hM A ⟨(faceCorner v.val p).1,he⟩ =
      (diamondOpenGraph hN hM true A).connectedComponentMk v := by
  obtain ⟨⟨w,b⟩,hd⟩ := (ribbonEndEquiv hN hM).surjective (ribbonCornerEquiv hN hM (v,p))
  have hw : w = (faceCorner v.val p).1 := by
    have hh := congrArg (fun x : DirectedDart (checkerArrows N M) => x.val.1) hd
    assumption
  subst w
  have hh := ribbonCornerCluster_end hN hM A ⟨(faceCorner v.val p).1,he⟩ b
  rw [hd] at hh
  exact hh.symm.trans (ribbonCornerCluster_corner hN hM A v p)

/-- An indexed path's extended chain vanishes on every corner at a vertex
outside its starting cluster. -/
lemma path_extension_zero_at_exterior (hN : Even N) (hM : Even M)
    {A : RCConfig N M} {u v : FaceVertex N M true}
    (p : IndexedWalk hN hM A u v) (w : FaceVertex N M true)
    (hw : (diamondOpenGraph hN hM true A).connectedComponentMk w ≠
      (diamondOpenGraph hN hM true A).connectedComponentMk u) (c : Port) :
    fullDiamondChainExtension A p.chain ⟨(faceCorner w.val c).1,rfl⟩ = 0 := by
  change extendDiamondChain A p.chain _ = 0
  cases he : A (faceCorner w.val c).1 with
  | false => apply extendDiamondChain_closed <;> assumption
  | true =>
    rw [extendDiamondChain_open A _ _ he]
    apply p.chain_supported
    rwa [corner_edgeCluster]

/-! A bottom-to-top cluster cuts every horizontal winding cycle of its
cylinder complement. No assertion about disjointness of the seam return is used. -/

lemma seamClosure_zero_at_exterior (hN : Even N) (hM : Even M)
    {A : RCConfig N M} {u v : FaceVertex N M true}
    (p : IndexedWalk hN hM (TorusRC.torusRCSeamClosed A) u v)
    (s : IndexedWalk hN hM (seamOnlyConfig N M) v u)
    (w : FaceVertex N M true)
    (hw : (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).connectedComponentMk w ≠
      (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).connectedComponentMk u)
    (c : Port) (hc : (faceCorner w.val c).1.2.val ≠ 0) :
    fullFlowAt (closedWalkPair hN hM p s).val (faceCorner w.val c).1 = 0 := by
  have hs : seamOnlyConfig N M (faceCorner w.val c).1 = false := by
    simp [seamOnlyConfig, hc, decide_false]
  change fullDiamondChainExtension _ p.chain _ + fullDiamondChainExtension _ s.chain _ = 0
  rw [path_extension_zero_at_exterior hN hM p w hw c]
  change 0 + extendDiamondChain (seamOnlyConfig N M) s.chain _ = 0
  simp_all

/-- Every conserved indexed cycle outside a bottom-to-top cylinder cluster has
zero horizontal winding. This is the topological input for unrolling the region. -/
theorem cylinderExterior_windingX_zero (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMlarge : 1 < M) {A : RCConfig N M}
    {u v : FaceVertex N M true} (hu : u.val.2.val=0) (hv : v.val.2.val+1=M)
    (hp : (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).Reachable u v)
    (D : RCConfig N M)
    (hD : ∀ e : OpenDiamondEdge D, e.val.2.val ≠ 0 ∧ ∀ b : Bool,
      (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).connectedComponentMk
        (faceEndpoint hN hM true e.val b) ≠
          (diamondOpenGraph hN hM true (TorusRC.torusRCSeamClosed A)).connectedComponentMk u)
    (g : diamondCycleSpace hN hM D) :
    diamondWindingX D g.val = 0 := by
  obtain ⟨p⟩ := exists_indexedWalk_of_reachable hN hM (TorusRC.torusRCSeamClosed A) hp
  obtain ⟨s,_⟩ := exists_seamClosure hN hM hNp (by omega) hu hv p
  let f := closedWalkPair hN hM p s
  let G := fullDiamondCycleExtension hN hM D g
  have hi : ribbonIntersection hN hM (openRCConfig N M) f G = 0 := by
    apply cylinder_exterior_intersection_zero
    intro e he
    have hed : D e.val = true := by
      cases hd : D e.val with
      | true => rfl
      | false =>
        apply False.elim
        apply he
        apply extendDiamondChain_closed <;> assumption
    let d : OpenDiamondEdge D := ⟨e.val,hed⟩
    refine ⟨(hD d).1,?_⟩
    intro b c hc
    exact seamClosure_zero_at_exterior hN hM p s _
      ((hD d).2 b) c hc
  have hGy : diamondWindingY (openRCConfig N M) G.val = 0 := by
    rw [show G.val = fullDiamondChainExtension D g.val from rfl,windingY_fullChainExtension]
    apply sum_eq_zero
    simp [*, diamondSeamCrossY]
  have hd := ribbonIntersection_mul_area hN hM hNp (by omega) f G
  rw [hi,← diamondWindingX_mul_period,
    ← diamondWindingY_mul_period,
    ← diamondWindingY_mul_period,
    ← diamondWindingX_mul_period,hGy,closedWalkPair_windingY hN hM hMlarge hu hv p s] at hd
  have hz : M*N*diamondWindingX (openRCConfig N M) G.val = 0 := by
    simpa [mul_assoc] using hd.symm
  have hGx := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by positivity) (by positivity))
  unfold diamondWindingX; rw [← sum_fullDiamondChainExtension]; exact hGx

end PottsDiscontinuity.TorusExploration
