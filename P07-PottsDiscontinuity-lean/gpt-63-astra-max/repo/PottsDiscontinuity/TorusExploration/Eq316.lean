module

public import PottsDiscontinuity.TorusRC.LowerEstimate
public import PottsDiscontinuity.TorusExploration.CylinderUnionBound

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusExploration

open FK.FiniteProbability FK Torus TorusRC MeasureTheory CorrLength Filter Topology SixVertex
open scoped Classical

section

variable {α : Type*} [Fintype α]

/-! A joint event is bounded by its genuine conditional probability. -/

lemma pmf_le_filter_of_mem (p : PMF α) (T : Set α)
    (hT : ∃ a ∈ T, a ∈ p.support) (a : α) (ha : a ∈ T) : p a ≤ p.filter T hT a := by
  rw [PMF.filter_apply,Set.indicator_of_mem ha]
  have hden : ∑' b, T.indicator p b ≤ 1 := by
    rw [← p.tsum_coe]
    apply ENNReal.tsum_le_tsum
    intro b
    by_cases hb : b ∈ T <;> simp [hb]
  have hinv : 1 ≤ (∑' b, T.indicator p b)⁻¹ := by
    simpa using ENNReal.inv_le_inv.mpr hden
  simpa [mul_one] using mul_le_mul' (le_refl (p a)) hinv

/-- No independence is asserted: conditioning divides by a probability ≤1. -/
theorem joint_expectation_le_filter (p : PMF α) (T E : Set α)
    (hT : ∃ a ∈ T, a ∈ p.support) :
    expectation p ((T ∩ E).indicator fun _ => 1) ≤
      expectation (p.filter T hT) (E.indicator fun _ => 1) := by
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a ∈ T
  · by_cases he : a ∈ E
    · simp only [Set.indicator_of_mem (show a ∈ T ∩ E from ⟨ha,he⟩),Set.indicator_of_mem he,mul_one]
      exact ENNReal.toReal_mono ((p.filter T hT).apply_ne_top a) (pmf_le_filter_of_mem p T hT a ha)
    · simp [he]
  · simp_all

end

section

variable {V : Type*} [Finite V] {G H : SimpleGraph V}

/-! Closing all edges outside a subgraph leaves its exact free FK law. -/

local instance closedSubgraphLargeEdgeFintype : Fintype H.edgeSet := Fintype.ofFinite _
local instance closedSubgraphLargeEdgeDecidableEq : DecidableEq H.edgeSet := Classical.decEq _

/-- The exact state in which every removed original edge is closed. -/
def closedSubgraphRecord (G H : SimpleGraph V) : RemovedConfiguration H (subgraphRemovedEdges G H) :=
  ⟨∅,Finset.empty_subset _⟩

/-- Read the original subgraph configuration from the full remaining coordinates. -/
def subgraphRemainderRead (hGH : G ≤ H) (C : Configuration H) : Configuration G :=
  (subgraphRemainingConfigurationEquiv hGH).symm
    (configurationSplitEquiv H (subgraphRemovedEdges G H) C).1

/-- The conditional law is exactly free, since all frozen open-edge sets are empty. -/
theorem filter_closedSubgraph_map (hGH : G ≤ H) (θ : Parameters) :
    ((law H θ (BoundaryCondition.free ∅)).filter
      (frozenStateEvent (subgraphRemovedEdges G H) (closedSubgraphRecord G H))
      (frozenStateEvent_support θ (BoundaryCondition.free ∅)
        (subgraphRemovedEdges G H) (closedSubgraphRecord G H))).map (subgraphRemainderRead hGH) =
      law G θ (BoundaryCondition.free ∅) := by
  let R := subgraphRemovedEdges G H
  let K := closedSubgraphRecord G H
  let P := (law H θ (BoundaryCondition.free ∅)).filter
    (frozenStateEvent R K) (frozenStateEvent_support θ (BoundaryCondition.free ∅) R K)
  have he : P.map (subgraphRemainderRead hGH) =
      (P.map (fun C => (configurationSplitEquiv H R C).1)).map
        (subgraphRemainingConfigurationEquiv hGH).symm := by
    rw [PMF.map_comp]
    rfl
  rw [he,law_filter_frozen_map_remaining,
    ← law_subgraphRemaining_map hGH θ (frozenBoundary (BoundaryCondition.free ∅) K.val),PMF.map_comp]
  have hid : (subgraphRemainingConfigurationEquiv hGH).symm ∘
      subgraphRemainingConfigurationEquiv hGH = id := by simp
  rw [hid,PMF.map_id]
  apply law_eq_of_boundary_partition_eq
  exact componentSetoid_empty ..

lemma closedSubgraph_reconstruct (hGH : G ≤ H) (C : Configuration H)
    (hC : C ∈ frozenStateEvent (subgraphRemovedEdges G H) (closedSubgraphRecord G H)) :
    subgraphConfigurationEmbedding hGH (subgraphRemainderRead hGH C) = C := by
  have he := congrArg Subtype.val ((subgraphRemainingConfigurationEquiv hGH).apply_symm_apply
    (configurationSplitEquiv H (subgraphRemovedEdges G H) C).1)
  change subgraphConfigurationEmbedding hGH (subgraphRemainderRead hGH C) =
    C \ subgraphRemovedEdges G H at he
  simp_all [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_iff_inter_eq_empty.2 hC)]

/-- The full-law probability of a subgraph event with all other edges closed
is at most its exact free subgraph probability. -/
theorem closedSubgraph_joint_le (hGH : G ≤ H) (θ : Parameters) (E : Set (Configuration G)) :
    FK.FiniteProbability.expectation (law H θ (BoundaryCondition.free ∅))
      ((frozenStateEvent (subgraphRemovedEdges G H) (closedSubgraphRecord G H) ∩
        subgraphRemainderRead hGH ⁻¹' E).indicator fun _ => 1) ≤
      FK.FiniteProbability.expectation (law G θ (BoundaryCondition.free ∅))
        (E.indicator fun _ => 1) := by
  have h := joint_expectation_le_filter (law H θ (BoundaryCondition.free ∅))
    (frozenStateEvent (subgraphRemovedEdges G H) (closedSubgraphRecord G H))
    (subgraphRemainderRead hGH ⁻¹' E)
    (frozenStateEvent_support θ (BoundaryCondition.free ∅) _ _)
  refine h.trans_eq ?_
  change FK.FiniteProbability.expectation
    ((law H θ (BoundaryCondition.free ∅)).filter
      (frozenStateEvent (subgraphRemovedEdges G H) (closedSubgraphRecord G H)) _)
    (fun C => E.indicator (fun _ => 1) (subgraphRemainderRead hGH C)) = _
  rw [← FK.FiniteProbability.expectation_map,filter_closedSubgraph_map]

end

section

variable {N M : ℕ}
attribute [local instance] configurationMeasurableSpace

/-! The torus joint seam-closed event is bounded by the exact free cylinder law. -/

lemma torusSeamClosed_mem_record (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hMp : 0 < M) (A : RCConfig N M)
    (hA : A ∈ torusRCSeamRowClosed hMp) :
    torusRCConfigurationEquiv hN hM hN4 hM4 A ∈
      frozenStateEvent (subgraphRemovedEdges (fullCylinderGraph hN hM) (fullDiamondGraph hN hM))
        (closedSubgraphRecord (fullCylinderGraph hN hM) (fullDiamondGraph hN hM)) := by
  let : DecidableEq (fullDiamondGraph hN hM).edgeSet := Classical.decEq _
  apply Finset.eq_empty_iff_forall_notMem.2
  intro e he
  obtain ⟨heA,heR⟩ := Finset.mem_inter.1 he
  obtain ⟨d,hd⟩ := (torusIndexedEdgeEquiv hN hM hN4 hM4).surjective e
  have hdA : A d=true := by
    apply (mem_torusRCConfigurationEquiv hN hM hN4 hM4 A d).1
    change torusIndexedEdgeEquiv hN hM hN4 hM4 d ∈ _
    grind
  have hrow : d.2.val ≠ 0 := by
    intro hz
    have hc := hA d.1
    grind
  apply (mem_subgraphRemovedEdges e).1 heR
  rw [← hd]
  exact (indexedEdge_mem_cylinder_iff hN hM hN4 hM4 d).2 hrow

/-- No cylindrical comparison premise remains: closing the seam under the
periodic law induces precisely free boundary conditions on the cut graph. -/
theorem torus_seam_joint_le_cylinder (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hMp : 0 < M) (q : Set.Ici 1) (r : ℕ) :
    torusRCProbability hN hM q
      (torusRCSeamClosedCrossingEvent hN hM r ∩ torusRCSeamRowClosed hMp) ≤
    (measure (fullCylinderGraph hN hM) (torusRCBridgeParameters q) (BoundaryCondition.free ∅)
      {C | torusRCSeamClosedCylinderCrossings hN hM r
        (cylinderIndexedConfiguration hN hM hN4 hM4 C)}).toReal := by
  let G := fullCylinderGraph hN hM
  let H := fullDiamondGraph hN hM
  let hGH := fullCylinderGraph_le_full hN hM
  rw [torusRCProbability_eq_fk_image]
  have hsub : torusRCConfigurationEquiv hN hM hN4 hM4 ''
      (torusRCSeamClosedCrossingEvent hN hM r ∩ torusRCSeamRowClosed hMp) ⊆
        frozenStateEvent (subgraphRemovedEdges G H) (closedSubgraphRecord G H) ∩ subgraphRemainderRead hGH ⁻¹' {C | torusRCSeamClosedCylinderCrossings hN hM r
          (cylinderIndexedConfiguration hN hM hN4 hM4 C)} := by
    rintro C ⟨A,⟨hcross,hclosed⟩,rfl⟩
    have hT := torusSeamClosed_mem_record hN hM hN4 hM4 hMp A hclosed
    refine ⟨hT,?_⟩
    have hidx : cylinderIndexedConfiguration hN hM hN4 hM4
        (subgraphRemainderRead hGH (torusRCConfigurationEquiv hN hM hN4 hM4 A)) = A := by
      simp [cylinderIndexedConfiguration, closedSubgraph_reconstruct hGH _ hT]
    change torusRCSeamClosedCylinderCrossings hN hM r _
    rw [hidx]
    have hseam : torusRCSeamClosed A=A := by
      funext e
      by_cases hz : e.2.val=0
      · have hy : e.2=⟨0,hMp⟩ := Fin.ext hz
        simp [torusRCSeamClosed,hz,ite_true]
        simpa [← hy,Prod.eta] using (hclosed e.1).symm
      · simp [torusRCSeamClosed,hz]
    change torusRCSeamClosedCylinderCrossings hN hM r (torusRCSeamClosed A) at hcross
    rwa [hseam] at hcross
  refine (measureReal_mono hsub).trans ?_
  rw [Measure.real_def,fk_measureReal_eq_expectation,fk_measureReal_eq_expectation]
  exact closedSubgraph_joint_le ..

end

section

variable {N M : ℕ}

/-! The complete finite-volume upper estimate underlying (3.16). -/

/-- Finite energy, topology, exact conditional FK exploration, reflection,
and the endpoint union bound give the full torus tail estimate. -/
theorem windingTail_probability_le (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 0 μ)
    (r : ℕ) (hr : 1 ≤ r) :
    torusRCProbability hN hM q (torusRCVerticalTail hN hM ⟨0,by omega⟩ r) ≤
      (N^(2*r)/(1-(rcCriticalParameter q).val)^N) *
        Real.sqrt (μ.real (CorrLength.connectionEvent (0,0) (diagonalSite (2*(M-1)))))^(r-1) := by
  have hc := torusRCVerticalTail_close_seam_le_unconditional hN hM (by omega) q r
  have hs := torus_seam_joint_le_cylinder hN hM hN4 hM4 (by omega) q r
  have hb := cylinderCrossings_probability_le hN hM hN4 hM4 (torusRCBridgeParameters q) μ
    (by assumption) r hr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos (sub_pos.2 (criticalParameter_lt_one q)) N)).2
  linarith

end

/-! Numerical passage from the finite cylinder estimate to the height limsup. -/

lemma positiveEvenPeriod_tendsto : Tendsto positiveEvenPeriod atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k] with m hm
  dsimp [positiveEvenPeriod]
  omega

lemma shiftedDiagonalIndex_tendsto :
    Tendsto (fun m => 2*(positiveEvenPeriod m-1)) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k] with m hm
  dsimp [positiveEvenPeriod]
  omega

/-- The factor two in diagonalSite's frozen indexing is exactly canceled by
reflection's square root. -/
theorem log_sqrt_diagonal_rate (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) (ξ : ℝ)
    (hRate : Tendsto (fun n => -Real.log (D n)/n) atTop (𝓝 ξ)) :
    Tendsto (fun m => Real.log (Real.sqrt (D (2*(positiveEvenPeriod m-1)))) /
      positiveEvenPeriod m) atTop (𝓝 (-ξ)) := by
  have hinv : Tendsto (fun m => 1/(positiveEvenPeriod m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp positiveEvenPeriod_tendsto
  have hratio : Tendsto (fun m => (2*(positiveEvenPeriod m-1) : ℕ)/
      (2*(positiveEvenPeriod m : ℝ))) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := 1)).sub hinv
    simp [sub_zero] at h
    apply h.congr'
    filter_upwards [] with m
    have hm : 1 ≤ positiveEvenPeriod m := by dsimp [positiveEvenPeriod]; omega
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hm,Nat.cast_one]; field_simp
  have h := (hRate.comp shiftedDiagonalIndex_tendsto).neg.mul hratio
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [] with m
  simp only [Function.comp_apply]
  rw [Real.log_sqrt (hD _)]
  have hi : 0 < 2*(positiveEvenPeriod m-1) := by dsimp [positiveEvenPeriod]; omega
  field_simp

end PottsDiscontinuity.TorusExploration
