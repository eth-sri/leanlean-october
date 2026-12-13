module

public import PottsDiscontinuity.TorusRC.CollarEdges

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength
open scoped Classical

section

variable {N M : ℕ}

/-! # Lifted boxes wholly inside the right-half interior -/

/-- A box away from the horizontal seam uses only right-half interior edges.
The box may touch either vertical boundary of the right half. -/
theorem liftedBox_edge_rightHalfInterior (hNp : 0 < N) (hMp : 0 < M)
    (c : RotatedVertex) (R : ℕ)
    (hleft : N / 2 ≤ c.val.1 - R) (hright : c.val.1 + R ≤ N)
    (hbottom : 0 < c.val.2 - R) (htop : c.val.2 + R < M)
    {u v : LiftedBoxVertex c R} (huv : (liftedBoxGraph c R).Adj u v) :
    rightHalfInteriorSite (liftedEdgeIndex hNp hMp u.val v.val) := by
  have hux := abs_le.mp u.property.1
  have hvx := abs_le.mp v.property.1
  have huy := abs_le.mp u.property.2
  have hvy := abs_le.mp v.property.2
  have hdist : |u.val.val.1 - v.val.val.1| = 1 := huv.1
  have hne : u.val.val.1 ≠ v.val.val.1 := by
    grind
  have hyval : (liftedEdgeIndex hNp hMp u.val v.val).2.val =
      max u.val.val.2 v.val.val.2 := by
    change ((periodicCoordinate hMp _).val : ℤ) = _
    rw [periodicCoordinate_val, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨?_, by omega⟩
  by_cases hxN : max u.val.val.1 v.val.val.1 = N
  · left
    have hxval := periodicCoordinate_val hNp (max u.val.val.1 v.val.val.1)
    rw [hxN, Int.emod_self] at hxval
    change (periodicCoordinate hNp _).val = 0
    grind
  · right
    have hxval := periodicCoordinate_val hNp (max u.val.val.1 v.val.val.1)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hxval
    change _ < (periodicCoordinate hNp _).val
    omega

/-- The actual embedded native box graph is contained in the graph sampled by
a right-half fiber. No frozen edge is used by this interior box. -/
theorem liftedBoxGraph_map_projection_le_rightHalf (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (c : RotatedVertex) (R : ℕ) (hRN : 2 * R < N) (hRM : 2 * R < M)
    (hleft : N / 2 ≤ c.val.1 - R) (hright : c.val.1 + R ≤ N)
    (hbottom : 0 < c.val.2 - R) (htop : c.val.2 + R < M) :
    (liftedBoxGraph c R).map (liftedBoxProjection hN hM hNp hMp c R hRN hRM) ≤
      FK.edgeRestriction (fullDiamondGraph hN hM)
        (rightHalfFrozenEdges hN hM hN4 hM4) := by
  intro x y hxy
  have hfull := liftedBoxGraph_map_projection_le hN hM hNp hMp c R hRN hRM hxy
  rw [SimpleGraph.map_adj] at hxy
  rcases hxy with ⟨u, v, huv, rfl, rfl⟩
  change ((fullDiamondGraph hN hM).deleteEdges
    (FK.openEdges (fullDiamondGraph hN hM) (rightHalfFrozenEdges hN hM hN4 hM4))).Adj _ _
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨hfull, ?_⟩
  let idx := liftedEdgeIndex hNp hMp u.val v.val
  let e := torusIndexedEdgeEquiv hN hM hN4 hM4 idx
  have hsite : rightHalfInteriorSite idx :=
    liftedBox_edge_rightHalfInterior hNp hMp c R hleft hright hbottom htop huv
  have hnot : e ∉ rightHalfFrozenEdges hN hM hN4 hM4 := by
    aesop
  have hpair : e.val = s(liftedFaceVertex hN hM hNp hMp u.val,
      liftedFaceVertex hN hM hNp hMp v.val) := (liftedFaceEndpoints_eq hN hM hNp hMp u.val v.val huv).symm
  intro hopen
  apply hnot
  apply (FK.coe_mem_openEdges_iff (fullDiamondGraph hN hM)
    (rightHalfFrozenEdges hN hM hN4 hM4) e).mp
  rw [hpair]
  exact hopen

local instance interiorDeletedFintype (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) :
    Fintype (FK.edgeRestriction (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)).edgeSet := Fintype.ofFinite _

local instance interiorRemainingFintype (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) :
    Fintype (FK.RemainingConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)) := Fintype.ofFinite _

/-- An actual connection in the embedded box restriction lifts back to the
prescribed box connection after the exterior state is restored. -/
theorem embeddedBox_connection_lifts (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (c : RotatedVertex) (R : ℕ) (hRN : 2 * R < N) (hRM : 2 * R < M)
    (hleft : N / 2 ≤ c.val.1 - R) (hright : c.val.1 + R ≤ N)
    (hGH : (liftedBoxGraph c R).map
      (liftedBoxProjection hN hM hNp hMp c R hRN hRM) ≤
      FK.edgeRestriction (fullDiamondGraph hN hM) (rightHalfFrozenEdges hN hM hN4 hM4))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))
    (C : FK.Configuration (FK.edgeRestriction (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))) (v : RotatedVertex)
    (hconn : FK.embeddedConfigurationRestriction (liftedBoxGraph c R)
      (FK.edgeRestriction (fullDiamondGraph hN hM) (rightHalfFrozenEdges hN hM hN4 hM4))
      (liftedBoxProjection hN hM hNp hMp c R hRN hRM) hGH C ∈
        liftedBoxFreeConnectionEvent c R c v) :
    liftedBoxConnection hNp hMp
      (rightHalfRestore hN hM hN4 hM4 H
        (FK.edgeRestrictionConfigurationEquiv (fullDiamondGraph hN hM)
          (rightHalfFrozenEdges hN hM hN4 hM4) C))
      (N / 2) N R c v := by
  let D := FK.edgeRestriction (fullDiamondGraph hN hM) (rightHalfFrozenEdges hN hM hN4 hM4)
  let f := liftedBoxProjection hN hM hNp hMp c R hRN hRM
  let A := FK.edgeRestrictionConfigurationEquiv (fullDiamondGraph hN hM)
    (rightHalfFrozenEdges hN hM hN4 hM4) C
  let Cbox := FK.embeddedConfigurationRestriction (liftedBoxGraph c R) D f hGH C
  let F : FK.openGraph (liftedBoxGraph c R) Cbox →g
      liftedStripGraph hNp hMp (rightHalfRestore hN hM hN4 hM4 H A)
        (N / 2) N :=
    { toFun := fun z => z.val
      map_rel' := by
        intro u w huw
        have hlat :=
          FK.openGraph_le (liftedBoxGraph c R) Cbox huw
        rw [FK.openGraph_adj] at huw
        obtain ⟨e, he, heuw⟩ := huw
        let idx := liftedEdgeIndex hNp hMp u.val w.val
        have heA : torusIndexedEdgeEquiv hN hM hN4 hM4 idx ∈ A.val := by
          rw [FK.edgeRestrictionConfigurationEquiv_val]
          exact Finset.mem_map.mpr ⟨_,
            (FK.mem_embeddedConfigurationRestriction (liftedBoxGraph c R) D f hGH C e).mp he, by
            apply Subtype.ext
            rw [FK.edgeRestrictionEdgeEmbedding_coe, FK.embeddedEdgeEmbedding_coe, heuw]
            exact liftedFaceEndpoints_eq hN hM hNp hMp u.val w.val hlat⟩
        have hu := abs_le.mp u.property.1
        have hw := abs_le.mp w.property.1
        exact ⟨hlat, (rightHalfRestore_true_iff hN hM hN4 hM4 H A idx).mpr (Or.inl heA),
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ }
  obtain ⟨hc, hv, p⟩ := hconn
  obtain ⟨p⟩ := p
  refine ⟨p.map F, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.support_map] at hz
  obtain ⟨z', _, rfl⟩ := List.mem_map.mp hz
  exact z'.property

/-- On every right-half fiber, a local box away from the seam has connection
probability at least its native free-box probability. The exterior state is
arbitrary, including every exterior state compatible with B. -/
theorem liftedBoxFreeConnectionProbability_le_free_remaining (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (q : Set.Ici 1) (c : RotatedVertex) (R : ℕ) (v : RotatedVertex)
    (hRN : 2 * R < N) (hRM : 2 * R < M)
    (hleft : N / 2 ≤ c.val.1 - R) (hright : c.val.1 + R ≤ N)
    (hbottom : 0 < c.val.2 - R) (htop : c.val.2 + R < M)
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)) :
    liftedBoxFreeConnectionProbability (torusRCBridgeParameters q) c R c v ≤
      torusRCFiberEventProbability
        (FK.remainingLaw (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
          (FK.BoundaryCondition.free ∅) (rightHalfFrozenEdges hN hM hN4 hM4))
        {A | liftedBoxConnection hNp hMp (rightHalfRestore hN hM hN4 hM4 H A)
          (N / 2) N R c v} := by
  let G := fullDiamondGraph hN hM
  let R₀ := rightHalfFrozenEdges hN hM hN4 hM4
  let D := FK.edgeRestriction G R₀
  let f := liftedBoxProjection hN hM hNp hMp c R hRN hRM
  have hGH := liftedBoxGraph_map_projection_le_rightHalf hN hM hN4 hM4 hNp hMp
    c R hRN hRM hleft hright hbottom htop
  let E :=
    {A | liftedBoxConnection hNp hMp (rightHalfRestore hN hM hN4 hM4 H A)
      (N / 2) N R c v}
  let S := liftedBoxFreeConnectionEvent c R c v
  let ind : FK.Configuration (liftedBoxGraph c R) → ℝ := S.indicator (fun _ => 1)
  have hind0 : ∀ A, 0 ≤ ind A := by
    intro A
    by_cases hA : A ∈ S <;> simp [ind, hA]
  have hind : Monotone ind := by
    intro A B hAB
    by_cases hA : A ∈ S
    · have hB : B ∈ S := liftedBoxFreeConnectionEvent_upper c R c v hAB hA
      simp [ind, hA, hB]
    · simpa [ind, Set.indicator, hA] using hind0 B
  have hcmp := FK.embedded_free_expectation_le (liftedBoxGraph c R) D f hGH
    (torusRCBridgeParameters q) ∅ ∅ ind hind0 hind
  have hdom : FK.FiniteProbability.expectation (FK.law D (torusRCBridgeParameters q)
      (FK.BoundaryCondition.free ∅))
      (fun C => ind (FK.embeddedConfigurationRestriction (liftedBoxGraph c R) D f hGH C)) ≤
      FK.FiniteProbability.expectation (FK.remainingLaw G (torusRCBridgeParameters q)
        (FK.BoundaryCondition.free ∅) R₀) (E.indicator (fun _ => 1)) := by
    rw [← FK.law_edgeRestriction_map, FK.FiniteProbability.expectation_map]
    apply FK.FiniteProbability.expectation_mono
    intro C
    by_cases hc : FK.embeddedConfigurationRestriction (liftedBoxGraph c R) D f hGH C ∈ S
    · have he := embeddedBox_connection_lifts hN hM hN4 hM4 hNp hMp c R hRN hRM
        hleft hright hGH H C v hc
      have heE : FK.edgeRestrictionConfigurationEquiv G R₀ C ∈ E := he
      simp [ind, Set.indicator_of_mem hc, Set.indicator_of_mem heE, le_refl]
    · simp [ind, Set.indicator_of_notMem hc]
      by_cases he : FK.edgeRestrictionConfigurationEquiv G R₀ C ∈ E <;>
        simp [Set.indicator, he]
  exact hcmp.trans hdom

end

section

variable {N M : ℕ}

/-! # Products of local free-box bounds on an exact right-half fiber -/

local instance boxProductRemainingFintype (hN : Even N) (hM : Even M)
    (R : FK.Configuration (fullDiamondGraph hN hM)) :
    Fintype (FK.RemainingConfiguration (fullDiamondGraph hN hM) R) := Fintype.ofFinite _

/-- FKG combines all boxes whose lifts avoid the seam. No disjointness of the
boxes is required, and the frozen exterior state is arbitrary. -/
theorem liftedBoxFreeConnectionProbability_prod_le_fiber
    {ι : Type*} [DecidableEq ι] (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (q : Set.Ici 1) (s : Finset ι) (c v : ι → RotatedVertex) (R : ℕ)
    (hRN : 2 * R < N) (hRM : 2 * R < M)
    (hleft : ∀ i ∈ s, N / 2 ≤ (c i).val.1 - R)
    (hright : ∀ i ∈ s, (c i).val.1 + R ≤ N)
    (hbottom : ∀ i ∈ s, 0 < (c i).val.2 - R)
    (htop : ∀ i ∈ s, (c i).val.2 + R < M)
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)) :
    ∏ i ∈ s, liftedBoxFreeConnectionProbability (torusRCBridgeParameters q)
      (c i) R (c i) (v i) ≤
      torusRCFiberEventProbability
        (torusRCFiberLaw hN hM hN4 hM4 q (rightHalfFrozenEdges hN hM hN4 hM4) H)
        {A | ∀ i ∈ s, liftedBoxConnection hNp hMp
          (rightHalfRestore hN hM hN4 hM4 H A) (N / 2) N R (c i) (v i)} := by
  apply torusRCFiberEventProbability_finset_inter_ge_prod
    hN hM hN4 hM4 q (rightHalfFrozenEdges hN hM hN4 hM4) H s
  · intro i A B hAB hA
    exact liftedBoxConnection_mono hNp hMp _ _ R (c i) (v i)
      (rightHalfRestore_mono hN hM hN4 hM4 H hAB) hA
  · intro i _
    let : Fintype (liftedBoxGraph (c i) R).edgeSet := Fintype.ofFinite _
    apply FK.FiniteProbability.expectation_nonneg
    intro A
    by_cases hA : A ∈ liftedBoxFreeConnectionEvent (c i) R (c i) (v i) <;>
      simp [Set.indicator, hA]
  · intro i hi
    exact liftedBoxFreeConnectionProbability_le_free_remaining hN hM hN4 hM4 hNp hMp
      q (c i) R (v i) hRN hRM (hleft i hi) (hright i hi)
      (hbottom i hi) (htop i hi) H

end

/-! # Translation invariance of native lifted free-box probabilities -/

/-- Recenter a lifted lattice point by the displacement d-c. -/
def liftedRecenter (c d z : RotatedVertex) : RotatedVertex :=
  ⟨(z.val.1 - c.val.1 + d.val.1, z.val.2 - c.val.2 + d.val.2), by
    convert (z.property.sub c.property).add d.property using 1; ring⟩

theorem inLiftedBox_recenter_iff (c d z : RotatedVertex) (R : ℕ) :
    inLiftedBox R d (liftedRecenter c d z) ↔ inLiftedBox R c z := by
  simp [inLiftedBox, liftedRecenter]

theorem liftedRecenter_inverse (c d z : RotatedVertex) :
    liftedRecenter d c (liftedRecenter c d z) = z := by
  simp [liftedRecenter]

def liftedBoxRecenterIso (c d : RotatedVertex) (R : ℕ) :
    liftedBoxGraph c R ≃g liftedBoxGraph d R where
  toEquiv :=
    { toFun := fun z => ⟨liftedRecenter c d z.val,
        (inLiftedBox_recenter_iff c d z.val R).mpr z.property⟩
      invFun := fun z => ⟨liftedRecenter d c z.val,
        (inLiftedBox_recenter_iff d c z.val R).mpr z.property⟩
      left_inv := fun z => Subtype.ext (liftedRecenter_inverse c d z.val)
      right_inv := fun z => Subtype.ext (liftedRecenter_inverse d c z.val) }
  map_rel_iff' := by
    intro u v
    change rotatedLattice.Adj (liftedRecenter c d u.val) (liftedRecenter c d v.val) ↔
      _
    have hx : (liftedRecenter c d u.val).val.1 - (liftedRecenter c d v.val).val.1 =
        u.val.val.1 - v.val.val.1 := by dsimp [liftedRecenter]; ring
    have hy : (liftedRecenter c d u.val).val.2 - (liftedRecenter c d v.val).val.2 =
        u.val.val.2 - v.val.val.2 := by dsimp [liftedRecenter]; ring
    change |_| = 1 ∧ |_| = 1 ↔ _
    rw [hx, hy]
    rfl

local instance recenterBoxEdges (c : RotatedVertex) (R : ℕ) :
    Fintype (liftedBoxGraph c R).edgeSet := Fintype.ofFinite _

/-- Recentring transports the exact free law and the sampled connection event. -/
theorem liftedBoxFreeConnectionProbability_recenter (θ : FK.Parameters)
    (c d u v : RotatedVertex) (R : ℕ) :
    liftedBoxFreeConnectionProbability θ d R (liftedRecenter c d u) (liftedRecenter c d v) =
      liftedBoxFreeConnectionProbability θ c R u v := by
  let e := liftedBoxRecenterIso c d R
  have hlaw := FK.law_configurationIso_map θ e (FK.BoundaryCondition.free ∅)
  rw [FK.boundaryConditionIso_free_empty] at hlaw
  unfold liftedBoxFreeConnectionProbability torusRCFiberEventProbability
  rw [← hlaw, FK.FiniteProbability.expectation_map]
  apply congrArg
  funext A
  have hevent : FK.configurationIso e A ∈
      liftedBoxFreeConnectionEvent d R (liftedRecenter c d u) (liftedRecenter c d v) ↔
      A ∈ liftedBoxFreeConnectionEvent c R u v := by
    constructor
    · rintro ⟨hu,hv,hconn⟩
      have hu' := (inLiftedBox_recenter_iff c d u R).mp hu
      have hv' := (inLiftedBox_recenter_iff c d v R).mp hv
      exact ⟨hu',hv', (FK.actualConnected_configurationIso e A ⟨u,hu'⟩ ⟨v,hv'⟩).mp hconn⟩
    · rintro ⟨hu,hv,hconn⟩
      exact ⟨(inLiftedBox_recenter_iff c d u R).mpr hu,
        (inLiftedBox_recenter_iff c d v R).mpr hv,
        (FK.actualConnected_configurationIso e A ⟨u,hu⟩ ⟨v,hv⟩).mpr hconn⟩
  simp [Set.indicator, hevent]

/-- All complete 2n blocks in the source chain have the same native free-box
connection probability, centered at the origin. -/
theorem liftedBoxFreeConnectionProbability_chain (θ : FK.Parameters)
    (x : ℤ) (hx : Even x) (n j R : ℕ) :
    liftedBoxFreeConnectionProbability θ (liftedChainSite x hx n j) R
      (liftedChainSite x hx n j) (liftedChainSite x hx n (j + 1)) =
      liftedBoxFreeConnectionProbability θ rotatedLatticeOrigin R
        rotatedLatticeOrigin (rotatedDiagonalSite n) := by
  have h := liftedBoxFreeConnectionProbability_recenter θ
    (liftedChainSite x hx n j) rotatedLatticeOrigin
    (liftedChainSite x hx n j) (liftedChainSite x hx n (j + 1)) R
  have hc : liftedRecenter (liftedChainSite x hx n j) rotatedLatticeOrigin
      (liftedChainSite x hx n j) = rotatedLatticeOrigin := by
    simp [liftedRecenter]
  have hv : liftedRecenter (liftedChainSite x hx n j) rotatedLatticeOrigin
      (liftedChainSite x hx n (j + 1)) = rotatedDiagonalSite n := by
    ext <;> dsimp [liftedRecenter, liftedChainSite, liftedColumnSite, rotatedLatticeOrigin, rotatedDiagonalSite] <;> ring
  grind

section

variable {N M : ℕ}

/-! # The corrected chain estimate on each barrier-compatible fiber -/

local instance cPrimeFiberEdgeDecidableEq (hN : Even N) (hM : Even M) :
    DecidableEq (fullDiamondGraph hN hM).edgeSet := Classical.decEq _
local instance cPrimeFiberRemaining (hN : Even N) (hM : Even M)
    (F : FK.Configuration (fullDiamondGraph hN hM)) :
    Fintype (FK.RemainingConfiguration (fullDiamondGraph hN hM) F) := Fintype.ofFinite _

def interiorChainIndices (M n R : ℕ) : Finset ℕ :=
  (Finset.range (M / (2 * n))).filter (fun j => R < 2 * n * j ∧ 2 * n * j + R < M)

/-- The finite-energy exponent 2(R+2n) is independent of M. On every exterior
state compatible with B, C-prime is bounded below by this factor times the
product of the free-box connection probabilities for all interior blocks. -/
theorem liftedCPrime_fiber_lower_bound (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (q : Set.Ici 1) (x : ℤ) (hx : Even x) (n R : ℕ)
    (hn : 0 < n) (hnleft : 3 * n ≤ N / 2) (hnR : 2 * n ≤ R)
    (hRN : 2 * R < N) (hRM : 2 * R < M)
    (hleft : (N / 2) ≤ x - R) (hright : x + R ≤ N)
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))
    (hH : H ∈ rightHalfBarrierExterior hN hM hN4 hM4 hNp hMp n) :
    fkOpenEnergy (torusRCBridgeParameters q) ^ (2 * (R + 2 * n)) *
      (∏ j ∈ interiorChainIndices M n R,
        liftedBoxFreeConnectionProbability (torusRCBridgeParameters q)
          (liftedChainSite x hx n j) R (liftedChainSite x hx n j)
          (liftedChainSite x hx n (j + 1))) ≤
      torusRCFiberEventProbability
        (torusRCFiberLaw hN hM hN4 hM4 q (rightHalfFrozenEdges hN hM hN4 hM4) H)
        {A | rightHalfRestore hN hM hN4 hM4 H A ∈
          liftedCPrime hNp hMp (N / 2) N x hx hM n R} := by
  let F := rightHalfFrozenEdges hN hM hN4 hM4
  let y := liftedChainSite x hx n
  let I := interiorChainIndices M n R
  let E : Set (FK.RemainingConfiguration (fullDiamondGraph hN hM) F) :=
    {A | ∀ j ∈ I, liftedBoxConnection hNp hMp
      (rightHalfRestore hN hM hN4 hM4 H A) (N / 2) N R (y j) (y (j + 1))}
  let S := rightHalfRetainedSet hN hM hN4 hM4
    (columnCollarEdges hNp hMp x (R + 2 * n)) (columnCollarEdges_interior hNp hMp x (R + 2 * n)
    (by omega) (by omega))
  have hbox := liftedBoxFreeConnectionProbability_prod_le_fiber hN hM hN4 hM4 hNp hMp q
    I y (fun j => y (j + 1)) R hRN hRM
    (fun _ _ => hleft) (fun _ _ => hright)
    (fun j hj => by
      have hb' : (R : ℤ) < 2 * n * j := by exact_mod_cast (Finset.mem_filter.mp hj).2.1
      positivity)
    (fun j hj => by
      change 2 * (n : ℤ) * j + R < _
      exact_mod_cast (Finset.mem_filter.mp hj).2.2) H
  have hE : IsUpperSet E := by
    intro A B hAB hA j hj
    exact liftedBoxConnection_mono hNp hMp _ _ R (y j) (y (j + 1))
      (rightHalfRestore_mono hN hM hN4 hM4 H hAB) (hA j hj)
  have hcard : S.card ≤ 2 * (R + 2 * n) := by
    rw [rightHalfRetainedSet_card]
    exact columnCollarEdges_card_le ..
  have hc0 := (fkOpenEnergy_pos (torusRCBridgeParameters q)).le
  have hcost := pow_le_pow_of_le_one hc0
    (fkOpenEnergy_le_one (torusRCBridgeParameters q)) hcard
  have hmul := mul_le_mul hcost hbox (by
    apply Finset.prod_nonneg
    intro j _
    exact torusRCFiberEventProbability_nonneg ..) (pow_nonneg hc0 S.card)
  apply (hmul.trans (torusRCFiber_allOpen_inter_ge hN hM hN4 hM4 q F H S E hE)).trans
  apply FK.FiniteProbability.expectation_mono
  intro A
  have hsub : A ∈ ({A | (FK.edgeRestrictionConfigurationEquiv (fullDiamondGraph hN hM)
        F S).val ⊆ A.val} ∩ E) →
      rightHalfRestore hN hM hN4 hM4 H A ∈
        liftedCPrime hNp hMp (N / 2) N x hx hM n R := by
    rintro ⟨hopenA, hEA⟩
    apply liftedCPrime_of_interior_and_collar hNp hMp _ _ x hx hM n R hn hnR
      (by omega) (by omega) _
    · apply columnCollarOpen_of_barrier_and_edges hNp hMp x (R + 2 * n) n
        (by omega) (by omega) hnleft _ ((barrier_rightHalfRestore_iff hN hM hN4 hM4 hNp hMp n hnleft H A _).mpr hH)
      apply rightHalfRetainedSet_open <;> assumption
    · intro j hj hb ht
      exact hEA j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hb, ht⟩)
  by_cases hA : A ∈ ({A | (FK.edgeRestrictionConfigurationEquiv (fullDiamondGraph hN hM)
        F S).val ⊆ A.val} ∩ E)
  · have hC : A ∈ {A | rightHalfRestore hN hM hN4 hM4 H A ∈
        liftedCPrime hNp hMp (N / 2) N x hx hM n R} := hsub hA
    simp only [Set.indicator_of_mem hA, Set.indicator_of_mem hC, le_refl]
  · simp only [Set.indicator_of_notMem hA]
    by_cases hC : rightHalfRestore hN hM hN4 hM4 H A ∈
        liftedCPrime hNp hMp (N / 2) N x hx hM n R <;>
      simp [Set.indicator, hC]

/-! # The corrected conditional chain bound, with a height-independent cost -/

local instance cPrimeEstimateEdgeDecidableEq (hN : Even N) (hM : Even M) :
    DecidableEq (fullDiamondGraph hN hM).edgeSet := Classical.decEq _
local instance cPrimeEstimateRemaining (hN : Even N) (hM : Even M)
    (F : FK.Configuration (fullDiamondGraph hN hM)) :
    Fintype (FK.RemainingConfiguration (fullDiamondGraph hN hM) F) := Fintype.ofFinite _
local instance cPrimeEstimateBoxEdges (c : RotatedVertex) (R : ℕ) :
    Fintype (liftedBoxGraph c R).edgeSet := Fintype.ofFinite _

theorem liftedBoxFreeConnectionProbability_nonneg (θ : FK.Parameters)
    (c : RotatedVertex) (R : ℕ) (u v : RotatedVertex) :
    0 ≤ liftedBoxFreeConnectionProbability θ c R u v :=
  torusRCFiberEventProbability_nonneg _ _

theorem liftedBoxFreeConnectionProbability_le_one (θ : FK.Parameters)
    (c : RotatedVertex) (R : ℕ) (u v : RotatedVertex) :
    liftedBoxFreeConnectionProbability θ c R u v ≤ 1 := by
  simpa [liftedBoxFreeConnectionProbability, torusRCFiberEventProbability,
    FK.FiniteProbability.expectation_const] using FK.FiniteProbability.expectation_mono
      (p := FK.law (liftedBoxGraph c R) θ (FK.BoundaryCondition.free ∅))
      (f := (liftedBoxFreeConnectionEvent c R u v).indicator (fun _ => 1))
      (g := fun _ => 1) (by
        grind [Set.indicator])

/-- Common-factor form of the full fixed-fiber C-prime estimate. Missing
interior factors may be inserted because each free-box probability is at most one. -/
theorem liftedCPrime_fiber_lower_bound_power (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (q : Set.Ici 1) (x : ℤ) (hx : Even x) (n R : ℕ)
    (hn : 0 < n) (hnleft : 3 * n ≤ N / 2) (hnR : 2 * n ≤ R)
    (hRN : 2 * R < N) (hRM : 2 * R < M)
    (hleft : N / 2 ≤ x - R) (hright : x + R ≤ N)
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))
    (hH : H ∈ rightHalfBarrierExterior hN hM hN4 hM4 hNp hMp n) :
    fkOpenEnergy (torusRCBridgeParameters q) ^ (2 * (R + 2 * n)) *
      liftedBoxFreeConnectionProbability (torusRCBridgeParameters q) rotatedLatticeOrigin R
        rotatedLatticeOrigin (rotatedDiagonalSite n) ^ (M / (2 * n)) ≤
      torusRCFiberEventProbability
        (torusRCFiberLaw hN hM hN4 hM4 q (rightHalfFrozenEdges hN hM hN4 hM4) H)
        {A | rightHalfRestore hN hM hN4 hM4 H A ∈
          liftedCPrime hNp hMp (N / 2) N x hx hM n R} := by
  have h := liftedCPrime_fiber_lower_bound hN hM hN4 hM4 hNp hMp q x hx n R
    hn hnleft hnR hRN hRM hleft hright H hH
  simp_rw [liftedBoxFreeConnectionProbability_chain] at h
  rw [Finset.prod_const] at h
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (liftedBoxFreeConnectionProbability_nonneg _ _ _ _ _)
      (liftedBoxFreeConnectionProbability_le_one _ _ _ _ _)
        ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _)))
    (pow_nonneg (fkOpenEnergy_pos _).le _)).trans h

/-- Averaging the fixed-fiber estimate over B gives its exact conditional
bound in multiplication form, without assuming that B has positive mass. -/
theorem liftedCPrime_mul_barrier_lower_bound (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (q : Set.Ici 1) (x : ℤ) (hx : Even x) (n R : ℕ)
    (hn : 0 < n) (hnleft : 3 * n ≤ N / 2) (hnR : 2 * n ≤ R)
    (hRN : 2 * R < N) (hRM : 2 * R < M)
    (hleft : N / 2 ≤ x - R) (hright : x + R ≤ N) :
    (fkOpenEnergy (torusRCBridgeParameters q) ^ (2 * (R + 2 * n)) *
      liftedBoxFreeConnectionProbability (torusRCBridgeParameters q) rotatedLatticeOrigin R
        rotatedLatticeOrigin (rotatedDiagonalSite n) ^ (M / (2 * n))) *
      torusRCProbability hN hM q (torusRCBarrier hNp hMp n) ≤
      torusRCProbability hN hM q (torusRCBarrier hNp hMp n ∩
        liftedCPrime hNp hMp (N / 2) N x hx hM n R) := by
  let G := fullDiamondGraph hN hM
  let F := rightHalfFrozenEdges hN hM hN4 hM4
  let S := rightHalfBarrierExterior hN hM hN4 hM4 hNp hMp n
  let E := fun H : FK.RemovedConfiguration G F =>
    {A | rightHalfRestore hN hM hN4 hM4 H A ∈
      liftedCPrime hNp hMp (N / 2) N x hx hM n R}
  let P := fun A : RCConfig N M => FK.configurationSplitEquiv G F
    (torusRCConfigurationEquiv hN hM hN4 hM4 A)
  have hrestore (A : RCConfig N M) :
      rightHalfRestore hN hM hN4 hM4 (P A).2 (P A).1 = A := by
    unfold rightHalfRestore
    have hs := (FK.configurationSplitEquiv G F).symm_apply_apply
      (torusRCConfigurationEquiv hN hM hN4 hM4 A)
    change (P A).1.val ∪ (P A).2.val = torusRCConfigurationEquiv hN hM hN4 hM4 A at hs
    simp [hs]
  have hS : {A | (P A).2 ∈ S} = torusRCBarrier hNp hMp n := by
    ext A
    exact (barrier_iff_rightHalfExterior hN hM hN4 hM4 hNp hMp n hnleft A).symm
  have hT : {A | (P A).2 ∈ S ∧ (P A).1 ∈ E (P A).2} =
      torusRCBarrier hNp hMp n ∩
        liftedCPrime hNp hMp (N / 2) N x hx hM n R := by
    ext A
    have hb := barrier_iff_rightHalfExterior hN hM hN4 hM4 hNp hMp n hnleft A
    aesop
  have h := torusRCProbability_fiber_lower_bound hN hM hN4 hM4 q F S E _
    (liftedCPrime_fiber_lower_bound_power hN hM hN4 hM4 hNp hMp
      q x hx n R hn hnleft hnR hRN hRM hleft hright)
  aesop

/-- Source-positioned C-prime estimate for N divisible by eight. The exponent
K(N,n)=2(N/4+2n) is independent of M, and M need not be divisible by 2n. -/
theorem torusCPrime_mul_barrier_lower_bound (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (hNdiv : 8 ∣ N) (q : Set.Ici 1) (n : ℕ)
    (hn : 0 < n) (h8n : 8 * n ≤ N) (hNM : N / 2 < M) :
    (fkOpenEnergy (torusRCBridgeParameters q) ^ (2 * (N / 4 + 2 * n)) *
      liftedBoxFreeConnectionProbability (torusRCBridgeParameters q) rotatedLatticeOrigin
        (N / 4) rotatedLatticeOrigin (rotatedDiagonalSite n) ^ (M / (2 * n))) *
      torusRCProbability hN hM q (torusRCBarrier hNp hMp n) ≤
      torusRCProbability hN hM q (torusRCBarrier hNp hMp n ∩
        torusCPrime hNp hMp hNdiv hM n) := 
  liftedCPrime_mul_barrier_lower_bound hN hM hN4 hM4 hNp hMp q
    (sourceRightColumn N) (sourceRightColumn_even hNdiv) n (N / 4)
    hn (by omega) (by omega) (by omega) (by omega) (by
      dsimp [sourceRightColumn]
      omega) (by
      dsimp [sourceRightColumn]
      omega)

end

end PottsDiscontinuity.TorusRC
