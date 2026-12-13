module

public import PottsDiscontinuity.TorusRC.AnnularExclusion

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength TorusTopology
open scoped Classical

section

variable {N M : ℕ}

/-! # The right-half interior and the exterior measurability of B -/

/-- Indexed edges in the right half of the lifted strip, excluding the
horizontal seam. Index zero is the right boundary column N in the cover. -/
def rightHalfInteriorSite (e : Fin N × Fin M) : Prop :=
  (e.1.val = 0 ∨ N / 2 < e.1.val) ∧ e.2.val ≠ 0

/-- Every edge used by a left-strip path has a strictly positive horizontal
index no larger than the strip width. -/
theorem leftStrip_edge_index_range (hN : 0 < N) (hM : 0 < M)
    (A : RCConfig N M) (K : ℕ) (hK : K < N) {u v : RotatedVertex}
    (huv : (liftedStripGraph hN hM A 0 K).Adj u v) :
    1 ≤ (liftedEdgeIndex hN hM u v).1.val ∧
      (liftedEdgeIndex hN hM u v).1.val ≤ K := by
  have hdist := huv.1.1
  have hne : u.val.1 ≠ v.val.1 := by
    grind
  have hmax1 : 1 ≤ max u.val.1 v.val.1 := by
    have hu := huv.2.2.1.1
    have hv := huv.2.2.2.1
    omega
  have hmaxK :=
    max_le huv.2.2.1.2 huv.2.2.2.2
  have hval : (liftedEdgeIndex hN hM u v).1.val = max u.val.1 v.val.1 := by
    change ((periodicCoordinate hN (max u.val.1 v.val.1)).val : ℤ) = _
    rw [periodicCoordinate_val, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem leftStripGraph_le_of_agree (hN : 0 < N) (hM : 0 < M)
    (A B : RCConfig N M) (K : ℕ) (hK : K < N)
    (hAB : ∀ e : Fin N × Fin M, 1 ≤ e.1.val → e.1.val ≤ K → A e = B e) :
    liftedStripGraph hN hM A 0 K ≤ liftedStripGraph hN hM B 0 K := by
  intro u v huv
  have hi := leftStrip_edge_index_range hN hM A K hK huv
  refine ⟨huv.1, ?_, huv.2.2⟩
  rw [← hAB (liftedEdgeIndex hN hM u v) hi.1 hi.2]
  exact huv.2.1 ..

/-- The left annular crossing depends only on indices `1,...,3n` and does
not inspect the right-half interior edges. -/
theorem leftStripCrossing_congr (hN : 0 < N) (hM : 0 < M)
    (A B : RCConfig N M) (n : ℕ) (hn : 3 * n < N)
    (hAB : ∀ e : Fin N × Fin M, 1 ≤ e.1.val → e.1.val ≤ 3 * n → A e = B e) :
    torusRCLeftStripCrossing hN hM A n ↔ torusRCLeftStripCrossing hN hM B n := by
  unfold torusRCLeftStripCrossing
  rw [le_antisymm (leftStripGraph_le_of_agree hN hM A B (3 * n) hn hAB)
      (leftStripGraph_le_of_agree hN hM B A (3 * n) hn
        (fun e hi1 hin => (hAB e hi1 hin).symm))]

/-- The source barrier event is determined by the configuration outside the
right-half interior (including all seam-edge states). -/
theorem barrier_congr_outside_rightHalf (hN : 0 < N) (hM : 0 < M)
    (A B : RCConfig N M) (n : ℕ) (hn : 3 * n ≤ N / 2)
    (hAB : ∀ e : Fin N × Fin M, ¬ rightHalfInteriorSite e → A e = B e) :
    A ∈ torusRCBarrier hN hM n ↔ B ∈ torusRCBarrier hN hM n := by
  have hcross := leftStripCrossing_congr hN hM A B n (by omega)
    (fun e hi1 hin => hAB e (by
      intro he
      rcases he.1 with he | he <;> omega))
  have hseam : torusRCSeamAllButOneOpen hM A ↔ torusRCSeamAllButOneOpen hM B := by
    have heq (i : Fin N) :=
      hAB (i, ⟨0, hM⟩) (by simp [rightHalfInteriorSite])
    unfold torusRCSeamAllButOneOpen
    simp_rw [heq]
  change ¬ torusRCLeftStripCrossing hN hM A n ∧ torusRCSeamAllButOneOpen hM A ↔
    ¬ torusRCLeftStripCrossing hN hM B n ∧ torusRCSeamAllButOneOpen hM B
  grind

local instance rightHalfGraphFintype (hN : Even N) (hM : Even M) :
    Fintype (fullDiamondGraph hN hM).edgeSet := Fintype.ofFinite _

local instance rightHalfGraphDecidableEq (hN : Even N) (hM : Even M) :
    DecidableEq (fullDiamondGraph hN hM).edgeSet := Classical.decEq _

/-- Exactly the edges outside the right-half interior, including row zero. -/
def rightHalfFrozenEdges (hN : Even N) (hM : Even M) (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) :
    FK.Configuration (fullDiamondGraph hN hM) := Finset.univ.filter fun e =>
    ¬ rightHalfInteriorSite ((torusIndexedEdgeEquiv hN hM hN4 hM4).symm e)

@[simp] theorem mem_rightHalfFrozenEdges (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (v : Fin N × Fin M) :
    torusIndexedEdgeEquiv hN hM hN4 hM4 v ∈ rightHalfFrozenEdges hN hM hN4 hM4 ↔
      ¬ rightHalfInteriorSite v := by
  simp [rightHalfFrozenEdges]

/-- Restore an exterior state and a remaining state to the original indexed
configuration; every frozen open and closed edge keeps its exact state. -/
def rightHalfRestore (hN : Even N) (hM : Even M) (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))
    (A : FK.RemainingConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)) : RCConfig N M :=
  (torusRCConfigurationEquiv hN hM hN4 hM4).symm (A.val ∪ H.val)

private theorem configurationEquiv_symm_true (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (C : FK.Configuration (fullDiamondGraph hN hM)) (v : Fin N × Fin M) :
    (torusRCConfigurationEquiv hN hM hN4 hM4).symm C v = true ↔
      torusIndexedEdgeEquiv hN hM hN4 hM4 v ∈ C := by
  have h := mem_torusRCConfigurationEquiv hN hM hN4 hM4
    ((torusRCConfigurationEquiv hN hM hN4 hM4).symm C) v
  change _ ↔ torusIndexedEdgeEmbedding hN hM hN4 hM4 v ∈ C
  simp_all

theorem rightHalfRestore_true_iff (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))
    (A : FK.RemainingConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)) (v : Fin N × Fin M) :
    rightHalfRestore hN hM hN4 hM4 H A v = true ↔
      torusIndexedEdgeEquiv hN hM hN4 hM4 v ∈ A.val ∨
      torusIndexedEdgeEquiv hN hM hN4 hM4 v ∈ H.val := by
  simp [rightHalfRestore, configurationEquiv_symm_true]

theorem rightHalfRestore_mono (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))
    {A B : FK.RemainingConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)} (hAB : A ≤ B) :
    rightHalfRestore hN hM hN4 hM4 H A ≤ rightHalfRestore hN hM hN4 hM4 H B := by
  intro v
  cases ha : rightHalfRestore hN hM hN4 hM4 H A v
  · exact Bool.false_le _
  · have hmem := (rightHalfRestore_true_iff hN hM hN4 hM4 H A v).mp ha
    have hb := (rightHalfRestore_true_iff hN hM hN4 hM4 H B v).mpr
      (hmem.imp (fun h => hAB h) id)
    simp_all

theorem rightHalfRestore_agree_outside (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))
    (A B : FK.RemainingConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)) (v : Fin N × Fin M)
    (hv : ¬ rightHalfInteriorSite v) :
    rightHalfRestore hN hM hN4 hM4 H A v = rightHalfRestore hN hM hN4 hM4 H B v := by
  have hvR := (mem_rightHalfFrozenEdges hN hM hN4 hM4 v).mpr hv
  have hnotA : torusIndexedEdgeEquiv hN hM hN4 hM4 v ∉ A.val :=
    fun h => Finset.disjoint_left.mp A.property h hvR
  have hnotB : torusIndexedEdgeEquiv hN hM hN4 hM4 v ∉ B.val :=
    fun h => Finset.disjoint_left.mp B.property h hvR
  have htrue : rightHalfRestore hN hM hN4 hM4 H A v = true ↔
      rightHalfRestore hN hM hN4 hM4 H B v = true := by
    simp [rightHalfRestore, configurationEquiv_symm_true, hnotA, hnotB]
  simp_all

/-- Membership in B is constant on every right-half conditional fiber. -/
theorem barrier_rightHalfRestore_iff (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (hn : 3 * n ≤ N / 2)
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))
    (A B : FK.RemainingConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)) :
    rightHalfRestore hN hM hN4 hM4 H A ∈ torusRCBarrier hNp hMp n ↔
      rightHalfRestore hN hM hN4 hM4 H B ∈ torusRCBarrier hNp hMp n :=
  barrier_congr_outside_rightHalf hNp hMp _ _ n hn
    (rightHalfRestore_agree_outside hN hM hN4 hM4 H A B)

/-- The actual exterior event corresponding to B, evaluated by restoring the
empty interior state. Fiber constancy proves this choice immaterial. -/
def rightHalfBarrierExterior (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M) (n : ℕ) :
    Set (FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)) :=
  {H | rightHalfRestore hN hM hN4 hM4 H ⟨∅, Finset.disjoint_empty_left _⟩ ∈
    torusRCBarrier hNp hMp n}

/-- Exact exterior-measurability identity for use with the joint fiber law. -/
theorem barrier_iff_rightHalfExterior (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (hn : 3 * n ≤ N / 2) (A : RCConfig N M) :
    A ∈ torusRCBarrier hNp hMp n ↔
      (FK.configurationSplitEquiv (fullDiamondGraph hN hM)
        (rightHalfFrozenEdges hN hM hN4 hM4)
        (torusRCConfigurationEquiv hN hM hN4 hM4 A)).2 ∈
          rightHalfBarrierExterior hN hM hN4 hM4 hNp hMp n := by
  let P := FK.configurationSplitEquiv (fullDiamondGraph hN hM)
    (rightHalfFrozenEdges hN hM hN4 hM4)
    (torusRCConfigurationEquiv hN hM hN4 hM4 A)
  have hrestore : rightHalfRestore hN hM hN4 hM4 P.2 P.1 = A := by
    unfold rightHalfRestore
    have hsplit := (FK.configurationSplitEquiv (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)).symm_apply_apply
      (torusRCConfigurationEquiv hN hM hN4 hM4 A)
    change P.1.val ∪ P.2.val = _ at hsplit
    simp_all
  change _ ↔
    rightHalfRestore hN hM hN4 hM4 P.2 ⟨∅, Finset.disjoint_empty_left _⟩ ∈
      torusRCBarrier hNp hMp n
  rw [← hrestore]
  apply barrier_rightHalfRestore_iff <;> assumption

end

section

variable {N M : ℕ}

/-! # The seam edges fixed by the source barrier event -/

/-- The zigzag immediately below the horizontal seam, at horizontal coordinate
`k`. Its edge from `k` to `k+1` has indexed row zero. -/
def seamZigzagSite (k : ℕ) : RotatedVertex :=
  ⟨(k, -(k % 2 : ℕ)), by
    refine ⟨(k / 2), ?_⟩
    omega⟩

theorem seamZigzagSite_adj (k : ℕ) :
    rotatedLattice.Adj (seamZigzagSite k) (seamZigzagSite (k + 1)) := by
  grind [rotatedLattice, seamZigzagSite, Nat.add_mod]

theorem seamZigzagSite_index (hN : 0 < N) (hM : 0 < M) (k : ℕ)
    (hk : k + 1 < N) :
    liftedEdgeIndex hN hM (seamZigzagSite k) (seamZigzagSite (k + 1)) =
      (⟨k + 1, hk⟩, ⟨0, hM⟩) := by
  have hy : max (-((k % 2 : ℕ) : ℤ)) (-((k + 1) % 2 : ℕ)) = 0 := by
    omega
  change (periodicCoordinate hN (max k (k + 1)),
    periodicCoordinate hM (max (-(k % 2 : ℕ)) (-((k + 1) % 2 : ℕ)))) = _
  rw [max_eq_right (by omega), hy]
  exact Prod.ext (periodicCoordinate_nat hN ⟨k + 1, hk⟩)
    (periodicCoordinate_nat hM ⟨0, hM⟩)

/-- If all seam edges with indices `1,...,K` are open, they themselves give
an open crossing of the lifted annular strip. -/
theorem leftStripCrossing_of_seamOpen (hN : 0 < N) (hM : 0 < M)
    (A : RCConfig N M) (n : ℕ) (hn : 3 * n < N)
    (hopen : ∀ i : Fin N, 1 ≤ i.val → i.val ≤ 3 * n →
      A (i, ⟨0, hM⟩) = true) :
    torusRCLeftStripCrossing hN hM A n := by
  have hreach (t : ℕ) (ht : t ≤ 3 * n) :
      (liftedStripGraph hN hM A 0 (3 * n)).Reachable
        (seamZigzagSite 0) (seamZigzagSite t) := by
    induction t with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ t ih =>
        apply (ih (by omega)).trans
        apply SimpleGraph.Adj.reachable
        refine ⟨seamZigzagSite_adj t, ?_, ?_, ?_⟩
        · grind [seamZigzagSite_index]
        · change 0 ≤ (t : ℤ) ∧ (t : ℤ) ≤ 3 * n
          omega
        · change 0 ≤ (t + 1 : ℤ) ∧
            (t + 1 : ℤ) ≤ 3 * n
          omega
  exact ⟨seamZigzagSite 0, seamZigzagSite (3 * n), rfl, rfl, hreach _ le_rfl⟩

/-- The unique closed seam edge of B lies strictly inside its left strip.
In particular, every right-half seam edge is open under B. -/
theorem barrier_closed_seam_edge_range (hN : 0 < N) (hM : 0 < M)
    (A : RCConfig N M) (n : ℕ) (hn : 3 * n < N)
    (hB : A ∈ torusRCBarrier hN hM n) :
    ∃ i₀ : Fin N, 1 ≤ i₀.val ∧ i₀.val ≤ 3 * n ∧
      A (i₀, ⟨0, hM⟩) = false ∧
      ∀ i : Fin N, i ≠ i₀ → A (i, ⟨0, hM⟩) = true := by
  obtain ⟨i₀, hclosed, hopen⟩ := hB.2
  have hrange : 1 ≤ i₀.val ∧ i₀.val ≤ 3 * n := by
    by_contra h
    apply hB.1
    apply leftStripCrossing_of_seamOpen hN hM A n hn
    grind
  grind

theorem barrier_seam_open_outside_left_strip (hN : 0 < N) (hM : 0 < M)
    (A : RCConfig N M) (n : ℕ) (hn : 3 * n < N)
    (hB : A ∈ torusRCBarrier hN hM n) (i : Fin N)
    (hi : i.val = 0 ∨ 3 * n < i.val) : A (i, ⟨0, hM⟩) = true := by
  obtain ⟨i₀, hi1, hin, _, hopen⟩ := barrier_closed_seam_edge_range hN hM A n hn hB
  grind

/-! # A bounded set of retained edges sufficient for both seam collars -/

/-- At most 2L integer steps, covering the bottom and top collars. -/
def collarTimes (M L : ℕ) : Finset ℕ :=
  Finset.range L ∪ (Finset.range L).image (fun k => M - 1 - k)

theorem collarTimes_card_le (M L : ℕ) : (collarTimes M L).card ≤ 2 * L := by
  calc
    _ ≤ (Finset.range L).card + ((Finset.range L).image (fun k => M - 1 - k)).card :=
      Finset.card_union_le _ _
    _ ≤ L + L := Nat.add_le_add (by simp) (Finset.card_image_le.trans_eq (by simp))
    _ = _ := by omega

theorem mem_collarTimes (M L k : ℕ) (hk : k < M)
    (hcollar : k < L ∨ M - L ≤ k) : k ∈ collarTimes M L := by
  rcases hcollar with h | h
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨M - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩

/-- The seam itself is excluded: B already forces its right-hand edges open. -/
def columnCollarEdges (hNp : 0 < N) (hMp : 0 < M) (x : ℤ) (L : ℕ) :
    Finset (Fin N × Fin M) :=
  ((collarTimes M L).image (fun k : ℕ =>
    (periodicCoordinate hNp (x + 1), periodicCoordinate hMp (k + 1)))).filter
      (fun e => e.2.val ≠ 0)

theorem columnCollarEdges_card_le (hNp : 0 < N) (hMp : 0 < M) (x : ℤ) (L : ℕ) :
    (columnCollarEdges hNp hMp x L).card ≤ 2 * L :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (collarTimes_card_le M L))

theorem periodicCoordinate_rightHalf (hNp : 0 < N) (x : ℤ)
    (hxleft : N / 2 ≤ x) (hxright : x + 1 ≤ N) :
    (periodicCoordinate hNp (x + 1)).val = 0 ∨
      N / 2 < (periodicCoordinate hNp (x + 1)).val := by
  have hx0 : 0 < x + 1 := by omega
  by_cases heq : x + 1 = N
  · left
    have hv := periodicCoordinate_val hNp (x + 1)
    simp_all
  · right
    have hv := periodicCoordinate_val hNp (x + 1)
    rw [Int.emod_eq_of_lt hx0.le (by omega)] at hv
    omega

theorem columnCollarEdges_interior (hNp : 0 < N) (hMp : 0 < M) (x : ℤ) (L : ℕ)
    (hxleft : N / 2 ≤ x) (hxright : x + 1 ≤ N)
    (e : Fin N × Fin M) (he : e ∈ columnCollarEdges hNp hMp x L) :
    rightHalfInteriorSite e := by
  obtain ⟨he, hrow⟩ := Finset.mem_filter.mp he
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  exact ⟨periodicCoordinate_rightHalf hNp x hxleft hxright, hrow⟩

/-- B supplies the seam edge; the retained collar set supplies every other
edge needed by the two finite zigzag collars. -/
theorem columnCollarOpen_of_barrier_and_edges (hNp : 0 < N) (hMp : 0 < M)
    (x : ℤ) (L n : ℕ) (hxleft : N / 2 ≤ x)
    (hxright : x + 1 ≤ N) (hn : 3 * n ≤ N / 2)
    (A : RCConfig N M) (hB : A ∈ torusRCBarrier hNp hMp n)
    (hopen : ∀ e ∈ columnCollarEdges hNp hMp x L, A e = true) :
    columnCollarOpen hNp hMp x L A := by
  intro k hk hcollar
  have hi := periodicCoordinate_rightHalf hNp x hxleft hxright
  by_cases hrow : (periodicCoordinate hMp (k + 1)).val = 0
  · have hy : periodicCoordinate hMp (k + 1) = ⟨0,hMp⟩ := Fin.ext hrow
    rw [hy]
    apply barrier_seam_open_outside_left_strip hNp hMp A n (by omega) hB
    omega
  · apply hopen
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨k, mem_collarTimes M L k hk hcollar, rfl⟩, hrow⟩

/-- A finite indexed interior edge set, viewed in the retained simple graph. -/
def rightHalfRetainedSet (hN : Even N) (hM : Even M) (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (s : Finset (Fin N × Fin M)) (hs : ∀ e ∈ s, rightHalfInteriorSite e) :
    FK.Configuration (FK.edgeRestriction (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)) :=
  (FK.edgeRestrictionConfigurationEquiv (fullDiamondGraph hN hM)
    (rightHalfFrozenEdges hN hM hN4 hM4)).symm
    ⟨s.map (torusIndexedEdgeEquiv hN hM hN4 hM4).toEmbedding, by
      apply Finset.disjoint_left.mpr
      intro e he heF
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp he
      exact ((mem_rightHalfFrozenEdges hN hM hN4 hM4 v).mp heF) (hs v hv)⟩

theorem rightHalfRetainedSet_val (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (s : Finset (Fin N × Fin M)) (hs : ∀ e ∈ s, rightHalfInteriorSite e) :
    (FK.edgeRestrictionConfigurationEquiv (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)
      (rightHalfRetainedSet hN hM hN4 hM4 s hs)).val =
      s.map (torusIndexedEdgeEquiv hN hM hN4 hM4).toEmbedding := congrArg Subtype.val (Equiv.apply_symm_apply _ _)

theorem rightHalfRetainedSet_card (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (s : Finset (Fin N × Fin M)) (hs : ∀ e ∈ s, rightHalfInteriorSite e) :
    (rightHalfRetainedSet hN hM hN4 hM4 s hs).card = s.card := by
  rw [← FK.card_edgeRestrictionConfigurationEquiv, rightHalfRetainedSet_val, Finset.card_map]

theorem rightHalfRetainedSet_open (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (s : Finset (Fin N × Fin M)) (hs : ∀ e ∈ s, rightHalfInteriorSite e)
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))
    (A : FK.RemainingConfiguration (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4))
    (hopen : (FK.edgeRestrictionConfigurationEquiv (fullDiamondGraph hN hM)
      (rightHalfFrozenEdges hN hM hN4 hM4)
      (rightHalfRetainedSet hN hM hN4 hM4 s hs)).val ⊆ A.val) :
    ∀ e ∈ s, rightHalfRestore hN hM hN4 hM4 H A e = true := by
  rw [rightHalfRetainedSet_val] at hopen
  intro e he
  apply (rightHalfRestore_true_iff hN hM hN4 hM4 H A e).mpr
  exact Or.inl (hopen (Finset.mem_map.mpr ⟨e,he,rfl⟩))

end

end PottsDiscontinuity.TorusRC
