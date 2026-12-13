module

public import PottsDiscontinuity.FK.EmbeddedMarginalLaw
public import PottsDiscontinuity.FK.SubgraphComparison
public import PottsDiscontinuity.Torus.DiamondDualTranslation
public import PottsDiscontinuity.TorusCrossing.Exploration
public import PottsDiscontinuity.TorusRC.CrossingContracts
public import PottsDiscontinuity.TorusRC.IndexedGraphBridge
public import PottsDiscontinuity.TorusRC.IndexedOpening
public import PottsDiscontinuity.TorusRC.LiftedPaths
public import PottsDiscontinuity.TorusRC.MeasureBridge
public import PottsDiscontinuity.TorusRC.ReflectionGraph
public import PottsDiscontinuity.TorusRC.TiltDuality

@[expose] public section

namespace PottsDiscontinuity.TorusCrossing

open PottsDiscontinuity PottsDiscontinuity.TorusRC Torus CorrLength PottsDiscontinuity.SixVertex PottsDiscontinuity.TorusTopology
open scoped Classical
attribute [local instance] FK.configurationMeasurableSpace

variable {N M : ℕ}

/-! ## 1. Torus dictionary & embedded mixture lifting -/

def toRV (c : Cell) (hc : IsPrimal c) : RotatedVertex := ⟨c, Int.even_iff.2 hc⟩
def toFin (hNp : 0 < N) (hMp : 0 < M) (m : Cell) : Fin N × Fin M := (periodicCoordinate hNp m.1, periodicCoordinate hMp m.2)

lemma liftedEdgeIndex_primalEnds (hNp : 0 < N) (hMp : 0 < M) (m : Cell) :
    liftedEdgeIndex hNp hMp (toRV (primalEnds m).1 (primalEnds_fst_primal m))
      (toRV (primalEnds m).2 (primalEnds_snd_primal m)) = toFin hNp hMp m := by
  unfold liftedEdgeIndex toFin toRV primalEnds; split_ifs <;> dsimp
  · rw [max_eq_left (by omega), max_eq_left (by omega)]
  · rw [max_eq_right (by omega), max_eq_left (by omega)]

lemma rotAdj_primalEnds (m : Cell) :
    rotatedLattice.Adj (toRV (primalEnds m).1 (primalEnds_fst_primal m))
      (toRV (primalEnds m).2 (primalEnds_snd_primal m)) := by
  unfold toRV primalEnds; change |_| = 1 ∧ |_| = 1; split_ifs <;> dsimp <;> (constructor <;> rw [abs_eq (by norm_num)] <;> omega)

lemma periodic_inj (hNp : 0 < N) {z z' : ℤ} (h : periodicCoordinate hNp z = periodicCoordinate hNp z') (hlt : |z - z'| < N) : z = z' := by
  have h1 : z % (N : ℤ) = z' % (N : ℤ) := by
    have := congrArg (fun i : Fin N => (i.val : ℤ)) h; simpa only [periodicCoordinate_val] using this
  have := Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd h1.symm) hlt; omega

def iota (Q : Rect) (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M) (hQN : Q.w + 1 ≤ N) (hQM : Q.h + 1 ≤ M) :
    Q.pcells ↪ FaceVertex N M true :=
  ⟨fun c => liftedFaceVertex hN hM hNp hMp (toRV c.1 (Rect.mem_pcells.1 c.2).2), fun c d h => by
    have h' := Prod.ext_iff.1 (congrArg Subtype.val h)
    have hc := Rect.mem_cells.1 (Rect.mem_pcells.1 c.2).1; have hd := Rect.mem_cells.1 (Rect.mem_pcells.1 d.2).1
    exact Subtype.ext (Prod.ext (periodic_inj hNp h'.1 (abs_lt.2 ⟨by omega, by omega⟩)) (periodic_inj hMp h'.2 (abs_lt.2 ⟨by omega, by omega⟩)))⟩

lemma iota_le (Q : Rect) (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M) (hQN : Q.w + 1 ≤ N) (hQM : Q.h + 1 ≤ M) :
    Q.pG.map (iota Q hN hM hNp hMp hQN hQM) ≤ fullDiamondGraph hN hM := by
  intro x y hxy; rw [SimpleGraph.map_adj] at hxy; obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
  obtain ⟨hne, hm⟩ := (endGraph_adj a b).1 hab
  rw [fullDiamondGraph, diamondOpenGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, fun h => hne ((iota Q hN hM hNp hMp hQN hQM).injective h)⟩
  have key : ∀ m : Cell, (primalEnds m = (a.1, b.1) ∨ primalEnds m = (b.1, a.1)) →
      s(iota Q hN hM hNp hMp hQN hQM a, iota Q hN hM hNp hMp hQN hQM b) =
        s(faceEndpoint hN hM true (toFin hNp hMp m) false, faceEndpoint hN hM true (toFin hNp hMp m) true) := fun m hmm => by
    have hlift := liftedFaceEndpoints_eq hN hM hNp hMp (toRV (primalEnds m).1 (primalEnds_fst_primal m))
      (toRV (primalEnds m).2 (primalEnds_snd_primal m)) (rotAdj_primalEnds m)
    rw [liftedEdgeIndex_primalEnds] at hlift
    rcases hmm with h | h
    · have ha : iota Q hN hM hNp hMp hQN hQM a = liftedFaceVertex hN hM hNp hMp (toRV (primalEnds m).1 (primalEnds_fst_primal m)) := by
        change liftedFaceVertex hN hM hNp hMp _ = _; congr 1; exact Subtype.ext (congrArg Prod.fst h).symm
      have hb : iota Q hN hM hNp hMp hQN hQM b = liftedFaceVertex hN hM hNp hMp (toRV (primalEnds m).2 (primalEnds_snd_primal m)) := by
        change liftedFaceVertex hN hM hNp hMp _ = _; congr 1; exact Subtype.ext (congrArg Prod.snd h).symm
      rw [ha, hb]; exact hlift
    · have ha : iota Q hN hM hNp hMp hQN hQM a = liftedFaceVertex hN hM hNp hMp (toRV (primalEnds m).2 (primalEnds_snd_primal m)) := by
        change liftedFaceVertex hN hM hNp hMp _ = _; congr 1; exact Subtype.ext (congrArg Prod.snd h).symm
      have hb : iota Q hN hM hNp hMp hQN hQM b = liftedFaceVertex hN hM hNp hMp (toRV (primalEnds m).1 (primalEnds_fst_primal m)) := by
        change liftedFaceVertex hN hM hNp hMp _ = _; congr 1; exact Subtype.ext (congrArg Prod.fst h).symm
      rw [ha, hb, Sym2.eq_swap]; exact hlift
  rcases hm with ⟨m, _, h⟩ | ⟨m, _, h⟩
  · exact ⟨toFin hNp hMp m, rfl, key m (.inl h)⟩
  · exact ⟨toFin hNp hMp m, rfl, key m (.inr h)⟩

noncomputable def boardOf (Q : Rect) (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) : Finset Cell :=
  Q.inner.filter fun m => A (toFin hNp hMp m) = true

lemma openMedials_restr_torus (Q : Rect) (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hQN : Q.w + 1 ≤ N) (hQM : Q.h + 1 ≤ M) (A : RCConfig N M) :
    openMedials Q.pData (FK.embeddedConfigurationRestriction Q.pG (fullDiamondGraph hN hM)
      (iota Q hN hM hNp hMp hQN hQM) (iota_le Q hN hM hNp hMp hQN hQM)
      (torusRCConfigurationEquiv hN hM hN4 hM4 A)) = boardOf Q hNp hMp A := by
  ext m; rw [mem_openMedials, boardOf, Finset.mem_filter]
  have hedge : ∀ (hm : m ∈ Q.inner),
      FK.embeddedEdgeEmbedding Q.pG (fullDiamondGraph hN hM) (iota Q hN hM hNp hMp hQN hQM)
        (iota_le Q hN hM hNp hMp hQN hQM) (endEdgeEquiv Q.pData ⟨m, hm⟩) =
      torusIndexedEdgeEmbedding hN hM hN4 hM4 (toFin hNp hMp m) := fun hm => by
    apply Subtype.ext; rw [FK.embeddedEdgeEmbedding_coe]
    have hlift := liftedFaceEndpoints_eq hN hM hNp hMp (toRV (primalEnds m).1 (primalEnds_fst_primal m))
      (toRV (primalEnds m).2 (primalEnds_snd_primal m)) (rotAdj_primalEnds m)
    rw [liftedEdgeIndex_primalEnds] at hlift; exact hlift
  exact ⟨fun ⟨hm, h⟩ => ⟨hm, by rwa [FK.mem_embeddedConfigurationRestriction, hedge hm, mem_torusRCConfigurationEquiv] at h⟩,
         fun ⟨hm, h⟩ => ⟨hm, by rw [FK.mem_embeddedConfigurationRestriction, hedge hm, mem_torusRCConfigurationEquiv]; exact h⟩⟩

lemma torus_bl (q : Set.Ici (1 : ℝ)) (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (Q : Rect) {bB bT : ℕ} (hg : Q.Geo bB bT)
    (hQN : Q.w + 1 ≤ N) (hQM : Q.h + 1 ≤ M) :
    (FK.measure Q.pG (critParams q) Q.sepBC Q.crossP).toReal *
      torusRCProbability hN hM q {A | Q.barAll bB bT (boardOf Q hNp hMp A)} ≤
    torusRCProbability hN hM q {A | Q.crossEv bB bT (boardOf Q hNp hMp A)} := by
  let f := iota Q hN hM hNp hMp hQN hQM
  let hle := iota_le Q hN hM hNp hMp hQN hQM
  have himg : ∀ P : Finset Cell → Prop, torusRCConfigurationEquiv hN hM hN4 hM4 '' {A | P (boardOf Q hNp hMp A)} =
      {C | P (openMedials Q.pData (FK.embeddedConfigurationRestriction Q.pG (fullDiamondGraph hN hM) f hle C))} := fun P => by
    ext C; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨A, hA, hC⟩ => hC ▸ by rwa [openMedials_restr_torus Q hN hM hNp hMp hN4 hM4 hQN hQM A], fun hC => ?_⟩
    obtain ⟨A, rfl⟩ := (torusRCConfigurationEquiv hN hM hN4 hM4).surjective C
    exact ⟨A, by rwa [openMedials_restr_torus Q hN hM hNp hMp hN4 hM4 hQN hQM A] at hC, rfl⟩
  rw [torusRCProbability_eq_fk_image hN hM hN4 hM4 q, torusRCProbability_eq_fk_image hN hM hN4 hM4 q, himg, himg]
  let : Fintype (fullDiamondGraph hN hM).edgeSet := Fintype.ofFinite _
  let : Fintype Q.pG.edgeSet := Fintype.ofFinite _
  let : Fintype (FK.RemovedConfiguration (fullDiamondGraph hN hM) (FK.subgraphRemovedEdges (Q.pG.map f) (fullDiamondGraph hN hM))) := Fintype.ofFinite _
  have hmix := FK.law_embeddedConfigurationRestriction_eq_bind_frozenMarginal Q.pG (fullDiamondGraph hN hM) f hle
    (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅)
  have key : ∀ U : Set (FK.Configuration Q.pG),
      (FK.measure (fullDiamondGraph hN hM) (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅)
        {C | FK.embeddedConfigurationRestriction Q.pG (fullDiamondGraph hN hM) f hle C ∈ U}).toReal =
      ∑ K, ((FK.frozenMarginalLaw (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅)
        (FK.subgraphRemovedEdges (Q.pG.map f) (fullDiamondGraph hN hM))) K).toReal *
        (FK.measure Q.pG (torusRCBridgeParameters q) (FK.isolatedExtensionPullbackBoundary f (FK.frozenBoundary (FK.BoundaryCondition.free ∅) K.val)) U).toReal := fun U => by
    have h1 : FK.measure (fullDiamondGraph hN hM) (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅)
        {C | FK.embeddedConfigurationRestriction Q.pG (fullDiamondGraph hN hM) f hle C ∈ U} =
      (PMF.map (FK.embeddedConfigurationRestriction Q.pG (fullDiamondGraph hN hM) f hle)
        (FK.law (fullDiamondGraph hN hM) (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅))).toMeasure U := by
      rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top MeasurableSpace.measurableSet_top]; rfl
    rw [h1, hmix, PMF.toMeasure_bind_apply _ _ _ MeasurableSpace.measurableSet_top, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun K _ => ENNReal.toReal_mul
    · exact fun K _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (MeasureTheory.measure_ne_top _ _)
  change _ * (FK.measure (fullDiamondGraph hN hM) (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅)
      {C | FK.embeddedConfigurationRestriction Q.pG (fullDiamondGraph hN hM) f hle C ∈ {C' | Q.barAll bB bT (openMedials Q.pData C')}}).toReal ≤
    (FK.measure (fullDiamondGraph hN hM) (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅)
      {C | FK.embeddedConfigurationRestriction Q.pG (fullDiamondGraph hN hM) f hle C ∈ {C' | Q.crossEv bB bT (openMedials Q.pData C')}}).toReal
  rw [key, key, Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ => ?_
  rw [← mul_assoc, mul_comm (FK.measure Q.pG _ _ _).toReal, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Rect.board_bl q hg _) ENNReal.toReal_nonneg

/-! ## 2. Vertical crossings & translation invariance -/

def vCross (hNp : 0 < N) (hMp : 0 < M) (n : ℕ) (a b : ℤ) (A : RCConfig N M) : Prop :=
  ∃ u v : RotatedVertex, u.val.2 = b ∧ v.val.2 = b + n ∧
    ∃ w : (liftedStripGraph hNp hMp A a (a + 3 * (n : ℤ))).Walk u v,
      ∀ z ∈ w.support, b ≤ z.val.2 ∧ z.val.2 ≤ b + n

private lemma periodicCoordinate_val_add (hp : 0 < N) (z a : ℤ) :
    periodicCoordinate hp (((periodicCoordinate hp z).val : ℤ) + a) = periodicCoordinate hp (z + a) := by
  have h : (((periodicCoordinate hp z).val : ℤ) + a) % (N : ℤ) = (z + a) % (N : ℤ) := by
    rw [periodicCoordinate_val, Int.emod_add_emod]
  exact Fin.ext (congrArg Int.toNat h)

private def periodicShift (hp : 0 < N) (a : ℤ) : Fin N ≃ Fin N where
  toFun j := periodicCoordinate hp ((j.val : ℤ) + a)
  invFun j := periodicCoordinate hp ((j.val : ℤ) - a)
  left_inv j := by change periodicCoordinate hp (((periodicCoordinate hp _).val : ℤ) - a) = j
                   rw [sub_eq_add_neg, periodicCoordinate_val_add, add_neg_cancel_right, periodicCoordinate_nat]
  right_inv j := by change periodicCoordinate hp (((periodicCoordinate hp _).val : ℤ) + a) = j
                    rw [periodicCoordinate_val_add, sub_add_cancel, periodicCoordinate_nat]

private def shiftRVEquiv (a b : ℤ) (hab : Even (a + b)) : RotatedVertex ≃ RotatedVertex where
  toFun z := ⟨(z.1.1 + a, z.1.2 + b), by obtain ⟨k, hk⟩ := z.2; obtain ⟨l, hl⟩ := hab; exact ⟨k + l, by dsimp at *; omega⟩⟩
  invFun z := ⟨(z.1.1 - a, z.1.2 - b), by obtain ⟨k, hk⟩ := z.2; obtain ⟨l, hl⟩ := hab; exact ⟨k - l, by dsimp at *; omega⟩⟩
  left_inv z := Subtype.ext (Prod.ext (by dsimp; ring) (by dsimp; ring))
  right_inv z := Subtype.ext (Prod.ext (by dsimp; ring) (by dsimp; ring))

lemma prob_vCross_le (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (q : Set.Ici (1 : ℝ)) (n : ℕ) (a b : ℤ) (hab : Even (a + b)) :
    torusRCProbability hN hM q {A | vCross hNp hMp n a b A} ≤
    torusRCProbability hN hM q {A | vCross hNp hMp n 0 0 A} := by
  let sIdx : (Fin N × Fin M) ≃ (Fin N × Fin M) := Equiv.prodCongr (periodicShift hNp a) (periodicShift hMp b)
  let trRC : RCConfig N M ≃ RCConfig N M := ⟨fun A v => A (sIdx v), fun A v => A (sIdx.symm v),
    fun A => funext fun v => congrArg A (sIdx.apply_symm_apply v), fun A => funext fun v => congrArg A (sIdx.symm_apply_apply v)⟩
  let sRV := shiftRVEquiv a b hab
  have hRVadj : ∀ u v, rotatedLattice.Adj (sRV u) (sRV v) ↔ rotatedLattice.Adj u v := fun u v => by
    change (|(u.1.1 + a) - (v.1.1 + a)| = 1 ∧ |(u.1.2 + b) - (v.1.2 + b)| = 1) ↔ (|u.1.1 - v.1.1| = 1 ∧ |u.1.2 - v.1.2| = 1)
    rw [show (u.1.1 + a) - (v.1.1 + a) = u.1.1 - v.1.1 by ring, show (u.1.2 + b) - (v.1.2 + b) = u.1.2 - v.1.2 by ring]
  have hEdgeIdx : ∀ u v, liftedEdgeIndex hNp hMp (sRV u) (sRV v) = sIdx (liftedEdgeIndex hNp hMp u v) := fun u v => by
    apply Prod.ext
    · change periodicCoordinate hNp (max (u.1.1 + a) (v.1.1 + a)) = periodicCoordinate hNp (((periodicCoordinate hNp (max u.1.1 v.1.1)).val : ℤ) + a)
      rw [periodicCoordinate_val_add, max_add_add_right]
    · change periodicCoordinate hMp (max (u.1.2 + b) (v.1.2 + b)) = periodicCoordinate hMp (((periodicCoordinate hMp (max u.1.2 v.1.2)).val : ℤ) + b)
      rw [periodicCoordinate_val_add, max_add_add_right]
  have hProj : ∀ (x y : ℤ) (hxy : Even (x + y)) (u : RotatedVertex),
      liftedFaceVertex hN hM hNp hMp (shiftRVEquiv x y hxy (canonicalPrimalLift (liftedFaceVertex hN hM hNp hMp u))) =
      liftedFaceVertex hN hM hNp hMp (shiftRVEquiv x y hxy u) := fun x y hxy u =>
    Subtype.ext (Prod.ext (periodicCoordinate_val_add hNp _ _) (periodicCoordinate_val_add hMp _ _))
  have hLiftCan : ∀ v : FaceVertex N M true, liftedFaceVertex hN hM hNp hMp (canonicalPrimalLift v) = v := fun v =>
    Subtype.ext (Prod.ext (periodicCoordinate_nat hNp _) (periodicCoordinate_nat hMp _))
  let trFace : FaceVertex N M true ≃ FaceVertex N M true :=
    ⟨fun v => liftedFaceVertex hN hM hNp hMp (sRV (canonicalPrimalLift v)),
     fun v => liftedFaceVertex hN hM hNp hMp (sRV.symm (canonicalPrimalLift v)),
     fun v => by
       have : sRV.symm = shiftRVEquiv (-a) (-b) (by rw [show -a + -b = -(a + b) by ring]; exact hab.neg) :=
         Equiv.ext fun z => Subtype.ext (Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _))
       dsimp only; rw [this, hProj, ← this, Equiv.symm_apply_apply, hLiftCan],
     fun v => by
       have : sRV.symm = shiftRVEquiv (-a) (-b) (by rw [show -a + -b = -(a + b) by ring]; exact hab.neg) :=
         Equiv.ext fun z => Subtype.ext (Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _))
       dsimp only; rw [this, hProj, ← this, Equiv.apply_symm_apply, hLiftCan]⟩
  have hFaceEdge : ∀ e : Fin N × Fin M, s(trFace (faceEndpoint hN hM true e false), trFace (faceEndpoint hN hM true e true)) =
      s(faceEndpoint hN hM true (sIdx e) false, faceEndpoint hN hM true (sIdx e) true) := fun e => by
    rw [← edgeLift_projects hN hM hNp hMp e false, ← edgeLift_projects hN hM hNp hMp e true]
    dsimp only [trFace, Equiv.coe_fn_mk]
    rw [hProj, hProj]
    have h := liftedFaceEndpoints_eq hN hM hNp hMp (sRV (edgeLift e false)) (sRV (edgeLift e true)) ((hRVadj _ _).2 (edgeLift_adj e))
    rwa [hEdgeIdx, edgeLift_index] at h
  have hMass : ∀ A, torusRCMass hN hM q (trRC A) = torusRCMass hN hM q A := fun A => by
    unfold torusRCMass torusRCWeight
    have ho : openCount (trRC A) = openCount A := Finset.card_equiv sIdx fun v => by simp [trRC]
    have hc : closedCount (trRC A) = closedCount A := Finset.card_equiv sIdx fun v => by simp [trRC]
    let iso : diamondOpenGraph hN hM true (trRC A) ≃g diamondOpenGraph hN hM true A :=
      ⟨trFace, fun {u v} => by
        unfold diamondOpenGraph; rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj]; constructor
        · rintro ⟨⟨idx', hA, hs⟩, hne⟩
          refine ⟨⟨sIdx.symm idx', by simpa [trRC] using hA, Sym2.map.injective trFace.injective ?_⟩, fun h => hne (by rw [h])⟩
          have h2 := hFaceEdge (sIdx.symm idx'); rw [Equiv.apply_symm_apply] at h2; exact hs.trans h2.symm
        · rintro ⟨⟨idx, hA, hs⟩, hne⟩
          refine ⟨⟨sIdx idx, hA, ?_⟩, fun h => hne (trFace.injective h)⟩
          change Sym2.map trFace s(u, v) = _; rw [hs]; exact hFaceEdge idx⟩
    rw [ho, hc, clusterCount, clusterCount, Nat.card_congr iso.connectedComponentEquiv]
  have hTr : torusRCProbability hN hM q (trRC ⁻¹' {A | vCross hNp hMp n 0 0 A}) =
      torusRCProbability hN hM q {A | vCross hNp hMp n 0 0 A} := by
    rw [torusRCProbability_eq_sum, torusRCProbability_eq_sum]
    calc _ = ∑ A, {A | vCross hNp hMp n 0 0 A}.indicator (torusRCMass hN hM q) (trRC A) := Finset.sum_congr rfl fun A _ => by
            by_cases h : trRC A ∈ {A | vCross hNp hMp n 0 0 A}
            · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show A ∈ trRC ⁻¹' {A | vCross hNp hMp n 0 0 A} from h), hMass]
            · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show A ∉ trRC ⁻¹' {A | vCross hNp hMp n 0 0 A} from h)]
      _ = _ := Equiv.sum_comp trRC _
  rw [← hTr]; refine torusRCProbability_mono hN hM q fun A ⟨u, v, hu, hv, w, hw⟩ => ?_
  let sIso : liftedStripGraph hNp hMp (trRC A) 0 (0 + 3 * (n : ℤ)) ≃g liftedStripGraph hNp hMp A a (a + 3 * (n : ℤ)) :=
    ⟨sRV, fun {x y} => by
      change (rotatedLattice.Adj (sRV x) (sRV y) ∧ A (liftedEdgeIndex hNp hMp (sRV x) (sRV y)) = true ∧
        (a ≤ x.1.1 + a ∧ x.1.1 + a ≤ a + 3 * (n : ℤ)) ∧ (a ≤ y.1.1 + a ∧ y.1.1 + a ≤ a + 3 * (n : ℤ))) ↔ _
      rw [hRVadj, hEdgeIdx]; change _ ↔ rotatedLattice.Adj x y ∧ A (sIdx (liftedEdgeIndex hNp hMp x y)) = true ∧ _
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
             fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
  refine ⟨sIso.symm u, sIso.symm v, by change u.1.2 - b = 0; omega, by change v.1.2 - b = 0 + n; omega, w.map sIso.symm.toHom, fun z hz => ?_⟩
  obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 (SimpleGraph.Walk.support_map _ _ ▸ hz)
  have := hw z₀ hz₀; change 0 ≤ z₀.1.2 - b ∧ z₀.1.2 - b ≤ 0 + n; omega

/-! ## 3. Unified path-to-`vCross` for primal crossings and dual barriers -/

private lemma stepPath_to_vCross (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M)
    (ends : Cell → Cell × Cell) (S : Finset Cell) (P : Cell → Prop) (φ : (c : Cell) → P c → RotatedVertex)
    (hφy : ∀ c hc, (φ c hc).1.2 = c.2) (hrow : ∀ m, (ends m).1.2 = m.2 ∧ (ends m).2.2 = m.2 - 1)
    (hP : ∀ m, P (ends m).1 ∧ P (ends m).2) (n : ℕ) (hn : 0 < n) (a ρ : ℤ)
    (hadj : ∀ m ∈ S, (liftedStripGraph hNp hMp A a (a + 3 * (n : ℤ))).Adj (φ (ends m).1 (hP m).1) (φ (ends m).2 (hP m).2))
    {u v : Cell} (hu : u.2 ≤ ρ) (hv : ρ + n ≤ v.2) (hpath : Relation.ReflTransGen (StepRel ends S) u v) :
    vCross hNp hMp n a ρ A := by
  have hstepRow : ∀ p q, StepRel ends S p q → q.2 ≤ p.2 + 1 ∧ p.2 ≤ q.2 + 1 := fun p q ⟨m, _, h⟩ => by
    rcases h with h | h <;> have h1 := congrArg (fun z : Cell × Cell => z.1.2) h <;>
      have h2 := congrArg (fun z : Cell × Cell => z.2.2) h <;> simp only [(hrow m).1, (hrow m).2] at h1 h2 <;> omega
  obtain ⟨x, y, hx, hy, hxy⟩ := ivt_path (StepRel ends S) (fun c : Cell => c.2) hstepRow ρ n hpath hu hv
  have hxP : P x := by
    rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨_, ⟨⟨m, _, h1 | h1⟩, _⟩, _⟩
    · omega
    · have hPm := hP m; rw [h1] at hPm; exact hPm.1
    · have hPm := hP m; rw [h1] at hPm; exact hPm.2
  suffices ∀ {b c : Cell}, Relation.ReflTransGen (fun p q => StepRel ends S p q ∧ ρ ≤ p.2 ∧ p.2 ≤ ρ + n ∧ ρ ≤ q.2 ∧ q.2 ≤ ρ + n) b c →
      ∀ (hb : P b), ρ ≤ b.2 ∧ b.2 ≤ ρ + n →
      ∃ (hc : P c) (w : (liftedStripGraph hNp hMp A a (a + 3 * (n : ℤ))).Walk (φ b hb) (φ c hc)),
        ∀ z ∈ w.support, ρ ≤ z.1.2 ∧ z.1.2 ≤ ρ + n by
    obtain ⟨hyP, w, hw⟩ := this hxy hxP (by omega)
    exact ⟨φ x hxP, φ y hyP, (hφy x hxP).trans hx, (hφy y hyP).trans hy, w, hw⟩
  intro b c hbc; induction hbc with
  | refl => intro hb hbr; exact ⟨hb, .nil, fun z hz => by rw [SimpleGraph.Walk.support_nil] at hz; rw [List.mem_singleton.1 hz, hφy]; exact hbr⟩
  | @tail c d _ hcd ih =>
    intro hb hbr
    obtain ⟨hc, w, hw⟩ := ih hb hbr
    obtain ⟨⟨m, hmS, h1 | h1⟩, _, _, hd1, hd2⟩ := hcd
    · have h1c : c = (ends m).1 := (congrArg Prod.fst h1).symm
      have h2d : d = (ends m).2 := (congrArg Prod.snd h1).symm
      have hd : P d := h2d ▸ (hP m).2
      have hstep : (liftedStripGraph hNp hMp A a (a + 3 * (n : ℤ))).Adj (φ c hc) (φ d hd) := by
        have e1 : φ c hc = φ (ends m).1 (hP m).1 := by congr 1
        have e2 : φ d hd = φ (ends m).2 (hP m).2 := by congr 1
        rw [e1, e2]; exact hadj m hmS
      exact ⟨hd, w.concat hstep, fun z hz => by
        rw [SimpleGraph.Walk.support_concat] at hz
        rcases List.mem_append.1 hz with hz' | hz'
        · exact hw z hz'
        · rw [List.mem_singleton.1 hz', hφy]; exact ⟨hd1, hd2⟩⟩
    · have h1c : c = (ends m).2 := (congrArg Prod.snd h1).symm
      have h2d : d = (ends m).1 := (congrArg Prod.fst h1).symm
      have hd : P d := h2d ▸ (hP m).1
      have hstep : (liftedStripGraph hNp hMp A a (a + 3 * (n : ℤ))).Adj (φ c hc) (φ d hd) := by
        have e1 : φ c hc = φ (ends m).2 (hP m).2 := by congr 1
        have e2 : φ d hd = φ (ends m).1 (hP m).1 := by congr 1
        rw [e1, e2]; exact (hadj m hmS).symm
      exact ⟨hd, w.concat hstep, fun z hz => by
        rw [SimpleGraph.Walk.support_concat] at hz
        rcases List.mem_append.1 hz with hz' | hz'
        · exact hw z hz'
        · rw [List.mem_singleton.1 hz', hφy]; exact ⟨hd1, hd2⟩⟩

private def toRVd (z : Cell) (hz : ¬ IsPrimal z) : RotatedVertex :=
  ⟨(z.1 + 1, z.2), Int.even_iff.2 (by unfold IsPrimal at hz; dsimp; omega)⟩

private lemma dual_adj_strip (hNp : 0 < N) (hMp : 0 < M) (Q : Rect) (A : RCConfig N M) (a b : ℤ)
    (hcol : a ≤ Q.x0 + 1 ∧ Q.x0 + Q.w + 1 ≤ b) {m : Cell} (hm : m ∈ Q.inner \ boardOf Q hNp hMp A) :
    (liftedStripGraph hNp hMp (translatedDualConfig A) a b).Adj
      (toRVd (dualEnds m).1 (dualEnds_fst_not_primal m))
      (toRVd (dualEnds m).2 (dualEnds_snd_not_primal m)) := by
  obtain ⟨hmin, hmA⟩ := Finset.mem_sdiff.1 hm
  have hd := Q.dData.mem m hmin
  have h1 := Rect.mem_cells.1 (Rect.mem_dcells.1 hd.1).1; have h2 := Rect.mem_cells.1 (Rect.mem_dcells.1 hd.2).1
  have hAm : A (toFin hNp hMp m) = false := by by_contra hne; exact hmA (Finset.mem_filter.2 ⟨hmin, by simpa using hne⟩)
  have hsucc : periodicCoordinate hNp (m.1 + 1) = nxt (periodicCoordinate hNp m.1) := by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    apply Fin.ext; apply Int.ofNat.inj
    change ((periodicCoordinate hNp (m.1 + 1)).val : ℤ) = ((finRotate (N' + 1) (periodicCoordinate hNp m.1)).val : ℤ)
    rw [finRotate_apply, periodicCoordinate_val, Fin.val_add]; push_cast
    rw [periodicCoordinate_val, Int.add_emod m.1 1]; push_cast; rfl
  refine ⟨?_, ?_, ⟨by change a ≤ (dualEnds m).1.1 + 1; omega, by change (dualEnds m).1.1 + 1 ≤ b; omega⟩,
      ⟨by change a ≤ (dualEnds m).2.1 + 1; omega, by change (dualEnds m).2.1 + 1 ≤ b; omega⟩⟩
  · unfold toRVd dualEnds; change |_| = 1 ∧ |_| = 1; split_ifs <;> dsimp <;> (constructor <;> rw [abs_eq (by norm_num)] <;> omega)
  · have hidx : liftedEdgeIndex hNp hMp (toRVd (dualEnds m).1 (dualEnds_fst_not_primal m))
        (toRVd (dualEnds m).2 (dualEnds_snd_not_primal m)) = (periodicCoordinate hNp (m.1 + 1), periodicCoordinate hMp m.2) := by
      unfold liftedEdgeIndex toRVd dualEnds; split_ifs <;> dsimp
      · rw [max_eq_right (by omega), max_eq_left (by omega)]
      · rw [max_eq_left (by omega), max_eq_left (by omega)]
    rw [hidx, hsucc]; unfold translatedDualConfig
    rw [shiftRCConfig_nxt (dualConfig A) (periodicCoordinate hNp m.1, periodicCoordinate hMp m.2)]
    simp only [dualConfig, toFin] at hAm ⊢; rw [hAm]; rfl

/-! ## 4. The crossing estimate (3.19) -/

private theorem core_bound (q : Set.Ici (1 : ℝ)) (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (n s : ℕ) (hn : 0 < n) (hs : s % 2 = 1) (hs1 : s + 1 ≤ 3 * n)
    (hs2 : 2 * n < s) (hN3 : 3 * n ≤ N) (hM3 : 3 * n ≤ M)
    (ρF : ℤ) (hρFe : Even ρF) (hρF1 : (n : ℤ) - 1 ≤ ρF) (hρF2 : ρF + n ≤ (s : ℤ) - n + 1)
    (aT : ℤ) (haT : aT = 0 ∨ aT = 1) (hρTe : Even (aT + ((s : ℤ) - n))) :
    1 / (1 + q.val + 2 * q.val ^ 2) ≤ torusRCProbability hN hM q {A | vCross hNp hMp n 0 0 A} := by
  let Q : Rect := ⟨0, 0, s, s⟩
  have hg : Q.Geo n n := ⟨by dsimp [Q]; omega, hn, hn, by dsimp [Q]; omega⟩
  have hQN : Q.w + 1 ≤ N := by dsimp [Q]; omega
  have hQM : Q.h + 1 ≤ M := by dsimp [Q]; omega
  set p₀ := torusRCProbability hN hM q {A | vCross hNp hMp n 0 0 A}
  have hq0 : 0 < q.val := lt_of_lt_of_le zero_lt_one q.property
  have hdual : ∀ E : Set (RCConfig N M), torusRCProbability hN hM q {A | translatedDualConfig A ∈ E} ≤
      q.val ^ 2 * torusRCProbability hN hM q E := fun E => by
    have h := torusRCProbability_translatedDual_lower hN hM q E
    rw [div_le_iff₀ (pow_pos hq0 2)] at h; exact by change torusRCProbability hN hM q (translatedDualConfig ⁻¹' E) ≤ _; linarith
  have hF : torusRCProbability hN hM q {A | Q.crossEv n n (boardOf Q hNp hMp A)} ≤ p₀ :=
    (torusRCProbability_mono hN hM q (F := {A | vCross hNp hMp n 0 ρF A}) fun A hA => by
      obtain ⟨u, v, hu, hv, hpath⟩ := hA
      exact stepPath_to_vCross hNp hMp A primalEnds (boardOf Q hNp hMp A) IsPrimal toRV (fun _ _ => rfl)
        primalEnds_row (fun m => ⟨primalEnds_fst_primal m, primalEnds_snd_primal m⟩) n hn 0 ρF (fun m hm => by
          obtain ⟨hmin, hmA⟩ := Finset.mem_filter.1 hm; have hd := Q.pData.mem m hmin
          have h1 := Rect.mem_cells.1 (Rect.mem_pcells.1 hd.1).1; have h2 := Rect.mem_cells.1 (Rect.mem_pcells.1 hd.2).1
          exact ⟨rotAdj_primalEnds m, by rwa [liftedEdgeIndex_primalEnds], ⟨by dsimp [toRV, Q] at *; omega, by dsimp [toRV, Q] at *; omega⟩,
            ⟨by dsimp [toRV, Q] at *; omega, by dsimp [toRV, Q] at *; omega⟩⟩)
        (by dsimp [Q] at hu; omega) (by dsimp [Q] at hv; omega) hpath).trans
      (prob_vCross_le hN hM hNp hMp q n 0 ρF (by simpa using hρFe))
  have hB : torusRCProbability hN hM q {A | ¬ Q.barB n (boardOf Q hNp hMp A)} ≤ q.val ^ 2 * p₀ :=
    (torusRCProbability_mono hN hM q (F := {A | translatedDualConfig A ∈ {A | vCross hNp hMp n 0 0 A}}) fun A hA => by
      unfold Rect.barB at hA; push Not at hA; obtain ⟨t, ht, htD⟩ := hA
      obtain ⟨_, p, hp, hpath⟩ := Finset.mem_filter.1 htD
      have hsub : (Q.botB n).inner \ boardOf Q hNp hMp A ⊆ Q.inner \ boardOf Q hNp hMp A :=
        Finset.sdiff_subset_sdiff (fun m hm => Rect.mem_inner.2 (by have := Rect.mem_inner.1 hm; dsimp [Rect.botB, Q] at *; omega)) (Finset.Subset.refl _)
      exact stepPath_to_vCross hNp hMp (translatedDualConfig A) dualEnds _ (fun z => ¬ IsPrimal z) toRVd (fun _ _ => rfl)
        dualEnds_row (fun m => ⟨dualEnds_fst_not_primal m, dualEnds_snd_not_primal m⟩) n hn 0 0
        (fun m hm => dual_adj_strip hNp hMp Q A 0 (0 + 3 * (n : ℤ)) ⟨by dsimp [Q]; omega, by dsimp [Q]; omega⟩ (hsub hm))
        (by have := (Finset.mem_filter.1 hp).2; dsimp [Q] at *; omega)
        (by have := (Finset.mem_filter.1 ht).2; dsimp [Q] at *; omega) hpath).trans (hdual _)
  have hT : torusRCProbability hN hM q {A | ¬ Q.barT n (boardOf Q hNp hMp A)} ≤ q.val ^ 2 * p₀ := by
    refine ((torusRCProbability_mono hN hM q (F := {A | translatedDualConfig A ∈ {A | vCross hNp hMp n aT ((s : ℤ) - n) A}}) fun A hA => by
      unfold Rect.barT at hA; push Not at hA; obtain ⟨t, ht, htD⟩ := hA
      obtain ⟨_, p, hp, hpath⟩ := Finset.mem_filter.1 htD
      have hsym : ∀ {x y}, Relation.ReflTransGen (StepRel dualEnds ((Q.topT n).inner \ boardOf Q hNp hMp A)) x y →
          Relation.ReflTransGen (StepRel dualEnds ((Q.topT n).inner \ boardOf Q hNp hMp A)) y x := fun hr => by
        induction hr with | refl => exact .refl | tail _ hs ih => exact .head (stepRel_symm hs) ih
      have hsub : (Q.topT n).inner \ boardOf Q hNp hMp A ⊆ Q.inner \ boardOf Q hNp hMp A :=
        Finset.sdiff_subset_sdiff (fun m hm => Rect.mem_inner.2 (by have := Rect.mem_inner.1 hm; dsimp [Rect.topT, Q] at *; omega)) (Finset.Subset.refl _)
      exact stepPath_to_vCross hNp hMp (translatedDualConfig A) dualEnds _ (fun z => ¬ IsPrimal z) toRVd (fun _ _ => rfl)
        dualEnds_row (fun m => ⟨dualEnds_fst_not_primal m, dualEnds_snd_not_primal m⟩) n hn aT ((s : ℤ) - n)
        (fun m hm => dual_adj_strip hNp hMp Q A aT (aT + 3 * (n : ℤ)) ⟨by dsimp [Q]; omega, by dsimp [Q]; omega⟩ (hsub hm))
        (by have := (Finset.mem_filter.1 ht).2; dsimp [Q] at *; omega)
        (by have := (Finset.mem_filter.1 hp).2; dsimp [Q] at *; omega) (hsym hpath)).trans (hdual _)).trans ?_
    exact mul_le_mul_of_nonneg_left (prob_vCross_le hN hM hNp hMp q n aT ((s : ℤ) - n) hρTe) (sq_nonneg _)
  have hcov : 1 ≤ torusRCProbability hN hM q {A | Q.barAll n n (boardOf Q hNp hMp A)} +
      torusRCProbability hN hM q {A | ¬ Q.barB n (boardOf Q hNp hMp A)} +
      torusRCProbability hN hM q {A | ¬ Q.barT n (boardOf Q hNp hMp A)} := by
    rw [torusRCProbability_eq_sum, torusRCProbability_eq_sum, torusRCProbability_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← sum_torusRCMass hN hM q]
    refine Finset.sum_le_sum fun A _ => ?_
    have hnn : ∀ E : Set (RCConfig N M), 0 ≤ E.indicator (torusRCMass hN hM q) A :=
      fun E => Set.indicator_nonneg (fun B _ => (torusRCMass_pos hN hM q B).le) A
    by_cases h1 : Q.barB n (boardOf Q hNp hMp A)
    · by_cases h2 : Q.barT n (boardOf Q hNp hMp A)
      · rw [Set.indicator_of_mem (show A ∈ {A | Q.barAll n n (boardOf Q hNp hMp A)} from ⟨h1, h2⟩)]
        linarith [hnn {A | ¬ Q.barB n (boardOf Q hNp hMp A)}, hnn {A | ¬ Q.barT n (boardOf Q hNp hMp A)}]
      · rw [Set.indicator_of_mem (show A ∈ {A | ¬ Q.barT n (boardOf Q hNp hMp A)} from h2)]
        linarith [hnn {A | Q.barAll n n (boardOf Q hNp hMp A)}, hnn {A | ¬ Q.barB n (boardOf Q hNp hMp A)}]
    · rw [Set.indicator_of_mem (show A ∈ {A | ¬ Q.barB n (boardOf Q hNp hMp A)} from h1)]
      linarith [hnn {A | Q.barAll n n (boardOf Q hNp hMp A)}, hnn {A | ¬ Q.barT n (boardOf Q hNp hMp A)}]
  have hmain := (torus_bl q hN hM hNp hMp hN4 hM4 Q hg hQN hQM).trans hF
  have hκ := Rect.crossing_ge Q q rfl hs (by dsimp [Q]; omega)
  set κ := (FK.measure Q.pG (critParams q) Q.sepBC Q.crossP).toReal
  set Pbar := torusRCProbability hN hM q {A | Q.barAll n n (boardOf Q hNp hMp A)}
  have hp0nn : 0 ≤ p₀ := torusRCProbability_nonneg hN hM q _
  rw [div_le_iff₀ (by positivity)]
  by_cases hcase : 1 - 2 * (q.val ^ 2 * p₀) ≤ 0
  · nlinarith [sq_nonneg q.val]
  · push Not at hcase
    have h2 : 1 / (1 + q.val) * (1 - 2 * (q.val ^ 2 * p₀)) ≤ p₀ :=
      ((mul_le_mul_of_nonneg_right hκ hcase.le).trans (mul_le_mul_of_nonneg_left (by linarith) ((by positivity : (0 : ℝ) ≤ 1 / (1 + q.val)).trans hκ))).trans hmain
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + q.val by positivity)
    field_simp at h3; nlinarith

/-- **Equation (3.19)**: the crossing estimate for the torus. -/
theorem h319_proved (q : Set.Ici (1 : ℝ)) : h319 q := by
  have hq0 : 0 < q.val := lt_of_lt_of_le zero_lt_one q.property
  refine ⟨min (fkOpenEnergy (torusRCBridgeParameters q)) (1 / (1 + q.val + 2 * q.val ^ 2)),
    lt_min (fkOpenEnergy_pos _) (by positivity), ?_⟩
  intro N M n hN hM hN4 hM4 hn h3N h3M hNpos hMpos
  have heq : {A | torusRCVerticalRectangleCrossing hNpos hMpos n A} = {A | vCross hNpos hMpos n 0 0 A} := by
    ext A; unfold vCross torusRCVerticalRectangleCrossing
    rw [show (0 : ℤ) + 3 * (n : ℤ) = 3 * (n : ℤ) from zero_add _]; simp only [zero_add]
  change _ ≤ torusRCProbability hN hM q {A | torusRCVerticalRectangleCrossing hNpos hMpos n A}
  rw [heq]
  by_cases hn1 : n = 1
  · subst hn1; refine (min_le_left _ _).trans ?_
    have h := torusRCProbability_allOpen_ge hN hM hN4 hM4 q {(periodicCoordinate hNpos 1, periodicCoordinate hMpos 1)}
    rw [Finset.card_singleton, pow_one] at h
    refine h.trans (torusRCProbability_mono hN hM q fun A hA => ?_)
    let u : RotatedVertex := ⟨(0, 0), ⟨0, rfl⟩⟩
    let v : RotatedVertex := ⟨(1, 1), ⟨1, rfl⟩⟩
    have hadj : (liftedStripGraph hNpos hMpos A 0 (0 + 3 * ((1 : ℕ) : ℤ))).Adj u v :=
      ⟨⟨by norm_num, by norm_num⟩, by simpa [liftedEdgeIndex, u, v] using hA _ (Finset.mem_singleton_self _),
        ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    exact ⟨u, v, rfl, rfl, .cons hadj .nil, fun z hz => by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> constructor <;> norm_num [u, v]⟩
  · refine (min_le_right _ _).trans ?_
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact core_bound q hN hM hNpos hMpos hN4 hM4 n (3 * n - 1) hn (by omega) (by omega) (by omega) h3N h3M
        (n : ℤ) ⟨k, by omega⟩ (by omega) (by omega) 1 (.inr rfl) ⟨n, by omega⟩
    · exact core_bound q hN hM hNpos hMpos hN4 hM4 n (3 * n - 2) hn (by omega) (by omega) (by omega) h3N h3M
        ((n : ℤ) - 1) ⟨k, by omega⟩ (by omega) (by omega) 0 (.inl rfl) ⟨2 * k, by omega⟩

end PottsDiscontinuity.TorusCrossing
