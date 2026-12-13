module

public import VaughtConjecture.Knight.GrowthPaddedSuccessor
public import VaughtConjecture.Knight.OwnerwiseDecoding
public import VaughtConjecture.Knight.PaddedLifts
public import VaughtConjecture.Knight.CappedLiftComposition

@[expose] public section

namespace VaughtConjecture.Knight.GrowthPaddedTower
open Transform Value ExtOrd CappedDonor Growth GrowthOrderedBase GrowthHigherSources
open GrowthPaddedSuccessor AmalgamationPlan CoatomBoundaryExtension GradeTailRestoration
open SharpWitnessComposition
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι}
  {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft
    I.commonRight I.visibleRight I.faceRight X)
  (hA : 2 ≤ A.card) (hB : B ⊂ A) (hC : C ⊂ A)

local notation "Ctx" => ctx I X T hA hB hC

abbrev base := (Ctx).base
abbrev baseRows := (Ctx).baseRows
abbrev base_full_grade := (Ctx).base_full_grade
abbrev Layer (k : ℕ) := PaddedLadder.Layer Ctx k
abbrev build (t : ℕ) (ht : t + 2 ≤ A.card) : Layer I X T hA hB hC (t + 2) := (Ctx).build t ht

abbrev build_plan := (Ctx).build_plan
abbrev face_map {T' : Finset ι} {E : CellScheme T'} {oldRows : Semantics E}
    (G : ExactSemanticFace oldRows I.rows) (hT : ¬ A ⊆ T') := PaddedLifts.buildFace_map Ctx G hT

theorem build_coded (t : ℕ) (ht : t + 2 ≤ A.card) : (build I X T hA hB hC t ht).rows.IsCoded :=
  PaddedLifts.build_coded Ctx I.coded (fun _ a => PaddedLifts.inventory_coded_label a.property.1) t ht

def donorFace (t : ℕ) (ht : t + 2 ≤ A.card) :
    ExactSemanticFace I.leftRows (build I X T hA hB hC t ht).rows :=
  PaddedLifts.buildFace Ctx I.leftFace hB.not_ge t ht

def privateFace (t : ℕ) (ht : t + 2 ≤ A.card) :
    ExactSemanticFace I.rightRows (build I X T hA hB hC t ht).rows :=
  PaddedLifts.buildFace Ctx I.rightFace hC.not_ge t ht

theorem donor_order (t : ℕ) (ht : t + 2 ≤ A.card) : StrictMono (donorFace I X T hA hB hC t ht).map :=
  PaddedLifts.buildFace_strictMono Ctx I.leftFace hB.not_ge I.left_order t ht

theorem private_order (t : ℕ) (ht : t + 2 ≤ A.card) : StrictMono (privateFace I X T hA hB hC t ht).map :=
  PaddedLifts.buildFace_strictMono Ctx I.rightFace hC.not_ge I.right_order t ht

theorem full_occupied (t : ℕ) (ht : t + 2 ≤ A.card) (j : ℕ) (hj : 1 ≤ j) (hjt : j ≤ t + 2) :
    ∃ d, (build I X T hA hB hC t ht).carrier.cell d = (A, j) := by
  obtain ⟨d, hd, _⟩ := (build I X T hA hB hC t ht).ceiling_at le_rfl
    zero (zero_admitted X (t + 2)) (fun f => by cases f <;> exact bot_ne_top)
    (G := ∅) (H := ⊤) (by simp) (by simp [SelfVis]) (fun _ => le_top) j hj hjt
  exact ⟨d, hd⟩

/-! ## Original-face lifting at all cutoffs -/

private def repairAnchor {j b : ℕ} {a : Field I.right.scheme I.left.scheme → ExtOrd}
    {S : State I.right.scheme I.left.scheme} (r : ProtectedRepair X a S j b) : Catalogue X j :=
  ⟨r.encoded.profile, r.canonical, r.encoded, r.admitted, rfl⟩

private def SideAt {a k : ℕ} {E : SemScheme a} {K : CellScheme A} (orig : Cell I.boundary → Cell K)
    (horig : ∀ d, K.cell (orig d) = I.boundary.cell d)
    {V : Finset ι} {e : Fin a ↪ ι} {he : Finset.univ.image e = V}
    (G : ExactSemanticFace (PointImageSemantics.rows E.scheme e he E.rows) I.rows)
    (d : E.scheme.below (Finset.univ, k)) : K.below (A, k) :=
  ⟨orig (G.map d.1), by
    rw [horig]; exact ⟨I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan _),
      (congrArg Prod.snd (G.index d.1)).le.trans d.2.2⟩⟩

private theorem sideAt_grade {a k : ℕ} {E : SemScheme a} {K : CellScheme A} (orig : Cell I.boundary → Cell K)
    (horig : ∀ d, K.cell (orig d) = I.boundary.cell d)
    {V : Finset ι} {e : Fin a ↪ ι} {he : Finset.univ.image e = V}
    (G : ExactSemanticFace (PointImageSemantics.rows E.scheme e he E.rows) I.rows)
    (d : E.scheme.below (Finset.univ, k)) :
    K.grade (SideAt I orig horig G d).1 = E.scheme.grade d.1 :=
  (congrArg Prod.snd (horig (G.map d.1))).trans (congrArg Prod.snd (G.index d.1))

private def SideLowerLift {a k : ℕ} {E : SemScheme a} {K : CellScheme A} (rws : Semantics K)
    (atE : E.scheme.below (Finset.univ, k) → K.below (A, k)) : Prop :=
  ∀ (p : E.scheme.below (Finset.univ, k) → ExtOrd) (q : K.below (A, k) → ExtOrd) (γ : ExtOrd),
    RespectsSemanticsBelow E.rows (Finset.univ, k) p → RespectsSemanticsBelow rws (A, k) q →
    SelfVis k γ → (∀ d, min (q (atE d)) γ = min (p d) γ) →
    ∃ r, RespectsSemanticsBelow rws (A, k) r ∧ (∀ d, r (atE d) = p d) ∧ ∀ d, min (r d) γ = min (q d) γ

private theorem side_lift_core {a k : ℕ} {E : SemScheme a} {K prevK : CellScheme A}
    {rws : Semantics K} {prevRows : Semantics prevK}
    {V : Finset ι} {e : Fin a ↪ ι} {he : Finset.univ.image e = V}
    (G : ExactSemanticFace (PointImageSemantics.rows E.scheme e he E.rows) I.rows)
    (orig : Cell I.boundary → Cell K) (horig : ∀ d, K.cell (orig d) = I.boundary.cell d)
    (prevAt : E.scheme.below (Finset.univ, k) → prevK.below (A, k))
    (eLo : prevK.below (A, k) ≃ K.below (A, k))
    (hresp : ∀ p, RespectsSemanticsBelow prevRows (A, k) p ↔ RespectsSemanticsBelow rws (A, k) (p ∘ eLo.symm))
    (hid : ∀ d : E.scheme.below (Finset.univ, k),
      lowerIncl (Nat.le_succ k) (eLo (prevAt d)) =
        SideAt I orig horig G (CellScheme.below.mono (show GradedLe (Finset.univ, k) (Finset.univ, k + 1) from ⟨Finset.Subset.refl _, Nat.le_succ k⟩) d))
    (hprev : SideLowerLift prevRows prevAt)
    (src : Catalogue X (k + 1) → Cell K → ExtOrd)
    (src_lawful : ∀ a, RespectsSemanticsBelow rws (A, k + 1) (fun d => src a d.1))
    (src_short : ∀ a d, Short (k + 1) (src a d))
    (src_supp : ∀ a d, OrbitPrefixSupport.Supported (k + 1)
      (PairedSlotComparison.sourceGrid (k + 1) (Fintype.card (Field I.right.scheme I.left.scheme)) : Set ExtOrd)
      (fields X (k + 1) a) (src a d))
    (src_pref : ∀ a' a {h}, h ∈ PairedSlotComparison.sourceGrid (k + 1) (Fintype.card (Field I.right.scheme I.left.scheme)) →
      SourcePrefixRows.Agree (fields X (k + 1) a') (fields X (k + 1) a) h → ∀ d, min (src a' d) h = min (src a d) h)
    (src_orig : ∀ a d, src a (orig d) = fields X (k + 1) a (field I d))
    (hchart : ∀ {q : K.below (A, k + 1) → ExtOrd}, RespectsSemanticsBelow rws (A, k + 1) q →
      ∃ a σ H, Witness (gTop (k + 1)) σ ∧ (∀ d, K.grade d.1 = k + 1 → q d ≤ H) ∧
        ∀ d, σ (src a d.1) = min (q d) H)
    (hsect : ∀ {S : State I.right.scheme I.left.scheme}, Admitted X (k + 1) S →
      ∃ w, RespectsSemanticsBelow rws (A, k + 1) w ∧
        ∀ d : I.boundary.below (A, k + 1), w ⟨orig d.1, by rw [horig]; exact d.2⟩ = S.profile (field I d.1))
    (sideVal : State I.right.scheme I.left.scheme → E.scheme.below (Finset.univ, k + 1) → ExtOrd)
    (sideField : Cell E.scheme → Field I.right.scheme I.left.scheme)
    (hsideLawful : ∀ {S}, Admitted X (k + 1) S → RespectsSemanticsBelow E.rows (Finset.univ, k + 1) (sideVal S))
    (hsideRead : ∀ {S}, Admitted X (k + 1) S → ∀ d : E.scheme.below (Finset.univ, k + 1),
      S.profile (field I (G.map d.1)) = sideVal S d)
    (hsideEq : ∀ {S}, Admitted X (k + 1) S → ∀ d : E.scheme.below (Finset.univ, k + 1),
      S.profile (sideField d.1) = sideVal S d)
    (hbot : ∀ {p : E.scheme.below (Finset.univ, k + 1) → ExtOrd},
      RespectsSemanticsBelow E.rows (Finset.univ, k + 1) p → (∃ d : E.scheme.below (Finset.univ, k + 1), E.scheme.grade d.1 = k + 1) →
      ∃ S, Admitted X (k + 1) S ∧ ∀ d, sideVal S d = p d)
    (hprot : ∀ {S : State I.right.scheme I.left.scheme}, Admitted X (k + 1) S →
      S.profile ∈ CanonicalPairedProfiles.inventory (Field I.right.scheme I.left.scheme) (k + 1) →
      (∃ d : E.scheme.below (Finset.univ, k + 1), E.scheme.grade d.1 = k + 1) →
      ∀ (b : ℕ) (v : E.scheme.below (Finset.univ, k + 1) → ExtOrd),
        RespectsSemanticsBelow E.rows (Finset.univ, k + 1) v →
        (∀ d, min (v d) (CanonicalPairedInverse.grid (k + 1) b) = min (sideVal S d) (CanonicalPairedInverse.grid (k + 1) b)) →
        ∃ S', Admitted X (k + 1) S' ∧ (∀ d, sideVal S' d = v d) ∧
          Nonempty (ProtectedRepair X S.profile S' (k + 1) b)) :
    SideLowerLift rws (SideAt (k := k + 1) I orig horig G) := by
  intro p q γ hp hq hγ hag
  let atE := SideAt (k := k + 1) I orig horig G
  have hgr := sideAt_grade (k := k + 1) I orig horig G
  have hrest {u : K.below (A, k + 1) → ExtOrd} {M : ExtOrd}
      (hu : RespectsSemanticsBelow rws (A, k + 1) u) (hM : SelfVis (k + 1) M)
      (hread : ∀ d, u (atE d) = min (p d) M) (hbound : ∀ d, u d ≤ M)
      (hmax : ∀ d, E.scheme.grade d.1 = k + 1 → p d ≤ M) :=
    PaddedLifts.restore_of_splice (show GradedLe (Finset.univ, k) (Finset.univ, k + 1) from ⟨Finset.Subset.refl _, Nat.le_succ k⟩) le_rfl
      atE prevAt hgr eLo hresp hid
      (fun d hd => ⟨⟨d.1, Finset.subset_univ _, hd⟩, rfl, Subtype.ext (congrArg Subtype.val (hid ⟨d.1, Finset.subset_univ _, hd⟩)).symm⟩)
      hprev hp hu hM hread hbound hmax
  refine PaddedLifts.all_cap_lift_of atE hq hγ hag
    (fun ⟨d₀, hg₀, _⟩ => by
      obtain ⟨S, hS, hr⟩ := hbot hp ⟨d₀, hg₀⟩
      obtain ⟨w, hw, hread⟩ := hsect hS
      exact ⟨w, hw, fun d => (hread ⟨_, I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan _),
        (congrArg Prod.snd (G.index d.1)).le.trans d.2.2⟩).trans ((hsideRead hS d).trans (hr d))⟩)
    (fun hpos ⟨d₀, hg₀, hv₀⟩ => PaddedLifts.active_lift_of_restore atE hp hq hγ hpos ⟨d₀, hg₀, hv₀⟩ hag
      (PaddedLifts.exists_max_univ (Nat.succ_pos k) hp)
      (fun c hc hg hpc => PaddedLifts.owner_capped_of_protected (Fld := Field I.right.scheme I.left.scheme)
        atE hgr (fields X (k + 1)) src src_lawful src_short src_supp src_pref hchart (fun a => by
          obtain ⟨S, hS, he⟩ := a.property.2
          have hcanon : S.profile ∈ CanonicalPairedProfiles.inventory (Field I.right.scheme I.left.scheme) (k + 1) := he.symm ▸ a.property.1
          have ha' : a = ⟨S.profile, hcanon, S, hS, rfl⟩ := Subtype.ext he.symm; subst ha'
          refine ⟨sideVal S, hsideLawful hS, fun d => (src_orig _ _).trans (hsideRead hS d),
            fun d => hsideEq hS d ▸ CanonicalPairedProfiles.inventory_coded _ _ hcanon (sideField d.1),
            fun d => hsideEq hS d ▸ CanonicalPairedProfiles.inventory_short _ _ hcanon (sideField d.1),
            fun b _ v hv hpre => ?_⟩
          obtain ⟨S', hS', he', ⟨r⟩⟩ := hprot hS hcanon ⟨d₀, hg₀⟩ b v hv hpre
          exact ⟨repairAnchor I X r, r.decoder, r.witness, r.reaches, r.grid_fixed, r.boundary_fixed, r.prefix_eq,
            fun d => ((congrArg r.decoder (src_orig _ _)).trans (r.readback _)).trans ((hsideRead hS' d).trans (he' d))⟩)
        c hc hg hp hq hγ hpos hpc hag)
      (fun hu hM hread hbound hmax => hrest hu hM hread hbound hmax))
    (fun hi hu hread hbound => hrest hu hγ hread hbound hi)

private theorem exists_section2 {S : State I.right.scheme I.left.scheme} (hS : Admitted X 2 S) :
    ∃ w, RespectsSemanticsBelow (rows I X T hA hB hC) (A, 2) w ∧
      ∀ d : I.boundary.below (A, 2),
        w ⟨original I X T hA hB hC d.1, by rw [original_index]; exact d.2⟩ = S.profile (field I d.1) := by
  obtain ⟨Q, hQ, hcanon, δ, hδ, hread, hreflect⟩ := Growth.exists_supported_decoder X (by decide : 1 ≤ 2) hS
  let a : Catalogue X 2 := ⟨Q.profile, hcanon, Q, hQ, rfl⟩
  exact ⟨_, PaddedLifts.decoded_lawful_two Ctx a hδ hreflect
    (by simpa only [a, hread] using boundary_lawful_at I X T hS),
    fun d => (congrArg δ (original_readback I X T hA hB hC a d.1)).trans (hread _)⟩

section LayerLift
variable {I X T hA hB hC} {k : ℕ} (P : Layer I X T hA hB hC k)

private def stepOrig (hnext : k + 1 ≤ A.card) (d : Cell I.boundary) : Cell (P.stepCarrier hnext) :=
  P.stepOld hnext (P.baseMap (RelativeLadderLayer.old I.boundary (by omega) d))

private theorem stepOrig_index (hnext : k + 1 ≤ A.card) (d : Cell I.boundary) :
    (P.stepCarrier hnext).cell (stepOrig P hnext d) = I.boundary.cell d := by
  rw [stepOrig, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index, P.base_index, RelativeLadderLayer.old_index]

private theorem stepSource_orig (hk : 2 ≤ k) (hnext : k + 1 ≤ A.card)
    (a : Catalogue X (k + 1)) (d : Cell I.boundary) :
    P.stepSource hk hnext a (stepOrig P hnext d) = fields X (k + 1) a (field I d) :=
  (P.stepSource_old hk hnext a _).trans ((P.original_readback (Nat.le_succ k)
    (state X a) (state_admitted X a) (state_proper X a)
    (fun _ hz => (PairedSlotComparison.sourceGrid_visible hz).mono (Nat.le_succ k))
    ((PairedSlotComparison.sourceGrid_visible (PairedSlotComparison.sourceGrid_endpoint le_rfl)).mono (Nat.le_succ k))
    (fun f => by change (state X a).profile f ≤ _; rw [state_profile]; exact anchor_bound X a f) d).trans
    (congrFun (state_profile X a) (field I d)))

private def prevOrig (d : Cell I.boundary) : Cell P.carrier :=
  P.baseMap (RelativeLadderLayer.old I.boundary (by omega) d)

private theorem prevOrig_index (d : Cell I.boundary) : P.carrier.cell (prevOrig P d) = I.boundary.cell d :=
  (P.base_index _).trans (RelativeLadderLayer.old_index I.boundary (by omega) d)

private theorem step_exists_section (hk : 2 ≤ k) (hnext : k + 1 ≤ A.card)
    {S : State I.right.scheme I.left.scheme} (hS : Admitted X (k + 1) S) :
    ∃ w, RespectsSemanticsBelow (P.stepRows hk hnext) (A, k + 1) w ∧
      ∀ d : I.boundary.below (A, k + 1), w ⟨stepOrig P hnext d.1, by rw [stepOrig_index]; exact d.2⟩ = S.profile (field I d.1) := by
  obtain ⟨Q, hQ, hcanon, δ, hδ, hread, hreflect⟩ := Growth.exists_supported_decoder X (Nat.succ_pos k) hS
  let a : Catalogue X (k + 1) := ⟨Q.profile, hcanon, Q, hQ, rfl⟩
  exact ⟨_, PaddedLifts.decoded_lawful_step P hk hnext a hδ hreflect
    (by simpa only [a, hread] using boundary_lawful_at I X T hS),
    fun d => (congrArg δ (stepSource_orig P hk hnext a d.1)).trans (hread _)⟩

private abbrev PrivateLowerLift := SideLowerLift P.rows (SideAt (k := k) I (prevOrig P) (prevOrig_index P) I.rightFace)
private abbrev DonorLowerLift := SideLowerLift P.rows (SideAt (k := k) I (prevOrig P) (prevOrig_index P) I.leftFace)

private theorem step_private_lift (hk : 2 ≤ k) (hnext : k + 1 ≤ A.card)
    (hprev : PrivateLowerLift P) : PrivateLowerLift (P.successor hk hnext) :=
  side_lift_core I X I.rightFace (stepOrig P hnext) (stepOrig_index P hnext)
    (SideAt I (prevOrig P) (prevOrig_index P) I.rightFace) (PaddedLifts.lowerEquiv_step P hnext)
    (PaddedLifts.lower_respects_iff_step P hk hnext) (fun _ => rfl) hprev
    (P.stepSource hk hnext) (P.stepSource_lawful hk hnext) (P.stepSource_short hk hnext)
    (P.stepSource_supported hk hnext) (fun a' a {_} hh hg => P.stepSource_agreement hk hnext a' a hh hg)
    (stepSource_orig P hk hnext) (PaddedLifts.exists_chart_step P hk hnext (Growth.zeroMember X (k + 1) (Nat.succ_pos k)))
    (step_exists_section P hk hnext) (fun S d => S.privateValues d.1) .inl
    (fun hS => hS.private_lawful) (fun hS d => field_private I X T hS d.1) (fun _ _ => rfl)
    (fun hp _ => T.private_bottom_state hp)
    (fun hS hcanon _ _ _ hv hpre => T.private_protected_all (Nat.succ_pos k) hS hcanon hv hpre)

private theorem step_donor_lift (hk : 2 ≤ k) (hnext : k + 1 ≤ A.card)
    (hsmall : n + 1 < X.req.N) (hprev : DonorLowerLift P) : DonorLowerLift (P.successor hk hnext) :=
  side_lift_core I X I.leftFace (stepOrig P hnext) (stepOrig_index P hnext)
    (SideAt I (prevOrig P) (prevOrig_index P) I.leftFace) (PaddedLifts.lowerEquiv_step P hnext)
    (PaddedLifts.lower_respects_iff_step P hk hnext) (fun _ => rfl) hprev
    (P.stepSource hk hnext) (P.stepSource_lawful hk hnext) (P.stepSource_short hk hnext)
    (P.stepSource_supported hk hnext) (fun a' a {_} hh hg => P.stepSource_agreement hk hnext a' a hh hg)
    (stepSource_orig P hk hnext) (PaddedLifts.exists_chart_step P hk hnext (Growth.zeroMember X (k + 1) (Nat.succ_pos k)))
    (step_exists_section P hk hnext) (fun S d => S.donorValues d.1) .inr
    (fun hS => hS.donor_lawful) (fun {S} _ d => field_donor I S d.1) (fun _ _ => rfl)
    (fun hp ⟨d, hg⟩ => T.donor_bottom_state (hg ▸ Growth.donor_grade_lt I.left hsmall d.1) hp)
    (fun hS hcanon ⟨d, hg⟩ _ _ hv hpre =>
      T.donor_protected_before (Nat.succ_pos k) (by have := Growth.donor_grade_lt I.left hsmall d.1; omega) hS hcanon hv hpre)

private theorem native_private (hl : PrivateLowerLift P) :
    CappedLift P.rows (show GradedLe (C, k) (A, k) from ⟨hC.subset, le_rfl⟩) :=
  let G := PaddedLifts.layerFace Ctx P I.rightFace hC.not_ge
  PaddedLifts.lift_of_equiv_at hC.subset (PaddedLifts.fullEquiv I.right I.placeRight I.imageRight G (eff := (Finset.univ, k)) rfl fun _ => Iff.rfl)
    _ (fun _ => rfl) (PaddedLifts.full_respects_iff I.right I.placeRight I.imageRight G (eff := (Finset.univ, k)) rfl fun _ => Iff.rfl) hl

private theorem native_donor (hl : DonorLowerLift P) :
    CappedLift P.rows (show GradedLe (B, k) (A, k) from ⟨hB.subset, le_rfl⟩) :=
  let G := PaddedLifts.layerFace Ctx P I.leftFace hB.not_ge
  PaddedLifts.lift_of_equiv_at hB.subset (PaddedLifts.fullEquiv I.left I.placeLeft I.imageLeft G (eff := (Finset.univ, k)) rfl fun _ => Iff.rfl)
    _ (fun _ => rfl) (PaddedLifts.full_respects_iff I.left I.placeLeft I.imageLeft G (eff := (Finset.univ, k)) rfl fun _ => Iff.rfl) hl

private theorem private_one : CappedLift P.rows (show GradedLe (C, 1) (A, 1) from ⟨hC.subset, le_rfl⟩) :=
  let G := PaddedLifts.layerFace Ctx P I.rightFace hC.not_ge
  PaddedLifts.lift_of_base_equiv hC.subset (PaddedLifts.fullEquiv I.right I.placeRight I.imageRight G (eff := (Finset.univ, 1)) rfl fun _ => Iff.rfl)
    (PaddedLifts.baseEquiv Ctx P) (GrowthOrderedBase.privateAt I X (by omega)) (fun _ => rfl)
    (PaddedLifts.full_respects_iff I.right I.placeRight I.imageRight G (eff := (Finset.univ, 1)) rfl fun _ => Iff.rfl)
    (PaddedLifts.base_respects_iff Ctx P) (fun h1 h2 h3 h4 => GrowthOrderedBase.private_lift I X T (by omega) hB hC h1 h2 h3 h4)

private theorem donor_one (hsmall : n + 1 < X.req.N) :
    CappedLift P.rows (show GradedLe (B, 1) (A, 1) from ⟨hB.subset, le_rfl⟩) :=
  let G := PaddedLifts.layerFace Ctx P I.leftFace hB.not_ge
  PaddedLifts.lift_of_base_equiv hB.subset (PaddedLifts.fullEquiv I.left I.placeLeft I.imageLeft G (eff := (Finset.univ, 1)) rfl fun _ => Iff.rfl)
    (PaddedLifts.baseEquiv Ctx P) (GrowthOrderedBase.donorAt I X (by omega)) (fun _ => rfl)
    (PaddedLifts.full_respects_iff I.left I.placeLeft I.imageLeft G (eff := (Finset.univ, 1)) rfl fun _ => Iff.rfl)
    (PaddedLifts.base_respects_iff Ctx P) (fun h1 h2 h3 h4 => GrowthOrderedBase.donor_lift_of_arity I X T (by omega) hB hC hsmall h1 h2 h3 h4)

end LayerLift

private theorem initial_private : PrivateLowerLift (Ctx).initial :=
  side_lift_core I X I.rightFace (original I X T hA hB hC) (original_index I X T hA hB hC)
    (GrowthOrderedBase.privateAt I X (by omega)) (PaddedLifts.lowerEquiv_two Ctx)
    (PaddedLifts.lower_respects_iff_two Ctx) (fun _ => rfl)
    (fun _ _ _ h1 h2 h3 h4 => GrowthOrderedBase.private_lift I X T (by omega) hB hC h1 h2 h3 h4)
    (source I X T hA hB hC) (source_lawful I X T hA hB hC) (Ctx).source_short
    (source_supported I X T hA hB hC) (fun a' a {_} hh hg => source_prefix I X T hA hB hC a' a hh hg)
    (original_readback I X T hA hB hC) (PaddedLifts.exists_chart_two Ctx (Growth.zeroMember X 2 (by decide)))
    (exists_section2 I X T hA hB hC) (fun S d => S.privateValues d.1) .inl
    (fun hS => hS.private_lawful) (fun hS d => field_private I X T hS d.1) (fun _ _ => rfl)
    (fun hp _ => T.private_bottom_state hp)
    (fun hS hcanon _ _ _ hv hpre => T.private_protected_all (by decide : 1 ≤ 2) hS hcanon hv hpre)

private theorem initial_donor (hsmall : n + 1 < X.req.N) : DonorLowerLift (Ctx).initial :=
  side_lift_core I X I.leftFace (original I X T hA hB hC) (original_index I X T hA hB hC)
    (GrowthOrderedBase.donorAt I X (by omega)) (PaddedLifts.lowerEquiv_two Ctx)
    (PaddedLifts.lower_respects_iff_two Ctx) (fun _ => rfl)
    (fun _ _ _ h1 h2 h3 h4 => GrowthOrderedBase.donor_lift_of_arity I X T (by omega) hB hC hsmall h1 h2 h3 h4)
    (source I X T hA hB hC) (source_lawful I X T hA hB hC) (Ctx).source_short
    (source_supported I X T hA hB hC) (fun a' a {_} hh hg => source_prefix I X T hA hB hC a' a hh hg)
    (original_readback I X T hA hB hC) (PaddedLifts.exists_chart_two Ctx (Growth.zeroMember X 2 (by decide)))
    (exists_section2 I X T hA hB hC) (fun S d => S.donorValues d.1) .inr
    (fun hS => hS.donor_lawful) (fun {S} _ d => field_donor I S d.1) (fun _ _ => rfl)
    (fun hp ⟨d, hg⟩ => T.donor_bottom_state (hg ▸ Growth.donor_grade_lt I.left hsmall d.1) hp)
    (fun hS hcanon ⟨d, hg⟩ _ _ hv hpre =>
      T.donor_protected_before (by decide : 1 ≤ 2) (by have := Growth.donor_grade_lt I.left hsmall d.1; omega) hS hcanon hv hpre)

private theorem build_private (t : ℕ) (ht : t + 2 ≤ A.card) : PrivateLowerLift (build I X T hA hB hC t ht) := by
  induction t with
  | zero => exact initial_private I X T hA hB hC
  | succ t ih => exact step_private_lift _ (by omega) ht (ih (by omega))

private theorem build_donor (hsmall : n + 1 < X.req.N) (t : ℕ) (ht : t + 2 ≤ A.card) :
    DonorLowerLift (build I X T hA hB hC t ht) := by
  induction t with
  | zero => exact initial_donor I X T hA hB hC hsmall
  | succ t ih => exact step_donor_lift _ (by omega) ht hsmall (ih (by omega))

private theorem side_clause {V : Finset ι} (hV : V ⊆ A)
    (hone : CappedLift (build I X T hA hB hC 0 hA).rows (show GradedLe (V, 1) (A, 1) from ⟨hV, le_rfl⟩))
    (hnat : ∀ (t : ℕ) (ht : t + 2 ≤ A.card),
      CappedLift (build I X T hA hB hC t ht).rows (show GradedLe (V, t + 2) (A, t + 2) from ⟨hV, le_rfl⟩))
    (t : ℕ) (ht : t + 2 ≤ A.card) (j : ℕ) (hj : 1 ≤ j) (hjt : j ≤ t + 2) :
    CappedLift (build I X T hA hB hC t ht).rows (show GradedLe (V, j) (A, j) from ⟨hV, le_rfl⟩) := by
  induction t with
  | zero => rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl; exacts [hone, hnat 0 ht]
  | succ t ih =>
    by_cases he : j = t + 1 + 2
    · subst j; exact hnat _ ht
    · exact PaddedLifts.step_lift Ctx (build I X T hA hB hC t (by omega)) (by omega) ht _ (by omega)
        (ih (by omega) (by omega))

theorem private_subface (t : ℕ) (ht : t + 2 ≤ A.card) {S : Finset ι} {i j : ℕ}
    (hS : (S, i) ∈ Plan.gradedPlan R) (hSC : S ⊆ C) (hij : i ≤ j) (hj : j ≤ t + 2) :
    CappedLift (build I X T hA hB hC t ht).rows (show GradedLe (S, i) (A, j) from ⟨hSC.trans hC.subset, hij⟩) := by
  let P := build I X T hA hB hC t ht
  have hCi : (C, i) ∈ Plan.gradedPlan R := Plan.mem_gradedPlan.mpr
    ⟨I.rightPlan_le I.rightScheme.isPlan.domain_mem, (Plan.mem_gradedPlan.mp hS).2.1,
      (Plan.mem_gradedPlan.mp hS).2.2.trans (Finset.card_le_card hSC)⟩
  exact ((PaddedLifts.inherited_lift_of I (PaddedLifts.layerFace Ctx P I.leftFace hB.not_ge)
    (PaddedLifts.layerFace Ctx P I.rightFace hC.not_ge) hS hCi
    (show GradedLe (S, i) (C, i) from ⟨hSC, le_rfl⟩) (Or.inr (Finset.Subset.refl _))).comp
      (side_clause I X T hA hB hC hC.subset (private_one _)
        (fun s hs => native_private _ (build_private I X T hA hB hC s hs))
        t ht i (Plan.mem_gradedPlan.mp hS).2.1 (hij.trans hj))).raise_target (h := hSC.trans hC.subset) hij

theorem donor_subface (hsmall : n + 1 < X.req.N) (t : ℕ) (ht : t + 2 ≤ A.card)
    {S : Finset ι} {i j : ℕ} (hS : (S, i) ∈ Plan.gradedPlan R) (hSB : S ⊆ B)
    (hij : i ≤ j) (hj : j ≤ t + 2) :
    CappedLift (build I X T hA hB hC t ht).rows (show GradedLe (S, i) (A, j) from ⟨hSB.trans hB.subset, hij⟩) := by
  let P := build I X T hA hB hC t ht
  have hBi : (B, i) ∈ Plan.gradedPlan R := Plan.mem_gradedPlan.mpr
    ⟨I.leftPlan_le I.leftScheme.isPlan.domain_mem, (Plan.mem_gradedPlan.mp hS).2.1,
      (Plan.mem_gradedPlan.mp hS).2.2.trans (Finset.card_le_card hSB)⟩
  exact ((PaddedLifts.inherited_lift_of I (PaddedLifts.layerFace Ctx P I.leftFace hB.not_ge)
    (PaddedLifts.layerFace Ctx P I.rightFace hC.not_ge) hS hBi
    (show GradedLe (S, i) (B, i) from ⟨hSB, le_rfl⟩) (Or.inl (Finset.Subset.refl _))).comp
      (side_clause I X T hA hB hC hB.subset (donor_one _ hsmall)
        (fun s hs => native_donor _ (build_donor I X T hA hB hC hsmall s hs))
        t ht i (Plan.mem_gradedPlan.mp hS).2.1 (hij.trans hj))).raise_target (h := hSB.trans hB.subset) hij

end
end VaughtConjecture.Knight.GrowthPaddedTower
