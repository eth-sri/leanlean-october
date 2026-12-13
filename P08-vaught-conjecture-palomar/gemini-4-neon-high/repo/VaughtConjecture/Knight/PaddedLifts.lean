module

public import VaughtConjecture.Knight.PaddedLadder
public import VaughtConjecture.Knight.AmbientGradeCharts
public import VaughtConjecture.Knight.PrivateRowFactorization
public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.GradeSplice
public import VaughtConjecture.Knight.HighLayerBountiful
public import VaughtConjecture.Knight.TargetGradeLifting
public import VaughtConjecture.Knight.SeparatedLayerFace
public import VaughtConjecture.Knight.CanonicalFieldLayer
public import VaughtConjecture.Knight.WholeDonorBoundary

@[expose] public section

namespace VaughtConjecture.Knight.PaddedLifts
open Transform Value ExtOrd SourcePrefixRows SharpWitnessComposition PairedSlotComparison
open CanonicalPairedInverse GradeTailRestoration PaddedLadder
noncomputable section

/-! ## Shared protected decoding -/

theorem inventory_coded_label {X : Type*} [Fintype X] {j : ℕ} {p : X → ExtOrd}
    (hp : p ∈ CanonicalPairedProfiles.inventory X j) (d : X) : IsCodedLabel j (p d) := by
  rcases mem_codedAlphabet_iff.mp (CanonicalPairedProfiles.inventory_coded X j hp d) with
    hb | ⟨b, i, _, hi, he⟩
  · exact Or.inl hb
  · exact Or.inr ⟨b, i, hi, he⟩

/-! ## Shared charts and lower equivalences (base & step) -/

section Charts
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (C : PaddedLadder.Ctx A)

theorem exists_chart_two (a₀ : C.Anchor 2) {q : C.carrier.below (A, 2) → ExtOrd}
    (hq : RespectsSemanticsBelow C.rows (A, 2) q) :
    ∃ a : C.Anchor 2, ∃ σ : ExtOrd → ExtOrd, ∃ M : ExtOrd,
      Witness (gTop 2) σ ∧ (∀ d, C.carrier.grade d.1 = 2 → q d ≤ M) ∧
      ∀ d, σ (C.source a d.1) = min (q d) M := by
  obtain ⟨H⟩ := AmbientGradeCharts.exists_chart hq
    ⟨⟨C.leaf a₀, by rw [C.leaf_index]; exact GradedLe.refl _⟩, C.leaf_index a₀⟩
  obtain ⟨x, hx⟩ | ⟨a, ha⟩ := C.cell_cases H.owner.1
  · have he := H.index; rw [hx, SourceLayerCarrier.cell_toCell] at he
    exact (C.input.separation x (he.symm ▸ GradedLe.refl _)).elim
  · refine ⟨a, H.shift, q H.owner, H.witness, H.dominates, fun d => ?_⟩
    have hr := H.read_capped d d.2.2
    have hr' : ∀ e : C.carrier.below (C.carrier.cell H.owner.1),
        C.rows.E H.owner.1 e = C.source a e.1 := by rw [ha]; exact C.leaf_row a
    rwa [hr' _] at hr

def lowerEquiv_two : C.base.below (A, 1) ≃ C.carrier.below (A, 1) :=
  HighLayerBountiful.equiv C.base (LadderWeightedSuccessor.Input.Node (U := C.Anchor 2) (V := Empty))
    2 (by decide) C.hA (A, 1) fun h => by have := h.2; omega

theorem lower_respects_iff_two (p : C.base.below (A, 1) → ExtOrd) :
    RespectsSemanticsBelow C.baseRows (A, 1) p ↔
      RespectsSemanticsBelow C.rows (A, 1) (p ∘ (lowerEquiv_two C).symm) :=
  respects_iff_of_equiv (lowerEquiv_two C)
    (fun d => (congrArg Prod.snd (HighLayerBountiful.equiv_cell _ _ _ _ _ _ _ d)).symm)
    (fun _ _ => by simp only [CellScheme.scope, lowerEquiv_two, HighLayerBountiful.equiv_cell])
    (fun b d _ => (C.inherited_row b.1 d).symm) p

end Charts

section StepCharts
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {C : PaddedLadder.Ctx A} {k : ℕ}
  (P : Layer C k) (hk : 2 ≤ k) (hnext : k + 1 ≤ A.card)

theorem exists_chart_step (a₀ : C.Anchor (k + 1))
    {q : (P.stepCarrier hnext).below (A, k + 1) → ExtOrd}
    (hq : RespectsSemanticsBelow (P.stepRows hk hnext) (A, k + 1) q) :
    ∃ a : C.Anchor (k + 1), ∃ σ : ExtOrd → ExtOrd, ∃ M : ExtOrd,
      Witness (gTop (k + 1)) σ ∧ (∀ d, (P.stepCarrier hnext).grade d.1 = k + 1 → q d ≤ M) ∧
      ∀ d, σ (P.stepSource hk hnext a d.1) = min (q d) M := by
  obtain ⟨H⟩ := AmbientGradeCharts.exists_chart hq
    ⟨⟨(P.stepController hnext a₀).1, (P.stepController hnext a₀).2.symm ▸ GradedLe.refl _⟩,
      (P.stepController hnext a₀).2⟩
  let c : SourcePrefixLayer.Controller (P.stepCarrier hnext) (k + 1) := ⟨H.owner.1, H.index⟩
  let a := P.stepMember hk hnext c
  have ha : P.stepController hnext a = c :=
    (SeparatedSourceLayerCarrier.controllerEquiv _ _ _ _ _ _).apply_symm_apply c
  refine ⟨a, H.shift, q H.owner, H.witness, H.dominates, fun d => ?_⟩
  have hr := H.read_capped d d.2.2
  have he : (P.stepRows hk hnext).E H.owner.1 (H.occurrence d d.2.2) = P.stepSource hk hnext a d.1 :=
    (SourcePrefixLayer.Data.row_new (P.stepData hk hnext) c _).trans
      (congrArg (fun x => (P.stepData hk hnext).profile x d.1) ha.symm)
  rwa [he] at hr

def lowerEquiv_step : P.carrier.below (A, k) ≃ (P.stepCarrier hnext).below (A, k) :=
  HighLayerBountiful.equiv P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext (A, k)
    fun h => by have := h.2; omega

theorem lower_respects_iff_step (p : P.carrier.below (A, k) → ExtOrd) :
    RespectsSemanticsBelow P.rows (A, k) p ↔
      RespectsSemanticsBelow (P.stepRows hk hnext) (A, k) (p ∘ (lowerEquiv_step P hnext).symm) :=
  respects_iff_of_equiv (lowerEquiv_step P hnext)
    (fun d => (congrArg Prod.snd (HighLayerBountiful.equiv_cell _ _ _ _ _ _ _ d)).symm)
    (fun _ _ => by simp only [CellScheme.scope, lowerEquiv_step, HighLayerBountiful.equiv_cell])
    (fun b d _ => (P.stepInherited_row hk hnext b.1 d).symm) p

end StepCharts

/-! ## Shared independent supply (base & step) -/

section Supply
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (C : PaddedLadder.Ctx A)

theorem decoded_base_gen {g : ℕ} (hg : 1 ≤ g) (a : C.Anchor g) (b1 : C.Anchor 1)
    (hranks : ∀ d, RelativeLadderLayer.ranks (C.fields 1) b1 d =
      LadderScalarRendering.fieldRank (C.fields g a) d)
    {δ : ExtOrd → ExtOrd} (hδ : Witness (gTop g) δ)
    (hreflect : ∀ f, δ (C.fields g a f) = ⊥ → C.fields g a f = ⊥)
    (horiginal : RespectsSemanticsBelow C.sem (A, g) (fun d => δ (C.fields g a (C.field d.1)))) :
    RespectsSemanticsBelow C.baseRows (A, g) (fun d =>
      δ (RelativeLadderLayer.renderWith C.D C.hA_pos C.field (C.fields 1) b1
        (C.fields g a) (CanonicalFieldLayer.ceiling g C.Fld) d.1)) := by
  let ceil := CanonicalFieldLayer.ceiling g C.Fld
  by_cases hz : δ ceil = ⊥
  · have hfun : (fun d : C.base.below (A, g) =>
        δ (RelativeLadderLayer.renderWith C.D C.hA_pos C.field (C.fields 1) b1
          (C.fields g a) ceil d.1)) = fun _ => ⊥ := funext fun d => le_bot_iff.mp <| (hδ.mono <| by
      rcases RelativeLadderLayer.renderWith_supported C.D C.hA_pos C.field (C.fields 1)
          b1 (C.fields g a) ceil d.1 with h0 | ⟨f, hf⟩ | hc
      · exact h0.symm ▸ bot_le
      · exact hf.symm ▸ C.anchor_bound g a f
      · exact hc.symm ▸ le_rfl).trans_eq hz
    rw [hfun]
    exact ⟨fun _ => (selfVis_bot _).symm, fun c => by
      simpa only [min_self] using TransformsTo.to_bot (C.baseRows.E c.1),
      fun _ c _ _ => ⟨c, rfl, le_rfl⟩⟩
  · let f := fun i => δ (LadderScalarRendering.level (LadderScalarRendering.values (C.fields g a)) ceil i)
    refine RelativeLadderLayer.image_respects C.D C.sem C.hA_pos C.field (C.fields 1) C.hproper b1 f
      (hδ.mono.comp (LadderScalarRendering.level_mono (LadderScalarRendering.values_bound (C.anchor_bound g a))))
      (by simp only [f, LadderScalarRendering.level_zero, hδ.bot]) (fun i => ?_) (fun i hi _ => ?_)
      (by simpa only [f, hranks, LadderScalarRendering.field_readback] using horiginal)
    · have hv := LadderScalarRendering.level_visible (C := ceil) (C.anchor_vis_one hg a)
        ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono hg) i
      have he := hδ.clause5 (LadderScalarRendering.level (LadderScalarRendering.values (C.fields g a)) ceil i)
        1 (by rw [gTop_of_le hg]; exact le_top) 1 le_rfl
      change SelfVis 1 (δ _); rw [hv] at he; exact he.symm
    · have hp := LadderScalarRendering.level_pos (LadderScalarRendering.bot_not_values (C.fields g a))
        (LadderScalarRendering.values_bound (C.anchor_bound g a)) (fun h => hz (h ▸ hδ.bot)) hi
      rcases LadderScalarRendering.level_supported (LadderScalarRendering.values (C.fields g a)) ceil i with
        he | he | he
      · exact (hp he).elim
      · obtain ⟨_, x, hx⟩ := LadderScalarRendering.mem_values.mp he
        exact fun h => hp (hx.symm.trans (hreflect x ((congrArg δ hx).trans h)))
      · exact fun h => hz (he ▸ h)

theorem decoded_lawful_two (a : C.Anchor 2) {δ : ExtOrd → ExtOrd} (hδ : Witness (gTop 2) δ)
    (hreflect : ∀ f, δ (C.fields 2 a f) = ⊥ → C.fields 2 a f = ⊥)
    (horiginal : RespectsSemanticsBelow C.sem (A, 2) (fun d => δ (C.fields 2 a (C.field d.1)))) :
    RespectsSemanticsBelow C.rows (A, 2) (fun d => δ (C.source a d.1)) := by
  have hl := decoded_base_gen C (by decide) a (C.baseAnchor a) (C.baseAnchor_ranks a) hδ hreflect horiginal
  refine map_respects_of_short_or_local (C.source_lawful a) (fun d => d.2.2) hδ fun ⟨c, hc⟩ => ?_
  rcases C.cell_cases c with ⟨x, rfl⟩ | ⟨b, rfl⟩
  · right
    have hx : GradedLe (C.base.cell x) (A, 2) := by
      simpa only [SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index] using hc
    have hloc : RespectsSemanticsBelow C.baseRows (C.base.cell x) (fun d => δ (C.source a (C.old d.1))) :=
      (funext fun d => congrArg δ (C.input.source_old a d.1) :
        (fun d : C.base.below (C.base.cell x) => δ (C.source a (C.old d.1))) = _).symm ▸ hl.mono hx
    exact ((C.initial.base_respects x (fun d => δ (C.source a d))).mpr hloc).locality ⟨C.old x, GradedLe.refl _⟩
  · exact Or.inl fun d => by simpa only [CellScheme.grade, C.leaf_index, C.leaf_row] using C.source_short b d.1

end Supply

section StepSupply
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {C : PaddedLadder.Ctx A} {k : ℕ}
  (P : Layer C k) (hk : 2 ≤ k) (hnext : k + 1 ≤ A.card)

def stepSourceBirth (a : C.Anchor (k + 1)) : C.Anchor 1 :=
  P.birth (Nat.le_succ k) (C.anchor_state (k + 1) a) (C.anchor_state_adm _ a) (C.anchor_state_proper _ a)

theorem stepSourceBirth_ranks (a : C.Anchor (k + 1)) (d : C.Fld) :
    RelativeLadderLayer.ranks (C.fields 1) (stepSourceBirth P a) d =
      LadderScalarRendering.fieldRank (C.fields (k + 1) a) d :=
  (P.birth_ranks (Nat.le_succ k) _ _ _ d).trans
    (congrArg (LadderScalarRendering.fieldRank · d) (C.anchor_state_prof _ a))

theorem stepSource_base (a : C.Anchor (k + 1)) (d : Cell C.base) :
    P.stepSource hk hnext a (P.stepBaseMap hnext d) =
      RelativeLadderLayer.renderWith C.D C.hA_pos C.field (C.fields 1)
        (stepSourceBirth P a) (C.fields (k + 1) a) P.stepCeiling d := by
  refine (P.stepSource_old hk hnext a (P.baseMap d)).trans ?_
  have he := P.render_base (Nat.le_succ k) (C.anchor_state (k + 1) a) (C.anchor_state_adm _ a)
    (C.anchor_state_proper _ a) (G := P.stepGrid) (H := P.stepCeiling)
    (fun _ hz => (sourceGrid_visible hz).mono (Nat.le_succ k))
    ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono (Nat.le_succ k))
    (fun f => by rw [C.anchor_state_prof]; exact C.anchor_bound (k + 1) a f) d
  simpa only [Layer.selected, stepSourceBirth, C.anchor_state_prof] using he

theorem decoded_lawful_step (a : C.Anchor (k + 1)) {δ : ExtOrd → ExtOrd}
    (hδ : Witness (gTop (k + 1)) δ)
    (hreflect : ∀ f, δ (C.fields (k + 1) a f) = ⊥ → C.fields (k + 1) a f = ⊥)
    (horiginal : RespectsSemanticsBelow C.sem (A, k + 1)
      (fun d => δ (C.fields (k + 1) a (C.field d.1)))) :
    RespectsSemanticsBelow (P.stepRows hk hnext) (A, k + 1)
      (fun d => δ (P.stepSource hk hnext a d.1)) := by
  have hl := decoded_base_gen C (Nat.succ_pos k) a (stepSourceBirth P a)
    (stepSourceBirth_ranks P a) hδ hreflect horiginal
  refine map_respects_of_short_or_local (P.stepSource_lawful hk hnext a) (fun d => d.2.2) hδ fun ⟨c, hc⟩ => ?_
  rcases P.stepCell_cases hk hnext c with ⟨b, rfl⟩ | ⟨hs, hge, _⟩
  · right
    have hb : GradedLe (C.base.cell b) (A, k + 1) := by simpa only [P.stepBase_index] using hc
    exact ((P.stepBase_respects hk hnext b (fun d => δ (P.stepSource hk hnext a d))).mpr
      (by simpa only [stepSource_base P hk hnext a, CellScheme.below.mono] using hl.mono hb)).locality
      ⟨P.stepBaseMap hnext b, GradedLe.refl _⟩
  · exact Or.inl (P.stepHigher_short hk hnext c hs hge)

end StepSupply

/-! ## Unified owner-capped repair, splice restoration, and all-cap lifts -/

theorem owner_capped_of_protected
    {ι ιF : Type*} [DecidableEq ι] [DecidableEq ιF] {A : Finset ι} {AF : Finset ιF}
    {K : CellScheme A} {rows : Semantics K} {E : CellScheme AF} {semE : Semantics E}
    {g : ℕ} {eff : Finset ιF × ℕ} {Fld : Type} [Fintype Fld] {Anchor : Type 1}
    (atE : E.below eff → K.below (A, g))
    (grade_eq : ∀ d, K.grade (atE d).1 = E.grade d.1)
    (fld : Anchor → Fld → ExtOrd)
    (src : Anchor → Cell K → ExtOrd)
    (src_lawful : ∀ a, RespectsSemanticsBelow rows (A, g) (fun d => src a d.1))
    (src_short : ∀ a d, Short g (src a d))
    (src_supp : ∀ a d, OrbitPrefixSupport.Supported g (sourceGrid g (Fintype.card Fld) : Set ExtOrd) (fld a) (src a d))
    (src_pref : ∀ a' a {h}, h ∈ sourceGrid g (Fintype.card Fld) → Agree (fld a') (fld a) h →
      ∀ d, min (src a' d) h = min (src a d) h)
    (hchart_ex : ∀ {q : K.below (A, g) → ExtOrd}, RespectsSemanticsBelow rows (A, g) q →
      ∃ a σ H, Witness (gTop g) σ ∧ (∀ d, K.grade d.1 = g → q d ≤ H) ∧
        ∀ d, σ (src a d.1) = min (q d) H)
    (hside : ∀ a : Anchor, ∃ s : E.below eff → ExtOrd,
      RespectsSemanticsBelow semE eff s ∧ (∀ d, src a (atE d).1 = s d) ∧
      (∀ d, s d ∈ codedAlphabet (2 * Fintype.card Fld) g) ∧ (∀ d, Short g (s d)) ∧
      ∀ b ≤ 2 * Fintype.card Fld + 1, ∀ {v : E.below eff → ExtOrd},
        RespectsSemanticsBelow semE eff v →
        (∀ d, min (v d) (grid g b) = min (s d) (grid g b)) →
        ∃ (a' : Anchor) (dec : ExtOrd → ExtOrd),
          Witness (gTop g) dec ∧ grid g b ≤ dec (grid g b) ∧
          (∀ i < b, dec (ofOrd (Ordinal.omega0 * (i : Ordinal) + g)) = ofOrd (Ordinal.omega0 * (i : Ordinal) + g)) ∧
          (∀ f, fld a f < grid g b → dec (fld a f) = fld a f) ∧
          Agree (fld a') (fld a) (grid g b) ∧ ∀ d, dec (src a' (atE d).1) = v d)
    (c : E.below eff) (hc : E.cell c.1 = eff) (hg : E.grade c.1 = g)
    {p : E.below eff → ExtOrd} {q : K.below (A, g) → ExtOrd}
    (hp : RespectsSemanticsBelow semE eff p) (hq : RespectsSemanticsBelow rows (A, g) q)
    {γ : ExtOrd} (hγ : SelfVis g γ) (hpos : ⊥ < γ) (hactive : γ < p c)
    (hag : ∀ d, min (q (atE d)) γ = min (p d) γ) :
    ∃ u, RespectsSemanticsBelow rows (A, g) u ∧
      (∀ d, u (atE d) = min (p d) (p c)) ∧ (∀ d, min (u d) γ = min (q d) γ) ∧ (∀ d, u d ≤ p c) := by
  classical
  obtain ⟨a, σ, H, hσ, hmax, hread⟩ := hchart_ex hq
  have hreach : γ ≤ H := by
    have he := hag c; rw [min_eq_right hactive.le] at he
    exact (he.ge.trans (min_le_left _ _)).trans (hmax _ ((grade_eq c).trans hg))
  have hchart (d) : min (σ (src a d.1)) γ = min (q d) γ := by rw [hread, min_assoc, min_eq_right hreach]
  obtain ⟨s, hs, hsrc, hcod, hsh, hrep⟩ := hside a
  let toEff := CellScheme.below.mono (D := E) (show GradedLe (E.cell c.1) eff from by rw [hc]; exact GradedLe.refl _)
  let fromEff := CellScheme.below.mono (D := E) (show GradedLe eff (E.cell c.1) from by rw [hc]; exact GradedLe.refl _)
  obtain ⟨δ, hδ, hδpos, _, _, ⟨fac⟩⟩ := PrivateRowFactorization.exists_factorization c.1
    (Fintype.card Fld) (hs.mono _) (hp.mono _)
    (fun d => by rw [hg]; exact hcod (toEff d))
    (fun d => by rw [hg]; exact hsh (toEff d))
    (by simpa only [hg] using hσ) (by simpa only [hg] using hγ) hpos hactive
    (fun d => by change min (σ (s (toEff d))) γ = min (p (toEff d)) γ; rw [← hsrc]; exact (hchart _).trans (hag _))
  rw [hg] at hδ
  rcases Finset.mem_insert.mp hδ with hz | hd
  · exact (not_lt_of_ge (le_of_eq hz) hδpos).elim
  obtain ⟨b, hb, hbδ⟩ := Finset.mem_image.mp hd
  change grid g b = δ at hbδ; subst δ
  have hb' : b ≤ 2 * Fintype.card Fld + 1 := by have := Finset.mem_range.mp hb; omega
  obtain ⟨a', dec, hdw, hdr, hfix, hbfix, hapre, hwread⟩ :=
    hrep b hb' (fac.lawful.mono _) fun d => fac.prefix_eq (fromEff d)
  obtain ⟨hw, hwcap⟩ := OrbitPrefixSupport.decode_respects_of_positive_cut hdw (src_lawful a) (src_lawful a')
    (fun d => d.2.2) (grid_visible g b) (ofOrd_ne_bot _) hdr
    (fun z hz hlt => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hdw.bot
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact hfix i (Nat.lt_of_not_ge fun hn => not_le_of_gt hlt (ofOrd_le_ofOrd.mpr (add_le_add (by gcongr) le_rfl))))
    hbfix (fun d => src_supp a d.1) (fun d => src_pref a' a (sourceGrid_endpoint hb') hapre d.1)
  have hcap (d) : min (fac.outgoing (dec (src a' d.1))) γ = min (q d) γ :=
    (AmbientGradeCharts.map_cap_agreement fac.witness.mono (hwcap d) fac.reaches).trans
      ((fac.caps _ (by simpa only [hg] using src_short a d.1)).trans (hchart d))
  exact ⟨fun d => fac.outgoing (dec (src a' d.1)),
    map_respects_of_positive_cap_agreement hw hq (fun d => d.2.2)
      (boundedMap_of_witness (by simpa only [hg] using fac.witness)) (ne_of_gt hpos) hcap,
    fun d => (congrArg fac.outgoing (hwread d)).trans (fac.readback (fromEff d)), hcap, fun _ => fac.bounded _⟩

theorem restore_of_splice
    {ι ιF : Type*} [DecidableEq ι] [DecidableEq ιF] {A : Finset ι} {AF : Finset ιF}
    {K prevK : CellScheme A} {rows : Semantics K} {prevRows : Semantics prevK}
    {E : CellScheme AF} {semE : Semantics E} {k : ℕ}
    {effLo effHi : Finset ιF × ℕ} (heff : GradedLe effLo effHi)
    (heffHi : effHi.2 ≤ k + 1)
    (atE : E.below effHi → K.below (A, k + 1))
    (prevAt : E.below effLo → prevK.below (A, k))
    (grade_eq : ∀ d, K.grade (atE d).1 = E.grade d.1)
    (e : prevK.below (A, k) ≃ K.below (A, k))
    (hresp : ∀ p, RespectsSemanticsBelow prevRows (A, k) p ↔ RespectsSemanticsBelow rows (A, k) (p ∘ e.symm))
    (hid : ∀ d : E.below effLo, lowerIncl (Nat.le_succ k) (e (prevAt d)) = atE (CellScheme.below.mono heff d))
    (hmkLo : ∀ (d : E.below effHi) (hd : E.grade d.1 ≤ k), ∃ d₁ : E.below effLo,
      CellScheme.below.mono heff d₁ = d ∧
        (⟨(atE d).1, (atE d).2.1, (grade_eq d).le.trans hd⟩ : K.below (A, k)) = e (prevAt d₁))
    (hprev : ∀ (p : E.below effLo → ExtOrd) (q : prevK.below (A, k) → ExtOrd) (γ : ExtOrd),
      RespectsSemanticsBelow semE effLo p → RespectsSemanticsBelow prevRows (A, k) q → SelfVis k γ →
      (∀ d, min (q (prevAt d)) γ = min (p d) γ) →
      ∃ r, RespectsSemanticsBelow prevRows (A, k) r ∧ (∀ d, r (prevAt d) = p d) ∧
        ∀ d, min (r d) γ = min (q d) γ)
    {p : E.below effHi → ExtOrd} {u : K.below (A, k + 1) → ExtOrd}
    (hp : RespectsSemanticsBelow semE effHi p) (hu : RespectsSemanticsBelow rows (A, k + 1) u)
    {M : ExtOrd} (hM : SelfVis (k + 1) M)
    (hread : ∀ d, u (atE d) = min (p d) M) (hbound : ∀ d, u d ≤ M)
    (hmax : ∀ d, E.grade d.1 = k + 1 → p d ≤ M) :
    ∃ r, RespectsSemanticsBelow rows (A, k + 1) r ∧ (∀ d, r (atE d) = p d) ∧
      ∀ d, min (r d) M = min (u d) M := by
  let u₁ := fun d => u (lowerIncl (Nat.le_succ k) (e d))
  have hu₁ : RespectsSemanticsBelow prevRows (A, k) u₁ := (hresp u₁).mpr (by
    simpa only [u₁, Function.comp_def, Equiv.apply_symm_apply, lowerIncl, CellScheme.below.mono] using
      hu.mono (show GradedLe (A, k) (A, k + 1) from ⟨Finset.Subset.refl _, Nat.le_succ k⟩))
  obtain ⟨v, hv, hvread, hvcap⟩ := hprev _ u₁ M (hp.mono heff) hu₁ (hM.mono (Nat.le_succ k))
    fun d => by change min (u (lowerIncl _ (e (prevAt d)))) M = _; rw [hid, hread, min_assoc, min_self]
  have hag (d) : min ((v ∘ e.symm) d) M = min (u (lowerIncl (Nat.le_succ k) d)) M := by
    simpa only [u₁, Function.comp_apply, Equiv.apply_symm_apply] using hvcap (e.symm d)
  refine ⟨splice u (v ∘ e.symm), splice_respects (Nat.le_succ k) hu ((hresp v).mp hv)
    (fun d _ => hbound d) hag, fun d => ?_, splice_cap (Nat.le_succ k) hag⟩
  by_cases hd : E.grade d.1 ≤ k
  · obtain ⟨d₁, hd₁, he⟩ := hmkLo d hd
    rw [splice_low u (v ∘ e.symm) _ ((grade_eq d).le.trans hd)]
    change v (e.symm _) = p d; rw [he, Equiv.symm_apply_apply, ← hd₁]; exact hvread d₁
  · rw [splice_high u (v ∘ e.symm) _ (by simpa only [grade_eq] using hd), hread]
    exact min_eq_left (hmax d (by have : E.grade d.1 ≤ effHi.2 := d.2.2; omega))

theorem active_lift_of_restore
    {ι ιF : Type*} [DecidableEq ι] [DecidableEq ιF] {A : Finset ι} {AF : Finset ιF}
    {K : CellScheme A} {rows : Semantics K} {E : CellScheme AF} {semE : Semantics E}
    {g : ℕ} {eff : Finset ιF × ℕ} (atE : E.below eff → K.below (A, g))
    {p : E.below eff → ExtOrd} {q : K.below (A, g) → ExtOrd}
    (hp : RespectsSemanticsBelow semE eff p) (hq : RespectsSemanticsBelow rows (A, g) q)
    {γ : ExtOrd} (hγ : SelfVis g γ) (hpos : ⊥ < γ)
    (hactive : ∃ d, E.grade d.1 = g ∧ γ < p d)
    (hag : ∀ d, min (q (atE d)) γ = min (p d) γ)
    (hmax_ex : ∀ d : E.below eff, E.grade d.1 = g →
      ∃ c : E.below eff, E.cell c.1 = eff ∧ E.grade c.1 = g ∧ ∀ x, E.grade x.1 = g → p x ≤ p c)
    (hoc : ∀ (c : E.below eff), E.cell c.1 = eff → E.grade c.1 = g → γ < p c →
      ∃ u, RespectsSemanticsBelow rows (A, g) u ∧ (∀ d, u (atE d) = min (p d) (p c)) ∧
        (∀ d, min (u d) γ = min (q d) γ) ∧ (∀ d, u d ≤ p c))
    (hrest : ∀ {u : K.below (A, g) → ExtOrd} {M : ExtOrd},
      RespectsSemanticsBelow rows (A, g) u → SelfVis g M →
      (∀ d, u (atE d) = min (p d) M) → (∀ d, u d ≤ M) → (∀ d, E.grade d.1 = g → p d ≤ M) →
      ∃ r, RespectsSemanticsBelow rows (A, g) r ∧ (∀ d, r (atE d) = p d) ∧
        ∀ d, min (r d) M = min (u d) M) :
    ∃ r, RespectsSemanticsBelow rows (A, g) r ∧ (∀ d, r (atE d) = p d) ∧
      ∀ d, min (r d) γ = min (q d) γ := by
  obtain ⟨d, hd, hpd⟩ := hactive
  obtain ⟨c, hci, hg, hmax⟩ := hmax_ex d hd
  have hpc : γ < p c := hpd.trans_le (hmax d hd)
  obtain ⟨u, hu, hread, hcap, hbound⟩ := hoc c hci hg hpc
  obtain ⟨r, hr, hrr, hrc⟩ := hrest hu (by simpa only [hg] using (hp.orderly c).symm) hread hbound hmax
  exact ⟨r, hr, hrr, fun e => (cap_below (hrc e) hpc.le).trans (hcap e)⟩

theorem all_cap_lift_of
    {ι ιF : Type*} [DecidableEq ι] [DecidableEq ιF] {A : Finset ι} {AF : Finset ιF}
    {K : CellScheme A} {rows : Semantics K} {E : CellScheme AF}
    {g : ℕ} {eff : Finset ιF × ℕ} (atE : E.below eff → K.below (A, g))
    {p : E.below eff → ExtOrd} {q : K.below (A, g) → ExtOrd}
    (hq : RespectsSemanticsBelow rows (A, g) q) {γ : ExtOrd} (hγ : SelfVis g γ)
    (hag : ∀ d, min (q (atE d)) γ = min (p d) γ)
    (hbot : (∃ d, E.grade d.1 = g ∧ γ < p d) →
      ∃ r, RespectsSemanticsBelow rows (A, g) r ∧ ∀ d, r (atE d) = p d)
    (hact : ⊥ < γ → (∃ d, E.grade d.1 = g ∧ γ < p d) →
      ∃ r, RespectsSemanticsBelow rows (A, g) r ∧ (∀ d, r (atE d) = p d) ∧
        ∀ d, min (r d) γ = min (q d) γ)
    (hrest : (∀ d, E.grade d.1 = g → p d ≤ γ) →
      RespectsSemanticsBelow rows (A, g) (fun d => min (q d) γ) →
      (∀ d, min (q (atE d)) γ = min (p d) γ) → (∀ d, min (q d) γ ≤ γ) →
      ∃ r, RespectsSemanticsBelow rows (A, g) r ∧ (∀ d, r (atE d) = p d) ∧
        ∀ d, min (r d) γ = min (min (q d) γ) γ) :
    ∃ r, RespectsSemanticsBelow rows (A, g) r ∧ (∀ d, r (atE d) = p d) ∧
      ∀ d, min (r d) γ = min (q d) γ := by
  by_cases ha : ∃ d, E.grade d.1 = g ∧ γ < p d
  · by_cases hz : γ = ⊥
    · obtain ⟨r, hr, hread⟩ := hbot ha
      exact ⟨r, hr, hread, fun _ => by simp only [hz, min_bot_right]⟩
    · exact hact (bot_lt_iff_ne_bot.mpr hz) ha
  · obtain ⟨r, hr, hread, hcap⟩ := hrest (fun d hd => le_of_not_gt fun h => ha ⟨d, hd, h⟩)
      (hq.cap hγ) hag fun _ => min_le_right _ _
    exact ⟨r, hr, hread, fun d => (hcap d).trans (by rw [min_assoc, min_self])⟩

theorem exists_max_univ {n g : ℕ} (hg : 1 ≤ g) {S : SemScheme n}
    {p : S.scheme.below (Finset.univ, g) → ExtOrd}
    (hp : RespectsSemanticsBelow S.rows (Finset.univ, g) p)
    (d : S.scheme.below (Finset.univ, g)) (hd : S.scheme.grade d.1 = g) :
    ∃ c : S.scheme.below (Finset.univ, g), S.scheme.cell c.1 = (Finset.univ, g) ∧
      S.scheme.grade c.1 = g ∧ ∀ x, S.scheme.grade x.1 = g → p x ≤ p c := by
  have hn : g ≤ n := by simpa only [hd] using CappedDonor.gradeC_le d.1
  obtain ⟨c₀, hc₀⟩ := S.complete (Finset.univ, g)
    (AmalgamationPlan.Plan.mem_gradedPlan.mpr ⟨S.scheme.isPlan.domain_mem, hg,
      by simpa only [Finset.card_univ, Fintype.card_fin] using hn⟩)
  obtain ⟨c, hc, hmax⟩ := AmbientGradeCharts.exists_maximizer hp ⟨⟨c₀, by rw [hc₀]; exact GradedLe.refl _⟩, hc₀⟩
  exact ⟨c, hc, congrArg Prod.snd hc, hmax⟩

theorem exists_max_effC {n g : ℕ} (hg : 1 ≤ g) {S : SemScheme n}
    {p : S.scheme.below (CappedDonor.effC n g) → ExtOrd}
    (hp : RespectsSemanticsBelow S.rows (CappedDonor.effC n g) p)
    (d : S.scheme.below (CappedDonor.effC n g)) (hd : S.scheme.grade d.1 = g) :
    ∃ c : S.scheme.below (CappedDonor.effC n g), S.scheme.cell c.1 = CappedDonor.effC n g ∧
      S.scheme.grade c.1 = g ∧ ∀ x, S.scheme.grade x.1 = g → p x ≤ p c := by
  have hn : g ≤ n := by simpa only [hd] using CappedDonor.gradeC_le d.1
  obtain ⟨c₀, hc₀⟩ := S.complete (CappedDonor.effC n g) (CappedDonor.effC_mem hg (by omega))
  obtain ⟨c, hc, hmax⟩ := AmbientGradeCharts.exists_maximizer hp
    ⟨⟨c₀, by rw [hc₀]; exact GradedLe.refl _⟩, by simpa only [CappedDonor.effC, min_eq_left hn] using hc₀⟩
  exact ⟨c, by simpa only [CappedDonor.effC, min_eq_left hn] using hc, congrArg Prod.snd hc, hmax⟩

theorem target_active_lift_of
    {ι : Type*} [DecidableEq ι] {A S : Finset ι} {K : CellScheme A} {rows : Semantics K}
    {n k : ℕ} {E : SemScheme n} (atE : E.scheme.below (CappedDonor.effC n (k + 1)) → K.below (A, k + 1))
    (e : E.scheme.below (CappedDonor.effC n (k + 1)) ≃ K.below (S, k + 1))
    (hSA : S ⊆ A) (hSm : (S, k) ∈ AmalgamationPlan.Plan.gradedPlan K.plan)
    (hAm : (A, k) ∈ AmalgamationPlan.Plan.gradedPlan K.plan)
    (hlow : TargetGradeLifting.Through rows k)
    (hid : ∀ d, CellScheme.below.mono (show GradedLe (S, k + 1) (A, k + 1) from ⟨hSA, le_rfl⟩) (e d) = atE d)
    (hresp : ∀ p', RespectsSemanticsBelow rows (S, k + 1) p' ↔
      RespectsSemanticsBelow E.rows (CappedDonor.effC n (k + 1)) (p' ∘ e))
    (hgrade : ∀ x, K.grade (e x).1 = E.scheme.grade x.1)
    {p : E.scheme.below (CappedDonor.effC n (k + 1)) → ExtOrd}
    {q : K.below (A, k + 1) → ExtOrd}
    (hp : RespectsSemanticsBelow E.rows (CappedDonor.effC n (k + 1)) p)
    (hq : RespectsSemanticsBelow rows (A, k + 1) q)
    {γ : ExtOrd} (hγ : SelfVis (k + 1) γ) (hpos : ⊥ < γ)
    (hactive : ∃ d, E.scheme.grade d.1 = k + 1 ∧ γ < p d)
    (hag : ∀ d, min (q (atE d)) γ = min (p d) γ)
    (hoc : ∀ (c : E.scheme.below (CappedDonor.effC n (k + 1))),
      E.scheme.cell c.1 = CappedDonor.effC n (k + 1) → E.scheme.grade c.1 = k + 1 → γ < p c →
      ∃ u, RespectsSemanticsBelow rows (A, k + 1) u ∧ (∀ d, u (atE d) = min (p d) (p c)) ∧
        (∀ d, min (u d) γ = min (q d) γ) ∧ (∀ d, u d ≤ p c)) :
    ∃ r, RespectsSemanticsBelow rows (A, k + 1) r ∧ (∀ d, r (atE d) = p d) ∧
      ∀ d, min (r d) γ = min (q d) γ := by
  obtain ⟨d, hd, hpd⟩ := hactive
  obtain ⟨c, hci, hg, hmax⟩ := exists_max_effC (Nat.succ_pos k) hp d hd
  have hpc : γ < p c := hpd.trans_le (hmax d hd)
  obtain ⟨u, hu, hread, hcap, _⟩ := hoc c hci hg hpc
  have hp' : RespectsSemanticsBelow rows (S, k + 1) (p ∘ e.symm) :=
    (hresp _).mpr (by simpa only [Function.comp_def, Equiv.symm_apply_apply] using hp)
  obtain ⟨r, hr, hrc, hrr⟩ := TargetGradeLifting.restore rows hlow hSm hAm hSA hp' hu
    (by simpa only [hg] using (hp.orderly c).symm) hpc.le
    (fun d => by obtain ⟨x, rfl⟩ := e.surjective d; simpa only [Function.comp_apply, Equiv.symm_apply_apply, hid] using hread x)
    (fun d hd => by obtain ⟨x, rfl⟩ := e.surjective d; simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hmax x ((hgrade x).symm.trans hd))
    hcap
  exact ⟨r, hr, fun d => by simpa only [Function.comp_apply, Equiv.symm_apply_apply, hid] using hrr (e d), hrc⟩

theorem target_inactive_of
    {ι : Type*} [DecidableEq ι] {A S : Finset ι} {K : CellScheme A} {rows : Semantics K}
    {n k : ℕ} {E : SemScheme n} (atE : E.scheme.below (CappedDonor.effC n (k + 1)) → K.below (A, k + 1))
    (e : E.scheme.below (CappedDonor.effC n (k + 1)) ≃ K.below (S, k + 1))
    (hSA : S ⊆ A) (hSm : (S, k) ∈ AmalgamationPlan.Plan.gradedPlan K.plan)
    (hAm : (A, k) ∈ AmalgamationPlan.Plan.gradedPlan K.plan)
    (hlow : TargetGradeLifting.Through rows k)
    (hid : ∀ d, CellScheme.below.mono (show GradedLe (S, k + 1) (A, k + 1) from ⟨hSA, le_rfl⟩) (e d) = atE d)
    (hresp : ∀ p', RespectsSemanticsBelow rows (S, k + 1) p' ↔
      RespectsSemanticsBelow E.rows (CappedDonor.effC n (k + 1)) (p' ∘ e))
    (hgrade : ∀ x, K.grade (e x).1 = E.scheme.grade x.1)
    {p : E.scheme.below (CappedDonor.effC n (k + 1)) → ExtOrd}
    {q : K.below (A, k + 1) → ExtOrd}
    (hp : RespectsSemanticsBelow E.rows (CappedDonor.effC n (k + 1)) p)
    (hq : RespectsSemanticsBelow rows (A, k + 1) q)
    {γ : ExtOrd} (hγ : SelfVis (k + 1) γ)
    (hinactive : ∀ d, E.scheme.grade d.1 = k + 1 → p d ≤ γ)
    (hag : ∀ d, min (q (atE d)) γ = min (p d) γ) :
    ∃ r, RespectsSemanticsBelow rows (A, k + 1) r ∧ (∀ d, r (atE d) = p d) ∧
      ∀ d, min (r d) γ = min (q d) γ := by
  have hp' : RespectsSemanticsBelow rows (S, k + 1) (p ∘ e.symm) :=
    (hresp _).mpr (by simpa only [Function.comp_def, Equiv.symm_apply_apply] using hp)
  obtain ⟨r, hr, hrc, hrr⟩ := SingleFaceTailRestoration.exists_inactive rows hSA
    (hlow hSm hAm ⟨hSA, le_rfl⟩ le_rfl) hp' hq hγ
    (fun d => by obtain ⟨x, rfl⟩ := e.surjective d; simpa only [Function.comp_apply, Equiv.symm_apply_apply, hid] using hag x)
    (fun d hd => by obtain ⟨x, rfl⟩ := e.surjective d; simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hinactive x ((hgrade x).symm.trans hd))
  exact ⟨r, hr, fun d => by simpa only [Function.comp_apply, Equiv.symm_apply_apply, hid] using hrr (e d), hrc⟩

/-! ## Shared full-face equivalences and side lifts -/

def fullEquiv {ι : Type*} [DecidableEq ι] {A V : Finset ι} {D : CellScheme A} {sem : Semantics D}
    {a j : ℕ} (S : SemScheme a) (e : Fin a ↪ ι) (he : Finset.univ.image e = V)
    (G : ExactSemanticFace (PointImageSemantics.rows S.scheme e he S.rows) sem)
    {eff : Finset (Fin a) × ℕ} (heff1 : eff.1 = Finset.univ)
    (heff2 : ∀ d : Cell S.scheme, S.scheme.grade d ≤ eff.2 ↔ S.scheme.grade d ≤ j) :
    S.scheme.below eff ≃ D.below (V, j) :=
  (show S.scheme.below eff ≃ (OrderedFaceBoundary.pointImage S.scheme e he).below (V, j) from
    { toFun := fun d => ⟨d.1, (Finset.image_subset_image (Finset.subset_univ _)).trans he.subset, (heff2 d.1).mp d.2.2⟩
      invFun := fun d => ⟨d.1, heff1.symm ▸ Finset.subset_univ _, (heff2 d.1).mpr d.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (G.belowEquiv (V, j) (Finset.Subset.refl _))

theorem full_respects_iff {ι : Type*} [DecidableEq ι] {A V : Finset ι} {D : CellScheme A} {sem : Semantics D}
    {a j : ℕ} (S : SemScheme a) (e : Fin a ↪ ι) (he : Finset.univ.image e = V)
    (G : ExactSemanticFace (PointImageSemantics.rows S.scheme e he S.rows) sem)
    {eff : Finset (Fin a) × ℕ} (heff1 : eff.1 = Finset.univ)
    (heff2 : ∀ d : Cell S.scheme, S.scheme.grade d ≤ eff.2 ↔ S.scheme.grade d ≤ j)
    (q : D.below (V, j) → ExtOrd) :
    RespectsSemanticsBelow sem (V, j) q ↔
      RespectsSemanticsBelow S.rows eff (q ∘ fullEquiv S e he G heff1 heff2) := by
  have h := respects_iff_of_equiv (sem' := S.rows) (sem := sem)
    (fullEquiv S e he G heff1 heff2) (fun d => (congrArg Prod.snd (G.index d.1)).symm)
    (fun d f => by
      change (S.scheme.cell d.1).1 ⊆ (S.scheme.cell f.1).1 ↔ (D.cell (G.map d.1)).1 ⊆ (D.cell (G.map f.1)).1
      rw [G.index d.1, G.index f.1]; exact (Finset.image_subset_image_iff e.injective).symm)
    (fun c d _ => (G.row c.1 (PointImageSemantics.belowEquiv S.scheme e he c.1 d)).symm)
    (q ∘ fullEquiv S e he G heff1 heff2)
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h.symm

theorem inherited_lift_of {ι : Type*} [DecidableEq ι] {A B C : Finset ι}
    {R : Finset (Finset ι)} {m nL nR : ℕ} (I : WholeDonorBoundary.Input A B C R m nL nR)
    {D : CellScheme A} {sem : Semantics D}
    (Gd : ExactSemanticFace I.leftRows sem) (Gp : ExactSemanticFace I.rightRows sem)
    {U V : Finset ι × ℕ} (hU : U ∈ AmalgamationPlan.Plan.gradedPlan R)
    (hV : V ∈ AmalgamationPlan.Plan.gradedPlan R)
    (h : GradedLe U V) (hv : V.1 ⊆ B ∨ V.1 ⊆ C) : CoatomBoundaryExtension.CappedLift sem h := by
  by_cases he : U = V
  · subst V; exact CoatomBoundaryExtension.lift_refl
  rcases hv with hb | hc
  · exact Gd.lift hb (I.left_mem hU (h.1.trans hb)) (I.left_mem hV hb) h he
      (PointImageSemantics.bountiful _ _ _ _ I.left.complete I.left.bountiful)
  · exact Gp.lift hc (I.right_mem hU (h.1.trans hc)) (I.right_mem hV hc) h he
      (PointImageSemantics.bountiful _ _ _ _ I.right.complete I.right.bountiful)

theorem lift_of_equiv_at {ι ιF : Type*} [DecidableEq ι] [DecidableEq ιF] {A V : Finset ι} {AF : Finset ιF}
    {K : CellScheme A} {rows : Semantics K} {E : CellScheme AF} {semE : Semantics E}
    {j : ℕ} {eff : Finset ιF × ℕ} (hVA : V ⊆ A) (e : E.below eff ≃ K.below (V, j))
    (atE : E.below eff → K.below (A, j))
    (hid : ∀ d, CellScheme.below.mono (show GradedLe (V, j) (A, j) from ⟨hVA, le_rfl⟩) (e d) = atE d)
    (hresp : ∀ p, RespectsSemanticsBelow rows (V, j) p ↔ RespectsSemanticsBelow semE eff (p ∘ e))
    (hl : ∀ (p : E.below eff → ExtOrd) (q : K.below (A, j) → ExtOrd) (γ : ExtOrd),
      RespectsSemanticsBelow semE eff p → RespectsSemanticsBelow rows (A, j) q → SelfVis j γ →
      (∀ d, min (q (atE d)) γ = min (p d) γ) →
      ∃ r, RespectsSemanticsBelow rows (A, j) r ∧ (∀ d, r (atE d) = p d) ∧ ∀ d, min (r d) γ = min (q d) γ) :
    CoatomBoundaryExtension.CappedLift rows (show GradedLe (V, j) (A, j) from ⟨hVA, le_rfl⟩) := by
  intro p q γ hp hq hγ hag
  obtain ⟨r, hr, hread, hcap⟩ := hl (p ∘ e) q γ ((hresp p).mp hp) hq hγ fun d => by rw [← hid d]; exact hag (e d)
  exact ⟨r, hr, hcap, fun d => by obtain ⟨x, rfl⟩ := e.surjective d; rw [hid]; exact hread x⟩

theorem lift_of_base_equiv {ι ιF : Type*} [DecidableEq ι] [DecidableEq ιF] {A V : Finset ι} {AF : Finset ιF}
    {K B : CellScheme A} {rows : Semantics K} {brows : Semantics B} {E : CellScheme AF} {semE : Semantics E}
    {eff : Finset ιF × ℕ} (hVA : V ⊆ A) (e : E.below eff ≃ K.below (V, 1))
    (b : B.below (A, 1) ≃ K.below (A, 1)) (baseAt : E.below eff → B.below (A, 1))
    (hid : ∀ x, CellScheme.below.mono (show GradedLe (V, 1) (A, 1) from ⟨hVA, le_rfl⟩) (e x) = b (baseAt x))
    (hrespE : ∀ p, RespectsSemanticsBelow rows (V, 1) p ↔ RespectsSemanticsBelow semE eff (p ∘ e))
    (hrespB : ∀ p, RespectsSemanticsBelow brows (A, 1) p ↔ RespectsSemanticsBelow rows (A, 1) (p ∘ b.symm))
    (hl : ∀ {p : E.below eff → ExtOrd} {q : B.below (A, 1) → ExtOrd} {γ : ExtOrd},
      RespectsSemanticsBelow semE eff p → RespectsSemanticsBelow brows (A, 1) q → SelfVis 1 γ →
      (∀ d, min (q (baseAt d)) γ = min (p d) γ) →
      ∃ r, RespectsSemanticsBelow brows (A, 1) r ∧ (∀ d, r (baseAt d) = p d) ∧ ∀ d, min (r d) γ = min (q d) γ) :
    CoatomBoundaryExtension.CappedLift rows (show GradedLe (V, 1) (A, 1) from ⟨hVA, le_rfl⟩) := by
  intro p q γ hp hq hγ hag
  have hq' : RespectsSemanticsBelow brows (A, 1) (q ∘ b) :=
    (hrespB _).mpr (by simpa only [Function.comp_def, Equiv.apply_symm_apply] using hq)
  obtain ⟨r, hr, hread, hcap⟩ := hl ((hrespE p).mp hp) hq' hγ fun d => by
    change min (q (b (baseAt d))) γ = min (p (e d)) γ; rw [← hid d]; exact hag (e d)
  exact ⟨r ∘ b.symm, (hrespB r).mp hr,
    fun d => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hcap (b.symm d),
    fun d => by obtain ⟨x, rfl⟩ := e.surjective d; rw [Function.comp_apply, hid, Equiv.symm_apply_apply]; exact hread x⟩

/-! ## Shared faces, coding, and cut transport for padded towers -/

section FacesAndCoding
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (C : PaddedLadder.Ctx A)

def baseFace {T : Finset ι} {E : CellScheme T} {oldRows : Semantics E}
    (G : ExactSemanticFace oldRows C.sem) (hT : ¬ A ⊆ T) :
    ExactSemanticFace oldRows C.baseRows :=
  SeparatedLayerFace.face C.D
    (RelativeLadderLayer.Point (X := C.Fld) (Q := C.Anchor 1)) 1 Nat.one_pos (by have := C.hA; omega)
    (RelativeLadderLayer.separated C.D C.hproper) C.sem C.baseRows
    (RelativeLadderLayer.inherited_row C.D C.sem (by have := C.hA; omega) C.field (C.fields 1) C.hproper) G hT

def initialFace {T : Finset ι} {E : CellScheme T} {oldRows : Semantics E}
    (G : ExactSemanticFace oldRows C.sem) (hT : ¬ A ⊆ T) :
    ExactSemanticFace oldRows C.rows :=
  SeparatedLayerFace.face C.input.lower
    (LadderWeightedSuccessor.Input.Node (U := C.Anchor 2) (V := Empty)) 2
    (by decide) C.hA C.input.separation C.input.lowerRows C.input.rows C.input.inherited_row
    (baseFace C G hT) hT

def layerFace {k : ℕ} (P : PaddedLadder.Layer C k) {T : Finset ι} {E : CellScheme T} {oldRows : Semantics E}
    (G : ExactSemanticFace oldRows C.sem) (hT : ¬ A ⊆ T) :
    ExactSemanticFace oldRows P.rows :=
  let L := baseFace C G hT
  { map := L.map.trans ⟨P.baseMap, P.base_mono.injective⟩
    index := fun d => (P.base_index _).trans (L.index d)
    exhaustive := fun z hz => by
      rcases P.cases z with ⟨d, rfl⟩ | ⟨hs, _, _⟩
      · obtain ⟨c, rfl⟩ := L.exhaustive d (by change (P.carrier.cell (P.baseMap d)).1 ⊆ T at hz; rwa [P.base_index] at hz)
        exact ⟨c, rfl⟩
      · exact (hT (hs ▸ hz)).elim
    row := fun c d => (P.base_row (L.map c) ⟨L.map d.1, by rw [L.index, L.index]; exact d.2⟩).trans (L.row c d) }

def stepFace {k : ℕ} (P : PaddedLadder.Layer C k) (hk : 2 ≤ k) (hnext : k + 1 ≤ A.card)
    {T : Finset ι} {E : CellScheme T} {oldRows : Semantics E}
    (G : ExactSemanticFace oldRows P.rows) (hT : ¬ A ⊆ T) :
    ExactSemanticFace oldRows (P.stepRows hk hnext) :=
  SeparatedLayerFace.face P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext
    (P.separated (by omega)) P.rows (P.stepRows hk hnext) (P.stepInherited_row hk hnext) G hT

def buildFace {T : Finset ι} {E : CellScheme T} {oldRows : Semantics E}
    (G : ExactSemanticFace oldRows C.sem) (hT : ¬ A ⊆ T) :
    (t : ℕ) → (ht : t + 2 ≤ A.card) → ExactSemanticFace oldRows (C.build t ht).rows
  | 0, _ => initialFace C G hT
  | t + 1, ht => stepFace C (C.build t (by omega)) (by omega) ht (buildFace G hT t (by omega)) hT

theorem buildFace_map {T : Finset ι} {E : CellScheme T} {oldRows : Semantics E}
    (G : ExactSemanticFace oldRows C.sem) (hT : ¬ A ⊆ T) (t : ℕ) (ht : t + 2 ≤ A.card) (d : Cell E) :
    (buildFace C G hT t ht).map d =
      (C.build t ht).baseMap (RelativeLadderLayer.old C.D (by have := C.hA; omega) (G.map d)) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (PaddedLadder.Layer.stepOld (C.build t (by omega)) (by omega)) (ih (by omega))

theorem buildFace_strictMono {T : Finset ι} {E : CellScheme T} {oldRows : Semantics E}
    (G : ExactSemanticFace oldRows C.sem) (hT : ¬ A ⊆ T) (hG : StrictMono G.map)
    (t : ℕ) (ht : t + 2 ≤ A.card) : StrictMono (buildFace C G hT t ht).map := by
  have he : (buildFace C G hT t ht).map = fun d =>
      (C.build t ht).baseMap (RelativeLadderLayer.old C.D (by have := C.hA; omega) (G.map d)) :=
    funext (buildFace_map C G hT t ht)
  rw [he]
  exact (C.build t ht).base_mono.comp ((SourceLayerCarrier.old_order _ _ _ _ _).comp hG)

theorem initial_coded (hsem : C.sem.IsCoded)
    (hfc : ∀ a f, IsCodedLabel 2 (C.fields 2 a f)) : C.rows.IsCoded := by
  refine CanonicalCodingSupport.layer C.input.lower
    (LadderWeightedSuccessor.Input.Node (U := C.Anchor 2) (V := Empty)) 2 (by decide) C.hA
    C.input.separation C.input.lowerRows C.input.rows
    (RelativeLadderLayer.coded C.D C.sem (by have := C.hA; omega) C.field (C.fields 1) C.hproper hsem)
    C.input.inherited_row fun ⟨a, v⟩ d => ?_
  cases v with
  | some v => exact Empty.elim v
  | none =>
    change IsCodedLabel 2 (C.rows.E (C.leaf a) d); rw [C.leaf_row]
    exact CanonicalCodingSupport.supported (fun _ hz => CanonicalCodingSupport.grid _ _ hz)
      (hfc a) (C.source_supported a d.1)

theorem step_coded {k : ℕ} (P : PaddedLadder.Layer C k) (hk : 2 ≤ k) (hnext : k + 1 ≤ A.card)
    (hc : P.rows.IsCoded) (hfc : ∀ a f, IsCodedLabel (k + 1) (C.fields (k + 1) a f)) :
    (P.stepRows hk hnext).IsCoded :=
  CanonicalCodingSupport.layer P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext
    (P.separated (by omega)) P.rows (P.stepRows hk hnext) hc (P.stepInherited_row hk hnext) fun a d =>
    ((P.stepData hk hnext).row_new (P.stepController hnext a) d).symm ▸
      CanonicalCodingSupport.supported (fun _ hz => CanonicalCodingSupport.grid _ _ hz)
        (hfc a) (P.stepSource_supported hk hnext a d.1)

theorem build_coded (hsem : C.sem.IsCoded)
    (hfc : ∀ j a f, IsCodedLabel j (C.fields j a f)) (t : ℕ) (ht : t + 2 ≤ A.card) :
    (C.build t ht).rows.IsCoded := by
  induction t with
  | zero => exact initial_coded C hsem (hfc 2)
  | succ t ih => exact step_coded C _ _ _ (ih (by omega)) (hfc _)

theorem step_lift {k : ℕ} (P : PaddedLadder.Layer C k) (hk : 2 ≤ k) (hnext : k + 1 ≤ A.card)
    {U V : Finset ι × ℕ} (h : GradedLe U V) (hv : V.2 ≤ k)
    (hl : CoatomBoundaryExtension.CappedLift P.rows h) :
    CoatomBoundaryExtension.CappedLift (P.stepRows hk hnext) h :=
  SeparatedLayerFace.lift P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext
    (P.separated (by omega)) P.rows (P.stepRows hk hnext) (P.stepInherited_row hk hnext) h
    (fun h => by have := h.2; omega) hl

def baseEquiv {k : ℕ} (P : PaddedLadder.Layer C k) : C.base.below (A, 1) ≃ P.carrier.below (A, 1) :=
  Equiv.ofBijective (fun d => ⟨P.baseMap d.1, by simpa only [P.base_index] using d.2⟩)
    ⟨fun _ _ h => Subtype.ext (P.base_mono.injective (congrArg Subtype.val h)), fun d => by
      rcases P.cases d.1 with ⟨b, hb⟩ | ⟨_, hg, _⟩
      · exact ⟨⟨b, by simpa only [hb, P.base_index] using d.2⟩, Subtype.ext hb.symm⟩
      · have := d.2.2; change 2 ≤ (P.carrier.cell d.1).2 at hg; omega⟩

theorem base_respects_iff {k : ℕ} (P : PaddedLadder.Layer C k) (p : C.base.below (A, 1) → ExtOrd) :
    RespectsSemanticsBelow C.baseRows (A, 1) p ↔
      RespectsSemanticsBelow P.rows (A, 1) (p ∘ (baseEquiv C P).symm) :=
  respects_iff_of_equiv (baseEquiv C P) (fun d => (congrArg Prod.snd (P.base_index d.1)).symm)
    (fun d e => by
      change (C.base.cell d.1).1 ⊆ (C.base.cell e.1).1 ↔
        (P.carrier.cell (P.baseMap d.1)).1 ⊆ (P.carrier.cell (P.baseMap e.1)).1
      rw [P.base_index, P.base_index])
    (fun c d _ => (P.base_row c.1 d).symm) p

end FacesAndCoding

end
end VaughtConjecture.Knight.PaddedLifts
