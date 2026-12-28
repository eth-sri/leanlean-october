/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedStep
public import VaughtConjecture.Knight.GradeSplice
public import VaughtConjecture.Knight.HighLayerBountiful
public import VaughtConjecture.Knight.RowFactorization
public import VaughtConjecture.Knight.ReceivingRankLift
public import VaughtConjecture.Knight.RelativeLadderAmbient
public import VaughtConjecture.Knight.AmbientGradeCharts

/-! # Original lifts of padded layers

For every side of a source, a lawful labelling of the side extends any lawful labelling of a
padded layer with which it agrees below a visible cap. The first layer uses rank repair, the
successor uses owner factorization above the previous cut and restoration below it.
-/

@[expose] public section

namespace VaughtConjecture.Knight.Padded
open Transform Value ExtOrd CappedDonor SharpWitnessComposition PairedSlotComparison
  CanonicalPairedInverse AmalgamationPlan GradeTailRestoration
open LadderScalarRendering (fieldRank rank_bot bot_not_values rank_mono rank_strict mem_values
  rank_le_card rank_lt_next values_card_le fieldRank_agreement next fieldRank_le)
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} {F : Source I} {hA : 0 < A.card} {hB : B ⊂ A}
  {hC : C ⊂ A} {k : ℕ} (P : Layer F hA hB hC k) (σ : F.Side)

/-- The field read by a side cell. -/
abbrev Source.Side.pick (d : Cell σ.O.scheme) : F.Field := F.field (σ.map d)

namespace Layer

/-- The occurrence of a side cell in the lower set of a layer. -/
def at' (d : σ.O.scheme.below (Finset.univ, σ.cut k)) : P.carrier.below (A, k) :=
  ⟨P.original (σ.map d.1), by
    rw [original_index]
    exact ⟨I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan _),
      (σ.grade d.1).le.trans (d.2.2.trans (σ.cut_le k))⟩⟩

theorem at_grade (d) :
    P.carrier.grade (P.at' σ d).1 = σ.O.scheme.grade d.1 :=
  (congrArg Prod.snd (P.original_index _)).trans (σ.grade d.1)

/-- Capped extension of side labellings to the lower set of a layer. -/
def Lifts : Prop := ∀ ⦃p q γ ⦄,
  RespectsSemanticsBelow σ.O.rows _ p →
  RespectsSemanticsBelow P.rows _ q → SelfVis k γ →
  (∀ d, min (q (P.at' σ d)) γ = min (p d) γ) →
  ∃ r, RespectsSemanticsBelow P.rows _ r ∧ (∀ d, r (P.at' σ d) = p d) ∧
    ∀ d, min (r d) γ = min (q d) γ

/-- Every admissible profile is read by a lawful labelling of the layer. -/
def Sections : Prop := ∀ ⦃S⦄, F.Adm k S → ∃ w, RespectsSemanticsBelow P.rows _ w ∧
  ∀ d : I.boundary.below (A, k),
    w ⟨P.original d.1, (P.original_index d.1).symm ▸ d.2⟩ = S (F.field d.1)

variable {P σ}

theorem Sections.supply (hP : P.Sections) (hk : k ≤ σ.s)
    {p}
    (hp : RespectsSemanticsBelow σ.O.rows _ p) :
    ∃ r, RespectsSemanticsBelow P.rows _ r ∧ ∀ d, r (P.at' σ d) = p d := by
  obtain ⟨S, hS, hr, -⟩ := σ.repair hk (F.zero k) hp (selfVis_bot k) (by simp)
  obtain ⟨w, hw, hread⟩ := hP hS
  exact ⟨w, hw, fun d => (hread ⟨σ.map d.1,
    I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan _),
    (σ.grade d.1).le.trans (d.2.2.trans (σ.cut_le k))⟩).trans (hr d)⟩

end Layer

/-! ## The first layer -/

section First
open RelativeLadderLayer

theorem first_sections : (first F hA hB hC).Sections := fun _ hS => by
  obtain ⟨a, ha⟩ := Source.exists_rank_anchor le_rfl hS
  exact ⟨_, renderWith_respects _ I.rows hA F.field _ _ a _ ha (by simp)
    (F.visible le_rfl hS) rfl (F.lawful hS),
    fun d => renderWith_old _ _ _ _ a _ ⊤ ha d.1⟩

variable {σ}

local notation "H" => rungs (X := F.Field)

local instance : Fintype (σ.O.scheme.below (Finset.univ, σ.cut 1)) := Fintype.ofFinite _

theorem exists_rank_repair (hs : 1 ≤ σ.s) (a : F.Anchor 1) {τ : ExtOrd → ExtOrd}
    (hτ : Witness (gTop 1) τ) {p}
    (hp : RespectsSemanticsBelow σ.O.rows (Finset.univ, σ.cut 1) p) {γ : ExtOrd}
    (hγ : SelfVis 1 γ) (hpos : ⊥ < γ)
    (hag : ∀ d, min (τ (SupportLadderRows.source H (fieldRank a.1 (σ.pick d.1)))) γ = min (p d) γ)
    (c) (hactive : γ < p c) :
    ∃ (b : F.Anchor 1) (ν : ExtOrd → ExtOrd) (B : ℕ), BoundedMap 1 ν ∧
      (∀ f, a.1 f < grid 1 B ↔ τ (SupportLadderRows.source H (fieldRank a.1 f)) < γ) ∧
      (∀ d, ν (b.1 (σ.pick d.1)) = p d) ∧ ∀ f, min (a.1 f) (grid 1 B) = min (b.1 f) (grid 1 B) := by
  classical
  let v (f) := τ (SupportLadderRows.source H (fieldRank a.1 f))
  have hcut : σ.cut 1 = 1 := le_antisymm (σ.cut_le _) ((σ.O.scheme.grade_pos c.1).trans_le c.2.2)
  have hgr (d : σ.O.scheme.below (Finset.univ, σ.cut 1)) : σ.O.scheme.grade d.1 = σ.cut 1 :=
    le_antisymm d.2.2 (hcut.le.trans (σ.O.scheme.grade_pos d.1))
  obtain ⟨c₀, hc₀⟩ := σ.O.complete (Finset.univ, σ.cut 1) (Plan.mem_gradedPlan.mpr
    ⟨σ.O.scheme.isPlan.domain_mem, by omega, by simpa [hcut] using hs⟩)
  obtain ⟨c', hc', hmax⟩ := AmbientGradeCharts.exists_maximizer hp
    ⟨⟨c₀, by grind [GradedLe.refl]⟩, hc₀⟩
  have hg : σ.O.scheme.grade c'.1 = 1 := by grind
  have hκ := FullRowLifting.orderInterpolate_bounded (E := a.1) (r := v) (F.visible le_rfl a.2.2)
    (by grind [CappedDonor.Ref.selfVis_map, SupportLadderRows.source_visible])
  have hread (f) : (FullRowLifting.orderInterpolate a.1 v ∘ trim 1) (a.1 f) = v f :=
    (congrArg _ (trim_of_short (a.short f))).trans (FullRowLifting.orderInterpolate_read
      (fun i j h => hτ.mono (SupportLadderRows.source_mono H (rank_mono _ h))) (by grind [rank_bot, bot_not_values, SupportLadderRows.source_zero, hτ.bot]) f)
  have hle : GradedLe (σ.O.scheme.cell c'.1) (Finset.univ, σ.cut 1) := by
    grind
  have hge : GradedLe (Finset.univ, σ.cut 1) (σ.O.scheme.cell c'.1) := by
    grind
  obtain ⟨B, f, ν, hB, hmin, hf, hν, -, hνf, hfB, hνB, hνc⟩ := RowFactorization.exists_factorization
    σ.O.consistent c'.1 (2 * Fintype.card F.Field) ((σ.lawful a.2.2).mono hle) (hp.mono hle)
    (fun d => by rw [hg]; exact a.code (σ.pick d.1)) (by grind [hκ.witness])
    (by grind) hpos (hactive.trans_le (hmax c (hgr c)))
    fun d => (congrArg (min · γ) (hread _)).trans (by grind)
  rw [hg] at hν hfB hνB
  simp only [hg] at hmin
  obtain ⟨T, hT, hTread, hTcap⟩ := σ.repair hs a.2.2 (hf.mono hge) (grid_visible 1 B)
    fun d => hfB (CellScheme.below.mono hge d)
  obtain ⟨r⟩ := Source.exists_repair le_rfl a hT fun d => (hTcap d).symm
  refine ⟨r.anchor, ν ∘ r.decoder, B, bounded_comp r.witness hν le_rfl, fun f => ?_, fun d => ?_,
    fun f => (r.prefix_eq f).symm⟩
  · rw [show τ _ = _ from (hread f).symm]
    refine ⟨fun h => ?_, fun h => not_le.mp fun hn => h.not_ge ?_⟩
    · rcases a.code f with h' | ⟨b, i, hb, hi, h'⟩
      · rw [h', hκ.witness.bot]; assumption
      · have hv := F.visible le_rfl a.2.2 f
        rw [h', selfVis_ofOrd_iff, finitePart_mul_add] at hv
        obtain rfl : i = 1 := by omega
        rw [h'] at h ⊢
        refine hmin b (not_le.mp fun hn => h.not_ge ?_)
        exact ofOrd_le_ofOrd.mpr (add_le_add (by gcongr) le_rfl)
    · exact (min_eq_right_iff.mp ((hνc _).symm.trans (min_eq_right hνB))).trans (hκ.witness.mono hn)
  · refine (congrArg ν ((r.readback _).trans (hTread d))).trans
      ((hνf (CellScheme.below.mono hge d)).trans (min_eq_left (hmax d (hgr d))))

theorem first_lifts : (first F hA hB hC).Lifts σ := by
  classical
  intro p q γ hp hq hγ hag
  by_cases hi : ∀ d, p d ≤ γ
  · exact ⟨fun d => min (q d) γ, hq.cap hγ, by grind,
      by simp⟩
  obtain ⟨c, hc⟩ := not_forall.mp hi
  have hs : 1 ≤ σ.s := (σ.O.scheme.grade_pos c.1).trans_le (gradeC_le c.1)
  by_cases hz : γ = ⊥
  · obtain ⟨w, hw, hr⟩ := first_sections.supply hs hp
    exact ⟨w, hw, hr, by grind⟩
  have hpos := bot_lt_iff_ne_bot.mpr hz
  have hactive := not_le.mp hc
  let src (a : F.Anchor 1) := image I.boundary hA F.field (F.fields 1) a
    (SupportLadderRows.source H)
  have hsrc (a) (d : σ.O.scheme.below (Finset.univ, σ.cut 1)) :
      src a ((first F hA hB hC).at' σ d).1 =
        SupportLadderRows.source H (fieldRank a.1 (σ.pick d.1)) := by
    change image _ _ _ _ _ _ (old I.boundary hA (σ.map d.1)) = _
    rw [image, rankIndex_old]
    rfl
  obtain ⟨a, τ, hτ, _, hread⟩ :=
    exists_capped_leaf_chart I.boundary I.rows hA F.field _ (proper I hB hC)
      (Source.normalized le_rfl le_rfl (F.zero 1) fun _ => bot_ne_top) hq hγ
  have hpr (d) : min (τ (SupportLadderRows.source H (fieldRank a.1 (σ.pick d.1)))) γ =
      min (p d) γ := by
    rw [← hsrc]
    exact (congrArg (min · γ) (hread _)).trans (by grind)
  obtain ⟨b, ν, B, hν, hcut, hνread, hpref⟩ := exists_rank_repair hs a hτ hp hγ hpos hpr c hactive
  let l := next (LadderScalarRendering.values a.1) (grid 1 B)
  let f (i : ℕ) := τ (SupportLadderRows.source H i)
  have hf : Monotone f := hτ.mono.comp (SupportLadderRows.source_mono H)
  have hf0 : f 0 = ⊥ := by simp only [f, SupportLadderRows.source_zero, hτ.bot]
  have hfieldc : grid 1 B ≤ a.1 (σ.pick c.1) := not_lt.mp fun hh => by
    have hl := (hcut _).mp hh
    have he := hpr c
    rw [min_eq_left hl.le, min_eq_right hactive.le] at he
    exact hl.ne he
  have hcmem := mem_values.mpr ⟨ne_of_gt ((bot_lt_ofOrd _).trans_le hfieldc), _, rfl⟩
  have hlc : l ≤ (LadderScalarRendering.values a.1).card :=
    (not_lt.mp fun h => ((rank_lt_next hcmem).mp h).not_ge hfieldc).trans (rank_le_card _ _)
  have hlpos : 0 < l := Nat.succ_pos _
  have hab : FiniteProfileControllers.Agree (fieldRank a.1) (fieldRank b.1) l :=
    fieldRank_agreement (bot_lt_ofOrd _) hpref
  have hne {d} (hd : 0 < fieldRank a.1 d) : a.1 d ≠ ⊥ := fun he => by
    simp only [fieldRank, he, rank_bot (bot_not_values _), lt_irrefl] at hd
  have hiff {d} (hd : 0 < fieldRank a.1 d) : fieldRank a.1 d < l ↔ a.1 d < grid 1 B :=
    rank_lt_next (mem_values.mpr ⟨hne hd, d, rfl⟩)
  have hlow (i) (hi : i < l) : f i < γ := by
    rcases i.eq_zero_or_pos with rfl | hz
    · exact hf0 ▸ hpos
    obtain ⟨d, rfl⟩ := ReceivingRankLift.exists_field_rank a.1 hz (hi.le.trans hlc)
    exact (hcut d).mp ((hiff hz).mp hi)
  have hreach : γ ≤ f l := by
    obtain ⟨d, hd⟩ := ReceivingRankLift.exists_field_rank a.1 hlpos hlc
    exact not_lt.mp fun hl => ((hiff (by omega)).mpr ((hcut d).mpr (by
      simpa only [hd] using hl))).ne hd
  have horder (d e : σ.O.scheme.below (Finset.univ, σ.cut 1))
      (h : fieldRank b.1 (σ.pick d.1) ≤ fieldRank b.1 (σ.pick e.1)) : p d ≤ p e := by
    rw [← hνread d, ← hνread e]
    refine hν.mono (not_lt.mp fun hh => (rank_strict (mem_values.mpr
      ⟨ne_of_gt (bot_le.trans_lt hh), _, rfl⟩) hh).not_ge h)
  obtain ⟨g, hg, hg0, hgv, hglow, hgreach, hgread⟩ := ReceivingRankLift.exists_table
    (fun d : σ.O.scheme.below (Finset.univ, σ.cut 1) => fieldRank a.1 (σ.pick d.1))
    (fun d => fieldRank b.1 (σ.pick d.1)) p f hlpos hf hf0
    (fun i => CappedDonor.Ref.selfVis_map hτ le_rfl (SupportLadderRows.source_visible _ _))
    (fun d => selfVis_mono (hp.orderly d).symm (σ.O.scheme.grade_pos d.1)) hγ hlow hreach
    (fun d => hab _) hpr horder
  obtain ⟨κ, hκ, hκread⟩ := ReceivingRankLift.exists_rank_decoder H g hg hg0 hgv
  have hcaps (d : (base F hA).below (A, 1)) : min (κ (src b d.1)) γ = min (q d) γ := by
    refine (congrArg (min · γ) (hκread _ (by simp [rankIndex_bound]))).trans ?_
    rw [← hread d]
    have hc := FiniteProfileControllers.le_cut
      (hlc.trans ((values_card_le a.1).trans (Nat.le_succ _)) : l ≤ H) hab
    let r (a : F.Anchor 1) := rankIndex I.boundary hA F.field (F.fields 1) a d.1
    have hh : min (r a) (FiniteProfileControllers.cut H (fieldRank a.1) (fieldRank b.1)) =
      min (r b) (FiniteProfileControllers.cut H (fieldRank a.1) (fieldRank b.1)) :=
      rankIndex_agreement I.boundary hA F.field (F.fields 1) a b d.1
    change min (g (r b)) γ = f (r a)
    by_cases hia : r a < l
    · rw [show r b = r a by omega, hglow _ hia, min_eq_left (hlow _ hia).le]
    · rw [min_eq_right (hgreach.trans (hg (by omega)))]
      exact le_antisymm (hreach.trans (hf (not_lt.mp hia)))
        ((hread d).trans_le (by simp))
  exact ⟨_, map_respects_of_positive_cap_agreement (ladder_respects I.boundary I.rows hA F.field _
      (proper I hB hC) (fun a => F.lawful a.2.2) (SupportLadderRows.leaf (Nat.succ_pos _) b)) hq
      (fun d => d.2.2) hκ hz hcaps,
    fun d => (congrArg κ (hsrc b d)).trans ((hκread _ (Nat.le_succ_of_le (fieldRank_le _ _))).trans
      (hgread d)), hcaps⟩

end First

/-! ## The successor -/

namespace Layer
variable (hk : 1 ≤ k) (hnext : k + 1 ≤ A.card)

theorem source_original (a d) :
    P.source hk hnext a ((P.successor hk hnext).original d) = a.1 (F.field d) :=
  (P.source_old hk hnext a _).trans (P.original_readback _ _ _ _ (by grind [grid_mono])
    ceiling_mono a.bound d)

theorem source_base (a d) :
    P.source hk hnext a (P.old hnext (P.baseMap d)) =
      RelativeLadderLayer.renderWith I.boundary hA F.field (F.fields 1)
        (P.birth k.le_succ a.1 a.2.2 a.ne_top) a.1 (CanonicalFieldLayer.ceiling (k + 1) F.Field) d :=
  (P.source_old hk hnext a _).trans (P.render_base _ _ _ _ (by grind [grid_mono])
    ceiling_mono a.bound d)

theorem source_bound (a d) :
    P.source hk hnext a d ≤ CanonicalFieldLayer.ceiling (k + 1) F.Field := by
  by_cases hd : (P.nextCarrier hnext).cell d = (A, k + 1)
  · exact (P.data hk hnext).profile_bound _ d (by simp_all)
  obtain ⟨x, rfl⟩ := P.exists_old hnext hd
  exact (P.source_old hk hnext a x).trans_le (P.selected_bound a x)

/-- Decoding a canonical source is lawful as soon as it is lawful on the boundary. -/
theorem decoded_lawful (a) {δ : ExtOrd → ExtOrd} (hδ : Witness (gTop (k + 1)) δ)
    (hreflect : ∀ f, δ (a.1 f) = ⊥ → a.1 f = ⊥)
    (hor : RespectsSemanticsBelow I.rows (A, k + 1) fun d => δ (a.1 (F.field d.1))) :
    RespectsSemanticsBelow (P.nextRows hk hnext) (A, k + 1) fun d => δ (P.source hk hnext a d.1) := by
  have hl : RespectsSemanticsBelow (baseRows F hA hB hC) (A, k + 1)
      fun d => δ (P.source hk hnext a (P.old hnext (P.baseMap d.1))) := by
    by_cases hz : δ (CanonicalFieldLayer.ceiling (k + 1) F.Field) = ⊥
    · simp only [fun d => le_bot_iff.mp ((hδ.mono (P.source_bound hk hnext a d)).trans_eq hz)]
      exact RespectsSemanticsBelow.bot _ _
    simp only [source_base]
    refine RelativeLadderLayer.image_respects I.boundary I.rows hA F.field _ _ _
      (fun i => δ _)
      (hδ.mono.comp (LadderScalarRendering.level_mono (LadderScalarRendering.values_bound a.bound)))
      (by simp [LadderScalarRendering.level_zero, hδ.bot]) (fun i => ?_) (fun i hi _ => ?_) ?_
    · have he := hδ.clause5 (LadderScalarRendering.level (LadderScalarRendering.values a.1)
        (CanonicalFieldLayer.ceiling (k + 1) F.Field) i) 1
        (by simp [gTop_of_le]) 1 le_rfl
      rw [LadderScalarRendering.level_visible (C := CanonicalFieldLayer.ceiling (k + 1) F.Field)
        (F.visible k.succ_pos a.2.2)
        ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono k.succ_pos) i] at he
      grind
    · have hp := LadderScalarRendering.level_pos (bot_not_values a.1)
        (LadderScalarRendering.values_bound a.bound) (by grind [hδ.bot]) hi
      grind [LadderScalarRendering.level_supported, LadderScalarRendering.values]
    · simpa only [P.birth_ranks, LadderScalarRendering.field_readback] using hor
  refine map_respects_of_short_or_local ((P.data hk hnext).profile_respects _) (fun d => d.2.2) hδ
    fun c => ?_
  rcases P.next_cases hk hnext c.1 with ⟨b, he⟩ | ⟨hs, hg, _⟩
  · right
    rcases c with ⟨c, hc⟩
    obtain rfl : c = _ := he
    exact ((P.next_base_respects hk hnext b (fun d => δ (P.source hk hnext a d))).mpr
      (hl.mono (by
      grind [next_base_index]))).locality ⟨_, GradedLe.refl _⟩
  · exact .inl (P.next_short hk hnext c.1 hs hg)

theorem successor_sections : (P.successor hk hnext).Sections := fun _ hS => by
  obtain ⟨a, δ, hδ, hread, hreflect⟩ := Source.exists_decoder k.succ_pos hS
  exact ⟨_, P.decoded_lawful hk hnext a hδ hreflect (by simpa [hread] using F.lawful hS),
    fun d => (congrArg δ (P.source_original hk hnext a d.1)).trans (hread _)⟩

/-- Every lawful labelling of a successor is charted by a canonical source at its top cap. -/
theorem exists_chart {q}
    (hq : RespectsSemanticsBelow (P.nextRows hk hnext) (A, k + 1) q) :
    ∃ (a : F.Anchor _) (τ : ExtOrd → ExtOrd) (M : ExtOrd), Witness (gTop (k + 1)) τ ∧
      (∀ d, (P.nextCarrier hnext).grade d.1 = k + 1 → q d ≤ M) ∧
      ∀ d, τ (P.source hk hnext a d.1) = min (q d) M := by
  let c₀ := P.controller hnext (Source.normalized k.succ_pos le_rfl (F.zero _) fun _ => bot_ne_top)
  obtain ⟨H⟩ := AmbientGradeCharts.exists_chart hq ⟨⟨c₀.1, c₀.2.symm ▸ GradedLe.refl _⟩, c₀.2⟩
  exact ⟨(P.memberEquiv hk hnext).symm _, H.shift, q H.owner, H.witness,
    H.dominates, fun d => (congrArg H.shift (P.row_source hk hnext ⟨H.owner.1, H.index⟩ _)).symm.trans
      (H.read_capped d d.2.2)⟩

variable {σ}

/-- Repair of a labelling at an active full-grade owner of a side. -/
theorem owner_capped (c)
    (hc : σ.O.scheme.cell c.1 = (Finset.univ, σ.cut (k + 1))) (hg : σ.O.scheme.grade c.1 = k + 1)
    {p q}
    (hp : RespectsSemanticsBelow σ.O.rows _ p)
    (hq : RespectsSemanticsBelow (P.nextRows hk hnext) _ q) {γ}
    (hγ : SelfVis (k + 1) γ) (hpos : ⊥ < γ) (hactive : γ < p c)
    (hag : ∀ d, min (q ((P.successor hk hnext).at' σ d)) γ = min (p d) γ) :
    ∃ u, RespectsSemanticsBelow (P.nextRows hk hnext) _ u ∧
      (∀ d, u ((P.successor hk hnext).at' σ d) = min (p d) (p c)) ∧
      (∀ d, min (u d) γ = min (q d) γ) ∧ ∀ d, u d ≤ p c := by
  classical
  obtain ⟨a, τ, M, hτ, hmax, hread⟩ := P.exists_chart hk hnext hq
  have hreach := by
    have he := hag c
    rw [min_eq_right hactive.le] at he
    exact (he.ge.trans (by simp)).trans
      (hmax _ (((P.successor hk hnext).at_grade σ c).trans hg))
  have hchart (d) : min (τ (P.source hk hnext a d.1)) γ = min (q d) γ := by
    rw [hread, min_assoc, min_eq_right hreach]
  have hle : GradedLe (σ.O.scheme.cell c.1) (Finset.univ, σ.cut (k + 1)) := by
    rw [hc]; exact GradedLe.refl _
  obtain ⟨b, f, ν, hb, -, hf, hν, hνb, hνf, hfb, hνδ, hνc⟩ := RowFactorization.exists_factorization
    σ.O.consistent c.1 _ ((σ.lawful a.2.2).mono hle) (hp.mono hle)
    (fun d => by rw [hg]; exact a.code _) (by rwa [hg]) (by rwa [hg])
    hpos hactive fun d => by
      refine Eq.trans ?_ ((hchart _).trans (hag _))
      exact congrArg (fun x => min _ γ) (P.source_original hk hnext a _).symm
  rw [hg] at hν hfb hνδ
  obtain ⟨T, hT, hTread, hTcap⟩ := σ.repair (hg.ge.trans (gradeC_le c.1)) a.2.2 (hf.mono (by
    rw [hc]; exact GradedLe.refl _))
    (grid_visible _ b) fun d => hfb _
  obtain ⟨r⟩ := Source.exists_repair k.succ_pos a hT fun d => (hTcap d).symm
  obtain ⟨hw, hwcap⟩ := OrbitPrefixSupport.decode_respects_of_positive_cut r.witness
    ((P.data hk hnext).profile_respects _)
    ((P.data hk hnext).profile_respects _) (fun d => d.2.2)
    (grid_visible ..) (ofOrd_ne_bot _) r.reaches r.grid_fixed r.boundary_fixed
    (fun d => P.source_supported hk hnext a d.1)
    fun d => P.source_agreement hk hnext r.anchor a (sourceGrid_endpoint (by omega))
      r.prefix_eq d.1
  have hcap (d ) :=
    (AmbientGradeCharts.map_cap_agreement hν.mono (hwcap d) hνδ).trans ((hνc _).trans (hchart d))
  refine ⟨_, map_respects_of_positive_cap_agreement hw hq (fun d => d.2.2)
    (boundedMap_of_witness hν) hpos.ne' hcap, fun d => ?_, hcap, fun _ => hνb _⟩
  exact (congrArg ν ((congrArg r.decoder (P.source_original hk hnext ..)).trans
    ((r.readback _).trans (hTread d)))).trans (hνf _)

variable {P}

/-- Restoration of a side below the new grade from lifts of the previous layer. -/
theorem Lifts.restore (hP : P.Lifts σ) {p u}
    (hp : RespectsSemanticsBelow σ.O.rows _ p)
    (hu : RespectsSemanticsBelow (P.nextRows hk hnext) _ u) {M}
    (hM : SelfVis (k + 1) M)
    (hread : ∀ d, min (u ((P.successor hk hnext).at' σ d)) M = min (p d) M) (hbound : ∀ d, u d ≤ M)
    (hmax : ∀ d, σ.O.scheme.grade d.1 = k + 1 → p d ≤ M) :
    ∃ r, RespectsSemanticsBelow (P.nextRows hk hnext) _ r ∧
      (∀ d, r ((P.successor hk hnext).at' σ d) = p d) ∧ ∀ d, min (r d) M = min (u d) M := by
  have hle := k.le_succ
  let e :=
    HighLayerBountiful.equiv P.carrier (F.Anchor (k + 1)) _ k.succ_pos hnext (A, k)
      fun h => absurd h.2 k.not_succ_le_self
  have hiff (v ) :=
    respects_iff_of_equiv e
      (fun d => (congrArg Prod.snd (HighLayerBountiful.equiv_cell _ _ _ _ _ _ _ d)).symm)
      (fun _ _ => by simp only [CellScheme.scope, e, HighLayerBountiful.equiv_cell])
      (fun b d _ => (P.inherited_row hk hnext b.1 d).symm) v
  let inc := CellScheme.below.mono (D := σ.O.scheme)
    (⟨Finset.Subset.rfl, σ.cut_mono hle⟩ : GradedLe (Finset.univ, σ.cut k) (Finset.univ, σ.cut (k + 1)))
  obtain ⟨v, hv, hvread, hvcap⟩ := hP (q := fun d => u (lowerIncl hle (e d))) (hp.mono _)
    ((hiff _).mpr (by
      simpa [Function.comp_def, lowerIncl, CellScheme.below.mono] using
        hu.mono (by simp [GradedLe])))
    (hM.mono hle) fun d => hread (inc d)
  have hag (d) := by
    simpa using hvcap (e.symm d)
  refine ⟨splice u _, splice_respects hle hu ((hiff v).mp hv) (fun d _ => hbound d) hag,
    fun d => ?_, splice_cap hle hag⟩
  have hgd := (P.successor hk hnext).at_grade σ d
  by_cases hd : σ.O.scheme.grade d.1 ≤ k
  · rw [splice_low u _ _ (hgd.trans_le hd)]
    exact (congrArg v (e.symm_apply_apply (P.at' σ ⟨d.1, d.2.1, σ.le_cut _ hd⟩))).trans (hvread _)
  rw [splice_high u _ _ (hgd.symm ▸ hd), ← min_eq_left (hbound _), hread]
  exact min_eq_left (hmax d (le_antisymm (d.2.2.trans (σ.cut_le _)) (not_le.mp hd)))

/-- Lifts pass to the successor. -/
theorem Lifts.successor (hP : P.Lifts σ) : (P.successor hk hnext).Lifts σ := by
  intro p q γ hp hq hγ hag
  by_cases hi : ∀ d, σ.O.scheme.grade d.1 = k + 1 → p d ≤ γ
  · obtain ⟨r, hr, hread, hcap⟩ := hP.restore hk hnext hp (hq.cap hγ) hγ
      (by simp_all) (by simp) hi
    exact ⟨r, hr, hread, by simp_all ⟩
  push Not at hi
  obtain ⟨d, hd, hpd⟩ := hi
  have hs := hd ▸ gradeC_le d.1
  by_cases hz : γ = ⊥
  · obtain ⟨r, hr, hread⟩ := (P.successor_sections hk hnext).supply hs hp
    exact ⟨r, hr, hread, by simp_all⟩
  have hcut := le_antisymm (σ.cut_le _) (hd.ge.trans d.2.2)
  obtain ⟨c₀, hc₀⟩ := σ.O.complete (Finset.univ, σ.cut (k + 1)) (Plan.mem_gradedPlan.mpr
    ⟨σ.O.scheme.isPlan.domain_mem, by omega, by
      simp_all⟩)
  obtain ⟨c, hc, hmax⟩ := AmbientGradeCharts.exists_maximizer hp ⟨⟨c₀, by
    simp_all [GradedLe.refl]⟩, hc₀⟩
  have hg : σ.O.scheme.grade c.1 = k + 1 := by simp_all
  have hpc := hpd.trans_le (hmax d (hd.trans hcut.symm))
  obtain ⟨u, hu, hread, hcap, hbound⟩ := P.owner_capped hk hnext c hc hg hp hq hγ
    (bot_lt_iff_ne_bot.mpr hz) hpc hag
  obtain ⟨r, hr, hrr, hrc⟩ := hP.restore hk hnext hp hu
    (by simpa [hg] using (hp.orderly c).symm)
    (fun d => by rw [hread, min_assoc, min_self]) hbound fun d hd => hmax d (hd.trans hcut.symm)
  exact ⟨r, hr, hrr, fun e => (cap_below (hrc e) hpc.le).trans (hcap e)⟩

end Layer

theorem build_lifts : ∀ (t ht), (build F hA hB hC t ht).Lifts σ
  | 0, _ => first_lifts
  | t + 1, ht => (build_lifts t _).successor _ ht

end
end VaughtConjecture.Knight.Padded
