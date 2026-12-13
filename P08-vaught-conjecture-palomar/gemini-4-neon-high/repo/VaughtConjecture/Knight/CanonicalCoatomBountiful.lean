/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CanonicalFieldLayer
public import VaughtConjecture.Knight.RetunedCutDecoding
public import VaughtConjecture.Knight.GradeSplice
public import VaughtConjecture.Knight.SourceBlockLocalityTransport
public import VaughtConjecture.Knight.WitnessSplice
public import VaughtConjecture.Knight.EffectiveGradeLifting

@[expose] public section

namespace VaughtConjecture.Knight
open Transform Value ExtOrd SourcePrefixRows SharpWitnessComposition PairedSlotEncoding PairedSlotComparison
open CoatomBoundaryExtension GradeTailRestoration AmalgamationPlan CanonicalPairedInverse
noncomputable section

namespace CanonicalMixedGradeLayers

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable (sem : Semantics D) (j : ℕ) (hj : 0 < j) (hjA : j ≤ A.card) (hproper : ∀ d : Cell D, D.scope d ≠ A)

abbrev lowerScheme := CanonicalGradeCutSections.scheme sem j hj hjA
abbrev lowerSem := CanonicalGradeCutSections.rows sem j hj hjA hproper
abbrev lowerOld := CanonicalGradeCutSections.old sem j hj hjA

variable (k : ℕ) (hg : ∀ d : Cell D, D.grade d ≤ k) (hk : 0 < k) (hkA : k ≤ A.card) (hjk : j < k)

abbrev upperGrid := sourceGrid k (Fintype.card (Cell D))
abbrev upperCeiling := CanonicalFieldLayer.ceiling k (Cell D)
abbrev lowerSection (q : CanonicalFieldLayer.Profile sem k (Cell D) id) : Cell (lowerScheme sem j hj hjA) → ExtOrd :=
  CanonicalGradeCutSections.sectionOf sem j hj hjA hproper q.property.1 q.property.2.2 (upperGrid (D := D) k) (upperCeiling (D := D) k)

local notation "LS" => lowerScheme sem j hj hjA
local notation "LR" => lowerSem sem j hj hjA hproper
local notation "LO" => lowerOld sem j hj hjA
local notation "Prof" => CanonicalFieldLayer.Profile sem k (Cell D) id

include hg hjk in
theorem lower_grade (d : Cell LS) : (LS).grade d ≤ k := by
  rw [CellScheme.grade, SourceLayerCarrier.cell_eq]
  cases SourceLayerCarrier.toOcc D (CanonicalGradeCutSections.Profiles sem j) j hj hjA d with
  | inl c => exact hg c
  | inr _ => exact hjk.le

include hproper hjk in
theorem lower_separated (d : Cell LS) : ¬ GradedLe (A, k) ((LS).cell d) := by
  rw [SourceLayerCarrier.cell_eq]
  cases SourceLayerCarrier.toOcc D (CanonicalGradeCutSections.Profiles sem j) j hj hjA d with
  | inl c => exact fun hc => hproper c (Finset.Subset.antisymm (D.isPlan.subset_of_mem (D.scope_mem_plan c)) hc.1)
  | inr _ => exact fun hc => (not_le_of_gt hjk) hc.2

private theorem grid_lower_vis (hjk : j < k) {h : ExtOrd} (hh : h ∈ upperGrid (D := D) k) : SelfVis j h :=
  selfVis_mono (sourceGrid_visible hh) hjk.le

abbrev scheme := SourceLayerCarrier.scheme LS Prof k hk hkA
abbrev oldCell (d : Cell LS) : Cell (scheme sem j hj hjA k hk hkA) := SourceLayerCarrier.toCell LS Prof k hk hkA (.inl d)
abbrev controller (q : Prof) := SourceLayerCarrier.controller LS Prof k hk hkA q

local notation "Sc" => scheme sem j hj hjA k hk hkA
local notation "OC" => oldCell sem j hj hjA k hk hkA
local notation "Ctrl" => controller sem j hj hjA k hk hkA

def member (c : SourcePrefixLayer.Controller Sc k) : Prof :=
  (SeparatedSourceLayerCarrier.controllerEquiv LS Prof k hk hkA (lower_separated sem j hj hjA hproper k hjk)).symm c

theorem member_controller (q : Prof) : member sem j hj hjA hproper k hk hkA hjk (Ctrl q) = q :=
  (SeparatedSourceLayerCarrier.controllerEquiv LS Prof k hk hkA (lower_separated sem j hj hjA hproper k hjk)).symm_apply_apply q

abbrev ownerEquiv (c : Cell LS) :=
  SeparatedSourceLayerCarrier.ownerEquiv LS Prof k hk hkA (lower_separated sem j hj hjA hproper k hjk) c

def lower (q : Prof) (d : Cell Sc) : ExtOrd :=
  match SourceLayerCarrier.toOcc LS Prof k hk hkA d with | .inl x => lowerSection sem j hj hjA hproper k q x | .inr _ => ⊥

theorem lower_old (q : Prof) (d : Cell LS) : lower sem j hj hjA hproper k hk hkA q (OC d) = lowerSection sem j hj hjA hproper k q d := by
  simp only [lower, oldCell, SourceLayerCarrier.toOcc_toCell]

include hg hjk in
theorem max_grade (d : Cell Sc) : (Sc).grade d ≤ k := by
  rw [CellScheme.grade, SourceLayerCarrier.cell_eq]
  cases SourceLayerCarrier.toOcc LS Prof k hk hkA d with
  | inl x => exact lower_grade sem j hj hjA k hg hjk x
  | inr _ => exact le_rfl

def data : SourcePrefixLayer.Data Sc k (Cell D) where
  base := SeparatedSourceLayerCarrier.base LS Prof k hk hkA (lower_separated sem j hj hjA hproper k hjk) LR
  separated := SourcePrefixLayer.separated_of_max_grade (max_grade sem j hj hjA k hg hk hkA hjk)
  grid := upperGrid (D := D) k
  bot_mem := sourceGrid_bot _ _
  ceiling := upperCeiling (D := D) k
  ceiling_mem := sourceGrid_endpoint le_rfl
  grid_bound _ hh := CanonicalFieldLayer.grid_bound k (Cell D) hh
  grid_visible _ hh := sourceGrid_visible hh
  boundary c := (member sem j hj hjA hproper k hk hkA hjk c).val
  lower c := lower sem j hj hjA hproper k hk hkA (member sem j hj hjA hproper k hk hkA hjk c)
  lower_bound c d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence LS Prof k hk hkA d hd
    rw [lower_old]
    exact CanonicalGradeCutSections.section_bound sem j hj hjA hproper _ _
      (grid_lower_vis j k hjk (sourceGrid_endpoint le_rfl)) (CanonicalFieldLayer.profile_bound sem k (Cell D) id _) x
  lower_lawful c d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence LS Prof k hk hkA d hd
    refine (SeparatedSourceLayerCarrier.base_respects_iff LS Prof k hk hkA (lower_separated sem j hj hjA hproper k hjk) LR x _).mpr ?_
    change RespectsSemanticsBelow LR ((LS).cell x) fun d => lower sem j hj hjA hproper k hk hkA
      (member sem j hj hjA hproper k hk hkA hjk c) (OC d.1)
    have he : (fun d : (LS).below ((LS).cell x) => lower sem j hj hjA hproper k hk hkA
        (member sem j hj hjA hproper k hk hkA hjk c) (OC d.1)) =
        fun d => lowerSection sem j hj hjA hproper k (member sem j hj hjA hproper k hk hkA hjk c) d.1 :=
      funext fun d => lower_old sem j hj hjA hproper k hk hkA _ d.1
    rw [he]
    exact (CanonicalGradeCutSections.section_lawful sem j hj hjA hproper _ _
      (fun _ hh => grid_lower_vis j k hjk hh) (grid_lower_vis j k hjk (sourceGrid_endpoint le_rfl))).toBelow _
  grid_agreement p q h hh hag d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence LS Prof k hk hkA d hd
    rw [lower_old, lower_old]
    exact CanonicalGradeCutSections.section_agreement sem j hj hjA hproper _ _ _ _
      (fun _ hz => grid_lower_vis j k hjk hz) (grid_lower_vis j k hjk (sourceGrid_endpoint le_rfl))
      hh (CanonicalFieldLayer.grid_bound k (Cell D) hh) hag x

abbrev rows := (data sem j hj hjA hproper k hg hk hkA hjk).rows
abbrev source (q : Prof) := (data sem j hj hjA hproper k hg hk hkA hjk).profile (Ctrl q)

theorem source_lower (q : Prof) (d : Cell LS) :
    source sem j hj hjA hproper k hg hk hkA hjk q (OC d) = lowerSection sem j hj hjA hproper k q d := by
  rw [source, SourcePrefixLayer.Data.profile_old _ _ (SeparatedSourceLayerCarrier.old_not_full LS Prof k hk hkA
    (lower_separated sem j hj hjA hproper k hjk) d)]
  change lower sem j hj hjA hproper k hk hkA (member sem j hj hjA hproper k hk hkA hjk (Ctrl q)) _ = _
  rw [member_controller, lower_old]

theorem source_boundary (q : Prof) (d : Cell D) : source sem j hj hjA hproper k hg hk hkA hjk q (OC (LO d)) = q.val d :=
  (source_lower sem j hj hjA hproper k hg hk hkA hjk q (LO d)).trans (CanonicalGradeCutSections.section_old sem j hj hjA hproper _ _ d)

theorem inherited_row (c : Cell LS) (d : (LS).below ((LS).cell c)) :
    (rows sem j hj hjA hproper k hg hk hkA hjk).E (OC c) (ownerEquiv sem j hj hjA hproper k hk hkA hjk c d) = (LR).E c d := by
  rw [SourcePrefixLayer.Data.row_old _ (SeparatedSourceLayerCarrier.old_not_full LS Prof k hk hkA
    (lower_separated sem j hj hjA hproper k hjk) c)]
  exact SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ c d

theorem inherited_order : StrictMono (oldCell sem j hj hjA k hk hkA) := SourceLayerCarrier.old_order _ _ _ _ _

theorem original_row (c : Cell D) (d : D.below (D.cell c)) :
    (rows sem j hj hjA hproper k hg hk hkA hjk).E (OC (LO c))
      (ownerEquiv sem j hj hjA hproper k hk hkA hjk (LO c)
        (GradeCutLayerCarrier.ownerEquiv D (CanonicalGradeCutSections.Profiles sem j) j hj hjA hproper c d)) = sem.E c d :=
  (inherited_row sem j hj hjA hproper k hg hk hkA hjk _ _).trans (CanonicalGradeCutSections.old_row sem j hj hjA hproper c d)

theorem consistent (hs : sem.IsConsistent) : (rows sem j hj hjA hproper k hg hk hkA hjk).IsConsistent := by
  refine SourcePrefixLayer.Data.consistent _ fun c hc => ?_
  obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence LS Prof k hk hkA c hc
  refine (SeparatedSourceLayerCarrier.base_respects_iff LS Prof k hk hkA (lower_separated sem j hj hjA hproper k hjk) LR x _).mpr ?_
  have he : (data sem j hj hjA hproper k hg hk hkA hjk).base.E (OC x) ∘ ownerEquiv sem j hj hjA hproper k hk hkA hjk x = (LR).E x :=
    funext fun d => SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ x d
  exact he.symm ▸ CanonicalGradeCutSections.consistent sem j hj hjA hproper hs x

theorem source_agreement (p q : Prof) {h : ExtOrd} (hh : h ∈ upperGrid (D := D) k) (hag : Agree p.val q.val h) :
    Agree (source sem j hj hjA hproper k hg hk hkA hjk p) (source sem j hj hjA hproper k hg hk hkA hjk q) h := fun d =>
  (data sem j hj hjA hproper k hg hk hkA hjk).profile_prefix hh
    (by change Agree (member sem j hj hjA hproper k hk hkA hjk (Ctrl p)).val (member sem j hj hjA hproper k hk hkA hjk (Ctrl q)).val h
        simpa only [member_controller] using hag)
    ⟨d, (Sc).isPlan.subset_of_mem ((Sc).scope_mem_plan d), max_grade sem j hj hjA k hg hk hkA hjk d⟩

theorem source_supported (q : Prof) (d : Cell Sc) :
    OrbitPrefixSupport.Supported k (upperGrid (D := D) k : Set ExtOrd) q.val (source sem j hj hjA hproper k hg hk hkA hjk q d) := by
  by_cases hd : (Sc).cell d = (A, k)
  · refine Or.inr (Or.inl ?_)
    change (data sem j hj hjA hproper k hg hk hkA hjk).profile (Ctrl q) d ∈ upperGrid (D := D) k
    rw [(data sem j hj hjA hproper k hg hk hkA hjk).profile_new (Ctrl q) ⟨d, hd⟩]; exact cut_mem (sourceGrid_bot _ _) _ _
  · obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence LS Prof k hk hkA d hd
    rw [source_lower]
    exact CanonicalGradeCutSections.section_supported sem j hj hjA hproper _ _ hjk.le (sourceGrid_endpoint le_rfl) x

theorem source_short (q : Prof) (d : Cell Sc) : Short k (source sem j hj hjA hproper k hg hk hkA hjk q d) :=
  CanonicalFieldLayer.supported_short (fun _ hh => CanonicalFieldLayer.grid_short k (Cell D) hh)
    (CanonicalFieldLayer.profile_short sem k (Cell D) id q) (source_supported sem j hj hjA hproper k hg hk hkA hjk q d)

theorem full_source_short (c : Cell Sc) (hc : (Sc).scope c = A) (d : (Sc).below ((Sc).cell c)) :
    Short ((Sc).grade c) ((rows sem j hj hjA hproper k hg hk hkA hjk).E c d) := by
  refine (data sem j hj hjA hproper k hg hk hkA hjk).full_source_short (fun _ hh => CanonicalFieldLayer.grid_short k (Cell D) hh)
    (fun q x hx => ?_) (fun x hs hx e => ?_) c hc d
  · obtain ⟨y, rfl⟩ := SourceLayerCarrier.old_occurrence LS Prof k hk hkA x hx
    change Short k (lower sem j hj hjA hproper k hk hkA _ (OC y)); rw [lower_old]
    exact CanonicalFieldLayer.supported_short (fun _ hh => CanonicalFieldLayer.grid_short k (Cell D) hh)
      (CanonicalFieldLayer.profile_short sem k (Cell D) id _)
      (CanonicalGradeCutSections.section_supported sem j hj hjA hproper _ _ hjk.le (sourceGrid_endpoint le_rfl) y)
  · obtain ⟨y, rfl⟩ := SourceLayerCarrier.old_occurrence LS Prof k hk hkA x hx
    obtain ⟨z, rfl⟩ := (ownerEquiv sem j hj hjA hproper k hk hkA hjk y).surjective e
    have he : (data sem j hj hjA hproper k hg hk hkA hjk).base.E (OC y) (ownerEquiv sem j hj hjA hproper k hk hkA hjk y z) = (LR).E y z :=
      SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ y z
    rw [he]
    have hi := SourceLayerCarrier.cell_toCell LS Prof k hk hkA (.inl y)
    have hsy : (LS).scope y = A := (congrArg Prod.fst hi).symm.trans hs
    have hjc : (LS).grade y ≤ j := by
      have hs' := hsy; rw [CellScheme.scope, SourceLayerCarrier.cell_eq] at hs'
      rw [CellScheme.grade, SourceLayerCarrier.cell_eq]
      cases hto : SourceLayerCarrier.toOcc D (CanonicalGradeCutSections.Profiles sem j) j hj hjA y with
      | inl a => rw [hto] at hs'; exact (hproper a hs').elim
      | inr _ => exact le_rfl
    obtain ⟨a, rfl⟩ := GradeCutLayerCarrier.exhaustive D (CanonicalGradeCutSections.Profiles sem j) j hj hjA y hjc
    obtain ⟨w, rfl⟩ := (GradeCutLayerCarrier.belowEquiv D (CanonicalGradeCutSections.Profiles sem j) j hj hjA _ hjc).surjective z
    have hlr := CanonicalGradeCutSections.lower_row sem j hj hjA hproper a ⟨w.1, by simpa only [GradeCutLayerCarrier.embed_cell] using w.2⟩
    have hv := CanonicalFieldLayer.full_source_short (CanonicalGradeCutSections.boundaryRows sem j) j (Cell D)
      (GradeCutBoundary.toCell D j) hj hjA (GradeCutBoundary.proper D j hproper) (GradeCutBoundary.grade_bound D j) a
      (by simpa only [CellScheme.scope, GradeCutLayerCarrier.embed_cell] using hsy)
      ⟨w.1, by simpa only [GradeCutLayerCarrier.embed_cell] using w.2⟩
    rw [← hlr] at hv
    change Short ((Sc).grade (OC _)) _
    rw [show (Sc).grade (OC _) = (LS).grade _ from congrArg Prod.snd hi]
    exact (congrArg (fun i => Short i _) (congrArg Prod.snd (GradeCutLayerCarrier.embed_cell D _ j hj hjA a))).mpr hv

abbrev normalized {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤) : Prof :=
  CanonicalFieldLayer.encode sem k (Cell D) id hg hp ht

variable {G : Finset ExtOrd} {C : ExtOrd}

def sectionOf {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤) (G : Finset ExtOrd) (C : ExtOrd) (d : Cell Sc) : ExtOrd :=
  PairedSlotDecoder.decode k (values p) G C (source sem j hj hjA hproper k hg hk hkA hjk (normalized sem k hg hp ht) d)

theorem section_boundary {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤)
    (hG : ∀ z ∈ G, SelfVis k z) (hC : SelfVis k C) (d : Cell D) :
    sectionOf sem j hj hjA hproper k hg hk hkA hjk hp ht G C (OC (LO d)) = p d := by
  rw [sectionOf, source_boundary]; exact PairedSlotDecoder.decode_normalize hG hC ht d

theorem section_lawful {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤)
    (hG : ∀ z ∈ G, SelfVis k z) (hC : SelfVis k C) :
    RespectsSemantics (rows sem j hj hjA hproper k hg hk hkA hjk) (sectionOf sem j hj hjA hproper k hg hk hkA hjk hp ht G C) := by
  refine (data sem j hj hjA hproper k hg hk hkA hjk).decoded_respects_all (max_grade sem j hj hjA k hg hk hkA hjk)
    (Ctrl (normalized sem k hg hp ht)) le_rfl (PairedSlotDecoder.decode_witness hG hC) (fun c hc => ?_)
    (full_source_short sem j hj hjA hproper k hg hk hkA hjk)
  obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence LS Prof k hk hkA c fun he => hc (congrArg Prod.fst he)
  refine (SeparatedSourceLayerCarrier.base_respects_iff LS Prof k hk hkA (lower_separated sem j hj hjA hproper k hjk) LR x _).mpr ?_
  change RespectsSemanticsBelow LR _ fun d => PairedSlotDecoder.decode k (values p) G C (lower sem j hj hjA hproper k hk hkA
    (member sem j hj hjA hproper k hk hkA hjk (Ctrl (normalized sem k hg hp ht))) (OC d.1))
  simp only [member_controller, lower_old]
  have hx' : (LS).cell x ≠ (A, j) := fun he => hc (by simpa only [CellScheme.scope, oldCell, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index] using congrArg Prod.fst he)
  obtain ⟨y, rfl⟩ := SourceLayerCarrier.old_occurrence D (CanonicalGradeCutSections.Profiles sem j) j hj hjA x hx'
  refine (GradeCutLayerRows.old_respects_iff D (CanonicalGradeCutSections.Profiles sem j) j hj hjA hproper sem _ y _).mpr ?_
  change RespectsSemanticsBelow sem (D.cell y) fun d =>
    PairedSlotDecoder.decode k (values p) G C (lowerSection sem j hj hjA hproper k (normalized sem k hg hp ht) (LO d.1))
  have he : (fun d : D.below (D.cell y) => PairedSlotDecoder.decode k (values p) G C (lowerSection sem j hj hjA hproper k (normalized sem k hg hp ht) (LO d.1))) =
      fun d => p d.1 := funext fun d => by
    unfold lowerSection; rw [CanonicalGradeCutSections.section_old]
    exact PairedSlotDecoder.decode_normalize hG hC ht d.1
  exact he.symm ▸ hp.toBelow (D.cell y)

theorem section_bound {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤)
    (hC : SelfVis k C) (hb : ∀ d, p d ≤ C) (d : Cell Sc) :
    sectionOf sem j hj hjA hproper k hg hk hkA hjk hp ht G C d ≤ C :=
  PairedSlotDecoder.decode_le hC (fun _ ha => let ⟨x, hx⟩ := mem_values.mp ha; hx ▸ hb x) _

theorem section_supported {K : ℕ} (hkK : k ≤ K) (hCG : C ∈ G) {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤) (d : Cell Sc) :
    OrbitPrefixSupport.Supported K (G : Set ExtOrd) p (sectionOf sem j hj hjA hproper k hg hk hkA hjk hp ht G C d) :=
  PairedSlotDecoder.decode_supported hkK hCG _

theorem section_agreement {p q : Cell D → ExtOrd} (hp : RespectsSemantics sem p) (hq : RespectsSemantics sem q)
    (htp : ∀ d, p d ≠ ⊤) (htq : ∀ d, q d ≠ ⊤) {h : ExtOrd} (hG : ∀ z ∈ G, SelfVis k z) (hC : SelfVis k C)
    (hh : h ∈ G) (hhC : h ≤ C) (hag : Agree p q h) :
    Agree (sectionOf sem j hj hjA hproper k hg hk hkA hjk hp htp G C) (sectionOf sem j hj hjA hproper k hg hk hkA hjk hq htq G C) h := by
  obtain ⟨heG, _, heAgree, hpReach, hqReach, hcompare⟩ := largestCommonCut_spec hG hC hC hh hhC hhC htp htq hag
  exact (source_agreement sem j hj hjA hproper k hg hk hkA hjk (normalized sem k hg hp htp) (normalized sem k hg hq htq) heG heAgree).decode
    (PairedSlotDecoder.decode_witness hG hC).mono (PairedSlotDecoder.decode_witness hG hC).mono hpReach hqReach fun _ _ => hcompare _

end CanonicalMixedGradeLayers

private theorem grid_fix_of_lt {j B N : ℕ} {κ : ExtOrd → ExtOrd} (hw : Witness (gTop j) κ)
    (hfix : ∀ b < B, κ (grid j b) = grid j b) {z : ExtOrd} (hz : z ∈ sourceGrid j N) (hzB : z < grid j B) : κ z = z := by
  classical
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hw.bot
  · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
    exact hfix n (by by_contra hn; exact (not_le_of_gt hzB) (ofOrd_le_of_ofOrd_le (Nat.le_of_not_gt hn)))
where
  ofOrd_le_of_ofOrd_le {a b : ℕ} (h : a ≤ b) : grid j a ≤ grid j b := ofOrd_le_ofOrd.mpr (add_le_add (by gcongr) le_rfl)

namespace CanonicalGradeOneLift
open CanonicalFieldLayer

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable (sem : Semantics D) (X : Type*) [Fintype X] (occ : Cell D → X)
variable (hA : 1 ≤ A.card) (hproper : ∀ d : Cell D, D.scope d ≠ A) (hg : ∀ d : Cell D, D.grade d ≤ 1) (hinj : Function.Injective occ)

abbrev Tgt := (scheme sem 1 X occ (by decide) hA).below (A, 1)
abbrev oldT (d : Cell D) : Tgt sem X occ hA :=
  ⟨old sem 1 X occ (by decide) hA d, (scheme sem 1 X occ (by decide) hA).isPlan.subset_of_mem ((scheme sem 1 X occ (by decide) hA).scope_mem_plan _),
   max_grade sem 1 X occ (by decide) hA hg _⟩

include hinj in
private theorem field_prefix_section (a : Profile sem 1 X occ) {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤)
    {B : ℕ} (hB : B ≤ 2 * Fintype.card X + 1) (hag : ∀ d, min (a.val (occ d)) (grid 1 B) = min (p d) (grid 1 B)) :
    ∃ r : Tgt sem X occ hA → ExtOrd, RespectsSemanticsBelow (rows sem 1 X occ (by decide) hA hproper hg) (A, 1) r ∧
      (∀ d, r (oldT sem X occ hA hg d) = p d) ∧
      ∀ d, min (r d) (grid 1 B) = min (source sem 1 X occ (by decide) hA hproper hg a d.1) (grid 1 B) := by
  classical
  let v := Function.extend occ p a.val
  have hv (d) : v (occ d) = p d := hinj.extend_apply p a.val d
  have hvp : RespectsSemantics sem (v ∘ occ) := by simpa only [Function.comp_def, hv] using hp
  have hvt (x) : v x ≠ ⊤ := by
    by_cases hx : ∃ d, occ d = x
    · obtain ⟨d, rfl⟩ := hx; rw [hv]; exact ht d
    · rw [show v x = a.val x from Function.extend_apply' p a.val x hx]; exact a.property.2.2 x
  have hva (x) : min (a.val x) (grid 1 B) = min (v x) (grid 1 B) := by
    by_cases hx : ∃ d, occ d = x
    · obtain ⟨d, rfl⟩ := hx; rw [hv]; exact hag d
    · rw [show v x = a.val x from Function.extend_apply' p a.val x hx]
  let F := data sem 1 X occ (by decide) hA hproper hg
  let b := encode sem 1 X occ hg hvp hvt
  have hb := CanonicalPairedProfiles.normalize_cap X 1 a.property.2 hva
  have hs := source_prefix sem 1 X occ (by decide) hA hproper hg b a (sourceGrid_endpoint hB) hb
  obtain ⟨κ, hw, hread, hfix, hreach, _⟩ := exists_supported_inverse a.property.2 hvt hva
  have hcaps : ∀ d, min (κ (source sem 1 X occ (by decide) hA hproper hg b d)) (grid 1 B) =
      min (source sem 1 X occ (by decide) hA hproper hg a d) (grid 1 B) :=
    hs.decode hw.mono monotone_id hreach le_rfl fun d hd => by
      have he := eq_of_cap_eq_lt (hs d) hd
      have hda : source sem 1 X occ (by decide) hA hproper hg a d < grid 1 B := he ▸ hd
      rw [he]; refine congrArg (fun z => min z (grid 1 B)) ?_
      by_cases hce : (scheme sem 1 X occ (by decide) hA).cell d = (A, 1)
      · exact grid_fix_of_lt hw hfix (by
          change F.profile (controller sem 1 X occ (by decide) hA a) d ∈ F.grid
          rw [show d = (⟨d, hce⟩ : SourcePrefixLayer.Controller _ 1).1 from rfl, F.profile_new]; exact cut_mem F.bot_mem _ _) hda
      · obtain ⟨e, rfl⟩ := SourceLayerCarrier.old_occurrence D (Profile sem 1 X occ) 1 (by decide) hA d hce
        rw [source_old] at hda ⊢
        exact (congrArg κ (eq_of_cap_eq_lt (hb (occ e)).symm hda)).trans ((hread (occ e)).trans (eq_of_cap_eq_lt (hva (occ e)) hda).symm)
  exact ⟨fun d => κ (source sem 1 X occ (by decide) hA hproper hg b d.1),
    map_respects_of_positive_cap_agreement (F.profile_respects (controller sem 1 X occ (by decide) hA b))
      (F.profile_respects (controller sem 1 X occ (by decide) hA a)) (fun d => d.2.2) (boundedMap_of_witness hw) (ofOrd_ne_bot _) (fun d => hcaps d.1),
    fun d => by dsimp only; rw [source_old]; exact (hread (occ d)).trans (hv d), fun d => hcaps d.1⟩

include hinj in
theorem exists_positive_lift {C : Finset ι} (hfull : ∃ c : D.below (C, 1), D.cell c.1 = (C, 1))
    {p : D.below (C, 1) → ExtOrd} (hp : RespectsSemanticsBelow sem (C, 1) p)
    {q : (scheme sem 1 X occ (by decide) hA).below (A, 1) → ExtOrd}
    (hq : RespectsSemanticsBelow (rows sem 1 X occ (by decide) hA hproper hg) (A, 1) q)
    {γ : ExtOrd} (hγ : SelfVis 1 γ) (hγb : γ ≠ ⊥)
    (hag : ∀ e : D.below (C, 1), min (p e) γ = min (q (oldT sem X occ hA hg e.1)) γ)
    {U V O : Finset ι × ℕ} (hcover : ∀ d : Cell D, GradedLe (D.cell d) U ∨ GradedLe (D.cell d) V)
    (hCU : GradedLe (C, 1) U) (hOU : GradedLe O U) (hOV : GradedLe O V)
    (hinter : ∀ d : Cell D, GradedLe (D.cell d) U → GradedLe (D.cell d) V → GradedLe (D.cell d) O)
    (hleft : CappedLift sem hCU) (hright : CappedLift sem hOV) (hU : U.2 ≤ 1) (hV : V.2 ≤ 1) :
    ∃ r : (scheme sem 1 X occ (by decide) hA).below (A, 1) → ExtOrd,
      RespectsSemanticsBelow (rows sem 1 X occ (by decide) hA hproper hg) (A, 1) r ∧
      (∀ e : D.below (C, 1), r (oldT sem X occ hA hg e.1) = p e) ∧ ∀ d, min (r d) γ = min (q d) γ := by
  obtain ⟨c, hci, hmax⟩ := AmbientGradeCharts.exists_maximizer hp hfull
  have hdom (e : D.below (C, 1)) : p e ≤ p c := hmax e (Nat.le_antisymm (hg e.1) (D.grade_pos e.1))
  by_cases hactive : γ < p c
  · have hc : D.grade c.1 = 1 := congrArg Prod.snd hci
    have hcle : GradedLe (D.cell c.1) (C, 1) := by rw [hci]; exact GradedLe.refl _
    let F := data sem 1 X occ (by decide) hA hproper hg
    obtain ⟨c₀, τ, _, hτ, htb, _, htr⟩ := F.exists_active_source
      (controller sem 1 X occ (by decide) hA (encode sem 1 X occ hg (p := fun _ => ⊥) (RespectsSemantics.bot sem) fun _ => bot_ne_top))
      hq (oldT sem X occ hA hg c.1) (by simpa only [oldT, old, CellScheme.grade, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index] using hc)
      hγ ((AmbientGradeCharts.cap_reaches_iff (hag c)).mp hactive.le)
    let a := member sem 1 X occ (by decide) hA hproper c₀
    have ha : controller sem 1 X occ (by decide) hA a = c₀ :=
      (SeparatedSourceLayerCarrier.controllerEquiv D (Profile sem 1 X occ) 1 (by decide) hA
        (SeparatedSourceLayerCarrier.separated_of_proper D 1 hproper)).apply_symm_apply c₀
    obtain ⟨r, hr, hread, hcap⟩ := RetunedCutDecoding.exists_owner_capped_of_completion c.1 hc hg occ
      (oldT sem X occ hA hg) a.property.2 a.property.1 (F.profile_respects (controller sem 1 X occ (by decide) hA a))
      (fun d => by
        by_cases hce : (scheme sem 1 X occ (by decide) hA).cell d.1 = (A, 1)
        · exact grid_short 1 X (by
            change F.profile (controller sem 1 X occ (by decide) hA a) d.1 ∈ F.grid
            rw [show d.1 = (⟨d.1, hce⟩ : SourcePrefixLayer.Controller _ 1).1 from rfl, F.profile_new]; exact cut_mem F.bot_mem _ _)
        · obtain ⟨e, he⟩ := SourceLayerCarrier.old_occurrence D (Profile sem 1 X occ) 1 (by decide) hA d.1 hce
          change Short 1 (source sem 1 X occ (by decide) hA hproper hg a d.1)
          rw [he, source_old]; exact profile_short sem 1 X occ a (occ e))
      (fun d => source_old sem 1 X occ (by decide) hA hproper hg a d) hτ htb (hp.mono hcle) hq hγ hγb
      (fun x => by change τ (F.profile (controller sem 1 X occ (by decide) hA a) x.1) = _; rw [ha]; exact htr x)
      (fun e => hag ⟨e.1, e.2.trans hcle⟩) hactive hcover (hcle.trans hCU) hOU hOV hinter (by simpa only [hci] using hleft) hright hU hV
      (fun v hv hvt B hB hvag => field_prefix_section sem X occ hA hproper hg hinj a hv hvt hB hvag)
    exact ⟨r, hr, fun e => (hread ⟨e.1, by rw [hci]; exact e.2⟩).trans (min_eq_left (hdom e)), hcap⟩
  · exact ⟨fun d => min (q d) γ, hq.cap hγ, fun e => (hag e).symm.trans (min_eq_left ((hdom e).trans (not_lt.mp hactive))),
      fun d => by rw [min_assoc, min_self]⟩

end CanonicalGradeOneLift

namespace CanonicalLowerLift

theorem cut_lift {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A} {sem : Semantics D}
    {I U : Finset ι × ℕ} {j : ℕ} (h : GradedLe I U) (hU : U.2 ≤ j) (hlift : CappedLift sem h) :
    CappedLift (GradeCutBoundary.rows D j sem) h := by
  intro p q γ hp hq hγ hag
  let eI := GradeCutBoundary.belowEquiv D j I (h.2.trans hU)
  let eU := GradeCutBoundary.belowEquiv D j U hU
  have hm (d : (GradeCutBoundary.scheme D j).below I) : eU (CellScheme.below.mono h d) = CellScheme.below.mono h (eI d) := rfl
  have hms (d : D.below I) : eU.symm (CellScheme.below.mono h d) = CellScheme.below.mono h (eI.symm d) :=
    eU.injective (by rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply])
  obtain ⟨r, hr, hcap, hread⟩ := hlift (p ∘ eI.symm) (q ∘ eU.symm) γ
    ((GradeCutBoundary.respects_iff D j sem I (h.2.trans hU) p).mp hp)
    ((GradeCutBoundary.respects_iff D j sem U hU q).mp hq) hγ
    (fun d => by simpa only [Function.comp_apply, hms] using hag (eI.symm d))
  exact ⟨r ∘ eU, GradeCutBoundary.pullback_respects D j sem hU hr,
    fun d => by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hcap (eU d),
    fun d => by simpa only [Function.comp_apply, hm, Equiv.symm_apply_apply] using hread (eI d)⟩

end CanonicalLowerLift

namespace CanonicalSections
open CanonicalMixedGradeLayers

theorem exists_whole {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
    (sem : Semantics D) (j : ℕ) (hj : 0 < j) (hjA : j ≤ A.card) (hproper : ∀ d : Cell D, D.scope d ≠ A)
    (k : ℕ) (hg : ∀ d : Cell D, D.grade d ≤ k) (hk : 0 < k) (hkA : k ≤ A.card) (hjk : j < k)
    {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) :
    ∃ r : (scheme sem j hj hjA k hk hkA).below (A, k) → ExtOrd,
      RespectsSemanticsBelow (rows sem j hj hjA hproper k hg hk hkA hjk) (A, k) r ∧
      ∀ d, r ⟨oldCell sem j hj hjA k hk hkA (lowerOld sem j hj hjA d),
        (scheme sem j hj hjA k hk hkA).isPlan.subset_of_mem ((scheme sem j hj hjA k hk hkA).scope_mem_plan _),
        max_grade sem j hj hjA k hg hk hkA hjk _⟩ = p d := by
  classical
  let all (d : Cell D) : D.below (A, k) := ⟨d, D.isPlan.subset_of_mem (D.scope_mem_plan d), hg d⟩
  obtain ⟨S, u, hu, _, hcode, hdecode⟩ := (hp.toBelow (A, k)).exists_coded_representative (fun d => hg d.1) le_rfl
  let v : Cell D → ExtOrd := fun d => u (all d)
  have hv : RespectsSemantics sem v := hu.toRespects fun d => (all d).2
  have ht (d : Cell D) : v d ≠ ⊤ := by
    rcases mem_codedAlphabet_iff.mp (hcode (all d)) with hb | ⟨_, _, _, _, he⟩
    · exact hb.trans_ne bot_ne_top
    · exact he.trans_ne (ofOrd_ne_top _)
  let s := sectionOf sem j hj hjA hproper k hg hk hkA hjk hv ht ∅ ⊤
  exact ⟨fun d => canonicalDecoder S k (s d.1),
    ((section_lawful sem j hj hjA hproper k hg hk hkA hjk hv ht (by simp) (extVisibilityReplace_top k k)).toBelow (A, k)).decoded S (fun d => d.2.2),
    fun d => (congrArg (canonicalDecoder S k) (section_boundary sem j hj hjA hproper k hg hk hkA hjk hv ht (G := ∅) (by simp) (extVisibilityReplace_top k k) d)).trans (hdecode (all d))⟩

end CanonicalSections

namespace CanonicalCoatomBountiful
open CanonicalMixedGradeLayers

def OldLifts {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A} (sem : Semantics D) : Prop :=
  ∀ I J, I ∈ Plan.gradedPlan D.plan → J ∈ Plan.gradedPlan D.plan → J.1 ≠ A → (h : GradedLe I J) → CappedLift sem h

section TwoGrade
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable (sem : Semantics D) (hA : 2 ≤ A.card) (hproper : ∀ d : Cell D, D.scope d ≠ A) (hg : ∀ d : Cell D, D.grade d ≤ 2)

local notation "S₂" => scheme sem 1 (by decide) (by omega : 1 ≤ A.card) 2 (by decide) hA
local notation "R₂" => rows sem 1 (by decide) (by omega : 1 ≤ A.card) hproper 2 hg (by decide) hA (by decide)
local notation "LS₁" => lowerScheme sem 1 (by decide) (by omega : 1 ≤ A.card)

private def old2 (d : Cell D) : (S₂).below (A, 2) :=
  ⟨oldCell sem 1 (by decide) (by omega) 2 (by decide) hA (lowerOld sem 1 (by decide) (by omega) d),
   (S₂).isPlan.subset_of_mem ((S₂).scope_mem_plan _), max_grade sem 1 (by decide) (by omega) 2 hg (by decide) hA (by decide) _⟩

private theorem old2_grade (d : Cell D) : (S₂).grade (old2 sem hA hg d).1 = D.grade d := by
  change (SourceLayerCarrier.scheme _ _ _ _ _).grade (SourceLayerCarrier.toCell _ _ _ _ _ (.inl (SourceLayerCarrier.toCell _ _ _ _ _ (.inl d)))) = _
  simp only [CellScheme.grade, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index]

private def oldLow (d : Cell D) (hd : D.grade d ≤ 1) : (S₂).below (A, 1) :=
  ⟨oldCell sem 1 (by decide) (by omega) 2 (by decide) hA (lowerOld sem 1 (by decide) (by omega) d), by
    change GradedLe ((S₂).cell _) (A, 1)
    rw [oldCell, lowerOld, CanonicalGradeCutSections.old, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index,
      SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index]
    exact ⟨D.isPlan.subset_of_mem (D.scope_mem_plan d), hd⟩⟩

private def upperEquiv : (LS₁).below (A, 1) ≃ (S₂).below (A, 1) :=
  Equiv.ofBijective (fun d => ⟨oldCell sem 1 (by decide) (by omega) 2 (by decide) hA d.1, by
      simpa only [oldCell, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index] using d.2⟩)
    ⟨fun _ _ he => Subtype.ext ((inherited_order sem 1 (by decide) (by omega) 2 (by decide) hA).injective (congrArg Subtype.val he)),
     fun d => by
      have hd : (S₂).cell d.1 ≠ (A, 2) := fun he => by have h1 : ((S₂).cell d.1).2 ≤ 1 := d.2.2; rw [he] at h1; omega
      obtain ⟨e, he⟩ := SourceLayerCarrier.old_occurrence LS₁ (CanonicalFieldLayer.Profile sem 2 (Cell D) id) 2 (by decide) hA d.1 hd
      exact ⟨⟨e, by have hm := d.2; rw [he, SourceLayerCarrier.cell_toCell] at hm; exact hm⟩, Subtype.ext he.symm⟩⟩

private def lowerEquiv : (CanonicalGradeCutSections.lower sem 1 (by decide) (by omega : 1 ≤ A.card)).below (A, 1) ≃ (S₂).below (A, 1) :=
  (GradeCutLayerCarrier.belowEquiv D (CanonicalGradeCutSections.Profiles sem 1) 1 (by decide) (by omega) (A, 1) le_rfl).trans
    (upperEquiv sem hA)

private theorem lower_respects_iff (p : (CanonicalGradeCutSections.lower sem 1 (by decide) (by omega : 1 ≤ A.card)).below (A, 1) → ExtOrd) :
    RespectsSemanticsBelow (CanonicalGradeCutSections.lowerRows sem 1 (by decide) (by omega) hproper) (A, 1) p ↔
      RespectsSemanticsBelow R₂ (A, 1) (p ∘ (lowerEquiv sem hA).symm) := by
  have hcell (d : (LS₁).below (A, 1)) : (S₂).cell (upperEquiv sem hA d).1 = (LS₁).cell d.1 :=
    SourceLayerCarrier.cell_toCell LS₁ (CanonicalFieldLayer.Profile sem 2 (Cell D) id) 2 (by decide) hA (.inl d.1)
  exact (GradeCutLayerRows.lower_respects_iff D (CanonicalGradeCutSections.Profiles sem 1) 1 (by decide) (by omega) hproper sem _
    (CanonicalGradeCutSections.overlap sem 1 (by decide) (by omega) hproper) (A, 1) le_rfl p).trans
    (respects_iff_of_equiv (upperEquiv sem hA) (fun d => (congrArg Prod.snd (hcell d)).symm)
      (fun d e => by change ((LS₁).cell d.1).1 ⊆ ((LS₁).cell e.1).1 ↔ _; simp only [CellScheme.scope, hcell])
      (fun b d _ => (inherited_row sem 1 (by decide) (by omega) hproper 2 hg (by decide) hA (by decide) b.1 d).symm) _)

private def properEquiv (BJ : Finset ι × ℕ) (hB : ¬ A ⊆ BJ.1) : D.below BJ ≃ (S₂).below BJ :=
  (GradeCutLayerCarrier.properEquiv D (CanonicalGradeCutSections.Profiles sem 1) 1 (by decide) (by omega) BJ hB).trans
    (GradeCutLayerCarrier.properEquiv LS₁ (CanonicalFieldLayer.Profile sem 2 (Cell D) id) 2 (by decide) hA BJ hB)

private theorem proper_respects_iff (BJ : Finset ι × ℕ) (hB : ¬ A ⊆ BJ.1) (p : D.below BJ → ExtOrd) :
    RespectsSemanticsBelow sem BJ p ↔ RespectsSemanticsBelow R₂ BJ (p ∘ (properEquiv sem hA BJ hB).symm) := by
  have hcell (d : D.below BJ) : (S₂).cell (properEquiv sem hA BJ hB d).1 = D.cell d.1 := by
    change (SourceLayerCarrier.scheme _ _ _ _ _).cell (SourceLayerCarrier.toCell _ _ _ _ _ (.inl (SourceLayerCarrier.toCell _ _ _ _ _ (.inl d.1)))) = _
    simp only [SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index]
  exact respects_iff_of_equiv (properEquiv sem hA BJ hB) (fun d => (congrArg Prod.snd (hcell d)).symm)
    (fun d e => by change (D.cell d.1).1 ⊆ (D.cell e.1).1 ↔ _; simp only [CellScheme.scope, hcell])
    (fun b d _ => (original_row sem 1 (by decide) (by omega) hproper 2 hg (by decide) hA (by decide) b.1 d).symm) p

private structure FaceSplit (C : Finset ι) (n m : ℕ) where
  U : Finset ι × ℕ
  V : Finset ι × ℕ
  O : Finset ι × ℕ
  cover : ∀ d : Cell D, D.grade d ≤ m → GradedLe (D.cell d) U ∨ GradedLe (D.cell d) V
  hCU : GradedLe (C, n) U
  hOU : GradedLe O U
  hOV : GradedLe O V
  inter : ∀ d : Cell D, GradedLe (D.cell d) U → GradedLe (D.cell d) V → GradedLe (D.cell d) O
  left : CappedLift sem hCU
  right : CappedLift sem hOV
  hU : U.2 ≤ m
  hV : V.2 ≤ m

private theorem lower_positive_lift {C : Finset ι} (hfull : ∃ c : D.below (C, 1), D.cell c.1 = (C, 1))
    {p : D.below (C, 1) → ExtOrd} (hp : RespectsSemanticsBelow sem (C, 1) p)
    {q : (S₂).below (A, 1) → ExtOrd} (hq : RespectsSemanticsBelow R₂ (A, 1) q)
    {γ : ExtOrd} (hγ : SelfVis 1 γ) (hγb : γ ≠ ⊥)
    (hag : ∀ e : D.below (C, 1), min (p e) γ = min (q (oldLow sem hA e.1 e.2.2)) γ)
    (S₁ : FaceSplit sem C 1 1) :
    ∃ r : (S₂).below (A, 1) → ExtOrd, RespectsSemanticsBelow R₂ (A, 1) r ∧
      (∀ e : D.below (C, 1), r (oldLow sem hA e.1 e.2.2) = p e) ∧ ∀ d, min (r d) γ = min (q d) γ := by
  let eC := GradeCutBoundary.belowEquiv D 1 (C, 1) le_rfl
  let eA := lowerEquiv sem hA
  have hq' : RespectsSemanticsBelow (CanonicalGradeCutSections.lowerRows sem 1 (by decide) (by omega) hproper) (A, 1) (q ∘ eA) :=
    (lower_respects_iff sem hA hproper hg _).mpr (by simpa only [eA, Function.comp_def, Equiv.apply_symm_apply] using hq)
  have hf : ∃ c : (GradeCutBoundary.scheme D 1).below (C, 1), (GradeCutBoundary.scheme D 1).cell c.1 = (C, 1) :=
    let ⟨c, hc⟩ := hfull; ⟨eC.symm c, (congrArg (fun z : D.below (C, 1) => D.cell z.1) (eC.apply_symm_apply c)).trans hc⟩
  have hmap (e : (GradeCutBoundary.scheme D 1).below (C, 1)) :
      eA (CanonicalGradeOneLift.oldT (GradeCutBoundary.rows D 1 sem) (Cell D) (GradeCutBoundary.toCell D 1) (by omega)
        (GradeCutBoundary.grade_bound D 1) e.1) = oldLow sem hA (eC e).1 (eC e).2.2 := by
    apply Subtype.ext; change oldCell _ _ _ _ _ _ _ (GradeCutLayerCarrier.embed D _ 1 (by decide) (by omega)
      (SourceLayerCarrier.toCell _ _ 1 (by decide) (by omega) (.inl e.1))) = _
    rw [GradeCutLayerCarrier.embed_toCell]; rfl
  obtain ⟨r, hr, hread, hcap⟩ := CanonicalGradeOneLift.exists_positive_lift (GradeCutBoundary.rows D 1 sem) (Cell D)
    (GradeCutBoundary.toCell D 1) (by omega) (GradeCutBoundary.proper D 1 hproper) (GradeCutBoundary.grade_bound D 1)
    (GradeCutBoundary.toCell D 1).injective hf (GradeCutBoundary.pullback_respects D 1 sem le_rfl hp) hq' hγ hγb
    (fun e => by change min (p (eC e)) γ = min (q (eA _)) γ; rw [hmap]; exact hag (eC e))
    (fun d => S₁.cover (GradeCutBoundary.toCell D 1 d) (GradeCutBoundary.grade_bound D 1 d))
    S₁.hCU S₁.hOU S₁.hOV (fun d => S₁.inter (GradeCutBoundary.toCell D 1 d))
    (CanonicalLowerLift.cut_lift S₁.hCU S₁.hU S₁.left) (CanonicalLowerLift.cut_lift S₁.hOV S₁.hV S₁.right) S₁.hU S₁.hV
  refine ⟨r ∘ eA.symm, (lower_respects_iff sem hA hproper hg r).mp hr, fun e => ?_, fun d => ?_⟩
  · have hm := hmap (eC.symm e); rw [eC.apply_symm_apply] at hm
    rw [← hm, Function.comp_apply, eA.symm_apply_apply, hread]; exact congrArg p (eC.apply_symm_apply e)
  · have he := hcap (eA.symm d); change min (r (eA.symm d)) γ = min (q (eA (eA.symm d))) γ at he
    simpa only [Function.comp_apply, eA.apply_symm_apply] using he

private theorem mixed_owner_lift (c : Cell D) (hc : D.grade c = 2)
    {p : D.below (D.cell c) → ExtOrd} (hp : RespectsSemanticsBelow sem (D.cell c) p)
    {q : (S₂).below (A, 2) → ExtOrd} (hq : RespectsSemanticsBelow R₂ (A, 2) q)
    {γ : ExtOrd} (hγ : SelfVis 2 γ) (hγb : γ ≠ ⊥)
    (hag : ∀ e : D.below (D.cell c), min (p e) γ = min (q (old2 sem hA hg e.1)) γ)
    (hpc : γ < p ⟨c, GradedLe.refl _⟩)
    {U V O : Finset ι × ℕ} (hcover : ∀ d : Cell D, GradedLe (D.cell d) U ∨ GradedLe (D.cell d) V)
    (hcU : GradedLe (D.cell c) U) (hOU : GradedLe O U) (hOV : GradedLe O V)
    (hinter : ∀ d : Cell D, GradedLe (D.cell d) U → GradedLe (D.cell d) V → GradedLe (D.cell d) O)
    (hleft : CappedLift sem hcU) (hright : CappedLift sem hOV) (hU : U.2 ≤ 2) (hV : V.2 ≤ 2) :
    ∃ r : (S₂).below (A, 2) → ExtOrd, RespectsSemanticsBelow R₂ (A, 2) r ∧
      (∀ e : D.below (D.cell c), r (old2 sem hA hg e.1) = min (p e) (p ⟨c, GradedLe.refl _⟩)) ∧
      ∀ d, min (r d) γ = min (q d) γ := by
  let F := data sem 1 (by decide) (by omega) hproper 2 hg (by decide) hA (by decide)
  obtain ⟨c₀, τ, _, hτ, htb, _, htr⟩ := F.exists_active_source
    (controller sem 1 (by decide) (by omega) 2 (by decide) hA
      (CanonicalFieldLayer.encode sem 2 (Cell D) id hg (p := fun _ => ⊥) (RespectsSemantics.bot sem) fun _ => bot_ne_top))
    hq (old2 sem hA hg c) ((old2_grade sem hA hg c).trans hc) hγ ((AmbientGradeCharts.cap_reaches_iff (hag ⟨c, GradedLe.refl _⟩)).mp hpc.le)
  let a := member sem 1 (by decide) (by omega) hproper 2 (by decide) hA (by decide) c₀
  have ha : controller sem 1 (by decide) (by omega) 2 (by decide) hA a = c₀ :=
    (SeparatedSourceLayerCarrier.controllerEquiv LS₁ (CanonicalFieldLayer.Profile sem 2 (Cell D) id) 2 (by decide) hA
      (lower_separated sem 1 (by decide) (by omega) hproper 2 (by decide))).apply_symm_apply c₀
  exact RetunedCutDecoding.exists_owner_capped_of_completion c hc hg id (old2 sem hA hg)
    a.property.2 a.property.1 (F.profile_respects (controller sem 1 (by decide) (by omega) 2 (by decide) hA a))
    (fun d => source_short sem 1 (by decide) (by omega) hproper 2 hg (by decide) hA (by decide) a d.1)
    (fun d => source_boundary sem 1 (by decide) (by omega) hproper 2 hg (by decide) hA (by decide) a d)
    hτ htb hp hq hγ hγb (fun x => by change τ (F.profile (controller sem 1 (by decide) (by omega) 2 (by decide) hA a) x.1) = _; rw [ha]; exact htr x)
    hag hpc hcover hcU hOU hOV hinter hleft hright hU hV fun v hv hvt B hB hvag => by
      let b := normalized sem 2 hg hv hvt
      have hb := CanonicalPairedProfiles.normalize_cap (Cell D) 2 a.property.2 hvag
      have hsrc := source_agreement sem 1 (by decide) (by omega) hproper 2 hg (by decide) hA (by decide) b a (sourceGrid_endpoint hB) hb
      obtain ⟨κ, hw, hread, hfix, hreach, _⟩ := exists_supported_inverse a.property.2 hvt hvag
      have hcaps := OrbitPrefixSupport.decode_agree hw (grid_visible 2 B) (by rw [gTop_of_le le_rfl]; exact le_top) hreach
        (fun _ hz hzB => grid_fix_of_lt hw hfix hz hzB)
        (fun d hd => (congrArg κ (eq_of_cap_eq_lt (hb d).symm hd)).trans ((hread d).trans (eq_of_cap_eq_lt (hvag d) hd).symm))
        (source_supported sem 1 (by decide) (by omega) hproper 2 hg (by decide) hA (by decide) a) hsrc
      exact ⟨fun d => κ (source sem 1 (by decide) (by omega) hproper 2 hg (by decide) hA (by decide) b d.1),
        map_respects_of_positive_cap_agreement (F.profile_respects (controller sem 1 (by decide) (by omega) 2 (by decide) hA b))
          (F.profile_respects (controller sem 1 (by decide) (by omega) 2 (by decide) hA a))
          (fun d => d.2.2) (boundedMap_of_witness hw) (ofOrd_ne_bot _) (fun d => hcaps d.1),
        fun d => by
          change κ (source sem 1 (by decide) (by omega) hproper 2 hg (by decide) hA (by decide) b
            (oldCell sem 1 (by decide) (by omega) 2 (by decide) hA (lowerOld sem 1 (by decide) (by omega) d))) = v d
          rw [source_boundary]; exact hread d, fun d => hcaps d.1⟩

private theorem full_lift_left (hold : OldLifts sem) {L R C : Finset ι}
    (hL : L ∈ D.plan) (hR : R ∈ D.plan) (hLA : L ≠ A) (hRA : R ≠ A) (hLc : 2 ≤ L.card) (hRc : 2 ≤ R.card)
    (hO : L ∩ R ∈ D.plan) (hcover : ∀ d : Cell D, D.scope d ⊆ L ∨ D.scope d ⊆ R)
    (hC : C ∈ D.plan) (hCA : C ≠ A) (hCL : C ⊆ L)
    (hfull₁ : C.Nonempty → ∃ c : D.below (C, 1), D.cell c.1 = (C, 1))
    (hfull₂ : 2 ≤ C.card → ∃ c : D.below (C, 2), D.cell c.1 = (C, 2))
    {n : ℕ} (hn : 0 < n) (hn2 : n ≤ 2) (hnC : n ≤ C.card) (h : GradedLe (C, n) (A, n)) :
    CappedLift R₂ h := by
  have hCn : (C, n) ∈ Plan.gradedPlan D.plan := Plan.mem_gradedPlan.mpr ⟨hC, hn, hnC⟩
  have hC1 : (C, 1) ∈ Plan.gradedPlan D.plan := Plan.mem_gradedPlan.mpr ⟨hC, (by decide : 0 < 1), (Nat.one_le_of_lt hn).trans hnC⟩
  have hCnot : ¬ A ⊆ C := fun ha => hCA (Finset.Subset.antisymm h.1 ha)
  have ovLift (m : ℕ) (hm : 0 < m) (hmR : m ≤ R.card) : CappedLift sem (target_le_right (U := (L, m)) (V := (R, m))) := by
    by_cases hne : (L ∩ R).Nonempty
    · exact hold _ _ (target_mem_gradedPlan hO hm hm hne) (Plan.mem_gradedPlan.mpr ⟨hR, hm, hmR⟩) hRA target_le_right
    · let := target_empty (D := D) (U := (L, m)) (V := (R, m)) (Finset.not_nonempty_iff_eq_empty.mp hne)
      exact lift_empty target_le_right
  let S₂' : FaceSplit sem C n 2 := ⟨(L, 2), (R, 2), overlapTarget (L, 2) (R, 2),
    fun d _ => (hcover d).imp (fun hd => ⟨hd, hg d⟩) (fun hd => ⟨hd, hg d⟩), ⟨hCL, hn2⟩, target_le_left, target_le_right,
    fun d hl hr => (below_target_iff d).mpr ⟨hl, hr⟩,
    hold _ _ hCn (Plan.mem_gradedPlan.mpr ⟨hL, (by decide : 0 < 2), hLc⟩) hLA ⟨hCL, hn2⟩, ovLift 2 (by decide) hRc, le_rfl, le_rfl⟩
  let S₁' : FaceSplit sem C 1 1 := ⟨(L, 1), (R, 1), overlapTarget (L, 1) (R, 1),
    fun d hd => (hcover d).imp (fun hs => ⟨hs, hd⟩) (fun hs => ⟨hs, hd⟩), ⟨hCL, le_rfl⟩, target_le_left, target_le_right,
    fun d hl hr => (below_target_iff d).mpr ⟨hl, hr⟩,
    hold (C, 1) (L, 1) hC1 (Plan.mem_gradedPlan.mpr ⟨hL, (by decide : 0 < 1), (by decide : 1 ≤ 2).trans hLc⟩) hLA ⟨hCL, le_rfl⟩,
    ovLift 1 (by decide) (by omega), le_rfl, le_rfl⟩
  intro p q γ hp hq hγ hag
  let e := properEquiv sem hA (C, n) hCnot
  have hp' : RespectsSemanticsBelow sem (C, n) (p ∘ e) :=
    (proper_respects_iff sem hA hproper hg (C, n) hCnot _).mpr (by simpa only [e, Function.comp_def, Equiv.apply_symm_apply] using hp)
  have hne : C.Nonempty := Finset.card_pos.mp (hn.trans_le hnC)
  have hbot : γ = ⊥ → ∃ r : (S₂).below (A, n) → ExtOrd, RespectsSemanticsBelow R₂ (A, n) r ∧
      (∀ d, min (r d) γ = min (q d) γ) ∧ ∀ d, r (CellScheme.below.mono h d) = p d := fun hγb => by
    obtain ⟨b, hread⟩ := section_left S₂'.hCU S₂'.hOU S₂'.hOV S₂'.inter S₂'.left S₂'.right (p ∘ e) hp'
    obtain ⟨r, hr, hold'⟩ := CanonicalSections.exists_whole sem 1 (by decide) (by omega) hproper 2 hg (by decide) hA (by decide)
      (b.whole_respects fun d => S₂'.cover d (hg d))
    have hle : GradedLe (A, n) (A, 2) := ⟨Finset.Subset.refl _, hn2⟩
    refine ⟨fun d => r (CellScheme.below.mono hle d), hr.mono hle, fun _ => by simp only [hγb, min_bot_right], fun d => ?_⟩
    have hh := (hold' (e.symm d).1).trans (hread (e.symm d))
    change r (CellScheme.below.mono hle (CellScheme.below.mono h (e (e.symm d)))) = p (e (e.symm d)) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  by_cases hγb : γ = ⊥
  · exact hbot hγb
  have hncase : n = 1 ∨ n = 2 := by omega
  rcases hncase with rfl | rfl
  · obtain ⟨r, hr, hread, hcap⟩ := lower_positive_lift sem hA hproper hg (hfull₁ hne) hp' hq hγ hγb (fun d => (hag (e d)).symm) S₁'
    refine ⟨r, hr, hcap, fun d => ?_⟩
    have hh := hread (e.symm d); change r (CellScheme.below.mono h (e (e.symm d))) = p (e (e.symm d)) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  · have hwrap : ∀ {r : (S₂).below (A, 2) → ExtOrd}, RespectsSemanticsBelow R₂ (A, 2) r →
        (∀ d : D.below (C, 2), r (old2 sem hA hg d.1) = p (e d)) → (∀ d, min (r d) γ = min (q d) γ) →
        ∃ r : (S₂).below (A, 2) → ExtOrd, RespectsSemanticsBelow R₂ (A, 2) r ∧ (∀ d, min (r d) γ = min (q d) γ) ∧ ∀ d, r (CellScheme.below.mono h d) = p d :=
      fun {r} hr hread hcap => ⟨r, hr, hcap, fun d => by
        have hh := hread (e.symm d); change r (CellScheme.below.mono h (e (e.symm d))) = p (e (e.symm d)) at hh
        simpa only [Equiv.apply_symm_apply] using hh⟩
    by_cases hact : ∃ d : D.below (C, 2), D.grade d.1 = 2 ∧ γ < p (e d)
    · obtain ⟨c, hci, hmax⟩ := AmbientGradeCharts.exists_maximizer hp' (hfull₂ hnC)
      let M := p (e c)
      have hpc : γ < M := let ⟨d, hd, hpd⟩ := hact; hpd.trans_le (hmax d hd)
      have hc : D.grade c.1 = 2 := congrArg Prod.snd hci
      have hM : SelfVis 2 M := by change extVisibilityReplace (p (e c)) 2 2 = p (e c); simpa only [hc, Function.comp_apply] using (hp'.orderly c).symm
      have hcle : GradedLe (D.cell c.1) (C, 2) := by rw [hci]; exact GradedLe.refl _
      obtain ⟨u, hu, hread, hcap⟩ := mixed_owner_lift sem hA hproper hg c.1 hc (hp'.mono hcle) hq hγ hγb
        (fun d => (hag (e ⟨d.1, d.2.trans hcle⟩)).symm) hpc (fun d => S₂'.cover d (hg d)) (hcle.trans S₂'.hCU)
        S₂'.hOU S₂'.hOV S₂'.inter (by simpa only [hci] using S₂'.left) S₂'.right S₂'.hU S₂'.hV
      have huold (d : D.below (C, 2)) : u (old2 sem hA hg d.1) = min (p (e d)) M := hread ⟨d.1, by rw [hci]; exact d.2⟩
      let v := fun d => min (u d) M
      have hv : RespectsSemanticsBelow R₂ (A, 2) v := hu.cap hM
      let h12C : GradedLe (C, 1) (C, 2) := ⟨Finset.Subset.refl _, (by decide : 1 ≤ 2)⟩
      let h12A : GradedLe (A, 1) (A, 2) := ⟨Finset.Subset.refl _, (by decide : 1 ≤ 2)⟩
      obtain ⟨w, hw, hwold, hwcap⟩ := lower_positive_lift sem hA hproper hg (hfull₁ hne)
        (hp'.mono h12C) (hv.mono h12A) (hM.mono (by decide : 1 ≤ 2)) (bot_le.trans_lt hpc).ne.symm
        (fun d => by change min (p (e ⟨d.1, d.2.1, d.2.2.trans (by decide : 1 ≤ 2)⟩)) M = min (min (u (old2 sem hA hg d.1)) M) M
                     rw [huold ⟨d.1, d.2.1, d.2.2.trans (by decide : 1 ≤ 2)⟩, min_assoc, min_self, min_assoc, min_self]) S₁'
      refine hwrap (splice_respects (by decide : 1 ≤ 2) hv hw (fun _ _ => min_le_right _ _) hwcap) (fun d => ?_) (fun d => ?_)
      · by_cases hd : D.grade d.1 ≤ 1
        · rw [splice_low v w _ (by rw [old2_grade]; exact hd)]; exact hwold ⟨d.1, d.2.1, hd⟩
        · rw [splice_high v w _ (by rw [old2_grade]; exact hd)]
          change min (u (old2 sem hA hg d.1)) M = p (e d)
          rw [huold, min_assoc, min_self]; exact min_eq_left (hmax d (by have := hg d.1; omega))
      · exact (cap_below (splice_cap (by decide : 1 ≤ 2) (u := v) (v := w) hwcap d) hpc.le).trans
          (by change min (min (u d) M) γ = min (q d) γ; rw [min_assoc, min_eq_right hpc.le]; exact hcap d)
    · let v := fun d => min (q d) γ
      have hv : RespectsSemanticsBelow R₂ (A, 2) v := hq.cap hγ
      let h12C : GradedLe (C, 1) (C, 2) := ⟨Finset.Subset.refl _, (by decide : 1 ≤ 2)⟩
      let h12A : GradedLe (A, 1) (A, 2) := ⟨Finset.Subset.refl _, (by decide : 1 ≤ 2)⟩
      obtain ⟨w, hw, hwold, hwcap⟩ := lower_positive_lift sem hA hproper hg (hfull₁ hne)
        (hp'.mono h12C) (hv.mono h12A) (hγ.mono (by decide : 1 ≤ 2)) hγb
        (fun d => by change min (p (e ⟨d.1, d.2.1, d.2.2.trans (by decide : 1 ≤ 2)⟩)) γ = min (min (q (old2 sem hA hg d.1)) γ) γ
                     rw [min_assoc, min_self]; exact (hag (e ⟨d.1, d.2.1, d.2.2.trans (by decide : 1 ≤ 2)⟩)).symm) S₁'
      refine hwrap (splice_respects (by decide : 1 ≤ 2) hv hw (fun _ _ => min_le_right _ _) hwcap) (fun d => ?_) (fun d => ?_)
      · by_cases hd : D.grade d.1 ≤ 1
        · rw [splice_low v w _ (by rw [old2_grade]; exact hd)]; exact hwold ⟨d.1, d.2.1, hd⟩
        · rw [splice_high v w _ (by rw [old2_grade]; exact hd)]
          exact (hag (e d)).trans (min_eq_left (not_lt.mp fun hlt => hact ⟨d, by have := hg d.1; omega, hlt⟩))
      · exact (splice_cap (by decide : 1 ≤ 2) hwcap d).trans (show min (min (q d) γ) γ = min (q d) γ by rw [min_assoc, min_self])

theorem bountiful (hold : OldLifts sem) {L R : Finset ι}
    (hL : L ∈ D.plan) (hR : R ∈ D.plan) (hLA : L ≠ A) (hRA : R ≠ A) (hLc : 2 ≤ L.card) (hRc : 2 ≤ R.card)
    (hO : L ∩ R ∈ D.plan) (hcover : ∀ C ∈ D.plan, C ≠ A → C ⊆ L ∨ C ⊆ R)
    (hcomplete : ∀ C ∈ D.plan, C ≠ A → ∀ i, 0 < i → i ≤ C.card → i ≤ 2 → ∃ d : Cell D, D.cell d = (C, i)) :
    (R₂).IsBountiful := by
  refine EffectiveGradeLifting.bountiful_of_bounded_same_grade (max_grade sem 1 (by decide) (by omega) 2 hg (by decide) hA (by decide))
    (by decide : 0 < 2) fun C B i hCi hBi hi hCB => ?_
  change (C, i) ∈ Plan.gradedPlan D.plan at hCi
  change (B, i) ∈ Plan.gradedPlan D.plan at hBi
  by_cases hBA : B = A
  · subst B
    by_cases hCA : C = A
    · subst C; exact lift_refl
    have hc := Plan.mem_gradedPlan.mp hCi
    have hfull₁ (hne : C.Nonempty) : ∃ c : D.below (C, 1), D.cell c.1 = (C, 1) :=
      let ⟨c, he⟩ := hcomplete C hc.1 hCA 1 (by decide) (Finset.card_pos.mpr hne) (by decide); ⟨⟨c, by rw [he]; exact GradedLe.refl _⟩, he⟩
    have hfull₂ (hcard : 2 ≤ C.card) : ∃ c : D.below (C, 2), D.cell c.1 = (C, 2) :=
      let ⟨c, he⟩ := hcomplete C hc.1 hCA 2 (by decide) hcard le_rfl; ⟨⟨c, by rw [he]; exact GradedLe.refl _⟩, he⟩
    have cells (d : Cell D) : D.scope d ⊆ L ∨ D.scope d ⊆ R := hcover (D.scope d) (D.scope_mem_plan d) (hproper d)
    rcases hcover C hc.1 hCA with hl | hr
    · exact full_lift_left sem hA hproper hg hold hL hR hLA hRA hLc hRc hO cells hc.1 hCA hl hfull₁ hfull₂ hc.2.1 hi hc.2.2 ⟨hCB, le_rfl⟩
    · exact full_lift_left sem hA hproper hg hold hR hL hRA hLA hRc hLc (Finset.inter_comm L R ▸ hO) (fun d => (cells d).symm)
        hc.1 hCA hr hfull₁ hfull₂ hc.2.1 hi hc.2.2 ⟨hCB, le_rfl⟩
  · have hBnot : ¬ A ⊆ B := fun hb => hBA (Finset.Subset.antisymm (D.isPlan.subset_of_mem (Plan.mem_gradedPlan.mp hBi).1) hb)
    have hCnot : ¬ A ⊆ C := fun hc => hBnot (hc.trans hCB)
    intro p q γ hp hq hγ hag
    let eI := properEquiv sem hA (C, i) hCnot
    let eJ := properEquiv sem hA (B, i) hBnot
    let hle : GradedLe (C, i) (B, i) := ⟨hCB, le_rfl⟩
    have hm (d : D.below (C, i)) : eJ (CellScheme.below.mono hle d) = CellScheme.below.mono hle (eI d) := rfl
    obtain ⟨r, hr, hcap, hread⟩ := hold (C, i) (B, i) hCi hBi hBA hle (p ∘ eI) (q ∘ eJ) γ
      ((proper_respects_iff sem hA hproper hg (C, i) hCnot _).mpr (by simpa only [eI, Function.comp_def, Equiv.apply_symm_apply] using hp))
      ((proper_respects_iff sem hA hproper hg (B, i) hBnot _).mpr (by simpa only [eJ, Function.comp_def, Equiv.apply_symm_apply] using hq))
      hγ (fun d => hag (eI d))
    refine ⟨r ∘ eJ.symm, (proper_respects_iff sem hA hproper hg (B, i) hBnot r).mp hr,
      fun d => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hcap (eJ.symm d), fun d => ?_⟩
    have hd : eJ.symm (CellScheme.below.mono hle d) = CellScheme.below.mono hle (eI.symm d) :=
      eJ.injective (by rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply])
    rw [Function.comp_apply, hd, hread]; exact congrArg p (eI.apply_symm_apply d)

end TwoGrade
end CanonicalCoatomBountiful
end
end VaughtConjecture.Knight
