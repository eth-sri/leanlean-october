/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.ProperBoundarySourceLayer
public import VaughtConjecture.Knight.PairedSlotComparison
public import VaughtConjecture.Knight.GradeCutLayerRows

@[expose] public section

namespace VaughtConjecture.Knight
open Transform Value ExtOrd SourcePrefixRows SharpWitnessComposition PairedSlotEncoding PairedSlotComparison
noncomputable section

namespace CanonicalFieldLayer

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable (sem : Semantics D) (j : ℕ) (X : Type*) [Fintype X] (occ : Cell D → X)

def Profile := {p : X → ExtOrd // RespectsSemantics sem (p ∘ occ) ∧ p ∈ CanonicalPairedProfiles.inventory X j}

instance : Fintype (Profile sem j X occ) :=
  ((CanonicalPairedProfiles.inventory_finite X j).subset fun _ h => h.2).fintype

theorem profile_short (q : Profile sem j X occ) (x : X) : Short j (q.val x) :=
  CanonicalPairedProfiles.inventory_short X j q.property.2 x

def ceiling : ExtOrd := ofOrd (Ordinal.omega0 * (2 * Fintype.card X + 1 : ℕ) + j)

theorem grid_bound {h : ExtOrd} (hh : h ∈ sourceGrid j (Fintype.card X)) : h ≤ ceiling j X := by
  classical
  rcases Finset.mem_insert.mp hh with rfl | hh
  · exact bot_le
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hh
    have := Finset.mem_range.mp hb
    exact ofOrd_le_ofOrd.mpr (add_le_add (by gcongr; omega) le_rfl)

theorem profile_bound (q : Profile sem j X occ) (x : X) : q.val x ≤ ceiling j X :=
  (CanonicalPairedProfiles.inventory_bound X j q.property.2 x).trans
    (ofOrd_le_ofOrd.mpr (add_le_add (by gcongr; omega) le_rfl))

theorem grid_short {h : ExtOrd} (hh : h ∈ sourceGrid j (Fintype.card X)) : Short j h := by
  classical
  rcases Finset.mem_insert.mp hh with rfl | hh
  · exact Or.inl rfl
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hh
    exact Or.inr (Or.inr ⟨_, rfl, by rw [finitePart_mul_add]⟩)

theorem supported_short {X : Type*} {k : ℕ} {G : Finset ExtOrd} {p : X → ExtOrd}
    (hG : ∀ z ∈ G, Short k z) (hp : ∀ x, Short k (p x))
    {v : ExtOrd} (hv : OrbitPrefixSupport.Supported k (G : Set ExtOrd) p v) : Short k v := by
  rcases hv with rfl | hv | ⟨d, i, hi, rfl⟩
  · exact Or.inl rfl
  · exact hG _ hv
  · rcases hp d with h | h | ⟨a, h, ha⟩
    · rw [h]; exact Or.inl (extVisibilityReplace_bot _ _)
    · rw [h]; exact Or.inr (Or.inl (extVisibilityReplace_top _ _))
    · rw [h]
      by_cases hk : finitePart a < k
      · rw [extVisibilityReplace_of_finitePart_lt hk]
        exact Or.inr (Or.inr ⟨_, rfl, by rw [finitePart_limitPart_add_nat]; exact hi⟩)
      · rw [extVisibilityReplace_of_le_finitePart (not_lt.mp hk)]; exact Or.inr (Or.inr ⟨a, rfl, ha⟩)

variable (hj : 0 < j) (hA : j ≤ A.card) (hproper : ∀ d : Cell D, D.scope d ≠ A) (hg : ∀ d : Cell D, D.grade d ≤ j)

def encode {p : X → ExtOrd} (hp : RespectsSemantics sem (p ∘ occ)) (ht : ∀ x, p x ≠ ⊤) : Profile sem j X occ :=
  ⟨PairedSlotEncoding.normalize j p,
    by
      have hr := FiniteOrbitEmbedding.map_respects (hp.toBelow (A, j)) (fun d => hg d.1)
        (PairedSlotIncoming.encoder_witness j (values p)) (PairedSlotIncoming.encoder_reflects_bottom j (values p))
      simpa only [Function.comp_def, PairedSlotIncoming.encoder_profile] using
        hr.toRespects fun d => ⟨D.isPlan.subset_of_mem (D.scope_mem_plan d), hg d⟩,
    CanonicalPairedProfiles.normalize_mem_inventory X j ht⟩

abbrev scheme := SourceLayerCarrier.scheme D (Profile sem j X occ) j hj hA
abbrev old (d : Cell D) : Cell (scheme sem j X occ hj hA) := SourceLayerCarrier.toCell D (Profile sem j X occ) j hj hA (.inl d)
abbrev controller (q : Profile sem j X occ) := SourceLayerCarrier.controller D (Profile sem j X occ) j hj hA q
abbrev member := ProperBoundarySourceLayer.member D (Profile sem j X occ) j hj hA hproper
abbrev ownerEquiv := ProperBoundarySourceLayer.ownerEquiv D (Profile sem j X occ) j hj hA hproper
abbrev lower (q : Profile sem j X occ) := ProperBoundarySourceLayer.lower D (Profile sem j X occ) j hj hA (fun q => q.val ∘ occ) q

local notation "P" => Profile sem j X occ
local notation "Sc" => scheme sem j X occ hj hA
local notation "Old" => old sem j X occ hj hA
local notation "Ctrl" => controller sem j X occ hj hA
local notation "Mem" => member sem j X occ hj hA hproper
local notation "Low" => lower sem j X occ hj hA

include hg in
theorem max_grade (d : Cell Sc) : (Sc).grade d ≤ j := by
  rw [CellScheme.grade, SourceLayerCarrier.cell_eq]
  cases SourceLayerCarrier.toOcc D P j hj hA d with
  | inl x => exact hg x
  | inr _ => exact le_rfl

def data : SourcePrefixLayer.Data Sc j X where
  base := ProperBoundarySourceLayer.base D sem P j hj hA hproper
  separated := SourcePrefixLayer.separated_of_max_grade (max_grade sem j X occ hj hA hg)
  grid := sourceGrid j (Fintype.card X)
  bot_mem := sourceGrid_bot _ _
  ceiling := ceiling j X
  ceiling_mem := sourceGrid_endpoint le_rfl
  grid_bound _ hh := grid_bound j X hh
  grid_visible _ hh := sourceGrid_visible hh
  boundary c := (Mem c).val
  lower c := Low (Mem c)
  lower_bound c d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence D P j hj hA d hd
    simpa only [lower, ProperBoundarySourceLayer.lower_old, Function.comp_apply] using profile_bound sem j X occ (Mem c) (occ x)
  lower_lawful c d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence D P j hj hA d hd
    refine (SeparatedSourceLayerCarrier.base_respects_iff D P j hj hA (SeparatedSourceLayerCarrier.separated_of_proper D j hproper) sem x _).mpr ?_
    change RespectsSemanticsBelow sem (D.cell x) fun d => Low (Mem c) (Old d.1)
    simpa only [lower, old, ProperBoundarySourceLayer.lower_old] using (Mem c).property.1.toBelow (D.cell x)
  grid_agreement p q h _ hag d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence D P j hj hA d hd
    simpa only [lower, old, ProperBoundarySourceLayer.lower_old, Function.comp_apply] using hag (occ x)

abbrev rows := (data sem j X occ hj hA hproper hg).rows
abbrev source (q : P) := (data sem j X occ hj hA hproper hg).profile (Ctrl q)

theorem source_old (q : P) (d : Cell D) : source sem j X occ hj hA hproper hg q (Old d) = q.val (occ d) := by
  rw [source, SourcePrefixLayer.Data.profile_old _ _ (SeparatedSourceLayerCarrier.old_not_full D P j hj hA
    (SeparatedSourceLayerCarrier.separated_of_proper D j hproper) d)]
  change Low (Mem (Ctrl q)) _ = _
  simp only [lower, member, controller, ProperBoundarySourceLayer.member_controller, ProperBoundarySourceLayer.lower_old, Function.comp_apply]

theorem inherited_row (c : Cell D) (d : D.below (D.cell c)) :
    (rows sem j X occ hj hA hproper hg).E (Old c) (ownerEquiv sem j X occ hj hA hproper c d) = sem.E c d := by
  rw [SourcePrefixLayer.Data.row_old _ (SeparatedSourceLayerCarrier.old_not_full D P j hj hA
    (SeparatedSourceLayerCarrier.separated_of_proper D j hproper) c)]
  exact SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ c d

theorem consistent (hs : sem.IsConsistent) : (rows sem j X occ hj hA hproper hg).IsConsistent := by
  refine SourcePrefixLayer.Data.consistent _ fun d hd => ?_
  obtain ⟨c, rfl⟩ := SourceLayerCarrier.old_occurrence D P j hj hA d hd
  refine (SeparatedSourceLayerCarrier.base_respects_iff D P j hj hA (SeparatedSourceLayerCarrier.separated_of_proper D j hproper) sem c _).mpr ?_
  have he : (data sem j X occ hj hA hproper hg).base.E (Old c) ∘ ownerEquiv sem j X occ hj hA hproper c = sem.E c :=
    funext fun d => SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ c d
  exact he.symm ▸ hs c

theorem source_prefix (p q : P) {h : ExtOrd} (hh : h ∈ sourceGrid j (Fintype.card X)) (hag : Agree p.val q.val h) :
    Agree (source sem j X occ hj hA hproper hg p) (source sem j X occ hj hA hproper hg q) h := fun d =>
  (data sem j X occ hj hA hproper hg).profile_prefix hh
    (by change Agree (Mem (Ctrl p)).val (Mem (Ctrl q)).val h
        simpa only [member, controller, ProperBoundarySourceLayer.member_controller] using hag)
    ⟨d, (Sc).isPlan.subset_of_mem ((Sc).scope_mem_plan d), max_grade sem j X occ hj hA hg d⟩

theorem full_source_short (c : Cell Sc) (hc : (Sc).scope c = A) (d : (Sc).below ((Sc).cell c)) :
    Short ((Sc).grade c) ((rows sem j X occ hj hA hproper hg).E c d) :=
  (data sem j X occ hj hA hproper hg).full_source_short (fun _ hh => grid_short j X hh)
    (fun q x hx => by
      obtain ⟨y, rfl⟩ := SourceLayerCarrier.old_occurrence D P j hj hA x hx
      change Short j (Low (Mem q) (Old y))
      simpa only [lower, ProperBoundarySourceLayer.lower_old, Function.comp_apply] using profile_short sem j X occ (Mem q) (occ y))
    (fun x hs hx => by
      obtain ⟨y, rfl⟩ := SourceLayerCarrier.old_occurrence D P j hj hA x hx
      exact (hproper y (by simpa only [CellScheme.scope, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index] using hs)).elim)
    c hc d

variable {p : X → ExtOrd} (hp : RespectsSemantics sem (p ∘ occ)) (ht : ∀ x, p x ≠ ⊤) {G : Finset ExtOrd} {C : ExtOrd}

def sectionOf (G : Finset ExtOrd) (C : ExtOrd) (d : Cell Sc) : ExtOrd :=
  PairedSlotDecoder.decode j (values p) G C (source sem j X occ hj hA hproper hg (encode sem j X occ hg hp ht) d)

theorem section_old (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) (d : Cell D) :
    sectionOf sem j X occ hj hA hproper hg hp ht G C (Old d) = p (occ d) := by
  rw [sectionOf, source_old]; exact PairedSlotDecoder.decode_normalize hG hC ht (occ d)

theorem section_lawful (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) :
    RespectsSemantics (rows sem j X occ hj hA hproper hg) (sectionOf sem j X occ hj hA hproper hg hp ht G C) := by
  refine (data sem j X occ hj hA hproper hg).decoded_respects_all (max_grade sem j X occ hj hA hg)
    (Ctrl (encode sem j X occ hg hp ht)) le_rfl (PairedSlotDecoder.decode_witness hG hC) (fun c hc => ?_)
    (full_source_short sem j X occ hj hA hproper hg)
  obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence D P j hj hA c fun he => hc (congrArg Prod.fst he)
  refine (SeparatedSourceLayerCarrier.base_respects_iff D P j hj hA (SeparatedSourceLayerCarrier.separated_of_proper D j hproper) sem x _).mpr ?_
  change RespectsSemanticsBelow sem (D.cell x) fun d => PairedSlotDecoder.decode j (values p) G C (Low (Mem (Ctrl (encode sem j X occ hg hp ht))) (Old d.1))
  simp only [lower, member, controller, ProperBoundarySourceLayer.member_controller, ProperBoundarySourceLayer.lower_old, Function.comp_apply]
  change RespectsSemanticsBelow sem (D.cell x) fun d => PairedSlotDecoder.decode j (values p) G C (PairedSlotEncoding.normalize j p (occ d.1))
  simpa only [PairedSlotDecoder.decode_normalize hG hC ht, Function.comp_apply] using hp.toBelow (D.cell x)

theorem section_bound (hC : SelfVis j C) (hb : ∀ x, p x ≤ C) (d : Cell Sc) :
    sectionOf sem j X occ hj hA hproper hg hp ht G C d ≤ C :=
  PairedSlotDecoder.decode_le hC (fun _ ha => let ⟨x, hx⟩ := mem_values.mp ha; hx ▸ hb x) _

theorem section_supported {K : ℕ} (hjK : j ≤ K) (hCG : C ∈ G) (d : Cell Sc) :
    OrbitPrefixSupport.Supported K (G : Set ExtOrd) p (sectionOf sem j X occ hj hA hproper hg hp ht G C d) :=
  PairedSlotDecoder.decode_supported hjK hCG _

theorem section_agreement {q : X → ExtOrd} (hq : RespectsSemantics sem (q ∘ occ)) (htq : ∀ x, q x ≠ ⊤)
    {h : ExtOrd} (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) (hh : h ∈ G) (hhC : h ≤ C) (hag : Agree p q h) :
    Agree (sectionOf sem j X occ hj hA hproper hg hp ht G C) (sectionOf sem j X occ hj hA hproper hg hq htq G C) h := by
  obtain ⟨heG, _, heAgree, hpReach, hqReach, hcompare⟩ := largestCommonCut_spec hG hC hC hh hhC hhC ht htq hag
  exact (source_prefix sem j X occ hj hA hproper hg (encode sem j X occ hg hp ht) (encode sem j X occ hg hq htq) heG heAgree).decode
    (PairedSlotDecoder.decode_witness hG hC).mono (PairedSlotDecoder.decode_witness hG hC).mono hpReach hqReach fun _ _ => hcompare _

end CanonicalFieldLayer

namespace CanonicalCodingSupport

theorem at_grade {i j : ℕ} {x : ExtOrd} (he : i = j) (hx : IsCodedLabel i x) : IsCodedLabel j x := he ▸ hx

theorem replacement {k i : ℕ} {x : ExtOrd} (hx : IsCodedLabel k x) (hi : i ≤ k) :
    IsCodedLabel k (extVisibilityReplace x k i) := by
  rcases hx with rfl | ⟨b, j, hj, rfl⟩
  · exact Or.inl rfl
  · by_cases h : j < k
    · rw [extVisibilityReplace_ofOrd, visibilityReplace, ite_eq_left (by rwa [finitePart_mul_add]), ordinalReplace, limitPart_mul_add]
      exact Or.inr ⟨b, i, hi.trans (Nat.le_succ k), rfl⟩
    · rw [extVisibilityReplace_of_le_finitePart (by rw [finitePart_mul_add]; exact le_of_not_gt h)]
      exact Or.inr ⟨b, j, hj, rfl⟩

theorem supported {X : Type*} {k : ℕ} {G : Set ExtOrd} {p : X → ExtOrd}
    (hG : ∀ x ∈ G, IsCodedLabel k x) (hp : ∀ d, IsCodedLabel k (p d))
    {x : ExtOrd} (hx : OrbitPrefixSupport.Supported k G p x) : IsCodedLabel k x := by
  rcases hx with rfl | hx | ⟨d, i, hi, rfl⟩
  · exact Or.inl rfl
  · exact hG _ hx
  · exact replacement (hp d) hi

theorem grid (k B : ℕ) {x : ExtOrd} (hx : x ∈ sourceGrid k B) : IsCodedLabel k x := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl rfl
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx; exact Or.inr ⟨b, k, Nat.le_succ k, rfl⟩

theorem field {ι X : Type*} [DecidableEq ι] [Fintype X] {A : Finset ι} {D : CellScheme A}
    (sem : Semantics D) (k : ℕ) (occ : Cell D → X) (q : CanonicalFieldLayer.Profile sem k X occ) (d : X) :
    IsCodedLabel k (q.val d) := by
  rcases mem_codedAlphabet_iff.mp (CanonicalPairedProfiles.inventory_coded X k q.property.2 d) with hb | ⟨b, i, _, hi, he⟩
  · exact Or.inl hb
  · exact Or.inr ⟨b, i, hi, he⟩

theorem gradeCut {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A} (sem : Semantics D) (k : ℕ) (hc : sem.IsCoded) :
    (GradeCutBoundary.rows D k sem).IsCoded := fun _ _ => hc _ _

theorem layer {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A) (Q : Type*) [Fintype Q]
    (k : ℕ) (hk : 0 < k) (hA : k ≤ A.card) (hs : ∀ d : Cell D, ¬ GradedLe (A, k) (D.cell d))
    (sem : Semantics D) (out : Semantics (SourceLayerCarrier.scheme D Q k hk hA)) (hc : sem.IsCoded)
    (hold : ∀ c d, out.E (SourceLayerCarrier.toCell D Q k hk hA (.inl c)) (SeparatedSourceLayerCarrier.ownerEquiv D Q k hk hA hs c d) = sem.E c d)
    (hnew : ∀ q d, IsCodedLabel k (out.E (SourceLayerCarrier.toCell D Q k hk hA (.inr q)) d)) : out.IsCoded := by
  intro c d
  obtain ⟨x, rfl⟩ := (SourceLayerCarrier.enumeration D Q k hk hA).surjective c
  change IsCodedLabel ((SourceLayerCarrier.scheme D Q k hk hA).grade (SourceLayerCarrier.toCell D Q k hk hA x))
    (out.E (SourceLayerCarrier.toCell D Q k hk hA x) d)
  rw [CellScheme.grade, SourceLayerCarrier.cell_toCell]
  cases x with
  | inl c => obtain ⟨e, rfl⟩ := (SeparatedSourceLayerCarrier.ownerEquiv D Q k hk hA hs c).surjective d; rw [hold]; exact hc c e
  | inr q => exact hnew q d

end CanonicalCodingSupport

namespace CanonicalGradeCutSections

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable (sem : Semantics D) (j : ℕ) (hj : 0 < j) (hA : j ≤ A.card) (hproper : ∀ d : Cell D, D.scope d ≠ A)

abbrev boundary := GradeCutBoundary.scheme D j
abbrev boundaryRows := GradeCutBoundary.rows D j sem
abbrev Profiles := CanonicalFieldLayer.Profile (boundaryRows sem j) j (Cell D) (GradeCutBoundary.toCell D j)
abbrev lower := CanonicalFieldLayer.scheme (boundaryRows sem j) j (Cell D) (GradeCutBoundary.toCell D j) hj hA
abbrev lowerRows := CanonicalFieldLayer.rows (boundaryRows sem j) j (Cell D) (GradeCutBoundary.toCell D j) hj hA
  (GradeCutBoundary.proper D j hproper) (GradeCutBoundary.grade_bound D j)
abbrev scheme := GradeCutLayerCarrier.enlarged D (Profiles sem j) j hj hA
abbrev rows := GradeCutLayerRows.rows D (Profiles sem j) j hj hA hproper sem (lowerRows sem j hj hA hproper)
abbrev old (c : Cell D) := SourceLayerCarrier.toCell D (Profiles sem j) j hj hA (.inl c)
abbrev lowerEmbed := GradeCutLayerCarrier.embed D (Profiles sem j) j hj hA

theorem overlap (c : Cell (boundary (D := D) j)) (d : (boundary (D := D) j).below ((boundary (D := D) j).cell c)) :
    (lowerRows sem j hj hA hproper).E (SourceLayerCarrier.toCell (boundary (D := D) j) (Profiles sem j) j hj hA (.inl c))
      (GradeCutLayerCarrier.ownerEquiv (boundary (D := D) j) (Profiles sem j) j hj hA (GradeCutBoundary.proper D j hproper) c d) =
      (boundaryRows sem j).E c d :=
  CanonicalFieldLayer.inherited_row _ j (Cell D) _ hj hA _ _ c d

theorem consistent (hs : sem.IsConsistent) : (rows sem j hj hA hproper).IsConsistent :=
  GradeCutLayerRows.consistent D _ j hj hA hproper sem _ (overlap sem j hj hA hproper) hs
    (CanonicalFieldLayer.consistent _ j (Cell D) _ hj hA _ _ (GradeCutBoundary.consistent D j sem hs))

theorem old_row (c : Cell D) (d : D.below (D.cell c)) :
    (rows sem j hj hA hproper).E (old sem j hj hA c) (GradeCutLayerCarrier.ownerEquiv D (Profiles sem j) j hj hA hproper c d) = sem.E c d :=
  GradeCutLayerRows.old_row D _ j hj hA hproper sem _ c d

theorem lower_row (c : Cell (lower sem j hj hA)) (d : (lower sem j hj hA).below ((lower sem j hj hA).cell c)) :
    (rows sem j hj hA hproper).E (lowerEmbed sem j hj hA c) ⟨lowerEmbed sem j hj hA d.1, by simpa only [GradeCutLayerCarrier.embed_cell] using d.2⟩ =
      (lowerRows sem j hj hA hproper).E c d :=
  GradeCutLayerRows.embedded_row D _ j hj hA hproper sem _ (overlap sem j hj hA hproper) c d

variable {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) (ht : ∀ d : Cell D, p d ≠ ⊤)

def lowerSection (G : Finset ExtOrd) (C : ExtOrd) : Cell (lower sem j hj hA) → ExtOrd :=
  CanonicalFieldLayer.sectionOf (boundaryRows sem j) j (Cell D) (GradeCutBoundary.toCell D j) hj hA
    (GradeCutBoundary.proper D j hproper) (GradeCutBoundary.grade_bound D j) (GradeCutBoundary.restrict_respects D j sem hp) ht G C

def sectionOf (G : Finset ExtOrd) (C : ExtOrd) : Cell (scheme sem j hj hA) → ExtOrd :=
  GradeCutLayerRows.glue D (Profiles sem j) j hj hA p (lowerSection sem j hj hA hproper hp ht G C)

variable {G : Finset ExtOrd} {C : ExtOrd}

theorem section_old (d : Cell D) : sectionOf sem j hj hA hproper hp ht G C (old sem j hj hA d) = p d :=
  GradeCutLayerRows.glue_old D _ j hj hA p _ d

theorem section_lawful (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) :
    RespectsSemantics (rows sem j hj hA hproper) (sectionOf sem j hj hA hproper hp ht G C) :=
  GradeCutLayerRows.glue_respects D _ j hj hA hproper sem _ (overlap sem j hj hA hproper) hp
    (CanonicalFieldLayer.section_lawful _ j (Cell D) _ hj hA _ _ _ ht hG hC)
    (CanonicalFieldLayer.section_old _ j (Cell D) _ hj hA _ _ _ ht hG hC)

theorem section_bound (hC : SelfVis j C) (hb : ∀ d, p d ≤ C) (d : Cell (scheme sem j hj hA)) :
    sectionOf sem j hj hA hproper hp ht G C d ≤ C := by
  unfold sectionOf GradeCutLayerRows.glue
  cases SourceLayerCarrier.toOcc D (Profiles sem j) j hj hA d with
  | inl c => exact hb c
  | inr _ => exact CanonicalFieldLayer.section_bound _ j (Cell D) _ hj hA _ _ _ ht hC hb _

theorem section_supported {K : ℕ} (hjK : j ≤ K) (hCG : C ∈ G) (d : Cell (scheme sem j hj hA)) :
    OrbitPrefixSupport.Supported K (G : Set ExtOrd) p (sectionOf sem j hj hA hproper hp ht G C d) := by
  unfold sectionOf GradeCutLayerRows.glue
  cases SourceLayerCarrier.toOcc D (Profiles sem j) j hj hA d with
  | inl c =>
    dsimp only
    rcases ExtOrd.cases (p c) with hb | ht' | ⟨a, ha⟩
    · exact Or.inl hb
    · exact Or.inr (Or.inr ⟨c, K, le_rfl, by rw [ht', extVisibilityReplace_top]⟩)
    · by_cases hk : finitePart a < K
      · exact Or.inr (Or.inr ⟨c, finitePart a, hk.le, by rw [ha, extVisibilityReplace_of_finitePart_lt hk, limitPart_add_finitePart]⟩)
      · exact Or.inr (Or.inr ⟨c, K, le_rfl, by rw [ha, extVisibilityReplace_of_le_finitePart (not_lt.mp hk)]⟩)
  | inr _ => exact CanonicalFieldLayer.section_supported _ j (Cell D) _ hj hA _ _ _ ht hjK hCG _

theorem section_agreement {q : Cell D → ExtOrd} (hq : RespectsSemantics sem q) (htq : ∀ d : Cell D, q d ≠ ⊤)
    {h : ExtOrd} (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) (hh : h ∈ G) (hhC : h ≤ C) (hag : Agree p q h) :
    Agree (sectionOf sem j hj hA hproper hp ht G C) (sectionOf sem j hj hA hproper hq htq G C) h := by
  have hl := CanonicalFieldLayer.section_agreement (boundaryRows sem j) j (Cell D) (GradeCutBoundary.toCell D j) hj hA
    (GradeCutBoundary.proper D j hproper) (GradeCutBoundary.grade_bound D j)
    (GradeCutBoundary.restrict_respects D j sem hp) ht (GradeCutBoundary.restrict_respects D j sem hq) htq hG hC hh hhC hag
  intro d; unfold sectionOf GradeCutLayerRows.glue
  cases SourceLayerCarrier.toOcc D (Profiles sem j) j hj hA d with
  | inl c => exact hag c
  | inr _ => exact hl _

end CanonicalGradeCutSections
end
end VaughtConjecture.Knight
