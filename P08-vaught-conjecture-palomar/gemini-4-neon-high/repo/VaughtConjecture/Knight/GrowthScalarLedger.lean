/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.RelativeLift
public import VaughtConjecture.Knight.FullScopeZeroExtension
public import VaughtConjecture.Knight.CappedDonorFace
public import VaughtConjecture.Knight.CappedDonorReceiving
public import VaughtConjecture.Knight.PartialSections
public import VaughtConjecture.Knight.CappedDonorSource
public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.SupportLadderBottomReflection

@[expose] public section

namespace VaughtConjecture.Knight.Growth

open Transform Value ExtOrd AmalgamationPlan CappedDonor CappedDonor.Ref
open CanonicalPairedInverse SharpWitnessComposition

noncomputable section

section CompleteFields
variable {ιA ιQ : Type*} [DecidableEq ιA] [DecidableEq ιQ]
  {A : Finset ιA} {Q : Finset ιQ} {DA : CellScheme A} {DQ : CellScheme Q}
  {semA : Semantics DA} {semQ : Semantics DQ}

structure State (DA : CellScheme A) (DQ : CellScheme Q) where
  privateValues : Cell DA → ExtOrd
  donorValues : Cell DQ → ExtOrd

abbrev Field (DA : CellScheme A) (DQ : CellScheme Q) := Cell DA ⊕ Cell DQ

namespace State
def profile (S : State DA DQ) : Field DA DQ → ExtOrd := Sum.elim S.privateValues S.donorValues
def ofProfile (a : Field DA DQ → ExtOrd) : State DA DQ := ⟨fun d => a (.inl d), fun d => a (.inr d)⟩

@[simp] theorem profile_ofProfile (a : Field DA DQ → ExtOrd) : (ofProfile a).profile = a := by
  funext f; cases f <;> rfl

theorem profile_injective : Function.Injective (profile (DA := DA) (DQ := DQ)) :=
  fun _ _ h => congrArg ofProfile h

def map (σ : ExtOrd → ExtOrd) (S : State DA DQ) : State DA DQ := ⟨σ ∘ S.privateValues, σ ∘ S.donorValues⟩
theorem profile_map (σ : ExtOrd → ExtOrd) (S : State DA DQ) (f : Field DA DQ) : (S.map σ).profile f = σ (S.profile f) := by
  cases f <;> rfl

def CapEq (γ : ExtOrd) (S T : State DA DQ) : Prop := ∀ f, min (T.profile f) γ = min (S.profile f) γ

def encoder (j : ℕ) (S : State DA DQ) : ExtOrd → ExtOrd :=
  PairedSlotIncoming.encoder j (PairedSlotEncoding.values S.profile)

def normalize (j : ℕ) (S : State DA DQ) : State DA DQ := S.map (S.encoder j)

theorem profile_normalize (j : ℕ) (S : State DA DQ) (f : Field DA DQ) :
    (S.normalize j).profile f = PairedSlotEncoding.normalize j S.profile f := by
  rw [normalize, profile_map]; exact PairedSlotIncoming.encoder_profile j S.profile f
end State

variable (X : RelativeData DA semA DQ semQ)

structure Admitted (j : ℕ) (S : State DA DQ) : Prop where
  private_lawful : RespectsSemanticsBelow semA (A, j) (fun d => S.privateValues d.1)
  donor_lawful : RespectsSemanticsBelow semQ (Q, j) (fun d => S.donorValues d.1)
  visible : ∀ f, SelfVis 1 (S.profile f)
  shared : ∀ d : DQ.below X.root, S.donorValues d.1 = S.privateValues (X.κ d).1
  correct : X.req.N ≤ j → InClass X.ZA S.privateValues → X.req.Correct (X.req.sec S.privateValues) S.donorValues

theorem Admitted.down {i j : ℕ} {S : State DA DQ} (hS : Admitted X j S) (hij : i ≤ j) : Admitted X i S where
  private_lawful := RespectsSemanticsBelow.mono (CI := (A, i)) (BJ := (A, j)) ⟨Finset.Subset.refl _, hij⟩ hS.private_lawful
  donor_lawful := RespectsSemanticsBelow.mono (CI := (Q, i)) (BJ := (Q, j)) ⟨Finset.Subset.refl _, hij⟩ hS.donor_lawful
  visible := hS.visible
  shared := hS.shared
  correct hN := hS.correct (hN.trans hij)

def zero : State DA DQ := ⟨fun _ => ⊥, fun _ => ⊥⟩

theorem zero_admitted (j : ℕ) : Admitted X j (zero (DA := DA) (DQ := DQ)) where
  private_lawful := respectsBelow_bot semA (A, j)
  donor_lawful := respectsBelow_bot semQ (Q, j)
  visible f := by cases f <;> exact selfVis_bot _
  shared _ := rfl
  correct _ hc := (X.C_notin ((hc X.req.capCell).mp rfl)).elim

def capAt {j : ℕ} (hj : X.req.N ≤ j) (d : DA.below (DA.cell X.req.C)) : DA.below (A, j) :=
  ⟨d.1, DA.isPlan.subset_of_mem (DA.scope_mem_plan d.1), d.2.2.trans (X.grade_C.le.trans hj)⟩

def complete {ι : Type*} [DecidableEq ι] {U : Finset ι} {D : CellScheme U} {j : ℕ}
    (u : Cell D → ExtOrd) (p : D.below (U, j) → ExtOrd) (d : Cell D) : ExtOrd :=
  if hd : D.grade d ≤ j then p ⟨d, D.isPlan.subset_of_mem (D.scope_mem_plan d), hd⟩ else u d

private theorem complete_present {ι : Type*} [DecidableEq ι] {U : Finset ι} {D : CellScheme U} {j : ℕ}
    (u : Cell D → ExtOrd) (p : D.below (U, j) → ExtOrd) (d : D.below (U, j)) : complete u p d.1 = p d := by
  have hd : D.grade d.1 ≤ j := d.2.2; rw [complete, dite_eq_left hd]; rfl

private theorem complete_future {ι : Type*} [DecidableEq ι] {U : Finset ι} {D : CellScheme U} {j : ℕ}
    (u : Cell D → ExtOrd) (p : D.below (U, j) → ExtOrd) (d : Cell D) (hd : j < D.grade d) : complete u p d = u d := by
  rw [complete, dite_eq_right (not_le.mpr hd)]

private theorem complete_visible {ι : Type*} [DecidableEq ι] {U : Finset ι} {D : CellScheme U} {sem : Semantics D} {j : ℕ}
    (u : Cell D → ExtOrd) {p : D.below (U, j) → ExtOrd} (hu : ∀ d, SelfVis 1 (u d))
    (hp : RespectsSemanticsBelow sem (U, j) p) (d : Cell D) : SelfVis 1 (complete u p d) := by
  by_cases hd : D.grade d ≤ j
  · let e : D.below (U, j) := ⟨d, D.isPlan.subset_of_mem (D.scope_mem_plan d), hd⟩
    rw [complete_present u p e]; exact SelfVis.mono (hp.orderly e).symm (D.grade_pos d)
  · rw [complete_future u p d (not_le.mp hd)]; exact hu d

private theorem complete_caps {ι : Type*} [DecidableEq ι] {U : Finset ι} {D : CellScheme U} {j : ℕ}
    (u : Cell D → ExtOrd) {p : D.below (U, j) → ExtOrd} {γ : ExtOrd}
    (h : ∀ d, min (p d) γ = min (u d.1) γ) (d : Cell D) : min (complete u p d) γ = min (u d) γ := by
  by_cases hd : D.grade d ≤ j
  · let e : D.below (U, j) := ⟨d, D.isPlan.subset_of_mem (D.scope_mem_plan d), hd⟩
    rw [complete_present u p e]; exact h e
  · rw [complete_future u p d (not_le.mp hd)]

theorem Admitted.map_on_profile {j : ℕ} {S : State DA DQ} (hS : Admitted X j S)
    {σ : ExtOrd → ExtOrd} (hσ : Witness (gTop j) σ) (hj : 1 ≤ j)
    (hbot : ∀ f : Field DA DQ, σ (S.profile f) = ⊥ → S.profile f = ⊥) : Admitted X j (S.map σ) where
  private_lawful := map_respects_of_bottom_reflection hS.private_lawful
    (fun d => d.2.2) (boundedMap_of_witness hσ) (fun d => ⟨hbot (.inl d.1), fun hz => by rw [hz, hσ.bot]⟩)
  donor_lawful := map_respects_of_bottom_reflection hS.donor_lawful
    (fun d => d.2.2) (boundedMap_of_witness hσ) (fun d => ⟨hbot (.inr d.1), fun hz => by rw [hz, hσ.bot]⟩)
  visible f := by rw [State.profile_map]; exact selfVis_map hσ hj (hS.visible f)
  shared d := congrArg σ (hS.shared d)
  correct hN hc := by
    have hc' : InClass X.ZA S.privateValues := fun d =>
      ⟨fun hd => (hc d).mp (by change σ (S.privateValues d.1) = ⊥; rw [hd, hσ.bot]),
       fun hd => hbot (.inl d.1) ((hc d).mpr hd)⟩
    obtain ⟨hz, hf, ht⟩ := hS.correct hN hc'
    refine ⟨fun z hZ => by change min (σ _) (σ _) = ⊥; rw [← hσ.mono.map_min]; exact (congrArg σ (hz z hZ)).trans hσ.bot,
      fun f hF => by
        change min (σ _) (σ _) = min (extVisibilityReplace (σ _) _ _) (σ _)
        rw [← map_comm hσ hN _ (X.off_lt f hF), ← hσ.mono.map_min, ← hσ.mono.map_min]; exact congrArg σ (hf f hF),
      fun y hT => by
        change min (extVisibilityReplace (σ _) _ _) (σ _) ≤ min (σ _) (σ _)
        rw [← map_comm hσ hN _ X.req.R_lt_N.le, ← hσ.mono.map_min, ← hσ.mono.map_min]; exact hσ.mono (ht y hT)⟩

theorem Admitted.map {j : ℕ} {S : State DA DQ} (hS : Admitted X j S)
    {σ : ExtOrd → ExtOrd} (hσ : Witness (gTop j) σ) (hj : 1 ≤ j)
    (hbot : ∀ x, σ x = ⊥ → x = ⊥) : Admitted X j (S.map σ) :=
  hS.map_on_profile X hσ hj (fun _ => hbot _)

theorem normalize_admitted {j : ℕ} (hj : 1 ≤ j) {S : State DA DQ} (hS : Admitted X j S) : Admitted X j (S.normalize j) :=
  hS.map X (PairedSlotIncoming.encoder_witness j _) hj (PairedSlotIncoming.encoder_reflects_bottom j _)

theorem normalize_inventory (j : ℕ) {S : State DA DQ} (hp : ∀ f, S.profile f ≠ ⊤) :
    (S.normalize j).profile ∈ CanonicalPairedProfiles.inventory (Field DA DQ) j := by
  rw [show (S.normalize j).profile = PairedSlotEncoding.normalize j S.profile from funext (State.profile_normalize j S)]
  exact CanonicalPairedProfiles.normalize_mem_inventory _ _ hp

def Catalogue (j : ℕ) :=
  {a : Field DA DQ → ExtOrd //
    a ∈ CanonicalPairedProfiles.inventory (Field DA DQ) j ∧ ∃ S : State DA DQ, Admitted X j S ∧ S.profile = a}

instance catalogueFinite (j : ℕ) : Finite (Catalogue X j) := by
  classical
  let := (CanonicalPairedProfiles.inventory_finite (Field DA DQ) j).fintype
  exact Finite.of_injective (fun a : Catalogue X j => (⟨a.1, a.2.1⟩ : ↥(CanonicalPairedProfiles.inventory (Field DA DQ) j)))
    fun _ _ h => Subtype.ext (congrArg (fun z : ↥(CanonicalPairedProfiles.inventory (Field DA DQ) j) => z.1) h)

def normalizedMember {j : ℕ} (hj : 1 ≤ j) {S : State DA DQ} (hS : Admitted X j S)
    (hp : ∀ f, S.profile f ≠ ⊤) : Catalogue X j :=
  ⟨(S.normalize j).profile, normalize_inventory j hp, S.normalize j, normalize_admitted X hj hS, rfl⟩

def zeroMember (j : ℕ) (hj : 1 ≤ j) : Catalogue X j :=
  normalizedMember X hj (zero_admitted X j) (fun f => by cases f <;> exact bot_ne_top)

theorem exists_supported_decoder {j : ℕ} (hj : 1 ≤ j) {S : State DA DQ} (hS : Admitted X j S) :
    ∃ Q : State DA DQ, Admitted X j Q ∧ Q.profile ∈ CanonicalPairedProfiles.inventory (Field DA DQ) j ∧
      ∃ δ : ExtOrd → ExtOrd, Witness (gTop j) δ ∧ (∀ d, δ (Q.profile d) = S.profile d) ∧
        (∀ d, δ (Q.profile d) = ⊥ → Q.profile d = ⊥) := by
  obtain ⟨β, hβvis, hβbot, hproper, -, -, δ, hδ, hread, -⟩ := exists_terminal_block_decoder S.profile j 0
  let S₀ := S.map (fun x => min x β)
  have hS₀ : Admitted X j S₀ := hS.map X (capWitness hβvis hβbot) hj (capWitness_reflects_bottom hβbot)
  have hpr (d) : S₀.profile d ≠ ⊤ := (State.profile_map _ _ d).symm ▸ hproper d
  have hS₀p : S₀.profile = fun x => min (S.profile x) β := funext (State.profile_map _ _)
  have hrd (d) : δ ((S₀.normalize j).profile d) = S.profile d := by rw [State.profile_normalize, hS₀p]; exact hread d
  refine ⟨S₀.normalize j, normalize_admitted X hj hS₀, normalize_inventory j hpr, δ, hδ, hrd, fun d hd => ?_⟩
  rw [State.profile_normalize, hS₀p]
  exact (PairedSlotEncoding.normalize_bot_iff j _ d).mpr (by rw [(hrd d).symm.trans hd, min_bot_left])

structure ProtectedRepair (a : Field DA DQ → ExtOrd) (S : State DA DQ) (j B : ℕ) where
  encoded : State DA DQ
  admitted : Admitted X j encoded
  canonical : encoded.profile ∈ CanonicalPairedProfiles.inventory (Field DA DQ) j
  prefix_eq : ∀ d, min (encoded.profile d) (grid j B) = min (a d) (grid j B)
  decoder : ExtOrd → ExtOrd
  witness : Witness (gTop j) decoder
  readback : ∀ d, decoder (encoded.profile d) = S.profile d
  grid_fixed : ∀ b < B, decoder (grid j b) = grid j b
  reaches : grid j B ≤ decoder (grid j B)
  boundary_fixed : ∀ d, a d < grid j B → decoder (a d) = a d

private theorem exists_protected_repair {j B : ℕ} (hj : 1 ≤ j) {a : Field DA DQ → ExtOrd}
    (ha : a ∈ CanonicalPairedProfiles.inventory (Field DA DQ) j) {S : State DA DQ} (hS : Admitted X j S)
    (hag : ∀ d, min (a d) (grid j B) = min (S.profile d) (grid j B)) : Nonempty (ProtectedRepair X a S j B) := by
  obtain ⟨β, hβ, hβbot, hproper, hprefix, δ, hδ, hread, hfix, hreach, hbfix⟩ := exists_protected_block_decoder j B ha hag
  let V := S.map (fun x => min x β)
  have hV : Admitted X j V := hS.map X (capWitness hβ hβbot) hj (capWitness_reflects_bottom hβbot)
  have hVprof : V.profile = fun x => min (S.profile x) β := funext (State.profile_map _ _)
  exact ⟨⟨V.normalize j, normalize_admitted X hj hV, normalize_inventory j fun d => (State.profile_map _ _ d).symm ▸ hproper d,
    fun d => by rw [State.profile_normalize, hVprof]; exact hprefix d,
    δ, hδ, fun d => by rw [State.profile_normalize, hVprof]; exact hread d, hfix, hreach, hbfix⟩⟩

end CompleteFields

/-! ## Filtered literal common roots and scalar repairs -/

private theorem extend_cutoff {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A} {sem : Semantics D}
    (hb : sem.IsBountiful) {B : Finset ι} (hB : B ∈ D.plan) {j : ℕ}
    {p : D.below (B, j) → ExtOrd} {q : D.below (A, j) → ExtOrd}
    (hp : RespectsSemanticsBelow sem (B, j) p) (hq : RespectsSemanticsBelow sem (A, j) q)
    {γ : ExtOrd} (hγ : SelfVis j γ)
    (hag : ∀ d, min (q (CellScheme.below.mono (show GradedLe (B, j) (A, j) from ⟨D.isPlan.subset_of_mem hB, le_rfl⟩) d)) γ = min (p d) γ) :
    ∃ q', RespectsSemanticsBelow sem (A, j) q' ∧ (∀ d, min (q' d) γ = min (q d) γ) ∧
      ∀ d, q' (CellScheme.below.mono (show GradedLe (B, j) (A, j) from ⟨D.isPlan.subset_of_mem hB, le_rfl⟩) d) = p d := by
  let ce (U : Finset ι) : D.below (U, min j U.card) ≃ D.below (U, j) :=
    ⟨fun d => ⟨d.1, d.2.1, (le_min_iff.mp d.2.2).1⟩,
     fun d => ⟨d.1, d.2.1, le_min d.2.2 ((D.grade_le_card_scope d.1).trans (Finset.card_le_card d.2.1))⟩,
     fun _ => rfl, fun _ => rfl⟩
  have hcr (U : Finset ι) (r : D.below (U, min j U.card) → ExtOrd) :
      RespectsSemanticsBelow sem (U, min j U.card) r ↔ RespectsSemanticsBelow sem (U, j) (r ∘ (ce U).symm) :=
    respects_iff_of_equiv (ce U) (fun _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ _ => rfl) r
  by_cases hz : 0 < min j B.card
  · have hsub := D.isPlan.subset_of_mem hB
    obtain ⟨r, hr, hcap, hread⟩ := hb.extend
      (Plan.mem_gradedPlan.mpr ⟨hB, hz, min_le_right _ _⟩)
      (Plan.mem_gradedPlan.mpr ⟨D.isPlan.domain_mem, hz.trans_le (min_le_min_left j (Finset.card_le_card hsub)), min_le_right _ _⟩)
      ⟨hsub, min_le_min_left j (Finset.card_le_card hsub)⟩ ((hcr B (p ∘ ce B)).mpr hp) ((hcr A (q ∘ ce A)).mpr hq)
      (hγ.mono (min_le_left _ _)) (fun d => hag (ce B d))
    exact ⟨r ∘ (ce A).symm, (hcr A r).mp hr, fun d => hcap ((ce A).symm d), fun d => hread ((ce B).symm d)⟩
  · exact ⟨q, hq, fun _ => rfl, fun d => (hz ((D.grade_pos d.1).trans_le ((ce B).symm d).2.2)).elim⟩

section Root
variable {n J r : ℕ} {P : SemScheme (n + 1)} {C : SemScheme J}
  (F : SemScheme r) (fP : Fin r ↪ Fin (n + 1))
  (hvP : Finset.univ.image fP ∈ P.scheme.plan) (hP : P.restrictFace fP hvP = F)
  (fC : Fin r ↪ Fin J) (hvC : Finset.univ.image fC ∈ C.scheme.plan)
  (hC : C.restrictFace fC hvC = F)

abbrev rootMap (j : ℕ) := commonFace fP hvP hP fC hvC hC j

def literalKappa (c : Cell C.scheme) (hc : GradedLe (Finset.univ.image fC, r) (C.scheme.cell c)) :
    P.scheme.below (Finset.univ.image fP, r) → C.scheme.below (C.scheme.cell c) :=
  fun a => CellScheme.below.mono hc (rootMap F fP hvP hP fC hvC hC r a)

theorem literalKappa_lawful (c : Cell C.scheme) (hc : GradedLe (Finset.univ.image fC, r) (C.scheme.cell c))
    {s : C.scheme.below (C.scheme.cell c) → ExtOrd} (hs : RespectsSemanticsBelow C.rows (C.scheme.cell c) s) :
    RespectsSemanticsBelow P.rows (Finset.univ.image fP, r) (fun a => s (literalKappa F fP hvP hP fC hvC hC c hc a)) :=
  (commonFace_respects fP hvP hP fC hvC hC r _).mp (hs.mono hc)

structure RootAttachment (X : RelativeData C.scheme C.rows P.scheme P.rows) where
  root_eq : X.root = (Finset.univ.image fP, r)
  occurrence : ∀ a : P.scheme.below X.root, (X.κ a).1 = (rootMap F fP hvP hP fC hvC hC r ⟨a.1, root_eq ▸ a.2⟩).1

namespace RootAttachment
variable {F fP hvP hP fC hvC hC} {X : RelativeData C.scheme C.rows P.scheme P.rows}
  (R : RootAttachment F fP hvP hP fC hvC hC X)

private theorem donorIncl (j : ℕ) : GradedLe (Finset.univ.image fP, j) (Finset.univ, j) := ⟨Finset.subset_univ _, le_rfl⟩
private theorem privateIncl (j : ℕ) : GradedLe (Finset.univ.image fC, j) (Finset.univ, j) := ⟨Finset.subset_univ _, le_rfl⟩
local notation "e" => rootMap F fP hvP hP fC hvC hC

include R in
theorem grade (a : P.scheme.below X.root) : C.scheme.grade (X.κ a).1 = P.scheme.grade a.1 := by
  rw [R.occurrence a]; exact commonFace_grade ..

def full {j : ℕ} (a : P.scheme.below (Finset.univ.image fP, j)) : P.scheme.below X.root :=
  ⟨a.1, R.root_eq.symm ▸ show GradedLe (P.scheme.cell a.1) (Finset.univ.image fP, r) from
    ⟨a.2.1, by change P.scheme.grade a.1 ≤ r
               simpa only [Finset.card_image_of_injective _ fP.injective, Finset.card_univ, Fintype.card_fin] using
                 (P.scheme.grade_le_card_scope a.1).trans (Finset.card_le_card a.2.1)⟩⟩

theorem at_occurrence {j : ℕ} (a : P.scheme.below (Finset.univ.image fP, j)) : (e j a).1 = (X.κ (R.full a)).1 := by
  rw [R.occurrence]; exact commonFace_val_congr _ _ _ _ _ _ _ _ _ rfl

include R

private theorem replace_admitted {j : ℕ} (hj : j < X.req.N) {S : State C.scheme P.scheme} (hS : Admitted X j S)
    {u : C.scheme.below (Finset.univ, j) → ExtOrd} {v : P.scheme.below (Finset.univ, j) → ExtOrd}
    (hu : RespectsSemanticsBelow C.rows (Finset.univ, j) u) (hv : RespectsSemanticsBelow P.rows (Finset.univ, j) v)
    (he : ∀ a : P.scheme.below (Finset.univ.image fP, j),
      v (CellScheme.below.mono (donorIncl (fP := fP) j) a) = u (CellScheme.below.mono (privateIncl (fC := fC) j) (e j a))) :
    Admitted X j ⟨complete S.privateValues u, complete S.donorValues v⟩ where
  private_lawful := by simpa only [complete_present] using hu
  donor_lawful := by simpa only [complete_present] using hv
  visible f := match f with
    | .inl d => complete_visible S.privateValues (fun d => hS.visible (.inl d)) hu d
    | .inr d => complete_visible S.donorValues (fun d => hS.visible (.inr d)) hv d
  shared d := by
    change complete S.donorValues v d.1 = complete S.privateValues u (X.κ d).1
    by_cases hd : P.scheme.grade d.1 ≤ j
    · let a : P.scheme.below (Finset.univ.image fP, j) := ⟨d.1, (show GradedLe (P.scheme.cell d.1) (Finset.univ.image fP, r) from R.root_eq ▸ d.2).1, hd⟩
      exact (complete_present S.donorValues v (CellScheme.below.mono (donorIncl (fP := fP) j) a)).trans
        ((he a).trans ((complete_present S.privateValues u (CellScheme.below.mono (privateIncl (fC := fC) j) (e j a))).symm.trans
          (congrArg (complete S.privateValues u) (R.at_occurrence a))))
    · rw [complete_future S.donorValues v d.1 (not_le.mp hd),
        complete_future S.privateValues u (X.κ d).1 (by rw [R.grade]; exact not_le.mp hd)]
      exact hS.shared d
  correct hN := (not_le.mpr hj hN).elim

theorem private_all {j : ℕ} {S : State C.scheme P.scheme} (hS : Admitted X j S)
    {u : C.scheme.below (Finset.univ, j) → ExtOrd} (hu : RespectsSemanticsBelow C.rows (Finset.univ, j) u)
    {γ : ExtOrd} (hγ : SelfVis j γ) (hag : ∀ d, min (u d) γ = min (S.privateValues d.1) γ) :
    ∃ T : State C.scheme P.scheme, Admitted X j T ∧ (∀ d : C.scheme.below (Finset.univ, j), T.privateValues d.1 = u d) ∧ S.CapEq γ T := by
  by_cases hj : j < X.req.N
  · obtain ⟨v, hv, hcap, hread⟩ := extend_cutoff P.bountiful hvP
      ((commonFace_respects fP hvP hP fC hvC hC j _).mp (hu.mono (privateIncl (fC := fC) j))) hS.donor_lawful hγ fun a => by
        change min (S.donorValues a.1) γ = min (u (CellScheme.below.mono (privateIncl (fC := fC) j) (e j a))) γ
        rw [show S.donorValues a.1 = S.privateValues (e j a).1 from (hS.shared (R.full a)).trans (congrArg S.privateValues (R.at_occurrence a).symm)]
        exact (hag (CellScheme.below.mono (privateIncl (fC := fC) j) (e j a))).symm
    exact ⟨⟨complete S.privateValues u, complete S.donorValues v⟩, R.replace_admitted hj hS hu hv hread,
      complete_present S.privateValues u, fun f => match f with
        | .inl d => complete_caps S.privateValues hag d | .inr d => complete_caps S.donorValues hcap d⟩
  · have hNj : X.req.N ≤ j := not_lt.mp hj
    let u₀ := CellScheme.zeroAbove (fun d : C.scheme.below (Finset.univ, j) => S.privateValues d.1)
    have hcap0 (d : C.scheme.below (C.scheme.cell X.req.C)) : u₀ d.1 = S.privateValues d.1 :=
      CellScheme.zeroAbove_low _ (capAt X hNj d)
    have hall : X.Allowed u₀ S.donorValues :=
      ⟨hS.private_lawful.zeroAbove, hS.donor_lawful.toRespects fun d => ⟨Finset.subset_univ _, (X.grade_le d).trans hNj⟩,
       fun d => (hS.shared d).trans (hcap0 (X.κ d)).symm,
       fun hc => (funext hcap0 : X.req.sec u₀ = X.req.sec S.privateValues).symm ▸
         hS.correct hNj (fun d => (hcap0 d) ▸ hc d)⟩
    obtain ⟨v, hv, hvcap⟩ := X.relative_lift hall hu.zeroAbove (hγ.mono hNj) fun d => by
      dsimp only [u₀]
      by_cases hd : C.scheme.grade d ≤ j
      · exact (congrArg (min · γ) (CellScheme.zeroAbove_low u ⟨d, Finset.subset_univ _, hd⟩)).trans
          ((hag _).trans (congrArg (min · γ) (CellScheme.zeroAbove_low (fun d : C.scheme.below (Finset.univ, j) => S.privateValues d.1) ⟨d, Finset.subset_univ _, hd⟩)).symm)
      · rw [CellScheme.zeroAbove_high u hd, CellScheme.zeroAbove_high _ hd]
    let T : State C.scheme P.scheme := ⟨complete S.privateValues u, v⟩
    have hcapread (d : C.scheme.below (C.scheme.cell X.req.C)) : T.privateValues d.1 = CellScheme.zeroAbove u d.1 :=
      (complete_present S.privateValues u (capAt X hNj d)).trans (CellScheme.zeroAbove_low u (capAt X hNj d)).symm
    refine ⟨T, ⟨by simpa only [T, complete_present] using hu, hv.2.1.toBelow _,
      fun f => match f with
        | .inl d => complete_visible S.privateValues (fun d => hS.visible (.inl d)) hu d
        | .inr d => SelfVis.mono (hv.2.1.orderly d).symm (P.scheme.grade_pos d),
      fun d => (hv.2.2.1 d).trans (hcapread (X.κ d)).symm,
      fun _ hc => (funext hcapread : X.req.sec T.privateValues = X.req.sec (CellScheme.zeroAbove u)).symm ▸
        hv.2.2.2 (fun d => by rw [← hcapread d]; exact hc d)⟩,
      complete_present S.privateValues u,
      fun f => match f with | .inl d => complete_caps S.privateValues hag d | .inr d => hvcap d⟩

theorem donor_before {j : ℕ} (hj : j < X.req.N) {S : State C.scheme P.scheme} (hS : Admitted X j S)
    {v : P.scheme.below (Finset.univ, j) → ExtOrd} (hv : RespectsSemanticsBelow P.rows (Finset.univ, j) v)
    {γ : ExtOrd} (hγ : SelfVis j γ) (hag : ∀ d, min (v d) γ = min (S.donorValues d.1) γ) :
    ∃ T : State C.scheme P.scheme, Admitted X j T ∧ (∀ d : P.scheme.below (Finset.univ, j), T.donorValues d.1 = v d) ∧ S.CapEq γ T := by
  let p := fun a => v (CellScheme.below.mono (donorIncl (fP := fP) j) ((e j).symm a))
  have hlaw : RespectsSemanticsBelow C.rows (Finset.univ.image fC, j) p :=
    (commonFace_respects fP hvP hP fC hvC hC j p).mpr (by simpa only [p, Equiv.symm_apply_apply] using hv.mono (donorIncl (fP := fP) j))
  obtain ⟨u, hu, hcap, hread⟩ := extend_cutoff C.bountiful hvC hlaw hS.private_lawful hγ fun a => by
    have hs := hS.shared (R.full ((e j).symm a))
    rw [← R.at_occurrence ((e j).symm a), Equiv.apply_symm_apply] at hs
    change min (S.privateValues a.1) γ = min (p a) γ; rw [← hs]
    exact (hag (CellScheme.below.mono (donorIncl (fP := fP) j) ((e j).symm a))).symm
  exact ⟨⟨complete S.privateValues u, complete S.donorValues v⟩,
    R.replace_admitted hj hS hu hv (fun a => by simpa only [p, Equiv.symm_apply_apply] using (hread (e j a)).symm),
    complete_present S.donorValues v, fun f => match f with
      | .inl d => complete_caps S.privateValues hcap d | .inr d => complete_caps S.donorValues hag d⟩

theorem private_protected_all {j B : ℕ} (hj : 1 ≤ j) {S : State C.scheme P.scheme} (hS : Admitted X j S)
    (hcanon : S.profile ∈ CanonicalPairedProfiles.inventory (Field C.scheme P.scheme) j)
    {u : C.scheme.below (Finset.univ, j) → ExtOrd} (hu : RespectsSemanticsBelow C.rows (Finset.univ, j) u)
    (hag : ∀ d, min (u d) (grid j B) = min (S.privateValues d.1) (grid j B)) :
    ∃ T : State C.scheme P.scheme, Admitted X j T ∧ (∀ d : C.scheme.below (Finset.univ, j), T.privateValues d.1 = u d) ∧
      Nonempty (ProtectedRepair X S.profile T j B) := by
  obtain ⟨T, hT, hread, hcap⟩ := R.private_all hS hu (grid_visible j B) hag
  exact ⟨T, hT, hread, exists_protected_repair X hj hcanon hT fun f => (hcap f).symm⟩

theorem donor_protected_before {j B : ℕ} (hj : 1 ≤ j) (hN : j < X.req.N) {S : State C.scheme P.scheme} (hS : Admitted X j S)
    (hcanon : S.profile ∈ CanonicalPairedProfiles.inventory (Field C.scheme P.scheme) j)
    {v : P.scheme.below (Finset.univ, j) → ExtOrd} (hv : RespectsSemanticsBelow P.rows (Finset.univ, j) v)
    (hag : ∀ d, min (v d) (grid j B) = min (S.donorValues d.1) (grid j B)) :
    ∃ T : State C.scheme P.scheme, Admitted X j T ∧ (∀ d : P.scheme.below (Finset.univ, j), T.donorValues d.1 = v d) ∧
      Nonempty (ProtectedRepair X S.profile T j B) := by
  obtain ⟨T, hT, hread, hcap⟩ := R.donor_before hN hS hv (grid_visible j B) hag
  exact ⟨T, hT, hread, exists_protected_repair X hj hcanon hT fun f => (hcap f).symm⟩

theorem private_bottom_state {j : ℕ} {u : C.scheme.below (Finset.univ, j) → ExtOrd}
    (hu : RespectsSemanticsBelow C.rows (Finset.univ, j) u) :
    ∃ T : State C.scheme P.scheme, Admitted X j T ∧ ∀ d : C.scheme.below (Finset.univ, j), T.privateValues d.1 = u d :=
  let ⟨T, hT, hread, _⟩ := R.private_all (zero_admitted X j) hu (selfVis_bot j) (fun _ => by simp); ⟨T, hT, hread⟩

theorem donor_bottom_state {j : ℕ} (hN : j < X.req.N) {v : P.scheme.below (Finset.univ, j) → ExtOrd}
    (hv : RespectsSemanticsBelow P.rows (Finset.univ, j) v) :
    ∃ T : State C.scheme P.scheme, Admitted X j T ∧ ∀ d : P.scheme.below (Finset.univ, j), T.donorValues d.1 = v d :=
  let ⟨T, hT, hread, _⟩ := R.donor_before hN (zero_admitted X j) hv (selfVis_bot j) (fun _ => by simp); ⟨T, hT, hread⟩

end RootAttachment
end Root

theorem donor_grade_lt {m N : ℕ} (D : SemScheme m) (hm : m < N) (d : Cell D.scheme) : D.scheme.grade d < N :=
  ((D.scheme.grade_le_card_scope d).trans
    (by simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (D.scheme.scope d))).trans_lt hm

end
end VaughtConjecture.Knight.Growth
