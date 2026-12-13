/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthScalarLedger
public import VaughtConjecture.Knight.WholeDonorBoundary
public import VaughtConjecture.Knight.RelativeLadderRankRendering
public import VaughtConjecture.Knight.ReceivingCatalogueRanks
public import VaughtConjecture.Knight.ReceivingRankLift
public import VaughtConjecture.Knight.RecursiveRungRendering
public import VaughtConjecture.Knight.PaddedLadder

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd AmalgamationPlan Growth RelativeLadderLayer

noncomputable section

namespace GrowthOrderedBase

private theorem faceMap_eq {m n : ℕ} (D : SemScheme n) (F : SemScheme m)
    (f : Fin m ↪ Fin n) (hv : Finset.univ.image f ∈ D.scheme.plan) (hf : D.restrictFace f hv = F) (d : Cell F.scheme) :
    WholeDonorBoundary.faceMap D F f hv hf d = CellScheme.restrictFace.toCell D.scheme f hv (SemScheme.castCell hf.symm d) := by
  subst F; rfl

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight X)

def field (d : Cell I.boundary) : Field I.right.scheme I.left.scheme :=
  match (OrderedFaceBoundary.enumeration I.leftScheme I.rightScheme I.shared).symm d with
  | .inl c => .inr c
  | .inr c => .inl c.1

theorem field_read (S : State I.right.scheme I.left.scheme) (d : Cell I.boundary) :
    S.profile (field I d) = I.paste S.donorValues S.privateValues d := by
  unfold field WholeDonorBoundary.Input.paste OrderedFaceBoundary.paste
  dsimp [Function.comp]
  cases (OrderedFaceBoundary.enumeration I.leftScheme I.rightScheme I.shared).symm d <;> rfl

include T in
theorem shared {j : ℕ} {S : State I.right.scheme I.left.scheme} (hs : Admitted X j S) (d : Cell I.common.scheme) :
    S.donorValues (I.shared.f d) = S.privateValues (I.shared.g d) := by
  let d' : I.common.scheme.below (Finset.univ, m) :=
    ⟨d, Finset.subset_univ _, (I.common.scheme.grade_le_card_scope d).trans (by simpa using Finset.card_le_univ (I.common.scheme.scope d))⟩
  let a : I.left.scheme.below (Finset.univ.image I.commonLeft, m) :=
    CappedDonor.bP I.commonLeft I.visibleLeft m (CappedDonor.castBelow I.faceLeft.symm (Finset.univ, m) d')
  have ha : a.1 = I.shared.f d := by
    change CellScheme.restrictFace.toCell _ _ _ (CappedDonor.castBelow I.faceLeft.symm (Finset.univ, m) _).1 = _
    erw [CappedDonor.castBelow_val]; exact (faceMap_eq _ _ _ _ _ d).symm
  have hb : (rootMap I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight m a).1 = I.shared.g d := by
    erw [CappedDonor.commonFace_apply, Equiv.symm_apply_apply, CappedDonor.castBelow_castBelow_symm]
    change CellScheme.restrictFace.toCell _ _ _ (CappedDonor.castBelow I.faceRight.symm (Finset.univ, m) _).1 = _
    erw [CappedDonor.castBelow_val]; exact (faceMap_eq _ _ _ _ _ d).symm
  have he := hs.shared (T.full a)
  change S.donorValues a.1 = S.privateValues (X.κ (T.full a)).1 at he
  rwa [← T.at_occurrence a, ha, hb] at he

theorem field_donor (S : State I.right.scheme I.left.scheme) (d : Cell I.left.scheme) :
    S.profile (field I (I.leftFace.map d)) = S.donorValues d :=
  (field_read I S _).trans (I.paste_left _ _ d)

include T in
theorem field_private {j : ℕ} {S : State I.right.scheme I.left.scheme} (hs : Admitted X j S) (d : Cell I.right.scheme) :
    S.profile (field I (I.rightFace.map d)) = S.privateValues d :=
  (field_read I S _).trans (I.paste_right _ _ (shared I X T hs) d)

theorem proper (hB : B ⊂ A) (hC : C ⊂ A) (d : Cell I.boundary) : I.boundary.scope d ≠ A := by
  rcases OrderedFaceBoundary.covered I.leftScheme I.rightScheme I.shared R I.isPlan I.leftPlan_le I.rightPlan_le d with
    ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have hs := I.leftScheme.isPlan.subset_of_mem (I.leftScheme.scope_mem_plan c)
    exact fun he => hB.not_ge (((congrArg Prod.fst (I.leftFace.index c)).symm.trans he) ▸ hs)
  · have hs := I.rightScheme.isPlan.subset_of_mem (I.rightScheme.scope_mem_plan c)
    exact fun he => hC.not_ge (((congrArg Prod.fst (I.rightFace.index c)).symm.trans he) ▸ hs)

instance : Fintype (Catalogue X 1) := Fintype.ofFinite _
abbrev fields (a : Catalogue X 1) := a.val

end GrowthOrderedBase

namespace GrowthHigherSources
open GrowthOrderedBase

section Catalogue
variable {ιA ιQ : Type*} [DecidableEq ιA] [DecidableEq ιQ]
  {A : Finset ιA} {Q : Finset ιQ} {DA : CellScheme A} {DQ : CellScheme Q}
  {semA : Semantics DA} {semQ : Semantics DQ} (X : RelativeData DA semA DQ semQ)

instance (j : ℕ) : Fintype (Catalogue X j) := Fintype.ofFinite _
abbrev fields (j : ℕ) (a : Catalogue X j) : Field DA DQ → ExtOrd := a.val
theorem anchor_proper {j : ℕ} (a : Catalogue X j) (f : Field DA DQ) : fields X j a f ≠ ⊤ := a.property.1.2 f
theorem anchor_bound {j : ℕ} (a : Catalogue X j) (f : Field DA DQ) :
    fields X j a f ≤ CanonicalFieldLayer.ceiling j (Field DA DQ) :=
  (CanonicalPairedProfiles.inventory_bound _ _ a.property.1 f).trans (ofOrd_le_ofOrd.mpr (add_le_add (by gcongr; omega) le_rfl))
def state {j : ℕ} (a : Catalogue X j) : State DA DQ := State.ofProfile a.val
theorem state_admitted {j : ℕ} (a : Catalogue X j) : Admitted X j (state X a) := by
  obtain ⟨S, hS, he⟩ := a.property.2
  have hs : state X a = S := State.profile_injective ((State.profile_ofProfile a.val).trans he.symm)
  exact hs.symm ▸ hS
theorem state_profile {j : ℕ} (a : Catalogue X j) : (state X a).profile = fields X j a := State.profile_ofProfile a.val
theorem state_proper {j : ℕ} (a : Catalogue X j) (f : Field DA DQ) : (state X a).profile f ≠ ⊤ :=
  (state_profile X a).symm ▸ anchor_proper X a f
def normalized {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (S : State DA DQ) (hs : Admitted X j S) (hp : ∀ f, S.profile f ≠ ⊤) :
    Catalogue X i := normalizedMember X hi (hs.down X hij) hp
theorem normalized_fields {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (S : State DA DQ) (hs : Admitted X j S) (hp : ∀ f, S.profile f ≠ ⊤) :
    fields X i (normalized X hi hij S hs hp) = PairedSlotEncoding.normalize i S.profile :=
  funext (State.profile_normalize i S)
end Catalogue

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight X)

include T in
theorem boundary_lawful_at {j : ℕ} {S : State I.right.scheme I.left.scheme} (hs : Admitted X j S) :
    RespectsSemanticsBelow I.rows (A, j) (fun d => S.profile (field I d.1)) := by
  let u := CellScheme.zeroAbove (fun d : I.left.scheme.below (Finset.univ, j) => S.donorValues d.1)
  let v := CellScheme.zeroAbove (fun d : I.right.scheme.below (Finset.univ, j) => S.privateValues d.1)
  have hshared (i : Cell I.common.scheme) : u (I.shared.f i) = v (I.shared.g i) := by
    have hg : I.left.scheme.grade (I.shared.f i) = I.right.scheme.grade (I.shared.g i) :=
      congrArg (fun x : Finset ι × ℕ => x.2) (I.shared.shared i)
    by_cases hd : I.left.scheme.grade (I.shared.f i) ≤ j
    · have he : I.right.scheme.grade (I.shared.g i) ≤ j := hg ▸ hd
      rw [show u (I.shared.f i) = S.donorValues (I.shared.f i) from CellScheme.zeroAbove_low _ ⟨_, Finset.subset_univ _, hd⟩,
        show v (I.shared.g i) = S.privateValues (I.shared.g i) from CellScheme.zeroAbove_low _ ⟨_, Finset.subset_univ _, he⟩]
      exact shared I X T hs i
    · exact (CellScheme.zeroAbove_high _ hd).trans (CellScheme.zeroAbove_high _ (hg ▸ hd)).symm
  have he : (fun d : I.boundary.below (A, j) => S.profile (field I d.1)) = fun d => I.paste u v d.1 := by
    funext d; rw [field_read]
    rcases OrderedFaceBoundary.covered I.leftScheme I.rightScheme I.shared R I.isPlan I.leftPlan_le I.rightPlan_le d.1 with
      ⟨c, hc⟩ | ⟨c, hc⟩
    · have hg : I.left.scheme.grade c ≤ j := by have hi := d.2.2; rw [← hc] at hi; exact (congrArg Prod.snd (I.leftFace.index c)).ge.trans hi
      rw [← hc]
      exact (I.paste_left _ _ c).trans ((CellScheme.zeroAbove_low (fun d : I.left.scheme.below (Finset.univ, j) => S.donorValues d.1)
        ⟨c, Finset.subset_univ _, hg⟩).symm.trans (I.paste_left u v c).symm)
    · have hg : I.right.scheme.grade c ≤ j := by have hi := d.2.2; rw [← hc] at hi; exact (congrArg Prod.snd (I.rightFace.index c)).ge.trans hi
      rw [← hc]
      exact (I.paste_right _ _ (shared I X T hs) c).trans ((CellScheme.zeroAbove_low (fun d : I.right.scheme.below (Finset.univ, j) => S.privateValues d.1)
        ⟨c, Finset.subset_univ _, hg⟩).symm.trans (I.paste_right u v hshared c).symm)
  exact he ▸ (I.paste_respects hs.donor_lawful.zeroAbove hs.private_lawful.zeroAbove hshared).toBelow (A, j)

include T in
theorem anchor_lawful_at {j : ℕ} (a : Catalogue X j) :
    RespectsSemanticsBelow I.rows (A, j) (fun d => fields X j a (field I d.1)) := by
  obtain ⟨S, hs, he⟩ := a.property.2
  change RespectsSemanticsBelow I.rows (A, j) (fun d => a.val (field I d.1))
  rw [← he]; exact boundary_lawful_at I X T hs

end GrowthHigherSources

namespace GrowthOrderedBase
open GrowthHigherSources CappedDonor.Ref CanonicalPairedInverse LadderScalarRendering ReceivingCatalogueRanks

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight X)
  (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)

include T in
theorem anchor_lawful (a : Catalogue X 1) : RespectsSemanticsBelow I.rows (A, 1) (fun d => a.val (field I d.1)) :=
  anchor_lawful_at I X T a

abbrev scheme := carrier I.boundary hA (X := Field I.right.scheme I.left.scheme) (Q := Catalogue X 1)
abbrev semantics := rows I.boundary I.rows hA (field I) (GrowthOrderedBase.fields I X) (proper I hB hC)

def privateIncl (d : I.right.scheme.below (Finset.univ, 1)) : I.boundary.below (A, 1) :=
  ⟨I.rightFace.map d.1, I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan _),
    (congrArg Prod.snd (I.rightFace.index d.1)).le.trans d.2.2⟩

def donorIncl (d : I.left.scheme.below (Finset.univ, 1)) : I.boundary.below (A, 1) :=
  ⟨I.leftFace.map d.1, I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan _),
    (congrArg Prod.snd (I.leftFace.index d.1)).le.trans d.2.2⟩

def oldAt (d : I.boundary.below (A, 1)) : (scheme I X hA).below (A, 1) :=
  ⟨old I.boundary hA d.1, by rw [old_index]; exact d.2⟩
abbrev privateAt (d : I.right.scheme.below (Finset.univ, 1)) := oldAt I X hA (privateIncl I d)
abbrev donorAt (d : I.left.scheme.below (Finset.univ, 1)) := oldAt I X hA (donorIncl I d)

include T in
private theorem side_lift {r : ℕ} {E : SemScheme r}
    (incl : E.scheme.below (Finset.univ, 1) → I.boundary.below (A, 1))
    (toField : Cell E.scheme → Field I.right.scheme I.left.scheme)
    (sideVal : State I.right.scheme I.left.scheme → Cell E.scheme → ExtOrd)
    (hlaw : ∀ {S}, Admitted X 1 S → RespectsSemanticsBelow E.rows (Finset.univ, 1) (fun d => sideVal S d.1))
    (hread : ∀ {S}, Admitted X 1 S → ∀ d : E.scheme.below (Finset.univ, 1), S.profile (field I (incl d).1) = sideVal S d.1)
    (heq : ∀ S d, S.profile (toField d) = sideVal S d)
    (hbot : ∀ {p : E.scheme.below (Finset.univ, 1) → ExtOrd}, RespectsSemanticsBelow E.rows (Finset.univ, 1) p →
      ∃ S, Admitted X 1 S ∧ ∀ d, sideVal S d.1 = p d)
    (hprot : ∀ {S : State I.right.scheme I.left.scheme}, Admitted X 1 S →
      S.profile ∈ CanonicalPairedProfiles.inventory (Field I.right.scheme I.left.scheme) 1 →
      ∀ (B : ℕ) {v : E.scheme.below (Finset.univ, 1) → ExtOrd}, RespectsSemanticsBelow E.rows (Finset.univ, 1) v →
        (∀ d, min (v d) (grid 1 B) = min (sideVal S d.1) (grid 1 B)) →
        ∃ U, Admitted X 1 U ∧ (∀ d, sideVal U d.1 = v d) ∧ Nonempty (ProtectedRepair X S.profile U 1 B))
    {p : E.scheme.below (Finset.univ, 1) → ExtOrd} {q : (scheme I X hA).below (A, 1) → ExtOrd}
    (hp : RespectsSemanticsBelow E.rows (Finset.univ, 1) p)
    (hq : RespectsSemanticsBelow (semantics I X hA hB hC) (A, 1) q)
    {γ : ExtOrd} (hγ : SelfVis 1 γ) (hag : ∀ d, min (q (oldAt I X hA (incl d))) γ = min (p d) γ) :
    ∃ w, RespectsSemanticsBelow (semantics I X hA hB hC) (A, 1) w ∧
      (∀ d, w (oldAt I X hA (incl d)) = p d) ∧ ∀ d, min (w d) γ = min (q d) γ := by
  by_cases hz : γ = ⊥
  · obtain ⟨S, hs, he⟩ := hbot hp
    let l := freshFloor S.profile 0
    have hl : limitPart l = l := limitPart_omega0_mul _
    let β : ExtOrd := ofOrd (l + (1 : ℕ))
    have hv : SelfVis 1 β := selfVis_ofOrd_iff.mpr (by have h := finitePart_limitPart_add_nat l 1; rw [hl] at h; exact h.ge)
    let S₀ := S.map (fun x => min x β)
    have hs₀ : Admitted X 1 S₀ := hs.map X (capWitness hv (ofOrd_ne_bot _)) le_rfl (capWitness_reflects_bottom (ofOrd_ne_bot _))
    have hpr (d) : S₀.profile d ≠ ⊤ := by rw [State.profile_map]; exact fun h => ofOrd_ne_top _ (min_eq_top.mp h).2
    have hc := collapseBlock_witness 1 hl
    have hS₀p : S₀.profile = fun d => min (S.profile d) β := funext (State.profile_map _ S)
    let a : Catalogue X 1 := ⟨(S₀.normalize 1).profile, normalize_inventory 1 hpr, S₀.normalize 1, normalize_admitted X le_rfl hs₀, rfl⟩
    have ha (d) : fieldRank a.val d = fieldRank S.profile d := by
      change fieldRank (S₀.normalize 1).profile d = _
      rw [show (S₀.normalize 1).profile = PairedSlotEncoding.normalize 1 S₀.profile from funext (State.profile_normalize 1 S₀),
        fieldRank_normalize 1 S₀.profile hpr d, hS₀p]
      exact fieldRank_of_leftInverse S.profile (fun _ _ h => min_le_min_right _ h) hc.mono (min_bot_left _) hc.bot
        (fun e => collapseBlock_min (ofOrd_le_ofOrd.mpr le_self_add) (profile_lt_freshFloor S.profile 0 e)) d
    exact ⟨fun d => renderWith I.boundary hA (field I) (GrowthOrderedBase.fields I X) a S.profile ⊤ d.1,
      renderWith_respects I.boundary I.rows hA (field I) (GrowthOrderedBase.fields I X) (proper I hB hC) a S.profile ha
        (fun _ => le_top) hs.visible (extVisibilityReplace_top 1 1) (boundary_lawful_at I X T hs),
      fun d => (renderWith_old I.boundary hA (field I) (GrowthOrderedBase.fields I X) a S.profile ⊤ ha (incl d).1).trans
        ((hread hs d).trans (he d)),
      fun _ => by simp only [hz, min_bot_right]⟩
  · exact ReceivingRankLift.exists_ladder_positive_lift I.boundary I.rows hA (field I) (GrowthOrderedBase.fields I X)
      (proper I hB hC) (zeroMember X 1 le_rfl) (fun a => a.property.1)
      (fun a x => by obtain ⟨S, hS, he⟩ := a.property.2; change SelfVis 1 (a.val x); rw [← he]; exact hS.visible x)
      (anchor_lawful I X T) E.rows le_rfl incl toField
      (fun a d => by obtain ⟨S, hs, he⟩ := a.property.2; change a.val _ = a.val _; rw [← he, hread hs d, heq S d.1])
      (fun a => by obtain ⟨S, hS, he⟩ := a.property.2; exact (funext fun d : E.scheme.below (Finset.univ, 1) => (congrFun he _).symm.trans (heq S d.1)) ▸ hlaw hS)
      (fun a B p' hp' hcap => by
        obtain ⟨S, hS, heS⟩ := a.property.2
        obtain ⟨U, _, hU, ⟨r⟩⟩ := hprot hS (heS.symm ▸ a.property.1) B hp'
          (fun d => (hcap d).trans (by change min (a.val (toField d.1)) _ = _; rw [← heS, heq S d.1]))
        exact ⟨⟨r.encoded.profile, r.canonical, r.encoded, r.admitted, rfl⟩, r.decoder, r.witness,
          fun d => (r.readback (toField d.1)).trans ((heq U d.1).trans (hU d)),
          fun f => (congrArg (fun z => min (z f) _) heS).symm.trans (r.prefix_eq f).symm⟩)
      hp hq hγ (bot_lt_iff_ne_bot.mpr hz) hag

include T in
theorem private_lift {p : I.right.scheme.below (Finset.univ, 1) → ExtOrd} {q : (scheme I X hA).below (A, 1) → ExtOrd}
    (hp : RespectsSemanticsBelow I.right.rows (Finset.univ, 1) p) (hq : RespectsSemanticsBelow (semantics I X hA hB hC) (A, 1) q)
    {γ : ExtOrd} (hγ : SelfVis 1 γ) (hag : ∀ d, min (q (privateAt I X hA d)) γ = min (p d) γ) :
    ∃ w, RespectsSemanticsBelow (semantics I X hA hB hC) (A, 1) w ∧
      (∀ d, w (privateAt I X hA d) = p d) ∧ ∀ d, min (w d) γ = min (q d) γ :=
  side_lift I X T hA hB hC (privateIncl I) .inl State.privateValues (fun hS => hS.private_lawful)
    (fun hS d => field_private I X T hS d.1) (fun _ _ => rfl) (fun hp => T.private_bottom_state hp)
    (fun {_} hS hcanon _ {_} hv hcap => T.private_protected_all le_rfl hS hcanon hv hcap) hp hq hγ hag

include T in
theorem donor_lift_of_arity (hsmall : n + 1 < X.req.N) {p : I.left.scheme.below (Finset.univ, 1) → ExtOrd}
    {q : (scheme I X hA).below (A, 1) → ExtOrd} (hp : RespectsSemanticsBelow I.left.rows (Finset.univ, 1) p)
    (hq : RespectsSemanticsBelow (semantics I X hA hB hC) (A, 1) q) {γ : ExtOrd} (hγ : SelfVis 1 γ)
    (hag : ∀ d, min (q (donorAt I X hA d)) γ = min (p d) γ) :
    ∃ w, RespectsSemanticsBelow (semantics I X hA hB hC) (A, 1) w ∧
      (∀ d, w (donorAt I X hA d) = p d) ∧ ∀ d, min (w d) γ = min (q d) γ :=
  side_lift I X T hA hB hC (donorIncl I) .inr State.donorValues (fun hS => hS.donor_lawful)
    (fun _ d => field_donor I _ d.1) (fun _ _ => rfl)
    (fun hp => T.donor_bottom_state ((Nat.succ_le_succ (Nat.zero_le n)).trans_lt hsmall) hp)
    (fun {_} hS hcanon _ {_} hv hcap => T.donor_protected_before le_rfl ((Nat.succ_le_succ (Nat.zero_le n)).trans_lt hsmall) hS hcanon hv hcap)
    hp hq hγ hag

end GrowthOrderedBase

namespace GrowthPaddedSuccessor
open GrowthOrderedBase GrowthHigherSources SourcePrefixRows PairedSlotComparison

section Anchors
variable {ιA ιQ : Type*} [DecidableEq ιA] [DecidableEq ιQ]
  {A : Finset ιA} {Q : Finset ιQ} {DA : CellScheme A} {DQ : CellScheme Q}
  {semA : Semantics DA} {semQ : Semantics DQ} (X : RelativeData DA semA DQ semQ)

def baseAnchor (a : Catalogue X 2) : Catalogue X 1 :=
  normalized X (by decide) (by decide : 1 ≤ 2) (state X a) (state_admitted X a) (state_proper X a)

theorem baseAnchor_ranks (a : Catalogue X 2) (d : Field DA DQ) :
    RelativeLadderLayer.ranks (fields X 1) (baseAnchor X a) d = LadderScalarRendering.fieldRank (fields X 2 a) d := by
  change LadderScalarRendering.fieldRank (fields X 1 (baseAnchor X a)) d = _
  rw [baseAnchor, normalized_fields, state_profile]
  exact ReceivingCatalogueRanks.fieldRank_normalize 1 a.val a.property.1.2 d
end Anchors

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight X)
  (hA : 2 ≤ A.card) (hB : B ⊂ A) (hC : C ⊂ A)

include I X T hA hB hC in
abbrev ctx : PaddedLadder.Ctx A where
  D := I.boundary
  sem := I.rows
  hcons := I.consistent
  hproper := proper I hB hC
  hA := hA
  Fld := Field I.right.scheme I.left.scheme
  fintypeFld := inferInstance
  field := field I
  State := State I.right.scheme I.left.scheme
  profile := State.profile
  Adm := Admitted X
  Anchor := Catalogue X
  fintypeAnchor _ := inferInstance
  fields := fields X
  anchor_inv _ a := a.property.1
  anchor_state _ a := state X a
  anchor_state_adm _ a := state_admitted X a
  anchor_state_prof _ a := state_profile X a
  normAnchor hk hkj S hS hp := normalized X hk hkj S hS hp
  normAnchor_fields hk hkj S hS hp := normalized_fields X hk hkj S hS hp
  profile_vis_one := fun _ _ hS => hS.visible
  boundary_lawful _ _ hS := boundary_lawful_at I X T hS

abbrev input := (ctx I X T hA hB hC).input
abbrev carrier := (ctx I X T hA hB hC).carrier
abbrev rows := (ctx I X T hA hB hC).rows
abbrev source := (ctx I X T hA hB hC).source
abbrev old := (ctx I X T hA hB hC).old
abbrev leaf (a : Catalogue X 2) := (ctx I X T hA hB hC).leaf a
abbrev original (d : Cell I.boundary) := (ctx I X T hA hB hC).original d
abbrev cell_cases := (ctx I X T hA hB hC).cell_cases
abbrev leaf_index := (ctx I X T hA hB hC).leaf_index
abbrev original_index := (ctx I X T hA hB hC).original_index
abbrev consistent := (ctx I X T hA hB hC).consistent
abbrev source_lawful := (ctx I X T hA hB hC).source_lawful
abbrev inherited_row := (ctx I X T hA hB hC).inherited_row
theorem original_readback (a : Catalogue X 2) (d : Cell I.boundary) :
    source I X T hA hB hC a (original I X T hA hB hC d) = fields X 2 a (field I d) :=
  (ctx I X T hA hB hC).original_readback a d
abbrev source_ceiling := (ctx I X T hA hB hC).source_ceiling
abbrev source_prefix := (ctx I X T hA hB hC).source_prefix
abbrev source_supported := (ctx I X T hA hB hC).source_supported
abbrev leaf_row := (ctx I X T hA hB hC).leaf_row
abbrev source_leaf := (ctx I X T hA hB hC).source_leaf

end GrowthPaddedSuccessor

end
end VaughtConjecture.Knight
