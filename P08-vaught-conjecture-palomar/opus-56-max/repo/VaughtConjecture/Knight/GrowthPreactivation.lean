/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthFilteredRoot

/-! # Both growth fibres before activation

Only the original schemes are lifted. Every future coordinate of both complete
vectors remains literal, since the literal common-root maps preserve grades.
Bottom caps, top caps and top prescriptions require no separate positivity
argument. The activation relation is not weakened; it is inactive at this cutoff.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.Growth
open Transform Value ExtOrd AmalgamationPlan
noncomputable section

section Complete
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
  {sem : Semantics D} {j : ℕ} (u : Cell D → ExtOrd)
  {p : D.below (A, j) → ExtOrd}

theorem complete_lawful (hp : RespectsSemanticsBelow sem _ p) :
    RespectsSemanticsBelow sem (A, j) fun d => complete u p d.1 := by
  simp_all [complete_present]

theorem complete_visible (hu : ∀ d, SelfVis 1 (u d))
    (hp : RespectsSemanticsBelow sem _ p) (d) : SelfVis 1 (complete u p d) := by
  by_cases hd : D.grade d ≤ j
  · let e : D.below (A, j) := ⟨d, D.isPlan.subset_of_mem (D.scope_mem_plan d), hd⟩
    rw [complete_present u p e]
    have h : SelfVis .. := (hp.orderly e).symm
    exact h.mono (D.grade_pos d)
  grind [complete_future]

theorem complete_caps {γ} (h : ∀ d, min (p d) γ = min (u d.1) γ)
    (d) : min (complete u p d) γ = min (u d) γ := by
  by_cases hd : D.grade d ≤ j
  · let e : D.below (A, j) := ⟨d, D.isPlan.subset_of_mem (D.scope_mem_plan d), hd⟩
    rw [complete_present u p e]
    grind
  grind [complete_future]
end Complete

variable {n J r : ℕ} {P : SemScheme (n + 1)} {C : SemScheme J}
  {F : SemScheme r} {fP : Fin r ↪ Fin (n + 1)}
  {hvP : Finset.univ.image fP ∈ P.scheme.plan} {hP : P.restrictFace fP hvP = F}
  {fC : Fin r ↪ Fin J} {hvC : Finset.univ.image fC ∈ C.scheme.plan}
  {hC : C.restrictFace fC hvC = F}
  {X : RelativeData C.scheme C.rows P.scheme P.rows}
  (R : RootAttachment F fP hvP hP fC hvC hC X)

namespace RootAttachment

theorem privateIncl (j) : GradedLe (Finset.univ.image fC, j) (Finset.univ, j) :=
  ⟨Finset.subset_univ _, le_rfl⟩
theorem donorIncl (j) : GradedLe (Finset.univ.image fP, j) (Finset.univ, j) :=
  ⟨Finset.subset_univ _, le_rfl⟩

local notation "aP" => donorIncl (fP := fP)
local notation "aC" => privateIncl (fC := fC)
local notation "e" => rootMap F fP hvP hP fC hvC hC

include R in
theorem shared_at {S j} (hS : Admitted X j S)
    (a) :
    S.donorValues a.1 = S.privateValues (e j a).1 := by
  rw [R.at_occurrence]
  exact hS.shared (R.full a)

def replace {j} (S : State C.scheme P.scheme)
    (u : C.scheme.below (Finset.univ, j) → ExtOrd)
    (v : P.scheme.below (Finset.univ, j) → ExtOrd) : State C.scheme P.scheme :=
  ⟨complete S.privateValues u, complete S.donorValues v⟩

include R

theorem replace_shared {j S} (hS : Admitted X j S)
    (u v)
    (he : ∀ a : P.scheme.below _,
      v (a.mono (aP j)) = u (CellScheme.below.mono (aC j) (e j a))) :
    ∀ d : P.scheme.below X.root,
      (replace S u v).donorValues d.1 = (replace S u v).privateValues (X.κ d).1 := by
  intro d
  by_cases hd : P.scheme.grade d.1 ≤ j
  · let a := R.filtered d hd
    exact (complete_present S.donorValues v _).trans
      ((he a).trans ((complete_present S.privateValues u
        _).symm.trans
        (congrArg _ (R.at_occurrence a))))
  change complete S.donorValues v d.1 = complete S.privateValues u _
  rw [complete_future S.donorValues v d.1 (not_le.mp hd),
    complete_future S.privateValues u _ (by grind [R.grade])]
  exact hS.shared d

theorem replace_admitted {j} (hj : j < X.req.N) {S}
    (hS : Admitted X j S)
    {u v}
    (hu : RespectsSemanticsBelow C.rows _ u)
    (hv : RespectsSemanticsBelow P.rows _ v)
    (he : ∀ a : P.scheme.below _,
      v (a.mono (aP j)) = u (CellScheme.below.mono (aC j) (e j a))) :
    Admitted X j (replace S u v) where
  private_lawful := complete_lawful _ hu
  donor_lawful := complete_lawful _ hv
  visible f := by
    cases f with
    | inl d => exact complete_visible S.privateValues (fun d => hS.visible (.inl d)) hu d
    | inr d => exact complete_visible S.donorValues (fun d => hS.visible (.inr d)) hv d
  shared := R.replace_shared hS u v he
  correct hN := by omega

/-- Private pre-activation fibre: literal prescription, all complete caps,
and literal future fields on both sides. -/
theorem private_before {j} (hj : j < X.req.N) {S}
    (hS : Admitted X j S) {u}
    (hu : RespectsSemanticsBelow C.rows _ u)
    {γ} (hγ : SelfVis j γ)
    (hag : ∀ d, min (u d) γ = min (S.privateValues d.1) γ) :
    ∃ T : State C.scheme P.scheme, Admitted X j T ∧
      (∀ d : C.scheme.below (Finset.univ, j), T.privateValues d.1 = u d) ∧
      S.CapEq γ T ∧
      (∀ d, j < C.scheme.grade d → T.privateValues d = S.privateValues d) ∧
      ∀ d, j < P.scheme.grade d → T.donorValues d = S.donorValues d := by
  obtain ⟨v, hv, hcap, hread⟩ := extend_cutoff P.bountiful hvP ((rootMap_lawful F fP hvP hP fC hvC hC j _).mp (hu.mono (aC j))) hS.donor_lawful hγ
    (fun a => by
      change min (S.donorValues a.1) γ = min _ γ
      rw [R.shared_at hS a]
      grind [CellScheme.below.mono])
  refine ⟨replace S u v, R.replace_admitted hj hS hu hv hread,
    complete_present S.privateValues u, ?_, complete_future S.privateValues u,
    complete_future S.donorValues v⟩
  intro f
  cases f with
  | inl d => exact complete_caps S.privateValues hag d
  | inr d => exact complete_caps S.donorValues hcap d

/-- Donor pre-activation fibre uses private bountifulness through the inverse
literal root map. This is not an exchange of the active request relation. -/
theorem donor_before {j} (hj : j < X.req.N) {S}
    (hS : Admitted X j S) {v}
    (hv : RespectsSemanticsBelow P.rows _ v)
    {γ} (hγ : SelfVis j γ)
    (hag : ∀ d, min (v d) γ = min (S.donorValues d.1) γ) :
    ∃ T : State C.scheme P.scheme, Admitted X j T ∧
      (∀ d : P.scheme.below (Finset.univ, j), T.donorValues d.1 = v d) ∧
      S.CapEq γ T ∧
      (∀ d, j < C.scheme.grade d → T.privateValues d = S.privateValues d) ∧
      ∀ d, j < P.scheme.grade d → T.donorValues d = S.donorValues d := by
  let p := fun a => v (CellScheme.below.mono (aP j) ((e j).symm a))
  obtain ⟨u, hu, hcap, hread⟩ := extend_cutoff C.bountiful hvC (by
    apply (rootMap_lawful F fP hvP hP fC hvC hC j p).mpr
    simpa [p, Equiv.symm_apply_apply] using hv.mono _) hS.private_lawful hγ
    fun a => by
      have hs := R.shared_at hS ((e j).symm a)
      grind [CellScheme.below.mono]
  have he (a ) :
      v (a.mono (aP j)) = u (CellScheme.below.mono (aC j) (e j a)) := by
    grind
  refine ⟨replace S u v, R.replace_admitted hj hS hu hv he,
    complete_present S.donorValues v, ?_, complete_future S.privateValues u,
    complete_future S.donorValues v⟩
  intro f
  cases f with
  | inl d => exact complete_caps S.privateValues hcap d
  | inr d => exact complete_caps S.donorValues hag d

end RootAttachment
end
end VaughtConjecture.Knight.Growth
