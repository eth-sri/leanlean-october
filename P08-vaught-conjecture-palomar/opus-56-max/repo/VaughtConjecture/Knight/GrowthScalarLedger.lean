/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthPreactivation
public import VaughtConjecture.Knight.GrowthCompleteFields
public import VaughtConjecture.Knight.CappedDonorSource
public import VaughtConjecture.Knight.PairedSlotIncoming
public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.CappedDonorLowHighNormalization
public import VaughtConjecture.Knight.CanonicalPairedInverse
public import VaughtConjecture.Knight.PairedSlotComparison
public import VaughtConjecture.Knight.RowReadback

/-! # Required original-face growth scalar repairs at every cutoff

Private prescriptions repair at every cutoff. Donor prescriptions at a valid
donor grade repair before activation; strict donor arity below activation
excludes the remaining active same-grade owner case. This is not an assertion
that every arbitrary donor replacement above activation preserves the relation.
No physical lifting or renderer lawfulness is asserted.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.Growth
open Transform Value ExtOrd AmalgamationPlan CanonicalPairedInverse
noncomputable section

variable {n J r : ℕ} {P : SemScheme (n + 1)} {C : SemScheme J}
  {F : SemScheme r} {fP : Fin r ↪ Fin (n + 1)}
  {hvP : Finset.univ.image fP ∈ P.scheme.plan} {hP : P.restrictFace fP hvP = F}
  {fC : Fin r ↪ Fin J} {hvC : Finset.univ.image fC ∈ C.scheme.plan}
  {hC : C.restrictFace fC hvC = F}
  {X : RelativeData C.scheme C.rows P.scheme P.rows}
  (R : RootAttachment F fP hvP hP fC hvC hC X)

namespace RootAttachment
include R

/-- All-cutoff private scalar repair. Future fields on both sides stay literal;
after activation the donor future receipt is vacuous by the actual grade bound. -/
theorem private_all {j S} (hS : Admitted X j S)
    {u}
    (hu : RespectsSemanticsBelow C.rows _ u)
    {γ} (hγ : SelfVis j γ)
    (hag : ∀ d, min (u d) γ = min (S.privateValues d.1) γ) :
    ∃ T : State C.scheme P.scheme, Admitted X j T ∧
      (∀ d : C.scheme.below (Finset.univ, j), T.privateValues d.1 = u d) ∧
      S.CapEq γ T ∧
      (∀ d, j < C.scheme.grade d → T.privateValues d = S.privateValues d) ∧
      ∀ d, j < P.scheme.grade d → T.donorValues d = S.donorValues d := by
  by_cases hj : j < X.req.N
  · exact R.private_before hj hS hu hγ hag
  obtain ⟨T, hT, hread, hcap, hfuture⟩ := private_repair X (not_lt.mp hj) hS hu hγ hag
  exact ⟨T, hT, hread, hcap, hfuture,
    fun d hd => (not_lt.mpr ((X.grade_le d).trans (not_lt.mp hj)) hd).elim⟩

end RootAttachment

end
end VaughtConjecture.Knight.Growth
