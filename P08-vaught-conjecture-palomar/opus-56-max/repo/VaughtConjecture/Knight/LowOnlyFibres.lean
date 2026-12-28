/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlyDonorFibre

/-! # Both all-cap gate-free fibres and independent bottom supply

All current grades, empty roots, bottom and literal top are allowed. Bottom
supply starts from a constructed zero source, not positive-cap transport.
-/

@[expose] public section

namespace VaughtConjecture.Knight.LowOnly.Family

open Transform Value ExtOrd AmalgamationPlan CappedDonor

noncomputable section

variable {n K : ℕ} {P C : SemScheme n} (F : Family P C K)

/-- Private-prescribed repair on the complete inventory at every permitted cap. -/
theorem private_lift {j S} (hS : F.Admissible j S)
    {v}
    (hv : RespectsSemanticsBelow C.rows _ v) {γ}
    (hγ : SelfVis (effC n j).2 γ)
    (hag : ∀ d, min (v d) γ = min (S.lowerC j d) γ) :
    ∃ S', F.Admissible j S' ∧ S'.lowerC j = v ∧ S.CapEq γ S' ∧ S.FutureEq j S' := by
  by_cases hj : K ≤ j
  · exact F.private_active hj hS hv hγ hag
  obtain ⟨u, hQ, hucap⟩ := hS.toSource.install_private F hv hγ hag
  exact ⟨S.replace u v _, ⟨hQ, selfVis_min hS.cutoff (hγ.mono
    (le_min (by omega) (by simp [F.gap.K_le]))), by omega⟩,
    S.replace_lowerC .., S.replace_caps hucap hag (by simp),
    S.replace_future ..⟩

/-- Donor-prescribed repair; no exchange-symmetry of LOW is used. -/
theorem donor_lift {j S} (hS : F.Admissible j S)
    {u}
    (hu : RespectsSemanticsBelow P.rows _ u) {γ}
    (hγ : SelfVis (effC n j).2 γ)
    (hag : ∀ d, min (u d) γ = min (S.lowerP j d) γ) :
    ∃ S', F.Admissible j S' ∧ S'.lowerP j = u ∧ S.CapEq γ S' ∧ S.FutureEq j S' := by
  by_cases hj : K ≤ j
  · exact F.donor_active hj hS hu hγ hag
  obtain ⟨v, hQ, hvcap⟩ := hS.toSource.install_donor F hu hγ hag
  exact ⟨S.replace u v _, ⟨hQ, selfVis_min hS.cutoff (hγ.mono
    (le_min (by omega) (by simp [F.gap.K_le]))), by omega⟩,
    S.replace_lowerP .., S.replace_caps hag hvcap (by simp),
    S.replace_future ..⟩

def zero : State P C := ⟨fun _ => ⊥, fun _ => ⊥, ⊥⟩

theorem zero_admissible (j) : F.Admissible j zero where
  lawfulP := RespectsSemanticsBelow.bot ..
  lawfulC := RespectsSemanticsBelow.bot ..
  shared _ := rfl
  futureP _ _ := selfVis_bot _
  futureC _ _ := selfVis_bot _
  cutoff := selfVis_bot _
  low _ h := by aesop

end
end VaughtConjecture.Knight.LowOnly.Family
