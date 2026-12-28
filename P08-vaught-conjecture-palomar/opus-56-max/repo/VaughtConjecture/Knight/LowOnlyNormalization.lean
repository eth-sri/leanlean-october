/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlyFibres
public import VaughtConjecture.Knight.CappedDonorSource
public import VaughtConjecture.Knight.PairedSlotIncoming
public import VaughtConjecture.Knight.CanonicalPairedProfiles

/-! # Current-grade normalization of the complete gate-free LOW inventory

The inventory contains both complete original vectors and the cutoff, including
future occurrences. Common-root copies are equal but need not be quotiented.
Closure uses bottom-reflecting transport on long original rows. This is not
upward admission, and no physical auxiliary receipts are asserted here.
-/

@[expose] public section

namespace VaughtConjecture.Knight.LowOnly

open Transform Value ExtOrd AmalgamationPlan CappedDonor CappedDonor.Ref
open SharpWitnessComposition

noncomputable section

variable {n K : ℕ} {P C : SemScheme n}

abbrev Field (P C : SemScheme n) := Cell P.scheme ⊕ (Cell C.scheme ⊕ Unit)

namespace State

def profile (S : State P C) : Field P C → ExtOrd
  | .inl d => S.u d
  | .inr (.inl d) => S.v d
  | .inr (.inr _) => S.b

def map (σ : ExtOrd → ExtOrd) (S : State P C) : State P C :=
  ⟨fun d => σ (S.u d), fun d => σ (S.v d), σ S.b⟩

theorem profile_map (σ) (S : State P C) (d) :
    (S.map σ).profile d = σ (S.profile d) := by
  aesop

theorem capEq_iff_profile {S S' : State P C} {γ} :
    S.CapEq γ S' ↔ ∀ d, min (S'.profile d) γ = min (S.profile d) γ := by
  constructor
  · rintro ⟨hu, hv, hb⟩ (d | d | d)
    all_goals aesop
  intro h
  exact ⟨fun d => h (.inl d), fun d => h (.inr (.inl d)), h (.inr (.inr ()))⟩

def encoder (j : ℕ) (S : State P C) : ExtOrd → ExtOrd :=
  PairedSlotIncoming.encoder j (PairedSlotEncoding.values S.profile)

def normalize (j : ℕ) (S : State P C) : State P C := S.map (S.encoder j)

theorem profile_normalize (j) (S : State P C) (d) :
    (S.normalize j).profile d = PairedSlotEncoding.normalize j S.profile d := by
  rw [normalize, profile_map]
  exact PairedSlotIncoming.encoder_profile j S.profile d

end State

namespace Family

variable (F : Family P C K)

theorem maximum_map {j σ} (hσ : Witness (gTop j) σ)
    (S) : F.maximum (S.map σ) = σ (F.maximum S) := by
  classical
  unfold maximum nonTopMax
  rw [Finset.apply_sup_eq_sup_comp σ (fun _ _ => hσ.mono.map_max) hσ.bot]
  rfl

/-- Current-grade, bottom-reflecting maps preserve the gate-free relation. -/
theorem Admissible.map {j S} (hS : F.Admissible j S)
    {σ} (hσ : Witness (gTop j) σ) (hj : 1 ≤ j)
    (hbot : ∀ x, σ x = ⊥ → x = ⊥) : F.Admissible j (S.map σ) where
  lawfulP := map_respects_of_bottom_reflecting hS.lawfulP
    (fun d => d.2.2.trans (min_le_left ..)) (boundedMap_of_witness hσ) hbot
  lawfulC := map_respects_of_bottom_reflecting hS.lawfulC
    (fun d => d.2.2.trans (min_le_left ..)) (boundedMap_of_witness hσ) hbot
  shared a := congrArg σ (hS.shared a)
  futureP d hd := selfVis_map hσ hj (hS.futureP d hd)
  futureC d hd := selfVis_map hσ hj (hS.futureC d hd)
  cutoff := selfVis_map hσ (by omega) hS.cutoff
  low hK hm d hd := by
    rw [F.maximum_map hσ] at hm
    change max (σ S.b)
      (min (σ _) (extVisibilityReplace (σ _) K K)) ≤ σ _
    rw [← map_comm hσ hK _ le_rfl, ← hσ.mono.map_min, ← hσ.mono.map_max]
    exact hσ.mono (hS.low hK (lt_of_not_ge fun h => not_le.mpr hm (hσ.mono h)) d hd)

theorem normalize_admissible {j} (hj : 1 ≤ j) {S}
    (hS : F.Admissible j S) : F.Admissible j (S.normalize j) :=
  hS.map F (PairedSlotIncoming.encoder_witness j _) hj
    (PairedSlotIncoming.encoder_reflects_bottom j _)

end Family
end
end VaughtConjecture.Knight.LowOnly
