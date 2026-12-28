/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedSource
public import VaughtConjecture.Knight.LowOnlyFibres
public import VaughtConjecture.Knight.LowOnlyNormalization
public import VaughtConjecture.Knight.SupportLadderBottomReflection

/-! # LOW families as admissible profile sources -/

@[expose] public section

namespace VaughtConjecture.Knight.LowOnlySource
open Transform Value ExtOrd CappedDonor CappedDonor.Ref LowOnly SharpWitnessComposition
noncomputable section

section Family
variable {n K : ℕ} {P C : SemScheme n} (F : LowOnly.Family P C K)

private theorem lower_visible {D : SemScheme n} {j : ℕ} {v : Cell D.scheme → ExtOrd}
    (hv : RespectsSemanticsBelow D.rows (effC n j) fun d => v d.1)
    (hf : ∀ d, j < D.scheme.grade d → SelfVis 1 (v d)) (d : Cell D.scheme) : SelfVis 1 (v d) := by
  by_cases hd : D.scheme.grade d ≤ j
  · exact selfVis_mono (hv.orderly ⟨d, Finset.subset_univ _, le_min hd (gradeC_le d)⟩).symm
      (D.scheme.grade_pos d)
  · exact hf d (Nat.lt_of_not_ge hd)

theorem visible {j : ℕ} (hj : 1 ≤ j) {S : State P C} (hS : F.Admissible j S) (d : Field P C) :
    SelfVis 1 (S.profile d) := by
  rcases d with d | d | d
  exacts [lower_visible hS.lawfulP hS.futureP d, lower_visible hS.lawfulC hS.futureC d,
    selfVis_mono hS.cutoff (le_min hj F.gap.K_pos)]

theorem down {i j : ℕ} (hj : 1 ≤ j) (hij : i ≤ j) {S : State P C} (hS : F.Admissible j S) :
    F.Admissible i S where
  lawfulP := hS.lawfulP.mono (effC_mono hij)
  lawfulC := hS.lawfulC.mono (effC_mono hij)
  shared := hS.shared
  futureP d _ := visible F hj hS (.inl d)
  futureC d _ := visible F hj hS (.inr (.inl d))
  cutoff := selfVis_mono hS.cutoff (min_le_min_right K hij)
  low hKi hm d hd := hS.low (hKi.trans hij) hm d hd

end Family

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n K : ℕ}
  (I : WholeDonorBoundary.Input A B C R m n n) (F : LowOnly.Family I.left I.right K)

/-- The family root is the literal common face of the boundary. -/
def Rooted : Prop := ∀ i : Cell I.common.scheme,
  ∃ a : I.left.scheme.below (F.root.A, F.root.A.card),
    a.1 = I.shared.f i ∧ (F.root.face a).1 = I.shared.g i

variable (hroot : Rooted I F)

include hroot in
theorem shared {S : State I.left I.right} (hs : F.root.Shared S.u S.v) (i) :
    S.u (I.shared.f i) = S.v (I.shared.g i) := by
  obtain ⟨a, ha, hb⟩ := hroot i
  exact ha ▸ hb ▸ hs a

abbrev right (d : Cell I.right.scheme) : Field I.left I.right := .inr (.inl d)

/-- The LOW family as an admissible profile source. -/
@[reducible] def source : Padded.Source I where
  Field := Field I.left I.right
  field := Padded.pairField I Sum.inl (right I)
  Adm j a := ∃ S, F.Admissible j S ∧ S.profile = a
  zero j := ⟨_, F.zero_admissible j, by funext d; rcases d with d | d | d <;> rfl⟩
  visible hj := by rintro ⟨S, hS, rfl⟩; exact visible F hj hS
  down hj hij := by rintro ⟨S, hS, rfl⟩; exact ⟨S, down F hj hij hS, rfl⟩
  map {j _ σ} hj h hσ hb := by
    obtain ⟨S, hS, rfl⟩ := h
    refine ⟨S.map σ, ⟨⟨?_, ?_, fun a => congrArg σ (hS.shared a), fun d hd => ?_, fun d hd => ?_⟩,
      selfVis_map hσ (min_le_left _ _) hS.cutoff, fun hK hm d hd => ?_⟩,
      funext (State.profile_map σ S)⟩
    · exact map_respects_of_bottom_reflection hS.lawfulP (fun d => d.2.2.trans (min_le_left _ _))
        (boundedMap_of_witness hσ) fun d => ⟨hb (.inl d.1), fun h => h ▸ hσ.bot⟩
    · exact map_respects_of_bottom_reflection hS.lawfulC (fun d => d.2.2.trans (min_le_left _ _))
        (boundedMap_of_witness hσ) fun d => ⟨hb (.inr (.inl d.1)), fun h => h ▸ hσ.bot⟩
    · exact selfVis_map hσ hj (hS.futureP d hd)
    · exact selfVis_map hσ hj (hS.futureC d hd)
    · rw [F.maximum_map hσ] at hm
      have hm' : F.maximum S < S.b := lt_of_not_ge fun h => not_le.mpr hm (hσ.mono h)
      change max (σ S.b)
        (min (σ (S.v F.gap.c)) (extVisibilityReplace (σ (S.v F.gap.r.1)) K K)) ≤ σ (S.u d)
      rw [← map_comm hσ hK _ le_rfl, ← hσ.mono.map_min, ← hσ.mono.map_max]
      exact hσ.mono (hS.low hK hm' d hd)
  lawful := by
    rintro j _ ⟨S, hS, rfl⟩
    exact Padded.pairField_lawful I Sum.inl (right I) (S := S.profile) (shared I F hroot hS.shared)
      (fun d h => le_min h (gradeC_le d)) (fun d h => le_min h (gradeC_le d)) hS.lawfulP hS.lawfulC

theorem read_left (S : State I.left I.right) (d) :
    S.profile (Padded.pairField I Sum.inl (right I) (I.leftFace.map d)) = S.u d :=
  Padded.pairField_left I _ _ S.profile d

variable {F} in
include hroot in
theorem read_right {S : State I.left I.right} (hs : F.root.Shared S.u S.v) (d) :
    S.profile (Padded.pairField I Sum.inl (right I) (I.rightFace.map d)) = S.v d :=
  Padded.pairField_right I Sum.inl (right I) (S := S.profile) (shared I F hroot hs) d

theorem covered (hB : B ⊂ A) (hC : C ⊂ A) : (source I F hroot).Covered := by
  rintro S (h | h)
  · refine ⟨{
      toFace := .left I hB
      cut := fun j => min j n
      cut_le := fun j => min_le_left j n
      le_cut := fun d h => le_min h (gradeC_le d)
      cut_mono := fun _ _ h => min_le_min_right n h
      lawful := ?_
      repair := ?_ }, h, .inl le_rfl⟩
    · rintro j _ ⟨S, hS, rfl⟩
      exact Padded.respects_congr hS.lawfulP fun d => read_left I S d.1
    · rintro j _ - ⟨S, hS, rfl⟩ p hp γ hγ hag
      obtain ⟨S', hS', hr, hc, -⟩ := F.donor_lift hS hp (selfVis_mono hγ (min_le_left _ _))
        fun d => (hag d).trans (congrArg (min · γ) (read_left I S d.1))
      exact ⟨_, ⟨S', hS', rfl⟩, fun d => (read_left I S' d.1).trans (congrFun hr d),
        State.capEq_iff_profile.mp hc⟩
  · refine ⟨{
      toFace := .right I hC
      cut := fun j => min j n
      cut_le := fun j => min_le_left j n
      le_cut := fun d h => le_min h (gradeC_le d)
      cut_mono := fun _ _ h => min_le_min_right n h
      lawful := ?_
      repair := ?_ }, h, .inr le_rfl⟩
    · rintro j _ ⟨S, hS, rfl⟩
      exact Padded.respects_congr hS.lawfulC fun d => read_right I hroot hS.shared d.1
    · rintro j _ - ⟨S, hS, rfl⟩ p hp γ hγ hag
      obtain ⟨S', hS', hr, hc, -⟩ := F.private_lift hS hp (selfVis_mono hγ (min_le_left _ _))
        fun d => (hag d).trans (congrArg (min · γ) (read_right I hroot hS.shared d.1))
      exact ⟨_, ⟨S', hS', rfl⟩, fun d => (read_right I hroot hS'.shared d.1).trans (congrFun hr d),
        State.capEq_iff_profile.mp hc⟩

end
end VaughtConjecture.Knight.LowOnlySource
