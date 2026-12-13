module

public import Glennie.Compact.LocalContrast

@[expose] public section
namespace Glennie.Compact.LocalReconstruction
noncomputable section

open Glennie Glennie.Compact.Affine20 Glennie.Compact.FlatOrbit
open Glennie.Compact.NearbyOrbits Glennie.Compact.NearbyOrbitsClosed
open Glennie.Compact.NativeQFamilyLedger Glennie.Compact.LocalContrast
open Glennie.Compact.Sections

def SameScoreSign (T S : Triple) : Prop :=
  (score T < 0 ∧ score S < 0) ∨ (0 < score T ∧ 0 < score S)

theorem nearby_two_orbits_and_score_complete :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧
      encode20 (ledger54 flatBase) ∈ V ∧
      (∃ secPos secNeg : (Fin 20 → ℝ) → Triple,
        ContinuousOn secPos V ∧ ContinuousOn secNeg V ∧
        (∀ b ∈ V, ∀ a, Frame (secPos b a)) ∧ (∀ b ∈ V, ∀ a, Frame (secNeg b a)) ∧
        (∀ b ∈ V, encode20 (ledger54 (secPos b)) = b) ∧
        (∀ b ∈ V, encode20 (ledger54 (secNeg b)) = b) ∧
        (∀ b ∈ V, ledger54 (secPos b) = decode20 b) ∧
        (∀ b ∈ V, ledger54 (secNeg b) = decode20 b) ∧
        (∀ b ∈ V, 0 < phiOf (secPos b)) ∧ (∀ b ∈ V, phiOf (secNeg b) < 0) ∧
        (∀ b ∈ V, fibre54 b = autOrbit (secNeg b) ∪ autOrbit (secPos b)) ∧
        (∀ b ∈ V, Disjoint (autOrbit (secNeg b)) (autOrbit (secPos b))) ∧
        (∀ b ∈ V, fibre20 b = fibre54 b)) ∧
      (∀ T S : Triple, (∀ a, Frame (T a)) → (∀ a, Frame (S a)) →
        encode20 (ledger54 T) ∈ V →
        score T ≠ 0 ∧
        ((∃ k : CompactAutomorphism, mapAtoms k S = T) ↔
          q26 T = q26 S ∧ SameScoreSign T S)) := by
  obtain ⟨V, hVopen, hbase, secPos, secNeg, hcP, hcN, hfP, hfN, heP, heN, hlP, hlN,
      hpP, hpN, hcover, hdisj, h20⟩ := nearby_fibres_two_orbits_unconditional
  refine ⟨V, hVopen, hbase,
    ⟨secPos, secNeg, hcP, hcN, hfP, hfN, heP, heN, hlP, hlN, hpP, hpN, hcover, hdisj, h20⟩, ?_⟩
  intro T S hT hS hb
  let b := encode20 (ledger54 T)
  have hTorbit : T ∈ autOrbit (secNeg b) ∨ T ∈ autOrbit (secPos b) := by
    rw [← Set.mem_union, ← hcover b hb, ← h20 b hb]; exact ⟨hT, rfl⟩
  have hscoreNeg {X} (hX : X ∈ autOrbit (secNeg b)) : score X < 0 := by
    rw [score_eq_two_phi, phiOf_eq_of_mem_autOrbit hX]; linarith [hpN b hb]
  have hscorePos {X} (hX : X ∈ autOrbit (secPos b)) : 0 < score X := by
    rw [score_eq_two_phi, phiOf_eq_of_mem_autOrbit hX]; linarith [hpP b hb]
  have hscoreT : score T ≠ 0 := hTorbit.elim (ne_of_lt ∘ hscoreNeg) (ne_of_gt ∘ hscorePos)
  refine ⟨hscoreT, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hL : ledger54 T = ledger54 S := by rw [← hk, ledger54_map]
    have hsc : score T = score S := by
      simp only [score_eq_two_phi, phiOf_eq_of_mem_autOrbit (show T ∈ autOrbit S from ⟨k, hk⟩)]
    refine ⟨(q26_eq_iff_ledger54_eq T S hT hS).mpr hL, ?_⟩
    rcases lt_or_gt_of_ne hscoreT with h | h
    · exact Or.inl ⟨h, hsc ▸ h⟩
    · exact Or.inr ⟨h, hsc ▸ h⟩
  · rintro ⟨hq, hsign⟩
    have hL := (q26_eq_iff_ledger54_eq T S hT hS).mp hq
    have hSorbit : S ∈ autOrbit (secNeg b) ∨ S ∈ autOrbit (secPos b) := by
      rw [← Set.mem_union, ← hcover b hb, ← h20 b hb]; exact ⟨hS, hL ▸ rfl⟩
    rcases hTorbit with hTN | hTP <;> rcases hSorbit with hSN | hSP
    · exact show T ∈ autOrbit S by rwa [autOrbit_eq_of_mem hSN]
    · exfalso; have := hscoreNeg hTN; have := hscorePos hSP
      rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · exfalso; have := hscorePos hTP; have := hscoreNeg hSN
      rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · exact show T ∈ autOrbit S by rwa [autOrbit_eq_of_mem hSP]

theorem nearby_q26_score_complete :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧
      encode20 (ledger54 flatBase) ∈ V ∧
      ∀ T S : Triple, (∀ a, Frame (T a)) → (∀ a, Frame (S a)) →
        encode20 (ledger54 T) ∈ V →
        score T ≠ 0 ∧
        ((∃ k : CompactAutomorphism, mapAtoms k S = T) ↔
          q26 T = q26 S ∧ SameScoreSign T S) := by
  obtain ⟨V, hV, hb, _, ht⟩ := nearby_two_orbits_and_score_complete
  exact ⟨V, hV, hb, ht⟩

end
end Glennie.Compact.LocalReconstruction
