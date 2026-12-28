/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlySeparator

/-! # A finite certificate for the donor labels of an activated LOW state

The labelling decodes a canonical source at full height. Its values at the two separating cells
of the gap grade survive any change above the cutoff, so every competitor retaining the private
owner and low source at the top value reads the donor labels exactly.
-/

@[expose] public section

namespace VaughtConjecture.Knight.LowOnlySource
open Transform Value ExtOrd CappedDonor LowOnly LowSeparator SharpWitnessComposition
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n K : ℕ}
  (I : WholeDonorBoundary.Input A B C R m n n) (F : LowOnly.Family I.left I.right K)
  (hroot : Rooted I F) (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)

theorem exists_certificate {N} (hN : N + 2 = A.card) {S}
    (hS : F.Admissible A.card S) (hdonor : S.u = F.p) (htop : S.v F.gap.c = ⊤)
    (hactive : cutoffCut K (donorField F) S.profile < S.b) :
    let P := Padded.build (source I F hroot) hA hB hC _ hN.le
    ∃ w : Cell P.carrier → ExtOrd, RespectsSemantics P.rows w ∧
      (∀ d, w (P.original (I.rightFace.map d)) = S.v d) ∧
      ∀ q : Cell P.carrier → ExtOrd, RespectsSemantics P.rows q →
        q (P.original (I.rightFace.map F.gap.c)) = ⊤ →
        q (P.original (I.rightFace.map F.gap.r.1)) = ⊤ → (∀ d, min (q d) S.b = min (w d) S.b) →
        ∀ d, q (P.original (I.leftFace.map d)) = F.p d := by
  have hK : K ≤ N + 1 := by
    have hc : C.card = n := by
      rw [← I.imageRight, Finset.card_image_of_injective _ I.placeRight.injective,
        Finset.card_univ, Fintype.card_fin]
    have := Finset.card_lt_card hC
    have := F.gap.K_le
    omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero F.gap.K_pos.ne'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le_succ hK)
  intro P
  have hS' : F.Admissible (t + r + 2) S := by grind
  let P₀ := Padded.build (source I F hroot) hA hB hC _ (Nat.le_of_succ_le hN.le)
  obtain ⟨Q, δ, hδ, hread, hreflect⟩ := Padded.Source.exists_decoder (F := source I F hroot)
    (by omega) ⟨S, hS', rfl⟩
  have horiginal (d) :=
    (congrArg δ (P₀.source_original (Nat.succ_pos _) hN.le Q d)).trans (hread _)
  obtain ⟨up, -, ho, hpull, hchart⟩ := Padded.exists_tower _ hA hB hC t
    (by omega) r _
  obtain ⟨j, hj, _, ⟨T, hT, rfl⟩, hp, G, H, τ, hG, hH, hb, hτ, hf, hc, hd⟩ := hchart _
    Q.1 Q.2.2 Q.ne_top (Padded.Layer.grid_mono (X := (source I F hroot).Field))
    (Padded.Layer.ceiling_mono) Q.bound
  have hσ := (boundedMap_of_witness hδ).comp hτ (by omega)
  have hf' (f) := (congrArg δ (hf f)).trans (hread f)
  have hcut := map_cutoffCut (donorField F) hσ hf'
  have hH' := top_le_iff.mp
    (((hf' (.inr (.inl F.gap.c))).trans htop).symm.trans_le (hσ.mono (hb _)))
  obtain ⟨lo, hi, hlo, hhi, hsep⟩ := exists_separator I F hroot hA hB hC _ hj hT hp hG hH hb
    (lt_of_not_ge fun h => not_le_of_gt hactive
      (((hf' cutoffField).symm.trans_le (hσ.mono h)).trans_eq hcut))
  have hup (d) :=
    congrArg δ ((P₀.source_old (Nat.succ_pos _) hN.le Q _).trans (hd d))
  exact ⟨fun d => δ (P₀.source (Nat.succ_pos _) hN.le Q d), by
    refine (P₀.decoded_lawful (Nat.succ_pos _) hN.le Q hδ hreflect ?_).toRespects fun d => ?_
    · simpa only [hread] using (source I F hroot).lawful ⟨S, hS', rfl⟩
    · have := P.carrier.isPlan.subset_of_mem (P.carrier.scope_mem_plan d)
      exact ⟨this, ((P.carrier.grade_le_card_scope d).trans (Finset.card_le_card this)).trans_eq
        hN.symm⟩, fun d => (horiginal _).trans (read_right I hroot hS'.shared d),
    fun q hq hqc hqr hcap d => by
    by_cases hd : F.p d = ⊤
    · have h := hsep (fun d => q (P₀.old hN.le (up d))) (hpull (fun d => q (P₀.old hN.le d))
        (P₀.pull (Nat.succ_pos _) hN.le (by omega) (hq.toBelow _)))
      simp only [ho] at h
      have hlow := (hup lo.1).trans_lt (((hσ.mono hlo).trans_eq hcut).trans_lt hactive)
      refine (h hqc hqr ?_ d hd).trans hd.symm
      refine (AmbientGradeCharts.eq_of_cap_below (hcap _) hlow).trans_lt (hlow.trans_le
        (min_eq_right_iff.mp ((hcap _).trans ?_)))
      exact (congrArg (min · _) ((hup hi.1).trans ((congrArg (δ ∘ τ) hhi).trans hH'))).trans
        (min_top_left _)
    · have hw := (horiginal (I.leftFace.map d)).trans (read_left I S d)
      refine (AmbientGradeCharts.eq_of_cap_below (hcap _) (hw.trans_lt ?_)).trans
        (hw.trans (congrFun hdonor d))
      exact ((le_donorMax (donorField F) S.profile (d := .inl d) hd).trans
        (donorMax_le_cutoffCut _ _ _)).trans_lt hactive⟩

end
end VaughtConjecture.Knight.LowOnlySource
