/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.AlignedCutEncoding
public import VaughtConjecture.Knight.OwnerLocalAlignment
public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.CoatomBoundaryExtension

/-! # Separate the retuned readback level from the original agreement cap -/

@[expose] public section

namespace VaughtConjecture.Knight.RetunedCutDecoding

open Transform Value ExtOrd SharpWitnessComposition CoatomBoundaryExtension CanonicalPairedProfiles

/-- Shared active-owner completion + clipping + retuned decoding lift. -/
theorem exists_owner_capped_of_completion
    {ι X : Type*} [DecidableEq ι] [Fintype X] {A : Finset ι}
    {D E : CellScheme A} {sem : Semantics D} {semE : Semantics E}
    {k : ℕ} (c : Cell D) (hc : D.grade c = k) (hg : ∀ d : Cell D, D.grade d ≤ k)
    (occ : Cell D → X) (oldTarget : Cell D → E.below (A, k))
    {a : X → ExtOrd} (ha_inv : a ∈ CanonicalPairedProfiles.inventory X k)
    (ha_law : RespectsSemantics sem (a ∘ occ))
    {src : E.below (A, k) → ExtOrd}
    (hsrc_law : RespectsSemanticsBelow semE (A, k) src)
    (hsrc_short : ∀ d : E.below (A, k), Short k (src d))
    (hsrc_old : ∀ d : Cell D, src (oldTarget d) = a (occ d))
    {γ : ExtOrd} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop k) τ) (hbound : ∀ x, τ x ≤ γ)
    {p : D.below (D.cell c) → ExtOrd} (hp : RespectsSemanticsBelow sem (D.cell c) p)
    {q : E.below (A, k) → ExtOrd} (hq : RespectsSemanticsBelow semE (A, k) q)
    (hγ : SelfVis k γ) (hγb : γ ≠ ⊥)
    (hambient : ∀ d : E.below (A, k), τ (src d) = min (q d) γ)
    (hag : ∀ e : D.below (D.cell c), min (p e) γ = min (q (oldTarget e.1)) γ)
    (hpc : γ < p ⟨c, GradedLe.refl _⟩)
    {U V O : Finset ι × ℕ}
    (hcover : ∀ d : Cell D, GradedLe (D.cell d) U ∨ GradedLe (D.cell d) V)
    (hcU : GradedLe (D.cell c) U) (hOU : GradedLe O U) (hOV : GradedLe O V)
    (hinter : ∀ d : Cell D, GradedLe (D.cell d) U → GradedLe (D.cell d) V → GradedLe (D.cell d) O)
    (hleft : CappedLift sem hcU) (hright : CappedLift sem hOV)
    (hU : U.2 ≤ k) (hV : V.2 ≤ k)
    (hprefix : ∀ (v : Cell D → ExtOrd), RespectsSemantics sem v → (∀ d, v d ≠ ⊤) →
      ∀ (B : ℕ), B ≤ 2 * Fintype.card X + 1 →
      (∀ d, min (a (occ d)) (CanonicalPairedInverse.grid k B) = min (v d) (CanonicalPairedInverse.grid k B)) →
      ∃ w : E.below (A, k) → ExtOrd, RespectsSemanticsBelow semE (A, k) w ∧
        (∀ d, w (oldTarget d) = v d) ∧
        ∀ d, min (w d) (CanonicalPairedInverse.grid k B) = min (src d) (CanonicalPairedInverse.grid k B)) :
    ∃ r : E.below (A, k) → ExtOrd, RespectsSemanticsBelow semE (A, k) r ∧
      (∀ e : D.below (D.cell c), r (oldTarget e.1) = min (p e) (p ⟨c, GradedLe.refl _⟩)) ∧
      ∀ d, min (r d) γ = min (q d) γ := by
  classical
  let _ := Fintype.ofFinite (D.below (D.cell c))
  subst hc
  let M := p ⟨c, GradedLe.refl _⟩
  let pp : D.below (D.cell c) → ExtOrd := fun e => min (p e) M
  have hface (e : D.below (D.cell c)) : τ (a (occ e.1)) = min (p e) γ :=
    (congrArg τ (hsrc_old e.1)).symm.trans ((hambient (oldTarget e.1)).trans (hag e).symm)
  obtain ⟨h, ρ, δ, f, ⟨d₀, hd₀⟩, _, hhpos, hvis, hroom, hρ, hγδ, hδM, hδvis, hρh,
      hf, hfcap, hfeq, _, hread, hretune⟩ :=
    OwnerLocalAlignment.exists_coded_face c (ha_law.toBelow (D.cell c)) hp
      (fun e => ha_inv.2 (occ e.1)) (fun e => inventory_short X (D.grade c) ha_inv (occ e.1))
      (Fintype.card X) (inventory_bound X (D.grade c) ha_inv (occ c))
      hτ hγ (bot_lt_iff_ne_bot.mpr hγb) hbound hface hpc
  have hgrid : ∃ B : ℕ, B ≤ 2 * Fintype.card X ∧ h = CanonicalPairedInverse.grid (D.grade c) B := by
    have hbot : a (occ d₀.1) ≠ ⊥ := fun hb =>
      hhpos.ne (hd₀.symm.trans (by rw [Function.comp_apply, hb, extVisibilityReplace_bot])).symm
    rcases mem_codedAlphabet_iff.mp (inventory_coded X (D.grade c) ha_inv (occ d₀.1)) with
      hb | ⟨B, n, hB, _, he⟩
    · exact (hbot hb).elim
    have hn : n ≤ D.grade c := by
      rcases inventory_short X (D.grade c) ha_inv (occ d₀.1) with hz | ht | ⟨v, hv, hshort⟩
      · exact (hbot hz).elim
      · exact (ha_inv.2 _ ht).elim
      · simpa only [← ofOrd_inj.mp (he.symm.trans hv), finitePart_mul_add] using hshort
    refine ⟨B, hB, hd₀.symm.trans ?_⟩
    rcases lt_or_eq_of_le hn with hn | hn
    · rw [Function.comp_apply, he, extVisibilityReplace_ofOrd, visibilityReplace,
        ite_eq_left (by rwa [finitePart_mul_add]), ordinalReplace, limitPart_mul_add]; rfl
    · rw [Function.comp_apply, he, hn,
        extVisibilityReplace_of_le_finitePart (by simp only [finitePart_mul_add, le_refl])]; rfl
  obtain ⟨B, hB, hBeq⟩ := hgrid
  let old : Section sem U V := ⟨fun d => a (occ d.1), fun d => a (occ d.1),
    ha_law.toBelow U, ha_law.toBelow V, fun _ _ _ => rfl⟩
  obtain ⟨u, hu, hucap, huread⟩ := extend_boundary hcover hcU hOU hOV hinter hleft hright
    old f h hf (selfVis_mono hvis hU) (selfVis_mono hvis hV) (fun d => (hfcap d).symm)
  have huold (d : Cell D) : min (u d) h = min (a (occ d)) h :=
    (hucap d).trans (congrArg (fun z => min z h) (by
      rcases hcover d with hu' | hv'
      · exact old.whole_left hcover ⟨d, hu'⟩
      · exact old.whole_right hcover ⟨d, hv'⟩))
  let tail := 2 * Fintype.card X + 1
  let S := RelativePrefixEncoding.inventory pp δ
  let C := CanonicalPairedInverse.grid (D.grade c) (S.card + tail + 1)
  have hhC : h ≤ C := hroom.le.trans (ofOrd_le_ofOrd.mpr (le_trans (by gcongr; omega) le_self_add))
  have hfC (e : D.below (D.cell c)) : u e.1 ≤ C := by
    rw [huread e, hfeq]
    by_cases he : pp e ≤ δ
    · rw [AlignedCutEncoding.encode_of_le _ _ _ _ _ _ e he]; exact (min_le_right _ _).trans hhC
    · rw [AlignedCutEncoding.encode_of_gt _ _ hroom e (not_le.mp he)]
      rcases mem_codedAlphabet_iff.mp (PaddedSourceDecoder.encode_mem S (D.grade c) tail (pp e)) with
        hb | ⟨b, n, hb, _, he⟩
      · rw [hb]; exact bot_le
      · rw [he]; exact ofOrd_le_ofOrd.mpr ((code_add_lt_mul (Nat.cast_lt.mpr (by omega)) n).le.trans le_self_add)
  let v : Cell D → ExtOrd := fun d => min (u d) C
  have hv : RespectsSemantics sem v :=
    ((hu.toBelow (A, D.grade c)).cap (CanonicalPairedInverse.grid_visible _ _)).toRespects fun d =>
      ⟨D.isPlan.subset_of_mem (D.scope_mem_plan d), hg d⟩
  obtain ⟨w, hw, hwold, hwcap⟩ := hprefix v hv
    (fun d hd => ofOrd_ne_top _ (top_le_iff.mp ((show min (u d) C = ⊤ from hd) ▸ min_le_right (u d) C)))
    B (hB.trans (Nat.le_succ _))
    (fun d => by rw [← hBeq]; dsimp only [v]; rw [min_assoc, min_eq_right hhC]; exact (huold d).symm)
  have hρamb (d : E.below (A, D.grade c)) : min (ρ (src d)) γ = min (q d) γ :=
    (hretune _ (hsrc_short d)).trans ((min_eq_left (hbound _)).trans (hambient d))
  have hmid : RespectsSemanticsBelow semE (A, D.grade c) (fun d => ρ (src d)) :=
    map_respects_of_positive_cap_agreement hsrc_law hq (fun d => d.2.2)
      (boundedMap_of_witness hρ) hγb hρamb
  obtain ⟨q', hq', hq'read, hq'cap⟩ := AlignedCutEncoding.decode_lift src pp (fun e => oldTarget e.1)
    hw hmid (fun d => d.2.2) hρ hδvis (fun he => hγb (le_bot_iff.mp (he ▸ hγδ))) hroom hρh.ge
    (fun d => hBeq ▸ hwcap d) (fun _ => rfl)
    (fun e => by rw [hsrc_old e.1]; dsimp only [pp]; rw [min_assoc, min_eq_right hδM]; exact hread e)
    (fun e => by
      have hs : (src ∘ fun e : D.below (D.cell c) => oldTarget e.1) = fun e => a (occ e.1) :=
        funext fun e => hsrc_old e.1
      rw [hs, hwold, show v e.1 = u e.1 from min_eq_left (hfC e), huread e, hfeq]; rfl)
  refine ⟨q', hq', hq'read, fun d => ?_⟩
  have he := congrArg (fun z => min z γ) (hq'cap d)
  simp only [min_assoc, min_eq_right hγδ] at he
  exact he.trans (hρamb d)

end VaughtConjecture.Knight.RetunedCutDecoding
