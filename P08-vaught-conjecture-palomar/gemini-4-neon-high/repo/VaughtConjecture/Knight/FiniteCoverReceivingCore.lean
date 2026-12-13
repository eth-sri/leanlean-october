/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.FiniteCutReceiving
public import VaughtConjecture.Knight.StageCappedRepair
public import VaughtConjecture.Knight.GradeSplice
public import VaughtConjecture.Knight.VisibleFaceOneStep
public import VaughtConjecture.Knight.CapObservation

@[expose] public section

namespace VaughtConjecture.Knight.FiniteCoverReceiving

open TypeTower StageType KnightRealization Value ExtOrd AmalgamationPlan CellScheme.restrictFace

universe w

variable {M : Type w} {α : LimitStage} {R : KnightRealization α M}

theorem receive_cover_zero (hcons : R.IsExactParentConsistent) {n m : ℕ} (Q : S α.1 m)
    (f : Fin n ↪ Fin m) (hcard : n = m) (t : Fin n ↪ M) (p : S α.1 n)
    (hp : typeMap f Q = some p) (ht : R.eval t = some p) :
    ∃ u : Fin m ↪ M, f.trans u = t ∧ R.eval u = some Q := by
  subst hcard
  let e : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
  let g : Fin n ↪ Fin n := e.symm.toEmbedding
  have hfg : f.trans g = Function.Embedding.refl _ := Function.Embedding.ext e.symm_apply_apply
  have hgf : g.trans f = Function.Embedding.refl _ := Function.Embedding.ext e.apply_symm_apply
  refine ⟨g.trans t, by rw [← Function.Embedding.trans_assoc, hfg, Function.Embedding.refl_trans], ?_⟩
  rw [hcons t p g ht]; change typeMap g p = some Q; rw [typeMap_trans g f Q p hp, hgf, typeMap_refl]

theorem exists_visible_superface_coface {n m : ℕ} (Q : S α.1 m) (f : Fin n ↪ Fin m) (hlt : n < m)
    {p : S α.1 n} (hp : typeMap f Q = some p) :
    ∃ (c : Fin m) (hcf : c ∉ Set.range f)
      (hvg : Finset.univ.image (snoc f c hcf) ∈ Q.scheme.scheme.plan),
      typeMap (snoc f c hcf) Q = some (Q.restrictFace (snoc f c hcf) hvg) ∧
        IsCoface p (Q.restrictFace (snoc f c hcf) hvg) := by
  have hvis : Finset.univ.image f ∈ Q.scheme.scheme.plan :=
    (typeMap_isSome_iff f Q).mp (by rw [hp]; rfl)
  have hcardF : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hne : Finset.univ.image f ≠ Finset.univ := fun heq => by
    rw [heq, Finset.card_univ, Fintype.card_fin] at hcardF; omega
  obtain ⟨C, hC, hsub, hcardC⟩ := Q.scheme.scheme.isPlan.exists_visible_card_succ_superface hvis hne
  obtain ⟨c, hcC, hcF⟩ := Finset.exists_of_ssubset hsub
  have hcf : c ∉ Set.range f := fun ⟨i, hi⟩ =>
    hcF (hi ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
  have himage : Finset.univ.image (snoc f c hcf) = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      induction i using Fin.lastCases with
      | last => rw [snoc_apply_last]; exact hcC
      | cast j =>
        rw [snoc_apply_castSucc]
        exact hsub.subset (Finset.mem_image_of_mem f (Finset.mem_univ j))
    · rw [hcardC, hcardF, Finset.card_image_of_injective _ (snoc f c hcf).injective,
        Finset.card_univ, Fintype.card_fin]
  have hvg : Finset.univ.image (snoc f c hcf) ∈ Q.scheme.scheme.plan := himage ▸ hC
  have hp' : typeMap (snoc f c hcf) Q = some (Q.restrictFace (snoc f c hcf) hvg) :=
    typeMap_eq_some _ Q hvg
  refine ⟨c, hcf, hvg, hp', ?_⟩
  change typeMap Fin.castSuccEmb (Q.restrictFace (snoc f c hcf) hvg) = some p
  rw [typeMap_trans Fin.castSuccEmb (snoc f c hcf) Q _ hp', castSuccEmb_trans_snoc]
  exact hp

theorem receive_cover_at_cap_of_receiving (hcons : R.IsExactParentConsistent)
    (hFC : FiniteCutReceiving R) {γ : ExtOrd} (hγbot : ⊥ < γ)
    (hγα : γ < ofOrd α.1) (r : ℕ) :
    ∀ {n m : ℕ} (Q : S α.1 m), SelfVis m γ → ∀ (f : Fin n ↪ Fin m), n + r = m →
      ∀ (t : Fin n ↪ M) (p : S α.1 n), typeMap f Q = some p → R.eval t = some p →
        ∃ (u : Fin m ↪ M) (Q' : S α.1 m), f.trans u = t ∧ R.eval u = some Q' ∧
          ∃ h : Q'.scheme = Q.scheme,
            ∀ d, min (Q'.label d) γ = min (Q.label (SemScheme.castCell h d)) γ := by
  induction r with
  | zero =>
    intro n m Q _ f hcard t p hp ht
    obtain ⟨u, hfu, hu⟩ := receive_cover_zero hcons Q f (by omega) t p hp ht
    exact ⟨u, Q, hfu, hu, rfl, fun _ => rfl⟩
  | succ r ih =>
    intro n m Q hγ f hcard t p hp ht
    obtain ⟨c, hcf, hvg, hp', hcof⟩ := exists_visible_superface_coface Q f (by omega) hp
    let g : Fin (n + 1) ↪ Fin m := snoc f c hcf
    obtain ⟨y, hy, q', hq', h, hagree⟩ := hFC t p ht (Q.restrictFace g hvg) hcof γ hγbot hγα
    obtain ⟨⟨Ds, labels, bounds, lawful⟩, hDs, hQ₁g, hQ₁γ⟩ :=
      exists_stage_extends_capped_emb Q.scheme g hvg q' h.symm Q.respects hγ hγα
        (fun i => (hagree (SemScheme.castCell h.symm i)).symm)
    dsimp only at hDs; subst Ds
    obtain ⟨u, Q', hgu, hu, h', hagree'⟩ :=
      ih ⟨Q.scheme, labels, bounds, lawful⟩ hγ g (by omega) (snoc t y hy) q' hQ₁g hq'
    refine ⟨u, Q', ?_, hu, h', fun d => (hagree' d).trans (hQ₁γ _)⟩
    rw [show f = Fin.castSuccEmb.trans g from (castSuccEmb_trans_snoc f c hcf).symm,
      Function.Embedding.trans_assoc, hgu, castSuccEmb_trans_snoc]

theorem finiteCoverReceiving_of_receiving (hcons : R.IsExactParentConsistent)
    (hFC : FiniteCutReceiving R) {n m : ℕ} (Q : S α.1 m) (f : Fin n ↪ Fin m)
    (t : Fin n ↪ M) (p : S α.1 n) (hp : typeMap f Q = some p) (ht : R.eval t = some p)
    (δ : ExtOrd) (hδbot : ⊥ < δ) (hδα : δ < ofOrd α.1) :
    ∃ (u : Fin m ↪ M) (Q' : S α.1 m), f.trans u = t ∧ R.eval u = some Q' ∧
      ∃ h : Q'.scheme = Q.scheme,
        ∀ d, min (Q'.label d) δ = min (Q.label (SemScheme.castCell h d)) δ := by
  obtain ⟨ν, rfl, hν⟩ : ∃ ν : Ordinal.{0}, δ = ofOrd ν ∧ ν < α.1 := by
    rcases ExtOrd.cases δ with rfl | rfl | ⟨ν, rfl⟩
    · exact absurd hδbot (lt_irrefl _)
    · exact absurd hδα (not_lt.mpr le_top)
    · exact ⟨ν, rfl, ofOrd_lt_ofOrd.mp hδα⟩
  have hnm : n ≤ m := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding f
  obtain ⟨u, Q', hfu, hu, h, hagree⟩ :=
    receive_cover_at_cap_of_receiving hcons hFC (γ := ofOrd (ν + m))
    (bot_lt_ofOrd _) (ofOrd_lt_ofOrd.mpr (add_nat_lt_limitStage hν m)) (m - n) Q
    (selfVis_ofOrd_add_nat ν m) f (by omega) t p hp ht
  exact ⟨u, Q', hfu, hu, h, fun d => GradeTailRestoration.cap_below (hagree d)
    (ofOrd_le_ofOrd.mpr (le_add_nat ν m))⟩

end VaughtConjecture.Knight.FiniteCoverReceiving
