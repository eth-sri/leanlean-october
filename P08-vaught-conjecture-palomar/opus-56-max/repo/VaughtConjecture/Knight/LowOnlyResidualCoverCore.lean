/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlyResidualReceivingCore

/-! # Exact finite-cover receiving in the residual branch

Walk the donor's saturated visible-face chain using exact one-point receiving.
Unlike finite-cut receiving, every intermediate root stays exact, so the donor
needs no repair and the conclusion is literal equality of stage types.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.LowOnlyResidualReceiving
open TypeTower StageType KnightRealization Value ExtOrd CappedDonor
noncomputable section
universe w
variable {M : Type w} {α : LimitStage} {W : KnightRealization α M}
  (hcons : W.IsExactParentConsistent) (hFC : FiniteCutReceiving W) {K : ℕ}
  (hcoin : KnightRealization.IsCoinitial {x : W.LabelledExt | x.type.topGrade = K}) (hKpos : 0 < K)
  (hres : ∀ {k : ℕ} (B : Fin k ↪ M), ¬ TopSupportRigidCore.RigidCore W B)

include hcons hFC hcoin hKpos hres

/-- Exact receiving along a specified finite number of one-point face steps. -/
theorem receive_cover_steps_of_tail (r) :
    ∀ {n m} (Q),
      (∀ d, Q.label d = ⊤ → Q.scheme.scheme.grade d ≤ K) →
      ∀ (f), n + r = m →
      ∀ (t) (p : S α.1 n), typeMap f Q = some p → W.eval t = some p →
        ∃ u : Fin m ↪ M, f.trans u = t ∧ W.eval u = some Q := by
  induction r with
  | zero =>
    intro n m Q _ f hcard t p hp ht
    subst hcard
    have hbij := Finite.injective_iff_bijective.mp f.injective
    let e : Fin n ≃ Fin _ := Equiv.ofBijective f hbij
    let g := e.symm.toEmbedding
    have hfg : f.trans g = Function.Embedding.refl _ :=
      Function.Embedding.ext (by aesop)
    have hgf : g.trans f = Function.Embedding.refl _ :=
      Function.Embedding.ext e.apply_symm_apply
    exact ⟨g.trans t, by rw [← Function.Embedding.trans_assoc, hfg, Function.Embedding.refl_trans], by
      rw [hcons t p g ht]
      change typeMap g p = some Q
      rw [typeMap_trans g f Q p hp, hgf, typeMap_refl]⟩
  | succ r ih =>
    intro n m Q hQK f hcard t p hp ht
    have hvis : Finset.univ.image f ∈ Q.scheme.scheme.plan :=
      by grind [typeMap_isSome_iff]
    have hcardF : (Finset.univ.image f).card = n := by
      grind [Finset.card_image_of_injective, Fintype.card_fin]
    obtain ⟨C, hC, hsub, hcardC⟩ :=
      Q.scheme.scheme.isPlan.exists_visible_card_succ_superface hvis (by
      grind [Fintype.card_fin])
    obtain ⟨c, hcC, hcF⟩ := Finset.exists_of_ssubset hsub
    have hcf : c ∉ Set.range f := by
      grind [Finset.mem_image_of_mem]
    have himage : Finset.univ.image (snoc f c hcf) = C := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        induction i using Fin.lastCases with
        | last => grind [snoc_apply_last]
        | cast j => grind [snoc_apply_castSucc]
      grind [Finset.card_image_of_injective, Fintype.card_fin]
    let g := snoc f c hcf
    have hvg : Finset.univ.image g ∈ Q.scheme.scheme.plan := by grind
    let p' : S α.1 (n + 1) := Q.restrictFace g hvg
    have hp' : typeMap g Q = some p' := typeMap_eq_some g Q hvg
    have hcof : IsCoface p p' := by
      change typeMap Fin.castSuccEmb p' = some p
      grind [typeMap_trans, castSuccEmb_trans_snoc]
    obtain ⟨y, hy, hq⟩ := receive_of_tail hcons hFC hcoin hKpos hres t p ht p' hcof (by
      intro d hd
      exact (congrArg Prod.snd
        (CellScheme.restrictFace.pushGraded_cell Q.scheme.scheme g hvg d)).trans_le (hQK _ hd))
    obtain ⟨u, hgu, hu⟩ := ih Q hQK g (by omega) (snoc t y hy) p' hp' hq
    refine ⟨u, ?_, hu⟩
    have hf : f = Fin.castSuccEmb.trans g := (castSuccEmb_trans_snoc f c hcf).symm
    rw [hf, Function.Embedding.trans_assoc, hgu, castSuccEmb_trans_snoc]

/-- Every finite legal donor with top grades bounded by the characteristic is
received exactly over any literal realized face. -/
theorem receive_cover_of_tail {n m} (Q)
    (hQK : ∀ d, Q.label d = ⊤ → Q.scheme.scheme.grade d ≤ K)
    (f t) (p : S α.1 n)
    (hp : typeMap f Q = some p) (ht : W.eval t = some p) :
    ∃ u : Fin m ↪ M, f.trans u = t ∧ W.eval u = some Q := by
  have hnm : n ≤ m := by
    have := Fintype.card_le_of_embedding f
    grind [Fintype.card_fin]
  exact receive_cover_steps_of_tail hcons hFC hcoin hKpos hres (m - n) Q hQK f (by omega) t p hp ht

end
end VaughtConjecture.Knight.LowOnlyResidualReceiving
