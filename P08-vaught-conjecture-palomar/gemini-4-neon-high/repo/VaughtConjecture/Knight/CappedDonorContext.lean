/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CappedDonorReceiving
public import VaughtConjecture.Knight.CappedDonorFace
public import VaughtConjecture.Knight.ReferenceContextMargin
public import VaughtConjecture.Knight.ReferenceOrbitRow

@[expose] public section

namespace VaughtConjecture.Knight

open TypeTower StageType KnightRealization Value ExtOrd AmalgamationPlan CellScheme.restrictFace

namespace CappedDonor

universe w

variable {M : Type w} {α : LimitStage} {R : KnightRealization α M} {n : ℕ} {t : Fin n ↪ M}

noncomputable def properRequest : ExtOrd → Option BlockRequest
  | some (some β) => some ⟨limitPart β, finitePart β⟩
  | _ => none

noncomputable def donorRequests (q : S α.1 (n + 1)) : List BlockRequest :=
  (List.finRange q.scheme.scheme.card).filterMap fun d => properRequest (q.label d)

theorem mem_donorRequests {q : S α.1 (n + 1)} {r : BlockRequest} :
    r ∈ donorRequests q ↔ ∃ (d : Cell q.scheme.scheme) (β : Ordinal.{0}),
      q.label d = ofOrd β ∧ r = ⟨limitPart β, finitePart β⟩ := by
  unfold donorRequests; rw [List.mem_filterMap]
  constructor
  · rintro ⟨d, -, hd⟩
    rcases ExtOrd.cases (q.label d) with h | h | ⟨β, hβ⟩
    · rw [h] at hd; exact nomatch hd
    · rw [h] at hd; exact nomatch hd
    · rw [hβ] at hd; exact ⟨d, β, hβ, (Option.some.inj hd).symm⟩
  · rintro ⟨d, β, hβ, rfl⟩; exact ⟨d, List.mem_finRange d, by rw [hβ]; rfl⟩

theorem isNonSuccessor_limitPart (δ : Ordinal.{0}) : IsNonSuccessor (limitPart δ) := by
  by_cases h0 : limitPart δ = 0
  · exact Or.inl h0
  · refine Or.inr ?_; rw [Order.isSuccLimit_iff]
    exact ⟨by simpa using h0, Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨δ / Ordinal.omega0, rfl⟩⟩

theorem donorRequests_ok (q : S α.1 (n + 1)) :
    ∀ r ∈ donorRequests q, IsNonSuccessor r.block ∧ r.block < α.1 := by
  intro r hr; obtain ⟨d, β, hβ, rfl⟩ := mem_donorRequests.mp hr
  refine ⟨isNonSuccessor_limitPart β, ?_⟩
  rcases q.label_bound d with h | h
  · rw [hβ, ofOrd_lt_ofOrd] at h; exact (limitPart_le β).trans_lt h
  · exact absurd (hβ ▸ h) (ofOrd_ne_top β)

open Classical in
noncomputable def blocksOf (reqs : List BlockRequest) : Finset Ordinal.{0} :=
  reqs.toFinset.image BlockRequest.block

open Classical in
theorem mem_blocksOf {reqs : List BlockRequest} {μ : Ordinal.{0}} :
    μ ∈ blocksOf reqs ↔ ∃ r ∈ reqs, r.block = μ := by
  simp only [blocksOf, Finset.mem_image, List.mem_toFinset]

noncomputable def blocks (q : S α.1 (n + 1)) : Finset Ordinal.{0} := blocksOf (donorRequests q)

theorem mem_blocks {q : S α.1 (n + 1)} {μ : Ordinal.{0}} :
    μ ∈ blocks q ↔ ∃ r ∈ donorRequests q, r.block = μ := mem_blocksOf

theorem ref_of_referenceContext' (hM : R.IsModel) (p : S α.1 n)
    (hp : R.eval t = some p) (q : S α.1 (n + 1)) (hq : IsCoface p q) {reqs : List BlockRequest}
    (hreqs : ∀ r ∈ reqs, Value.IsNonSuccessor r.block ∧ r.block < α.1)
    (hsub : ∀ r ∈ donorRequests q, r ∈ reqs) (C : ReferenceContext R t reqs)
    (hNmin : n + 1 < C.N) (hcap_pos : ⊥ < C.p₀.label C.capBase)
    (hmargin : ∀ r ∈ reqs, ofOrd (r.block + C.N) < C.p₀.label C.capBase) :
    ∃ (F : C.FullController) (Rf : Ref ↥(blocksOf reqs) n C.N C.m q.scheme C.p₀.scheme),
      Rf.p = q.label ∧ Rf.vact = C.p₀.label ∧ Rf.cap = F.cell ∧ Rf.KA = n ∧
      Rf.A' = Finset.univ.image C.proj ∧ Rf.A = Finset.univ.image Fin.castSuccEmb ∧
      Rf.μ = Subtype.val ∧ Rf.C₀ = Finset.univ ∧ Rf.ref = (fun i => C.repBase i.1) ∧
      Rf.off = (fun i => C.repOff i.1) ∧
      ∃ (hvP : Finset.univ.image Fin.castSuccEmb ∈ q.scheme.scheme.plan)
        (hP : q.scheme.restrictFace Fin.castSuccEmb hvP = p.scheme)
        (hvC : Finset.univ.image C.proj ∈ C.p₀.scheme.scheme.plan)
        (hC : C.p₀.scheme.restrictFace C.proj hvC = p.scheme),
        HEq Rf.face (commonFace Fin.castSuccEmb hvP hP C.proj hvC hC n) := by
  classical
  obtain ⟨F⟩ := C.exists_fullController
  have hcons : typeMap C.proj C.p₀ = some p := by
    have h := hM.consistent C.ctx C.p₀ C.proj C.eval_ctx; rw [C.proj_ctx, hp, knightTower_pull] at h; exact h.symm
  have hvC : Finset.univ.image C.proj ∈ C.p₀.scheme.scheme.plan := (typeMap_isSome_iff _ _).mp (by rw [hcons]; rfl)
  have hC' : C.p₀.restrictFace C.proj hvC = p := Option.some.inj (by rw [← typeMap_eq_some _ _ hvC, hcons])
  have hvP : Finset.univ.image Fin.castSuccEmb ∈ q.scheme.scheme.plan := hq.extendsDomain.visible
  have hP' : q.restrictFace Fin.castSuccEmb hvP = p := Option.some.inj (by rw [← typeMap_eq_some _ _ hvP]; exact hq)
  have hP := congrArg StageType.scheme hP'; have hC := congrArg StageType.scheme hC'
  have hNm : C.N ≤ C.m := by
    have h := C.p₀.scheme.scheme.grade_le_card_scope F.cell
    rwa [show C.p₀.scheme.scheme.grade F.cell = C.N from congrArg Prod.snd F.index,
      show C.p₀.scheme.scheme.scope F.cell = Finset.univ from congrArg Prod.fst F.index,
      Finset.card_univ, Fintype.card_fin] at h
  have hblk (i : ↥(blocksOf reqs)) := mem_blocksOf.mp i.2
  refine ⟨F, {
    arity_lt := hNmin, N_le := hNm, μ := Subtype.val
    μ_limit := fun i => let ⟨r, hr, hrb⟩ := hblk i; hrb ▸ limitPart_eq_self_of_isNonSuccessor (hreqs r hr).1
    μ_inj := Subtype.val_injective, ref := fun i => C.repBase i.1, off := fun i => C.repOff i.1
    off_lt := fun i => let ⟨r, hr, hrb⟩ := hblk i; hrb ▸ C.rep_off_lt r hr
    C₀ := Finset.univ, cap := F.cell, cap_cell := F.index, ref_scope := fun _ => Finset.subset_univ _
    vact := C.p₀.label, vact_respects := C.p₀.respects
    vact_ref := fun i => let ⟨r, hr, hrb⟩ := hblk i; hrb ▸ C.rep_label r hr
    cap_pos := hcap_pos.trans_le F.dominates
    margin := fun i => let ⟨r, hr, hrb⟩ := hblk i; (hrb ▸ hmargin r hr).trans_le F.dominates
    p := q.label, p_respects := q.respects
    p_code := fun d hb ht => by
      rcases ExtOrd.cases (q.label d) with h | h | ⟨β, hβ⟩
      · exact absurd h hb
      · exact absurd h ht
      have hr := hsub _ (mem_donorRequests.mpr ⟨d, β, hβ, rfl⟩)
      exact ⟨⟨limitPart β, mem_blocksOf.mpr ⟨_, hr, rfl⟩⟩, finitePart β, C.offset_lt _ hr,
        hβ.trans (congrArg ofOrd (decomposition β).symm)⟩
    A := Finset.univ.image Fin.castSuccEmb, A' := Finset.univ.image C.proj, KA := n
    A_mem := hvP, A'_mem := hvC
    KA_le_card := by rw [Finset.card_image_of_injective _ Fin.castSuccEmb.injective, Finset.card_univ, Fintype.card_fin]
    KA_le_card' := by rw [Finset.card_image_of_injective _ C.proj.injective, Finset.card_univ, Fintype.card_fin]
    A'_sub := Finset.subset_univ _
    face := commonFace Fin.castSuccEmb hvP hP C.proj hvC hC n
    face_grade := commonFace_grade Fin.castSuccEmb hvP hP C.proj hvC hC n
    face_actual := fun a => by
      rw [commonFace_val Fin.castSuccEmb hvP hP C.proj hvC hC n a]
      exact (StageType.label_castCell hC'.symm _).trans ((StageType.label_castCell hP' _).trans
        (congrArg q.label (toCell_belowEquiv_symm_val _ _ _ _ a)))
    face_respects := fun k hk r => (commonFace_respects Fin.castSuccEmb hvP hP C.proj hvC hC k r).trans
      (Iff.of_eq (congrArg (RespectsSemanticsBelow q.scheme.rows _) (funext fun a =>
        congrArg r (Subtype.ext (commonFace_val_congr Fin.castSuccEmb hvP hP C.proj hvC hC k a _ rfl))))) },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvP, hP, hvC, hC, HEq.rfl⟩

theorem exists_ref_above_cut_min (hM : R.IsModel) (p : S α.1 n) (hp : R.eval t = some p)
    (q : S α.1 (n + 1)) (hq : IsCoface p q) (ν : Ordinal.{0}) (hν : ν < α.1) (Nmin : ℕ) :
    ∃ (C : ReferenceContext R t (⟨limitPart ν, finitePart ν⟩ :: donorRequests q))
      (F : C.FullController)
      (Rf : Ref ↥(blocksOf (⟨limitPart ν, finitePart ν⟩ :: donorRequests q)) n C.N C.m q.scheme C.p₀.scheme),
      Rf.p = q.label ∧ Rf.vact = C.p₀.label ∧ Rf.cap = F.cell ∧ Rf.KA = n ∧
      Rf.A' = Finset.univ.image C.proj ∧ Rf.A = Finset.univ.image Fin.castSuccEmb ∧
      Rf.μ = Subtype.val ∧ Rf.C₀ = Finset.univ ∧ Rf.ref = (fun i => C.repBase i.1) ∧
      Rf.off = (fun i => C.repOff i.1) ∧
      (∃ (hvP : Finset.univ.image Fin.castSuccEmb ∈ q.scheme.scheme.plan)
        (hP : q.scheme.restrictFace Fin.castSuccEmb hvP = p.scheme)
        (hvC : Finset.univ.image C.proj ∈ C.p₀.scheme.scheme.plan)
        (hC : C.p₀.scheme.restrictFace C.proj hvC = p.scheme),
        HEq Rf.face (commonFace Fin.castSuccEmb hvP hP C.proj hvC hC n)) ∧
      C.m = C.N ∧ Nmin < C.N ∧ n + 1 < C.N ∧
      ofOrd ν < Rf.cut Rf.vactL ∧ Rf.cut Rf.vactL < Rf.vact Rf.cap := by
  set reqs : List BlockRequest := ⟨limitPart ν, finitePart ν⟩ :: donorRequests q
  have hreqs : ∀ r ∈ reqs, Value.IsNonSuccessor r.block ∧ r.block < α.1 := fun r hr =>
    (List.mem_cons.mp hr).elim (fun h => h ▸ ⟨isNonSuccessor_limitPart ν, (limitPart_le ν).trans_lt hν⟩)
      (donorRequests_ok q r)
  obtain ⟨C, hmax, hcap_pos, hmargin, hm⟩ := exists_referenceContext_margin' hM p hp reqs hreqs (max (n + 1) Nmin)
  have hNmin : n + 1 < C.N := (le_max_left _ _).trans_lt hmax
  obtain ⟨F, Rf, h1, h2, h3, h4, h5, h6, hμ, h7, h8, h9, hface⟩ :=
    ref_of_referenceContext' hM p hp q hq hreqs (fun _ hr => List.mem_cons_of_mem _ hr) C hNmin hcap_pos hmargin
  refine ⟨C, F, Rf, h1, h2, h3, h4, h5, h6, hμ, h7, h8, h9, hface, hm,
    (le_max_right _ _).trans_lt hmax, hNmin, ?_, Ref.cut_actual_lt_cap (R := Rf)⟩
  rw [Rf.cut_actual]
  refine lt_of_lt_of_le ?_ (Finset.le_sup (f := fun i : ↥(blocksOf reqs) => ofOrd (Rf.μ i + C.N))
    (Finset.mem_univ ⟨limitPart ν, mem_blocksOf.mpr ⟨_, List.mem_cons_self, rfl⟩⟩))
  rw [hμ]; change ofOrd ν < ofOrd (limitPart ν + C.N); rw [ofOrd_lt_ofOrd]
  exact (decomposition ν).symm.trans_lt ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (C.offset_lt _ List.mem_cons_self)))

end CappedDonor

end VaughtConjecture.Knight
