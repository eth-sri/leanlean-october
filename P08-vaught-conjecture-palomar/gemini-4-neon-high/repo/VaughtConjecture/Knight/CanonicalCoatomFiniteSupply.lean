/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CoatomBoundaryPresentation
public import VaughtConjecture.Knight.CanonicalRecursiveTower
public import VaughtConjecture.Knight.MaximalFullLayer
public import VaughtConjecture.Knight.Coface

@[expose] public section

namespace VaughtConjecture.Knight.CanonicalCoatomSupply
open Transform Value ExtOrd AmalgamationPlan AmalgamatedBoundaryPlan SemSchemeBoundaryInput CoatomBoundaryExtension
noncomputable section

private structure Seed {n m : ℕ} {s : Step (Finset.univ : Finset (Fin (n + 2)))} (I : Input s m (n + 1) (n + 1)) where
  scheme : CellScheme (ι := Fin (n + 2)) Finset.univ
  rows : Semantics scheme
  plan : scheme.plan = I.boundary.plan
  boundary : Cell I.boundary ↪o Cell scheme
  index : ∀ d, scheme.cell (boundary d) = I.boundary.cell d
  exhaustive : ∀ (B : Finset (Fin (n + 2))), ¬ Finset.univ ⊆ B → ∀ z, scheme.scope z ⊆ B → ∃ d, boundary d = z
  row : ∀ c (d : I.boundary.below (I.boundary.cell c)),
    rows.E (boundary c) ⟨boundary d.1, by rw [index, index]; exact d.2⟩ = I.rows.E c d
  consistent : rows.IsConsistent
  coded : rows.IsCoded
  bountiful : rows.IsBountiful
  grade : ∀ d, scheme.grade d ≤ n + 1
  complete : ∀ J ∈ Plan.gradedPlan scheme.plan, J.2 ≤ n + 1 → ∃ d, scheme.cell d = J
  extend_whole : ∀ p, RespectsSemantics I.rows p → ∃ q, RespectsSemantics rows q ∧ ∀ d, q (boundary d) = p d

private theorem install {α : Ordinal.{0}} (hα : Order.IsSuccLimit α) {n : ℕ} (C : CoatomPair n)
    {pa pb : S α (n + 1)} (h : C.Compatible pa pb)
    (F : Seed (CoatomBoundaryPresentation.of_compatible C h).input) :
    ∃ t : S α (n + 2), C.IsAmalgam pa pb t ∧ t.HasMaximalFullCell := by
  let I := (CoatomBoundaryPresentation.of_compatible C h).input
  have hcompat : ∀ i, pa.label (I.shared.f i) = pb.label (I.shared.g i) := fun i => by
    let r := Classical.choose h
    have hfl {a b : ℕ} (p : S α b) (q : S α a) (f : Fin a ↪ Fin b) (hv) (hs) (hm : typeMap f p = some q) (d) :
        p.label (faceMap p.scheme q.scheme f hv hs d) = q.label d := by
      have he : p.restrictFace f hv = q := Option.some.inj ((typeMap_eq_some f p hv).symm.trans hm); subst q; rfl
    exact (hfl pa r C.g₁ _ _ (Classical.choose_spec h).1 i).trans (hfl pb r C.g₂ _ _ (Classical.choose_spec h).2 i).symm
  have hht : n + 2 ≤ (Finset.univ : Finset (Fin (n + 2))).card := by simp
  let Sc := MaximalFullLayer.scheme F.scheme (n + 1) (n + 2) (by omega) hht
  let old := MaximalFullLayer.old F.scheme (n + 1) (n + 2) (by omega) hht
  let apex := MaximalFullLayer.apex F.scheme (n + 1) (n + 2) (by omega) hht
  obtain ⟨r, hr, hre⟩ := F.extend_whole (I.paste pa.label pb.label) (I.paste_respects pa.respects pb.respects hcompat)
  obtain ⟨out, u, hc, hb, hcode, hu, he, hread, htop⟩ :=
    MaximalFullLayer.exists_active F.scheme F.rows (n + 1) (n + 2) F.grade (by omega) hht (by omega) F.consistent F.bountiful F.coded hr
  have hcomp : Sc.IsComplete := MaximalFullLayer.complete F.scheme (n + 1) (n + 2) (by omega) hht fun J hJ hne =>
    F.complete J hJ (by
      have hg := (Plan.mem_gradedPlan.mp hJ).2.2
      have hs := F.scheme.isPlan.subset_of_mem (Plan.mem_gradedPlan.mp hJ).1
      have hcard := Finset.card_le_card hs
      have ha : (Finset.univ : Finset (Fin (n + 2))).card = n + 2 := by simp
      by_contra hh
      exact hne (Prod.ext (Finset.eq_of_subset_of_card_le hs (by dsimp only; omega)) (by dsimp only; omega)))
  let t : S α (n + 2) := ⟨⟨Sc, out, hcode, hc, hb, hcomp⟩, fun d => truncExt α (u d), fun _ => truncExt_bound _ _, hu.truncate hα⟩
  have bidx (d : Cell I.boundary) : Sc.cell (old (F.boundary d)) = I.boundary.cell d :=
    (MaximalFullLayer.old_index _ _ _ _ _ _).trans (F.index d)
  have bord : StrictMono (fun d => old (F.boundary d)) := (SourceLayerCarrier.old_order _ _ _ _ _).comp F.boundary.strictMono
  have mkTypeMap {p : S α (n + 1)} (f : Fin (n + 1) ↪ Fin (n + 2)) {B : Finset (Fin (n + 2))} (hB : Finset.univ.image f = B)
      (hBn : ¬ Finset.univ ⊆ B) (G : ExactSemanticFace (PointImageSemantics.rows p.scheme.scheme f hB p.scheme.rows) I.rows)
      (hGord : StrictMono G.map) (hGplan : Plan.restrictPlan I.boundary.plan B = p.scheme.scheme.plan.image (Finset.image f))
      (hGread : ∀ d : Cell p.scheme.scheme, r (F.boundary (G.map d)) = p.label d) : typeMap f t = some p := by
    have hplan : Plan.restrictPlan t.scheme.scheme.plan B = p.scheme.scheme.plan.image (Finset.image f) := by
      change Plan.restrictPlan F.scheme.plan B = _; rw [F.plan, hGplan]
    have hv : Finset.univ.image f ∈ t.scheme.scheme.plan := by
      have hh : B ∈ Plan.restrictPlan t.scheme.scheme.plan B := by
        rw [hplan, ← hB]; exact Finset.mem_image.mpr ⟨_, p.scheme.scheme.isPlan.domain_mem, rfl⟩
      exact hB ▸ (Finset.mem_inter.mp hh).1
    let emb : Cell p.scheme.scheme ↪ Cell Sc := ⟨fun d => old (F.boundary (G.map d)), bord.injective.comp G.map.injective⟩
    have hidx (c : Cell p.scheme.scheme) : Sc.cell (emb c) = (OrderedFaceBoundary.pointImage p.scheme.scheme f hB).cell c :=
      (bidx _).trans (G.index c)
    have hvis (c : Cell p.scheme.scheme) : Sc.scope (emb c) ⊆ Finset.univ.image f := by
      change (Sc.cell (emb c)).1 ⊆ _; rw [hidx c]; exact Finset.image_subset_image (Finset.subset_univ _)
    refine typeMap_eq_some_of_emb f t p hv emb (bord.comp hGord) hvis (fun z hz => ?_)
      (Finset.image_injective (Finset.image_injective f.injective) (by rw [image_restrictFace_plan, hB, hplan]))
      (fun c => Prod.ext (Finset.image_injective f.injective (by rw [CellScheme.image_pullCell_fst _ _ (hvis c)]; exact congrArg Prod.fst (hidx c)))
        (show Sc.grade (emb c) = p.scheme.scheme.grade c from congrArg Prod.snd (hidx c)))
      (fun c => by change truncExt α (u (old (F.boundary (G.map c)))) = p.label c; rw [hread, hGread]; exact truncExt_id_of_bound (p.label_bound c))
      (fun c d d' hd => by
        let e := G.belowMap c (PointImageSemantics.belowEquiv p.scheme.scheme f hB c d)
        let e' : F.scheme.below (F.scheme.cell (F.boundary (G.map c))) := ⟨F.boundary e.1, by rw [F.index, F.index]; exact e.2⟩
        exact (congrArg (out.E (emb c)) (Subtype.ext hd)).trans ((he (F.boundary (G.map c)) e').trans ((F.row (G.map c) e).trans (G.row c _))))
    have hzB : Sc.scope z ⊆ B := hB ▸ hz
    have hne : Sc.cell z ≠ (Finset.univ, n + 2) := fun hh => hBn (by change (Sc.cell z).1 ⊆ B at hzB; simpa only [hh] using hzB)
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence F.scheme Unit (n + 2) (by omega) hht z hne
    obtain ⟨d, rfl⟩ := F.exhaustive B hBn x (by change (Sc.cell (old x)).1 ⊆ B at hzB; rwa [MaximalFullLayer.old_index] at hzB)
    obtain ⟨c, rfl⟩ := G.exhaustive d (by change (Sc.cell (old (F.boundary d))).1 ⊆ B at hzB; rwa [bidx] at hzB)
    exact ⟨c, rfl⟩
  refine ⟨t, ⟨mkTypeMap I.placeLeft I.imageLeft (fun hh => Finset.notMem_erase _ Finset.univ (hh (Finset.mem_univ _))) I.leftFace I.left_order I.planLeft
      (fun d => (hre _).trans (I.paste_left _ _ d)),
    mkTypeMap I.placeRight I.imageRight (fun hh => Finset.notMem_erase _ Finset.univ (hh (Finset.mem_univ _))) I.rightFace I.right_order I.planRight
      (fun d => (hre _).trans (I.paste_right _ _ hcompat d))⟩,
    ⟨apex, congrArg Prod.snd (MaximalFullLayer.apex_index _ _ _ _ _), fun d => by
      change truncExt α (u d) ≤ truncExt α (u apex); rw [htop, truncExt_id_of_bound (Or.inr rfl)]; exact le_top⟩⟩

private theorem oldLifts {ι : Type*} [DecidableEq ι] {A : Finset ι} {s : Step A} {m nL nR : ℕ} (I : Input s m nL nR) :
    CanonicalCoatomBountiful.OldLifts I.rows := fun CI BJ hCI hBJ hB h =>
  if he : CI = BJ then he ▸ lift_refl else I.proper_lift hCI hBJ h he hB

private def seedOne {m : ℕ} {s : Step (Finset.univ : Finset (Fin 2))} (I : Input s m 1 1) : Seed I :=
  have h1 : 1 ≤ (Finset.univ : Finset (Fin 2)).card := by simp
  have hg (d : Cell I.boundary) : I.boundary.grade d ≤ 1 := by simpa only [max_self] using I.grade_le d
  { scheme := CanonicalOneCoatom.scheme I.rows h1
    rows := CanonicalOneCoatom.rows I.rows h1 I.proper hg
    plan := rfl
    boundary := OrderEmbedding.ofStrictMono (CanonicalOneCoatom.old I.rows h1) (SourceLayerCarrier.old_order _ _ _ _ _)
    index d := SourceLayerCarrier.cell_toCell _ _ _ _ _ (.inl d)
    exhaustive B hB z hz := by
      have hn : (CanonicalOneCoatom.scheme I.rows h1).cell z ≠ (Finset.univ, 1) :=
        fun he => hB (by change ((CanonicalOneCoatom.scheme I.rows h1).cell z).1 ⊆ B at hz; simpa only [he] using hz)
      obtain ⟨d, hd⟩ := SourceLayerCarrier.old_occurrence I.boundary (CanonicalFieldLayer.Profile I.rows 1 (Cell I.boundary) id) 1 (by decide) h1 z hn
      exact ⟨d, hd.symm⟩
    row c d := CanonicalFieldLayer.inherited_row I.rows 1 (Cell I.boundary) id (by decide) h1 I.proper hg c d
    consistent := CanonicalFieldLayer.consistent I.rows 1 (Cell I.boundary) id (by decide) h1 I.proper hg I.consistent
    coded := CanonicalSeedCoding.fieldLayer I.rows 1 (Cell I.boundary) id (by decide) h1 I.proper hg I.coded
    bountiful := CanonicalOneCoatom.bountiful I.rows h1 I.proper hg (oldLifts I) I.left_visible I.right_visible
      (fun h => Finset.notMem_erase s.a Finset.univ (h.symm ▸ s.ha))
      (fun h => Finset.notMem_erase s.b Finset.univ (h.symm ▸ s.hb))
      (by rw [I.card_left]) (by rw [I.card_right]) I.intersection_visible (fun _ hC hCA => I.proper_scope_cover hC hCA)
      fun C hC hCA hCc => I.complete_proper (Plan.mem_gradedPlan.mpr ⟨hC, (by decide : 0 < 1), hCc⟩) hCA
    grade := CanonicalFieldLayer.max_grade I.rows 1 (Cell I.boundary) id (by decide) h1 hg
    complete J hJ hj := by
      have hj1 : J.2 = 1 := by have := (Plan.mem_gradedPlan.mp hJ).2.1; omega
      by_cases hfull : J.1 = Finset.univ
      · let q : CanonicalFieldLayer.Profile I.rows 1 (Cell I.boundary) id :=
          ⟨fun _ => ⊥, ⟨fun _ => (extVisibilityReplace_bot _ _).symm,
            fun c => by simpa only [Function.comp_apply, min_self] using TransformsTo.to_bot (I.rows.E c), fun _ b _ _ => ⟨b, rfl, le_rfl⟩⟩, rfl, fun _ => bot_ne_top⟩
        exact ⟨(CanonicalFieldLayer.controller I.rows 1 (Cell I.boundary) id (by decide) h1 q).1,
          (CanonicalFieldLayer.controller I.rows 1 (Cell I.boundary) id (by decide) h1 q).2.trans (Prod.ext hfull.symm hj1.symm)⟩
      · obtain ⟨d, hd⟩ := I.complete_proper hJ hfull
        exact ⟨CanonicalOneCoatom.old I.rows h1 d, (SourceLayerCarrier.cell_toCell _ _ _ _ _ (.inl d)).trans hd⟩
    extend_whole _ hp := CanonicalOneCoatom.exists_whole I.rows h1 I.proper hg hp }

private def seedHigher {m k : ℕ} {s : Step (Finset.univ : Finset (Fin (k + 3)))} (I : Input s m (k + 2) (k + 2)) : Seed I :=
  have hA : k + 2 ≤ (Finset.univ : Finset (Fin (k + 3))).card := by simp
  have hg (d : Cell I.boundary) : I.boundary.grade d ≤ k + 2 := by simpa only [max_self] using I.grade_le d
  { scheme := CanonicalRecursiveTower.carrier I.rows k hA
    rows := CanonicalRecursiveTower.rows I.rows I.proper k hA
    plan := CanonicalRecursiveTower.plan_eq I.rows (k + 2) hA
    boundary := CanonicalRecursiveTower.boundary I.rows (k + 2) hA
    index := CanonicalRecursiveTower.boundary_cell I.rows (k + 2) hA
    exhaustive B hB z hz := by
      rcases RecursiveSourceCarrier.classify I.boundary (CanonicalRecursiveTower.Profile I.rows) (k + 2) hA z with ⟨d, hd⟩ | ⟨_, _, _, he⟩
      · exact ⟨d, hd⟩
      · exact (hB (by change ((CanonicalRecursiveTower.carrier I.rows k hA).cell z).1 ⊆ B at hz; simpa only [he] using hz)).elim
    row := CanonicalRecursiveTower.literal_row I.rows I.proper k hA
    consistent := CanonicalRecursiveTower.consistent I.rows I.proper I.consistent k hA
    coded := CanonicalRecursiveTower.coded I.rows I.proper I.coded k hA
    bountiful := EffectiveGradeLifting.bountiful_of_bounded_same_grade
      (CanonicalRecursiveTower.grade_bound I.rows (k + 2) hA hg) (by omega) fun C B j hC hB hj hCB =>
        (GradeCutLifting.lift_iff (CanonicalRecursiveTower.rows I.rows I.proper k hA) (k + 2) (I := (C, j)) (J := (B, j)) ⟨hCB, le_rfl⟩ hj).mp
          (CoatomBoundaryExtension.lift_of_bountiful
            (CanonicalRecursiveTower.bountiful_all I.rows I.proper (oldLifts I) I.left_visible I.right_visible
              (fun h => Finset.notMem_erase s.a Finset.univ (h.symm ▸ s.ha))
              (fun h => Finset.notMem_erase s.b Finset.univ (h.symm ▸ s.hb))
              I.intersection_visible (fun _ hC hCA => I.proper_scope_cover hC hCA) k hA
              (by rw [I.card_left]) (by rw [I.card_right])
              fun C hC hCA i hi hiC _ => I.complete_proper (Plan.mem_gradedPlan.mpr ⟨hC, hi, hiC⟩) hCA) hC hB ⟨hCB, le_rfl⟩)
    grade := CanonicalRecursiveTower.grade_bound I.rows (k + 2) hA hg
    complete := CanonicalRecursiveTower.complete_through I.rows (k + 2) hA fun _ h hA' => I.complete_proper h hA'
    extend_whole p hp := by
      let all (d : Cell (CanonicalRecursiveTower.carrier I.rows k hA)) : (CanonicalRecursiveTower.carrier I.rows k hA).below (Finset.univ, k + 2) :=
        ⟨d, Finset.subset_univ _, CanonicalRecursiveTower.grade_bound I.rows (k + 2) hA hg d⟩
      obtain ⟨r, hr, he⟩ := CanonicalRecursiveTower.exists_top_section I.rows I.proper k hA (hp.toBelow (Finset.univ, k + 2))
      exact ⟨fun d => r (all d), hr.toRespects fun d => (all d).2,
        fun d => he ⟨d, Finset.subset_univ _, hg d⟩⟩ }

theorem supply {α : Ordinal.{0}} (hα : Order.IsSuccLimit α) : MaximalCoatomAmalgamationSupply α := by
  intro n C pa pb h
  cases n with
  | zero => exact install hα C h (seedOne _)
  | succ k => exact install hα C h (seedHigher _)

end
end VaughtConjecture.Knight.CanonicalCoatomSupply
