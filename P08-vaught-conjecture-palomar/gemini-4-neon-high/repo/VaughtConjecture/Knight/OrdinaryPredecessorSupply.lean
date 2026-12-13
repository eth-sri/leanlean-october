/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.AmalgamatedBoundaryPlan
public import VaughtConjecture.Knight.CanonicalOneCoatom
public import VaughtConjecture.Knight.CanonicalRecursiveTower
public import VaughtConjecture.Knight.GradeCutBoundary
public import VaughtConjecture.Knight.MaximalFullLayer
public import VaughtConjecture.Knight.OrbitSupportSubstitution
public import VaughtConjecture.Knight.WholeDonorOrdinarySections

/-! # Constructed ordinary predecessor for the final receiving installer -/

@[expose] public section

namespace VaughtConjecture.Knight.OrdinaryPredecessorSupply
open AmalgamationPlan Transform Value ExtOrd CoatomBoundaryExtension
open SourcePrefixRows OrbitPrefixSupport AmalgamatedBoundaryPlan SourceLayerCarrier
open OrderedFaceBoundary (total total_below pushRow pushRow_at pushRow_outside)
noncomputable section

def OwnerClassification {ι X : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
    (sem : Semantics D) (original : X → Cell D) : Prop :=
  ∀ c : Cell D, (∀ d, SharpWitnessComposition.Short (D.grade c) (sem.E c d)) ∨
    ∀ d : D.below (D.cell c), ∃ x, original x = d.1

/-! ## Scope restriction without renaming points -/
section ScopeBdy
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A) (B : Finset ι) (hB : B ∈ D.plan)

def sbInv : Finset (Cell D) := Finset.univ.filter (fun d => D.scope d ⊆ B)

def sbScheme : CellScheme B where
  plan := Plan.restrictPlan D.plan B
  isPlan := Plan.restrict_isPlan D.isPlan hB
  card := (sbInv D B).card
  cell c := D.cell ((sbInv D B).orderEmbOfFin rfl c)
  cell_mem c := by
    obtain ⟨hs, hk, hc⟩ := Plan.mem_gradedPlan.mp (D.cell_mem ((sbInv D B).orderEmbOfFin rfl c))
    exact Plan.mem_gradedPlan.mpr ⟨Finset.mem_inter.mpr
      ⟨hs, Finset.mem_powerset.mpr (Finset.mem_filter.mp ((sbInv D B).orderEmbOfFin_mem rfl c)).2⟩,
      hk, hc⟩

def sbToCell : Cell (sbScheme D B hB) ↪o Cell D := (sbInv D B).orderEmbOfFin rfl

theorem sbScope (d : Cell (sbScheme D B hB)) : D.scope (sbToCell D B hB d) ⊆ B :=
  (Finset.mem_filter.mp ((sbInv D B).orderEmbOfFin_mem rfl d)).2

theorem sbExhaustive {d : Cell D} (hd : D.scope d ⊆ B) : ∃ c, sbToCell D B hB c = d := by
  have hm : d ∈ Set.range ((sbInv D B).orderEmbOfFin (k := (sbInv D B).card) rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
  exact hm

def sbBelowEquiv (BJ : Finset ι × ℕ) (hBJ : BJ.1 ⊆ B) : (sbScheme D B hB).below BJ ≃ D.below BJ :=
  Equiv.ofBijective (fun d => ⟨sbToCell D B hB d.1, d.2⟩) ⟨
    fun _ _ hab => Subtype.ext ((sbToCell D B hB).injective (congrArg (fun z : D.below BJ => z.1) hab)),
    fun d => let ⟨c, hc⟩ := sbExhaustive D B hB (d.2.1.trans hBJ)
      ⟨⟨c, by show GradedLe (D.cell (sbToCell D B hB c)) BJ; rw [hc]; exact d.2⟩, Subtype.ext hc⟩⟩

def sbRows (sem : Semantics D) : Semantics (sbScheme D B hB) where
  E c d := sem.E (sbToCell D B hB c) (sbBelowEquiv D B hB ((sbScheme D B hB).cell c) (sbScope D B hB c) d)
  orderly c _ := sem.orderly (sbToCell D B hB c) _

theorem sbRespectsIff (sem : Semantics D) (BJ : Finset ι × ℕ) (hBJ : BJ.1 ⊆ B)
    (p : (sbScheme D B hB).below BJ → ExtOrd) :
    RespectsSemanticsBelow (sbRows D B hB sem) BJ p ↔
      RespectsSemanticsBelow sem BJ (p ∘ (sbBelowEquiv D B hB BJ hBJ).symm) :=
  respects_iff_of_equiv (sbBelowEquiv D B hB BJ hBJ) (fun _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ _ => rfl) p

end ScopeBdy

/-! ## Local scope operator and mute completion -/
section LocalOp
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}

structure CoreBase (sem : Semantics D) where
  carrier : CellScheme A
  rows : Semantics carrier
  plan : carrier.plan = D.plan
  original : Cell D ↪o Cell carrier
  index : ∀ d, carrier.cell (original d) = D.cell d
  row : ∀ (c : Cell D) (d : D.below (D.cell c)),
    rows.E (original c) ⟨original d.1, by rw [index, index]; exact d.2⟩ = sem.E c d
  consistent : rows.IsConsistent
  coded : rows.IsCoded

structure LocalBase (sem : Semantics D) (k : ℕ) extends CoreBase sem where
  coverage : ∀ d, (∃ c, original c = d) ∨ carrier.scope d = A
  bountiful : rows.IsBountiful
  short : ∀ c, carrier.scope c = A → ∀ d, SharpWitnessComposition.Short (carrier.grade c) (rows.E c d)
  render : ∀ {p : Cell D → ExtOrd}, RespectsSemantics sem p → (∀ d, p d ≠ ⊤) →
    Finset ExtOrd → ExtOrd → Cell carrier → ExtOrd
  readback : ∀ {p} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤)
    {G θ}, (∀ z ∈ G, SelfVis k z) → SelfVis k θ → ∀ d, render hp ht G θ (original d) = p d
  lawful : ∀ {p} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤)
    {G θ}, (∀ z ∈ G, SelfVis k z) → SelfVis k θ → RespectsSemantics rows (render hp ht G θ)
  bound : ∀ {p} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤)
    {G θ}, SelfVis k θ → (∀ d, p d ≤ θ) → ∀ d, render hp ht G θ d ≤ θ
  support : ∀ {p} (hp : RespectsSemantics sem p) (ht : ∀ d, p d ≠ ⊤)
    {G : Finset ExtOrd} {θ : ExtOrd} {K : ℕ}, k ≤ K → θ ∈ G → ∀ d,
    Supported K (G : Set ExtOrd) p (render hp ht G θ d)
  agreement : ∀ {p q} (hp : RespectsSemantics sem p) (htp : ∀ d, p d ≠ ⊤)
    (hq : RespectsSemantics sem q) (htq : ∀ d, q d ≠ ⊤) {G θ γ},
    (∀ z ∈ G, SelfVis k z) → SelfVis k θ → γ ∈ G → γ ≤ θ → Agree p q γ →
    Agree (render hp htp G θ) (render hq htq G θ) γ

structure PreCore (sem : Semantics D) (k : ℕ) extends LocalBase sem k where
  grade : ∀ d, carrier.grade d ≤ k
  complete : ∀ J ∈ Plan.gradedPlan carrier.plan, J.2 ≤ k → ∃ d, carrier.cell d = J

structure LocalCore (sem : Semantics D) (k : ℕ) extends LocalBase sem k where
  complete : carrier.IsComplete
  highest_mute : ∀ c, carrier.grade c = k → ∀ d, rows.E c d = ⊥

def PreCore.finish {sem : Semantics D} {k : ℕ} (S : PreCore sem k)
    (hk : 0 < k) (hcard : A.card = k + 1) : LocalCore sem (k + 1) := by
  have hlt : k < k + 1 := Nat.lt_succ_self k
  let K := MaximalFullLayer.scheme S.carrier k (k + 1) hlt hcard.ge
  let R := MaximalFullLayer.base S.carrier S.rows k (k + 1) S.grade hlt hcard.ge
  let old := MaximalFullLayer.old S.carrier k (k + 1) hlt hcard.ge
  let apex := MaximalFullLayer.apex S.carrier k (k + 1) hlt hcard.ge
  have hold_idx (c) : K.cell (old c) = S.carrier.cell c := MaximalFullLayer.old_index _ _ _ _ _ c
  have hinh := MaximalFullLayer.inherited_row S.carrier S.rows k (k + 1) S.grade hlt hcard.ge
  have hcov (d : Cell K) : (∃ c, d = old c) ∨ d = apex := by
    obtain ⟨x, rfl⟩ := (enumeration S.carrier Unit (k + 1) (MaximalFullLayer.positive k (k + 1) hlt) hcard.ge).surjective d
    cases x with | inl c => exact Or.inl ⟨c, rfl⟩ | inr u => cases u; exact Or.inr rfl
  let ext (p : Cell S.carrier → ExtOrd) : Cell K → ExtOrd :=
    fun d => Sum.elim p (fun _ => ⊥) (toOcc S.carrier Unit (k + 1) (MaximalFullLayer.positive k (k + 1) hlt) hcard.ge d)
  have hext_old (p c) : ext p (old c) = p c := by simp only [ext, old, MaximalFullLayer.old, toOcc_toCell, Sum.elim_inl]
  have hext_apex (p) : ext p apex = ⊥ := by simp only [ext, apex, MaximalFullLayer.apex, toOcc_toCell, Sum.elim_inr]
  have hapex_row (d : K.below (K.cell apex)) : R.E apex d = ⊥ := by
    simp only [R, MaximalFullLayer.base, apex, MaximalFullLayer.apex,
      SeparatedSourceLayerCarrier.base, toOcc_toCell, SeparatedSourceLayerCarrier.oldTable]
  have hle : k ≤ k + 1 := Nat.le_succ k
  refine {
    carrier := K, rows := R, plan := S.plan
    original := S.original.trans (OrderEmbedding.ofStrictMono old (old_order _ _ _ _ _))
    index := fun d => (hold_idx _).trans (S.index d)
    coverage := fun d => by
      rcases hcov d with ⟨c, rfl⟩ | rfl
      · exact (S.coverage c).imp (fun ⟨a, h⟩ => ⟨a, congrArg old h⟩) fun ha => (congrArg Prod.fst (hold_idx c)).trans ha
      · exact Or.inr (congrArg Prod.fst (MaximalFullLayer.apex_index S.carrier k (k + 1) hlt hcard.ge))
    row := fun c d => (hinh (S.original c) ⟨S.original d.1, by rw [S.index, S.index]; exact d.2⟩).trans (S.row c d)
    consistent := MaximalFullLayer.consistent _ _ _ _ _ _ _ S.consistent
    coded := MaximalFullLayer.coded _ _ _ _ _ _ _ S.coded
    bountiful := MaximalFullLayer.bountiful _ _ _ _ _ _ _ hk S.bountiful
    complete := MaximalFullLayer.complete S.carrier k (k + 1) hlt hcard.ge fun J hJ hne =>
      S.complete J hJ <| by
        have hm := Plan.mem_gradedPlan.mp hJ
        have hsub := S.carrier.isPlan.subset_of_mem hm.1
        have hcc := Finset.card_le_card hsub; have hgr := hm.2.2
        by_contra hn
        have he : J.1 = A := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hne (Prod.ext he (by omega))
    short := fun c hc d => by
      rcases hcov c with ⟨c, rfl⟩ | rfl
      · obtain ⟨e, rfl⟩ := (MaximalFullLayer.ownerEquiv S.carrier k (k + 1) S.grade hlt hcard.ge c).surjective d
        rw [hinh]; change SharpWitnessComposition.Short (K.cell (old c)).2 _; rw [hold_idx]
        exact S.short c ((congrArg Prod.fst (hold_idx c)).symm.trans hc) e
      · rw [hapex_row]; exact Or.inl rfl
    highest_mute := fun c hc d => by
      rcases hcov c with ⟨c, rfl⟩ | rfl
      · have : K.grade (old c) = S.carrier.grade c := congrArg Prod.snd (hold_idx c)
        have := S.grade c; omega
      · exact hapex_row d
    render := fun {_} hp ht G θ => ext (S.render hp ht G θ)
    readback := fun {_} hp ht {_ _} hG hθ d => (hext_old _ _).trans
      (S.readback hp ht (fun z hz => selfVis_mono (hG z hz) hle) (selfVis_mono hθ hle) d)
    lawful := fun {_} hp ht {G θ} hG hθ => by
      obtain ⟨r, hr, hold, hnew⟩ := HighLayerBountiful.exists_zero_tail S.carrier Unit (k + 1)
        (MaximalFullLayer.positive k (k + 1) hlt) hcard.ge k S.grade hlt S.rows R hinh
        (S.lawful hp ht (fun z hz => selfVis_mono (hG z hz) hle) (selfVis_mono hθ hle))
      have he : ext (S.render hp ht G θ) = r := funext fun d => by
        rcases hcov d with ⟨c, rfl⟩ | rfl
        · exact (hext_old _ c).trans (hold c).symm
        · exact (hext_apex _).trans (hnew ()).symm
      exact he.symm ▸ hr
    bound := fun {_} hp ht {_ _} hθ hb d => by
      rcases hcov d with ⟨c, rfl⟩ | rfl
      · rw [hext_old]; exact S.bound hp ht (selfVis_mono hθ hle) hb c
      · rw [hext_apex]; exact bot_le
    support := fun {_} hp ht {_ _ _} hK hθ d => by
      rcases hcov d with ⟨c, rfl⟩ | rfl
      · rw [hext_old]; exact S.support hp ht (hle.trans hK) hθ c
      · rw [hext_apex]; exact Or.inl rfl
    agreement := fun {_ _} hp htp hq htq {_ _ _} hG hθ hγ hγθ hag d => by
      rcases hcov d with ⟨c, rfl⟩ | rfl
      · simp only [hext_old]
        exact S.agreement hp htp hq htq (fun z hz => selfVis_mono (hG z hz) hle)
          (selfVis_mono hθ hle) hγ hγθ hag c
      · simp only [hext_apex] }

theorem step_left_proper (s : Step A) : A.erase s.a ≠ A :=
  fun he => Finset.notMem_erase s.a A (he.symm ▸ s.ha)
theorem step_right_proper (s : Step A) : A.erase s.b ≠ A :=
  fun he => Finset.notMem_erase s.b A (he.symm ▸ s.hb)
theorem step_cov (s : Step A) (T : Finset ι) (hT : T ∈ s.plan) (hTA : T ≠ A) :
    T ⊆ A.erase s.a ∨ T ⊆ A.erase s.b := by
  rcases Finset.mem_union.mp hT with hT | hT
  · exact (Finset.mem_union.mp hT).imp s.left_plan.subset_of_mem s.right_plan.subset_of_mem
  · exact (hTA (Finset.mem_singleton.mp hT)).elim

structure Ready (sem : Semantics D) : Prop where
  proper : ∀ d : Cell D, D.scope d ≠ A
  consistent : sem.IsConsistent
  coded : sem.IsCoded
  lifts : CanonicalCoatomBountiful.OldLifts sem
  complete : ∀ J ∈ Plan.gradedPlan D.plan, J.1 ≠ A → ∃ d, D.cell d = J

def buildRaw (sem : Semantics D) (H : Ready sem) (k : ℕ) (hk : 0 < k)
    (hcard : A.card = k + 1) : PreCore sem k := by
  let s := Classical.choose (exists_step D.isPlan (by omega : 2 ≤ A.card))
  have hplan : D.plan = s.plan := (Classical.choose_spec (exists_step D.isPlan (by omega : 2 ≤ A.card))).symm
  have hLmem : A.erase s.a ∈ D.plan := hplan ▸ Finset.mem_union_left _ (Finset.mem_union_left _ s.left_plan.domain_mem)
  have hRmem : A.erase s.b ∈ D.plan := hplan ▸ Finset.mem_union_left _ (Finset.mem_union_right _ s.right_plan.domain_mem)
  have hOmem : A.erase s.a ∩ A.erase s.b ∈ D.plan := by
    rw [hplan, erased_inter]; exact Finset.mem_union_left _ (Finset.mem_union_left _ s.common_left)
  have hcov : ∀ C ∈ D.plan, C ≠ A → C ⊆ A.erase s.a ∨ C ⊆ A.erase s.b := fun C hC hCA => step_cov s C (hplan ▸ hC) hCA
  have hL : k ≤ (A.erase s.a).card := by rw [Finset.card_erase_of_mem s.ha, hcard]; omega
  have hR : k ≤ (A.erase s.b).card := by rw [Finset.card_erase_of_mem s.hb, hcard]; omega
  have hg (d : Cell D) : D.grade d ≤ k := by
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨D.isPlan.subset_of_mem (D.scope_mem_plan d), H.proper d⟩)
    have := D.grade_le_card_scope d; omega
  rcases k with _ | _ | m
  · omega
  · have hA1 : 1 ≤ A.card := by omega
    let botProf : CanonicalFieldLayer.Profile sem 1 (Cell D) id :=
      ⟨fun _ => ⊥, ⟨fun _ => (extVisibilityReplace_bot _ _).symm,
        fun c => by simpa only [Function.comp_apply, min_self] using TransformsTo.to_bot (sem.E c),
        fun _ b _ _ => ⟨b, rfl, le_rfl⟩⟩, rfl, fun _ => bot_ne_top⟩
    exact {
      carrier := CanonicalOneCoatom.scheme sem hA1
      rows := CanonicalOneCoatom.rows sem hA1 H.proper hg
      plan := rfl
      original := OrderEmbedding.ofStrictMono (CanonicalOneCoatom.old sem hA1) (old_order _ _ _ _ _)
      index := fun d => cell_toCell _ _ _ _ _ (.inl d)
      coverage := fun d => by
        obtain ⟨x, rfl⟩ := (enumeration D (CanonicalFieldLayer.Profile sem 1 (Cell D) id) 1 (by decide) hA1).surjective d
        cases x with
        | inl c => exact Or.inl ⟨c, rfl⟩
        | inr _ => exact Or.inr (congrArg Prod.fst (cell_toCell _ _ _ _ _ _))
      row := CanonicalFieldLayer.inherited_row sem 1 (Cell D) id (by decide) hA1 H.proper hg
      consistent := CanonicalFieldLayer.consistent sem 1 (Cell D) id (by decide) hA1 H.proper hg H.consistent
      coded := CanonicalSeedCoding.fieldLayer sem 1 (Cell D) id (by decide) hA1 H.proper hg H.coded
      bountiful := CanonicalOneCoatom.bountiful sem hA1 H.proper hg H.lifts hLmem hRmem
        (step_left_proper s) (step_right_proper s) hL hR hOmem hcov
        (fun C hC hCA hc => H.complete (C, 1) (Plan.mem_gradedPlan.mpr ⟨hC, Nat.zero_lt_one, hc⟩) hCA)
      grade := CanonicalFieldLayer.max_grade sem 1 (Cell D) id (by decide) hA1 hg
      complete := fun J hJ hj => by
        have hj1 : J.2 = 1 := by have := (Plan.mem_gradedPlan.mp hJ).2.1; omega
        by_cases hJA : J.1 = A
        · exact ⟨(CanonicalFieldLayer.controller sem 1 (Cell D) id (by decide) hA1 botProf).1,
            (CanonicalFieldLayer.controller sem 1 (Cell D) id (by decide) hA1 botProf).2.trans (Prod.ext hJA.symm hj1.symm)⟩
        · obtain ⟨d, hd⟩ := H.complete J hJ hJA
          exact ⟨CanonicalOneCoatom.old sem hA1 d, (cell_toCell _ _ _ _ _ (.inl d)).trans hd⟩
      short := CanonicalFieldLayer.full_source_short sem 1 (Cell D) id (by decide) hA1 H.proper hg
      render := CanonicalFieldLayer.sectionOf sem 1 (Cell D) id (by decide) hA1 H.proper hg
      readback := CanonicalFieldLayer.section_old sem 1 (Cell D) id (by decide) hA1 H.proper hg
      lawful := CanonicalFieldLayer.section_lawful sem 1 (Cell D) id (by decide) hA1 H.proper hg
      bound := CanonicalFieldLayer.section_bound sem 1 (Cell D) id (by decide) hA1 H.proper hg
      support := CanonicalFieldLayer.section_supported sem 1 (Cell D) id (by decide) hA1 H.proper hg
      agreement := fun hp ht hq htq =>
        CanonicalFieldLayer.section_agreement sem 1 (Cell D) id (by decide) hA1 H.proper hg hp ht hq htq }
  · have hAm : m + 2 ≤ A.card := by omega
    let st := CanonicalRecursiveTower.state sem H.proper m hAm
    exact {
      carrier := CanonicalRecursiveTower.carrier sem m hAm
      rows := st.rows
      plan := CanonicalRecursiveTower.plan_eq sem (m + 2) hAm
      original := CanonicalRecursiveTower.boundary sem (m + 2) hAm
      index := CanonicalRecursiveTower.boundary_cell sem (m + 2) hAm
      coverage := fun d => (RecursiveSourceCarrier.classify D (CanonicalRecursiveTower.Profile sem)
        (m + 2) hAm d).imp id fun ⟨_, _, _, he⟩ => congrArg Prod.fst he
      row := CanonicalRecursiveTower.literal_row sem H.proper m hAm
      consistent := st.consistent H.consistent
      coded := CanonicalRecursiveTower.coded sem H.proper H.coded m hAm
      bountiful := EffectiveGradeLifting.bountiful_of_bounded_same_grade
        (CanonicalRecursiveTower.grade_bound sem (m + 2) hAm hg) (by omega) fun C T j hC hT hj hCT =>
        (GradeCutLifting.lift_iff st.rows (m + 2) (I := (C, j)) (J := (T, j)) ⟨hCT, le_rfl⟩ hj).mp
          (lift_of_bountiful (CanonicalRecursiveTower.bountiful_all sem H.proper H.lifts hLmem hRmem
            (step_left_proper s) (step_right_proper s) hOmem hcov m hAm hL hR
            (fun C hC hCA j hj hjC _ => H.complete (C, j) (Plan.mem_gradedPlan.mpr ⟨hC, hj, hjC⟩) hCA))
            hC hT ⟨hCT, le_rfl⟩)
      grade := CanonicalRecursiveTower.grade_bound sem (m + 2) hAm hg
      complete := CanonicalRecursiveTower.complete_through sem (m + 2) hAm H.complete
      short := st.full_short
      render := fun hp ht => st.sectionOf hAm (hp.toBelow (A, A.card)) ht
      readback := fun hp ht => st.section_boundary hAm (hp.toBelow (A, A.card)) ht
      lawful := fun {_} hp ht {_ _} hG hθ => (st.section_lawful hAm (hp.toBelow (A, A.card)) ht hG hθ).toRespects fun d =>
        ⟨(CanonicalRecursiveTower.carrier sem m hAm).isPlan.subset_of_mem ((CanonicalRecursiveTower.carrier sem m hAm).scope_mem_plan d),
          (CanonicalRecursiveTower.grade_bound sem (m + 2) hAm hg d).trans hAm⟩
      bound := fun hp ht => st.section_bound hAm (hp.toBelow (A, A.card)) ht
      support := fun hp ht => st.section_supported hAm (hp.toBelow (A, A.card)) ht
      agreement := fun hp ht hq htq => st.section_agreement hAm (hp.toBelow (A, A.card)) ht (hq.toBelow (A, A.card)) htq }

end LocalOp

/-! ## Ordered ambient relocation -/
structure RelocCtx {ι : Type*} [DecidableEq ι] (A B : Finset ι) (k : ℕ) where
  D : CellScheme A
  sem : Semantics D
  hB : B ∈ D.plan
  L : LocalCore (sbRows D B hB sem) k
  hsep : ∀ d : Cell D, ¬ B ⊆ D.scope d

namespace RelocCtx
variable {ι : Type*} [DecidableEq ι] {A B : Finset ι} {k : ℕ} (R : RelocCtx A B k)

abbrev shared := sbScheme R.D B R.hB
abbrev leftMap := (sbToCell R.D B R.hB).toEmbedding
abbrev rightMap := R.L.original.toEmbedding
abbrev Occ := ProfileFaceUnion.Carrier (X := Cell R.D) R.rightMap

def enum : R.Occ ≃ Fin (Fintype.card R.Occ) :=
  ProfileBoundaryOrder.enumeration R.leftMap R.rightMap (sbToCell R.D B R.hB).strictMono R.L.original.strictMono

def idx : R.Occ → Finset ι × ℕ := ProfileFaceUnion.paste R.rightMap R.D.cell R.L.carrier.cell

theorem idx_right (d : Cell R.L.carrier) : R.idx (ProfileFaceUnion.right R.leftMap R.rightMap d) = R.L.carrier.cell d :=
  ProfileFaceUnion.paste_right _ _ (fun c => (R.L.index c).symm) d

def carrier : CellScheme A where
  plan := R.D.plan
  isPlan := R.D.isPlan
  card := Fintype.card R.Occ
  cell c := R.idx (R.enum.symm c)
  cell_mem c := by
    rcases ProfileFaceUnion.covered R.leftMap R.rightMap (R.enum.symm c) with ⟨d, hd⟩ | ⟨d, hd⟩
    · rw [← hd]; exact R.D.cell_mem d
    · rw [← hd, R.idx_right]
      obtain ⟨hp, hg, hc⟩ := Plan.mem_gradedPlan.mp (R.L.carrier.cell_mem d)
      rw [R.L.plan] at hp; exact Plan.mem_gradedPlan.mpr ⟨(Finset.mem_inter.mp hp).1, hg, hc⟩

def old (d : Cell R.D) : Cell R.carrier := R.enum (ProfileFaceUnion.left R.rightMap d)
def localCell (d : Cell R.L.carrier) : Cell R.carrier := R.enum (ProfileFaceUnion.right R.leftMap R.rightMap d)

theorem old_index (d : Cell R.D) : R.carrier.cell (R.old d) = R.D.cell d := by
  change R.idx (R.enum.symm (R.enum _)) = _; rw [Equiv.symm_apply_apply]; rfl
theorem local_index (d : Cell R.L.carrier) : R.carrier.cell (R.localCell d) = R.L.carrier.cell d := by
  change R.idx (R.enum.symm (R.enum _)) = _; rw [Equiv.symm_apply_apply, R.idx_right]
theorem old_order : StrictMono R.old := ProfileBoundaryOrder.enumeration_left _ _ _ _
theorem local_order : StrictMono R.localCell := ProfileBoundaryOrder.enumeration_right _ _ _ _
theorem shared_cell (c : Cell R.shared) : R.localCell (R.L.original c) = R.old (sbToCell R.D B R.hB c) :=
  congrArg R.enum (ProfileFaceUnion.right_shared _ _ c)

theorem covered (z : Cell R.carrier) : (∃ d, R.old d = z) ∨ ∃ e, R.localCell e = z :=
  (ProfileFaceUnion.covered R.leftMap R.rightMap (R.enum.symm z)).imp
    (fun ⟨d, hd⟩ => ⟨d, (congrArg R.enum hd).trans (R.enum.apply_symm_apply z)⟩)
    (fun ⟨e, he⟩ => ⟨e, (congrArg R.enum he).trans (R.enum.apply_symm_apply z)⟩)

theorem classify (z : Cell R.carrier) : (∃ d, R.old d = z) ∨ R.carrier.scope z = B := by
  rcases R.covered z with ⟨d, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inl ⟨d, rfl⟩
  · exact (R.L.coverage e).imp (fun ⟨c, h⟩ => ⟨sbToCell R.D B R.hB c, h ▸ (R.shared_cell c).symm⟩)
      fun hc => (congrArg Prod.fst (R.local_index e)).trans hc

theorem local_exhaustive (z : Cell R.carrier) (hz : R.carrier.scope z ⊆ B) : ∃ e, R.localCell e = z := by
  rcases R.covered z with ⟨d, rfl⟩ | ⟨e, rfl⟩
  · change (R.carrier.cell (R.old d)).1 ⊆ B at hz; rw [R.old_index] at hz
    obtain ⟨c, rfl⟩ := sbExhaustive R.D B R.hB hz; exact ⟨R.L.original c, R.shared_cell c⟩
  · exact ⟨e, rfl⟩

theorem old_exhaustive (c : Cell R.D) (z : Cell R.carrier) (hz : R.carrier.scope z ⊆ R.D.scope c) : ∃ d, R.old d = z :=
  (R.classify z).elim id fun h => (R.hsep c (by have hz' := hz; rwa [h] at hz')).elim

def oldBelow (c : Cell R.D) : R.D.below (R.D.cell c) ≃ R.carrier.below (R.carrier.cell (R.old c)) :=
  Equiv.ofBijective (fun d => ⟨R.old d.1, by rw [R.old_index, R.old_index]; exact d.2⟩) ⟨
    fun _ _ h => Subtype.ext (R.old_order.injective (congrArg Subtype.val h)),
    fun z => by
      have hz := z.2.1; simp only [R.old_index] at hz
      obtain ⟨d, hd⟩ := R.old_exhaustive c z.1 hz
      exact ⟨⟨d, by simpa only [← hd, R.old_index] using z.2⟩, Subtype.ext hd⟩⟩

def localBelow (c : Cell R.L.carrier) :
    R.L.carrier.below (R.L.carrier.cell c) ≃ R.carrier.below (R.carrier.cell (R.localCell c)) :=
  Equiv.ofBijective (fun d => ⟨R.localCell d.1, by rw [R.local_index, R.local_index]; exact d.2⟩) ⟨
    fun _ _ h => Subtype.ext (R.local_order.injective (congrArg Subtype.val h)),
    fun z => by
      have hz := z.2.1; simp only [R.local_index] at hz
      obtain ⟨d, hd⟩ := R.local_exhaustive z.1 (hz.trans (R.L.carrier.isPlan.subset_of_mem (R.L.carrier.scope_mem_plan c)))
      exact ⟨⟨d, by simpa only [← hd, R.local_index] using z.2⟩, Subtype.ext hd⟩⟩

theorem pushRow_shared (c : Cell R.shared) :
    pushRow R.old R.sem (sbToCell R.D B R.hB c) = pushRow R.localCell R.L.rows (R.L.original c) := by
  classical
  funext z
  by_cases hz : GradedLe (R.carrier.cell z) (R.D.cell (sbToCell R.D B R.hB c))
  · obtain ⟨d, hd⟩ := (R.oldBelow (sbToCell R.D B R.hB c)).surjective ⟨z, by rw [R.old_index]; exact hz⟩
    have he : R.old d.1 = z := congrArg Subtype.val hd
    obtain ⟨e, he'⟩ := sbExhaustive R.D B R.hB (d.2.1.trans (sbScope R.D B R.hB c))
    rw [← he, ← he', pushRow_at R.old R.old_order.injective, ← R.shared_cell,
      pushRow_at R.localCell R.local_order.injective]
    by_cases hle : GradedLe (R.shared.cell e) (R.shared.cell c)
    · exact (total_below R.sem (sbToCell R.D B R.hB c) ⟨sbToCell R.D B R.hB e, hle⟩).trans
        ((R.L.row c ⟨e, hle⟩).symm.trans (total_below R.L.rows (R.L.original c)
          ⟨R.L.original e, by rw [R.L.index, R.L.index]; exact hle⟩).symm)
    · exact (OrderedFaceBoundary.total_outside R.sem _ _ hle).trans
        (OrderedFaceBoundary.total_outside R.L.rows _ _ (by simpa only [R.L.index] using hle)).symm
  · rw [pushRow_outside R.old R.old_order.injective R.old_index R.sem _ _ hz,
      pushRow_outside R.localCell R.local_order.injective R.local_index R.L.rows _ _ (by rw [R.L.index]; exact hz)]

def table (c : Cell R.carrier) : Cell R.carrier → ExtOrd :=
  ProfileFaceUnion.paste R.rightMap (pushRow R.old R.sem) (pushRow R.localCell R.L.rows) (R.enum.symm c)

theorem table_old (c d : Cell R.D) : R.table (R.old c) (R.old d) = total R.sem c d := by
  change ProfileFaceUnion.paste _ (pushRow R.old R.sem) (pushRow R.localCell R.L.rows) (R.enum.symm (R.enum _)) _ = _
  rw [Equiv.symm_apply_apply]; exact pushRow_at R.old R.old_order.injective R.sem c d

theorem table_local (c d : Cell R.L.carrier) : R.table (R.localCell c) (R.localCell d) = total R.L.rows c d := by
  change ProfileFaceUnion.paste _ (pushRow R.old R.sem) (pushRow R.localCell R.L.rows) (R.enum.symm (R.enum _)) _ = _
  rw [Equiv.symm_apply_apply, ProfileFaceUnion.paste_right _ _ R.pushRow_shared]
  exact pushRow_at R.localCell R.local_order.injective R.L.rows c d

def rows : Semantics R.carrier where
  E c d := R.table c d.1
  orderly c d := by
    rcases R.covered c with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨e, rfl⟩ := (R.oldBelow c).surjective d
      change R.table (R.old c) (R.old e.1) = extVisibilityReplace (R.table (R.old c) (R.old e.1))
        (R.carrier.cell (R.old e.1)).2 (R.carrier.cell (R.old e.1)).2
      rw [R.table_old, total_below, R.old_index]; exact R.sem.orderly c e
    · obtain ⟨e, rfl⟩ := (R.localBelow c).surjective d
      change R.table (R.localCell c) (R.localCell e.1) = extVisibilityReplace (R.table (R.localCell c) (R.localCell e.1))
        (R.carrier.cell (R.localCell e.1)).2 (R.carrier.cell (R.localCell e.1)).2
      rw [R.table_local, total_below, R.local_index]; exact R.L.rows.orderly c e

theorem row_old (c : Cell R.D) (d : R.D.below (R.D.cell c)) : R.rows.E (R.old c) (R.oldBelow c d) = R.sem.E c d :=
  (R.table_old c d.1).trans (total_below R.sem c d)

theorem row_local (c : Cell R.L.carrier) (d : R.L.carrier.below (R.L.carrier.cell c)) :
    R.rows.E (R.localCell c) (R.localBelow c d) = R.L.rows.E c d :=
  (R.table_local c d.1).trans (total_below R.L.rows c d)

def localFace : ExactSemanticFace R.L.rows R.rows where
  map := ⟨R.localCell, R.local_order.injective⟩
  index := R.local_index
  exhaustive := R.local_exhaustive
  row := R.row_local

theorem consistent (hc : R.sem.IsConsistent) : R.rows.IsConsistent := fun z => by
  rcases R.covered z with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have h := respects_iff_of_equiv (sem' := R.sem) (sem := R.rows) (R.oldBelow c)
      (fun d => (congrArg Prod.snd (R.old_index d.1)).symm)
      (fun d e => by
        change R.D.scope d.1 ⊆ R.D.scope e.1 ↔ (R.carrier.cell (R.old d.1)).1 ⊆ (R.carrier.cell (R.old e.1)).1
        rw [R.old_index, R.old_index]; rfl)
      (fun c d _ => (R.row_old c.1 d).symm) (R.sem.E c)
    rw [show R.sem.E c ∘ (R.oldBelow c).symm = R.rows.E (R.old c) from funext fun d => by
      obtain ⟨e, rfl⟩ := (R.oldBelow c).surjective d
      simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact (R.row_old c e).symm] at h
    exact h.mp (hc c)
  · exact R.localFace.consistent_at R.L.consistent c

theorem coded (hc : R.sem.IsCoded) : R.rows.IsCoded := fun z d => by
  rcases R.covered z with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨e, rfl⟩ := (R.oldBelow c).surjective d
    change IsCodedLabel (R.carrier.cell (R.old c)).2 (R.rows.E (R.old c) _)
    rw [R.row_old, R.old_index]; exact hc c e
  · exact R.localFace.coded_at R.L.coded c d

def bdyFace : ExactSemanticFace (sbRows R.D B R.hB R.sem) R.sem where
  map := (sbToCell R.D B R.hB).toEmbedding
  index _ := rfl
  exhaustive _ := sbExhaustive R.D B R.hB
  row _ _ := rfl

def render {p : Cell R.D → ExtOrd} (hp : RespectsSemantics R.sem p) (ht : ∀ d, p d ≠ ⊤)
    (G : Finset ExtOrd) (θ : ExtOrd) : Cell R.carrier → ExtOrd :=
  fun z => ProfileFaceUnion.paste R.rightMap p
    (R.L.render (R.bdyFace.restrict hp) (fun c => ht (sbToCell R.D B R.hB c)) G θ) (R.enum.symm z)

theorem render_old {p} (hp : RespectsSemantics R.sem p) (ht : ∀ d, p d ≠ ⊤) {G θ} (d : Cell R.D) :
    R.render hp ht G θ (R.old d) = p d := by
  unfold render old; rw [Equiv.symm_apply_apply]; rfl

theorem render_local {p} (hp : RespectsSemantics R.sem p) (ht : ∀ d, p d ≠ ⊤)
    {G θ} (hG : ∀ z ∈ G, SelfVis k z) (hθ : SelfVis k θ) (d : Cell R.L.carrier) :
    R.render hp ht G θ (R.localCell d) =
      R.L.render (R.bdyFace.restrict hp) (fun c => ht (sbToCell R.D B R.hB c)) G θ d := by
  unfold render localCell; rw [Equiv.symm_apply_apply]
  exact ProfileFaceUnion.paste_right _ _
    (fun c => (R.L.readback (R.bdyFace.restrict hp) (fun c => ht _) hG hθ c).symm) d

theorem render_lawful {p} (hp : RespectsSemantics R.sem p) (ht : ∀ d, p d ≠ ⊤)
    {G θ} (hG : ∀ z ∈ G, SelfVis k z) (hθ : SelfVis k θ) :
    RespectsSemantics R.rows (R.render hp ht G θ) := by
  have hvl : R.render hp ht G θ ∘ R.old = p := funext (R.render_old hp ht)
  have hvr : R.render hp ht G θ ∘ R.localCell = _ := funext (R.render_local hp ht hG hθ)
  have hpr : RespectsSemantics R.sem (R.render hp ht G θ ∘ R.old) := hvl.symm ▸ hp
  have hqr : RespectsSemantics R.L.rows (R.render hp ht G θ ∘ R.localCell) :=
    hvr.symm ▸ R.L.lawful (R.bdyFace.restrict hp) (fun c => ht _) hG hθ
  refine ⟨fun z => ?_, fun z => ?_, fun z c hs hg => ?_⟩
  · rcases R.covered z with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · simpa only [Function.comp_apply, CellScheme.grade, R.old_index] using hpr.orderly c
    · simpa only [Function.comp_apply, CellScheme.grade, R.local_index] using hqr.orderly c
  · rcases R.covered z with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact TransformsTo.of_equiv (R.oldBelow c) (fun d => congrArg Prod.snd (R.old_index d.1))
        (R.row_old c) (fun _ => rfl) (hpr.locality c)
    · exact R.localFace.locality_of_restrict hqr c
  · rcases R.covered c with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨d, rfl⟩ := R.old_exhaustive c z (by simpa only [CellScheme.scope, R.old_index] using hs)
      obtain ⟨e, he, hv⟩ := hpr.availability d c (by simpa only [CellScheme.scope, R.old_index] using hs)
        (by simpa only [CellScheme.grade, R.old_index] using hg)
      exact ⟨R.old e, (R.old_index e).trans (he.trans (R.old_index c).symm), hv⟩
    · exact R.localFace.availability_at hqr z c hs hg

def oldLower (J : Finset ι × ℕ) (hJ : ¬ B ⊆ J.1) : R.D.below J ≃ R.carrier.below J :=
  Equiv.ofBijective (fun d => ⟨R.old d.1, by rw [R.old_index]; exact d.2⟩) ⟨
    fun _ _ h => Subtype.ext (R.old_order.injective (congrArg Subtype.val h)),
    fun z => (R.classify z.1).elim
      (fun ⟨d, hd⟩ => ⟨⟨d, by simpa only [← hd, R.old_index] using z.2⟩, Subtype.ext hd⟩)
      (fun hd => (hJ (hd ▸ z.2.1)).elim)⟩

theorem old_lift {I' J' : Finset ι × ℕ} (h : GradedLe I' J') (hJ : ¬ B ⊆ J'.1) (hb : CappedLift R.sem h) :
    CappedLift R.rows h := by
  have pull (T : Finset ι × ℕ) (hT : ¬ B ⊆ T.1) (q : R.carrier.below T → ExtOrd) :
      RespectsSemanticsBelow R.rows T q ↔ RespectsSemanticsBelow R.sem T (q ∘ R.oldLower T hT) := by
    have hr := respects_iff_of_equiv (R.oldLower T hT)
      (fun d => (congrArg Prod.snd (R.old_index d.1)).symm)
      (fun d e => by
        change R.D.scope d.1 ⊆ R.D.scope e.1 ↔ (R.carrier.cell (R.old d.1)).1 ⊆ (R.carrier.cell (R.old e.1)).1
        rw [R.old_index, R.old_index]; rfl)
      (fun c d _ => (R.row_old c.1 d).symm) (q ∘ R.oldLower T hT)
    simpa only [Function.comp_def, Equiv.apply_symm_apply] using hr.symm
  have hI : ¬ B ⊆ I'.1 := fun hi => hJ (hi.trans h.1)
  let eJ := R.oldLower J' hJ; let eI := R.oldLower I' hI
  intro p q γ hp hq hγ hc
  exact bountiful_of_equiv (sem' := R.rows) (sem := R.sem) h h eJ.symm eI.symm
    (fun d => eJ.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext (congrArg Subtype.val (eI.apply_symm_apply d)).symm))
    (pull J' hJ) (pull I' hI) hb rfl p q γ hp hq hγ hc

theorem local_lift {I' J' : Finset ι × ℕ} (h : GradedLe I' J')
    (hI : I' ∈ Plan.gradedPlan R.D.plan) (hJ : J' ∈ Plan.gradedPlan R.D.plan) (hJB : J'.1 ⊆ B) :
    CappedLift R.rows h := by
  by_cases he : I' = J'
  · subst J'; exact lift_refl
  · have memL : ∀ T ∈ Plan.gradedPlan R.D.plan, T.1 ⊆ B → T ∈ Plan.gradedPlan R.L.carrier.plan := fun T hT hTB => by
      obtain ⟨hp, hg, hc⟩ := Plan.mem_gradedPlan.mp hT; rw [R.L.plan]
      exact Plan.mem_gradedPlan.mpr ⟨Finset.mem_inter.mpr ⟨hp, Finset.mem_powerset.mpr hTB⟩, hg, hc⟩
    exact R.localFace.lift hJB (memL I' hI (h.1.trans hJB)) (memL J' hJ hJB) h he R.L.bountiful

theorem ownerClassification {X : Type*} (orig : X → Cell R.D) (hc : OwnerClassification R.sem orig) :
    OwnerClassification R.rows (R.old ∘ orig) := fun z => by
  rcases R.classify z with ⟨c, rfl⟩ | hz
  · rcases hc c with hs | ho
    · left; intro d; obtain ⟨e, rfl⟩ := (R.oldBelow c).surjective d
      change SharpWitnessComposition.Short (R.carrier.cell (R.old c)).2 (R.rows.E (R.old c) _)
      rw [R.row_old, R.old_index]; exact hs e
    · right; intro d; obtain ⟨e, rfl⟩ := (R.oldBelow c).surjective d
      obtain ⟨x, hx⟩ := ho e; exact ⟨x, congrArg R.old hx⟩
  · obtain ⟨c, rfl⟩ := R.local_exhaustive z (subset_of_eq hz)
    left; intro d; obtain ⟨e, rfl⟩ := (R.localBelow c).surjective d
    change SharpWitnessComposition.Short (R.carrier.cell (R.localCell c)).2 (R.rows.E (R.localCell c) _)
    rw [R.row_local, R.local_index]
    exact R.L.short c (by simpa only [CellScheme.scope, R.local_index] using hz) e

end RelocCtx

/-! ## Finite proper-scope iteration -/
section Iteration
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D₀ : CellScheme A}
variable (sem₀ : Semantics D₀) (F₀ : Finset (Finset ι)) (N : ℕ) (G : Finset ExtOrd) (θ : ExtOrd)

structure IterState (F : Finset (Finset ι)) extends CoreBase sem₀ where
  exhaustive : ∀ d, carrier.scope d ∈ F₀ → ∃ c, original c = d
  occupied : ∀ d, carrier.scope d ∈ F
  initial_le : F₀ ⊆ F
  scopes : F ⊆ D₀.plan
  proper : A ∉ F
  closed : ∀ B ∈ F, ∀ C ∈ D₀.plan, C ⊆ B → C ∈ F
  complete : ∀ J ∈ Plan.gradedPlan D₀.plan, J.1 ∈ F → ∃ d, carrier.cell d = J
  lifts : ∀ I J, I ∈ Plan.gradedPlan D₀.plan → J ∈ Plan.gradedPlan D₀.plan → J.1 ∈ F →
    (h : GradedLe I J) → CappedLift rows h
  classification : OwnerClassification rows original
  mute : ∀ c, carrier.grade c = (carrier.scope c).card → carrier.scope c ∉ F₀ →
    rows.E c ⟨c, GradedLe.refl _⟩ = ⊥
  render : ∀ {p : Cell D₀ → ExtOrd}, RespectsSemantics sem₀ p → (∀ d, p d ≤ θ) → Cell carrier → ExtOrd
  readback : ∀ {p} (hp : RespectsSemantics sem₀ p) (hb : ∀ d, p d ≤ θ) d, render hp hb (original d) = p d
  lawful : ∀ {p} (hp : RespectsSemantics sem₀ p) (hb : ∀ d, p d ≤ θ), RespectsSemantics rows (render hp hb)
  bound : ∀ {p} (hp : RespectsSemantics sem₀ p) (hb : ∀ d, p d ≤ θ) d, render hp hb d ≤ θ
  support : ∀ {p} (hp : RespectsSemantics sem₀ p) (hb : ∀ d, p d ≤ θ) d, Supported N (G : Set ExtOrd) p (render hp hb d)
  agreement : ∀ {p q} (hp : RespectsSemantics sem₀ p) (hb : ∀ d, p d ≤ θ)
    (hq : RespectsSemantics sem₀ q) (hqb : ∀ d, q d ≤ θ) {γ}, γ ∈ G → γ ≤ θ →
    Agree p q γ → Agree (render hp hb) (render hq hqb) γ

def iterStep {sem₀ : Semantics D₀} {F₀ N G θ F} (X : IterState sem₀ F₀ N G θ F)
    {B : Finset ι} (hB : B ∈ D₀.plan) (hnew : B ∉ F) (hready : ∀ C ∈ D₀.plan, C ⊂ B → C ∈ F)
    (k : ℕ) (hk : 0 < k) (hcard : B.card = k + 1) (hBA : B ≠ A) (hN : k + 1 ≤ N)
    (hG : ∀ z ∈ G, SelfVis N z) (hθ : SelfVis N θ) (htθ : θ ≠ ⊤) (hθG : θ ∈ G) :
    IterState sem₀ F₀ N G θ (insert B F) := by
  classical
  have hBX : B ∈ X.carrier.plan := X.plan.symm ▸ hB
  have hsep : ∀ d : Cell X.carrier, ¬ B ⊆ X.carrier.scope d := fun d hd => hnew (X.closed _ (X.occupied d) B hB hd)
  have hRdy : Ready (sbRows X.carrier B hBX X.rows) := {
    proper := fun d he => hsep (sbToCell X.carrier B hBX d) (subset_of_eq he.symm)
    consistent := fun c => (sbRespectsIff X.carrier B hBX X.rows _ (sbScope _ _ _ c) _).mpr <| by
      convert X.consistent (sbToCell _ _ _ c) using 1
      funext d; exact congrArg (X.rows.E _) ((sbBelowEquiv X.carrier B hBX _ _).apply_symm_apply d)
    coded := fun _ _ => X.coded _ _
    complete := fun J hJ hJB => by
      have hm := Plan.mem_gradedPlan.mp hJ
      have hmem : J.1 ∈ D₀.plan := X.plan ▸ (Finset.mem_inter.mp hm.1).1
      have hsub := Finset.mem_powerset.mp (Finset.mem_inter.mp hm.1).2
      obtain ⟨d, hd⟩ := X.complete J (Plan.mem_gradedPlan.mpr ⟨hmem, hm.2⟩)
        (hready J.1 hmem (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hJB⟩))
      obtain ⟨e, he⟩ := sbExhaustive X.carrier B hBX (show X.carrier.scope d ⊆ B by change (X.carrier.cell d).1 ⊆ B; rwa [hd])
      exact ⟨e, (congrArg X.carrier.cell he).trans hd⟩
    lifts := fun I J hI hJ hJB h => by
      have hm := Plan.mem_gradedPlan.mp hJ; have hi := Plan.mem_gradedPlan.mp hI
      have hsub := Finset.mem_powerset.mp (Finset.mem_inter.mp hm.1).2
      have hmem : J.1 ∈ D₀.plan := X.plan ▸ (Finset.mem_inter.mp hm.1).1
      have hb := X.lifts I J (Plan.mem_gradedPlan.mpr ⟨X.plan ▸ (Finset.mem_inter.mp hi.1).1, hi.2⟩)
        (Plan.mem_gradedPlan.mpr ⟨hmem, hm.2⟩) (hready J.1 hmem (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hJB⟩)) h
      intro p q γ hp hq hγ hc
      exact bountiful_of_equiv h h (sbBelowEquiv X.carrier B hBX J hsub) (sbBelowEquiv X.carrier B hBX I (h.1.trans hsub))
        (fun _ => rfl) (sbRespectsIff _ _ _ _ _ _) (sbRespectsIff _ _ _ _ _ _) hb rfl p q γ hp hq hγ hc }
  let L : LocalCore (sbRows X.carrier B hBX X.rows) (k + 1) := (buildRaw _ hRdy k hk hcard).finish hk hcard
  let RC : RelocCtx A B (k + 1) := ⟨X.carrier, X.rows, hBX, L, hsep⟩
  have hg : ∀ z ∈ G, SelfVis (k + 1) z := fun z hz => selfVis_mono (hG z hz) hN
  have hθ' : SelfVis (k + 1) θ := selfVis_mono hθ hN
  refine {
    carrier := RC.carrier, rows := RC.rows, plan := X.plan
    consistent := RC.consistent X.consistent, coded := RC.coded X.coded
    original := X.original.trans (OrderEmbedding.ofStrictMono RC.old RC.old_order)
    index := fun d => (RC.old_index _).trans (X.index d)
    row := fun c d => (RC.row_old (X.original c) ⟨X.original d.1, by rw [X.index, X.index]; exact d.2⟩).trans (X.row c d)
    exhaustive := fun z hz => by
      rcases RC.classify z with ⟨d, rfl⟩ | hd
      · obtain ⟨e, rfl⟩ := X.exhaustive d (by simpa only [CellScheme.scope, RC.old_index] using hz); exact ⟨e, rfl⟩
      · exact (hnew (X.initial_le (hd ▸ hz))).elim
    occupied := fun z => by
      rcases RC.classify z with ⟨d, rfl⟩ | hd
      · simpa only [CellScheme.scope, RC.old_index] using (Finset.mem_insert_of_mem (X.occupied d) : _ ∈ insert B F)
      · rw [hd]; exact Finset.mem_insert_self B F
    initial_le := fun _ h => Finset.mem_insert_of_mem (X.initial_le h)
    scopes := fun C hC => (Finset.mem_insert.mp hC).elim (fun h => h ▸ hB) (X.scopes ·)
    proper := by simpa only [Finset.mem_insert, not_or] using And.intro hBA.symm X.proper
    closed := fun C hC T hT hTC => (Finset.mem_insert.mp hC).elim
      (fun hCB => by
        rw [hCB] at hTC
        by_cases he : T = B
        · exact he ▸ Finset.mem_insert_self B F
        · exact Finset.mem_insert_of_mem (hready T hT (Finset.ssubset_iff_subset_ne.mpr ⟨hTC, he⟩)))
      (fun hC => Finset.mem_insert_of_mem (X.closed C hC T hT hTC))
    complete := fun J hJ hJF => (Finset.mem_insert.mp hJF).elim
      (fun hJB => by
        have hm := Plan.mem_gradedPlan.mp hJ
        obtain ⟨d, hd⟩ := L.complete J (by
          rw [L.plan]; exact Plan.mem_gradedPlan.mpr
            ⟨Finset.mem_inter.mpr ⟨X.plan.symm ▸ hm.1, Finset.mem_powerset.mpr (subset_of_eq hJB)⟩, hm.2⟩)
        exact ⟨RC.localCell d, (RC.local_index d).trans hd⟩)
      (fun hJF => let ⟨d, hd⟩ := X.complete J hJ hJF; ⟨RC.old d, (RC.old_index d).trans hd⟩)
    lifts := fun I J hI hJ hJF h => (Finset.mem_insert.mp hJF).elim
      (fun hJB => RC.local_lift h (X.plan.symm ▸ hI) (X.plan.symm ▸ hJ) (subset_of_eq hJB))
      (fun hJF => RC.old_lift h (fun hBJ => hnew (X.closed _ hJF B hB hBJ)) (X.lifts I J hI hJ hJF h))
    classification := RC.ownerClassification X.original X.classification
    mute := fun z hz hn => by
      rcases RC.classify z with ⟨c, rfl⟩ | hc
      · exact (RC.row_old c ⟨c, GradedLe.refl _⟩).trans (X.mute c
          (by simpa only [CellScheme.scope, CellScheme.grade, RC.old_index] using hz)
          (by simpa only [CellScheme.scope, RC.old_index] using hn))
      · obtain ⟨c, rfl⟩ := RC.local_exhaustive z (subset_of_eq hc)
        exact (RC.row_local c ⟨c, GradedLe.refl _⟩).trans (L.highest_mute c (by
          have hh := hz.trans (congrArg Finset.card hc); simpa only [CellScheme.grade, RC.local_index, hcard] using hh) _)
    render := fun hp hb => RC.render (X.lawful hp hb) (fun d => ne_top_of_le_ne_top htθ (X.bound hp hb d)) G θ
    readback := fun hp hb d => (RC.render_old _ _ _).trans (X.readback hp hb d)
    lawful := fun hp hb => RC.render_lawful _ _ hg hθ'
    bound := fun hp hb d => (RC.covered d).elim
      (fun ⟨c, h⟩ => h ▸ (RC.render_old _ _ c).symm ▸ X.bound hp hb c)
      (fun ⟨c, h⟩ => h ▸ (RC.render_local _ _ hg hθ' c).symm ▸ L.bound _ _ hθ' (fun _ => X.bound hp hb _) c)
    support := fun hp hb d => (RC.covered d).elim
      (fun ⟨c, h⟩ => h ▸ (RC.render_old _ _ c).symm ▸ X.support hp hb c)
      (fun ⟨c, h⟩ => h ▸ (RC.render_local _ _ hg hθ' c).symm ▸ (L.support _ _ hN hθG c).substitute hG (fun _ => X.support hp hb _))
    agreement := fun {_ _} hp hb hq hqb {_} hγ hγθ he d => by
      rcases RC.covered d with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · rw [RC.render_old, RC.render_old]; exact X.agreement hp hb hq hqb hγ hγθ he c
      · rw [RC.render_local _ _ hg hθ', RC.render_local _ _ hg hθ']
        exact L.agreement _ _ _ _ hg hθ' hγ hγθ (fun _ => X.agreement hp hb hq hqb hγ hγθ he _) c }

theorem exists_completed {sem₀ : Semantics D₀} {F₀ N G θ}
    (hN : ∀ B ∈ D₀.plan, B ≠ A → B.card ≤ N) (hsmall : ∀ B ∈ D₀.plan, B.card ≤ 1 → B ∈ F₀)
    (hG : ∀ z ∈ G, SelfVis N z) (hθ : SelfVis N θ) (htθ : θ ≠ ⊤) (hθG : θ ∈ G)
    {F : Finset (Finset ι)} (X : IterState sem₀ F₀ N G θ F) :
    ∃ F', Nonempty (IterState sem₀ F₀ N G θ F') ∧ ∀ B ∈ D₀.plan, B ≠ A → B ∈ F' := by
  classical
  suffices ∀ m F, (D₀.plan \ insert A F).card = m → IterState sem₀ F₀ N G θ F →
      ∃ F', Nonempty (IterState sem₀ F₀ N G θ F') ∧ ∀ B ∈ D₀.plan, B ≠ A → B ∈ F' from this _ F rfl X
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F hn X
    by_cases hempty : (D₀.plan \ insert A F).Nonempty
    · obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image (D₀.plan \ insert A F) Finset.card hempty
      have hBp := (Finset.mem_sdiff.mp hB).1
      have hBA : B ≠ A := fun he => (Finset.mem_sdiff.mp hB).2 (he ▸ Finset.mem_insert_self A F)
      have hnew : B ∉ F := fun hf => (Finset.mem_sdiff.mp hB).2 (Finset.mem_insert_of_mem hf)
      have hready : ∀ C ∈ D₀.plan, C ⊂ B → C ∈ F := fun C hC hCB => by
        by_contra hc
        have hCA : C ≠ A := fun he => by
          have := Finset.card_le_card (D₀.isPlan.subset_of_mem hBp); have := Finset.card_lt_card hCB; subst C; omega
        exact not_le_of_gt (Finset.card_lt_card hCB) (hmin C (Finset.mem_sdiff.mpr
          ⟨hC, by simp only [Finset.mem_insert, not_or]; exact ⟨hCA, hc⟩⟩))
      have htwo : 2 ≤ B.card := by by_contra hh; exact hnew (X.initial_le (hsmall B hBp (by omega)))
      have hlt : (D₀.plan \ insert A (insert B F)).card < m := by
        rw [← hn]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun C hC => ?_, fun he => ?_⟩)
        · simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hC ⊢; exact ⟨hC.1, hC.2.1, hC.2.2.2⟩
        · have hm := he.symm ▸ hB; simp only [Finset.mem_sdiff, Finset.mem_insert, true_or, or_true, not_true_eq_false, and_false] at hm
      exact ih _ hlt _ rfl (iterStep X hBp hnew hready (B.card - 1) (by omega) (by omega) hBA
        (by have := hN B hBp hBA; omega) hG hθ htθ hθG)
    · exact ⟨F, ⟨X⟩, fun B hB hBA => by by_contra hf; exact hempty ⟨B, Finset.mem_sdiff.mpr ⟨hB, by simp only [Finset.mem_insert, not_or]; exact ⟨hBA, hf⟩⟩⟩⟩

end Iteration

/-! ## Global predecessor supply -/
variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)}
variable {m nL nR : ℕ} (I : WholeDonorBoundary.Input A B C R m nL nR)
variable (N : ℕ) (G : Finset ExtOrd) (θ : ExtOrd)

structure Output where
  carrier : CellScheme A
  rows : Semantics carrier
  plan : carrier.plan = R
  consistent : rows.IsConsistent
  coded : rows.IsCoded
  original : Cell I.boundary ↪o Cell carrier
  leftFace : ExactSemanticFace I.leftRows rows
  rightFace : ExactSemanticFace I.rightRows rows
  left_map : ∀ d, leftFace.map d = original (I.leftFace.map d)
  right_map : ∀ d, rightFace.map d = original (I.rightFace.map d)
  left_order : StrictMono leftFace.map
  right_order : StrictMono rightFace.map
  grade_bound : ∀ d, carrier.grade d ≤ N
  full_below : ∀ d, carrier.scope d = A → carrier.grade d < N
  complete : ∀ J ∈ Plan.gradedPlan R, J.1 ≠ A ∨ J.2 < N → ∃ d, carrier.cell d = J
  proper_lift : ∀ CI BJ, CI ∈ Plan.gradedPlan R → BJ ∈ Plan.gradedPlan R →
    BJ.1 ≠ A → (h : GradedLe CI BJ) → CappedLift rows h
  lower_lift : ∀ CI BJ, CI ∈ Plan.gradedPlan R → BJ ∈ Plan.gradedPlan R →
    (h : GradedLe CI BJ) → BJ.2 < N → CappedLift rows h
  mute : ∀ d, carrier.grade d = N → carrier.scope d ≠ B → rows.E d ⟨d, GradedLe.refl _⟩ = ⊥
  classification : OwnerClassification rows original
  render : ∀ {p : Cell I.boundary → ExtOrd}, RespectsSemantics I.rows p → (∀ d, p d ≤ θ) → Cell carrier → ExtOrd
  readback : ∀ {p} (hp : RespectsSemantics I.rows p) (hb : ∀ d, p d ≤ θ) d, render hp hb (original d) = p d
  lawful : ∀ {p} (hp : RespectsSemantics I.rows p) (hb : ∀ d, p d ≤ θ), RespectsSemantics rows (render hp hb)
  bound : ∀ {p} (hp : RespectsSemantics I.rows p) (hb : ∀ d, p d ≤ θ) d, render hp hb d ≤ θ
  support : ∀ {p} (hp : RespectsSemantics I.rows p) (hb : ∀ d, p d ≤ θ) d, Supported N (G : Set ExtOrd) p (render hp hb d)
  agreement : ∀ {p q} (hp : RespectsSemantics I.rows p) (hb : ∀ d, p d ≤ θ)
    (hq : RespectsSemantics I.rows q) (hqb : ∀ d, q d ≤ θ) {γ}, γ ∈ G → γ ≤ θ →
    Agree p q γ → Agree (render hp hb) (render hq hqb) γ

variable {N G θ}

def build (n : ℕ) (hBA : B ≠ A) (hCA : C ≠ A) (hunion : A = B ∪ C)
    (hcard : A.card = n + 5) (hB : B.card = n + 4) (hC : C.card < n + 4)
    (hG : ∀ z ∈ G, SelfVis (n + 4) z) (hθ : SelfVis (n + 4) θ)
    (htθ : θ ≠ ⊤) (hθG : θ ∈ G) : Output I (n + 4) G θ := by
  let F₀ : Finset (Finset ι) := I.boundary.plan.filter (fun S => S ⊆ B ∨ S ⊆ C)
  have hBmem : B ∈ R := I.leftPlan_le I.leftScheme.isPlan.domain_mem
  have hCmem : C ∈ R := I.rightPlan_le I.rightScheme.isPlan.domain_mem
  have hocc (d : Cell I.boundary) : I.boundary.scope d ∈ F₀ :=
    Finset.mem_filter.mpr ⟨I.boundary.scope_mem_plan d, (I.occupied_iff (I.boundary.cell_mem d)).mp ⟨d, rfl⟩⟩
  let init : IterState I.rows F₀ (n + 4) G θ F₀ := {
    carrier := I.boundary, rows := I.rows, plan := rfl, consistent := I.consistent, coded := I.coded
    original := (OrderIso.refl _).toOrderEmbedding, index := fun _ => rfl, row := fun _ _ => rfl
    exhaustive := fun d _ => ⟨d, rfl⟩, occupied := hocc, initial_le := Finset.Subset.refl _
    scopes := fun _ h => (Finset.mem_filter.mp h).1
    proper := fun h => (Finset.mem_filter.mp h).2.elim
      (fun hb => hBA (Finset.Subset.antisymm (I.isPlan.subset_of_mem hBmem) hb))
      (fun hc => hCA (Finset.Subset.antisymm (I.isPlan.subset_of_mem hCmem) hc))
    closed := fun S hS T hT ht => Finset.mem_filter.mpr ⟨hT, (Finset.mem_filter.mp hS).2.imp ht.trans ht.trans⟩
    complete := fun J hJ h => (I.occupied_iff hJ).mpr (Finset.mem_filter.mp h).2
    lifts := fun CI BJ hCI hBJ hscope h =>
      if he : CI = BJ then he ▸ lift_refl else I.inherited_lift hCI hBJ h he (Finset.mem_filter.mp hscope).2
    classification := fun _ => Or.inr fun d => ⟨d.1, rfl⟩
    mute := fun c _ hn => (hn (hocc c)).elim
    render := fun {p} _ _ => p, readback := fun _ _ _ => rfl, lawful := fun hp _ => hp
    bound := fun _ hb => hb, support := fun _ _ => supported_field (n + 4) (G : Set ExtOrd) _
    agreement := fun {_ _} _ _ _ _ {_} _ _ he => he }
  have hx := exists_completed
    (fun S hS hSA => by have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨I.isPlan.subset_of_mem hS, hSA⟩); omega)
    (fun S hS hc => Finset.mem_filter.mpr ⟨hS, by
      by_cases hs : S.Nonempty
      · obtain ⟨x, hx⟩ := hs
        have hxa := Finset.mem_union.mp (hunion ▸ I.isPlan.subset_of_mem hS hx)
        have he : ∀ y ∈ S, y = x := fun y hy => Finset.card_le_one.mp hc y hy x hx
        exact hxa.imp (fun h y hy => he y hy ▸ h) (fun h y hy => he y hy ▸ h)
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hs ▸ Finset.empty_subset B)⟩)
    hG hθ htθ hθG init
  let X := Classical.choice (Classical.choose_spec hx).1
  have hdone : ∀ S ∈ R, S ≠ A → S ∈ Classical.choose hx := (Classical.choose_spec hx).2
  have hprop (d : Cell X.carrier) : X.carrier.scope d ≠ A := fun he => by
    have hm := X.occupied d; rw [he] at hm; exact X.proper hm
  have hcompl {J} (hJ : J ∈ Plan.gradedPlan R) (hJA : J.1 ≠ A) : ∃ d, X.carrier.cell d = J :=
    X.complete J hJ (hdone J.1 (Plan.mem_gradedPlan.mp hJ).1 hJA)
  have hlifts : CanonicalCoatomBountiful.OldLifts X.rows := fun CI BJ hCI hBJ hJA h => by
    rw [X.plan] at hCI hBJ; exact X.lifts CI BJ hCI hBJ (hdone BJ.1 (Plan.mem_gradedPlan.mp hBJ).1 hJA) h
  have hA : n + 3 ≤ A.card := by omega
  let K := CanonicalRecursiveTower.carrier X.rows (n + 1) hA
  let rows := CanonicalRecursiveTower.rows X.rows hprop (n + 1) hA
  let old := CanonicalRecursiveTower.boundary X.rows (n + 3) hA
  let st := CanonicalRecursiveTower.state X.rows hprop (n + 1) hA
  have hbc (c) : K.cell (old c) = X.carrier.cell c := CanonicalRecursiveTower.boundary_cell X.rows (n + 3) hA c
  have hcov (d : Cell K) : (∃ c, old c = d) ∨ K.scope d = A ∧ K.grade d ≤ n + 3 :=
    (RecursiveSourceCarrier.classify X.carrier (CanonicalRecursiveTower.Profile X.rows) (n + 3) hA d).imp
      id fun ⟨_, _, hj, he⟩ => ⟨congrArg Prod.fst he, by change (K.cell d).2 ≤ _; rw [he]; exact hj⟩
  have hgb (d : Cell K) : K.grade d ≤ n + 4 := by
    rcases hcov d with ⟨c, rfl⟩ | ⟨_, hg⟩
    · change (K.cell (old c)).2 ≤ _; rw [hbc]
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨X.carrier.isPlan.subset_of_mem (X.carrier.scope_mem_plan c), hprop c⟩)
      have := X.carrier.grade_le_card_scope c; change X.carrier.grade c ≤ _; omega
    · omega
  let pFace {T : Finset ι} {D' : CellScheme T} {sem' : Semantics D'}
      (E : ExactSemanticFace sem' I.rows) (hT : T ⊆ B ∨ T ⊆ C) : ExactSemanticFace sem' X.rows := {
    map := E.map.trans X.original.toEmbedding
    index := fun d => (X.index (E.map d)).trans (E.index d)
    exhaustive := fun d hd => by
      obtain ⟨e, rfl⟩ := X.exhaustive d (Finset.mem_filter.mpr
        ⟨by have hp := X.carrier.scope_mem_plan d; rwa [X.plan] at hp, hT.imp hd.trans hd.trans⟩)
      obtain ⟨c, rfl⟩ := E.exhaustive e (by simpa only [CellScheme.scope, X.index] using hd)
      exact ⟨c, rfl⟩
    row := fun c d => (X.row (E.map c) (E.belowMap c d)).trans (E.row c d) }
  have hbelow (c : Cell X.carrier) (d : K.below (K.cell (old c))) :
      ∃ e : X.carrier.below (X.carrier.cell c), old e.1 = d.1 := by
    rcases hcov d.1 with ⟨e, he⟩ | ⟨hs, _⟩
    · exact ⟨⟨e, by have hd := d.2; rwa [← he, hbc, hbc] at hd⟩, he⟩
    · have hd := d.2.1; change K.scope d.1 ⊆ (K.cell (old c)).1 at hd; rw [hs, hbc] at hd
      exact (hprop c (Finset.Subset.antisymm (X.carrier.isPlan.subset_of_mem (X.carrier.scope_mem_plan c)) hd)).elim
  have hG3 : ∀ z ∈ G, SelfVis (n + 3) z := fun z hz => selfVis_mono (hG z hz) (by omega)
  have hθ3 : SelfVis (n + 3) θ := selfVis_mono hθ (by omega)
  refine {
    carrier := K, rows := rows, plan := (CanonicalRecursiveTower.plan_eq _ _ _).trans X.plan
    consistent := st.consistent X.consistent
    coded := CanonicalRecursiveTower.coded _ hprop X.coded (n + 1) hA
    original := X.original.trans old
    leftFace := CanonicalRecursiveTower.face X.rows (pFace I.leftFace (Or.inl (Finset.Subset.refl _)))
      (fun h => hBA (Finset.Subset.antisymm (I.isPlan.subset_of_mem hBmem) h)) hprop (n + 1) hA
    rightFace := CanonicalRecursiveTower.face X.rows (pFace I.rightFace (Or.inr (Finset.Subset.refl _)))
      (fun h => hCA (Finset.Subset.antisymm (I.isPlan.subset_of_mem hCmem) h)) hprop (n + 1) hA
    left_map := fun _ => rfl, right_map := fun _ => rfl
    left_order := old.strictMono.comp (X.original.strictMono.comp I.left_order)
    right_order := old.strictMono.comp (X.original.strictMono.comp I.right_order)
    grade_bound := hgb
    full_below := fun d hd => by
      rcases hcov d with ⟨c, rfl⟩ | ⟨_, hg⟩
      · exact (hprop c ((congrArg Prod.fst (hbc c)).symm.trans hd)).elim
      · omega
    complete := fun J hJ hs => hs.elim
      (fun hJA => let ⟨d, hd⟩ := hcompl hJ hJA; ⟨old d, (hbc d).trans hd⟩)
      (fun hj => CanonicalRecursiveTower.complete_through X.rows (n + 3) hA
        (fun _ hJ hJA => hcompl (by rwa [X.plan] at hJ) hJA) J (by rwa [CanonicalRecursiveTower.plan_eq, X.plan]) (by omega))
    proper_lift := fun CI BJ hCI hBJ hJA h => CanonicalRecursiveTower.proper_lift _ hprop (n + 1) hA h
      (fun hs => hJA (Finset.Subset.antisymm (I.isPlan.subset_of_mem (Plan.mem_gradedPlan.mp hBJ).1) hs))
      (hlifts CI BJ (by rwa [X.plan]) (by rwa [X.plan]) hJA h)
    lower_lift := fun CI BJ hCI hBJ h hg => by
      obtain ⟨s, hs⟩ := exists_step X.carrier.isPlan (by omega : 2 ≤ A.card)
      have hL : n + 3 ≤ (A.erase s.a).card := by rw [Finset.card_erase_of_mem s.ha, hcard]; omega
      have hR : n + 3 ≤ (A.erase s.b).card := by rw [Finset.card_erase_of_mem s.hb, hcard]; omega
      exact CanonicalRecursiveTower.lift X.rows hprop X.consistent hlifts
        (hs ▸ Finset.mem_union_left _ (Finset.mem_union_left _ s.left_plan.domain_mem))
        (hs ▸ Finset.mem_union_left _ (Finset.mem_union_right _ s.right_plan.domain_mem))
        (step_left_proper s) (step_right_proper s)
        (by rw [← hs, erased_inter]; exact Finset.mem_union_left _ (Finset.mem_union_left _ s.common_left))
        (fun C hC hCA => step_cov s C (hs ▸ hC) hCA) n hA hL hR
        (fun S hS hSA j hj hjS _ => hcompl (Plan.mem_gradedPlan.mpr ⟨by rwa [X.plan] at hS, hj, hjS⟩) hSA)
        (by rwa [X.plan]) (by rwa [X.plan]) h (by omega)
    mute := fun d hg hd => by
      rcases hcov d with ⟨c, rfl⟩ | ⟨_, hb⟩
      · have hc : X.carrier.grade c = n + 4 := (congrArg Prod.snd (hbc c)).symm.trans hg
        have hsc : X.carrier.scope c ≠ B := fun h => hd ((congrArg Prod.fst (hbc c)).trans h)
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨X.carrier.isPlan.subset_of_mem (X.carrier.scope_mem_plan c), hprop c⟩)
        have := X.carrier.grade_le_card_scope c
        have hsize : (X.carrier.scope c).card = n + 4 := by omega
        exact (CanonicalRecursiveTower.literal_row X.rows hprop (n + 1) hA c ⟨c, GradedLe.refl _⟩).trans
          (X.mute c (hc.trans hsize.symm) fun hi => (Finset.mem_filter.mp hi).2.elim
            (fun hl => hsc (Finset.eq_of_subset_of_card_le hl (hB.trans_le hsize.ge)))
            (fun hr => by have := Finset.card_le_card hr; omega))
      · omega
    classification := fun z => by
      rcases hcov z with ⟨c, rfl⟩ | ⟨hs, _⟩
      · rcases X.classification c with hs | ho
        · left; intro d; obtain ⟨e, he⟩ := hbelow c d
          have hd : d = ⟨old e.1, by rw [hbc, hbc]; exact e.2⟩ := Subtype.ext he.symm
          rw [hd, CanonicalRecursiveTower.literal_row]; change SharpWitnessComposition.Short (K.cell (old c)).2 _
          rw [hbc]; exact hs e
        · right; intro d; obtain ⟨e, he⟩ := hbelow c d; obtain ⟨x, hx⟩ := ho e; exact ⟨x, (congrArg old hx).trans he⟩
      · exact Or.inl (st.full_short z hs)
    render := fun hp hb => st.sectionOf hA ((X.lawful hp hb).toBelow (A, A.card)) (fun d => ne_top_of_le_ne_top htθ (X.bound hp hb d)) G θ
    readback := fun hp hb d => (st.section_boundary hA _ _ hG3 hθ3 (X.original d)).trans (X.readback hp hb d)
    lawful := fun hp hb => (st.section_lawful hA _ _ hG3 hθ3).toRespects fun d =>
      ⟨K.isPlan.subset_of_mem (K.scope_mem_plan d), (hgb d).trans (by omega)⟩
    bound := fun hp hb d => st.section_bound hA _ _ hθ3 (X.bound hp hb) d
    support := fun hp hb d => (st.section_supported hA _ _ (by omega) hθG d).substitute hG (X.support hp hb)
    agreement := fun {_ _} hp hb hq hqb {_} hγ hγθ he =>
      st.section_agreement hA _ _ _ _ hG3 hθ3 hγ hγθ (X.agreement hp hb hq hqb hγ hγθ he) }

end
end VaughtConjecture.Knight.OrdinaryPredecessorSupply
