/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.RecursiveSourceCarrier
public import VaughtConjecture.Knight.CanonicalOneCoatom
public import VaughtConjecture.Knight.SingleFaceTailRestoration
public import VaughtConjecture.Knight.FullScopeBountiful
public import VaughtConjecture.Knight.GradeCutBoundary
public import VaughtConjecture.Knight.ExactSemanticFace

@[expose] public section

namespace VaughtConjecture.Knight.CanonicalRecursiveTower
open Transform Value ExtOrd SourcePrefixRows PairedSlotEncoding PairedSlotComparison
open SharpWitnessComposition CoatomBoundaryExtension AmalgamationPlan CanonicalCodingSupport CanonicalPairedInverse
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A} (sem : Semantics D)

abbrev UpperProfile (j : ℕ) := CanonicalFieldLayer.Profile (GradeCutBoundary.rows D j sem) j (Cell D) (GradeCutBoundary.toCell D j)

def Profile : ℕ → Type 1
  | 0 => PUnit
  | 1 => CanonicalPairLocalSections.firstProfiles sem
  | 2 => CanonicalPairLocalSections.secondProfiles sem
  | n + 3 => UpperProfile sem (n + 3)

instance (j : ℕ) : Fintype (Profile sem j) := by rcases j with _ | _ | _ | j <;> dsimp only [Profile] <;> infer_instance

abbrev scheme (n : ℕ) (hn : n ≤ A.card) := RecursiveSourceCarrier.scheme D (Profile sem) n hn
abbrev boundary (n : ℕ) (hn : n ≤ A.card) := RecursiveSourceCarrier.boundary D (Profile sem) n hn
abbrev carrier (m : ℕ) (hA : m + 2 ≤ A.card) := scheme sem (m + 2) hA

theorem boundary_cell (n : ℕ) (hn : n ≤ A.card) (d : Cell D) :
    (scheme sem n hn).cell (boundary sem n hn d) = D.cell d :=
  RecursiveSourceCarrier.boundary_cell D (Profile sem) n hn d

theorem plan_eq (m : ℕ) (hm : m ≤ A.card) : (scheme sem m hm).plan = D.plan := by
  induction m with | zero => rfl | succ m ih => exact ih (Nat.le_of_succ_le hm)

def encode (n : ℕ) {p : Cell D → ExtOrd}
    (hp : RespectsSemanticsBelow sem (A, n + 3) (fun d => p d.1)) (ht : ∀ d, p d ≠ ⊤) : Profile sem (n + 3) :=
  CanonicalFieldLayer.encode (GradeCutBoundary.rows D (n + 3) sem) (n + 3) (Cell D)
    (GradeCutBoundary.toCell D (n + 3)) (GradeCutBoundary.grade_bound D (n + 3))
    ((GradeCutBoundary.pullback_respects D (n + 3) sem le_rfl hp).toRespects fun d =>
      ⟨D.isPlan.subset_of_mem (D.scope_mem_plan _), GradeCutBoundary.grade_bound D (n + 3) d⟩) ht

structure State (m : ℕ) (hA : m + 2 ≤ A.card) where
  rows : Semantics (carrier sem m hA)
  consistent : sem.IsConsistent → rows.IsConsistent
  proper_lawful : ∀ {J : Finset ι × ℕ}, ¬ A ⊆ J.1 → ∀ {p : Cell D → ExtOrd}, RespectsSemanticsBelow sem J (fun d => p d.1) →
    ∀ {r : Cell (carrier sem m hA) → ExtOrd}, (∀ d, r (boundary sem (m + 2) hA d) = p d) →
      RespectsSemanticsBelow rows J (fun d => r d.1)
  full_short : ∀ c : Cell (carrier sem m hA), (carrier sem m hA).scope c = A →
    ∀ d : (carrier sem m hA).below ((carrier sem m hA).cell c), Short ((carrier sem m hA).grade c) (rows.E c d)
  sectionOf : ∀ {K : ℕ}, m + 2 ≤ K → ∀ {p : Cell D → ExtOrd}, RespectsSemanticsBelow sem (A, K) (fun d => p d.1) →
    (∀ d, p d ≠ ⊤) → Finset ExtOrd → ExtOrd → Cell (carrier sem m hA) → ExtOrd
  section_boundary : ∀ {K} (hK : m + 2 ≤ K) {p : Cell D → ExtOrd} (hpr) (ht) {G : Finset ExtOrd} {C : ExtOrd},
    (∀ z ∈ G, SelfVis (m + 2) z) → SelfVis (m + 2) C → ∀ d, sectionOf hK (p := p) hpr ht G C (boundary sem (m + 2) hA d) = p d
  section_lawful : ∀ {K} (hK : m + 2 ≤ K) {p : Cell D → ExtOrd} (hpr) (ht) {G : Finset ExtOrd} {C : ExtOrd},
    (∀ z ∈ G, SelfVis (m + 2) z) → SelfVis (m + 2) C → RespectsSemanticsBelow rows (A, K) (fun d => sectionOf hK (p := p) hpr ht G C d.1)
  section_bound : ∀ {K} (hK : m + 2 ≤ K) {p : Cell D → ExtOrd} (hpr) (ht) {G : Finset ExtOrd} {C : ExtOrd},
    SelfVis (m + 2) C → (∀ d, p d ≤ C) → ∀ d, sectionOf hK (p := p) hpr ht G C d ≤ C
  section_supported : ∀ {K} (hK : m + 2 ≤ K) {p : Cell D → ExtOrd} (hpr) (ht) {G : Finset ExtOrd} {C : ExtOrd} {L : ℕ},
    m + 2 ≤ L → C ∈ G → ∀ d, OrbitPrefixSupport.Supported L (G : Set ExtOrd) p (sectionOf hK (p := p) hpr ht G C d)
  section_agreement : ∀ {K} (hK : m + 2 ≤ K) {p q : Cell D → ExtOrd} (hpr) (htp) (hqr) (htq) {G : Finset ExtOrd} {C h : ExtOrd},
    (∀ z ∈ G, SelfVis (m + 2) z) → SelfVis (m + 2) C → h ∈ G → h ≤ C →
    Agree p q h → Agree (sectionOf hK (p := p) hpr htp G C) (sectionOf hK (p := q) hqr htq G C) h

private theorem lift_of_equiv {E₁ E₂ : CellScheme A} {r₁ : Semantics E₁} {r₂ : Semantics E₂}
    {I J : Finset ι × ℕ} {h : GradedLe I J} (eI : E₁.below I ≃ E₂.below I) (eJ : E₁.below J ≃ E₂.below J)
    (hm : ∀ d, eJ (CellScheme.below.mono h d) = CellScheme.below.mono h (eI d))
    (hI : ∀ u, RespectsSemanticsBelow r₁ I u ↔ RespectsSemanticsBelow r₂ I (u ∘ eI.symm))
    (hJ : ∀ u, RespectsSemanticsBelow r₁ J u ↔ RespectsSemanticsBelow r₂ J (u ∘ eJ.symm))
    (hl : CappedLift r₁ h) : CappedLift r₂ h := by
  intro p q γ hpr hqr hγ hag
  obtain ⟨r, hr, hcap, hread⟩ := hl (p ∘ eI) (q ∘ eJ) γ
    ((hI _).mpr (by simpa only [Function.comp_def, Equiv.apply_symm_apply] using hpr))
    ((hJ _).mpr (by simpa only [Function.comp_def, Equiv.apply_symm_apply] using hqr)) hγ
    fun d => by simpa only [Function.comp_apply, hm] using hag (eI d)
  exact ⟨r ∘ eJ.symm, (hJ r).mp hr, fun d => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hcap (eJ.symm d), fun d => by
    have hd : eJ.symm (CellScheme.below.mono h d) = CellScheme.below.mono h (eI.symm d) :=
      eJ.injective (by rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply])
    rw [Function.comp_apply, hd, hread]; exact congrArg p (eI.apply_symm_apply d)⟩

def baseState (hA : 2 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) : State sem 0 hA where
  rows := CanonicalPairLocalSections.semantics sem hA hp
  consistent := CanonicalPairLocalSections.consistent sem hA hp
  proper_lawful {J} hJ {p} hpr {r} hread := by
    let e := CanonicalPairLocalSections.properEquiv sem hA J hJ
    have he : (fun d : (CanonicalPairLocalSections.carrier sem hA).below J => r d.1) = (fun d : D.below J => p d.1) ∘ e.symm :=
      funext fun d => let ⟨a, ha⟩ := e.surjective d; ha ▸ by simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact hread a.1
    exact he ▸ (CanonicalPairLocalSections.proper_respects_iff sem hA hp J hJ _).mp hpr
  full_short := CanonicalPairLocalSections.full_short sem hA hp
  sectionOf {_} hK {_} hpr ht := CanonicalPairLocalSections.sectionOf sem hA hp hK hpr ht
  section_boundary {_} hK {_} hpr ht {_ _} _ _ := CanonicalPairLocalSections.section_old sem hA hp hK hpr ht
  section_lawful {_} hK {_} hpr ht {_ _} := CanonicalPairLocalSections.section_lawful sem hA hp hK hpr ht
  section_bound {_} hK {_} hpr ht {_ _} := CanonicalPairLocalSections.section_bound sem hA hp hK hpr ht
  section_supported {_} hK {_} hpr ht {_ _ _} := CanonicalPairLocalSections.section_supported sem hA hp hK hpr ht
  section_agreement {_} hK {_ _} hpr htp hqr htq {_ _ _} := CanonicalPairLocalSections.section_agreement sem hA hp hK hpr htp hqr htq

theorem cut_to_sem_respects {sem : Semantics D} {j : ℕ} {v : Cell D → ExtOrd}
    (hv : RespectsSemantics (GradeCutBoundary.rows D j sem) (v ∘ GradeCutBoundary.toCell D j)) :
    RespectsSemanticsBelow sem (A, j) (fun d => v d.1) := by
  have hr := (GradeCutBoundary.respects_iff D j sem (A, j) le_rfl _).mp (hv.toBelow (A, j))
  refine (congrArg (RespectsSemanticsBelow sem (A, j)) (funext fun d => ?_)).mpr hr
  exact (congrArg v (congrArg Subtype.val ((GradeCutBoundary.belowEquiv D j (A, j) le_rfl).apply_symm_apply d))).symm

section Step
variable {sem} {m : ℕ} {hA : m + 3 ≤ A.card} {hp : ∀ d : Cell D, D.scope d ≠ A} {P : State sem m (Nat.le_of_succ_le hA)}

abbrev prev (sem : Semantics D) (m : ℕ) (hA : m + 3 ≤ A.card) := carrier sem m (Nat.le_of_succ_le hA)
abbrev Prof (sem : Semantics D) (m : ℕ) := Profile sem (m + 3)
abbrev next (sem : Semantics D) (m : ℕ) (hA : m + 3 ≤ A.card) :=
  SourceLayerCarrier.scheme (prev sem m hA) (Prof sem m) (m + 3) (Nat.succ_pos (m + 2)) hA
abbrev stepOld (d : Cell (prev sem m hA)) :=
  SourceLayerCarrier.toCell (prev sem m hA) (Prof sem m) (m + 3) (Nat.succ_pos (m + 2)) hA (.inl d)
abbrev stepCtrl (hA : m + 3 ≤ A.card) :=
  SourceLayerCarrier.controller (prev sem m hA) (Prof sem m) (m + 3) (Nat.succ_pos (m + 2)) hA
abbrev stepGrid (m : ℕ) := sourceGrid (m + 3) (Fintype.card (Cell D))
abbrev stepCeil (m : ℕ) := CanonicalFieldLayer.ceiling (m + 3) (Cell D)

theorem stepSep (hp : ∀ d : Cell D, D.scope d ≠ A) (d : Cell (prev sem m hA)) :
    ¬ GradedLe (A, m + 3) ((prev sem m hA).cell d) :=
  RecursiveSourceCarrier.separated D (Profile sem) hp (m + 2) (Nat.le_of_succ_le hA) d

abbrev stepOwnerEquiv (hA : m + 3 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) :=
  SeparatedSourceLayerCarrier.ownerEquiv (prev sem m hA) (Prof sem m) (m + 3) (Nat.succ_pos (m + 2)) hA (stepSep hp)
abbrev stepCtrlEquiv (hA : m + 3 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) :=
  SeparatedSourceLayerCarrier.controllerEquiv (prev sem m hA) (Prof sem m) (m + 3) (Nat.succ_pos (m + 2)) hA (stepSep hp)
abbrev stepMember (hA : m + 3 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) :=
  (stepCtrlEquiv (sem := sem) (m := m) hA hp).symm
theorem stepProf_lawful (q : Prof sem m) : RespectsSemanticsBelow sem (A, m + 3) (fun d => q.val d.1) :=
  cut_to_sem_respects q.property.1
theorem stepGrid_vis {z} (hz : z ∈ stepGrid (D := D) m) : SelfVis (m + 2) z := selfVis_mono (sourceGrid_visible hz) (Nat.le_succ _)
theorem stepCeil_vis : SelfVis (m + 2) (stepCeil (D := D) m) := stepGrid_vis (sourceGrid_endpoint le_rfl)
abbrev stepSel (hA : m + 3 ≤ A.card) (P : State sem m (Nat.le_of_succ_le hA)) (q : Prof sem m) :=
  P.sectionOf (Nat.le_succ (m + 2)) (stepProf_lawful q) q.property.2.2 (stepGrid (D := D) m) (stepCeil (D := D) m)
def stepLower (hA : m + 3 ≤ A.card) (P : State sem m (Nat.le_of_succ_le hA)) (q : Prof sem m) (d : Cell (next sem m hA)) : ExtOrd :=
  match SourceLayerCarrier.toOcc _ _ _ _ _ d with | .inl x => stepSel hA P q x | .inr _ => ⊥
theorem stepLower_old (P : State sem m (Nat.le_of_succ_le hA)) (q : Prof sem m) (d : Cell (prev sem m hA)) :
    stepLower hA P q (stepOld d) = stepSel hA P q d := by simp only [stepLower, stepOld, SourceLayerCarrier.toOcc_toCell]

def stepData (hA : m + 3 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) (P : State sem m (Nat.le_of_succ_le hA)) :
    SourcePrefixLayer.Data (next sem m hA) (m + 3) (Cell D) where
  base := SeparatedSourceLayerCarrier.base _ _ _ _ _ (stepSep hp) P.rows
  separated c hc := by obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ c hc; rw [SourceLayerCarrier.cell_toCell]; exact stepSep hp x
  grid := stepGrid (D := D) m
  bot_mem := sourceGrid_bot _ _
  ceiling := stepCeil (D := D) m
  ceiling_mem := sourceGrid_endpoint le_rfl
  grid_bound _ hh := CanonicalFieldLayer.grid_bound (m + 3) (Cell D) hh
  grid_visible _ hh := sourceGrid_visible hh
  boundary c := (stepMember hA hp c).val
  lower c := stepLower hA P (stepMember hA hp c)
  lower_bound c d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd; rw [stepLower_old]
    exact P.section_bound (Nat.le_succ (m + 2)) (stepProf_lawful _) _ stepCeil_vis
      (CanonicalFieldLayer.profile_bound (GradeCutBoundary.rows D (m + 3) sem) (m + 3) (Cell D) _ _) x
  lower_lawful c d hg hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    refine (SeparatedSourceLayerCarrier.base_respects_iff (prev sem m hA) _ _ _ _ (stepSep hp) P.rows x _).mpr ?_
    have hx : GradedLe ((prev sem m hA).cell x) (A, m + 3) :=
      ⟨(prev sem m hA).isPlan.subset_of_mem ((prev sem m hA).scope_mem_plan x),
       by simpa only [CellScheme.grade, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index] using hg⟩
    have hlaw := (P.section_lawful (Nat.le_succ (m + 2)) (stepProf_lawful (stepMember hA hp c))
      (stepMember hA hp c).property.2.2 (G := stepGrid (D := D) m) (C := stepCeil (D := D) m)
      (fun _ => stepGrid_vis) stepCeil_vis).mono hx
    exact (congrArg (RespectsSemanticsBelow P.rows _) (funext fun e => stepLower_old P _ e.1)).mpr hlaw
  grid_agreement p q h hh hag d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    change min (stepLower hA P _ (stepOld x)) h = min (stepLower hA P _ (stepOld x)) h
    rw [stepLower_old, stepLower_old]
    exact P.section_agreement (Nat.le_succ (m + 2)) (stepProf_lawful _) (stepMember hA hp p).property.2.2
      (stepProf_lawful _) (stepMember hA hp q).property.2.2 (fun _ => stepGrid_vis) stepCeil_vis
      hh (CanonicalFieldLayer.grid_bound (m + 3) (Cell D) hh) hag x

abbrev stepRows (hA : m + 3 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) (P : State sem m (Nat.le_of_succ_le hA)) :=
  (stepData hA hp P).rows
abbrev stepSource (hA : m + 3 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) (P : State sem m (Nat.le_of_succ_le hA)) (q : Prof sem m) :=
  (stepData hA hp P).profile (stepCtrl hA q)

theorem stepSource_old (q : Prof sem m) (d : Cell (prev sem m hA)) :
    stepSource hA hp P q (stepOld d) = stepSel hA P q d := by
  rw [stepSource, SourcePrefixLayer.Data.profile_old _ _ (SeparatedSourceLayerCarrier.old_not_full _ _ _ _ _ (stepSep hp) d)]
  change stepLower hA P (stepMember hA hp (stepCtrl hA q)) (stepOld d) = _
  rw [show stepMember hA hp (stepCtrl hA q) = q from (stepCtrlEquiv hA hp).symm_apply_apply q, stepLower_old]

theorem stepSource_boundary (q : Prof sem m) (d : Cell D) :
    stepSource hA hp P q (boundary sem (m + 3) hA d) = q.val d := by
  change stepSource hA hp P q (stepOld (boundary sem (m + 2) (Nat.le_of_succ_le hA) d)) = _
  rw [stepSource_old]
  exact P.section_boundary (Nat.le_succ (m + 2)) (stepProf_lawful q) q.property.2.2 (fun _ => stepGrid_vis) stepCeil_vis d

theorem stepSource_supported (q : Prof sem m) (d : Cell (next sem m hA)) :
    OrbitPrefixSupport.Supported (m + 3) (stepGrid (D := D) m : Set ExtOrd) q.val (stepSource hA hp P q d) := by
  by_cases hd : (next sem m hA).cell d = (A, m + 3)
  · exact Or.inr (Or.inl (by
      change (stepData hA hp P).profile _ d ∈ _
      rw [show d = (⟨d, hd⟩ : SourcePrefixLayer.Controller _ (m + 3)).1 from rfl, SourcePrefixLayer.Data.profile_new]
      exact cut_mem (sourceGrid_bot _ _) _ _))
  · obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd; rw [stepSource_old]
    exact P.section_supported (Nat.le_succ (m + 2)) (stepProf_lawful q) q.property.2.2 (Nat.le_succ (m + 2)) (sourceGrid_endpoint le_rfl) x

theorem stepSource_short (q : Prof sem m) (d : Cell (next sem m hA)) : Short (m + 3) (stepSource hA hp P q d) :=
  CanonicalFieldLayer.supported_short (fun _ hh => CanonicalFieldLayer.grid_short (m + 3) (Cell D) hh)
    (CanonicalFieldLayer.profile_short (GradeCutBoundary.rows D (m + 3) sem) (m + 3) (Cell D) _ q) (stepSource_supported q d)

theorem stepSource_agree (p q : Prof sem m) {h : ExtOrd} (hh : h ∈ stepGrid (D := D) m) (hag : Agree p.val q.val h) :
    Agree (stepSource hA hp P p) (stepSource hA hp P q) h := fun d => by
  by_cases hd : (next sem m hA).cell d = (A, m + 3)
  · exact (stepData hA hp P).profile_prefix hh (by
      change Agree (stepMember hA hp (stepCtrl hA p)).val (stepMember hA hp (stepCtrl hA q)).val h
      rw [show stepMember hA hp (stepCtrl hA p) = p from (stepCtrlEquiv hA hp).symm_apply_apply p,
        show stepMember hA hp (stepCtrl hA q) = q from (stepCtrlEquiv hA hp).symm_apply_apply q]; exact hag) ⟨d, by rw [hd]; exact GradedLe.refl _⟩
  · obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    change min (stepSource hA hp P p (stepOld x)) h = min (stepSource hA hp P q (stepOld x)) h
    rw [stepSource_old, stepSource_old]
    exact P.section_agreement (Nat.le_succ (m + 2)) (stepProf_lawful p) p.property.2.2
      (stepProf_lawful q) q.property.2.2 (fun _ => stepGrid_vis) stepCeil_vis hh (CanonicalFieldLayer.grid_bound (m + 3) (Cell D) hh) hag x

theorem stepInherited_row (c : Cell (prev sem m hA)) (d : (prev sem m hA).below ((prev sem m hA).cell c)) :
    (stepRows hA hp P).E (stepOld c) (stepOwnerEquiv hA hp c d) = P.rows.E c d := by
  rw [SourcePrefixLayer.Data.row_old _ (SeparatedSourceLayerCarrier.old_not_full _ _ _ _ _ (stepSep hp) c)]
  exact SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ c d

abbrev stepEquiv (sem : Semantics D) (m : ℕ) (hA : m + 3 ≤ A.card) (J : Finset ι × ℕ) (hJ : ¬ GradedLe (A, m + 3) J) :=
  HighLayerBountiful.equiv (prev sem m hA) (Prof sem m) (m + 3) (Nat.succ_pos (m + 2)) hA J hJ

theorem stepRespects_iff (J : Finset ι × ℕ) (hJ : ¬ GradedLe (A, m + 3) J) (p : (prev sem m hA).below J → ExtOrd) :
    RespectsSemanticsBelow P.rows J p ↔ RespectsSemanticsBelow (stepRows hA hp P) J (p ∘ (stepEquiv sem m hA J hJ).symm) :=
  respects_iff_of_equiv (stepEquiv sem m hA J hJ)
    (fun d => (congrArg Prod.snd (HighLayerBountiful.equiv_cell _ _ _ _ _ J hJ d)).symm)
    (fun _ _ => by simp only [CellScheme.scope, stepEquiv, HighLayerBountiful.equiv_cell])
    (fun b d _ => (stepInherited_row b.1 d).symm) p

theorem stepFull_short (c : Cell (next sem m hA)) (hc : (next sem m hA).scope c = A)
    (d : (next sem m hA).below ((next sem m hA).cell c)) : Short ((next sem m hA).grade c) ((stepRows hA hp P).E c d) := by
  by_cases he : (next sem m hA).cell c = (A, m + 3)
  · obtain ⟨q, hq⟩ := (stepCtrlEquiv hA hp).surjective ⟨c, he⟩
    have hv : (stepCtrl hA q).1 = c := congrArg Subtype.val hq; subst hv
    rw [(stepData hA hp P).row_new, show (next sem m hA).grade (stepCtrl hA q).1 = m + 3 from congrArg Prod.snd (stepCtrl hA q).2]
    exact stepSource_short q d.1
  · obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ c he; obtain ⟨e, rfl⟩ := (stepOwnerEquiv hA hp x).surjective d
    rw [stepInherited_row]
    have hi := SourceLayerCarrier.cell_toCell (prev sem m hA) (Prof sem m) (m + 3) (Nat.succ_pos (m + 2)) hA (.inl x)
    change Short ((next sem m hA).grade (stepOld x)) _
    rw [show (next sem m hA).grade (stepOld x) = (prev sem m hA).grade x from congrArg Prod.snd hi]
    exact P.full_short x ((congrArg Prod.fst hi).symm.trans hc) e

theorem stepProper_lawful {J : Finset ι × ℕ} (hJ : ¬ A ⊆ J.1) {p : Cell D → ExtOrd}
    (hpr : RespectsSemanticsBelow sem J (fun d => p d.1))
    {r : Cell (next sem m hA) → ExtOrd} (hread : ∀ d, r (boundary sem (m + 3) hA d) = p d) :
    RespectsSemanticsBelow (stepRows hA hp P) J (fun d => r d.1) := by
  let e := stepEquiv sem m hA J (fun h => hJ h.1)
  have he : (fun d : (next sem m hA).below J => r d.1) = (fun d : (prev sem m hA).below J => r (stepOld d.1)) ∘ e.symm :=
    funext fun d => let ⟨a, ha⟩ := e.surjective d; ha ▸ by simp only [Function.comp_apply, Equiv.symm_apply_apply]; rfl
  exact he ▸ (stepRespects_iff J (fun h => hJ h.1) _).mp (P.proper_lawful hJ hpr (r := fun d => r (stepOld d)) hread)

def stepState (hA : m + 3 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) (P : State sem m (Nat.le_of_succ_le hA)) :
    State sem (m + 1) hA where
  rows := stepRows hA hp P
  consistent hs := SourcePrefixLayer.Data.consistent _ fun c hc => by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ c hc
    refine (SeparatedSourceLayerCarrier.base_respects_iff (prev sem m hA) _ _ _ _ (stepSep hp) P.rows x _).mpr ?_
    exact (show (stepData hA hp P).base.E (stepOld x) ∘ stepOwnerEquiv hA hp x = P.rows.E x from
      funext fun d => SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ x d).symm ▸ P.consistent hs x
  proper_lawful := stepProper_lawful
  full_short := stepFull_short
  sectionOf {K} hK {p} hpr ht G C d :=
    PairedSlotDecoder.decode (m + 3) (values p) G C
      (stepSource hA hp P (encode sem m (hpr.mono (show GradedLe (A, m + 3) (A, K) from ⟨Finset.Subset.refl _, hK⟩)) ht) d)
  section_boundary {_} hK {p} hpr ht {G C} hG hC d := by
    change PairedSlotDecoder.decode (m + 3) (values p) G C (stepSource hA hp P _ (boundary sem (m + 3) hA d)) = p d
    rw [stepSource_boundary]; exact PairedSlotDecoder.decode_normalize hG hC ht d
  section_lawful {K} hK {p} hpr ht {G C} hG hC := by
    let q := encode sem m (hpr.mono (show GradedLe (A, m + 3) (A, K) from ⟨Finset.Subset.refl _, hK⟩)) ht
    let s (d : Cell (next sem m hA)) := PairedSlotDecoder.decode (m + 3) (values p) G C (stepSource hA hp P q d)
    have hprop (c : Cell (next sem m hA)) (hc : (next sem m hA).scope c ≠ A) (hg : (next sem m hA).grade c ≤ K) :
        RespectsSemanticsBelow (stepRows hA hp P) ((next sem m hA).cell c) (fun d => s d.1) :=
      stepProper_lawful (fun ha => hc (Finset.Subset.antisymm ((next sem m hA).isPlan.subset_of_mem ((next sem m hA).scope_mem_plan c)) ha))
        (hpr.mono ⟨(next sem m hA).isPlan.subset_of_mem ((next sem m hA).scope_mem_plan c), hg⟩)
        fun d => by dsimp only [s]; rw [stepSource_boundary]; exact PairedSlotDecoder.decode_normalize hG hC ht d
    have hl : RespectsSemanticsBelow (stepRows hA hp P) (A, m + 3) (fun d => s d.1) :=
      (stepData hA hp P).decoded_respects (stepCtrl hA q) le_rfl (PairedSlotDecoder.decode_witness hG hC)
        (fun c hc => by
          have he : (next sem m hA).cell c.1 ≠ (A, m + 3) := fun he => hc (congrArg Prod.fst he)
          have hr := ((stepData hA hp P).old_respects_iff he).mp (hprop c.1 hc (c.2.2.trans hK))
          change RespectsSemanticsBelow (stepData hA hp P).base _
            (fun d => PairedSlotDecoder.decode (m + 3) (values p) G C ((stepData hA hp P).profile _ d.1)) at hr
          simpa only [SourcePrefixLayer.Data.profile_old _ _ ((stepData hA hp P).below_old he _)] using hr)
        (fun c hc => stepFull_short c.1 hc)
    exact SourcePrefixLayer.respects_below_of_lower (stepRows hA hp P) (A, K) s fun c => by
      by_cases hc : (next sem m hA).scope c.1 = A
      · exact hl.mono ⟨(next sem m hA).isPlan.subset_of_mem ((next sem m hA).scope_mem_plan c.1),
          RecursiveSourceCarrier.full_grade D (Profile sem) hp (m + 3) hA c.1 hc⟩
      · exact hprop c.1 hc c.2.2
  section_bound {_} _ {_} _ _ {_ _} hC hb _ := PairedSlotDecoder.decode_le hC (fun _ ha => let ⟨e, he⟩ := mem_values.mp ha; he ▸ hb e) _
  section_supported {_} _ {_} _ _ {_ _ _} hL hCG _ := PairedSlotDecoder.decode_supported hL hCG _
  section_agreement {K} hK {_ _} hpr htp hqr htq {_ _ _} hG hC hh hhC hag := by
    obtain ⟨heG, _, heAgree, hpReach, hqReach, hcmp⟩ := largestCommonCut_spec (j := m + 3) hG hC hC hh hhC hhC htp htq hag
    exact (stepSource_agree (encode sem m (hpr.mono (show GradedLe (A, m + 3) (A, K) from ⟨Finset.Subset.refl _, hK⟩)) htp)
      (encode sem m (hqr.mono (show GradedLe (A, m + 3) (A, K) from ⟨Finset.Subset.refl _, hK⟩)) htq) heG heAgree).decode
      (PairedSlotDecoder.decode_witness hG hC).mono (PairedSlotDecoder.decode_witness hG hC).mono hpReach hqReach fun _ _ => hcmp _

private theorem stepLower_lift {I J : Finset ι × ℕ} (h : GradedLe I J) (hJ : J.2 ≤ m + 2) (hb : CappedLift P.rows h) :
    CappedLift (stepRows hA hp P) h := by
  have hJn : ¬ GradedLe (A, m + 3) J := fun he => by have := he.2; omega
  exact lift_of_equiv (stepEquiv sem m hA I fun hi => hJn (hi.trans h)) (stepEquiv sem m hA J hJn)
    (fun _ => rfl) (stepRespects_iff I _) (stepRespects_iff J hJn) hb

end Step

def state (hp : ∀ d : Cell D, D.scope d ≠ A) : (m : ℕ) → (hA : m + 2 ≤ A.card) → State sem m hA
  | 0, hA => baseState sem hA hp
  | m + 1, hA => stepState hA hp (state hp m (Nat.le_of_succ_le hA))

abbrev rows (hp : ∀ d : Cell D, D.scope d ≠ A) (m : ℕ) (hA : m + 2 ≤ A.card) := (state sem hp m hA).rows

theorem consistent (hp : ∀ d : Cell D, D.scope d ≠ A) (hs : sem.IsConsistent) (m : ℕ) (hA : m + 2 ≤ A.card) :
    (rows sem hp m hA).IsConsistent := (state sem hp m hA).consistent hs

private def properEquiv : (m : ℕ) → (hA : m + 2 ≤ A.card) → (J : Finset ι × ℕ) → ¬ A ⊆ J.1 → D.below J ≃ (carrier sem m hA).below J
  | 0, hA, J, hJ => CanonicalPairLocalSections.properEquiv sem hA J hJ
  | m + 1, hA, J, hJ => (properEquiv m (Nat.le_of_succ_le hA) J hJ).trans (stepEquiv sem m hA J fun h => hJ h.1)

private theorem properEquiv_val (m : ℕ) (hA : m + 2 ≤ A.card) (J : Finset ι × ℕ) (hJ : ¬ A ⊆ J.1) (d : D.below J) :
    (properEquiv sem m hA J hJ d).1 = boundary sem (m + 2) hA d.1 := by
  induction m with | zero => rfl | succ m ih => exact congrArg stepOld (ih (Nat.le_of_succ_le hA))

private theorem proper_respects_iff (hp : ∀ d : Cell D, D.scope d ≠ A) (m : ℕ) (hA : m + 2 ≤ A.card)
    (J : Finset ι × ℕ) (hJ : ¬ A ⊆ J.1) (p : D.below J → ExtOrd) :
    RespectsSemanticsBelow sem J p ↔ RespectsSemanticsBelow (rows sem hp m hA) J (p ∘ (properEquiv sem m hA J hJ).symm) := by
  induction m with
  | zero => exact CanonicalPairLocalSections.proper_respects_iff sem hA hp J hJ p
  | succ m ih => exact (ih (Nat.le_of_succ_le hA)).trans (stepRespects_iff (P := state sem hp m (Nat.le_of_succ_le hA)) J (fun h => hJ h.1) _)

theorem proper_lift (hp : ∀ d : Cell D, D.scope d ≠ A) (m : ℕ) (hA : m + 2 ≤ A.card)
    {I J : Finset ι × ℕ} (h : GradedLe I J) (hJ : ¬ A ⊆ J.1) (hl : CappedLift sem h) : CappedLift (rows sem hp m hA) h :=
  lift_of_equiv (properEquiv sem m hA I fun hi => hJ (hi.trans h.1)) (properEquiv sem m hA J hJ)
    (fun d => Subtype.ext ((properEquiv_val sem m hA J hJ _).trans (properEquiv_val sem m hA I _ d).symm))
    (proper_respects_iff sem hp m hA I _) (proper_respects_iff sem hp m hA J hJ) hl

theorem literal_row (hp : ∀ d : Cell D, D.scope d ≠ A) (m : ℕ) (hA : m + 2 ≤ A.card) (c : Cell D) (d : D.below (D.cell c)) :
    (rows sem hp m hA).E (boundary sem (m + 2) hA c) ⟨boundary sem (m + 2) hA d.1, by rw [boundary_cell, boundary_cell]; exact d.2⟩ = sem.E c d := by
  induction m with
  | zero => exact CanonicalPairLocalSections.old_row sem hA hp c d
  | succ m ih =>
    let hm := Nat.le_of_succ_le hA
    exact (stepInherited_row (P := state sem hp m hm) (boundary sem (m + 2) hm c)
      ⟨boundary sem (m + 2) hm d.1, by rw [boundary_cell, boundary_cell]; exact d.2⟩).trans (ih hm)

def face {B : Finset ι} {E : CellScheme B} {old : Semantics E} (F : ExactSemanticFace old sem) (hB : ¬ A ⊆ B)
    (hp : ∀ d : Cell D, D.scope d ≠ A) (m : ℕ) (hA : m + 2 ≤ A.card) : ExactSemanticFace old (rows sem hp m hA) where
  map := F.map.trans (boundary sem (m + 2) hA).toEmbedding
  index c := (boundary_cell sem (m + 2) hA (F.map c)).trans (F.index c)
  exhaustive z hz := by
    rcases RecursiveSourceCarrier.classify D (Profile sem) (m + 2) hA z with ⟨d, rfl⟩ | ⟨_, _, _, he⟩
    · obtain ⟨c, rfl⟩ := F.exhaustive d (by change (D.cell d).1 ⊆ B; change ((carrier sem m hA).cell (boundary sem (m + 2) hA d)).1 ⊆ B at hz; simpa only [boundary_cell] using hz)
      exact ⟨c, rfl⟩
    · change ((carrier sem m hA).cell z).1 ⊆ B at hz; rw [he] at hz; exact (hB hz).elim
  row c d := (literal_row sem hp m hA (F.map c) (F.belowMap c d)).trans (F.row c d)

theorem coded (hp : ∀ d : Cell D, D.scope d ≠ A) (hc : sem.IsCoded) (m : ℕ) (hA : m + 2 ≤ A.card) :
    (rows sem hp m hA).IsCoded := by
  induction m with
  | zero => exact CanonicalSeedCoding.pair sem hA hp hc
  | succ m ih =>
    let P := state sem hp m (Nat.le_of_succ_le hA)
    refine layer (prev sem m hA) _ (m + 3) (Nat.succ_pos (m + 2)) hA (stepSep hp) P.rows _ (ih (Nat.le_of_succ_le hA)) stepInherited_row fun q d => ?_
    change IsCodedLabel (m + 3) ((stepData hA hp P).rows.E (stepCtrl hA q).1 d)
    rw [(stepData hA hp P).row_new (stepCtrl hA q) d]
    exact supported (fun _ hh => grid (m + 3) _ hh)
      (field (GradeCutBoundary.rows D (m + 3) sem) (m + 3) (GradeCutBoundary.toCell D (m + 3)) q) (stepSource_supported q d.1)

def boundaryTarget (m : ℕ) (hA : m + 2 ≤ A.card) (d : D.below (A, m + 2)) : (carrier sem m hA).below (A, m + 2) :=
  ⟨boundary sem (m + 2) hA d.1, by rw [boundary_cell]; exact d.2⟩

theorem exists_top_section (hp : ∀ d : Cell D, D.scope d ≠ A) (m : ℕ) (hA : m + 2 ≤ A.card)
    {p : D.below (A, m + 2) → ExtOrd} (hpr : RespectsSemanticsBelow sem (A, m + 2) p) :
    ∃ r : (carrier sem m hA).below (A, m + 2) → ExtOrd, RespectsSemanticsBelow (rows sem hp m hA) (A, m + 2) r ∧
      ∀ d, r (boundaryTarget sem m hA d) = p d := by
  classical
  obtain ⟨S, u, hu, _, hcode, hdecode⟩ := hpr.exists_coded_representative (fun d => d.2.2) le_rfl
  let v : Cell D → ExtOrd := fun d => if hd : D.grade d ≤ m + 2 then u ⟨d, D.isPlan.subset_of_mem (D.scope_mem_plan d), hd⟩ else ⊥
  have hv (d : D.below (A, m + 2)) : v d.1 = u d := dite_eq_left d.2.2
  have hvr : RespectsSemanticsBelow sem (A, m + 2) (fun d => v d.1) := by simpa only [hv] using hu
  have hvt (d : Cell D) : v d ≠ ⊤ := by
    dsimp only [v]; split_ifs with hd
    · rcases mem_codedAlphabet_iff.mp (hcode ⟨d, D.isPlan.subset_of_mem (D.scope_mem_plan d), hd⟩) with hb | ⟨_, _, _, _, he⟩
      · exact hb.trans_ne bot_ne_top
      · exact he.trans_ne (ofOrd_ne_top _)
    · exact bot_ne_top
  let T := state sem hp m hA
  exact ⟨fun d => canonicalDecoder S (m + 2) (T.sectionOf le_rfl hvr hvt ∅ ⊤ d.1),
    (T.section_lawful le_rfl hvr hvt (by simp) (extVisibilityReplace_top _ _)).decoded S fun d => d.2.2,
    fun d => (congrArg (canonicalDecoder S (m + 2))
      ((T.section_boundary le_rfl hvr hvt (by simp) (extVisibilityReplace_top _ _) d.1).trans (hv d))).trans (hdecode d)⟩

theorem grade_bound (n : ℕ) (hn : n ≤ A.card) (hg : ∀ d : Cell D, D.grade d ≤ n) (d : Cell (scheme sem n hn)) :
    (scheme sem n hn).grade d ≤ n := by
  rcases RecursiveSourceCarrier.classify D (Profile sem) n hn d with ⟨c, rfl⟩ | ⟨_, _, hj, he⟩
  · exact (congrArg Prod.snd (boundary_cell sem n hn c)).le.trans (hg c)
  · exact (congrArg Prod.snd he).le.trans hj

theorem complete_through (n : ℕ) (hn : n ≤ A.card)
    (hc : ∀ J ∈ Plan.gradedPlan D.plan, J.1 ≠ A → ∃ d : Cell D, D.cell d = J)
    (J : Finset ι × ℕ) (hJ : J ∈ Plan.gradedPlan (scheme sem n hn).plan) (hj : J.2 ≤ n) :
    ∃ d, (scheme sem n hn).cell d = J := by
  have hm : J ∈ Plan.gradedPlan D.plan := by simpa only [plan_eq] using hJ
  by_cases hs : J.1 = A
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Plan.mem_gradedPlan.mp hm).2.1)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n by omega)
    let botP {X : Type} [Fintype X] (j : ℕ) {E : CellScheme A} (s : Semantics E) (o : Cell E → X) :
        CanonicalFieldLayer.Profile s j X o :=
      ⟨fun _ => ⊥, ⟨fun _ => (extVisibilityReplace_bot _ _).symm,
        fun c => by simpa only [Function.comp_apply, min_self] using TransformsTo.to_bot (s.E c), fun _ b _ _ => ⟨b, rfl, le_rfl⟩⟩, rfl, fun _ => bot_ne_top⟩
    let bot : (j : ℕ) → Profile sem j
      | 0 => PUnit.unit | 1 => botP 1 _ _ | 2 => botP 2 _ _ | _ + 3 => botP _ _ _
    exact ⟨RecursiveSourceCarrier.retained D (Profile sem) i t hn (bot (i + 1)),
      (RecursiveSourceCarrier.retained_cell D (Profile sem) i t hn _).trans (Prod.ext hs.symm hi.symm)⟩
  · obtain ⟨d, hd⟩ := hc J hm hs; exact ⟨boundary sem n hn d, (boundary_cell sem n hn d).trans hd⟩

section BountifulStep
variable {sem} {m : ℕ} {hA : m + 3 ≤ A.card} {hp : ∀ d : Cell D, D.scope d ≠ A}

private abbrev cut (D : CellScheme A) (m : ℕ) := GradeCutBoundary.scheme D (m + 3)
private abbrev cutRows (sem : Semantics D) (m : ℕ) := GradeCutBoundary.rows D (m + 3) sem
private abbrev occ (D : CellScheme A) (m : ℕ) := GradeCutBoundary.toCell D (m + 3)
private abbrev outRows (sem : Semantics D) (m : ℕ) (hA : m + 3 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) := rows sem hp (m + 1) hA

private def oldTarget (hA : m + 3 ≤ A.card) (d : Cell (cut D m)) : (next sem m hA).below (A, m + 3) :=
  ⟨boundary sem (m + 3) hA (occ D m d), by
    have he : (next sem m hA).cell (boundary sem (m + 3) hA (occ D m d)) = D.cell (occ D m d) := boundary_cell sem (m + 3) hA _
    rw [he]; exact ⟨D.isPlan.subset_of_mem (D.scope_mem_plan _), GradeCutBoundary.grade_bound D _ d⟩⟩

private theorem step_cut_prefix (a : Prof sem m) {p : Cell (cut D m) → ExtOrd} (hpr : RespectsSemantics (cutRows sem m) p)
    (ht : ∀ d, p d ≠ ⊤) {B : ℕ} (hB : B ≤ 2 * Fintype.card (Cell D) + 1)
    (hag : ∀ d, min (a.val (occ D m d)) (CanonicalPairedInverse.grid (m + 3) B) = min (p d) (CanonicalPairedInverse.grid (m + 3) B)) :
    ∃ r : (next sem m hA).below (A, m + 3) → ExtOrd, RespectsSemanticsBelow (outRows sem m hA hp) (A, m + 3) r ∧
      (∀ d, r (oldTarget hA d) = p d) ∧
      ∀ d, min (r d) (CanonicalPairedInverse.grid (m + 3) B) =
        min (stepSource hA hp (state sem hp m (Nat.le_of_succ_le hA)) a d.1) (CanonicalPairedInverse.grid (m + 3) B) := by
  classical
  let P := state sem hp m (Nat.le_of_succ_le hA); let o := occ D m; let v := Function.extend o p a.val
  have hv (d) : v (o d) = p d := o.injective.extend_apply p a.val d
  have hvl : RespectsSemanticsBelow sem (A, m + 3) (fun d => v d.1) :=
    cut_to_sem_respects (by simpa only [Function.comp_def, show ∀ d, v (GradeCutBoundary.toCell D (m + 3) d) = p d from hv] using hpr)
  have hvt (x : Cell D) : v x ≠ ⊤ := by
    by_cases hx : ∃ d, o d = x
    · obtain ⟨d, rfl⟩ := hx; rw [hv]; exact ht d
    · rw [show v x = a.val x from Function.extend_apply' p a.val x hx]; exact a.property.2.2 x
  have hva (x : Cell D) : min (a.val x) (CanonicalPairedInverse.grid (m + 3) B) = min (v x) (CanonicalPairedInverse.grid (m + 3) B) := by
    by_cases hx : ∃ d, o d = x
    · obtain ⟨d, rfl⟩ := hx; rw [hv]; exact hag d
    · rw [show v x = a.val x from Function.extend_apply' p a.val x hx]
  let b := encode sem m hvl hvt
  have hb := CanonicalPairedProfiles.normalize_cap (Cell D) (m + 3) a.property.2 hva
  obtain ⟨κ, hw, hread, hfix, hreach, _⟩ := CanonicalPairedInverse.exists_supported_inverse a.property.2 hvt hva
  have hcaps := OrbitPrefixSupport.decode_agree hw (CanonicalPairedInverse.grid_visible (m + 3) B)
    (by rw [gTop_of_le le_rfl]; exact le_top) hreach
    (fun z hz hzB => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hw.bot
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact hfix i (Nat.lt_of_not_ge fun hBi => not_le_of_gt hzB (ofOrd_le_ofOrd.mpr (add_le_add (by gcongr) le_rfl))))
    (fun d hd => (congrArg κ (eq_of_cap_eq_lt (hb d).symm hd)).trans ((hread d).trans (eq_of_cap_eq_lt (hva d) hd).symm))
    (stepSource_supported (hA := hA) (hp := hp) (P := P) a) (stepSource_agree (hA := hA) (hp := hp) (P := P) b a (sourceGrid_endpoint hB) hb)
  exact ⟨fun d => κ (stepSource hA hp P b d.1),
    map_respects_of_positive_cap_agreement ((stepData hA hp P).profile_respects (stepCtrl hA b))
      ((stepData hA hp P).profile_respects (stepCtrl hA a)) (fun d => d.2.2) (boundedMap_of_witness hw) (ofOrd_ne_bot _) (fun d => hcaps d.1),
    fun d => by change κ (stepSource hA hp P b (boundary sem (m + 3) hA (o d))) = p d; rw [stepSource_boundary]; exact (hread (o d)).trans (hv d),
    fun d => hcaps d.1⟩

private theorem step_bountiful
    (hb : (GradeCutBoundary.rows (prev sem m hA) (m + 2) (rows sem hp m (Nat.le_of_succ_le hA))).IsBountiful)
    (hold : CanonicalCoatomBountiful.OldLifts sem) {L R : Finset ι}
    (hL : L ∈ D.plan) (hR : R ∈ D.plan) (hLA : L ≠ A) (hRA : R ≠ A)
    (hLc : m + 3 ≤ L.card) (hRc : m + 3 ≤ R.card) (hO : L ∩ R ∈ D.plan)
    (hcover : ∀ C ∈ D.plan, C ≠ A → C ⊆ L ∨ C ⊆ R)
    (hcomplete : ∀ C ∈ D.plan, C ≠ A → m + 3 ≤ C.card → ∃ d : Cell D, D.cell d = (C, m + 3)) :
    (GradeCutBoundary.rows (next sem m hA) (m + 3) (outRows sem m hA hp)).IsBountiful := by
  have fullSide {L' R' C : Finset ι} (hL' : L' ∈ D.plan) (hR' : R' ∈ D.plan) (hLA' : L' ≠ A) (hRA' : R' ≠ A)
      (hLc' : m + 3 ≤ L'.card) (hRc' : m + 3 ≤ R'.card) (hO' : L' ∩ R' ∈ D.plan)
      (hcov' : ∀ C ∈ D.plan, C ≠ A → C ⊆ L' ∨ C ⊆ R') (hC : C ∈ D.plan) (hCA : C ≠ A) (hCc : m + 3 ≤ C.card) (hCL : C ⊆ L') :
      CappedLift (outRows sem m hA hp) (show GradedLe (C, m + 3) (A, m + 3) from ⟨D.isPlan.subset_of_mem hC, le_rfl⟩) := by
    have hlow : CappedLift (outRows sem m hA hp) (show GradedLe (C, m + 2) (A, m + 2) from ⟨D.isPlan.subset_of_mem hC, le_rfl⟩) :=
      stepLower_lift _ le_rfl ((GradeCutLifting.lift_iff (rows sem hp m (Nat.le_of_succ_le hA)) (m + 2) _ le_rfl).mp (lift_of_bountiful hb
        (by change (C, m + 2) ∈ Plan.gradedPlan (prev sem m hA).plan; rw [plan_eq]; exact Plan.mem_gradedPlan.mpr ⟨hC, by omega, Nat.le_of_succ_le hCc⟩)
        (by change (A, m + 2) ∈ Plan.gradedPlan (prev sem m hA).plan; rw [plan_eq]; exact Plan.mem_gradedPlan.mpr ⟨D.isPlan.domain_mem, by omega, Nat.le_of_succ_le hA⟩) _))
    have hCnot : ¬ A ⊆ C := fun h => hCA (Finset.Subset.antisymm (D.isPlan.subset_of_mem hC) h)
    let E : (cut D m).below (C, m + 3) ≃ (next sem m hA).below (C, m + 3) :=
      (GradeCutBoundary.belowEquiv D (m + 3) (C, m + 3) le_rfl).trans (properEquiv sem (m + 1) hA (C, m + 3) hCnot)
    have hEval (d) : (E d).1 = (oldTarget (sem := sem) hA d.1).1 := properEquiv_val sem (m + 1) hA (C, m + 3) hCnot _
    have hEcell (d) : (next sem m hA).cell (E d).1 = (cut D m).cell d.1 := by rw [hEval]; exact boundary_cell sem (m + 3) hA _
    have cov (d : Cell (cut D m)) : GradedLe ((cut D m).cell d) (L', m + 3) ∨ GradedLe ((cut D m).cell d) (R', m + 3) :=
      (hcov' _ (D.scope_mem_plan _) (hp (occ D m d))).imp (fun h => ⟨h, GradeCutBoundary.grade_bound D _ d⟩) (fun h => ⟨h, GradeCutBoundary.grade_bound D _ d⟩)
    have hleft : CappedLift (cutRows sem m) (show GradedLe (C, m + 3) (L', m + 3) from ⟨hCL, le_rfl⟩) :=
      (GradeCutLifting.lift_iff sem (m + 3) _ le_rfl).mpr
        (hold (C, m + 3) (L', m + 3) (Plan.mem_gradedPlan.mpr ⟨hC, Nat.succ_pos (m + 2), hCc⟩)
          (Plan.mem_gradedPlan.mpr ⟨hL', Nat.succ_pos (m + 2), hLc'⟩) hLA' ⟨hCL, le_rfl⟩)
    have hright : CappedLift (cutRows sem m) (target_le_right (U := (L', m + 3)) (V := (R', m + 3))) := by
      refine (GradeCutLifting.lift_iff sem (m + 3) _ le_rfl).mpr ?_
      by_cases hne : (L' ∩ R').Nonempty
      · exact hold _ _ (target_mem_gradedPlan hO' (Nat.succ_pos (m + 2)) (Nat.succ_pos (m + 2)) hne) (Plan.mem_gradedPlan.mpr ⟨hR', by omega, hRc'⟩) hRA' target_le_right
      · let := target_empty (D := D) (U := (L', m + 3)) (V := (R', m + 3)) (Finset.not_nonempty_iff_eq_empty.mp hne)
        exact lift_empty target_le_right
    intro p q γ hpr hqr hγ hag
    have hp₀ : RespectsSemanticsBelow (cutRows sem m) (C, m + 3) (p ∘ E) :=
      GradeCutBoundary.pullback_respects D (m + 3) sem le_rfl
        ((proper_respects_iff sem hp (m + 1) hA (C, m + 3) hCnot (p ∘ properEquiv sem (m + 1) hA (C, m + 3) hCnot)).mpr
          (by simpa only [Function.comp_def, Equiv.apply_symm_apply] using hpr))
    by_cases hγb : γ = ⊥
    · obtain ⟨b, hbread⟩ := section_left (show GradedLe (C, m + 3) (L', m + 3) from ⟨hCL, le_rfl⟩)
        target_le_left target_le_right (fun d hl hr => (below_target_iff d).mpr ⟨hl, hr⟩) hleft hright (p ∘ E) hp₀
      let F := GradeCutBoundary.belowEquiv D (m + 3) (A, m + 3) le_rfl
      obtain ⟨r, hr, hread⟩ := exists_top_section sem hp (m + 1) hA
        ((GradeCutBoundary.respects_iff D (m + 3) sem (A, m + 3) le_rfl _).mp ((b.whole_respects cov).toBelow (A, m + 3)))
      refine ⟨r, hr, fun _ => by simp only [hγb, min_bot_right], fun e => ?_⟩
      obtain ⟨d, rfl⟩ := E.surjective e
      let dA : (cut D m).below (A, m + 3) := ⟨d.1, d.2.1.trans (D.isPlan.subset_of_mem hC), d.2.2⟩
      exact (congrArg r (Subtype.ext (hEval d) : CellScheme.below.mono _ (E d) = boundaryTarget sem (m + 1) hA (F dA))).trans
        ((hread (F dA)).trans (by
          change b.whole cov (F.symm (F dA)).1 = p (E d); rw [Equiv.symm_apply_apply]
          exact (b.whole_left cov (CellScheme.below.mono (show GradedLe (C, m + 3) (L', m + 3) from ⟨hCL, le_rfl⟩) d)).trans
            ((b.value_left _).symm.trans (hbread d))))
    by_cases hact : ∃ d : (next sem m hA).below (C, m + 3), (next sem m hA).grade d.1 = m + 3 ∧ γ < p d
    · obtain ⟨d₀, hd₀⟩ := hcomplete C hC hCA hCc
      let c₀ := GradeCutBoundary.fromCell D (m + 3) d₀ (le_of_eq (congrArg Prod.snd hd₀))
      have hc₀ : (cut D m).cell c₀ = (C, m + 3) := by change D.cell (occ D m c₀) = _; rw [GradeCutBoundary.to_from, hd₀]
      obtain ⟨c, hci, hmax⟩ := AmbientGradeCharts.exists_maximizer hp₀ ⟨⟨c₀, by rw [hc₀]; exact GradedLe.refl _⟩, hc₀⟩
      have hpc : γ < (p ∘ E) c := by
        obtain ⟨d, hd, hpd⟩ := hact; obtain ⟨e, rfl⟩ := E.surjective d
        exact hpd.trans_le (hmax e (by change ((next sem m hA).cell (E e).1).2 = m + 3 at hd; rwa [hEcell] at hd))
      have hc : (cut D m).grade c.1 = m + 3 := congrArg Prod.snd hci
      have hag₀ (e : (cut D m).below (C, m + 3)) : min ((p ∘ E) e) γ = min (q (oldTarget hA e.1)) γ :=
        (hag (E e)).symm.trans (congrArg (fun x => min (q x) γ) (Subtype.ext (hEval e)))
      let P := state sem hp m (Nat.le_of_succ_le hA); let F := stepData hA hp P
      obtain ⟨c₁, τ, _, hτ, htb, _, htr⟩ := F.exists_active_source
        (stepCtrl hA (encode sem m ((RespectsSemantics.bot sem).toBelow (A, m + 3)) fun _ => bot_ne_top))
        hqr (oldTarget hA c.1) ((congrArg Prod.snd (boundary_cell sem (m + 3) hA _)).trans hc) hγ
        ((AmbientGradeCharts.cap_reaches_iff (hag₀ c)).mp hpc.le)
      let a := stepMember hA hp c₁
      have ha : stepCtrl hA a = c₁ := (stepCtrlEquiv hA hp).apply_symm_apply c₁
      obtain ⟨u, hu, hread, hcap⟩ := RetunedCutDecoding.exists_owner_capped_of_completion c.1 hc (GradeCutBoundary.grade_bound D (m + 3))
        (occ D m) (oldTarget hA) a.property.2 a.property.1 (F.profile_respects (stepCtrl hA a))
        (fun d => stepSource_short a d.1) (fun d => stepSource_boundary a (occ D m d)) hτ htb (hp₀.mono c.2) hqr hγ hγb
        (fun x => by change τ (F.profile (stepCtrl hA a) x.1) = _; rw [ha]; exact htr x)
        (fun e => hag₀ ⟨e.1, e.2.trans c.2⟩) hpc cov (c.2.trans ⟨hCL, le_rfl⟩) target_le_left target_le_right
        (fun d hl hr => (below_target_iff d).mpr ⟨hl, hr⟩) (by simpa only [hci] using hleft) hright le_rfl le_rfl
        (fun v hv hvt B hB hvag => step_cut_prefix a hv hvt hB hvag)
      obtain ⟨r, hr, hrlit, hrM, _⟩ := SingleFaceTailRestoration.exists_restore (outRows sem m hA hp)
        (D.isPlan.subset_of_mem hC) hlow hpr hu (by simpa only [hc] using (hp₀.orderly c).symm)
        (fun e => by obtain ⟨d, rfl⟩ := E.surjective e; exact (congrArg u (Subtype.ext (hEval d))).trans (hread ⟨d.1, by rw [hci]; exact d.2⟩))
        (fun e he => by obtain ⟨d, rfl⟩ := E.surjective e; exact hmax d (by change ((next sem m hA).cell (E d).1).2 = m + 3 at he; rwa [hEcell] at he))
      exact ⟨r, hr, fun d => (GradeTailRestoration.cap_below (hrM d) hpc.le).trans (hcap d), hrlit⟩
    · exact SingleFaceTailRestoration.exists_inactive (outRows sem m hA hp) (D.isPlan.subset_of_mem hC) hlow hpr hqr hγ hag
        fun d hd => not_lt.mp fun h => hact ⟨d, hd, h⟩
  refine EffectiveGradeLifting.bountiful_of_bounded_same_grade (GradeCutBoundary.grade_bound (next sem m hA) (m + 3)) (by omega)
    fun C B i hC hB hi hCB => ?_
  have hc : (C, i) ∈ Plan.gradedPlan D.plan := by change (C, i) ∈ Plan.gradedPlan (scheme sem (m + 3) hA).plan at hC; rwa [plan_eq] at hC
  have hb' : (B, i) ∈ Plan.gradedPlan D.plan := by change (B, i) ∈ Plan.gradedPlan (scheme sem (m + 3) hA).plan at hB; rwa [plan_eq] at hB
  refine (GradeCutLifting.lift_iff (outRows sem m hA hp) (m + 3) _ hi).mpr ?_
  by_cases hil : i ≤ m + 2
  · exact stepLower_lift _ hil ((GradeCutLifting.lift_iff (rows sem hp m (Nat.le_of_succ_le hA)) (m + 2) _ hil).mp
      (lift_of_bountiful hb (by change (C, i) ∈ Plan.gradedPlan (prev sem m hA).plan; rw [plan_eq]; exact hc)
        (by change (B, i) ∈ Plan.gradedPlan (prev sem m hA).plan; rw [plan_eq]; exact hb') _))
  have hik : i = m + 3 := by omega
  subst i
  by_cases hBA : B = A
  · subst B
    by_cases hCA : C = A
    · subst C; exact lift_refl
    · rcases hcover C (Plan.mem_gradedPlan.mp hc).1 hCA with hl | hr
      · exact fullSide hL hR hLA hRA hLc hRc hO hcover (Plan.mem_gradedPlan.mp hc).1 hCA (Plan.mem_gradedPlan.mp hc).2.2 hl
      · exact fullSide hR hL hRA hLA hRc hLc (Finset.inter_comm L R ▸ hO) (fun C hC hCA => (hcover C hC hCA).symm)
          (Plan.mem_gradedPlan.mp hc).1 hCA (Plan.mem_gradedPlan.mp hc).2.2 hr
  · exact proper_lift sem hp (m + 1) hA (show GradedLe (C, m + 3) (B, m + 3) from ⟨hCB, le_rfl⟩)
      (fun h => hBA (Finset.Subset.antisymm (D.isPlan.subset_of_mem (Plan.mem_gradedPlan.mp hb').1) h))
      (hold _ _ hc hb' hBA ⟨hCB, le_rfl⟩)

end BountifulStep

def Ready (hp : ∀ d : Cell D, D.scope d ≠ A) (n : ℕ) (hm : n + 3 ≤ A.card) : Prop :=
  sem.IsConsistent ∧ (GradeCutBoundary.rows (carrier sem (n + 1) hm) (n + 3) (rows sem hp (n + 1) hm)).IsBountiful

theorem bountiful_all (hp : ∀ d : Cell D, D.scope d ≠ A) (hold : CanonicalCoatomBountiful.OldLifts sem) {L R : Finset ι}
    (hL : L ∈ D.plan) (hR : R ∈ D.plan) (hLA : L ≠ A) (hRA : R ≠ A) (hO : L ∩ R ∈ D.plan)
    (hcover : ∀ C ∈ D.plan, C ≠ A → C ⊆ L ∨ C ⊆ R)
    (m : ℕ) (hA : m + 2 ≤ A.card) (hLc : m + 2 ≤ L.card) (hRc : m + 2 ≤ R.card)
    (hcomplete : ∀ C ∈ D.plan, C ≠ A → ∀ i, 0 < i → i ≤ C.card → i ≤ m + 2 → ∃ d : Cell D, D.cell d = (C, i)) :
    (GradeCutBoundary.rows (carrier sem m hA) (m + 2) (rows sem hp m hA)).IsBountiful := by
  induction m with
  | zero =>
    refine EffectiveGradeLifting.bountiful_of_bounded_same_grade (GradeCutBoundary.grade_bound (carrier sem 0 hA) 2) (by decide) fun C B i hC hB hi hCB => ?_
    exact (GradeCutLifting.lift_iff (rows sem hp 0 hA) 2 _ hi).mpr
      (CanonicalPairLocalSections.lower_lift sem hA hp hold hL hR hLA hRA hLc hRc hO hcover hcomplete hC hB ⟨hCB, le_rfl⟩ hi)
  | succ m ih =>
    exact step_bountiful (ih (Nat.le_of_succ_le hA) (Nat.le_of_succ_le hLc) (Nat.le_of_succ_le hRc)
      fun C hC hCA i hi hic him => hcomplete C hC hCA i hi hic (by omega))
      hold hL hR hLA hRA hLc hRc hO hcover fun C hC hCA hic => hcomplete C hC hCA (m + 3) (by omega) hic le_rfl

theorem ready (hp : ∀ d : Cell D, D.scope d ≠ A) (hs : sem.IsConsistent) (hold : CanonicalCoatomBountiful.OldLifts sem) {L R : Finset ι}
    (hL : L ∈ D.plan) (hR : R ∈ D.plan) (hLA : L ≠ A) (hRA : R ≠ A) (hO : L ∩ R ∈ D.plan)
    (hcover : ∀ C ∈ D.plan, C ≠ A → C ⊆ L ∨ C ⊆ R)
    (n : ℕ) (hA : n + 3 ≤ A.card) (hLc : n + 3 ≤ L.card) (hRc : n + 3 ≤ R.card)
    (hcomplete : ∀ C ∈ D.plan, C ≠ A → ∀ i, 0 < i → i ≤ C.card → i ≤ n + 3 → ∃ d : Cell D, D.cell d = (C, i)) :
    Ready sem hp n hA :=
  ⟨hs, bountiful_all sem hp hold hL hR hLA hRA hO hcover (n + 1) hA hLc hRc hcomplete⟩

theorem lift (hp : ∀ d : Cell D, D.scope d ≠ A) (hs : sem.IsConsistent) (hold : CanonicalCoatomBountiful.OldLifts sem) {L R : Finset ι}
    (hL : L ∈ D.plan) (hR : R ∈ D.plan) (hLA : L ≠ A) (hRA : R ≠ A) (hO : L ∩ R ∈ D.plan)
    (hcover : ∀ C ∈ D.plan, C ≠ A → C ⊆ L ∨ C ⊆ R)
    (n : ℕ) (hA : n + 3 ≤ A.card) (hLc : n + 3 ≤ L.card) (hRc : n + 3 ≤ R.card)
    (hcomplete : ∀ C ∈ D.plan, C ≠ A → ∀ i, 0 < i → i ≤ C.card → i ≤ n + 3 → ∃ d : Cell D, D.cell d = (C, i))
    {I J : Finset ι × ℕ} (hI : I ∈ Plan.gradedPlan D.plan) (hJ : J ∈ Plan.gradedPlan D.plan) (h : GradedLe I J) (hJk : J.2 ≤ n + 3) :
    CappedLift (rows sem hp (n + 1) hA) h :=
  (GradeCutLifting.lift_iff (rows sem hp (n + 1) hA) (n + 3) h hJk).mp
    (lift_of_bountiful (ready sem hp hs hold hL hR hLA hRA hO hcover n hA hLc hRc hcomplete).2
      (by change I ∈ Plan.gradedPlan (carrier sem (n + 1) hA).plan; rw [plan_eq]; exact hI)
      (by change J ∈ Plan.gradedPlan (carrier sem (n + 1) hA).plan; rw [plan_eq]; exact hJ) h)

end
end VaughtConjecture.Knight.CanonicalRecursiveTower
