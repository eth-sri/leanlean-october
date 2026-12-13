/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SourcePrefixRows
public import VaughtConjecture.Knight.AmbientGradeCharts

@[expose] public section

namespace VaughtConjecture.Knight.SourcePrefixLayer
open Transform Value ExtOrd SourcePrefixRows
noncomputable section

variable {ι X : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A} {k : ℕ}

abbrev Controller (D : CellScheme A) (k : ℕ) := {c : Cell D // D.cell c = (A, k)}

theorem separated_of_max_grade (hmax : ∀ d : Cell D, D.grade d ≤ k)
    (c : Cell D) (hc : D.cell c ≠ (A, k)) : ¬ GradedLe (A, k) (D.cell c) := fun h =>
  hc (Prod.ext (Finset.Subset.antisymm (D.isPlan.subset_of_mem (D.scope_mem_plan c)) h.1)
    (le_antisymm (hmax c) h.2))

theorem respects_below_of_lower (sem : Semantics D) (J : Finset ι × ℕ) (p : Cell D → ExtOrd)
    (hl : ∀ c : D.below J, RespectsSemanticsBelow sem (D.cell c.1) (fun d => p d.1)) :
    RespectsSemanticsBelow sem J (fun d => p d.1) where
  orderly d := (hl d).orderly ⟨d.1, GradedLe.refl _⟩
  locality c := (hl c).locality ⟨c.1, GradedLe.refl _⟩
  availability c t hs hg := by
    obtain ⟨w, hw, hle⟩ := (hl t).availability ⟨c.1, hs, hg.le⟩ ⟨t.1, GradedLe.refl _⟩ hs hg
    exact ⟨⟨w.1, w.2.trans t.2⟩, hw, hle⟩

structure Data (D : CellScheme A) (k : ℕ) (X : Type*) where
  base : Semantics D
  separated : ∀ c : Cell D, D.cell c ≠ (A, k) → ¬ GradedLe (A, k) (D.cell c)
  grid : Finset ExtOrd
  bot_mem : ⊥ ∈ grid
  ceiling : ExtOrd
  ceiling_mem : ceiling ∈ grid
  grid_bound : ∀ h ∈ grid, h ≤ ceiling
  grid_visible : ∀ h ∈ grid, SelfVis k h
  boundary : Controller D k → X → ExtOrd
  lower : Controller D k → Cell D → ExtOrd
  lower_bound : ∀ q d, D.grade d ≤ k → D.cell d ≠ (A, k) → lower q d ≤ ceiling
  lower_lawful : ∀ q c, D.grade c ≤ k → D.cell c ≠ (A, k) →
    RespectsSemanticsBelow base (D.cell c) (fun d => lower q d.1)
  grid_agreement : ∀ p q h, h ∈ grid → Agree (boundary p) (boundary q) h →
    ∀ d, D.grade d ≤ k → D.cell d ≠ (A, k) → min (lower p d) h = min (lower q d) h

namespace Data
variable (F : Data D k X)

include F in
theorem below_old {c : Cell D} (hc : D.cell c ≠ (A, k)) (d : D.below (D.cell c)) :
    D.cell d.1 ≠ (A, k) := fun hd => F.separated c hc (hd ▸ d.2)

def profile (q : Controller D k) (d : Cell D) : ExtOrd :=
  if hd : D.cell d = (A, k) then cut F.grid (F.boundary q) (F.boundary ⟨d, hd⟩) else F.lower q d

theorem profile_old (q : Controller D k) {d : Cell D} (hd : D.cell d ≠ (A, k)) :
    F.profile q d = F.lower q d := by simp only [profile, hd, ↓reduceDIte]

theorem profile_new (q p : Controller D k) :
    F.profile q p.1 = cut F.grid (F.boundary q) (F.boundary p) := by simp only [profile, p.2, ↓reduceDIte]

theorem profile_diagonal (q : Controller D k) : F.profile q q.1 = F.ceiling :=
  (F.profile_new q q).trans (cut_refl F.ceiling_mem F.grid_bound _)

theorem profile_bound (q : Controller D k) (d : Cell D) (hd : D.grade d ≤ k) :
    F.profile q d ≤ F.ceiling := by
  by_cases he : D.cell d = (A, k)
  · rw [show d = (⟨d, he⟩ : Controller D k).1 from rfl, F.profile_new]; exact cut_le F.grid_bound _ _
  · rw [F.profile_old q he]; exact F.lower_bound q d hd he

theorem profile_visible (q : Controller D k) (d : Cell D) (hd : D.grade d ≤ k) :
    SelfVis (D.grade d) (F.profile q d) := by
  by_cases he : D.cell d = (A, k)
  · rw [show D.grade d = k from congrArg Prod.snd he,
      show d = (⟨d, he⟩ : Controller D k).1 from rfl, F.profile_new]
    exact F.grid_visible _ (cut_mem F.bot_mem _ _)
  · rw [F.profile_old q he]; exact ((F.lower_lawful q d hd he).orderly ⟨d, GradedLe.refl _⟩).symm

theorem profile_agreement (p q : Controller D k) (d : Cell D) (hd : D.grade d ≤ k) :
    min (F.profile p d) (cut F.grid (F.boundary p) (F.boundary q)) =
      min (F.profile q d) (cut F.grid (F.boundary p) (F.boundary q)) := by
  by_cases he : D.cell d = (A, k)
  · rw [show d = (⟨d, he⟩ : Controller D k).1 from rfl, F.profile_new, F.profile_new]
    exact cross_agreement F.bot_mem _ _ _
  · rw [F.profile_old p he, F.profile_old q he]
    exact F.grid_agreement p q _ (cut_mem F.bot_mem _ _) (agree_cut F.bot_mem _ _) d hd he

theorem profile_prefix {p q : Controller D k} {h : ExtOrd}
    (hh : h ∈ F.grid) (hpq : Agree (F.boundary p) (F.boundary q) h) :
    Agree (fun d : D.below (A, k) => F.profile p d.1) (fun d : D.below (A, k) => F.profile q d.1) h :=
  Agree.mono (fun d => F.profile_agreement p q d.1 d.2.2) (le_cut hh hpq)

theorem profile_short (hgrid : ∀ h ∈ F.grid, SharpWitnessComposition.Short k h)
    (hlower : ∀ q d, D.cell d ≠ (A, k) → SharpWitnessComposition.Short k (F.lower q d))
    (q : Controller D k) (d : Cell D) : SharpWitnessComposition.Short k (F.profile q d) := by
  by_cases hd : D.cell d = (A, k)
  · rw [show d = (⟨d, hd⟩ : Controller D k).1 from rfl, F.profile_new]
    exact hgrid _ (cut_mem F.bot_mem _ _)
  · rw [F.profile_old q hd]; exact hlower q d hd

def rows : Semantics D where
  E c d := if hc : D.cell c = (A, k) then F.profile ⟨c, hc⟩ d.1 else F.base.E c d
  orderly c d := by
    dsimp only; split_ifs with hc
    · exact (F.profile_visible ⟨c, hc⟩ d.1 (by simpa only [CellScheme.grade, hc] using d.2.2)).symm
    · exact F.base.orderly c d

theorem row_old {c : Cell D} (hc : D.cell c ≠ (A, k)) : F.rows.E c = F.base.E c := by
  funext d; simp only [rows, hc, ↓reduceDIte]

theorem row_new (q : Controller D k) (d : D.below (D.cell q.1)) :
    F.rows.E q.1 d = F.profile q d.1 := by simp only [rows, q.2, ↓reduceDIte]

theorem full_source_short (hgrid : ∀ h ∈ F.grid, SharpWitnessComposition.Short k h)
    (hlower : ∀ q d, D.cell d ≠ (A, k) → SharpWitnessComposition.Short k (F.lower q d))
    (hbase : ∀ c : Cell D, D.scope c = A → D.cell c ≠ (A, k) →
      ∀ d : D.below (D.cell c), SharpWitnessComposition.Short (D.grade c) (F.base.E c d))
    (c : Cell D) (hs : D.scope c = A) (d : D.below (D.cell c)) :
    SharpWitnessComposition.Short (D.grade c) (F.rows.E c d) := by
  by_cases hc : D.cell c = (A, k)
  · rw [F.row_new ⟨c, hc⟩ d, show D.grade c = k from congrArg Prod.snd hc]
    exact F.profile_short hgrid hlower ⟨c, hc⟩ d.1
  · rw [F.row_old hc]; exact hbase c hs hc d

theorem old_respects_iff {c : Cell D} (hc : D.cell c ≠ (A, k)) {r : D.below (D.cell c) → ExtOrd} :
    RespectsSemanticsBelow F.rows (D.cell c) r ↔ RespectsSemanticsBelow F.base (D.cell c) r := by
  constructor <;> intro hr <;> refine ⟨hr.orderly, fun d => ?_, hr.availability⟩
  · simpa only [F.row_old (F.below_old hc d)] using hr.locality d
  · rw [F.row_old (F.below_old hc d)]; exact hr.locality d

theorem new_locality (q p : Controller D k) :
    TransformsTo (fun d : D.below (D.cell p.1) => D.grade d.1)
      (F.rows.E p.1) (fun d => min (F.profile q d.1) (F.profile q p.1)) := by
  have hb (d : D.below (D.cell p.1)) : D.grade d.1 ≤ k := by
    simpa only [CellScheme.grade, p.2] using d.2.2
  have ht := (TransformsTo.refl (grade := fun d : D.below (D.cell p.1) => D.grade d.1)
    (F.rows.E p.1)).cap hb (F.grid_visible _ (cut_mem F.bot_mem (F.boundary q) (F.boundary p)))
  have he : (fun d : D.below (D.cell p.1) =>
      min (F.rows.E p.1 d) (cut F.grid (F.boundary q) (F.boundary p))) =
      (fun d => min (F.profile q d.1) (F.profile q p.1)) := funext fun d => by
    rw [F.row_new, F.profile_new]; exact (F.profile_agreement q p d.1 (hb d)).symm
  rwa [he] at ht

theorem profile_respects (q : Controller D k) :
    RespectsSemanticsBelow F.rows (A, k) (fun d => F.profile q d.1) where
  orderly d := (F.profile_visible q d.1 d.2.2).symm
  locality c := by
    by_cases hc : D.cell c.1 = (A, k)
    · exact F.new_locality q ⟨c.1, hc⟩
    · have ht := (F.lower_lawful q c.1 c.2.2 hc).locality ⟨c.1, GradedLe.refl _⟩
      simpa only [F.row_old hc, F.profile_old q hc,
        F.profile_old q (F.below_old hc _), CellScheme.below.incl] using ht
  availability c t hs hg := by
    by_cases ht : D.cell t.1 = (A, k)
    · refine ⟨⟨q.1, by rw [q.2]; exact GradedLe.refl _⟩, q.2.trans ht.symm, ?_⟩
      rw [F.profile_diagonal]; exact F.profile_bound q c.1 c.2.2
    · obtain ⟨w, hw, hle⟩ := (F.lower_lawful q t.1 t.2.2 ht).availability
        ⟨c.1, hs, hg.le⟩ ⟨t.1, GradedLe.refl _⟩ hs hg
      refine ⟨⟨w.1, w.2.trans t.2⟩, hw, ?_⟩
      simpa only [F.profile_old q (F.below_old ht ⟨c.1, hs, hg.le⟩),
        F.profile_old q (F.below_old ht w)] using hle

theorem profile_respects_all (hmax : ∀ d : Cell D, D.grade d ≤ k) (q : Controller D k) :
    RespectsSemantics F.rows (F.profile q) :=
  (F.profile_respects q).toRespects (fun d => ⟨D.isPlan.subset_of_mem (D.scope_mem_plan d), hmax d⟩)

theorem decoded_respects (q : Controller D k) {K : ℕ} (hkK : k ≤ K)
    {ν : ExtOrd → ExtOrd} (hν : Witness (gTop K) ν)
    (hproper : ∀ c : D.below (A, k), D.scope c.1 ≠ A →
      RespectsSemanticsBelow F.base (D.cell c.1) (fun d => ν (F.lower q d.1)))
    (hshort : ∀ c : D.below (A, k), D.scope c.1 = A → ∀ d : D.below (D.cell c.1),
      SharpWitnessComposition.Short (D.grade c.1) (F.rows.E c.1 d)) :
    RespectsSemanticsBelow F.rows (A, k) (fun d => ν (F.profile q d.1)) where
  orderly d := by
    have h := hν.clause5 (F.profile q d.1) (D.grade d.1)
      (by rw [gTop_of_le (show D.grade d.1 ≤ K from d.2.2.trans hkK)]; exact le_top)
      (D.grade d.1) le_rfl
    rwa [F.profile_visible q d.1 d.2.2] at h
  locality c := by
    by_cases hc : D.scope c.1 = A
    · exact SharpWitnessComposition.map_capped_locality
        (grade := fun d : D.below (D.cell c.1) => D.grade d.1)
        (c := (⟨c.1, GradedLe.refl _⟩ : D.below (D.cell c.1)))
        (p := fun d : D.below (D.cell c.1) => F.profile q d.1) (fun d => d.2.2)
        (c.2.2.trans hkK) (hshort c hc) (F.profile_visible q c.1 c.2.2)
        ((F.profile_respects q).locality c) hν
    · have hc' : D.cell c.1 ≠ (A, k) := fun he => hc (congrArg Prod.fst he)
      have ht := (hproper c hc).locality ⟨c.1, GradedLe.refl _⟩
      simpa only [F.row_old hc', F.profile_old q hc',
        F.profile_old q (F.below_old hc' _), CellScheme.below.incl] using ht
  availability c t hs hg := by
    obtain ⟨w, hw, hle⟩ := (F.profile_respects q).availability c t hs hg
    exact ⟨w, hw, hν.mono hle⟩

theorem decoded_respects_all (hmax : ∀ d : Cell D, D.grade d ≤ k) (q : Controller D k)
    {K : ℕ} (hkK : k ≤ K) {ν : ExtOrd → ExtOrd} (hν : Witness (gTop K) ν)
    (hproper : ∀ c : Cell D, D.scope c ≠ A →
      RespectsSemanticsBelow F.base (D.cell c) (fun d => ν (F.lower q d.1)))
    (hshort : ∀ c : Cell D, D.scope c = A → ∀ d : D.below (D.cell c),
      SharpWitnessComposition.Short (D.grade c) (F.rows.E c d)) :
    RespectsSemantics F.rows (fun d => ν (F.profile q d)) :=
  (F.decoded_respects q hkK hν (fun c hc => hproper c.1 hc) (fun c hc => hshort c.1 hc)).toRespects
    (fun d => ⟨D.isPlan.subset_of_mem (D.scope_mem_plan d), hmax d⟩)

theorem consistent (hbase : ∀ c : Cell D, D.cell c ≠ (A, k) →
    RespectsSemanticsBelow F.base (D.cell c) (F.base.E c)) : F.rows.IsConsistent := by
  intro c
  by_cases hc : D.cell c = (A, k)
  · have hr : RespectsSemanticsBelow F.rows (D.cell c) (fun d => F.profile ⟨c, hc⟩ d.1) := by
      have hp := F.profile_respects ⟨c, hc⟩
      have hcast : ∀ {J : Finset ι × ℕ} (hJ : J = D.cell c),
          RespectsSemanticsBelow F.rows J (fun d => F.profile ⟨c, hc⟩ d.1) →
          RespectsSemanticsBelow F.rows (D.cell c) (fun d => F.profile ⟨c, hc⟩ d.1) := by
        rintro _ rfl h; exact h
      exact hcast hc.symm hp
    exact (funext (F.row_new ⟨c, hc⟩)).symm ▸ hr
  · rw [F.row_old hc]; exact (F.old_respects_iff hc).mpr (hbase c hc)

def occurrence (a : Controller D k) : D.below (A, k) :=
  ⟨a.1, by rw [a.2]; exact GradedLe.refl _⟩

theorem exists_active_source (seed : Controller D k)
    {q : D.below (A, k) → ExtOrd} (hq : RespectsSemanticsBelow F.rows (A, k) q)
    (d : D.below (A, k)) (hd : D.grade d.1 = k) {γ : ExtOrd} (hγ : SelfVis k γ) (hactive : γ ≤ q d) :
    ∃ (a : Controller D k) (τ : ExtOrd → ExtOrd),
      γ ≤ q (occurrence a) ∧ Witness (gTop k) τ ∧ (∀ x, τ x ≤ γ) ∧ τ F.ceiling = γ ∧
      ∀ x : D.below (A, k), τ (F.profile a x.1) = min (q x) γ := by
  obtain ⟨C⟩ := AmbientGradeCharts.exists_chart hq ⟨occurrence seed, seed.2⟩
  have hc : γ ≤ q C.owner := hactive.trans (C.dominates d hd)
  let a : Controller D k := ⟨C.owner.1, C.index⟩
  let τ : ExtOrd → ExtOrd := fun x => min (C.shift x) γ
  have hread (x : D.below (A, k)) : τ (F.profile a x.1) = min (q x) γ :=
    (congrArg (fun z => min (C.shift z) γ) (F.row_new a (C.occurrence x x.2.2)).symm).trans
      (C.read_under_cap hc x x.2.2)
  exact ⟨a, τ, hc, FreeDiagonal.clip_witness C.witness hγ, fun _ => min_le_right _ _,
    (F.profile_diagonal a ▸ hread C.owner).trans (min_eq_right hc), hread⟩

theorem exists_first_cut {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop k) τ)
    {γ : ExtOrd} (hb : γ ≠ ⊥) (hbound : ∀ x, τ x ≤ γ) (hC : τ F.ceiling = γ) :
    ∃ h : ExtOrd, h ∈ F.grid ∧ SelfVis k h ∧ ⊥ < h ∧ h ≤ F.ceiling ∧
      τ h = γ ∧ ∀ z ∈ F.grid, z < h → τ z < γ := by
  classical
  let S := F.grid.filter (fun h => γ ≤ τ h)
  have hne : S.Nonempty := ⟨F.ceiling, Finset.mem_filter.mpr ⟨F.ceiling_mem, hC.ge⟩⟩
  let h := S.min' hne
  have hm : h ∈ S := Finset.min'_mem S hne
  have hG : h ∈ F.grid := (Finset.mem_filter.mp hm).1
  have he : τ h = γ := le_antisymm (hbound h) (Finset.mem_filter.mp hm).2
  refine ⟨h, hG, F.grid_visible h hG, bot_lt_iff_ne_bot.mpr (fun hz => hb (he.symm.trans (hz ▸ hτ.bot))),
    F.grid_bound h hG, he, fun z hz hzh => not_le.mp fun hle =>
      (not_le_of_gt hzh) (Finset.min'_le S z (Finset.mem_filter.mpr ⟨hz, hle⟩))⟩

end Data
end
end VaughtConjecture.Knight.SourcePrefixLayer
