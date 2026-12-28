/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Coface
public import VaughtConjecture.Knight.CountedRecoding
public import VaughtConjecture.Knight.CapObservation
public import VaughtConjecture.Knight.CappedLifting

/-! # Capped repair with stage-valued output

The donor's own bountifulness restores the visible face literally. Strict
truncation restores the stage bound and preserves each observation below it.
The raw repair and its historical names remain available.
-/

@[expose] public section

namespace VaughtConjecture.Knight.FiniteCoverReceiving
open TypeTower StageType KnightRealization Value ExtOrd AmalgamationPlan CellScheme.restrictFace
variable {α : LimitStage}

/-- Every cell of a scheme on `m` points has grade at most `m`. -/
theorem grade_le_points {m} (D : SemScheme m) (d) : D.scheme.grade d ≤ m :=
  (CellScheme.grade_le_card_scope _ d).trans
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

/-- Every cell lies below the full index `(univ, m)`. -/
theorem gradedLe_full {m} (D : SemScheme m) (d : Cell D.scheme) :
    GradedLe (D.scheme.cell d) (Finset.univ, m) :=
  ⟨Finset.subset_univ _, grade_le_points D d⟩

/-- Strict truncation below the stage does not change caps below the stage. -/
theorem min_truncExt_of_lt {γ} (hγ : γ < ofOrd α.1) (x) :
    min (truncExt α.1 x) γ = min x γ :=
  min_truncExt_of_le hγ.le x

/-- Adding a finite offset stays below a nonzero limit stage. -/
theorem add_nat_lt_limitStage {ν} (hν : ν < α.1) (m : ℕ) : ν + m < α.1 := by
  induction m with
  | zero => simp_all
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact α.2.succ_lt ih

/-- `ofOrd (ν + m)` is self-visible at `m`. -/
theorem selfVis_ofOrd_add_nat (ν m) : SelfVis m (ofOrd (ν + m)) := by
  rw [selfVis_ofOrd_iff]
  have h : ν + m = limitPart ν + (finitePart ν + m : ) := by
    conv_lhs => rw [← limitPart_add_finitePart ν]
    simp [add_assoc]
  grind [finitePart_limitPart_add_nat]

/-- **Bountifulness along an arbitrary visible face**: a lawful labelling `Q` of `D` and a stage
type `q'` on the face `g` agreeing with `Q` below a cap `γ` self-visible at `D`'s point count are
joined by a lawful labelling of `D` restricting to `q'` literally and agreeing with `Q` below
`γ`.  For a proper face this is `D.bountiful` on the pair `(g[univ], k) ≺ (univ, m)`; for the
full face the transported `q'` itself serves. -/
theorem exists_respects_extends_capped_emb {k m : ℕ} (hk : 0 < k) (D : SemScheme m)
    (g : Fin k ↪ Fin m) (hv) (q' : S α.1 k)
    (hs : D.restrictFace g hv = q'.scheme) {Q}
    (hQ : RespectsSemantics D.rows Q) {γ : ExtOrd} (hγ : SelfVis m γ)
    (hcap : ∀ i, min (Q (toCell D.scheme g hv i)) γ = min (q'.label (SemScheme.castCell hs i)) γ) :
    ∃ l : Cell D.scheme → ExtOrd, RespectsSemantics D.rows l ∧
      (∀ d, min (l d) γ = min (Q d) γ) ∧
      ∀ i, l (toCell D.scheme g hv i) = q'.label (SemScheme.castCell hs i) := by
  obtain ⟨Ps, pl, pb, pr⟩ := q'
  dsimp only at hs hcap ⊢
  subst hs
  set CI := (Finset.univ.image g, k) with hCIdef
  set BJ : Finset (Fin m) × ℕ := (Finset.univ, m) with hBJdef
  have hcardg : (Finset.univ.image g).card = k := by
    grind [Finset.card_image_of_injective, Fintype.card_fin]
  have hkm : k ≤ m := by
    rw [← hcardg]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hCI : CI ∈ Plan.gradedPlan D.scheme.plan :=
    Plan.mem_gradedPlan.mpr ⟨hv, hk, by grind⟩
  have hBJ : BJ ∈ Plan.gradedPlan D.scheme.plan :=
    Plan.mem_gradedPlan.mpr ⟨D.scheme.isPlan.domain_mem, hk.trans_le hkm, by
      simp_all⟩
  have hle : GradedLe CI BJ := ⟨Finset.subset_univ _, hkm⟩
  have hpush : pushGraded g (Finset.univ, k) = CI := rfl
  let pC :=
    (fun d => pl d.1) ∘ (belowEquiv D.scheme g hv hpush).symm
  have hpC :=
    (pr.toBelow (Finset.univ, k)).of_restrictFace hpush
  have hall := gradedLe_full D
  have hcapC : ∀ d : D.scheme.below CI,
      min (Q (CellScheme.below.mono hle d).1) γ = min (pC d) γ := by
    intro d
    have h := hcap ((belowEquiv D.scheme g hv hpush).symm d).1
    rw [toCell_belowEquiv_symm_val] at h
    assumption
  have hc : ∀ c ,
      GradedLe _ CI := fun c =>
    (gradedLe_cell_pushGraded_iff D.scheme g hv c).mp (gradedLe_full (D.restrictFace g hv) c)
  have hface : ∀ c ,
      pC ⟨toCell D.scheme g hv c, hc c⟩ = pl c := by
    intro c
    change pl _ = pl c
    rw [belowEquiv_symm_mk]
  obtain ⟨q'', hq'', hq''γ, hq''p⟩ :=
    CoatomBoundaryExtension.lift_of_bountiful D.bountiful hCI hBJ hle
      pC _ γ hpC (hQ.toBelow BJ) hγ hcapC
  refine ⟨fun d => q'' _, hq''.toRespects hall, by grind,
    fun c => ?_⟩
  calc q'' _
      = q'' (CellScheme.below.mono hle _) := rfl
    _ = pC _ := hq''p _
    _ = pl c := hface c

/-- Stage-valued capped repair on any visible face, including the empty and full face. -/
theorem exists_stage_extends_capped_emb {k m} (D)
    (g : Fin k ↪ Fin m) (hv p)
    (hs : D.restrictFace g hv = p.scheme) {v}
    (hlaw : RespectsSemantics D.rows v) {γ} (hγ : SelfVis m γ)
    (hγα : γ < ofOrd α.1)
    (hcap : ∀ i, min (v (toCell D.scheme g hv i)) γ =
      min (p.label (SemScheme.castCell hs i)) γ) :
    ∃ Q : S α.1 m, ∃ he : Q.scheme = D, typeMap g Q = some p ∧
      ∀ d, min (Q.label d) γ = min (v (SemScheme.castCell he d)) γ := by
  obtain ⟨l, hl, hlγ, hlp⟩ := (show ∃ l , RespectsSemantics D.rows l ∧
      (∀ d, min (l d) γ = min (v d) γ) ∧
      ∀ i, l (toCell D.scheme g hv i) = p.label (SemScheme.castCell hs i) by
    by_cases 0 < k
    · grind [exists_respects_extends_capped_emb]
    have hk0 : k = 0 := by omega
    subst k
    exact ⟨v, hlaw, by simp,
      fun i => ((CellScheme.isEmpty_cell_fin0 _).false i).elim⟩)
  let Q := ofRespects α.2 D l hl
  refine ⟨Q, rfl, ?_, fun d => (min_truncExt_of_lt hγα _).trans (hlγ d)⟩
  rw [typeMap_eq_some g Q hv, Option.some.injEq]
  have he i : (Q.restrictFace g hv).label i = p.label (SemScheme.castCell hs i) := by
    change truncExt α.1 (l (toCell D.scheme g hv i)) = _
    rw [hlp i]
    exact truncExt_id_of_bound (p.label_bound _)
  obtain ⟨ps, pl, pb, pr⟩ := p
  cases hs
  exact StageType.ext rfl (heq_of_eq (funext he))

end VaughtConjecture.Knight.FiniteCoverReceiving
