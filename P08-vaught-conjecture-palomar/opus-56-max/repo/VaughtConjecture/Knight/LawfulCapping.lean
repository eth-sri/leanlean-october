/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Coface
public import VaughtConjecture.Knight.WitnessSplice
public import VaughtConjecture.Knight.PositiveNormalization

/-! # Lawful capping and finite protected cutoffs

Choose permitted caps below a limit stage, preserving finite protected values.
Arbitrary observation cutoffs need not themselves preserve lawfulness.
The historical capping names are retained in their original namespace.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.FiniteCutCapping
open Value ExtOrd

/-- Capping a respecting labelling of a whole finite scheme uses the existing lower-set
cap theorem. No new transformation witness is needed. -/
theorem respects_cap {n} {D : SemScheme (n + 1)}
    {q} (hq : RespectsSemantics D.rows q) {γ}
    (hγ : extVisibilityReplace γ (n + 1) (n + 1) = γ) :
    RespectsSemantics D.rows fun d => min (q d) γ :=
  ((hq.toBelow _).cap hγ).toRespects
    (StageType.gradedLe_univ_succ D.scheme)

/-- A finite family strictly below a nonzero limit has a nonbottom self-visible upper
bound still below that limit. In particular, the cap obstruction needs no extra bound
hypothesis when every old label is below a limit cut. -/
theorem exists_cap_below_limit {I : Type*} [Finite I] (p : I → ExtOrd)
    {β} (hβ : Order.IsSuccLimit β) (hp : ∀ d, p d < ofOrd β) (K) :
    ∃ γ : ExtOrd, extVisibilityReplace γ K K = γ ∧ γ ≠ ⊥ ∧
      (∀ d, p d ≤ γ) ∧ γ < ofOrd β := by
  classical
  let _ := Fintype.ofFinite I
  let m := max (ofOrd 0) (Finset.univ.sup p)
  have hm : m < ofOrd β := max_lt (ofOrd_lt_ofOrd.mpr hβ.pos)
    (by simp_all)
  have hm0 : ofOrd 0 ≤ m := by grind
  have hpm d : p d ≤ m := (Finset.le_sup (Finset.mem_univ d)).trans (by grind)
  rcases m.cases with hb | ht | ⟨μ, hμ⟩
  · simp_all
  · simp_all
  rw [hμ] at hm hpm
  exact ⟨ofOrd _, by
    rw [extVisibilityReplace_ofOrd, ofOrd_inj, visibilityReplace_self_iff]
    unfold visibilityReplace
    split_ifs with h
    · exact (finitePart_limitPart_add_nat μ K).symm ▸ le_rfl
    omega, ofOrd_ne_bot _, fun d => (hpm d).trans (le_extVisibilityReplace_self _ K), by simp_all [visReplace_lt_of_lt_limit]⟩

/-- A permitted ordinal cutoff strictly above a finite family and a requested floor.
The family may be empty; bottom labels are allowed. -/
theorem exists_ordinal_cap_below_limit {I : Type*} [Finite I] (p : I → ExtOrd)
    {α} (hα : Order.IsSuccLimit α) (hp : ∀ i, p i < ofOrd α)
    {δ} (hδ : δ < α) (K) :
    ∃ b : Ordinal.{0}, b < α ∧ δ < b ∧ SelfVis K (ofOrd b) ∧
      ∀ i, p i < ofOrd b := by
  classical
  let _ := Fintype.ofFinite I
  let a := max δ (Finset.univ.sup fun i => ordOf (p i))
  have ha : a < α := by
    apply max_lt hδ
    apply (Finset.sup_lt_iff hα.pos).mpr
    intro i _
    rcases ExtOrd.cases (p i) with hb | ht | ⟨μ, hμ⟩
    · have hbot : ordOf ⊥ = 0 := by
        grind [ordOf, ofOrd_ne_bot]
      simpa [hb, hbot] using hα.pos
    · grind [not_lt_of_ge, le_top]
    simpa only [hμ, ordOf_ofOrd] using ofOrd_lt_ofOrd.mp (by grind)
  have hab : a < a + (K + 1 : ) := by
    simp
  have hb : a + (K + 1 : ) < α := by
    have h : ∀ m : ℕ, a + m < α := by
      intro m
      induction m with
      | zero => simp_all
      | succ m ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact hα.succ_lt ih
    grind
  refine ⟨a + (K + 1 : ), hb, by grind, ?_, ?_⟩
  · rw [selfVis_ofOrd_iff]
    have he : a + (K + 1 : ℕ) =
        limitPart a + (finitePart a + (K + 1) : ℕ) := by
      conv_lhs => rw [← limitPart_add_finitePart a]
      simp [add_assoc]
    grind [finitePart_limitPart_add_nat]
  intro i
  rcases ExtOrd.cases (p i) with hb | ht | ⟨μ, hμ⟩
  · simp_all
  · grind [not_lt_of_ge, le_top]
  · rw [hμ, ofOrd_lt_ofOrd]
    have hi := Finset.le_sup (f := fun i => ordOf (p i)) (Finset.mem_univ i)
    grind [ordOf_ofOrd]

end VaughtConjecture.Knight.FiniteCutCapping

namespace VaughtConjecture.Knight.StageType
open Value ExtOrd TypeTower

/-- A lawful cutoff above every proper label of a stage type and a requested floor. -/
theorem exists_lawful_cutoff {α : LimitStage} {n} (p : S α.1 n)
    {δ} (hδ : δ < α.1) (K) :
    ∃ b : Ordinal.{0}, b < α.1 ∧ δ < b ∧ SelfVis K (ofOrd b) ∧
      ∀ d, p.label d ≠ ⊤ → p.label d < ofOrd b := by
  obtain ⟨b, hb, hδb, hvis, hp⟩ := FiniteCutCapping.exists_ordinal_cap_below_limit
    (fun d : {d // p.label d ≠ ⊤} => p.label d.1)
    α.2 (fun d => (p.label_bound d.1).resolve_right d.2) hδ K
  exact ⟨b, hb, hδb, hvis, by simp_all⟩

end VaughtConjecture.Knight.StageType
