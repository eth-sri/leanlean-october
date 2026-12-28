/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.TypeTower.RealizationExtension

/-! # Increasing unions of partial realizations

This is the construction-independent content of the fixed-height union. Positive
evaluations persist by extension. Exact parent consistency also preserves negative
face information: a later positive face would contradict consistency at a common stage.
No covering, saturation, or countability of types is required.
-/

@[expose] public section

namespace VaughtConjecture.TypeTower.Realization

universe u v w
variable {Λ : Type v} [Preorder Λ] {T : TypeTower.{u} Λ} {α : Λ} {M : Type w}

open Classical in
/-- The union chooses any stage at which a tuple is defined. -/
noncomputable def chainUnion (A : ℕ → T.Realization α M) : T.Realization α M where
  eval t := if h : ∃ k, ((A k).eval t).isSome then (A h.choose).eval t else none

variable {A : ℕ → T.Realization α M}

theorem chainUnion_eval_some_exists {n t} {p : T.Ty α n}
    (hp : (chainUnion A).eval t = some p) : ∃ k, (A k).eval t = some p := by
  by_cases ∃ k, ((A k).eval t).isSome
  all_goals grind [chainUnion]

theorem extends_of_le (hchain : ∀ k, (A k).Extends (A (k + 1))) {j k} (hjk : j ≤ k) :
    (A j).Extends (A k) := by
  induction hjk with
  | refl => exact Extends.refl _
  | step _ ih => exact ih.trans (hchain _)

theorem extends_chainUnion (hchain : ∀ k, (A k).Extends (A (k + 1))) (k) :
    (A k).Extends (chainUnion A) := by
  intro n t p hp
  have h : ∃ j, ((A j).eval t).isSome := by grind
  have he : (chainUnion A).eval t = (A h.choose).eval t := dite_eq_left h
  rcases k.le_total h.choose with hk | hk
  · exact he.trans (extends_of_le hchain hk t p hp)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h.choose_spec
  rw [he, hq]
  exact (extends_of_le hchain hk t q hq).symm.trans hp

theorem chainUnion_consistent (hchain : ∀ k, (A k).Extends (A (k + 1)))
    (hcons : ∀ k, (A k).IsExactParentConsistent) :
    (chainUnion A).IsExactParentConsistent := by
  intro m n t p f hp
  obtain ⟨j, hj⟩ := chainUnion_eval_some_exists hp
  cases h : T.pull f p with
  | some q => exact extends_chainUnion hchain j _ q ((hcons j t p f hj).trans h)
  | none =>
    cases he : (chainUnion A).eval _ with
    | none => rfl
    | some q =>
      obtain ⟨i, hi⟩ := chainUnion_eval_some_exists he
      have hc := (hcons _ t p f (extends_of_le hchain (by omega) t p hj)).symm.trans (extends_of_le hchain (le_max_left i j) _ q hi)
      grind

end VaughtConjecture.TypeTower.Realization
