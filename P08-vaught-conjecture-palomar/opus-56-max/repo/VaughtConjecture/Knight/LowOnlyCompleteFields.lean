/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlyRelease

/-! # Complete-field receipts for LOW-only repairs

Local repair changes present coordinates only. Future coordinates are retained literally,
and must still participate in LOW's non-top maximum. The activation barrier below quantifies
over the complete finite field vector, with no grade restriction on its non-top set.
These are receipt lemmas, not the two coface repair fibres themselves.
-/

@[expose] public section

namespace VaughtConjecture.Knight.LowOnly

open Transform Value ExtOrd AmalgamationPlan CappedDonor

noncomputable section

variable {n : ℕ} {P : SemScheme n} {j : ℕ}

open Classical in
/-- Install the constructed present section, preserving all still-future fields. -/
def completeAt (a : Cell P.scheme → ExtOrd)
    (u : P.scheme.below (effC n j) → ExtOrd) (d : Cell P.scheme) : ExtOrd :=
  if hd : GradedLe .. then u ⟨d, hd⟩ else a d

theorem completeAt_present (a u) (d : P.scheme.below (effC n j)) :
    completeAt a u d.1 = u d := by
  unfold completeAt
  rw [dite_eq_left]
  rfl

theorem completeAt_future (a)
    (u : P.scheme.below (effC n j) → ExtOrd) (d)
    (hd : j < P.scheme.grade d) : completeAt a u d = a d := by
  unfold completeAt
  rw [dite_eq_right fun h => (not_le.mpr hd) (h.2.trans (min_le_left ..))]

theorem completeAt_respects (a)
    {u}
    (hu : RespectsSemanticsBelow P.rows (effC n j) u) :
    RespectsSemanticsBelow P.rows (effC n j) fun d => completeAt a u d.1 := by
  have h :=
    funext (completeAt_present a u)
  grind

/-- Every field, not just present fields, retains its original comparison-cap reading. -/
theorem completeAt_cap (a)
    {u : P.scheme.below (effC n j) → ExtOrd} {γ}
    (hcap : ∀ d, min (u d) γ = min (a d.1) γ) (d) :
    min (completeAt a u d) γ = min (a d) γ := by
  grind [completeAt]

section Barrier

variable {F : Type*} [Fintype F]

open Classical in
/-- The maximum includes every designated non-top field, irrespective of birth grade. -/
def nonTopMax (T : F → Prop) (a : F → ExtOrd) : ExtOrd :=
  (Finset.univ.filter fun d => ¬ T d).sup a

theorem le_nonTopMax {T} (a) {d : F} (hd : ¬ T d) :
    a d ≤ nonTopMax T a := by
  classical
  exact Finset.le_sup (by grind)

/-- Activation after clipping the cutoff pins all old non-top fields literally.
There is no exception for future fields or fields above the LOW threshold. -/
theorem clipped_activation {T} {a a' : F → ExtOrd} {b γ}
    (hcap : ∀ d, min (a' d) γ = min (a d) γ)
    (hactive : nonTopMax T a' < min b γ) :
    (∀ d, ¬ T d → a' d = a d) ∧ nonTopMax T a' = nonTopMax T a ∧
      nonTopMax T a < b := by
  classical
  have hfix d := fun hd => (eq_of_capAgree_of_lt (hcap d)
      (((le_nonTopMax a' hd).trans_lt hactive).trans_le (by simp))).symm
  grind [nonTopMax, Finset.sup_congr]

theorem clipped_cutoff_cap (b γ : ExtOrd) : min (min b γ) γ = min b γ := by
  simp

end Barrier
end

end VaughtConjecture.Knight.LowOnly
