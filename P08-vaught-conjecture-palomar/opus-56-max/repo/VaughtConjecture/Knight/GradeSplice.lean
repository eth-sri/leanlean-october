/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Semantics

/-! # Splicing a lawful lower section into a bounded upper tail

Only semantic lawfulness and cap agreement enter this operation. It does not
construct a lower section, change rows, or require a decoding witness.
The restoration module retains the original names and adds its raising-map
application.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.GradeTailRestoration
open Transform Value ExtOrd
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable {sem : Semantics D} {BJ : Finset ι × ℕ} {j : ℕ}

def lowerIncl (hj : j ≤ BJ.2) (d : D.below (BJ.1, j)) : D.below BJ :=
  ⟨d.1, d.2.trans ⟨Finset.Subset.refl _, hj⟩⟩

def splice (u : D.below BJ → ExtOrd) (v : D.below (BJ.1, j) → ExtOrd)
    (d : D.below BJ) : ExtOrd :=
  if h : D.grade d.1 ≤ j then v ⟨d.1, d.2.1, h⟩ else u d

theorem splice_low (u) (v : D.below (BJ.1, j) → ExtOrd)
    (d : D.below BJ) (h : D.grade d.1 ≤ j) :
    splice u v d = v ⟨d.1, d.2.1, h⟩ := dite_eq_left h

theorem splice_high (u) (v : D.below (BJ.1, j) → ExtOrd)
    (d) (h : ¬ D.grade d.1 ≤ j) : splice u v d = u d := dite_eq_right h

/-- Equality at the restoration cap preserves every smaller cap, without
any visibility or source-shortness assumption. -/
theorem cap_below {x y M γ : ExtOrd} (h : min x M = min y M) (hγ : γ ≤ M) :
    min x γ = min y γ := by
  grind

theorem splice_cap (hj : j ≤ BJ.2) {u : D.below BJ → ExtOrd}
    {v M}
    (hag : ∀ d, min (v d) M = min (u (lowerIncl hj d)) M) :
    ∀ d, min (splice u v d) M = min (u d) M := by
  intro d
  by_cases h : D.grade d.1 ≤ j
  · rw [splice_low u v d h]
    exact hag _
  grind [splice_high]

/-- An actual lower lift can be installed without changing any upper locality
target. Availability stays inside the actual target: witnesses have the same
grade as the requester, and therefore stay on the same side of the splice. -/
theorem splice_respects (hj) {u v M}
    (hu : RespectsSemanticsBelow sem BJ u)
    (hv : RespectsSemanticsBelow sem (BJ.1, j) v)
    (hbound : ∀ d, j < D.grade d.1 → u d ≤ M)
    (hag : ∀ d, min (v d) M = min (u (lowerIncl hj d)) M) :
    RespectsSemanticsBelow sem BJ (splice u v) where
  orderly d := by
    by_cases h : D.grade d.1 ≤ j
    · rw [splice_low u v d h]
      exact hv.orderly _
    rw [splice_high u v d h]
    exact hu.orderly d
  locality c := by
    by_cases h : D.grade c.1 ≤ j
    · rw [(show (fun d : D.below _ =>
          min _ (splice u v c)) =
          (fun d => min (v _) _) by
        funext d
        rw [splice_low u v c h,
          splice_low u v (c.incl d) (d.2.2.trans h)]
        rfl)]
      exact hv.locality ⟨c.1, c.2.1, h⟩
    · rw [(show (fun d : D.below _ =>
          min _ (splice u v c)) =
          fun d => min (u (CellScheme.below.incl c d)) (u c) by
        grind [splice_high, splice_cap])]
      exact hu.locality c
  availability d c hs hg := by
    by_cases h : D.grade d.1 ≤ j
    · obtain ⟨w, hw, hdw⟩ := hv.availability ⟨d.1, d.2.1, h⟩ ⟨c.1, c.2.1, by simp_all⟩ hs hg
      refine ⟨lowerIncl hj w, hw, ?_⟩
      rwa [splice_low u v d h, splice_low u v (lowerIncl hj w) w.2.2]
    obtain ⟨w, hw, hdw⟩ := hu.availability d c hs hg
    have hwj : ¬ D.grade w.1 ≤ j := by
      simp_all
    grind [splice_high]

end
end VaughtConjecture.Knight.GradeTailRestoration
