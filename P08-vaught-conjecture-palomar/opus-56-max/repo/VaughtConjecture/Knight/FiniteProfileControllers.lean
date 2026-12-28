/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SlotControllerFamily

/-! # Joint controllers for different finite source profiles

Profiles may order the old occurrences differently. Their cross-reading is
the largest natural cut through which they agree literally. Its ultrametric
identity supplies all new/new localities, with separated grade-one source
codes and explicit witnesses. No common old order or transformation
composition is used. Scope geometry and extension supply are separate.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight.FiniteProfileControllers

open Transform Value ExtOrd SlotControllerFamily

variable {X Q : Type*}

def Agree (a b : X → ℕ) (k : ℕ) : Prop := ∀ d, min (a d) k = min (b d) k

theorem Agree.mono {a b : X → ℕ} {k l} (h : Agree a b k) (hl : l ≤ k) : Agree a b l := by
  intro d
  have hh := congrArg (fun z => min z l) (h d)
  omega

open Classical in
noncomputable def cut (H : ℕ) (a b : X → ℕ) : ℕ :=
  ((Finset.range (H + 1)).filter (Agree a b)).sup id

theorem cut_le (H) (a b : X → ℕ) : cut H a b ≤ H := by
  classical
  apply Finset.sup_le
  grind

theorem le_cut {H k} {a b : X → ℕ} (hk : k ≤ H) (h : Agree a b k) : k ≤ cut H a b := by
  classical
  exact Finset.le_sup (f := id)
    (by grind)

theorem agree_cut (H) (a b : X → ℕ) : Agree a b (cut H a b) := by
  classical
  obtain := Finset.sup_mem_of_nonempty (f := id) (⟨0, by simp [Agree]⟩ : ((Finset.range (H + 1)).filter (Agree a b)).Nonempty)
  aesop

theorem cut_symm (H) (a b : X → ℕ) : cut H a b = cut H b a := by
  apply le_antisymm
  · exact le_cut (cut_le H a b) fun d => (agree_cut H a b d).symm
  exact le_cut (cut_le H b a) fun d => (agree_cut H b a d).symm

theorem cut_refl (H) (a : X → ℕ) : cut H a a = H :=
  le_antisymm (cut_le H a a) (le_cut le_rfl fun _ => rfl)

theorem cut_triangle (H) (a b c : X → ℕ) :
    min (cut H a b) (cut H b c) ≤ cut H a c := by
  apply le_cut (by simp [cut_le])
  intro d
  exact ((agree_cut H a b).mono (by omega) d).trans
    ((agree_cut H b c).mono (by omega) d)

/-- The exact clipped cross-reading identity, not only a triangle inequality. -/
theorem cross_agreement (H) (a b c : X → ℕ) :
    min (cut H a c) (cut H a b) = min (cut H b c) (cut H a b) := by
  grind [cut_triangle, cut_symm]

end VaughtConjecture.Knight.FiniteProfileControllers
