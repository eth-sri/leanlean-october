/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SupportLadderRows
public import VaughtConjecture.Knight.ReceivingCatalogueRanks

/-! # Exact decoding of the complete rung table

The numerical table is defined at every retained anchor and every rung, even
when the input profile has no chosen anchor in the catalogue. Prefix agreement
does not need catalogue coverage. Lawfulness is asserted only when an actual
anchor has the input's rank profile.

Decoding a normalized table recovers its entire ceiling-filled table, not just
the represented field values. This is the base identity used by the recursive
renderer; it does not assert exact restriction between construction grades.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.RungTableRendering
open Transform Value ExtOrd LadderScalarRendering
noncomputable section
variable {X B : Type*} [Fintype X] {H : ℕ}

/-- A monotone finite round trip transports every occupied and unused level. -/
theorem level_decode (p : X → ExtOrd) {f g}
    (hf : Monotone f) (hg : Monotone g) (hfbot : f ⊥ = ⊥) (hgbot : g ⊥ = ⊥)
    (hinv : ∀ d, g (f (p d)) = p d) (C i) :
    g (LadderScalarRendering.level (values fun d => f (p d)) C i) =
      LadderScalarRendering.level (values p) (g C) i := by
  classical
  have himage : values (fun d => f (p d)) = (values p).image f := by
    ext
    constructor
    · intro hy
      obtain ⟨hy, d, rfl⟩ := mem_values.mp hy
      exact Finset.mem_image.mpr ⟨p d, mem_values.mpr (by grind), rfl⟩
    intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain := mem_values.mp hx
    exact mem_values.mpr (by grind)
  have hr := ReceivingCatalogueRanks.fieldRank_of_leftInverse p hf hg hfbot hgbot hinv
  unfold LadderScalarRendering.level
  rw [(show (values fun d => f _).card = (values p).card by
    rw [himage]
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    obtain := mem_values.mp hx
    obtain := mem_values.mp hy
    grind)]
  split_ifs with hi
  · rfl
  · apply le_antisymm
    · by_cases hn : ((values fun d => f (p d)).filter
          fun x => rank (values fun d => f (p d)) x ≤ i).Nonempty
      · obtain ⟨x, hx, he⟩ := Finset.sup_mem_of_nonempty (f := id) hn
        rw [← he]
        obtain ⟨hxv, hxi⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx, d, rfl⟩ := mem_values.mp hxv
        simp [id_eq, hinv]
        apply Finset.le_sup (f := id)
        refine Finset.mem_filter.mpr ⟨mem_values.mpr (by grind), ?_⟩
        change fieldRank p d ≤ i
        grind [fieldRank]
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sup_empty, hgbot]
      simp
    apply Finset.sup_le
    intro x hx
    obtain ⟨hxv, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx, d, rfl⟩ := mem_values.mp hxv
    rw [← hinv]
    apply hg
    apply Finset.le_sup (f := id)
    refine Finset.mem_filter.mpr ⟨by grind, ?_⟩
    simp_all [fieldRank]

end
end VaughtConjecture.Knight.RungTableRendering
