module

public import Mathlib
public import PottsDiscontinuity.SixVertex.InfinityPhase

/-! # Cyclic relabelling of the real sine product -/

@[expose] public section

open Finset

namespace PottsDiscontinuity.SixVertex

private theorem prod_Ioi_castSucc_last {M : Type*} [CommMonoid M] {k : ℕ}
    (f : Fin (k + 1) → M) (a : Fin k) :
    (∏ b ∈ Ioi a.castSucc, f b) = (∏ b ∈ Ioi a, f b.castSucc) * f (Fin.last k) := by
  have h1 : Ioi a.castSucc = univ.filter fun b  => a.castSucc < b := by
    grind
  have h2 : Ioi a = univ.filter fun b  => a < b := by
    grind
  grind [prod_filter, Fin.prod_univ_castSucc]

private theorem pairProduct_head {M : Type*} [CommMonoid M] {k : ℕ}
    (f : Fin (k + 1) → Fin (k + 1) → M) :
    (∏ a, ∏ b ∈ Ioi a, f a b) =
      (∏ b : Fin k, f 0 b.succ) * (∏ a : Fin k, ∏ b ∈ Ioi a, f a.succ b.succ) := by
  simp_all [Fin.prod_univ_succ]

private theorem pairProduct_last {M : Type*} [CommMonoid M] {k : ℕ}
    (f : Fin (k + 1) → Fin (k + 1) → M) :
    (∏ a, ∏ b ∈ Ioi a, f a b) =
      (∏ a : Fin k, ∏ b ∈ Ioi a, f a.castSucc b.castSucc) *
        (∏ a : Fin k, f a.castSucc (Fin.last k)) := by
  have he : Ioi (Fin.last k) = ∅ := by
    grind
  simp_all [Fin.prod_univ_castSucc, prod_Ioi_castSucc_last, prod_mul_distrib]

/-- Simultaneous translation of all lifted positions leaves the sine product unchanged. -/
theorem sineLiftWeight_translate {k : ℕ} (L : ℝ) (x : Fin k → ℤ) (c : ℤ) :
    sineLiftWeight L (fun a => x a + c) = sineLiftWeight L x := by
  grind [sineLiftWeight]

/-- Move the first labelled particle to the end of the ordered integer lift. -/
def cyclicLiftLeft {k : ℕ} (P : ℤ) (x : Fin (k + 1) → ℤ) : Fin (k + 1) → ℤ :=
  Fin.snoc (fun a  => x a.succ) (x 0 + P)

/-- The real sine product is unchanged by a winding-aware cyclic relabelling.
The fixed Slater phase has already cancelled, so this holds for every particle count. -/
theorem sineLiftWeight_cyclicLiftLeft {k : ℕ} (P : ℤ) (hP : P ≠ 0)
    (x : Fin (k + 1) → ℤ) :
    sineLiftWeight P (cyclicLiftLeft P x) = sineLiftWeight P x := by
  unfold sineLiftWeight
  rw [pairProduct_last, pairProduct_head]
  simp  [cyclicLiftLeft, Fin.snoc_castSucc, Fin.snoc_last]
  have he : ∀ a : Fin k,
      Real.sin (Real.pi * ((x 0 + P) - x a.succ) / P) =
        Real.sin (Real.pi * ((x a.succ) - x 0) / P) := by
    intro a
    have hp : (P : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hP
    have ht : Real.pi * ((x 0 + P) - x a.succ) / P =
        Real.pi - Real.pi * ((x a.succ) - x 0) / P := by
      grind
    simp_all
  grind

end PottsDiscontinuity.SixVertex
