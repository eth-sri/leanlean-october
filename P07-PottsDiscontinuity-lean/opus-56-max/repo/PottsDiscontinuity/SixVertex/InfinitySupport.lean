module

public import PottsDiscontinuity.SixVertex.InfinityLimit
public import PottsDiscontinuity.SixVertex.RowTransfer

/-!
# Support of the infinite-anisotropy block

The no-consecutive-up-arrow reduction in Lemma 3.2, including the cyclic seam.
We use the already proved row flux equation rather than an informal interlacing picture.
-/

@[expose] public section

open Finset Matrix

namespace PottsDiscontinuity.SixVertex

variable {N n : ℕ}

/-- Up arrows form an independent set of the cyclic row. -/
def NoConsecutiveUp (x : Finset (Fin N)) : Prop := ∀ i ∈ x, nxt i ∉ x

/-- Down arrows preceded by another down arrow, including the seam of the cycle. -/
def defects (x : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter fun i => i ∉ x ∧ prv i ∉ x

/-- An interlaced pair admits horizontal arrows satisfying the row ice rule. -/
theorem exists_flux_of_interlaced {x y : Finset (Fin N)} (hi : Interlaced x y) :
    ∃ h : Fin N → Bool, Flux x y h := by
  cases N with
  | zero => exact ⟨fun _ => false, fun i => i.elim0⟩
  | succ k =>
    rcases (interlaced_iff_validS x y).1 hi with hs | hs
    · exact ⟨hOf x y false, flux_hOf hs⟩
    exact ⟨hOf x y true, flux_hOf hs⟩

/-- Disjoint interlaced states cannot have adjacent up arrows, even across `N-1 | 0`. -/
theorem noConsecutiveUp_of_interlaced_disjoint {x y : Finset (Fin N)}
    (hi : Interlaced x y) (hd : Disjoint x y) : NoConsecutiveUp x := by
  obtain ⟨h, hf⟩ := exists_flux_of_interlaced hi
  intro i hix hnix
  have hyi := hd.notMem_of_mem_left_finset hix
  have hyni := hd.notMem_of_mem_left_finset hnix
  have h1 := hf i
  have h2 := hf (nxt i)
  grind [toInt]

/-- Every nonzero matrix entry joins two states with no consecutive up arrows. -/
theorem infinityBlock_support (hn : 0 < n) (x y : State N n)
    (h : infinityBlock N n x y ≠ 0) : NoConsecutiveUp x.1 ∧ NoConsecutiveUp y.1 := by
  obtain ⟨hi, hd⟩ := (infinityBlock_eq_one_iff hn x y).1 (by
      grind [infinityBlock])
  exact ⟨noConsecutiveUp_of_interlaced_disjoint hi hd,
    noConsecutiveUp_of_interlaced_disjoint hi.symm hd.symm⟩

theorem infinityBlock_eq_zero_of_not_noConsecutiveUp (hn : 0 < n) (x y : State N n)
    (hx : ¬ NoConsecutiveUp x.1) : infinityBlock N n x y = 0 := by
  grind [infinityBlock_support]

/-- The range of the limit operator is supported on the independent row states. -/
theorem infinityBlock_mulVec_supported (hn : 0 < n) (v : State N n → ℝ)
    (x : State N n) (hx : ¬ NoConsecutiveUp x.1) :
    (infinityBlock N n *ᵥ v) x = 0 := by
  simp_all [Matrix.mulVec, infinityBlock_eq_zero_of_not_noConsecutiveUp]

/-- Up arrows and their cyclic successors are disjoint. -/
theorem NoConsecutiveUp.disjoint_image {x : Finset (Fin N)} (hx : NoConsecutiveUp x) :
    Disjoint x (x.image nxt) := by
  apply disjoint_left.mpr
  intro i hi him
  obtain ⟨j, hj, rfl⟩ := mem_image.mp him
  exact hx j hj hi

/-- Defects are precisely the complement of the up arrows and their successors. -/
theorem defects_eq_compl (x : Finset (Fin N)) :
    defects x = (x ∪ x.image nxt)ᶜ := by
  grind [defects, mem_compl]

/-- There are exactly `N - 2n` defects in a state without consecutive up arrows. -/
theorem card_defects (x : State N n) (hx : NoConsecutiveUp x.1) :
    (defects x.1).card = N - 2 * n := by
  rw [defects_eq_compl, card_compl, card_union_of_disjoint hx.disjoint_image,
    card_image_of_injective _ (finRotate N).injective, Fintype.card_fin]
  omega

/-- The source's `2r` defect count, with subtraction-free particle-number premises. -/
theorem card_defects_eq_two_mul (x : State N n) (hx : NoConsecutiveUp x.1)
    {r : ℕ} (hN : N = 2 * (n + r)) : (defects x.1).card = 2 * r := by
  grind [card_defects]

end PottsDiscontinuity.SixVertex
