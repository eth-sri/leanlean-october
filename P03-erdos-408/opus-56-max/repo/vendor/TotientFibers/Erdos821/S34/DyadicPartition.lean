module

public import Erdos821.S34.MajorDyadic
public import Erdos821.S34.ProductDyads

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S34Core

noncomputable section

open Blueprint.Analytic

section
variable (G : PrimeGroups) (k : Fin G.size → ℕ)

def occupiedDyads  :=
  Finset.univ.image (fun z => dyadIndex (product G k z))

section
variable (j : ℤ) (f : Tuple G k → ℂ)

def dyadRestriction (z)  :=
  if dyadIndex (product G k z) = j then f z else 0

theorem dyadRestriction_norm_le :
    tupleNorm G k (dyadRestriction G k j f) ≤ tupleNorm G k f := by
  unfold tupleNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro z _
  unfold dyadRestriction
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    exact mul_nonneg (Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k z) (sq_nonneg _)

theorem dyadRestriction_support (z) (hne : dyadRestriction G k j f z ≠ 0) :
    dyadScale j ≤ product G k z ∧ product G k z ≤ 2 * dyadScale j := by
  have heq : dyadIndex (product G k z) = j := by
    by_contra hn
    simp [dyadRestriction, hn] at hne
  have hs := product_in_dyad _ (tuple_product_pos G k z)
  grind

end

end

theorem scalar_pairing_partition {α β κ η : Type} [Fintype α] [Fintype β]
    [DecidableEq κ] [DecidableEq η] (w : α → ℝ) (v : β → ℝ)
    (c : α → κ) (d : β → η) (f : β → ℂ) (g : α → ℂ) (R : α → β → ℂ) :
    ∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y =
      ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d,
        ∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (if d y = k then f y else 0) *
          (if c x = j then g x else 0) * R x y := by
  symm
  calc
    _ = ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d, ∑ x, ∑ y,
        if c x = j ∧ d y = k then w x * v y * star (f y) * g x * R x y else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hc : c x = j <;> by_cases hd : d y = k <;> simp [hc, hd]
    _ = ∑ x, ∑ y, ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d,
        if c x = j ∧ d y = k then w x * v y * star (f y) * g x * R x y else 0 :=
      by
          calc
            _ = _ :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
            _ = _ :=
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp [ite_and, Finset.mem_image_of_mem c (Finset.mem_univ x), Finset.mem_image_of_mem d (Finset.mem_univ y)]

theorem comparison_dyadic_partition (G) (a b)
    (Q) (h ξ θ ζ : ℝ) (f) (g) :
    comparisonError G a b Q h ξ θ ζ f g =
      ∑ j ∈ occupiedDyads G a, ∑ k ∈ occupiedDyads G b,
        comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g) := by
  simp only [comparison_error_scalar_pairing, occupiedDyads, dyadRestriction]
  exact scalar_pairing_partition _ _
    _ _ f g
    _
