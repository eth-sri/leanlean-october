module

public import Erdos821.P3Clean.ConditionedKernel

/-! Separate the two small and two big endpoint permutation averages. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph Erdos821.S2Core

abbrev SmallPermutations (P : PrimeGroups) (M) := P.SmallGroup → Equiv.Perm (Fin M)

section
variable {P : PrimeGroups} {M : ℕ} (s : SmallPermutations P M) (b : P.BigPermutations M)

def joinPermutations : P.Permutations M :=
  fun g => if hg : P.big g = true then b ⟨g, hg⟩ else s ⟨g, by grind⟩

theorem joinPermutations_small (g) : joinPermutations s b g.val = s g := by
  simp [joinPermutations, g.property]

theorem joinPermutations_big (g) : joinPermutations s b g.val = b g := by
  simp [joinPermutations, g.property]

end

section
variable (P : PrimeGroups) (M : ℕ)

def splitPermutations :
    P.Permutations M ≃ SmallPermutations P M × P.BigPermutations M where
  toFun p := (fun g => p g.val, fun g => p g.val)
  invFun p := joinPermutations p.1 p.2
  left_inv := by
    intro p
    funext g
    simp only [joinPermutations]
    simp
  right_inv := by
    intro p
    apply Prod.ext
    · funext g
      exact joinPermutations_small p.1 p.2 g
    · funext g
      exact joinPermutations_big p.1 p.2 g

theorem permutations_card :
    Fintype.card (P.Permutations M) =
      Fintype.card (SmallPermutations P M) * Fintype.card (P.BigPermutations M) := by
  rw [Fintype.card_congr (splitPermutations P M), Fintype.card_prod]

def smallSymmetryFactor  :=
  ((Fintype.card (SmallPermutations P M) : ℂ) ^ 2)⁻¹

def bigSymmetryFactor  :=
  ((Fintype.card (P.BigPermutations M) : ℂ) ^ 2)⁻¹

theorem edgeSymmetryFactor_split :
    edgeSymmetryFactor P M = smallSymmetryFactor P M * bigSymmetryFactor P M := by
  unfold edgeSymmetryFactor smallSymmetryFactor bigSymmetryFactor
  rw [permutations_card]
  simp only [Nat.cast_mul, mul_pow, mul_inv_rev, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

end

theorem sum_permutations_split {P } {M } (f : P.Permutations M → ℂ) :
    ∑ p : P.Permutations M, f p =
      ∑ s : SmallPermutations P M, ∑ b : P.BigPermutations M, f (joinPermutations s b) := by
  have h := Equiv.sum_comp (splitPermutations P M).symm f
  rw [Fintype.sum_prod_type] at h
  exact h.symm
