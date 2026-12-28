module

public import PottsDiscontinuity.BetheAnsatz.Scattering
public import PottsDiscontinuity.Bethe.DiscreteCore

/-!
# Symmetric products in the two Bethe eigenvalue formulas

Source: Section 3.2 of arXiv:1611.09877v2 (proof of Theorem 1.3): the formula
`Λ₀(N) = 2 ∏ |M(e^{i p_j})|` in the proof of (1.6), and the factorization of
`Λ_r(N) / Λ₀(N)` in the proof of (1.7) for odd `r`. These are scalar identities; no claim
identifying a scalar with a transfer-matrix eigenvalue is needed here.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate
open Complex Finset

namespace PottsDiscontinuity.Bethe

open BetheAnsatz

theorem ratio_z_neg (x : ℝ) : z (-x) = conj (z x) := by
  rw [z, z, ← Complex.exp_conj]
  simp

theorem ratio_M_neg (c x : ℝ) : M c (z (-x)) = conj (M c (z x)) := by
  simp [M, ratio_z_neg]

theorem ratio_L_eq_M_neg (c x : ℝ) : L c (z x) = M c (z (-x)) := by
  have hz := z_ne_zero x
  have hneg : z (-x) = (z x)⁻¹ := by
    simp_all [z, Complex.exp_neg]
  grind [L, M]

theorem ratio_M_ne_zero {c : ℝ} (hc : 2 < c) (x : ℝ) : M c (z x) ≠ 0 := by
  grind [M, M_ne_zero]

/-- Pairing complex conjugates yields a positive real product; fixed points
are allowed exactly when their factor is already its nonnegative modulus. -/
theorem ratio_prod_eq_prod_norm {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) (g : ι → ι)
    (hmem : ∀ i ∈ s, g i ∈ s) (hinv : ∀ i ∈ s, g (g i) = i)
    (hconj : ∀ i ∈ s, f (g i) = conj (f i))
    (hne : ∀ i ∈ s, f i ≠ 0)
    (hfix : ∀ i ∈ s, g i = i → f i = (‖f i‖)) :
    (∏ i ∈ s, f i) = (∏ i ∈ s, ‖f i‖) := by
  have hprod : ∏ i ∈ s, f i / (‖f i‖) = 1 := by
    apply Finset.prod_involution fun i _ => g i
    · grind [Complex.norm_conj, Complex.mul_conj']
    all_goals grind
  rw [Finset.prod_div_distrib] at hprod
  grind [Complex.ofReal_prod]

/-- The product of `M` factors for a symmetric ordered configuration is
positive real, including when the total definition is evaluated at zero. -/
theorem ratio_symmetric_M_product {n : ℕ} {p : Fin n → ℝ}
    {c : ℝ} (hc : 2 < c) (hp : p ∈ S_n n) :
    (∏ j, M c (z (p j))) = (∏ j, ‖M c (z (p j))‖) := by
  apply ratio_prod_eq_prod_norm univ _ Fin.rev
  · simp
  · simp
  · intro i hi
    rw [(hp.2.2 i), ratio_M_neg]
  · grind [ratio_M_ne_zero]
  intro i hi hfix
  have hs := hp.2.2 i
  rw [hfix] at hs
  have hz : p i = 0 := by linarith
  simp_all [M]

/-- The regular expression, for the even-root branch of the source. -/
theorem ratio_eigenvalueRegular {n : ℕ} {p : Fin n → ℝ}
    {c : ℝ} (hc : 2 < c) (hp : p ∈ S_n n) :
    eigenvalueRegular c p = (2 * ∏ j, ‖M c (z (p j))‖ : ℝ) := by
  have hL : (∏ j, L c (z (p j))) = ∏ j, M c (z (p j)) := by
    calc
      _ = ∏ j, M c (z (p (Fin.rev j))) := by
        apply prod_congr rfl
        intro j hj
        rw [(hp.2.2 j), ratio_L_eq_M_neg]
      _ = _ := Equiv.prod_comp (Fin.revPerm : Equiv.Perm _) (fun j => M c (z _))
  rw [eigenvalueRegular, hL, ratio_symmetric_M_product hc hp]
  push_cast
  ring

end PottsDiscontinuity.Bethe
