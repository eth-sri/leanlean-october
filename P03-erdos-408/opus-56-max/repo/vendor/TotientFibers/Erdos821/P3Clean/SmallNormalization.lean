module

public import Erdos821.P3Clean.ProductConditioning

/-! The normalized small-conditioning coefficient has exactly the literal edge normalization. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph Erdos821.S2Core

section
variable (F : FixedData)

theorem normalizedSmallCoefficient_factor (J) (V) (z)
    (hV : 0 ≤ V) :
    normalizedSmallCoefficient F J V z =
      Real.sqrt (V ^ (-(F.ell : ℤ))) * F.q ^ ((z - ((J + F.ell : ℕ) : ℝ)) / 2) := by
  unfold normalizedSmallCoefficient
  rw [Real.sqrt_mul (zpow_nonneg hV _)]
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul F.q_pos.le]
  congr 2
  ring

section
variable (P : PrimeGroups) (J : ℕ)

theorem productSmallCoefficient_factor
    (z : P.SmallGroup → ℕ) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    ∏ g : P.SmallGroup, normalizedSmallCoefficient F J (P.V g.val) (z g) =
      Real.sqrt (smallTargetFactor (P := P) F) *
        F.q ^ ((∑ g : P.SmallGroup, (z g : ℝ) -
          ((J + F.ell : ℕ) : ℝ) * Fintype.card P.SmallGroup) / 2) := by
  simp only [normalizedSmallCoefficient_factor F J _ _ (hV _)]
  rw [Finset.prod_mul_distrib, ← Real.sqrt_prod Finset.univ
    (fun g _ => zpow_nonneg (hV g) _), ← Real.rpow_sum_of_pos F.q_pos, show ∑ g : P.SmallGroup, ((z g : ℝ) - ((J + F.ell : ℕ) : ℝ)) / 2 = (∑ g : P.SmallGroup, (z g : ℝ) - ((J + F.ell : ℕ) : ℝ) * Fintype.card P.SmallGroup) / 2 by
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]]
  rfl

theorem smallArrayCoefficient_factor
    (y) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    smallArrayCoefficient F P J y =
      Real.sqrt (smallTargetFactor (P := P) F) * smallDamping F J y := by
  rw [show smallArrayCoefficient F P J y = ∏ g : P.SmallGroup, normalizedSmallCoefficient F J (P.V g.val) ((Finset.univ.filter (fun p => y g p = 0)).card) by
      unfold smallArrayCoefficient
      rw [Complex.ofReal_prod]
      grind, productSmallCoefficient_factor F P J _ hV, Complex.ofReal_mul]
  congr 1
  congr 1
  unfold smallDamping smallOmega
  simp only [Nat.cast_sum, Nat.cast_add]

end

end

def smallMarkMass (P : PrimeGroups) (M : ℕ)  :=
  ∏ g : P.SmallGroup, P.V g.val ^ (-(M : ℤ))

def physicalSmallCoefficient (F) (P) (J)
    (y)  :=
  Real.sqrt (smallMarkMass P (J + F.ell)) * smallArrayCoefficient F P J y
