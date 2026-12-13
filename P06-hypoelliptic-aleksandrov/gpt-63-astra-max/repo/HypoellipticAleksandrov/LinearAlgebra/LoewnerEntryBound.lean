module

public import HypoellipticAleksandrov.Coefficients.Ellipticity

/-!
# Entry bounds from Loewner bounds

This module extracts a uniform coordinate bound from two-sided Loewner control.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov

open scoped MatrixOrder

/-- A positive lower Loewner bound and a scalar upper Loewner bound control
every matrix entry by the upper scalar. -/
theorem abs_apply_le_of_loewner
    {d} {lam Lam : ℝ} {A}
    (hlam : 0 < lam)
    (hlower : lam • 1 ≤ A)
    (hupper : A ≤ Lam • (1 : PDE.Mat d))
    i j :
    |A i j| ≤ Lam := by
  classical
  have hA := (posDef_of_loewner_lower hlam hlower).posSemidef
  have hgap := Matrix.le_iff.mp hupper
  have hsymm := by
    simpa using (hA.isHermitian.apply i j).symm
  have hii_upper := by
    have := hgap.diag_nonneg (i := i)
    simpa using this
  have hjj_upper := by
    have := hgap.diag_nonneg (i := j)
    simpa using this
  by_cases hij : i = j
  · subst j
    rw [abs_of_nonneg hA.diag_nonneg]
    exact hii_upper
  · have hplus := hA.dotProduct_mulVec_nonneg
        (Pi.single i 1 + Pi.single j 1 : PDE.Vec d)
    have hminus := hA.dotProduct_mulVec_nonneg
        (Pi.single i 1 - Pi.single j 1 : PDE.Vec d)
    have hplus' : 0 ≤ A i i + A i j + A j i + A j j := by
      have h := by
        simpa [Matrix.mulVec, hij, Ne.symm, add_mul, mul_add] using hplus
      linarith
    have hminus' : 0 ≤ A i i - A i j - A j i + A j j := by
      have h := by
        simpa [Matrix.mulVec, hij, Ne.symm, sub_mul, mul_sub] using hminus
      linarith
    rw [hsymm] at hplus' hminus'
    rw [abs_le]
    constructor <;> linarith

open scoped BigOperators
open Matrix

/-!
# Loewner polarization

This module turns two-sided Loewner bounds into the sharp polarized quadratic bound.
-/

section
variable {d : ℕ}

theorem matrix_isSymm_of_loewner_lower {lam : ℝ} {A}
    (hlower : lam • (1 : PDE.Mat d) ≤ A) : A.IsSymm := by
  refine Matrix.IsSymm.ext ?_
  intro i j
  by_cases hij : i = j
  · subst j
    rfl
  · simpa only [star_trivial, Matrix.sub_apply, Matrix.smul_apply, one_apply, hij, Ne.symm hij,
      ite_false, mul_zero, smul_zero, sub_zero] using (Matrix.le_iff.mp hlower).isHermitian.apply i j

theorem vecDot_mulVec_upper_of_loewner {Lam} {A}
    (hupper : A ≤ Lam • (1 : PDE.Mat d)) W :
    PDE.vecDot W (A *ᵥ W) ≤ Lam * PDE.vecNormSq W := by
  have hneg : (-Lam) • (1 : PDE.Mat d) ≤ -A := by
    simpa using neg_le_neg hupper
  have hquad := vecDot_mulVec_lower_of_loewner hneg W
  have hrewrite : PDE.vecDot W ((-A) *ᵥ W) = -PDE.vecDot W (A *ᵥ W) := by
    simp [neg_mulVec, PDE.vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [hrewrite] at hquad
  linarith

end

end HypoellipticAleksandrov
