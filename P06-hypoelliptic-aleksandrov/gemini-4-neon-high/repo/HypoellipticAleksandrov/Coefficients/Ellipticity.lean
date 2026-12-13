module

public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Geometry.EuclideanBall.Basic
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic.NormNum

/-!
# Coefficient fields and ellipticity

This module fixes the curried time--velocity coefficient convention and the
Mathlib Loewner-order ellipticity predicates.  It also proves the matrix-level
positive-definiteness and determinant consequences of a positive lower bound.
-/

@[expose] public section

open scoped BigOperators ContDiff MatrixOrder Matrix.Norms.Elementwise
open Matrix
open MeasureTheory

namespace HypoellipticAleksandrov
open PDE

/-- The product measurable-space structure on finite real matrices used for coefficient fields. -/
local instance matrixMeasurableSpace (d : ℕ) : MeasurableSpace (Mat d) := by
  unfold Mat Matrix
  infer_instance

/-- A real matrix-valued coefficient field, curried in time and velocity. -/
abbrev CoefficientField (d : ℕ) := ℝ → Vec d → Mat d

section
variable {d : ℕ}

/-- Evaluates a curried coefficient field at a time--velocity pair. -/
def coefficientAt (A : CoefficientField d) (z : ℝ × Vec d) : Mat d :=
  A z.1 z.2

/-- A coefficient field is Borel measurable on time--velocity space. -/
def IsBorelCoefficient (A : CoefficientField d) : Prop :=
  Measurable (coefficientAt A)

/-- A coefficient field is continuous on time--velocity space. -/
def IsContinuousCoefficient (A : CoefficientField d) : Prop :=
  Continuous (coefficientAt A)

/-- A coefficient field is smooth on time--velocity space. -/
def IsSmoothCoefficient (A : CoefficientField d) : Prop :=
  ContDiff ℝ ∞ (coefficientAt A)

/-- Every coefficient matrix is symmetric. -/
def IsSymmetricCoefficient (A : CoefficientField d) : Prop :=
  ∀ t v, (A t v).IsSymm

/-- A pointwise lower Loewner ellipticity bound. -/
def HasLowerEllipticity (lam : ℝ) (A : CoefficientField d) : Prop :=
  ∀ t v, lam • (1 : Mat d) ≤ A t v

/-- A pointwise upper Loewner ellipticity bound. -/
def HasUpperEllipticity (Lam : ℝ) (A : CoefficientField d) : Prop :=
  ∀ t v, A t v ≤ Lam • (1 : Mat d)

/-- An almost-everywhere lower Loewner ellipticity bound for product volume. -/
def HasLowerEllipticityAE (lam : ℝ) (A : CoefficientField d) : Prop :=
  ∀ᵐ z ∂(volume : Measure (ℝ × Vec d)), lam • (1 : Mat d) ≤ coefficientAt A z

/-- An almost-everywhere upper Loewner ellipticity bound for product volume. -/
def HasUpperEllipticityAE (Lam : ℝ) (A : CoefficientField d) : Prop :=
  ∀ᵐ z ∂(volume : Measure (ℝ × Vec d)), coefficientAt A z ≤ Lam • (1 : Mat d)

/-- A Loewner lower bound, with no sign condition on `lam`, gives the
corresponding coordinate quadratic lower bound. -/
theorem vecDot_mulVec_lower_of_loewner {lam : ℝ} {A : Mat d}
    (hlo : lam • (1 : Mat d) ≤ A) (x : Vec d) :
    lam * vecNormSq x ≤ vecDot x (A *ᵥ x) := by
  have hgap := le_iff.mp hlo
  have hquad := hgap.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec,
    one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hquad
  simpa only [vecNormSq, vecDot, dotProduct, mul_comm] using sub_nonneg.mp hquad

/-- A positive lower Loewner bound makes a real matrix positive definite. -/
theorem posDef_of_loewner_lower {lam : ℝ} {A : Mat d}
    (hlam : 0 < lam) (hA : lam • (1 : Mat d) ≤ A) : A.PosDef := by
  have hP : (A - lam • (1 : Mat d)).PosSemidef := le_iff.mp hA
  have hlamI : (lam • (1 : Mat d)).PosDef := PosDef.one.smul hlam
  have hsplit : A = lam • (1 : Mat d) + (A - lam • (1 : Mat d)) := by
    abel
  rw [hsplit]
  exact hlamI.add_posSemidef hP

/-- A positive lower Loewner bound gives the sharp determinant lower bound. -/
theorem det_lower_of_loewner {lam : ℝ} {A : Mat d}
    (hlam : 0 < lam) (hlo : lam • (1 : Mat d) ≤ A) : lam ^ d ≤ A.det := by
  classical
  have hP := le_iff.mp hlo
  have hA := posDef_of_loewner_lower hlam hlo
  have heigen : ∀ i : Fin d, lam ≤ hA.isHermitian.eigenvalues i := by
    intro i
    have hnonneg := hP.dotProduct_mulVec_nonneg (⇑(hA.isHermitian.eigenvectorBasis i))
    rw [dotProduct_comm] at hnonneg
    have hsub : 0 ≤ hA.isHermitian.eigenvalues i - lam := by
      simp only [sub_mulVec, smul_mulVec, one_mulVec,
        hA.isHermitian.mulVec_eigenvectorBasis, sub_dotProduct, smul_dotProduct,
        ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hA.isHermitian.eigenvectorBasis.orthonormal.1 i,
        smul_eq_mul] at hnonneg
      norm_num at hnonneg
      exact sub_nonneg.mpr hnonneg
    exact sub_nonneg.mp hsub
  calc
    lam ^ d = ∏ _i : Fin d, lam := by simp
    _ ≤ ∏ i : Fin d, hA.isHermitian.eigenvalues i :=
      Finset.prod_le_prod₀
        (fun _ _ => hlam.le)
        (fun i _ => heigen i)
    _ = A.det := by
      rw [hA.isHermitian.det_eq_prod_eigenvalues]
      simp

end

namespace HasLowerEllipticity

/-- A positive pointwise lower ellipticity bound gives pointwise positive definiteness. -/
theorem posDef {d : ℕ} {lam : ℝ} {A : CoefficientField d}
    (h : HasLowerEllipticity lam A) (hlam : 0 < lam) (t : ℝ) (v : Vec d) :
    (A t v).PosDef :=
  posDef_of_loewner_lower hlam (h t v)

end HasLowerEllipticity

end HypoellipticAleksandrov
