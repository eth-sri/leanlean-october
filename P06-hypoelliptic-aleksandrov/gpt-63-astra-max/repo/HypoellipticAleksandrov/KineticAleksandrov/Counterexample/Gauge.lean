module

public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp

/-!
# Literal stationary geometry for Appendix C

The gauge uses the Euclidean squared norms, independently of the native supremum norm.
The derivative selectors below are total Frechet derivatives on the native product.

-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Counterexample

/-- Native position--velocity coordinates. -/
abbrev XV (d : ℕ) := PDE.Vec d × PDE.Vec d

section
variable {d : ℕ}

/-- The Euclidean kinetic gauge in Appendix C. -/
def rho (q : XV d) : ℝ :=
  Real.rpow (PDE.vecNormSq q.1 + (PDE.vecNormSq q.2) ^ 3) (1 / 6)

/-- Kinetic dilation of position and velocity. -/
def dilate (r : ℝ) (q : XV d) : XV d := (r ^ 3 • q.1, r • q.2)

/-- Position derivative selectors on the native product. -/
def dx (H : XV d → ℝ) (q : XV d) : PDE.Vec d :=
  fun i => fderiv ℝ H q (Pi.single i 1, 0)

/-- Velocity derivative selectors on the native product. -/
def dv (H : XV d → ℝ) (q : XV d) : PDE.Vec d :=
  fun i => fderiv ℝ H q (0, Pi.single i 1)

/-- Velocity Hessian selectors, indexed as the derivative of component `k` along `i`. -/
def dvv (H : XV d → ℝ) (q : XV d) : PDE.Mat d :=
  fun i k => fderiv ℝ (fun z => dv H z k) q (0, Pi.single i 1)

/-- The kinetic gauge is nonnegative. -/
theorem rho_nonneg (q : XV d) : 0 ≤ rho q :=
  Real.rpow_nonneg
    (add_nonneg (PDE.vecNormSq_nonneg _) (pow_nonneg (PDE.vecNormSq_nonneg _) _)) _

end

/-- The kinetic gauge vanishes at the origin. -/
@[simp] theorem rho_zero d : rho (0 : XV d) = 0 := by
  simp [rho, PDE.vecNormSq, PDE.vecDot]

section
variable {d : ℕ}

/-- Unit dilation preserves both coordinates. -/
@[simp] theorem dilate_one (q : XV d) : dilate 1 q = q := by
  simp [dilate]

/-- Every dilation preserves the origin. -/
@[simp] theorem dilate_zero r : dilate r (0 : XV d) = 0 := by
  simp [dilate]

/-- Kinetic dilations compose multiplicatively. -/
theorem dilate_mul r s (q : XV d) :
    dilate r (dilate s q) = dilate (r * s) q := by
  simp [dilate, smul_smul, mul_pow]

/-- The gauge scales linearly under positive kinetic dilations. -/
theorem rho_dilate r (hr : 0 < r) (q : XV d) :
    rho (dilate r q) = r * rho q := by
  unfold rho
  simp only [Real.rpow_eq_pow]
  rw [show PDE.vecNormSq (dilate r q).1 + PDE.vecNormSq (dilate r q).2 ^ 3 = r ^ 6 * (PDE.vecNormSq q.1 + PDE.vecNormSq q.2 ^ 3) from by
      simp [dilate, PDE.vecNormSq_smul]
      ring]
  rw [Real.mul_rpow (show 0 ≤ r ^ 6 from pow_nonneg hr.le _) (z := (1 / 6))
    (show 0 ≤ PDE.vecNormSq q.1 + PDE.vecNormSq q.2 ^ 3 from
      add_nonneg (PDE.vecNormSq_nonneg _) (pow_nonneg (PDE.vecNormSq_nonneg _) _))]
  have hpower : (r ^ 6) ^ (1 / 6 : ℝ) = r := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
  rw [hpower]

end

/-- The gauge is continuous also at its unique singular point. -/
theorem continuous_rho d : Continuous (rho (d := d)) :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 6 : ℝ))).comp
    ((PDE.continuous_vecNormSq.comp continuous_fst).add
      ((PDE.continuous_vecNormSq.comp continuous_snd).pow 3))

/-- The gauge vanishes only at the origin. -/
theorem rho_eq_zero_iff {d} (q : XV d) : rho q = 0 ↔ q = 0 := by
  have hx := PDE.vecNormSq_nonneg q.1
  have hv3 : 0 ≤ PDE.vecNormSq q.2 ^ 3 := pow_nonneg (PDE.vecNormSq_nonneg q.2) _
  rw [rho, Real.rpow_eq_pow, Real.rpow_eq_zero (add_nonneg hx hv3) (by norm_num)]
  constructor
  · intro h
    have hx0 := le_antisymm (by linarith) hx
    refine Prod.ext (PDE.vecNormSq_eq_zero hx0) (PDE.vecNormSq_eq_zero ?_)
    exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by linarith)
  · rintro rfl
    simp [PDE.vecNormSq, PDE.vecDot]

/-! # Differentiating kinetic homogeneity -/

/-- The continuous linear map realizing kinetic dilation. -/
def dilationLinearMap (d : ℕ) (r : ℝ) : XV d →L[ℝ] XV d :=
  (r ^ 3 • ContinuousLinearMap.fst ℝ (PDE.Vec d) (PDE.Vec d)).prod
    (r • ContinuousLinearMap.snd ℝ (PDE.Vec d) (PDE.Vec d))

section
variable {d : ℕ}

/-- The linear dilation agrees with the literal coordinate dilation. -/
theorem dilationLinearMap_apply r q :
    dilationLinearMap d r q = dilate r q := rfl

/-- Kinetic dilation has its constant linear differential. -/
theorem hasFDerivAt_dilate r q :
    HasFDerivAt (dilate r) (dilationLinearMap d r) q :=
  (dilationLinearMap d r).hasFDerivAt
end


open MeasureTheory
open scoped MatrixOrder

open Set

/-! # The exact spatial--velocity Jacobian of kinetic dilation -/

/-- Product Lebesgue volume scales by the reciprocal of the kinetic determinant. -/
theorem map_dilate_volume d r (hr : 0 < r) :
    Measure.map (dilate (d := d) r) volume =
      ENNReal.ofReal (r⁻¹ ^ (4 * d)) • volume := by
  rw [Measure.volume_eq_prod]
  change Measure.map (Prod.map (r ^ 3 • ·)
    (r • ·)) (volume.prod volume) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul volume (pow_ne_zero 3 hr.ne'),
    Measure.map_addHaar_smul volume hr.ne',
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp only [Module.finrank_pi, Fintype.card_fin]
  congr 2
  rw [abs_of_pos (inv_pos.mpr (pow_pos (pow_pos hr 3) _)),
    abs_of_pos (inv_pos.mpr (pow_pos hr _)), ← mul_inv, ← pow_mul,
    ← pow_add, inv_pow]
  congr 1
  ring

section
variable {d : ℕ} (q : XV d)

/-- Euclidean coordinates obey the exact anisotropic gauge weights. -/
theorem rho_coordinate_bounds :
    PDE.vecEuclideanNorm q.1 ≤ rho q ^ 3 ∧ PDE.vecEuclideanNorm q.2 ≤ rho q := by
  have hr := rho_nonneg q
  have he : rho q ^ 6 = PDE.vecNormSq q.1 + PDE.vecNormSq q.2 ^ 3 := by
    unfold rho
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul_natCast
      (add_nonneg (PDE.vecNormSq_nonneg _) (pow_nonneg (PDE.vecNormSq_nonneg _) _))]
    norm_num
  constructor
  · apply (sq_le_sq₀ (PDE.vecEuclideanNorm_nonneg _) (pow_nonneg hr _)).mp
    rw [PDE.vecEuclideanNorm_sq, ← pow_mul]
    norm_num only at *
    linarith only [he, pow_nonneg (PDE.vecNormSq_nonneg q.2) 3]
  · apply (pow_le_pow_iff_left₀ (PDE.vecEuclideanNorm_nonneg _) hr
      (by decide : 6 ≠ 0)).mp
    rw [show 6 = 2 * 3 by decide, pow_mul, PDE.vecEuclideanNorm_sq]
    rw [show (2 * 3) = 6 by decide, he]
    exact le_add_of_nonneg_left (PDE.vecNormSq_nonneg q.1)

end

/-- Every closed gauge sublevel is compact in the native finite-dimensional topology. -/
theorem isCompact_rho_sublevel d R :
    IsCompact {q : XV d | rho q ≤ R} := by
  apply Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_rho d) continuous_const)
  exact isBounded_iff_forall_norm_le.2
    ⟨max (R ^ 3) R, fun q hq => by
        have hb := rho_coordinate_bounds q
        exact max_le
          ((PDE.norm_le_vecEuclideanNorm _).trans
            (hb.1.trans ((pow_le_pow_left₀ (rho_nonneg q) hq 3).trans (le_max_left _ _))))
          ((PDE.norm_le_vecEuclideanNorm _).trans (hb.2.trans (hq.trans (le_max_right _ _))))⟩

end HypoellipticAleksandrov.KineticAleksandrov.Counterexample
