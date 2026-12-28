module

public import OAI.NumberTheory.DirichletL.Reflection.UniformTail
public import OAI.NumberTheory.DirichletL.Reflection.TruncatedSource

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedDyadic CanonicalQuadraticSieve

open scoped Classical

noncomputable section

universe u v

variable {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ] {a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ)

section
variable (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))

def familyRawScale (X QK QP)  :=
  actualKernelCoefficient F s 0 X/(QK^2*QP^2)

lemma familyRawScale_pos (hc : c≠0)
    (X QK QP) (hX : 0<X) (hQK : 0<QK) (hQP : 0<QP) : 0<familyRawScale F s X QK QP :=
  div_pos (actualKernelCoefficient_pos F s hc 0 X hX) (mul_pos (sq_pos_of_pos hQK) (sq_pos_of_pos hQP))

end

variable (K : Ideal Eis) (hK : Admissible K) (S : PrimeFamily σ)

section
variable (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))

lemma literalRawScale_reflected (X) :
    literalRawScale (F.reflected K hK S) s X=
      actualKernelCoefficient F s 0 X/(Ideal.absNorm K ^2* Ideal.absNorm (∏ i,S.ideal i) ^2) := by
  have hh := actual_theta_kernel_argument F K hK S s 0 X 1 1
  simpa only [map_one,Nat.cast_one,one_pow,mul_one,ramifiedScale,pow_zero,literalRawScale] using hh

lemma familyRawScale_le_literal (hc : c≠0)
    (X QK QP : ℝ) (hX : 0<X)
    (hKr : (Ideal.absNorm K:ℝ)≤QK) (hPr : (Ideal.absNorm (∏ i,S.ideal i):ℝ)≤QP) :
    familyRawScale F s X QK QP≤literalRawScale (F.reflected K hK S) s X := by
  rw [literalRawScale_reflected]
  have hk : (0:ℝ)<Ideal.absNorm K := by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hK.1)
  have hp : (0:ℝ)<Ideal.absNorm (∏ i,S.ideal i) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (S.ideal i))))
  apply div_le_div_of_nonneg_left (actualKernelCoefficient_pos F s hc 0 X hX).le (by positivity)
  exact mul_le_mul (pow_le_pow_left₀ hk.le hKr 2) (pow_le_pow_left₀ hp.le hPr 2) (sq_nonneg _) (sq_nonneg _)

end

lemma reflected_norm_le_centers (QK QP : ℝ) (hKr : (Ideal.absNorm K:ℝ)≤QK)
    (hPr : (Ideal.absNorm (∏ i,S.ideal i):ℝ)≤QP) :
    Ideal.absNorm (∏ i,(F.reflected K hK S).ideal i) ≤
      Ideal.absNorm (∏ i,F.ideal i) *QK*QP := by
  rw [F.reflected_product]
  simp only [map_mul,Nat.cast_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hKr (Nat.cast_nonneg _)) hPr
    (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
