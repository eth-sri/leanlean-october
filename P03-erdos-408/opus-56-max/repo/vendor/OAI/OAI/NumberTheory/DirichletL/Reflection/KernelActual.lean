module

public import OAI.NumberTheory.DirichletL.Reflection.KernelSource
public import OAI.NumberTheory.DirichletL.Descent.ReflectedDual

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedDyadic ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve

noncomputable section

variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

lemma fixedKernelCoefficient_pos (X tau r) (C D1 D2)
    (hX : 0<X) (htau : 0<tau) (hr : 0<r) (hC : C≠0) (hD1 : D1≠0) (hD2 : D2≠0) :
    0<fixedKernelCoefficient X tau r C D1 D2 := by
  have hn (I : Ideal Eis) (hI : I≠0) : 0<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hCn := hn C hC
  have h1 := hn D1 hD1
  have h2 := hn D2 hD2
  unfold fixedKernelCoefficient
  positivity

variable (F : PrimeFamily φ)

section
variable (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))

def actualKernelCoefficient (m) (X)  :=
  fixedKernelCoefficient X (sourceCuspScale s.index) (ramifiedScale 1 completedRamifiedStep m)
    (Ideal.span {c}* ∏ i, F.ideal i) 1 1

lemma actualKernelCoefficient_pos
    (hc : c≠0) (m) (X) (hX : 0<X) : 0<actualKernelCoefficient F s m X := by
  apply fixedKernelCoefficient_pos _ _ _ _ _ _ hX (sourceCuspScale_pos _)
    (ramifiedScale_pos _ _ (by norm_num) (lt_trans zero_lt_one completedRamifiedStep_gt_one) _) _ one_ne_zero one_ne_zero
  apply mul_ne_zero
  · exact Ideal.span_singleton_eq_bot.not.mpr hc
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (F.ideal i))

end

variable (K : Ideal Eis) (hK : Admissible K) (S : PrimeFamily σ)

theorem actual_theta_kernel_argument (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (m : ℕ) (X) (n b : Ideal Eis) :
    X/(27* sourceCuspScale s.index ^2*
      (Ideal.absNorm (Ideal.span {c*∏ i, (F.reflected K hK S).generator i}):ℝ)^2) *
      ramifiedScale 1 completedRamifiedStep m ^3*(Ideal.absNorm n:ℝ)*(Ideal.absNorm b:ℝ)^3 =
    actualKernelCoefficient F s m X*(Ideal.absNorm n:ℝ)*(Ideal.absNorm b:ℝ)^3/
      ((Ideal.absNorm K:ℝ)^2*(Ideal.absNorm (∏ i, S.ideal i):ℝ)^2) := by
  simpa only [one_mul,actualKernelCoefficient] using show X/(27* sourceCuspScale s.index ^2*(Ideal.absNorm (Ideal.span {c*∏ i, (F.reflected K hK S).generator i}):ℝ)^2) * ramifiedScale 1 completedRamifiedStep m ^3*(Ideal.absNorm (1*n):ℝ)*(Ideal.absNorm (1*b):ℝ)^3 = fixedKernelCoefficient X (sourceCuspScale s.index) (ramifiedScale 1 completedRamifiedStep m) (Ideal.span {c}* ∏ i, F.ideal i) 1 1 * (Ideal.absNorm n:ℝ)*(Ideal.absNorm b:ℝ)^3 / ((Ideal.absNorm K:ℝ)^2*(Ideal.absNorm (∏ i, S.ideal i):ℝ)^2) by
      rw [reflected_conductor_norm]
      simp only [fixedKernelCoefficient,map_mul,Nat.cast_mul,mul_pow,div_eq_mul_inv,mul_inv_rev]
      ring

variable (jF : φ→ℕ) (D : ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c≠0) (u : Eisˣ) (m : ℕ) (n b : Ideal Eis) (windows : Fin 4→ℝ→ℂ) (QK QP Qn Qb : ℝ) (W : ℝ→ℂ) (θ X : ℝ)

def actualKernelSourceTerm  :=
  actualMixedCoefficient F K hK S jF D s hc u m n b *
    ((∏ i, windows i (kernelLogCoordinates QK QP Qn Qb (Ideal.absNorm K)
      (Ideal.absNorm (∏ i, S.ideal i)) (Ideal.absNorm n) (Ideal.absNorm b) i)) /
      (ramifiedScale 1 completedRamifiedStep m*Real.sqrt (Ideal.absNorm n)* Ideal.absNorm b :ℝ) *
      CubicReflectionKernel.paperKernel (Vstar (CompletedHeight.normTwistedSource W θ))
        (X/(27* sourceCuspScale s.index ^2*
          Ideal.absNorm (Ideal.span {c*∏ i, (F.reflected K hK S).generator i}) ^2) *
          ramifiedScale 1 completedRamifiedStep m ^3* Ideal.absNorm n * Ideal.absNorm b ^3))

theorem actualKernelSourceTerm_numeric :
    actualKernelSourceTerm F K hK S jF D s hc u m n b windows QK QP Qn Qb W θ X =
    actualMixedCoefficient F K hK S jF D s hc u m n b *
      ((∏ i, windows i (kernelLogCoordinates QK QP Qn Qb (Ideal.absNorm K)
        (Ideal.absNorm (∏ i, S.ideal i)) (Ideal.absNorm n) (Ideal.absNorm b) i)) /
        (ramifiedScale 1 completedRamifiedStep m*Real.sqrt (Ideal.absNorm n)* Ideal.absNorm b :ℝ) *
        CubicReflectionKernel.paperKernel (Vstar (CompletedHeight.normTwistedSource W θ))
          (actualKernelCoefficient F s m X* Ideal.absNorm n * Ideal.absNorm b ^3/
            (Ideal.absNorm K ^2* Ideal.absNorm (∏ i, S.ideal i) ^2))) := by
  unfold actualKernelSourceTerm
  rw [actual_theta_kernel_argument]
