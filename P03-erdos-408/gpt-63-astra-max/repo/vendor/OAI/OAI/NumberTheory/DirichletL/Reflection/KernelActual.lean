module

public import OAI.NumberTheory.DirichletL.Reflection.KernelIntegral

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical ContDiff
open MeasureTheory InverseKernelSourceUniform
universe u

theorem reflected_finite_source_uniform
    (a b : ℝ) (ha : 0<a) (windows : Fin 4→ℝ→ℂ) (M : Fin 4→ℝ)
    (hM : ∀ i, 0≤M i) (hwindows : ∀ i y, windows i y≠0 → |y|≤M i)
    (W : ℝ→ℂ) (hWsupport : Function.support W ⊆ Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (J : ℕ) :
    ∃ (U : ℝ→ℂ) (degree : ℕ) (C₀ : ℝ), 0≤C₀ ∧
      HasCompactSupport U ∧ ContDiff ℝ ∞ U ∧
      ∀ θ C QK QP Qn Qb r : ℝ, 0<C → 0<QK → 0<QP → 0<Qn → 0<Qb → 0<r →
      let R := kernelCenter C QK QP Qn Qb
      (∀ {κ : Type u} (source : Finset κ) (coeff : κ→ℂ) (k p n q : κ→ℝ),
        (∀ j ∈ source, 0<k j ∧ 0<p j ∧ 0<n j ∧ 0<q j) →
        (∑ j ∈ source, coeff j *
          ((∏ i, windows i (kernelLogCoordinates QK QP Qn Qb (k j) (p j) (n j) (q j) i)) /
            ((r*Real.sqrt (n j)*q j:ℝ):ℂ) *
            CubicReflectionKernel.paperKernel (CompletedGauss.Vstar <| CompletedHeight.normTwistedSource W θ)
              (C*n j*q j^3/(k j^2*p j^2)))) =
        ((Real.exp (M 2/2+M 3)/(r*Real.sqrt Qn*Qb)*smallScalar R:ℝ):ℂ)*
          ∫ t : ℝ, twistedDensity U W θ R t *
            ∑ j ∈ source, coeff j *
              (kernelCoordinateWeight (reciprocalKernelWindows windows M 0) (-2) QK t (k j)*
                kernelCoordinateWeight (reciprocalKernelWindows windows M 1) (-2) QP t (p j)*
                kernelDualWeight (reciprocalKernelWindows windows M) Qn Qb t (n j) (q j))) ∧
      Integrable (twistedDensity U W θ R) ∧
      Integrable (fun t : ℝ => (1+‖t‖)^J*‖twistedDensity U W θ R t‖) ∧
      (∫ t : ℝ, (1+‖t‖)^J*‖twistedDensity U W θ R t‖) ≤ C₀*(1+‖θ‖)^degree ∧
      (∀ t : ℝ, (1+‖t‖)^J*‖twistedDensity U W θ R t‖ ≤ C₀*(1+‖θ‖)^degree) := by
  obtain ⟨U,degree,C₀,hC₀,hUc,hUs,hsep⟩ := reflected_kernel_uniform_separation
    a b ha (reciprocalKernelWindows windows M) M hM
      (reciprocalKernelWindows_support windows M hwindows) W hWsupport hW J
  refine ⟨U,degree,C₀,hC₀,hUc,hUs,?_⟩
  intro θ C QK QP Qn Qb r hC hQK hQP hQn hQb hr
  obtain ⟨he,hi,hm,hp⟩ := hsep θ C QK QP Qn Qb hC hQK hQP hQn hQb
  have hdi := reflected_density_integrable U W hUs.continuous.measurable
    a b ha hWsupport hW θ _ (by unfold kernelCenter; positivity) J hi
  refine ⟨?_,hdi,hi,hm,hp⟩
  intro κ source coeff k p n q hn
  apply kernel_finite_contraction source coeff _ _ hdi _
    (reciprocalKernelWindows windows M) QK QP Qn Qb k p n q
  intro j hj
  rw [reciprocal_source_window_identity windows M QK QP Qn Qb
    (k j) (p j) (n j) (q j) r hQn hQb (hn j hj).2.2.1 (hn j hj).2.2.2 hr,
    mul_assoc,he (k j) (p j) (n j) (q j) (hn j hj).1 (hn j hj).2.1 (hn j hj).2.2.1 (hn j hj).2.2.2,
    Complex.ofReal_mul]
  ring

end
open scoped Classical
open CompletedDyadic CubicEisenstein CompletedGauss CanonicalQuadraticSieve
variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

lemma fixedKernelCoefficient_pos (X tau r : ℝ) (C D1 D2 : EisIdeal)
    (hX : 0<X) (htau : 0<tau) (hr : 0<r) (hC : C≠0) (hD1 : D1≠0) (hD2 : D2≠0) :
    0<fixedKernelCoefficient X tau r C D1 D2 := by
  have hn (I : EisIdeal) (hI : I≠0) : (0:ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hCn := hn C hC
  have h1 := hn D1 hD1
  have h2 := hn D2 hD2
  unfold fixedKernelCoefficient
  positivity

variable (F : PrimeFamily φ)

section
variable (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0) (m : ℕ)
  (X : ℝ)

def actualKernelCoefficient : ℝ :=
  fixedKernelCoefficient X (sourceCuspScale s.index) (ramifiedScale 1 completedRamifiedStep m)
    (⟮c⟯*(∏ i, F.ideal i)) 1 1

include hc in
lemma actualKernelCoefficient_pos (hX : 0<X) : 0<actualKernelCoefficient F s m X := by
  apply fixedKernelCoefficient_pos _ _ _ _ _ _ hX (sourceCuspScale_pos _)
    (ramifiedScale_pos _ _ (by norm_num) (lt_trans zero_lt_one completedRamifiedStep_gt_one) _) _ one_ne_zero one_ne_zero
  apply mul_ne_zero
  · exact Ideal.span_singleton_eq_bot.not.mpr hc
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne <| F.ideal i

end

variable (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ)

theorem actual_theta_kernel_argument (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (m : ℕ) (X : ℝ) (n b : EisIdeal) :
    X/(27*sourceCuspScale s.index^2*
      𝒩 ⟮c*∏ i, (F.reflected K hK S).generator i⟯^2)*
      ramifiedScale 1 completedRamifiedStep m^3*𝒩 n*𝒩 b^3 =
    actualKernelCoefficient F s m X*𝒩 n*𝒩 b^3/
      (𝒩 K^2*𝒩 (∏ i, S.ideal i)^2) := by
  simpa only [one_mul,actualKernelCoefficient] using source_kernel_argument_factor F K hK S c
    X (sourceCuspScale s.index) (ramifiedScale 1 completedRamifiedStep m) 1 1 n b

variable (jF : φ→ℕ) (D : ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0) (u : Eisˣ)
  (m : ℕ) (n b : EisIdeal) (windows : Fin 4→ℝ→ℂ) (QK QP Qn Qb : ℝ) (W : ℝ→ℂ) (θ X : ℝ)

def actualKernelSourceTerm : ℂ :=
  actualMixedCoefficient F K hK S jF D s hc u m n b *
    ((∏ i, windows i (kernelLogCoordinates QK QP Qn Qb 𝒩 K
      𝒩 (∏ i, S.ideal i) 𝒩 n 𝒩 b i)) /
      ((ramifiedScale 1 completedRamifiedStep m*Real.sqrt 𝒩 n*𝒩 b:ℝ):ℂ) *
      CubicReflectionKernel.paperKernel (Vstar <| CompletedHeight.normTwistedSource W θ)
        (X/(27*sourceCuspScale s.index^2*
          𝒩 ⟮c*∏ i, (F.reflected K hK S).generator i⟯^2)*
          ramifiedScale 1 completedRamifiedStep m^3*𝒩 n*𝒩 b^3))

theorem actualKernelSourceTerm_numeric :
    actualKernelSourceTerm F K hK S jF D s hc u m n b windows QK QP Qn Qb W θ X =
    actualMixedCoefficient F K hK S jF D s hc u m n b *
      ((∏ i, windows i (kernelLogCoordinates QK QP Qn Qb 𝒩 K
        𝒩 (∏ i, S.ideal i) 𝒩 n 𝒩 b i)) /
        ((ramifiedScale 1 completedRamifiedStep m*Real.sqrt 𝒩 n*𝒩 b:ℝ):ℂ) *
        CubicReflectionKernel.paperKernel (Vstar <| CompletedHeight.normTwistedSource W θ)
          (actualKernelCoefficient F s m X*𝒩 n*𝒩 b^3/
            (𝒩 K^2*𝒩 (∏ i, S.ideal i)^2))) := by
  unfold actualKernelSourceTerm
  rw [actual_theta_kernel_argument]

end OAI.SevenEighths.InverseReflectedPhase
