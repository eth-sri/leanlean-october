module

public import OAI.NumberTheory.DirichletL.Reflection.KernelGeometry
public import OAI.NumberTheory.DirichletL.Inversion.KernelSourceUniform

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open MeasureTheory FourierBridge InverseKernelSourceUniform

open scoped ContDiff

noncomputable section

def kernelCoordinateWeight (w : ℝ→ℂ) (slope Q t q)  :=
  w (Real.log (q/Q))*logPhase t (slope*Real.log (q/Q))

def kernelDualWeight (windows : Fin 4→ℝ→ℂ) (Qn Qb t n b)  :=
  kernelCoordinateWeight (windows 2) 1 Qn t n * kernelCoordinateWeight (windows 3) 3 Qb t b

section
variable (w : ℝ→ℂ) (slope Q : ℝ)

lemma kernelCoordinateWeight_norm (t q) :
    ‖kernelCoordinateWeight w slope Q t q‖ = ‖w (Real.log (q/Q))‖ := by
  simp only [kernelCoordinateWeight,norm_mul,logPhase_norm,mul_one]

lemma kernelCoordinateWeight_continuous (q) :
    Continuous (fun t => kernelCoordinateWeight w slope Q t q) :=
  (logPhase_continuous_left _).const_mul _

end

lemma kernel_mode_separation (windows) (QK QP Qn Qb k p n b t) :
    ∏ i, windows i (kernelLogCoordinates QK QP Qn Qb k p n b i) *
      logPhase t (kernelSlope i*kernelLogCoordinates QK QP Qn Qb k p n b i) =
    kernelCoordinateWeight (windows 0) (-2) QK t k *
      kernelCoordinateWeight (windows 1) (-2) QP t p * kernelDualWeight windows Qn Qb t n b := by
  simp only [kernelCoordinateWeight,kernelDualWeight,kernelSlope,kernelLogCoordinates,
    Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.prod_univ_zero,mul_one]
  grind

theorem reflected_kernel_uniform_separation (a b) (ha : 0<a)
    (windows) (M : Fin 4→ℝ) (hM : ∀ i, 0≤M i)
    (hwindows : ∀ i y, windows i y≠0 → |y|≤M i)
    (W) (hWsupport : Function.support W ⊆ Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (J) :
    ∃ U degree C₀, 0≤C₀ ∧
      HasCompactSupport U ∧ ContDiff ℝ ∞ U ∧
      ∀ θ C QK QP Qn Qb, 0<C → 0<QK → 0<QP → 0<Qn → 0<Qb →
      let R := kernelCenter C QK QP Qn Qb
      (∀ k p n q, 0<k → 0<p → 0<n → 0<q →
        (∏ i, windows i (kernelLogCoordinates QK QP Qn Qb k p n q i)) *
          CubicReflectionKernel.paperKernel (CompletedGauss.Vstar (CompletedHeight.normTwistedSource W θ))
            (C*n*q^3/(k^2*p^2)) =
        smallScalar R * ∫ t : ℝ,
          kernelCoordinateWeight (windows 0) (-2) QK t k *
            kernelCoordinateWeight (windows 1) (-2) QP t p *
            kernelDualWeight windows Qn Qb t n q * twistedDensity U W θ R t) ∧
      Integrable (fun t => (1+‖t‖)^J*‖twistedDensity U W θ R t‖) ∧
      ∫ t : ℝ, (1+‖t‖)^J*‖twistedDensity U W θ R t‖ ≤ C₀*(1+‖θ‖)^degree ∧
      ∀ t, (1+‖t‖)^J*‖twistedDensity U W θ R t‖ ≤ C₀*(1+‖θ‖)^degree := by
  obtain ⟨U,degree,C₀,hC₀,hUc,hUs,hsep⟩ := show ∃ (U : ℝ → ℂ) (n : ℕ) (C : ℝ), 0 ≤ C ∧ HasCompactSupport U ∧ ContDiff ℝ ∞ U ∧ ∀ θ R : ℝ, 0 < R → (∀ y : Fin 4 → ℝ, (∏ i, windows i (y i)) * CubicReflectionKernel.paperKernel (CompletedGauss.Vstar (CompletedHeight.normTwistedSource W θ)) (R * Real.exp (∑ i, kernelSlope i * y i)) = (smallScalar R : ℂ) * ∫ t : ℝ, (∏ i, windows i (y i) * FourierBridge.logPhase t (kernelSlope i * y i)) * twistedDensity U W θ R t) ∧ Integrable (fun t : ℝ => (1 + ‖t‖)^J * ‖twistedDensity U W θ R t‖) ∧ ∫ t : ℝ, (1 + ‖t‖)^J * ‖twistedDensity U W θ R t‖ ≤ C * (1 + ‖θ‖)^n ∧ ∀ t : ℝ, (1 + ‖t‖)^J * ‖twistedDensity U W θ R t‖ ≤ C * (1 + ‖θ‖)^n by
      obtain ⟨U, orders, C, hC, hUc, hUs, hsep⟩ :=
        source_uniform_separation a b ha windows kernelSlope M hM hwindows J
      let V := CompletedGauss.vstarSchwartz W a b ha hWsupport hW
      have hV := CompletedGauss.Vstar_support W a b hWsupport
      obtain ⟨G, hG, hbound⟩ := CompletedHeight.normTwistedSource_schwartz V a b ha hV
      have hlink (θ : ℝ) : (G θ : ℝ → ℂ) =
          CompletedGauss.Vstar (CompletedHeight.normTwistedSource W θ) := by
        funext x
        rw [hG θ x]
        change FourierBridge.logPhase θ (Real.log x)*(Real.sqrt x *W x) =
          Real.sqrt x *(FourierBridge.logPhase θ (Real.log x)*W x)
        ring
      have hGs (θ : ℝ) : Function.support (G θ : ℝ → ℂ) ⊆ Set.Icc a b := by
        intro x hx
        change G θ x ≠ 0 at hx
        rw [hG θ x] at hx
        exact hV (CompletedHeight.normTwistedSource_support V θ hx)
      obtain ⟨n, D, hD, hpoly⟩ := hbound orders
      refine ⟨U, n, C*D, mul_nonneg hC hD.le, hUc, hUs, ?_⟩
      intro θ R hR
      obtain ⟨heq, hi, hm, hp⟩ := hsep _ (hGs θ) R hR
      rw [show canonicalDensity U (G θ) R = twistedDensity U W θ R by
          unfold canonicalDensity twistedDensity
          rw [hlink θ]] at heq hi hm hp
      rw [hlink θ] at heq
      have hb : C * orders.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G θ) ≤
          C*D * (1+‖θ‖)^n :=
        (mul_le_mul_of_nonneg_left (hpoly θ) hC).trans_eq (by ring)
      exact ⟨heq, hi, hm.trans hb, fun t => (hp t).trans hb⟩
  refine ⟨U,degree,C₀,hC₀,hUc,hUs,?_⟩
  intro θ C QK QP Qn Qb hC hQK hQP hQn hQb
  obtain ⟨he,hi,hm,hp⟩ := hsep θ _ (show 0<kernelCenter C QK QP Qn Qb by
      unfold kernelCenter
      positivity)
  refine ⟨?_,hi,hm,hp⟩
  intro k p n q hk hp hn hq
  rw [show C*n*q^3/(k^2*p^2) = kernelCenter C QK QP Qn Qb * Real.exp (∑ i, kernelSlope i * kernelLogCoordinates QK QP Qn Qb k p n q i) by
      rw [show Real.exp (∑ i, kernelSlope i * kernelLogCoordinates QK QP Qn Qb k p n q i) = n/Qn *(q/Qb)^3/((k/QK)^2*(p/QP)^2) by
          simp only [kernelSlope,kernelLogCoordinates,Fin.sum_univ_succ,Fin.isValue,
            Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero,one_mul]
          rw [show -2*Real.log (k/QK)+(-2*Real.log (p/QP)+(Real.log (n/Qn)+3*Real.log (q/Qb))) =
            -(2*Real.log (k/QK)) + -(2*Real.log (p/QP)) + Real.log (n/Qn) + 3*Real.log (q/Qb) by ring]
          simp only [Real.exp_add,Real.exp_neg]
          rw [show (2:ℝ)=(2:ℕ) by norm_num,show 3=((3:ℕ):ℝ) by norm_num,
            Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_nat_mul,
            Real.exp_log (div_pos hk hQK),Real.exp_log (div_pos hp hQP),
            Real.exp_log (div_pos hn hQn),Real.exp_log (div_pos hq hQb)]
          ring]
      unfold kernelCenter
      field_simp, he]
  grind [kernel_mode_separation]
