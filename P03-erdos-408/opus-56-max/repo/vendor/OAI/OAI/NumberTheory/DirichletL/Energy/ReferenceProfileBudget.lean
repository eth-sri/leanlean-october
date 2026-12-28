module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowControl

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyReferenceProfileBudget

open CenteredMomentEnergyReferenceChild CenteredMomentEnergyReferenceChildProfiles CenteredMomentFiniteProfileExceptional

lemma control_mono {S T }(h:S⊆T)(W):
    sourceControl S W≤sourceControl T W :=Seminorm.le_def.mp (Finset.sup_mono h) W

theorem reference_envelopes (a b)(ha:0<a)
    (S T Slong)(degree n nlong)(Cref Dchild Dref)
    (hCr:0<Cref)(hDc:0<Dchild)(hDr:0<Dref):
    ∃J:ℕ,∃U:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧
      ∀W₁ W₂:𝓢(ℝ,ℂ),∀hs₁:Function.support W₁ ⊆Set.Icc a b,
      ∀hs₂:Function.support W₂ ⊆Set.Icc a b,∀t height:ℝ,0≤height →
      let E:=C*(sourceControl U W₁*sourceControl U W₂)^2*(1+|t|+height)^J;
      (independentProfiles ha W₁ W₂ hs₁ hs₂ t t).control S ^2*(1+|t|+height)^degree≤E ∧
      Cref*Dchild* sourceControl Slong W₂ ^2* sourceControl T W₁ ^2*
        (1+‖t‖)^(2*nlong)*(1+|t|+height)^(degree+2*n)≤E ∧
      Dref* sourceControl Slong W₂ ^2* (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) W₁ ^2*
        (1+‖t‖)^(2*nlong)≤E :=by
  obtain ⟨na,Ta,Ca,hCa,hprof⟩:=independent_profile_control a b ha S
  let U:= Ta∪T ∪Slong ∪{(0,0)}
  let J:=degree+4*na+2*n+2*nlong
  let C:=1+Ca^2*2^(4*na)+Cref*Dchild+Dref
  have hC:0<C:=by positivity
  refine ⟨J,U,C,hC,?_⟩
  intro W₁ W₂ hs₁ hs₂ t height hheight
  dsimp only
  let H:=1+|t|+height
  let A:=sourceControl U W₁*sourceControl U W₂
  have hH:1≤H:=by grind
  have hH0:0≤H:=zero_le_one.trans hH
  have hA:0≤A:=mul_nonneg (sourceControl_nonneg _ _) (sourceControl_nonneg _ _)
  have haU:Ta⊆U:=by grind
  have hTU:T⊆U:=by grind
  have hlU:Slong⊆U:=by grind
  have hm: sourceControl Slong W₂ ^2* sourceControl T W₁ ^2≤A^2:=by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (sourceControl_nonneg _ _) (sourceControl_nonneg _ _))
    simpa only [mul_comm] using mul_le_mul (control_mono hTU W₁) (control_mono hlU W₂)
      (sourceControl_nonneg _ _) (sourceControl_nonneg _ _)
  have he: sourceControl Slong W₂ ^2* (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) W₁ ^2≤A^2:=by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (sourceControl_nonneg _ _) (apply_nonneg _ _))
    simpa only [mul_comm] using mul_le_mul (show (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) W₁≤sourceControl U W₁ from Seminorm.le_def.mp (Finset.le_sup (by grind)) W₁) (control_mono hlU W₂)
      (sourceControl_nonneg _ _) (sourceControl_nonneg _ _)
  have hheightpow:(1+‖t‖)^(2*nlong)≤H^(2*nlong):=by
    apply pow_le_pow_left₀ (by positivity)
    simp only [Real.norm_eq_abs]
    linarith
  have hcm: Cref*Dchild≤C:=by dsimp only [C];nlinarith [pow_nonneg (show (0:ℝ)≤2 by norm_num) (4*na)]
  have hce:Dref≤C:=by dsimp only [C];nlinarith [pow_nonneg (show (0:ℝ)≤2 by norm_num) (4*na)]
  refine ⟨(show (independentProfiles ha W₁ W₂ hs₁ hs₂ t t).control S^2*H^degree≤ Ca^2*2^(4*na) *A^2*H^J by
      have hsq:=pow_le_pow_left₀ (Profiles.control_nonneg _ _) (show (independentProfiles ha W₁ W₂ hs₁ hs₂ t t).control S≤Ca*A*(2*H)^(2*na) by
          apply (hprof W₁ W₂ hs₁ hs₂ t t).trans
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left _ hCa.le
            exact mul_le_mul (control_mono haU W₁) (control_mono haU W₂)
              (sourceControl_nonneg _ _) (sourceControl_nonneg _ _)
          · apply pow_le_pow_left₀ (by positivity)
            simp only [Real.norm_eq_abs]
            linarith
          · positivity
          · positivity) 2
      have hmul:=mul_le_mul_of_nonneg_right hsq (pow_nonneg hH0 degree)
      rw [show (Ca*A*(2*H)^(2*na))^2*H^degree= Ca^2*2^(4*na) *A^2*H^(degree+4*na) by
          rw [mul_pow,mul_pow,←pow_mul,show 2*na *2=4*na by omega,mul_pow,pow_add]
          ring_nf] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hH (by omega)) (by positivity))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      nlinarith) (sq_nonneg A)) (pow_nonneg hH0 J)),?_,?_⟩
  · calc
      _= Cref*Dchild *(sourceControl Slong W₂ ^2* sourceControl T W₁ ^2)*
          ((1+‖t‖)^(2*nlong)*H^(degree+2*n)):=by ring
      _≤C*A^2*(H^(2*nlong)*H^(degree+2*n)):=by gcongr
      _≤C*A^2*H^J:=by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (sq_nonneg A))
        rw [←pow_add]
        exact pow_le_pow_right₀ hH (by omega)
  · calc
      _=Dref*(sourceControl Slong W₂ ^2* (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) W₁ ^2)*(1+‖t‖)^(2*nlong):=by ring
      _≤_:=by gcongr
      _≤C*A^2*H^J:=mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hH (by omega)) (mul_nonneg hC.le (sq_nonneg A))
