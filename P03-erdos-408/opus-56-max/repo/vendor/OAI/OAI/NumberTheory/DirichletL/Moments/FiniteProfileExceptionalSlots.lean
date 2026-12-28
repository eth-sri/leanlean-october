module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalCapped

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFiniteProfileExceptional

open HeckeFamily CenteredMomentHeckeSlots ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

theorem capped_slots_source_control
    (a b ε B : ℝ) (ha : 0<a) (hb : 0≤b) (hε : 0<ε) (hB : 0≤B) :
    ∃J : ℕ, ∃ R : Finset (ℕ×ℕ), (0,0)∈R ∧
      ∀Q : Ideal O,Q≠0 → ∃C : ℝ,0<C ∧
      ∀W₁ W₂ : 𝓢(ℝ,ℂ), Function.support W₁ ⊆Set.Icc a b →
      Function.support W₂ ⊆Set.Icc a b →
      ∀(ι : Type*) [Fintype ι],∀Z : ℝ,1≤Z →
      ∀(η : Character)(m A z : O),m≠0 → A≠0 → z≠0 → goodLambda∣m → 2 ∣m →
      HeckeRowClosure.rowConductorBound η m 1 (A*z) ≤Z^B →
      CenteredExceptionalProfile.FixedInducingRow η Q m A z →
      ∀(S : ι→Finset (Ideal O))(β : ι→Ideal O→ℂ)(P b M : ι→ℝ),
      (∀i,0<P i) → (∀i,0≤b i) → (∀i,0≤M i) →
      (∀i,∀I∈S i,‖β i I‖≤M i) →
      (∀i,∀I∈S i,β i I≠0 → Ideal.absNorm I ≤b i*P i) →
      ∀t X₁ X₂ Y₁ Y₂ T L : ℝ,0<L → L≤X₁ → L≤X₂ → L≤Y₁ → L≤Y₂ →
      X₁*X₂=T → Y₁*Y₂=T →
      ‖centeredSlotRow η m A z W₁ W₂ S β P t X₁ X₂ Y₁ Y₂ T‖≤
        C*(sourceControl R W₁*sourceControl R W₂)*Z^ε*(1+‖t‖)^J*(∏i,128*b i*M i)*(Real.sqrt (T*∏i,P i)/max 1 L) := by
  obtain ⟨J,R,hR,hJ⟩ := show ∃ J : ℕ, ∃ S : Finset (ℕ×ℕ), (0,0)∈S ∧ ∀ Q : Ideal OAI.SevenEighths.HeckeFamily.O, Q≠0 → ∃ C : ℝ, 0<C ∧ ∀ W₁ W₂ : 𝓢(ℝ,ℂ), Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b → Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b → ∀ Z : ℝ, 1≤Z → ∀ (η : Character) (m A₀ z : OAI.SevenEighths.HeckeFamily.O), m ≠ 0 → A₀ ≠ 0 → z ≠ 0 → ConcretePrimeRowBridge.goodLambda ∣ m → (2:OAI.SevenEighths.HeckeFamily.O) ∣ m → (HeckeRowClosure.rowConductorBound η m 1 (A₀*z):ℝ) ≤ Z^B → CenteredExceptionalProfile.FixedInducingRow η Q m A₀ z → ∀ t X₁ X₂ Y₁ Y₂ T L : ℝ, 0 < L → L ≤ X₁ → L ≤ X₂ → L ≤ Y₁ → L ≤ Y₂ → X₁*X₂=T → Y₁*Y₂=T → ‖(Real.sqrt T:ℂ)⁻¹ * (OAI.SevenEighths.CenteredMomentHeckeHeight.rowTwistedSum η m A₀ z W₁ t X₁*OAI.SevenEighths.CenteredMomentHeckeHeight.rowTwistedSum η m A₀ z W₂ t X₂- OAI.SevenEighths.CenteredMomentHeckeHeight.rowTwistedSum η m A₀ z W₁ t Y₁*OAI.SevenEighths.CenteredMomentHeckeHeight.rowTwistedSum η m A₀ z W₂ t Y₂)‖ ≤ C*(sourceControl S W₁*sourceControl S W₂)*Z^ε*(1+‖t‖)^J*(Real.sqrt T/max 1 L) by
      obtain ⟨J,S,hS,hJ⟩ := show ∃ J : ℕ, ∃ S : Finset (ℕ×ℕ), (0,0)∈S ∧ ∀ Q : Ideal OAI.SevenEighths.HeckeFamily.O, Q≠0 → ∃ C : ℝ, 0<C ∧ ∀ W₁ W₂ : 𝓢(ℝ,ℂ), Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b → Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b → ∀ Z : ℝ, 1≤Z → ∀ (η : Character) (m A₀ z : OAI.SevenEighths.HeckeFamily.O), m ≠ 0 → A₀ ≠ 0 → z ≠ 0 → ConcretePrimeRowBridge.goodLambda ∣ m → (2:OAI.SevenEighths.HeckeFamily.O) ∣ m → (HeckeRowClosure.rowConductorBound η m 1 (A₀*z):ℝ) ≤ Z^B → CenteredExceptionalProfile.FixedInducingRow η Q m A₀ z → ∀ t X₁ X₂ Y₁ Y₂ T L : ℝ, 0 < L → L ≤ X₁ → L ≤ X₂ → L ≤ Y₁ → L ≤ Y₂ → X₁*X₂=T → Y₁*Y₂=T → ‖(Real.sqrt T:ℂ)⁻¹ * (OAI.SevenEighths.CenteredMomentHeckeHeight.rowTwistedSum η m A₀ z W₁ t X₁*OAI.SevenEighths.CenteredMomentHeckeHeight.rowTwistedSum η m A₀ z W₂ t X₂- OAI.SevenEighths.CenteredMomentHeckeHeight.rowTwistedSum η m A₀ z W₁ t Y₁*OAI.SevenEighths.CenteredMomentHeckeHeight.rowTwistedSum η m A₀ z W₂ t Y₂)‖ ≤ C*(sourceControl S W₁*sourceControl S W₂)*Z^ε*(1+‖t‖)^J*(Real.sqrt T/L) by
          obtain ⟨J,S,hS,hJ⟩ := show ∃ J : ℕ, ∃ S : Finset (ℕ×ℕ), (0,0)∈S ∧ ∀ Q : Ideal OAI.SevenEighths.HeckeFamily.O, Q≠0 → ∃ C : ℝ, 0<C ∧ ∀ W₁ W₂ : 𝓢(ℝ,ℂ), Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b → Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b → ∀ Z : ℝ, 1≤Z → ∀ η χ ψ : Character, (Ideal.absNorm χ.modulus:ℝ)≤Z^B → Q≤ψ.modulus → CenteredExceptionalProfile.InducedBy χ ψ → ∀ m A z : OAI.SevenEighths.HeckeFamily.O, ConcretePrimeRowBridge.goodLambda∣m → (2:OAI.SevenEighths.HeckeFamily.O)∣m → (∀ n,elementCoeff χ n=CanonicalRowCompletion.rowTwist (HeckeRowClosure.elementHom η) m 1 (A*z) n) → ∀ t X₁ X₂ Y₁ Y₂ T L : ℝ, 0<L → L≤X₁ → L≤X₂ → L≤Y₁ → L≤Y₂ → X₁*X₂=T → Y₁*Y₂=T → ‖(Real.sqrt T:ℂ)⁻¹*(OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₁ t X₁*OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₂ t X₂- OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₁ t Y₁*OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₂ t Y₂)‖ ≤ C*(sourceControl S W₁*sourceControl S W₂)*Z^ε*(1+‖t‖)^J*(Real.sqrt T/L) by
              obtain ⟨J,S,hS,hunit⟩ := show ∃ J : ℕ, ∃ S : Finset (ℕ×ℕ), (0,0)∈S ∧ ∀ Q : Ideal OAI.SevenEighths.HeckeFamily.O, Q≠0 → ∃ C : ℝ, 0<C ∧ ∀ W₁ W₂ : 𝓢(ℝ,ℂ), Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b → Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b → S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁≤1 → S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂≤1 → ∀ Z : ℝ, 1≤Z → ∀ η χ ψ : Character, (Ideal.absNorm χ.modulus:ℝ)≤Z^B → Q≤ψ.modulus → CenteredExceptionalProfile.InducedBy χ ψ → ∀ m A z : OAI.SevenEighths.HeckeFamily.O, ConcretePrimeRowBridge.goodLambda∣m → (2:OAI.SevenEighths.HeckeFamily.O)∣m → (∀ n,elementCoeff χ n=CanonicalRowCompletion.rowTwist (HeckeRowClosure.elementHom η) m 1 (A*z) n) → ∀ t X₁ X₂ Y₁ Y₂ T L : ℝ, 0<L → L≤X₁ → L≤X₂ → L≤Y₁ → L≤Y₂ → X₁*X₂=T → Y₁*Y₂=T → ‖(Real.sqrt T:ℂ)⁻¹*(OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₁ t X₁*OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₂ t X₂- OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₁ t Y₁*OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₂ t Y₂)‖ ≤ C*Z^ε*(1+‖t‖)^J*(Real.sqrt T/L) by
                  obtain ⟨J,S,hS,hvol⟩ := show ∃ n : ℕ, ∃ S : Finset (ℕ × ℕ), (0,0) ∈ S ∧ ∀ Q : Ideal OAI.SevenEighths.HeckeFamily.O, ∃ C : ℝ, 0 < C ∧ ∀ W : 𝓢(ℝ,ℂ), ∀ hs : Function.support (W:ℝ→ℂ) ⊆ Set.Icc a b, ∀ Z : ℝ, 1 ≤ Z → ∀ χ : Character, (Ideal.absNorm χ.modulus : ℝ) ≤ Z^B → ∀ t : ℝ, OAI.SevenEighths.CenteredMomentHeckeCancellation.volumeControl Q χ (OAI.SevenEighths.CenteredMomentLattice.normPowerProfile W a b ha hs (W.smooth ⊤) t) ≤ C * S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * Z^ε * (1+‖t‖)^n by
                      obtain ⟨n,T,C,hC,hprofile⟩ := normPowerProfile_source_control a b ha OAI.QuadraticInitialBound.pvSeminorms
                      obtain ⟨D,hD,hdiv⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 1 ≤ Z → ∀ R : Ideal OAI.SevenEighths.HeckeFamily.O, R ≠ 0 → (Ideal.absNorm R : ℝ) ≤ Z ^ B → ((OAI.IdealMobiusDivisorSum.idealDivisors R).card : ℝ) ≤ C * Z ^ ε by
                          let δ := ε / (B + 1)
                          have hden : 0 < B + 1 := by linarith
                          have hδ := div_pos hε hden
                          obtain ⟨C, hC, hcount⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
                          refine ⟨C, hC, ?_⟩
                          intro Z hZ R hR hnorm
                          calc
                            _ ≤ _ := hcount R hR
                            _ ≤ _ := mul_le_mul_of_nonneg_left
                              (Real.rpow_le_rpow (by positivity) hnorm hδ.le) hC.le
                            _ = _ := by rw [← Real.rpow_mul (by linarith)]
                            _ ≤ _ := mul_le_mul_of_nonneg_left
                              (Real.rpow_le_rpow_of_exponent_le hZ (by
                                  rw [← mul_div_assoc]
                                  apply (div_le_iff₀ hden).mpr
                                  nlinarith)) hC.le
                      let S := insert (0,0) T
                      refine ⟨n,S,by grind,?_⟩
                      intro Q
                      let mass : ℝ := Nat.card (OAI.SevenEighths.HeckeFamily.O ⧸ Ideal.span {OAI.SevenEighths.CenteredMomentHeckeVolume.fixedPeriod Q})
                      let A := D*mass*OAI.QuadraticInitialBound.pvConstant*C
                      have hpv := OAI.QuadraticInitialBound.pvConstant_pos
                      refine ⟨1+A,by positivity,?_⟩
                      intro W hs Z hZ χ hnorm t
                      calc
                        _ ≤ _ := show OAI.SevenEighths.CenteredMomentHeckeCancellation.volumeControl Q χ (OAI.SevenEighths.CenteredMomentLattice.normPowerProfile W a b ha hs (W.smooth ⊤) t) ≤ D*Z^ε *(mass*(OAI.QuadraticInitialBound.pvConstant*(C*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W*(1+‖t‖)^n))) by
                            unfold OAI.SevenEighths.CenteredMomentHeckeCancellation.volumeControl OAI.QuadraticInitialBound.pvControl
                            rw [mul_assoc]
                            apply mul_le_mul (hdiv Z hZ χ.modulus χ.modulus_ne_bot hnorm)
                              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hprofile W hs t).trans
                                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show T.sup (schwartzSeminormFamily ℝ ℝ ℂ) W ≤ S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W by
                                        apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
                                        intro z hz
                                        exact Seminorm.le_finset_sup_apply (Finset.mem_insert_of_mem hz)) hC.le) (by positivity))) OAI.QuadraticInitialBound.pvConstant_pos.le) (Nat.cast_nonneg _))
                            · positivity
                            positivity
                        _ = A*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W*Z^ε*(1+‖t‖)^n := by ring
                        _ ≤ _ := by
                          gcongr
                          linarith
                  refine ⟨J,S,hS,?_⟩
                  intro Q hQ
                  obtain ⟨D,hD,hDvol⟩ := hvol Q
                  let V := 128*(b+b)
                  refine ⟨1+8*D*V,by positivity,?_⟩
                  intro W₁ W₂ hs₁ hs₂ hS₁ hS₂ Z hZ η χ ψ hnorm hQψ hind m A z hml hm2 hrow
                    t X₁ X₂ Y₁ Y₂ T L hL hX₁ hX₂ hY₁ hY₂ hpX hpY
                  have hbound₁ (y:ℝ) : ‖W₁ y‖≤1 :=
                    (SchwartzMap.norm_le_seminorm ℝ W₁ y).trans
                      ((Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ ℝ ℂ) hS).trans hS₁)
                  have hbound₂ (y:ℝ) : ‖W₂ y‖≤1 :=
                    (SchwartzMap.norm_le_seminorm ℝ W₂ y).trans
                      ((Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ ℝ ℂ) hS).trans hS₂)
                  have herr (W:𝓢(ℝ,ℂ)) (hs:Function.support W⊆Set.Icc a b)
                      (hS':S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W≤1) :
                      OAI.SevenEighths.CenteredMomentHeckeCancellation.volumeControl Q χ (OAI.SevenEighths.CenteredMomentLattice.normPowerProfile W a b ha hs (W.smooth ⊤) t) ≤
                        D*Z^ε*(1+‖t‖)^J := by
                    apply (hDvol W hs Z hZ χ hnorm t).trans
                    simpa  using
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hS' hD.le) (Real.rpow_nonneg (by linarith) _))
                        (by positivity)
                  have hE := add_le_add (herr W₁ hs₁ hS₁) (herr W₂ hs₂ hS₂)
                  calc
                    _ ≤ _ := CenteredMoment.normalized_centered_saving _ T L V _ (hpX ▸ mul_pos (hL.trans_le hX₁) (hL.trans_le hX₂)) (by
                          simpa  using OAI.SevenEighths.CenteredMomentHeckeTwist.actual_twisted_rectangle_saving η χ ψ Q hQ hQψ hind m A z hml hm2 hrow
                                W₁ W₂ a b a b 1 1 ha ha hb hb zero_le_one zero_le_one hs₁ hs₂
                                (W₁.smooth ⊤) (W₂.smooth ⊤) hbound₁ hbound₂
                                t X₁ X₂ Y₁ Y₂ T L hL hX₁ hX₂ hY₁ hY₂ hpX hpY)
                    _ ≤ 4*(D*Z^ε*(1+‖t‖)^J+D*Z^ε*(1+‖t‖)^J)*V*(Real.sqrt T/L) := by
                      gcongr
                    _ = 8*D*V *Z^ε*(1+‖t‖)^J*(Real.sqrt T/L) := by ring
                    _ ≤ (1+8*D*V)*Z^ε*(1+‖t‖)^J*(Real.sqrt T/L) := by
                      gcongr
                      linarith
              refine ⟨J,S,hS,?_⟩
              intro Q hQ
              obtain ⟨C,hC,hbound⟩ := hunit Q hQ
              refine ⟨C,hC,?_⟩
              intro W₁ W₂ hs₁ hs₂ Z hZ η χ ψ hnorm hQψ hind m A z hml hm2 hrow
                t X₁ X₂ Y₁ Y₂ T L hL hX₁ hX₂ hY₁ hY₂ hpX hpY
              rw [show (Real.sqrt T:ℂ)⁻¹*(OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₁ t X₁*OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₂ t X₂- OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₁ t Y₁*OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ W₂ t Y₂) = (sourceControl S W₁*sourceControl S W₂:ℝ)* ((Real.sqrt T:ℂ)⁻¹*(OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ (normalizedProfile S W₁) t X₁* OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ (normalizedProfile S W₂) t X₂- OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ (normalizedProfile S W₁) t Y₁* OAI.SevenEighths.CenteredMomentHeckeTwist.twistedIdealSum χ (normalizedProfile S W₂) t Y₂)) by
                  rw [twistedIdealSum_normalized S hS χ W₁ t X₁,
                    twistedIdealSum_normalized S hS χ W₂ t X₂,
                    twistedIdealSum_normalized S hS χ W₁ t Y₁,
                    twistedIdealSum_normalized S hS χ W₂ t Y₂]
                  push_cast
                  ring,norm_mul,Complex.norm_real,Real.norm_of_nonneg
                (mul_nonneg (sourceControl_nonneg S W₁) (sourceControl_nonneg S W₂))]
              exact (mul_le_mul_of_nonneg_left (hbound (normalizedProfile S W₁) (normalizedProfile S W₂)
                    ((normalizedProfile_support S W₁).trans hs₁)
                    ((normalizedProfile_support S W₂).trans hs₂)
                    (normalizedProfile_control S W₁) (normalizedProfile_control S W₂)
                    Z hZ η χ ψ hnorm hQψ hind m A z hml hm2 hrow
                    t X₁ X₂ Y₁ Y₂ T L hL hX₁ hX₂ hY₁ hY₂ hpX hpY)
                (mul_nonneg (sourceControl_nonneg S W₁) (sourceControl_nonneg S W₂))).trans_eq (by ring)
          refine ⟨J,S,hS,?_⟩
          intro Q hQ
          obtain ⟨C,hC,hbound⟩ := hJ Q hQ
          refine ⟨C,hC,?_⟩
          intro W₁ W₂ hs₁ hs₂ Z hZ η m A₀ z hm hA hz hmLam hm2 hcond hex t X₁ X₂ Y₁ Y₂ T L hL hX₁ hX₂ hY₁ hY₂ hpX hpY
          obtain ⟨χ,ψ,hχ,hprim,hind,hQψ,hrow⟩ := show ∃ χ ψ : Character, χ.modulus.absNorm ≤ HeckeRowClosure.rowConductorBound η m 1 (A₀*z) ∧ FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧ CenteredExceptionalProfile.InducedBy χ ψ ∧ Q ≤ ψ.modulus ∧ ∀ n, elementCoeff χ n=CanonicalRowCompletion.rowTwist (HeckeRowClosure.elementHom η) m 1 (A₀*z) n by
              obtain ⟨χ₀,ψ,hprim,hind,hQ,hrow₀⟩ := hex
              obtain ⟨χ,hbound,hrow⟩ := HeckeRowClosure.exists_row_character_with_conductor
                η m 1 (A₀*z) hm one_ne_zero (mul_ne_zero hA hz) hmLam hm2
              refine ⟨χ,ψ,hbound,hprim,?_,hQ,hrow⟩
              grind [OAI.SevenEighths.CenteredMomentHeckeVolume.inducedBy_of_elementCoeff_eq]
          simp_rw [OAI.SevenEighths.CenteredMomentHeckeHeight.rowTwistedSum_eq η χ m A₀ z hrow]
          exact hbound W₁ W₂ hs₁ hs₂ Z hZ η χ ψ ((show (Ideal.absNorm χ.modulus:ℝ) ≤ HeckeRowClosure.rowConductorBound η m 1 (A₀*z) by exact_mod_cast hχ).trans hcond) hQψ hind m A₀ z hmLam hm2 hrow
            t X₁ X₂ Y₁ Y₂ T L hL hX₁ hX₂ hY₁ hY₂ hpX hpY
      refine ⟨J,S,hS,?_⟩
      intro Q hQ
      obtain ⟨C,hC,hcancel⟩ := hJ Q hQ
      let D : ℝ := 2*(128*b)*(128*b)
      refine ⟨C+D,by positivity,?_⟩
      intro W₁ W₂ hs₁ hs₂ Z hZ η m A z hm hA hz hml hm2 hcond hex
        t X₁ X₂ Y₁ Y₂ T L hL hX₁ hX₂ hY₁ hY₂ hpX hpY
      let P₁ := sourceControl S W₁
      let P₂ := sourceControl S W₂
      have hP₁ : 0≤P₁ := sourceControl_nonneg S W₁
      have hP₂ : 0≤P₂ := sourceControl_nonneg S W₂
      have hw₁ (x:ℝ) : ‖W₁ x‖≤P₁ :=
        (SchwartzMap.norm_le_seminorm ℝ W₁ x).trans
          (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ ℝ ℂ)
            (s := S) (x := W₁) (i := (0, 0)) hS)
      have hw₂ (x:ℝ) : ‖W₂ x‖≤P₂ :=
        (SchwartzMap.norm_le_seminorm ℝ W₂ x).trans
          (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ ℝ ℂ)
            (s := S) (x := W₂) (i := (0, 0)) hS)
      by_cases hlarge : 1≤L
      · rw [max_eq_right hlarge]
        apply (hcancel W₁ W₂ hs₁ hs₂ Z hZ η m A z hm hA hz hml hm2 hcond hex
          t X₁ X₂ Y₁ Y₂ T L hL hX₁ hX₂ hY₁ hY₂ hpX hpY).trans
        gcongr
        exact le_add_of_nonneg_right (show 0≤D by positivity)
      · rw [max_eq_left (le_of_not_ge hlarge),div_one]
        have hc : D ≤ (C+D)*Z^ε*(1+‖t‖)^J := by
          calc
            _ ≤ C+D := le_add_of_nonneg_left hC.le
            _ ≤ (C+D)*Z^ε := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hZ hε.le)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
        apply (OAI.SevenEighths.CenteredMomentExceptionalCappedAmplitude.normalized_rectangle_absolute η m A z W₁ W₂ b b P₁ P₂ hb hb hP₁ hP₂
              (fun _ hx=>(hs₁ hx).2) (fun _ hx=>(hs₂ hx).2) hw₁ hw₂
              t X₁ X₂ Y₁ Y₂ T (hL.trans_le hX₁) (hL.trans_le hX₂)
              (hL.trans_le hY₁) (hL.trans_le hY₂) hpX hpY).trans
        calc
          _ = D*(P₁*P₂)*Real.sqrt T := by ring
          _ ≤ (C+D)*Z^ε*(1+‖t‖)^J *(P₁*P₂)*Real.sqrt T := by
            gcongr
          _ = _ := by ring
  refine ⟨J,R,hR,?_⟩
  intro Q hQ
  obtain ⟨C,hC,hbound⟩ := hJ Q hQ
  refine ⟨C,hC,?_⟩
  intro W₁ W₂ hs₁ hs₂ ι _ Z hZ η m A z hm hA hz hml hm2 hc he S β P b M hP hb hM hβ hN
    t X₁ X₂ Y₁ Y₂ T L hL hX₁ hX₂ hY₁ hY₂ hpX hpY
  have hR₁ := sourceControl_nonneg R W₁
  have hR₂ := sourceControl_nonneg R W₂
  have hslots (i : ι) : ‖rowSlot η m A z (S i) (β i) t‖≤ 128*b i*M i *P i := by
    convert rowSlot_bound η m A z (S i) (β i) t (b i*P i) (M i)
      (mul_nonneg (hb i) (hP i).le) (hM i) (hβ i) (hN i) using 1; ring
  exact whole_product_normalization _ (fun i=>rowSlot η m A z (S i) (β i) t)
    (fun i=>128*b i*M i) P (C*(sourceControl R W₁*sourceControl R W₂)*Z^ε*(1+‖t‖)^J) T (max 1 L) (by positivity) (by nlinarith)
    (zero_lt_one.trans_le (le_max_left _ _))
    (fun i=>mul_nonneg (mul_nonneg (by norm_num) (hb i)) (hM i)) hP hslots
    (hbound W₁ W₂ hs₁ hs₂ Z hZ η m A z hm hA hz hml hm2 hc he t X₁ X₂ Y₁ Y₂ T L hL hX₁ hX₂ hY₁ hY₂ hpX hpY)
