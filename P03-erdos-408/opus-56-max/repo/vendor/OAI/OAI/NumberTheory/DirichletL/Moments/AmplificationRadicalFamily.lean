module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplificationChoice
public import OAI.NumberTheory.DirichletL.Moments.RadicalFamily

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentAmplificationRadicalFamily

open HeckeFamily HeckeRowClosure CanonicalQuadraticSieve CanonicalRowCompletion ConcretePrimeRowBridge CompletedGauss RayFourExpansion CenteredMomentRadicalFamily CenteredMomentFirstFamily CenteredMomentAmplificationFamily CenteredMomentAmplificationActiveFamily CenteredMomentAmplificationActiveFactor CenteredMomentAmplificationShortening CenteredMomentAmplificationSourceDomain CenteredMomentHeckeExpansion CenteredMomentHeckeColumnWindow CenteredMomentChildRows CenteredMomentSourceRow CenteredMomentOriginalChildEnergy CenteredMomentSecondChildProfile CenteredMomentAmplificationGlobal CenteredMomentAmplificationErrorEnergy CenteredMomentAmplificationChildEnergy CenteredMomentAmplificationErrorPool CenteredMomentSourceLiveColumn CenteredMomentAmplificationLiveMask CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentCommonAllocationSum CenteredMomentFirstAmplificationChoice CenteredMomentSectorLocalization CenteredMomentAmplificationEligibility

local notation "O"=>ActualEisensteinCubic.O

local instance {ι : Type*} : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

section
variable (η : Character) (m p : O)

def radicalBound(k) :=
  η.modulus.absNorm*(Ideal.span {m}).absNorm*(Ideal.span {(72:O)}).absNorm*
    if k=0 then 1 else (Ideal.span {p}).absNorm

theorem radicalBound_error_power(hp:p≠0)(Z)(hZ:1<Z)
    (n)(hn:n=0∨n=5∨n=6):
    radicalBound η m p (errorMovingExponent n) =
      η.modulus.absNorm *(Ideal.span {m}).absNorm*(Ideal.span {(72:O)}).absNorm *
        Z^ errorMoving p Z (n+1) :=by
  rcases hn with rfl|rfl|rfl <;>
    norm_num only [radicalBound,errorMovingExponent,errorMoving,Nat.cast_mul,
      Nat.cast_one,Real.rpow_zero,mul_one]
  all_goals simp only [ite_false,ite_true,Nat.one_ne_zero,eq_self,
    Nat.cast_one,Real.rpow_zero,mul_one]
  all_goals rw [Real.rpow_logb (zero_lt_one.trans hZ) (ne_of_gt hZ) (normValue_pos p hp)]; rfl

section
variable (hm : m≠0) (hs : Supported (Ideal.span {p}))
include hm hs

theorem exists_radical_row(hmLam:goodLambda∣m)(hm2: 2 ∣m)(k):
    ∃τ:Character,τ.modulus.absNorm≤radicalBound η m p k ∧
      ∀n:O,elementCoeff τ n=rowTwist (elementHom η) m 1 (p^(2*k)) n :=by
  by_cases hk:k=0
  · obtain ⟨τ,hN,hτ⟩:=exists_supported_row_presentation η m 1 hm
      CenteredMomentAddedZero.supported_one_element hmLam hm2
    refine ⟨τ,?_,?_⟩
    · simp [radicalBound,hk,hN]
    · simpa [hk] using hτ
  · obtain ⟨τ,hM,hN,hτ⟩:=exists_radical_row_presentation η m hm hmLam hm2
      (fun _:Fin 1=>p) (fun _=>hs) (fun _=>2*k)
      (fun _=>Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hk))
    refine ⟨τ,?_,?_⟩
    · simpa [radicalBound,hk] using hN
    · simpa using hτ

theorem exists_radical_family(hpp:goodLambda^2∣p-1)
    (hmLam:goodLambda∣m)(hm2: 2 ∣m)(k):
    ∃τ:RayCharacter→Character,
      (∀χ,(τ χ).modulus.absNorm≤radicalBound (childCharacter η χ) m p k) ∧
      ∀I:Ideal O,Supported I→∀t:ℝ,
        rowWeight η m 1 1 t I*residualCharacter p k (primaryGenerator I)=
          ∑χ:RayCharacter,phaseCoeff (amplificationPhase p k) χ*heightCoeff (τ χ) t I :=by
  choose τ hN hτ using fun χ=>show ∃τ:Character,τ.modulus.absNorm≤radicalBound (childCharacter η χ) m p k ∧ ∀I:Ideal O,Supported I→∀t:ℝ, heightCoeff τ t I=rowWeight η m 1 1 t I*idealRowHom (p^(2*k)) I* rayCharacter χ (primaryGenerator I) by
      obtain ⟨τ,hN,hτ⟩:=exists_radical_row _ m p hm hs hmLam hm2 k
      refine ⟨τ,hN,?_⟩
      intro I hI t
      have he:=idealCoeff_eq_row (childCharacter η χ) τ m 1 (p^(2*k)) hτ I
      change idealCoeff τ I* Ideal.absNorm I ^(Complex.I*t)=
        idealCoeff η I*idealRowHom (m^6*(1*1)) I * Ideal.absNorm I ^(Complex.I*t) *
          idealRowHom (p^(2*k)) I*rayCharacter χ (primaryGenerator I)
      rw [he,child_ideal_primary η χ I hI,idealRowHom_argument_mul]
      ring
  refine ⟨τ,hN,?_⟩
  intro I hI t
  have hgen:Supported (Ideal.span {primaryGenerator I}):=by
    rwa [primary_span_supported I hI]
  rw [show residualCharacter p k (OAI.CompletedGauss.primaryGenerator I) = sexticReciprocityPhase p (OAI.CompletedGauss.primaryGenerator I) ^ k * idealRowHom (p^(2*k)) (Ideal.span { OAI.CompletedGauss.primaryGenerator I }) by
      rw [residualCharacter,idealRowHom_argument_pow p (2*k) _ hgen,
        idealRowHom_primary_reciprocity p (OAI.CompletedGauss.primaryGenerator I) hpp ((primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hI)).2) hs hgen,mul_pow,
        pow_mul,supported_phase_sq p (OAI.CompletedGauss.primaryGenerator I) hs hgen,one_pow,one_mul],
    primary_span_supported I hI, show sexticReciprocityPhase p (OAI.CompletedGauss.primaryGenerator I)^k= ∑ χ : RayCharacter,phaseCoeff (amplificationPhase p k) χ*rayCharacter χ (OAI.CompletedGauss.primaryGenerator I) by
        have he := phase_expansion (amplificationPhase p k) (OAI.CompletedGauss.primaryGenerator I)
        simpa only [OAI.SevenEighths.CenteredMomentFixedRay.supported_rayMask (OAI.CompletedGauss.primaryGenerator I) hgen,one_mul,amplificationPhase_mk] using he]
  simp only [Finset.sum_mul,Finset.mul_sum]
  grind

end

end

theorem original_errors_to_children {ι } [Fintype ι] (η) (m p : O)
    (hm : m≠0) (hp : Prime p) [(Ideal.span {p}).IsMaximal]
    (hPid : Prime (Ideal.span {p})) (hs : Supported (Ideal.span {p}))
    (hg : goodLambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p})≠2)
    (hpp : goodLambda^2 ∣ p-1) (hmLam : goodLambda∣m) (hm2 : (2:O)∣m)
    (n) (hn : n=0 ∨ n=5 ∨ n=6) :
    ∃ τ : RayCharacter → Character,
      (∀ χ,(τ χ).modulus.absNorm≤radicalBound (childCharacter η χ) m p (errorMovingExponent n)) ∧
      ∀ (S : ι ⊕ Fin 2 → Finset (Ideal O)),
      (∀ i,∀ I∈S i,I≠0) → (∀ i,∀ I∈S (Sum.inl i),Prime I) →
      (∀ i,∀ I∈S (Sum.inl i),I≠0 ∧ IsCoprime (Ideal.span {p}) I) →
      ∀ (R s : Ideal O),IsCoprime s (Ideal.span {p} ^(n+1)) →
      ∀ (ν : ι → Ideal O → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
        (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : Ideal O) (t T : ℝ),0<T →
      ∀ (rows : Finset O),(∀ h∈rows,¬p∣h) →
      ∀ (W : 𝓢(ℝ,ℂ)) (K : ℝ),0<K →
      (∀ z : O,0≤(W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re) →
      (∀ z∈rows,1≤(W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re) →
      let β := finiteColumnCoefficient (Fintype.piFinset S)
        (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s)
      let C := Ideal.span {p} ^(n+1)
      ∑ h∈rows,‖amplificationError Finset.univ
        (sourceGenerator (finiteColumns (Fintype.piFinset S)))
        (sourceGenerator_supported (finiteColumns (Fintype.piFinset S)))
        (fun I : supportedColumns (finiteColumns (Fintype.piFinset S)) =>
          (Real.sqrt T:ℂ)⁻¹*(β I*rowWeight η m 1 1 t I))
        (fun I => multiplicity p (sourceGenerator (finiteColumns (Fintype.piFinset S)) I)) p (n+1) h‖^2 ≤
        16*(n+2)*localErrorCost p n *
          ((∑ χ : RayCharacter,∑ B : actualAllocations S C,
            (sourceGaussEnergy
              (finiteColumns (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1))
              (finiteColumnCoefficient
                (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
                (maskedLiveProfile B C R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂))
              (heightCoeff (τ χ) t) W K).re) /
            (T/ Ideal.absNorm (Ideal.span {p}) ^(n+1))) := by
  obtain ⟨τ,hN,hτ⟩ := show ∃τ:RayCharacter→Character, (∀χ,(τ χ).modulus.absNorm≤radicalBound (childCharacter η χ) m p (errorMovingExponent n)) ∧ ∀(S:Finset (Ideal O))(C:Ideal O),C≠0→∀(β:Ideal O→ℂ)(t:ℝ) (W:𝓢(ℝ,ℂ))(K:ℝ),0<K→ (∀z:O,0≤(W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re)→ (sourceGaussEnergy (residualColumns S p hp (n+1)) (fun I=>β (C*I)*rowWeight η m 1 1 t (C*I)) (fun I=>residualCharacter p (n+1) (primaryGenerator I)) W K).re≤ 16*∑χ:RayCharacter, (sourceGaussEnergy (residualColumns S p hp (n+1)) (fun I=>β (C*I)) (heightCoeff (τ χ) t) W K).re by
      obtain ⟨τ,hN,hτ⟩:=exists_radical_family η m p hm hs hpp hmLam hm2 _
      refine ⟨τ,hN,?_⟩
      intro S C hC β t W K hK hW
      rw [actual_error_energy_active S p hp hs n hn]
      let b : RayCharacter → ℂ := fun χ => rowWeight η m 1 1 t C*phaseCoeff (amplificationPhase p (errorMovingExponent n)) χ
      let d : RayCharacter → supportedColumns (residualColumns S p hp (n+1)) → ℂ := fun χ I => β (C*I)*heightCoeff (τ χ) t I
      have he (I : supportedColumns (residualColumns S p hp (n+1))) :
          β (C*I)*rowWeight η m 1 1 t (C*I) *residualCharacter p (errorMovingExponent n) (primaryGenerator I)=
            ∑ χ,b χ*d χ I := by
        rw [show β (C*I)*rowWeight η m 1 1 t (C*I) *residualCharacter p (errorMovingExponent n) (primaryGenerator I)= rowWeight η m 1 1 t C * ∑ χ : RayCharacter,phaseCoeff (amplificationPhase p (errorMovingExponent n)) χ*(β (C*I)*heightCoeff (τ χ) t I) by
            rw [map_mul]
            calc
              _ = rowWeight η m 1 1 t C *
                (β _*(rowWeight η m 1 1 t I*residualCharacter p (errorMovingExponent n) (primaryGenerator I))) := by ring
              _ = _ := by rw [hτ I ((Finset.mem_filter.mp I.property).2) t,Finset.mul_sum];grind,Finset.mul_sum]
        grind
      have hb (χ : RayCharacter) : ‖b χ‖≤1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (CenteredMomentFirstTailAggregate.rowWeight_norm_le_one η m 1 1 t C hC)).trans
          (phaseCoeff_norm_le _ 1 (fun u => by
              unfold amplificationPhase QuadraticAllOddCRT.quadraticRaySign
              split_ifs <;> cases errorMovingExponent n <;> simp) χ)
      have hd (χ : RayCharacter) : 0≤(sourceGaussEnergy (residualColumns S p hp (n+1)) (fun I => β (C*I)) (heightCoeff (τ χ) t) W K).re :=
        OAI.SevenEighths.CenteredMomentGaussNormalization.sourceGaussEnergy_nonneg _ _ _ W K hK hW
      change (OAI.SevenEighths.CenteredMomentGaussEnergy.gaussEnergy Finset.univ (sourceGenerator (residualColumns S p hp (n+1))) (sourceGenerator_supported (residualColumns S p hp (n+1))) _ W K).re≤_
      rw [funext he]
      apply (OAI.SevenEighths.CenteredMomentSourceSmoothedAllocation.smoothed_allocation_energy Finset.univ (sourceGenerator (residualColumns S p hp (n+1))) (sourceGenerator_supported (residualColumns S p hp (n+1))) b d W K hK hW).trans
      apply mul_le_mul
      · exact_mod_cast rayCharacter_card_le
      · apply Finset.sum_le_sum
        intro χ hχ
        apply mul_le_of_le_one_left (hd χ)
        nlinarith [hb χ,norm_nonneg (b χ)]
      · exact Finset.sum_nonneg (fun χ _ => mul_nonneg (sq_nonneg _) (hd χ))
      · norm_num
  refine ⟨τ,hN,?_⟩
  intro S hS hprime hslot R s hsc ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ t T hT rows hrows W K hK hW hmajor
  dsimp only
  let β := finiteColumnCoefficient (Fintype.piFinset S)
    (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s)
  let S₀ := finiteColumns (Fintype.piFinset S)
  let C := Ideal.span {p} ^(n+1)
  let Q := residualColumns S₀ p hp (n+1)
  let T' := T/(Ideal.absNorm (Ideal.span {p}):ℝ)^(n+1)
  have hC : C≠0 := pow_ne_zero _ hs.1
  have ht : 0<T' := by
    apply div_pos hT
    apply pow_pos
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hs.1)
  have he := show ∑ h∈rows,‖amplificationError Finset.univ (sourceGenerator S₀) (sourceGenerator_supported S₀) (fun I : supportedColumns S₀ => (Real.sqrt T:ℂ)⁻¹*(fun I => β I*rowWeight η m 1 1 t I) I) (fun I => multiplicity p (sourceGenerator S₀ I)) p (n+1) h‖^2 ≤ localErrorCost p n * ((sourceGaussEnergy (residualColumns S₀ p hp (n+1)) (fun I => (fun I => β I*rowWeight η m 1 1 t I) (Ideal.span {p} ^(n+1)*I)) (fun I => residualCharacter p (n+1) (primaryGenerator I)) W K).re / (T/(Ideal.absNorm (Ideal.span {p}):ℝ)^(n+1))) by
      let Q := residualColumns S₀ p hp (n+1)
      let T' := T/(Ideal.absNorm (Ideal.span {p}):ℝ)^(n+1)
      let d : supportedColumns Q → ℂ := fun I =>
        (fun I => β I*rowWeight η m 1 1 t I) (Ideal.span {p} ^(n+1)*I)*residualCharacter p (n+1) (primaryGenerator I)
      rw [show ∑ h∈rows,‖amplificationError Finset.univ (sourceGenerator S₀) (sourceGenerator_supported S₀) (fun I : supportedColumns S₀ => (Real.sqrt T:ℂ)⁻¹*(fun I => β I*rowWeight η m 1 1 t I) I) (fun I => multiplicity p (sourceGenerator S₀ I)) p (n+1) h‖^2 = localErrorCost p n *∑ h∈rows, ‖OAI.SevenEighths.CenteredMomentGaussEnergy.gaussPolynomial Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q) (fun I => (Real.sqrt T':ℂ)⁻¹*d I) h‖^2 by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h hh
          rw [show ‖amplificationError Finset.univ (sourceGenerator S₀) (sourceGenerator_supported S₀) (fun I : supportedColumns S₀ => (Real.sqrt T:ℂ)⁻¹*(fun I => β I*rowWeight η m 1 1 t I) I) (fun I => multiplicity p (sourceGenerator S₀ I)) p (n+1) h‖^2 = ‖errorScalar p hp.ne_zero n h‖^2 * ‖OAI.SevenEighths.CenteredMomentGaussEnergy.gaussPolynomial Finset.univ (sourceGenerator (residualColumns S₀ p hp (n+1))) (sourceGenerator_supported (residualColumns S₀ p hp (n+1))) (fun I : supportedColumns (residualColumns S₀ p hp (n+1)) => (Real.sqrt (T/(Ideal.absNorm (Ideal.span {p}):ℝ)^(n+1)):ℂ)⁻¹* ((fun I => β I*rowWeight η m 1 1 t I) (Ideal.span {p} ^(n+1)*I)*residualCharacter p (n+1) (primaryGenerator I))) h‖^2 by
              rw [show amplificationError Finset.univ (sourceGenerator S₀) (sourceGenerator_supported S₀) (fun I : supportedColumns S₀ => (Real.sqrt T:ℂ)⁻¹*(fun I => β I*rowWeight η m 1 1 t I) I) (fun I => multiplicity p (sourceGenerator S₀ I)) p (n+1) h = errorScalar p hp.ne_zero n h * OAI.SevenEighths.CenteredMomentGaussEnergy.gaussPolynomial Finset.univ (sourceGenerator (residualColumns S₀ p hp (n+1))) (sourceGenerator_supported (residualColumns S₀ p hp (n+1))) (fun I : supportedColumns (residualColumns S₀ p hp (n+1)) => (Real.sqrt (T/(Ideal.absNorm (Ideal.span {p}):ℝ)^(n+1)):ℂ)⁻¹* ((fun I => β I*rowWeight η m 1 1 t I) (Ideal.span {p} ^(n+1)*I)*residualCharacter p (n+1) (primaryGenerator I))) h by
                  rw [show amplificationError Finset.univ (sourceGenerator S₀) (sourceGenerator_supported S₀) (fun I : supportedColumns S₀ => (fun I => (Real.sqrt T:ℂ)⁻¹*(fun I => β I*rowWeight η m 1 1 t I) I) I) (fun I => multiplicity p (sourceGenerator S₀ I)) p (n+1) h = primeRoot p (n+1)*errorScalar p hp.ne_zero n h * OAI.SevenEighths.CenteredMomentGaussEnergy.gaussPolynomial Finset.univ (sourceGenerator (residualColumns S₀ p hp (n+1))) (sourceGenerator_supported (residualColumns S₀ p hp (n+1))) (fun I : supportedColumns (residualColumns S₀ p hp (n+1)) => (fun I => (Real.sqrt T:ℂ)⁻¹*(fun I => β I*rowWeight η m 1 1 t I) I) (Ideal.span {p} ^(n+1)*I)*residualCharacter p (n+1) (primaryGenerator I)) h by
                      rw [OAI.SevenEighths.CenteredMomentAmplificationSource.source_error_shortening S₀ (fun I => (Real.sqrt T:ℂ)⁻¹*(fun I => β I*rowWeight η m 1 1 t I) I) p hp hs hpp n h,
                        OAI.SevenEighths.CenteredMomentAmplificationSourcePolynomial.remainder_polynomial S₀ (fun I => (Real.sqrt T:ℂ)⁻¹*(fun I => β I*rowWeight η m 1 1 t I) I) p hp hpp (n+1) h]]
                  simp only [mul_assoc,OAI.SevenEighths.CenteredMomentGaussNormalization.gaussPolynomial_const_mul]
                  rw [show (Real.sqrt T : ℂ)⁻¹ = (primeRoot p (n+1))⁻¹ * (Real.sqrt (T / (Ideal.absNorm (Ideal.span {p}) : ℝ)^(n+1)) : ℂ)⁻¹ by
                      have hN : 0 < (Ideal.absNorm (Ideal.span {p}) : ℝ) := Nat.cast_pos.mpr
                        (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
                          (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)))
                      have hroot : Real.sqrt T = Real.sqrt ((Ideal.absNorm (Ideal.span {p}) : ℝ)^(n+1)) *
                          Real.sqrt (T / (Ideal.absNorm (Ideal.span {p}) : ℝ)^(n+1)) := by
                        rw [← Real.sqrt_mul (pow_nonneg hN.le (n+1))]
                        congr 1
                        field_simp
                      rw [hroot,Complex.ofReal_mul,mul_inv,primeRoot]]
                  have hr := OAI.SevenEighths.CenteredMomentAmplificationSource.primeRoot_ne_zero p hp.ne_zero (n+1)
                  field_simp,norm_mul,mul_pow],
            show ‖errorScalar p hp.ne_zero n h‖^2=localErrorCost p n by
                have hh := (hrows h hh)
                have he := show ‖errorScalar p hp.ne_zero 0 h‖^2 = (Ideal.absNorm (Ideal.span {p}) : ℝ)⁻¹ ∧ ‖errorScalar p hp.ne_zero 5 h‖^2 = (1-(Ideal.absNorm (Ideal.span {p}) : ℝ)⁻¹)^2 ∧ ‖errorScalar p hp.ne_zero 6 h‖^2 = (Ideal.absNorm (Ideal.span {p}) : ℝ)⁻¹ by
                    unfold errorScalar
                    rw [show OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal p hp.ne_zero 0 (p^6*h) = 0 by
                        unfold OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal
                        rw [mul_comm (p^6) h,OAI.SevenEighths.ProbePhysical.sexticGauss_unit_scale _ (OAI.SevenEighths.CenteredMomentUnequal.supported_power p hs (0+1)) h (p^6)
                          ((hp.irreducible.coprime_iff_not_dvd.mpr hh).symm.pow_right),
                          OAI.SevenEighths.CenteredMomentAmplification.gauss_prime_power_six p hp hg hc]
                        grind,
                      centralLocal_unit_zero p hp hs hg hc 5 (by decide) h hh,
                      centralLocal_unit_zero p hp hs hg hc 6 (by decide) h hh,
                      sub_zero,zero_sub,zero_sub,norm_neg,norm_neg,mul_comm (p^6) h]
                    exact ⟨by
                        rw [← mul_one h,OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal_unit_norm p hp hs 0 h 1 hh,OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal,
                          OAI.SevenEighths.CenteredMomentAmplification.gauss_prime_power_one p hp hg hc]
                        simp only [ite_true,zero_add,pow_one,norm_div,Complex.norm_natCast,div_pow,
                          OAI.SevenEighths.CenteredMomentAmplificationLocal.primeGauss_actual_norm_sq p hp hg hc]
                        grind,
                      by
                          rw [OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal_unit_norm p hp hs 5 h _ hh, show OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal p hp.ne_zero 5 (p^6) = 1 - (Ideal.absNorm (Ideal.span {p}) : ℂ)⁻¹ by
                              rw [OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal,OAI.SevenEighths.CenteredMomentAmplification.gauss_prime_power_six p hp hg hc]
                              simp only [ite_true]
                              have hn : Ideal.absNorm (Ideal.span {p}) ≠ 0 := Nat.cast_ne_zero.mpr
                                (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero))
                              field_simp
                              ring, ← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_one,← Complex.ofReal_sub,
                            Complex.norm_real,Real.norm_eq_abs,sq_abs],
                      by
                          rw [OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal_unit_norm p hp hs 6 h _ hh, show OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal p hp.ne_zero 6 (p^6) = OAI.SevenEighths.ProbePrimePower.primeGauss p hp.ne_zero (OAI.CompletedGauss.actualSextic (Ideal.span {p}) hg) 1 / (Ideal.absNorm (Ideal.span {p}) : ℂ) by
                              rw [OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal,OAI.SevenEighths.CenteredMomentAmplification.gauss_prime_power_six p hp hg hc]
                              grind,
                            norm_div,Complex.norm_natCast,div_pow,OAI.SevenEighths.CenteredMomentAmplificationLocal.primeGauss_actual_norm_sq p hp hg hc]
                          grind⟩
                rcases hn with rfl|rfl|rfl
                · simpa only [localErrorCost,show ¬0=5 by decide,ite_false] using he.1
                · simpa only [localErrorCost,ite_true] using he.2.1
                · simpa only [localErrorCost,show ¬6=5 by decide,ite_false] using he.2.2]]
      apply mul_le_mul_of_nonneg_left _ (localErrorCost_nonneg p n)
      have hh := OAI.SevenEighths.CenteredMomentGaussEnergy.finite_energy_le_gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
        (fun I => (Real.sqrt T':ℂ)⁻¹*d I) W K hK rows hW hmajor
      rw [OAI.SevenEighths.CenteredMomentGaussNormalization.gaussEnergy_central _ _ _ d T' (by
          apply div_pos hT
          apply pow_pos
          exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hs.1))] at hh
      exact hh
  have hb (χ : RayCharacter) :
      (sourceGaussEnergy Q (fun I => β (C*I)) (heightCoeff (τ χ) t) W K).re≤
        (n+2:ℝ)*∑ B : actualAllocations S C,
          (sourceGaussEnergy
            (finiteColumns (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1))
            (finiteColumnCoefficient
              (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
              (maskedLiveProfile B C R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂))
            (heightCoeff (τ χ) t) W K).re := by
    have hpool := residual_energy_eq_punctured S₀ β (heightCoeff (τ χ) t) p hp hs hpp (n+1) (by omega) W K
    rw [hpool]
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
      actual_amplification_child_energy S hS hprime (Ideal.span {p}) R s hPid hs (n+1)
        hslot hsc ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ (heightCoeff (τ χ) t) W K hK hW
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((hτ S₀ C hC β t W K hK hW).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => hb χ)) (by norm_num))) ht.le)
    (localErrorCost_nonneg p n)).trans_eq
  rw [←Finset.mul_sum]
  ring

theorem exists_original_error_ball_family {ι } [Fintype ι]
    (η) (m p : O) (hm : m≠0) (hp : Prime p)
    [(Ideal.span {p}).IsMaximal] (hPid : Prime (Ideal.span {p}))
    (hs : Supported (Ideal.span {p})) (hg : goodLambda∉Ideal.span {p})
    (hc : ringChar (O ⧸ Ideal.span {p})≠2) (hpp : goodLambda^2∣p-1)
    (hmLam : goodLambda∣m) (hm2 : (2:O)∣m) (n) (hn : n=0 ∨ n=5 ∨ n=6) :
    ∃ τ : RayCharacter → Character,
      (∀ χ,(τ χ).modulus.absNorm≤radicalBound (childCharacter η χ) m p (errorMovingExponent n)) ∧
      ∀ (D : OriginalData ι),
        (∀ i,∀ I∈D.S i,I≠0) → (∀ i,∀ I∈D.S (Sum.inl i),Prime I) →
        (∀ i,∀ I∈D.S (Sum.inl i),IsCoprime (Ideal.span {p}) I) →
        ∀ (t T Z sigma D0 cLog : ℝ),0<T → 1<Z → 0≤sigma → ∀ (j : ℤ),
        ∑ h∈(dyadRows j).filter (fun h => eligible D.R D.s h p),
          ‖amplificationError Finset.univ (sourceGenerator D.columns)
            (sourceGenerator_supported D.columns) (D.coefficient η m t T)
            (fun I => multiplicity p (sourceGenerator D.columns I)) p (n+1) h‖^2 ≤
          D.childEnergy τ p n t T
            (Z^(Real.logb Z (dyadicScale j)+errorGain D0 cLog sigma Z p (n+1))) := by
  obtain ⟨τ,hN,hτ⟩ := original_errors_to_children (ι:=ι) η m p hm hp hPid hs hg hc hpp hmLam hm2 n hn
  refine ⟨τ,hN,?_⟩
  intro D hS hprime hslot t T Z sigma D0 cLog hT hZ hsigma j
  have hK : 0<Z^(Real.logb Z (dyadicScale j)+errorGain D0 cLog sigma Z p (n+1)) :=
    by positivity
  by_cases he : ((dyadRows j).filter (fun h => eligible D.R D.s h p)).Nonempty
  · obtain ⟨h,hh⟩ := he
    have hfull := hτ D.S hS hprime (fun i I hI => ⟨hS _ _ hI,hslot i I hI⟩) D.R D.s ((show IsCoprime D.s (Ideal.span {p}) by
        apply (HeckeInverseAmplification.prime_coprime_iff ⟨Ideal.span {p},hPid⟩ D.s).mpr
        intro hd
        exact ((Finset.mem_filter.mp hh).2) (hd.trans ((dvd_mul_left D.s D.R).mul_right (Ideal.span {h})))).pow_right (n:=n+1))
      D.nu D.slot D.lengths D.W₁ D.W₂ D.X₁ D.X₂ D.Y₁ D.Y₂ D.B₁ D.B₂ t T hT
      ((dyadRows j).filter (fun h => eligible D.R D.s h p))
      (fun h hh => eligible_not_dvd_row D.R D.s h p (Finset.mem_filter.mp hh).2)
      ballProfile _ hK (fun _ => ballProfile_nonneg _)
      (fun h hh => by
          have hg := (hsigma.trans (errorGain_bounds D0 cLog sigma Z p (n+1) hsigma).1)
          have hh := (Finset.mem_filter.mp hh).1
          apply ballProfile_majorizes _ (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _)
          exact (dyadRows_norm_power Z hZ j h hh).trans
            (Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith)))
    rw [OriginalData.coefficient_eq]
    exact hfull
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
    exact D.childEnergy_nonneg τ p n t T _ hT.le hK
