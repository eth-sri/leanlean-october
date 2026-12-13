module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationSourcePolynomial
public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildEnergy
public import OAI.NumberTheory.DirichletL.Moments.RadicalFamily
public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstSectorTailAggregate

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplificationSourcePool
open scoped Classical
open CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss
open CenteredMomentAmplificationGlobal CenteredMomentAmplificationAllocation
open CenteredMomentAmplificationSourceDomain CenteredMomentSourceRow CenteredMomentFirstSectors
open CenteredMomentUnequal

variable (S : EisIdeals) (p : Eis) (hp : Prime p)

theorem residualIdeal_coprime (I : EisIdeal) (hI : Supported I) :
    IsCoprime ⟮p⟯ <| residualIdeal p hp I := by
  rw [residualIdeal,dite_eq_left hI,Ideal.isCoprime_span_singleton_iff]
  exact hp.irreducible.coprime_iff_not_dvd.mpr
    (primeRemainder_spec p hp (primaryGenerator I) <| supported_primaryGenerator_ne_zero I hI).2

theorem residualColumns_eq
    (hs : Supported ⟮p⟯) (hpp : goodLambda^2 ∣ p-1) (k : ℕ) :
    residualColumns S p hp k=
      (supportedColumns <| residualPool (⟮p⟯^k) (pow_ne_zero k hs.1) S).filter
        (IsCoprime ⟮p⟯) := by
  ext I
  constructor
  · intro hI
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hI
    have hsJ := valuationColumns_supported S p k J hJ
    have hh := residualIdeal_reconstruct p hp J hsJ
    rw [Finset.mem_filter.mp hJ |>.2] at hh
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_,residualIdeal_supported p hp J hsJ⟩,
      residualIdeal_coprime p hp J hsJ⟩
    apply mem_residualPool _ _ S _ |>.mpr
    rw [hh]
    exact Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1 |>.1
  · intro hI
    obtain ⟨hI,hcop⟩ := Finset.mem_filter.mp hI
    obtain ⟨hpool,hsI⟩ := Finset.mem_filter.mp hI
    have hIS := mem_residualPool _ _ S I |>.mp hpool
    let J := ⟮p⟯^k*I
    have hsJ : Supported J := by
      rw [supported_mul_iff]
      constructor
      · simpa only [← Ideal.span_singleton_pow] using supported_power p hs k
      · exact hsI
    have hgen : primaryGenerator J=p^k*primaryGenerator I := by
      rw [show J=⟮p⟯^k*I from rfl,primaryGenerator_mul,primaryGenerator_power,
        primaryGenerator_span p hp.ne_zero hpp]
    have hcop' : IsCoprime p <| primaryGenerator I := by
      apply Ideal.isCoprime_span_singleton_iff _ _ |>.mp
      rw [primary_span_supported I hsI]
      exact hcop
    have hv : multiplicity p (primaryGenerator J)=k := by
      rw [hgen,multiplicity_mul hp <| FiniteMultiplicity.of_prime_left hp
        <| mul_ne_zero (pow_ne_zero _ hp.ne_zero) <| supported_primaryGenerator_ne_zero I hsI,
        multiplicity_pow_self_of_prime hp,
        multiplicity_eq_zero_of_not_dvd <| hp.irreducible.coprime_iff_not_dvd.mp hcop',add_zero]
    refine Finset.mem_image.mpr ⟨J,(Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hIS,hsJ⟩,hv⟩),?_⟩
    apply mul_left_cancel₀ <| pow_ne_zero k hs.1
    simpa only [hv] using (residualIdeal_reconstruct p hp J hsJ)

end OAI.SevenEighths.CenteredMomentAmplificationSourcePool

namespace OAI.SevenEighths.CenteredMomentAmplificationSourceError
open scoped Classical
open CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss
open CenteredMomentAmplificationGlobal CenteredMomentAmplificationShortening
open CenteredMomentAmplificationSource CenteredMomentAmplificationSourceDomain
open CenteredMomentAmplificationSourcePolynomial CenteredMomentAmplificationRectangle
open CenteredMomentGaussNormalization CenteredMomentGaussEnergy CenteredMomentSourceRow

variable (S : EisIdeals) (c : EisIdeal → ℂ) (p : Eis) (hp : Prime p)
  (hs : Supported ⟮p⟯) (hpp : goodLambda^2 ∣ p-1) (n : ℕ) (h : Eis)
include hs hpp

theorem source_error_residual :
    amplificationError Finset.univ (sourceGenerator S) (sourceGenerator_supported S)
      (fun I : supportedColumns S => c I)
      (fun I => multiplicity p <| sourceGenerator S I) p (n+1) h =
      primeRoot p (n+1)*errorScalar p hp.ne_zero n h*
        gaussPolynomial Finset.univ (sourceGenerator <| residualColumns S p hp <| n+1)
          (sourceGenerator_supported <| residualColumns S p hp <| n+1)
          (fun I : supportedColumns <| residualColumns S p hp <| n+1 =>
            c (⟮p⟯^(n+1)*I)*residualCharacter p (n+1) (primaryGenerator I)) h := by
  rw [source_error_shortening S c p hp hs hpp n h,
    remainder_polynomial S c p hp hpp (n+1) h]

variable (T : ℝ) (hT : 0<T)
include hT

theorem normalized_source_error :
    amplificationError Finset.univ (sourceGenerator S) (sourceGenerator_supported S)
      ((Real.sqrt T:ℂ)⁻¹*c ·)
      (fun I => multiplicity p <| sourceGenerator S I) p (n+1) h =
      errorScalar p hp.ne_zero n h *
        gaussPolynomial Finset.univ (sourceGenerator <| residualColumns S p hp <| n+1)
          (sourceGenerator_supported <| residualColumns S p hp <| n+1)
          (fun I : supportedColumns <| residualColumns S p hp <| n+1 =>
            (Real.sqrt <| T/𝒩 ⟮p⟯^(n+1):ℂ)⁻¹*
            (c (⟮p⟯^(n+1)*I)*residualCharacter p (n+1) (primaryGenerator I))) h := by
  rw [source_error_residual S ((Real.sqrt T:ℂ)⁻¹*c ·) p hp hs hpp n h]
  simp only [mul_assoc,gaussPolynomial_const_mul]
  rw [centralRoot_extract p hp.ne_zero (n+1) T hT]
  have hr := primeRoot_ne_zero p hp.ne_zero <| n+1
  field_simp

theorem normalized_source_error_sq :
    ‖amplificationError Finset.univ (sourceGenerator S) (sourceGenerator_supported S)
      ((Real.sqrt T:ℂ)⁻¹*c ·)
      (fun I => multiplicity p <| sourceGenerator S I) p (n+1) h‖^2 =
      ‖errorScalar p hp.ne_zero n h‖^2 *
        ‖gaussPolynomial Finset.univ (sourceGenerator <| residualColumns S p hp <| n+1)
          (sourceGenerator_supported <| residualColumns S p hp <| n+1)
          (fun I : supportedColumns <| residualColumns S p hp <| n+1 =>
            (Real.sqrt <| T/𝒩 ⟮p⟯^(n+1):ℂ)⁻¹*
            (c (⟮p⟯^(n+1)*I)*residualCharacter p (n+1) (primaryGenerator I))) h‖^2 := by
  rw [normalized_source_error S c p hp hs hpp n h T hT,norm_mul,mul_pow]

end OAI.SevenEighths.CenteredMomentAmplificationSourceError

namespace OAI.SevenEighths.CenteredMomentAmplificationErrorPool
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentAmplificationSourceDomain
open CenteredMomentAmplificationSourcePolynomial CenteredMomentAmplificationSourcePool
open CenteredMomentSourceRow CenteredMomentLiveDomain CenteredMomentGaussEnergy
open CenteredMomentFirstSectors CenteredMomentOriginalChildEnergy

variable (S : EisIdeals) (c f : EisIdeal → ℂ) (p : Eis) (hp : Prime p)
  (hs : Supported ⟮p⟯) (hpp : goodLambda^2 ∣ p-1) (k : ℕ) (hk : 0<k)
include hpp hk

theorem residual_polynomial_eq_punctured (h : Eis) :
    gaussPolynomial Finset.univ (sourceGenerator <| residualColumns S p hp k)
      (sourceGenerator_supported <| residualColumns S p hp k)
      (fun I : supportedColumns <| residualColumns S p hp k => c (⟮p⟯^k*I)*f I) h=
    gaussPolynomial Finset.univ
      (sourceGenerator <| residualPool (⟮p⟯^k) (pow_ne_zero k hs.1) S)
      (sourceGenerator_supported <| residualPool (⟮p⟯^k) (pow_ne_zero k hs.1) S)
      (fun I : supportedColumns <| residualPool (⟮p⟯^k) (pow_ne_zero k hs.1) S =>
        (if IsCoprime (⟮p⟯^k) (I:EisIdeal) then c <| ⟮p⟯^k*I else 0)*f I) h := by
  let C := ⟮p⟯^k
  let Q := residualPool C (pow_ne_zero k hs.1) S
  refine source_gaussPolynomial _ (fun I => c (C*I)*f I) h |>.trans ?_
  refine Eq.trans ?_ (source_gaussPolynomial Q
    (fun I => (if IsCoprime C I then c <| C*I else 0)*f I) h).symm
  rw [supported_residualColumns,residualColumns_eq S p hp hs hpp k,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I hI
  rw [IsCoprime.pow_left_iff hk]
  split_ifs <;> simp only [zero_mul]

theorem residual_energy_eq_punctured (W : 𝒮ℂ) (K : ℝ) :
    sourceGaussEnergy (residualColumns S p hp k) (fun I => c <| ⟮p⟯^k*I) f W K=
      sourceGaussEnergy (residualPool (⟮p⟯^k) (pow_ne_zero k hs.1) S)
        (fun I => if IsCoprime (⟮p⟯^k) I then c <| ⟮p⟯^k*I else 0) f W K := by
  unfold sourceGaussEnergy gaussEnergy
  apply tsum_congr
  intro h
  rw [residual_polynomial_eq_punctured S c f p hp hs hpp k hk h]

end OAI.SevenEighths.CenteredMomentAmplificationErrorPool

namespace OAI.SevenEighths.CenteredMomentAmplificationFamily
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss RayFourExpansion
open CenteredMomentAmplificationShortening CenteredMomentFixedRay CenteredMomentHeckeExpansion
open CenteredMomentHeckeColumnWindow

def amplificationPhase (p : Eis) (k : ℕ) (r : RayRing) : ℂ :=
  (QuadraticAllOddCRT.quadraticRaySign (ActualEisensteinCoordinates.residue p)
    <| QuadraticGaussRay.residueQuotientFour r:ℂ)^k

theorem amplificationPhase_mk (p u : Eis) (k : ℕ) :
    amplificationPhase p k (Ideal.Quotient.mk _ u)=sexticReciprocityPhase p u^k := rfl

theorem amplificationPhase_norm (p : Eis) (k : ℕ) (r : RayRing) :
    ‖amplificationPhase p k r‖≤1 := by
  unfold amplificationPhase QuadraticAllOddCRT.quadraticRaySign
  split_ifs <;> cases k <;> simp

theorem amplificationPhase_expansion (p u : Eis) (k : ℕ)
    (hu : Supported ⟮u⟯) :
    sexticReciprocityPhase p u^k=
      ∑ χ : RayCharacter,phaseCoeff (amplificationPhase p k) χ*rayCharacter χ u := by
  simpa only [supported_rayMask u hu,one_mul,amplificationPhase_mk] using (phase_expansion (amplificationPhase p k) u)

theorem original_column_family (η : Character) (m p : Eis) (k : ℕ)
    (τ : RayCharacter → Character)
    (hτ : ∀ I : EisIdeal,Supported I → ∀ t : ℝ,
      rowWeight η m 1 1 t I*residualCharacter p k (primaryGenerator I)=
        ∑ χ : RayCharacter,phaseCoeff (amplificationPhase p k) χ*heightCoeff (τ χ) t I)
    (C I : EisIdeal) (hI : Supported I) (β : EisIdeal → ℂ) (t : ℝ) :
    β (C*I)*rowWeight η m 1 1 t (C*I)*residualCharacter p k (primaryGenerator I)=
      rowWeight η m 1 1 t C *
        ∑ χ : RayCharacter,phaseCoeff (amplificationPhase p k) χ*(β (C*I)*heightCoeff (τ χ) t I) := by
  rw [map_mul]
  trans rowWeight η m 1 1 t C *
      (β (C*I)*(rowWeight η m 1 1 t I*residualCharacter p k (primaryGenerator I)))
  · ring
  · rw [hτ I hI t,Finset.mul_sum];congr 1;apply Finset.sum_congr rfl;intro χ hχ;ring

end OAI.SevenEighths.CenteredMomentAmplificationFamily

namespace OAI.SevenEighths.CenteredMomentAmplificationErrorEnergy
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss
open CenteredMomentAmplificationGlobal CenteredMomentAmplificationShortening
open CenteredMomentAmplificationSourceError CenteredMomentAmplificationSourceDomain
open CenteredMomentGaussEnergy CenteredMomentGaussNormalization CenteredMomentSourceRow
open CenteredMomentOriginalChildEnergy

section
variable (p : Eis)

def localErrorCost (n : ℕ) : ℝ :=
  if n=5 then (1-(Ideal.absNorm <| Ideal.span {p}:ℝ)⁻¹)^2
  else (Ideal.absNorm <| Ideal.span {p}:ℝ)⁻¹

theorem localErrorCost_nonneg (n : ℕ) : 0≤localErrorCost p n := by
  unfold localErrorCost
  split_ifs <;> positivity

theorem localErrorCost_exact (hp : Prime p) [⟮p⟯.IsMaximal]
    (hs : Supported ⟮p⟯) (hg : goodLambda ∉ ⟮p⟯)
    (hc : ringChar (Eis ⧸ ⟮p⟯)≠2) (n : ℕ) (hn : n=0 ∨ n=5 ∨ n=6)
    (h : Eis) (hh : ¬p∣h) : ‖errorScalar p hp.ne_zero n h‖^2=localErrorCost p n := by
  have he := errorScalar_norms p hp hs hg hc h hh
  rcases hn with rfl|rfl|rfl
  · exact he.1
  · exact he.2.1
  · exact he.2.2

end

theorem finite_original_error_energy (S : EisIdeals) (c : EisIdeal → ℂ)
    (p : Eis) (hp : Prime p) [⟮p⟯.IsMaximal]
    (hs : Supported ⟮p⟯) (hg : goodLambda ∉ ⟮p⟯)
    (hc : ringChar (Eis ⧸ ⟮p⟯)≠2) (hpp : goodLambda^2 ∣ p-1)
    (n : ℕ) (hn : n=0 ∨ n=5 ∨ n=6) (T : ℝ) (hT : 0<T)
    (rows : Finset Eis) (hrows : ∀ h∈rows,¬p∣h)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re)
    (hmajor : ∀ z∈rows,1≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    (∑ h∈rows,‖amplificationError Finset.univ (sourceGenerator S) (sourceGenerator_supported S)
      ((Real.sqrt T:ℂ)⁻¹*c ·)
      (fun I => multiplicity p <| sourceGenerator S I) p (n+1) h‖^2)≤
      localErrorCost p n *
        ((sourceGaussEnergy (residualColumns S p hp <| n+1)
          (fun I => c <| ⟮p⟯^(n+1)*I)
          (fun I => residualCharacter p (n+1) <| primaryGenerator I) W K).re /
          (T/𝒩 ⟮p⟯^(n+1))) := by
  let Q := residualColumns S p hp <| n+1
  let T' := T/𝒩 ⟮p⟯^(n+1)
  let d : supportedColumns Q → ℂ := fun I =>
    c (⟮p⟯^(n+1)*I)*residualCharacter p (n+1) (primaryGenerator I)
  have ht : 0<T' := by
    apply div_pos hT
    apply pow_pos
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hs.1
  have he : (∑ h∈rows,‖amplificationError Finset.univ (sourceGenerator S) (sourceGenerator_supported S)
      ((Real.sqrt T:ℂ)⁻¹*c ·)
      (fun I => multiplicity p <| sourceGenerator S I) p (n+1) h‖^2)=
      localErrorCost p n *∑ h∈rows,
        ‖gaussPolynomial Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
          ((Real.sqrt T':ℂ)⁻¹*d ·) h‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [normalized_source_error_sq S c p hp hs hpp n h T hT,
      localErrorCost_exact p hp hs hg hc n hn h <| hrows h hh]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ <| localErrorCost_nonneg p n
  have hh := finite_energy_le_gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
    ((Real.sqrt T':ℂ)⁻¹*d ·) W K hK rows hW hmajor
  rw [gaussEnergy_central _ _ _ d T' ht] at hh
  exact hh

end OAI.SevenEighths.CenteredMomentAmplificationErrorEnergy

namespace OAI.SevenEighths.CenteredMomentAmplificationFamilyEnergy
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss RayFourExpansion
open CenteredMomentAmplificationShortening CenteredMomentAmplificationFamily
open CenteredMomentHeckeExpansion CenteredMomentHeckeColumnWindow CenteredMomentSourceRow
open CenteredMomentOriginalChildEnergy CenteredMomentGaussEnergy
open CenteredMomentSourceSmoothedAllocation CenteredMomentGaussNormalization

theorem amplification_family_energy (η : Character) (m p : Eis) (k : ℕ)
    (τ : RayCharacter → Character)
    (hτ : ∀ I : EisIdeal,Supported I → ∀ t : ℝ,
      rowWeight η m 1 1 t I*residualCharacter p k (primaryGenerator I)=
        ∑ χ : RayCharacter,phaseCoeff (amplificationPhase p k) χ*heightCoeff (τ χ) t I)
    (Q : EisIdeals) (C : EisIdeal) (hC : C≠0) (β : EisIdeal → ℂ) (t : ℝ)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    (sourceGaussEnergy Q (fun I => β (C*I)*rowWeight η m 1 1 t (C*I))
      (fun I => residualCharacter p k <| primaryGenerator I) W K).re≤
      16*∑ χ : RayCharacter,
        (sourceGaussEnergy Q (fun I => β <| C*I) (heightCoeff (τ χ) t) W K).re := by
  let b := fun χ => rowWeight η m 1 1 t C*phaseCoeff (amplificationPhase p k) χ
  let d : RayCharacter → supportedColumns Q → ℂ := fun χ I => β (C*I)*heightCoeff (τ χ) t I
  have he (I : supportedColumns Q) :
      β (C*I)*rowWeight η m 1 1 t (C*I)*residualCharacter p k (primaryGenerator I)=
        ∑ χ,b χ*d χ I := by
    rw [original_column_family η m p k τ hτ C I (Finset.mem_filter.mp I.property).2 β t,Finset.mul_sum]
    simp only [b,d,mul_assoc]
  have hb (χ : RayCharacter) : ‖b χ‖≤1 := by
    dsimp only [b]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (CenteredMomentFirstTailAggregate.rowWeight_norm_le_one η m 1 1 t C hC) |>.trans
      (phaseCoeff_norm_le _ 1 (amplificationPhase_norm p k ·) χ)
  have hd (χ : RayCharacter) : 0≤(sourceGaussEnergy Q (fun I => β <| C*I) (heightCoeff (τ χ) t) W K).re :=
    sourceGaussEnergy_nonneg _ _ _ W K hK hW
  have hh := smoothed_allocation_energy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q) b d W K hK hW
  change (gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q) _ W K).re≤_
  rw [funext he]
  apply hh.trans
  apply mul_le_mul
  · exact_mod_cast rayCharacter_card_le
  · apply Finset.sum_le_sum
    intro χ hχ
    apply mul_le_of_le_one_left <| hd χ
    nlinarith [hb χ,norm_nonneg (b χ)]
  · exact Finset.sum_nonneg fun χ _ => mul_nonneg (sq_nonneg _) <| hd χ
  · norm_num

end OAI.SevenEighths.CenteredMomentAmplificationFamilyEnergy

namespace OAI.SevenEighths.CenteredMomentAmplificationActiveFactor
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentAmplificationShortening CenteredMomentAmplificationSourceDomain
open CenteredMomentAmplificationSourcePool CenteredMomentSourceRow

def errorMovingExponent (n : ℕ) : ℕ := if n=5 then 0 else 1

section
variable (p u : Eis) (hp : Supported ⟮p⟯) (hu : Supported ⟮u⟯)
  (hcop : IsCoprime p u)
include hp hu hcop

theorem residual_six_unit : residualCharacter p 6 u=residualCharacter p 0 u := by
  have hx := idealRowHom_sixth_mask u ⟮p⟯ hp
  rw [idealRowHom_argument_pow u 6 _ hp,Ideal.isCoprime_span_singleton_iff,ite_eq_left hcop] at hx
  have hphase := supported_phase_sq p u hp hu
  unfold residualCharacter
  grind

theorem residual_seven_unit : residualCharacter p 7 u=residualCharacter p 1 u := by
  have hx := idealRowHom_sixth_mask u ⟮p⟯ hp
  rw [idealRowHom_argument_pow u 6 _ hp,Ideal.isCoprime_span_singleton_iff,ite_eq_left hcop] at hx
  have hphase := supported_phase_sq p u hp hu
  unfold residualCharacter
  grind

theorem error_residual_factor (n : ℕ) (hn : n=0 ∨ n=5 ∨ n=6) :
    residualCharacter p (n+1) u=residualCharacter p (errorMovingExponent n) u := by
  rcases hn with rfl|rfl|rfl
  · rfl
  · exact residual_six_unit p u hp hu hcop
  · exact residual_seven_unit p u hp hu hcop

end

variable (S : EisIdeals) (p : Eis) (hp : Prime p)

theorem residualColumns_coprime
    (k : ℕ) (I : EisIdeal) (hI : I∈residualColumns S p hp k) :
    IsCoprime ⟮p⟯ I := by
  obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hI
  exact residualIdeal_coprime p hp J <| valuationColumns_supported S p k J hJ

theorem residual_column_active
    (hs : Supported ⟮p⟯) (n : ℕ) (hn : n=0 ∨ n=5 ∨ n=6)
    (I : EisIdeal) (hI : I∈residualColumns S p hp (n+1)) :
    residualCharacter p (n+1) (primaryGenerator I)=
      residualCharacter p (errorMovingExponent n) (primaryGenerator I) := by
  have hsI := residualColumns_supported S p hp (n+1) I hI
  apply error_residual_factor p _ hs _ _ n hn
  · rw [primary_span_supported I hsI];exact hsI
  · apply Ideal.isCoprime_span_singleton_iff _ _ |>.mp
    rw [primary_span_supported I hsI]
    apply residualColumns_coprime <;> assumption

end OAI.SevenEighths.CenteredMomentAmplificationActiveFactor

namespace OAI.SevenEighths.CenteredMomentAmplificationActiveFamily
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CompletedGauss CenteredMomentAmplificationShortening
open CenteredMomentAmplificationActiveFactor CenteredMomentAmplificationSourceDomain
open CenteredMomentSourceRow CenteredMomentOriginalChildEnergy CenteredMomentGaussEnergy

theorem actual_error_energy_active (S : EisIdeals) (p : Eis) (hp : Prime p)
    (hs : Supported ⟮p⟯) (n : ℕ) (hn : n=0 ∨ n=5 ∨ n=6)
    (c : EisIdeal → ℂ) (W : 𝒮ℂ) (K : ℝ) :
    sourceGaussEnergy (residualColumns S p hp <| n+1) c
      (fun I => residualCharacter p (n+1) <| primaryGenerator I) W K=
    sourceGaussEnergy (residualColumns S p hp <| n+1) c
      (fun I => residualCharacter p (errorMovingExponent n) <| primaryGenerator I) W K := by
  let Q := residualColumns S p hp <| n+1
  apply congrArg (gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q) · W K)
  funext I
  dsimp only
  rw [residual_column_active S p hp hs n hn I (Finset.mem_filter.mp I.property).1]

end OAI.SevenEighths.CenteredMomentAmplificationActiveFamily
