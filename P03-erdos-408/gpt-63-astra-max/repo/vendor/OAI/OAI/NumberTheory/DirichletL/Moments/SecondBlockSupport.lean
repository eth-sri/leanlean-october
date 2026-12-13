module

public import OAI.NumberTheory.DirichletL.Moments.SecondPhysicalWindow
public import OAI.NumberTheory.DirichletL.Moments.SecondMaskedWindow

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondCanonicalScalar
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency
open CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst CenteredMomentPartition
open CenteredMomentPartitionNorm CenteredMomentSectorLocalization CenteredMomentSupport

variable (C D : EisIdeal)

def normalizer (U : Finset <| CommonIndex C D) : ℝ :=
  partitionNormalizer (commonPrime C D) (leftExponent C D) (rightExponent C D) U

theorem normalizer_pos (hC : Supported C) (U : Finset <| CommonIndex C D) :
    0<normalizer C D U := by
  rw [normalizer,partitionNormalizer_eq_norm_ratio _ (commonPrime_supported C D hC) _ _
    (leftExponent_pos C D) <| rightExponent_pos C D]
  exact div_pos (commonIdeal_norm_pos _ (commonPrime_supported C D hC) _ _)
    <| unitIdeal_norm_pos _ (commonPrime_supported C D hC) _

variable (hC : Supported C) (hD : Supported D)
  (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
  (U : Finset <| CommonIndex C D) (R : ℝ) (h : Eis)

def retainedScalar : ℂ :=
  canonicalPartitionScalar C D U (nonunitFrequencyGenerator C D U*h)*
    (retainedWeight R <| normValue <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*h:ℂ)

include hCD in
theorem actual_retained_scalar_norm :
    ‖retainedScalar C D U R h*idealCorrelation C D hC hD
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*h)‖≤1 := by
  have hs := actual_ideal_partition_scalar C D hC hD hCD U <| nonunitFrequencyGenerator C D U*h
  have hw := retainedWeight_bounds R <| normValue <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*h
  rw [retainedScalar,mul_right_comm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw.1]
  exact mul_le_of_le_one_left hw.1 (by simpa only [mul_assoc] using hs) |>.trans hw.2

end OAI.SevenEighths.CenteredMomentSecondCanonicalScalar

namespace OAI.SevenEighths.CenteredMomentSecondIdealBlockBound
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss CenteredMomentSecondSectorColumns
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalScalar
open CenteredMomentLogDyadic CenteredMomentSmooth CenteredMomentSupport
open CenteredMomentSecondNonexceptional CenteredMomentRestrictedEnergy CenteredMomentSecondScaled
open CenteredMomentChildAssembly CenteredMomentMobiusRegroup CenteredMomentHeckeColumnWindow
open CenteredMomentSectorLocalization RayFourExpansion

theorem logAnnulus_enclosure (x : ℝ) (hx : logAnnulus x≠0) : |x|≤Real.log 4 := by
  have hh := logAnnulus_support hx
  grind

theorem actual_nonexceptional_block_bound (W : 𝒮ℂ) (decay J₁ J₂ : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ r : ℝ,0<r →
      ∀ (η : Character) (t : ℝ) (S : EisIdeals) (β : EisIdeal→ℂ)
        (C D : EisIdeal) (hC : Supported C) (hD : Supported D),
      primeSupport C=primeSupport D →
      ∀ (U : Finset <| CommonIndex C D) (R : ℝ) (rows : Finset Eis)
        (ρ x : Eis→ℝ) (u : sectorPool C hC.1 S→ℝ) (v : sectorPool D hD.1 S→ℝ)
        (Q : EisIdeal) (m : Eis) (χ₀ : RayCharacter),
      Q≤⟮(72:Eis)⟯ → ConcretePrimeRowBridge.goodLambda∣m → (2:Eis)∣m →
      let A := commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
      let c := fun I : sectorPool C hC.1 S=>β (C*I)*heightCoeff η t I
      let d := fun J : sectorPool D hD.1 S=>β (D*J)*heightCoeff η t J
      (∀ z∈rows,nonexceptional η χ₀ Q m A z) →
      ∀ (Φ : 𝒮ℂ) (H : ℝ),0<H →
      (∀ z : Eis,0≤(Φ <| normValue z/H).re) →
      (∀ z∈rows,1≤(Φ <| normValue z/H).re) →
      ∀ E₁ E₂ : EisIdeal→ℝ,
      (∀ L∈divisorPool Finset.univ fun J : sectorPool D hD.1 S=>(J:EisIdeal),0≤E₁ L) →
      (∀ L∈divisorPool Finset.univ fun J : sectorPool D hD.1 S=>(J:EisIdeal),0≤E₂ L) →
      (∀ L∈divisorPool Finset.univ fun J : sectorPool D hD.1 S=>(J:EisIdeal),∀ χ : RayCharacter,∀ w : ℝ,
        restrictedEnergy (nonexceptional η χ Q m A) Finset.univ (sectorElement C hC.1 S)
          (fun I=>divisorCoefficient L (sectorElement C hC.1 S)
            (movingCoefficient A (sectorElement C hC.1 S) c) χ I*columnPhase logAnnulus (u I) w) Φ H≤
              (E₁ L*(1+‖w‖)^J₁)^2) →
      (∀ L∈divisorPool Finset.univ fun J : sectorPool D hD.1 S=>(J:EisIdeal),∀ χ : RayCharacter,∀ w : ℝ,
        restrictedEnergy (nonexceptional η χ Q m A) Finset.univ (sectorElement D hD.1 S)
          (fun J=>divisorCoefficient L (sectorElement D hD.1 S)
            (movingCoefficient A (sectorElement D hD.1 S) d) χ J*star (columnPhase logAnnulus (v J) w)) Φ H≤
              (E₂ L*(1+‖w‖)^J₂)^2) →
      (1+r)^decay*‖∑ z∈rows,retainedScalar C D U R z*
        ∑ I : sectorPool C hC.1 S,∑ J : sectorPool D hD.1 S,
          (if IsCoprime (I:EisIdeal) (J:EisIdeal) then
            idealCorrelation (C*I) (D*J)
              (supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
              (supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) <| A*z else 0)*
            (c I*star (d J))*wholeKernel W (fun _=>logAnnulus) r (ρ z) (x z) (u I) (v J)‖≤
        B*∑ L∈divisorPool Finset.univ fun J : sectorPool D hD.1 S=>(J:EisIdeal),
          ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖*(E₁ L*E₂ L) := by
  obtain ⟨B,hB,hbound⟩ := whole_kernel_nonexceptional_second_bound W (fun _=>logAnnulus)
    (fun _=>Real.log 4) (fun _=>Real.log_nonneg <| by norm_num) (fun _ x hx=>logAnnulus_enclosure x hx)
    decay J₁ J₂
  refine ⟨B,hB,?_⟩
  intro r hr η t S β C D hC hD hCD U R rows ρ x u v Q m χ₀ hQ hmLam hm2
  dsimp only
  intro hrows Φ H hH hΦ hmajor E₁ E₂ hE₁ hE₂ hleft hright
  have hcopD (J : sectorPool D hD.1 S) :
      IsCoprime (primaryGenerator C*primaryGenerator D) <| sectorElement D hD.1 S J := by
    simpa only [mul_comm] using sectorElement_coprime D C hD hC hCD.symm S J
  have he := hbound r hr rows Finset.univ Finset.univ (primaryGenerator C) (primaryGenerator D)
    (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U)
    (sectorElement C hC.1 S) (sectorElement D hD.1 S)
    (supported_span_primaryGenerator_iff C |>.mpr hC) (supported_span_primaryGenerator_iff D |>.mpr hD)
    (sectorElement_supported C hC.1 S) (sectorElement_supported D hD.1 S)
    (primaryGenerator_spec C <| supported_primaryGenerator_ne_zero C hC).2
    (primaryGenerator_spec D <| supported_primaryGenerator_ne_zero D hD).2
    (sectorElement_primary C hC.1 S) (sectorElement_primary D hD.1 S)
    (sectorElement_coprime C D hC hD hCD S) hcopD
    (retainedScalar C D U R) (fun I=>β (C*I)*heightCoeff η t I)
    (fun J=>β (D*J)*heightCoeff η t J) u v ρ x η χ₀ Q m hQ hmLam hm2 hrows
    (fun z _=>actual_retained_scalar_norm C D hC hD hCD U R z)
    (fun z _=>logAnnulus_norm _) (fun z _=>logAnnulus_norm _)
    Φ H hH (by simpa only [normValue_eq_embedding] using hΦ)
    (by simpa only [normValue_eq_embedding] using hmajor) E₁ E₂
  have hcop (I : sectorPool C hC.1 S) (J : sectorPool D hD.1 S) :
      IsCoprime (sectorElement C hC.1 S I) (sectorElement D hD.1 S J) ↔
        IsCoprime (I:EisIdeal) (J:EisIdeal) := by
    rw [←Ideal.isCoprime_span_singleton_iff,sectorElement_span,sectorElement_span]
  simp only [hcop,sectorElement_span,show spans (sectorElement D hD.1 S) = fun i => i.val from
    funext (sectorElement_span D hD.1 S)] at he
  specialize he hE₁ hE₂ hleft hright
  simpa only [idealCorrelation,primaryGenerator_mul,sectorElement] using he

end OAI.SevenEighths.CenteredMomentSecondIdealBlockBound

namespace OAI.SevenEighths.CenteredMomentSecondRadicalBlock
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentSecondSectorColumns CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalScalar
open CenteredMomentLogDyadic CenteredMomentSmooth CenteredMomentSupport
open CenteredMomentRestrictedEnergy CenteredMomentMobiusRegroup CenteredMomentHeckeColumnWindow
open CenteredMomentSectorLocalization RayFourExpansion CenteredMomentSecondMaskedWindow
open CenteredMomentSecondWindowBudget CenteredMomentRestrictedSource CenteredMomentFirstSectors
open CenteredMomentSecondWindowSource CenteredMomentSecondIdealBlockBound

theorem actual_block_from_masked_source (W : 𝒮ℂ) (decay J₁ J₂ : ℕ) :
    ∃B:ℝ,0≤B ∧ ∀r:ℝ,0<r →
      ∀(η:Character) (τ:RayCharacter→Character) (t:ℝ) (S:EisIdeals) (β:EisIdeal→ℂ)
        (C D:EisIdeal) (hC:Supported C) (hD:Supported D),
      primeSupport C=primeSupport D → ∀U:Finset <| CommonIndex C D,
      let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
      (∀χ:RayCharacter,∀I:EisIdeal,Supported I → IsCoprime C I ∨ IsCoprime D I → ∀v:ℝ,
        heightCoeff (τ χ) v I=heightCoeff η v I*idealRowHom A I*rayCharacter χ (primaryGenerator I)) →
      ∀(R:ℝ) (rows:Finset Eis) (ρ x:Eis→ℝ) (X Y:ℝ),0<X → 0<Y →
      ∀(Q:EisIdeal) (m:Eis) (χ₀:RayCharacter),Q≤⟮(72:Eis)⟯ →
      ConcretePrimeRowBridge.goodLambda∣m → (2:Eis)∣m →
      (∀z∈rows,nonexceptional η χ₀ Q m A z) →
      ∀(Φ:𝒮ℂ) (H:ℝ),0<H →
      (∀z:Eis,0≤(Φ <| normValue z/H).re) → (∀z∈rows,1≤(Φ <| normValue z/H).re) →
      ∀E₁ E₂:EisIdeal→ℝ,
      (∀L,0≤E₁ L) → (∀L,0≤E₂ L) →
      (∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),∀χ:RayCharacter,∀v:ℝ,
        sourceRestrictedEnergy (nonexceptional η χ Q m A) (residualPool C hC.1 S)
          (fun I=>if IsCoprime C I ∧ L∣I then β <| C*I else 0)
          (heightCoeff (τ χ) v) Φ H≤E₁ L*(1+‖v‖)^(2*J₁)) →
      (∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),∀χ:RayCharacter,∀v:ℝ,
        sourceRestrictedEnergy (nonexceptional η χ Q m A) (residualPool D hD.1 S)
          (fun I=>if IsCoprime D I ∧ L∣I then β <| D*I else 0)
          (heightCoeff (τ χ) v) Φ H≤E₂ L*(1+‖v‖)^(2*J₂)) →
      (1+r)^decay*‖∑z∈rows,retainedScalar C D U R z*
        ∑I:sectorPool C hC.1 S,∑J:sectorPool D hD.1 S,
          (if IsCoprime (I:EisIdeal) (J:EisIdeal) then
            idealCorrelation (C*I) (D*J)
              (supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
              (supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) <| A*z else 0)*
            (β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J))*
              wholeKernel W (fun _=>logAnnulus) r (ρ z) (x z)
                (Real.log <| 𝒩 (I:EisIdeal)/X)
                (Real.log <| 𝒩 (J:EisIdeal)/Y)‖≤
        B*∑L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),
          ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖*
            (windowBudget J₁ t (E₁ L)*windowBudget J₂ t (E₂ L)) := by
  obtain ⟨B,hB,hbound⟩:=actual_nonexceptional_block_bound W decay J₁ J₂
  refine ⟨B,hB,?_⟩
  intro r hr η τ t S β C D hC hD hCD U A hτ R rows ρ x X Y hX hY Q m χ₀ hQ hmLam hm2
    hrows Φ H hH hΦ hmajor E₁ E₂ hE₁ hE₂ hleft hright
  apply hbound r hr η t S β C D hC hD hCD U R rows ρ x
    (fun I=>Real.log <| 𝒩 (I:EisIdeal)/X)
    (fun J=>Real.log <| 𝒩 (J:EisIdeal)/Y) Q m χ₀ hQ hmLam hm2 hrows Φ H hH hΦ hmajor
    (fun L=>windowBudget J₁ t <| E₁ L) (fun L=>windowBudget J₂ t <| E₂ L)
    (fun L _=>windowBudget_nonneg _ _ _) fun L _=>windowBudget_nonneg _ _ _
  · intro L hL χ w
    exact original_window_from_masked_source η (τ χ) χ A C hC
      (fun I hi hc v=>hτ χ I hi (Or.inl hc) v) S β L _ t w X hX J₁ Φ H hH
      (by simpa only [normValue_eq_embedding] using hΦ) (E₁ L) (hE₁ L) (hleft L hL χ) |>.trans
        <| shifted_window_budget J₁ t w (E₁ L) <| hE₁ L
  · intro L hL χ w
    simp only [star_logAnnulus_column]
    exact original_window_from_masked_source η (τ χ) χ A D hD
      (fun I hi hc v=>hτ χ I hi (Or.inr hc) v) S β L _ t (-w) Y hY J₂ Φ H hH
      (by simpa only [normValue_eq_embedding] using hΦ) (E₂ L) (hE₂ L) (hright L hL χ) |>.trans
        <| conjugate_shifted_window_budget J₂ t w (E₂ L) <| hE₂ L

end OAI.SevenEighths.CenteredMomentSecondRadicalBlock

namespace OAI.SevenEighths.CenteredMomentSecondPhysicalBlock
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondSectorColumns
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit
open CenteredMomentSecondCanonicalScalar CenteredMomentSecondSectorRetained
open CenteredMomentSecondPhysicalWindow CenteredMomentSecondWholeKernel CenteredMomentLogDyadic
open CenteredMomentSmooth CenteredMomentSupport CenteredMomentSectorLocalization
open CenteredMomentHeckeColumnWindow

def outerScalar (C D : EisIdeal) (K : ℝ) (n : Fin 4→ℤ) : ℝ :=
  K/(Real.sqrt 𝒩 C*Real.sqrt 𝒩 D*
    Real.sqrt (dyadicScale <| n 2)*Real.sqrt (dyadicScale <| n 3))

section
variable (η : Character) (t : ℝ) (S : EisIdeals) (β : EisIdeal→ℂ) (C D : EisIdeal)
  (hC : Supported C) (hD : Supported D) (U : Finset <| CommonIndex C D) (R : ℝ) (rows : Finset Eis)
  (W : 𝒮ℂ) (K : ℝ) (n : Fin 4→ℤ)

def physicalBlock : ℂ :=
  let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
  ∑z∈rows,if canonicalPartition C D U <| nonunitFrequencyGenerator C D U*z then
    ∑I:sectorPool C hC.1 S,∑J:sectorPool D hD.1 S,
      (if IsCoprime (I:EisIdeal) (J:EisIdeal) then
        idealCorrelation (C*I) (D*J)
          (supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
          (supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) <| A*z else 0)*
      (β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J))*
      (physicalKernel C D W K R (A*z) I J*
        ((dyadicWeight (n 0) (secondEffectiveScale C D A K)*dyadicWeight (n 1) (normValue z)*
          dyadicWeight (n 2) 𝒩 (I:EisIdeal)*
          dyadicWeight (n 3) 𝒩 (J:EisIdeal):ℝ):ℂ)) else 0

def normalizedBlock : ℂ :=
  let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
  ∑z∈rows,retainedScalar C D U R z*
    ∑I:sectorPool C hC.1 S,∑J:sectorPool D hD.1 S,
      (if IsCoprime (I:EisIdeal) (J:EisIdeal) then
        idealCorrelation (C*I) (D*J)
          (supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
          (supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) <| A*z else 0)*
      (β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J))*
      wholeKernel W (fun _=>logAnnulus)
        (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
        (Real.log <| secondEffectiveScale C D A K/dyadicScale (n 0))
        (Real.log <| normValue z/dyadicScale (n 1))
        (Real.log <| 𝒩 (I:EisIdeal)/dyadicScale (n 2))
        (Real.log <| 𝒩 (J:EisIdeal)/dyadicScale (n 3))

end

private lemma physicalBlock_scalar (a b c d e f : ℂ) (hb : b ≠ 0) :
    c * d * (a * e * f) = a * b * (b⁻¹ * e * (c * d * f)) := by
  field_simp

theorem physicalBlock_eq (η : Character) (t : ℝ) (S : EisIdeals) (β : EisIdeal→ℂ)
    (C D : EisIdeal) (hC : Supported C) (hD : Supported D) (U : Finset <| CommonIndex C D)
    (R : ℝ) (rows : Finset Eis) (hrows : ∀z∈rows,z≠0)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K) (n : Fin 4→ℤ) :
    physicalBlock η t S β C D hC hD U R rows W K n=
      (outerScalar C D K n:ℂ)*(normalizer C D U:ℂ)*
        normalizedBlock η t S β C D hC hD U R rows W K n := by
  have hA :=
    mul_ne_zero (commonFrequencyGenerator_ne_zero C D hC) <| nonunitFrequencyGenerator_ne_zero C D hC U
  unfold physicalBlock normalizedBlock
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  simp_rw [physical_kernel_dyadic C D _ _ hC hD
    (sectorPool_supported C hC.1 S _) (sectorPool_supported D hD.1 S _)
    _ z hA (hrows z hz) W K R hK n]
  have hn := Complex.ofReal_ne_zero.mpr (normalizer_pos C D hC U).ne'
  simp only [outerScalar,Complex.ofReal_div,Complex.ofReal_mul,retainedScalar,canonicalPartitionScalar]
  simp only [normalizer] at hn ⊢
  by_cases hp : canonicalPartition C D U (nonunitFrequencyGenerator C D U*z)
  · simp only [hp,ite_true]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    exact physicalBlock_scalar _ _ _ _ _ _ hn
  · simp [*]

end OAI.SevenEighths.CenteredMomentSecondPhysicalBlock

namespace OAI.SevenEighths.CenteredMomentSecondBlockSupport
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss CenteredMomentSecondCanonical
open CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit
open CenteredMomentSecondCanonicalScalar CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondSectorFrequency CenteredMomentSecondWholeKernel
open CenteredMomentSectorLocalization CenteredMomentLogDyadic CenteredMomentSmooth
open CenteredMomentSupport

variable (η : Character) (t : ℝ) (S : EisIdeals) (β : EisIdeal→ℂ) (C D : EisIdeal)
  (hC:Supported C) (hD:Supported D) (hCD:primeSupport C=primeSupport D)
  (U:Finset <| CommonIndex C D) (R:ℝ) (rows:Finset Eis)
include hCD

section
variable (W:𝒮ℂ) (K:ℝ) (n:Fin 4→ℤ)

theorem normalizedBlock_zero_of_common (hz:∀z∈rows,idealCorrelation C D hC hD
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*z)=0) :
    normalizedBlock η t S β C D hC hD U R rows W K n=0 := by
  unfold normalizedBlock
  apply Finset.sum_eq_zero
  intro z hzr
  let F:Eis→EisIdeal→EisIdeal→ℂ:=fun _ I J=>
    wholeKernel W (fun _=>logAnnulus)
      (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
      (Real.log <| secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K/
        dyadicScale (n 0)) (Real.log <| normValue z/dyadicScale (n 1))
      (Real.log <| 𝒩 I/dyadicScale (n 2))
      <| Real.log <| 𝒩 J/dyadicScale (n 3)
  simpa only [sectorFrequency,F,mul_zero] using congrArg (retainedScalar C D U R z*·) <| sectorFrequency_zero_of_common η t S β C D hC hD hCD F
    (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*z) <| hz z hzr

theorem normalizedBlock_nonzero_common
    (hne:normalizedBlock η t S β C D hC hD U R rows W K n≠0) :
    ∃z∈rows,idealCorrelation C D hC hD
      (commonFrequencyGenerator C D*(nonunitFrequencyGenerator C D U*z))≠0 := by
  by_contra hn
  push Not at hn
  apply hne
  exact normalizedBlock_zero_of_common η t S β C D hC hD hCD U R rows W K n
    fun z hz=>by simpa only [mul_assoc] using hn z hz

end

theorem physicalBlock_nonzero_common (hrows:∀z∈rows,z≠0)
    (W:𝒮ℂ) (K:ℝ) (hK:0<K) (n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    ∃z∈rows,idealCorrelation C D hC hD
      (commonFrequencyGenerator C D*(nonunitFrequencyGenerator C D U*z))≠0 := by
  rw [physicalBlock_eq η t S β C D hC hD U R rows hrows W K hK n] at hne
  exact normalizedBlock_nonzero_common η t S β C D hC hD hCD U R rows W K n
    <| right_ne_zero_of_mul hne

end OAI.SevenEighths.CenteredMomentSecondBlockSupport

namespace OAI.SevenEighths.CenteredMomentSecondPhysicalCost
open scoped Classical

lemma logb_sqrt (Z x:ℝ) (hx:0<x) : Real.logb Z (Real.sqrt x)=Real.logb Z x/2 := by
  rw [Real.sqrt_eq_rpow,Real.logb_rpow_eq_mul_logb_of_pos hx]
  ring

end OAI.SevenEighths.CenteredMomentSecondPhysicalCost
