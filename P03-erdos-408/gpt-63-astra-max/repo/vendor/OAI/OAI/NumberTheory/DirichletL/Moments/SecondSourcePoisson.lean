module

public import OAI.NumberTheory.DirichletL.Moments.SourceSmoothedAllocation
public import OAI.NumberTheory.DirichletL.Moments.LiveDomain
public import OAI.NumberTheory.DirichletL.Moments.FirstSectorEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentOriginalChildEnergy
open scoped Classical SchwartzMap
open CenteredMomentGaussEnergy CenteredMomentSourceRow CenteredMomentSourceLiveColumn
open CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentCommonAllocationSum
open CenteredMomentLiveSupport
variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

theorem original_source_punctured_column (S : (ι ⊕ Fin 2) → EisIdeals)
    (hS : ∀ i,∀ I∈S i,I≠0) (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I)
    (C R s I : EisIdeal) (hC : C≠0) (hI : I≠0) (hsC : s∣C)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) :
    (if IsCoprime C I then finiteColumnCoefficient (Fintype.piFinset S)
      (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) <| C*I else 0)=
      ∑ B : actualAllocations S C,frozenCoefficient B C R ν Wslot P*
        finiteColumnCoefficient (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
          (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) I := by
  by_cases hc : IsCoprime C I
  · rw [ite_eq_left hc]
    apply original_source_column <;> assumption
  · rw [ite_eq_right hc]
    symm
    apply Finset.sum_eq_zero
    intro B hB
    have hz : finiteColumnCoefficient (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
        (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) I=0 := by
      by_contra hn
      exact hc (live_column_original_support S hS hp B
        (allocation_data S C B (Finset.mem_filter.mp B.property).1).1 C R I
        (Finset.mem_filter.mp B.property).1 (Finset.mem_filter.mp B.property).2
        ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ hn).2.2
    rw [hz,mul_zero]

def sourceGaussEnergy (Q : EisIdeals) (c f : EisIdeal → ℂ)
    (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
    (fun I : supportedColumns Q => c I*f I) W K

end OAI.SevenEighths.CenteredMomentOriginalChildEnergy

namespace OAI.SevenEighths.CenteredMomentSecondSourceEnergy
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentLiveDomain CenteredMomentHeckeColumnWindow

def secondSourceKernel (I J : EisIdeal) (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  ∑' h : Eis,primaryGaussRow I h*star (primaryGaussRow J h)*
    W (‖ConcreteTraceCRT.eisEmbedding h‖^2/K)

theorem heightCoeff_mul (τ : Character) (t : ℝ) (I J : EisIdeal) :
    heightCoeff τ t (I*J)=heightCoeff τ t I*heightCoeff τ t J := by
  have hpow : ((Ideal.absNorm I:ℂ)*(Ideal.absNorm J:ℂ))^(Complex.I*t)=
      (Ideal.absNorm I:ℂ)^(Complex.I*t)*(Ideal.absNorm J:ℂ)^(Complex.I*t) := by
    exact_mod_cast Complex.mul_cpow_ofReal_nonneg
      (Nat.cast_nonneg <| Ideal.absNorm I:(0:ℝ)≤Ideal.absNorm I)
      (Nat.cast_nonneg <| Ideal.absNorm J:(0:ℝ)≤Ideal.absNorm J) <| Complex.I*t
  simp only [heightCoeff,map_mul,Nat.cast_mul,hpow]
  ring

end OAI.SevenEighths.CenteredMomentSecondSourceEnergy

namespace OAI.SevenEighths.CenteredMomentSecondSourcePoisson
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ConcreteTraceCRT EisensteinSchwartzPoisson
open CenteredMomentGaussEnergy CenteredMomentSourceRow CenteredMomentLiveDomain
open CenteredMomentOriginalChildEnergy CenteredMomentHeckeColumnWindow CenteredMomentPoisson
open CenteredMomentSecondSourceEnergy CenteredMomentSupportedCorrelation

theorem secondSourceKernel_poisson (I J : EisIdeal) (hI : Supported I) (hJ : Supported J)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    secondSourceKernel I J W K=
      (K:ℂ)/((Real.sqrt 𝒩 I:ℂ)*(Real.sqrt 𝒩 J:ℂ))*
        ∑' h : Eis,actualCorrelation (primaryGenerator I) (primaryGenerator J)
          (by rw [primary_span_supported I hI];exact hI)
          (by rw [primary_span_supported J hJ];exact hJ) (-h)*
          paperRadialFourier W (K*‖eisEmbedding h‖^2/
            ‖eisEmbedding <| primaryGenerator I*primaryGenerator J‖^2) := by
  unfold secondSourceKernel
  simp only [primaryGaussRow,dite_eq_left hI,dite_eq_left hJ,gaussRow]
  rw [sextic_gauss_pair_poisson _ _ (supported_span_primaryGenerator_iff I |>.mpr hI)
    (supported_span_primaryGenerator_iff J |>.mpr hJ) W K hK]
  simp only [primary_span_supported I hI,primary_span_supported J hJ]

theorem sourceGaussEnergy_poisson (τ : Character) (t : ℝ)
    (S : EisIdeals) (β : EisIdeal → ℂ)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    sourceGaussEnergy S β (heightCoeff τ t) W K=
      ∑ I : supportedColumns S,∑ J : supportedColumns S,
        β I*heightCoeff τ t I*star (β J*heightCoeff τ t J)*
          ((K:ℂ)/((Real.sqrt 𝒩 (I:EisIdeal):ℂ)*(Real.sqrt 𝒩 (J:EisIdeal):ℂ)))*
            ∑' h : Eis,actualCorrelation (sourceGenerator S I) (sourceGenerator S J)
              (sourceGenerator_supported S I) (sourceGenerator_supported S J) (-h)*
              paperRadialFourier W (K*‖eisEmbedding h‖^2/
                ‖eisEmbedding <| sourceGenerator S I*sourceGenerator S J‖^2) := by
  rw [sourceGaussEnergy,gaussEnergy_poisson _ _ _ _ W K hK]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  simp only [sourceGenerator,primary_span_supported I (Finset.mem_filter.mp I.property).2,
    primary_span_supported J (Finset.mem_filter.mp J.property).2]
  ring

end OAI.SevenEighths.CenteredMomentSecondSourcePoisson
