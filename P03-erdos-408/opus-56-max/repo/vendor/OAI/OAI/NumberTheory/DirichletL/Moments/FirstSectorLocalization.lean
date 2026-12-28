module

public import OAI.NumberTheory.DirichletL.Moments.FirstLocalization

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstSectorLocalization

open ActualEisensteinCubic EisensteinSchwartzPoisson CenteredMomentFirstDiscardedEnergy CenteredMomentSectorLocalization CenteredMomentFirstScale CenteredMomentCanonicalFirst CenteredMomentFirstReduced CenteredMomentSupportedCorrelation CenteredMomentSourceRow CanonicalQuadraticSieve HeckeFamily CenteredMomentHeckeExpansion

local notation "O" => ActualEisensteinCubic.O

open CenteredMomentFirstLocalization

section
variable (I J : Ideal O) (hI : Supported I) (hJ : Supported J) (W : 𝓢(ℝ,ℂ)) (K X Z ξ : ℝ)

def retainedPair  :=
  ∑ E∈inactiveSubsets I J,canonicalRetainedTerm I J hI hJ E W K
    (firstNominalScale I J (∏ P∈E,P.val) K X) Z ξ

def discardedPair  :=
  ∑ E∈inactiveSubsets I J,canonicalDiscardedTerm I J hI hJ E W K
    (firstNominalScale I J (∏ P∈E,P.val) K X) Z ξ

theorem reducedFirstSum_sector_split (hK : 0<K) :
    reducedFirstSum I J hI hJ W K=canonicalZeroPair I J hI hJ W K+
      retainedPair I J hI hJ W K X Z ξ+discardedPair I J hI hJ W K X Z ξ := by
  unfold reducedFirstSum canonicalZeroPair retainedPair discardedPair
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro E hE
  let Tsec:=firstNominalScale I J (∏ P∈E,P.val) K X
  simp_rw [← normValue_eq_embedding]
  let a := residualGenerator I J
  let b := residualGenerator J I
  let r := activeConductor I J
  have ha := supported_element_ne_zero _ (residualGenerator_supported I J hI)
  have hb := supported_element_ne_zero _ (residualGenerator_supported J I hJ)
  have hr : r≠0 := finitePrimeModulus_ne_zero _
  have hh := lattice_fourier_split W _ (show 0< K/normValue (primeSubsetGenerator (fun P : CommonIndex I J => P.val) E) /normValue (a*(b*r)) from div_pos (div_pos hK (norm_pos _ (Ideal.span_singleton_eq_bot.not.mpr (primeSubsetGenerator_ne_zero _ _))))
        (norm_pos _ (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero ha (mul_ne_zero hb hr)))))
    (tripleFourier a b r ha hb hr (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI))
    (normValue (a*(b*r)))
    (tripleFourier_norm_le_full a b r ha hb hr _ _ _ (activeFunction_norm_le_one I J hI))
    (frequencyRadius Tsec Z ξ)
  let e := primeSubsetGenerator (fun P : CommonIndex I J => P.val) E
  let k := K/normValue e /normValue (a*(b*r))
  let F := tripleFourier a b r ha hb hr (residualCharacter I J hI)
    (residualCharacter J I hJ)⁻¹ (activeFunction I J hI)
  let d := (UniqueFactorizationMonoid.moebius (∏ P∈E,P.val):ℂ)*
    tripleRow a b r (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) e
  change d*((k:ℂ)*∑' h : O,F h*paperRadialFourier W (K/normValue e *normValue h/normValue (a*(b*r))))=
    d*((k:ℂ)*(F 0*paperRadialFourier W 0))+
      d*((k:ℂ)*∑' h : O,(retainedWeight (frequencyRadius Tsec Z ξ) (normValue h):ℂ)*F h*paperRadialFourier W (k*normValue h))+
      d*((k:ℂ)*∑' h : O,(discardedWeight (frequencyRadius Tsec Z ξ) (normValue h):ℂ)*F h*paperRadialFourier W (k*normValue h))
  grind

end

variable (η : Character) (m A : O) (t : ℝ)

section
variable (S : Finset (Ideal O)) (c : Ideal O → ℂ) (W : 𝓢(ℝ,ℂ)) (K X Z ξ : ℝ)

def retainedEnergy  :=
  ∑ I : supportedColumns S,∑ J : supportedColumns S,
    c I*rowWeight η m A 1 t I *star (c J*rowWeight η m A 1 t J) *
      retainedPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K X Z ξ

def discardedEnergy  :=
  ∑ I : supportedColumns S,∑ J : supportedColumns S,
    c I*rowWeight η m A 1 t I *star (c J*rowWeight η m A 1 t J) *
      discardedPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K X Z ξ

end

theorem finiteHeckeEnergy_sector_localized
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : 2 ∣m)
    (S) (c) (W)
    (K X Z ξ) (hK : 0<K) :
    finiteHeckeEnergy η m A t S c W K=
      zeroEnergy η m A t S c W K+retainedEnergy η m A t S c W K X Z ξ+
        discardedEnergy η m A t S c W K X Z ξ := by
  rw [show finiteHeckeEnergy η m A t S c W K = ∑ I : supportedColumns S,∑ J : supportedColumns S, c I*rowWeight η m A 1 t I *star (c J*rowWeight η m A 1 t J) * reducedFirstSum I J (Finset.mem_filter.mp I.property).2 (Finset.mem_filter.mp J.property).2 W K by
      rw [finiteHeckeEnergy_eq η m A t hmLam hm2 S c W K,
        OAI.SevenEighths.CenteredMomentRowNorm.rowEnergy_expand Finset.univ (sourceGenerator S)
          (fun I => c I*rowWeight η m A 1 t I)
          (sourceGenerator_supported S) W K hK]
      apply Finset.sum_congr rfl
      intro I hI
      apply Finset.sum_congr rfl
      intro J hJ
      rwa [sourceGenerator,sourceGenerator,
        primary_span_supported I (Finset.mem_filter.mp I.property).2,
        primary_span_supported J (Finset.mem_filter.mp J.property).2,
        canonical_pair_reduced_poisson]]
  simp_rw [reducedFirstSum_sector_split _ _ _ _ W K X Z ξ hK,mul_add,Finset.sum_add_distrib]
  rfl
