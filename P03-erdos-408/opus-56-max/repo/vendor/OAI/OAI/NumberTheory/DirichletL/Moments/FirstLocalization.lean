module

public import OAI.NumberTheory.DirichletL.Moments.FirstTailAggregate
public import OAI.NumberTheory.DirichletL.Moments.FirstEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstLocalization

open ActualEisensteinCubic EisensteinSchwartzPoisson CenteredMomentFirstDiscardedEnergy CenteredMomentSectorLocalization CenteredMomentFirstScale CenteredMomentCanonicalFirst CenteredMomentFirstReduced CenteredMomentSupportedCorrelation CenteredMomentSourceRow CanonicalQuadraticSieve HeckeFamily CenteredMomentHeckeExpansion

local notation "O" => ActualEisensteinCubic.O

theorem weighted_fourier_summable (W : 𝓢(ℝ,ℂ)) (k) (hk : 0<k)
    (c w : O → ℂ) (B) (hc : ∀ h,‖c h‖≤B) (hw : ∀ h,‖w h‖≤1) :
    Summable (fun h : O => w h*c h*paperRadialFourier W (k*normValue h)) := by
  have hs := paperRadialFourier_lattice_summable_norm W k hk
  simp_rw [← normValue_eq_embedding] at hs
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hs.mul_left B)
  intro h
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (norm_nonneg _) (hw h)).trans (hc h)) (norm_nonneg _)

theorem retained_complex_norm (R q) : ‖(retainedWeight R q:ℂ)‖≤1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (retainedWeight_nonneg R q)]
  exact (retainedWeight_bounds R q).2

theorem lattice_fourier_split (W : 𝓢(ℝ,ℂ)) (k) (hk : 0<k)
    (c : O → ℂ) (B) (hc : ∀ h,‖c h‖≤B) (R) :
    ∑' h : O,c h*paperRadialFourier W (k*normValue h) =
      c 0*paperRadialFourier W 0+
        ∑' h : O,(retainedWeight R (normValue h):ℂ)*c h*paperRadialFourier W (k*normValue h) +
        ∑' h : O, discardedWeight R (normValue h) *c h*paperRadialFourier W (k*normValue h) := by
  have hs := weighted_fourier_summable W k hk c (fun _ => 1) B hc (by simp)
  simp only [one_mul] at hs
  rw [hs.tsum_eq_add_tsum_ite 0]
  have hzero : normValue 0=0 := by simp [normValue]
  simp only [hzero,mul_zero]
  rw [add_assoc,← (weighted_fourier_summable W k hk c (fun h => (retainedWeight R (normValue h))) B hc
        (fun h => retained_complex_norm R _)).tsum_add (weighted_fourier_summable W k hk c (fun h => (discardedWeight R (normValue h):ℂ)) B hc
        (fun h => by
            rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (discardedWeight_nonneg R (OAI.SevenEighths.CenteredMomentSectorLocalization.normValue h))]
            exact (discardedWeight_bounds R (OAI.SevenEighths.CenteredMomentSectorLocalization.normValue h)).2))]
  congr 1
  apply tsum_congr
  intro h
  by_cases hh : h=0
  · subst h
    simp only [ite_true,hzero,
      retainedWeight_zero_nonpos R 0 le_rfl,discardedWeight_zero_nonpos R 0 le_rfl,
      Complex.ofReal_zero,zero_mul,add_zero]
  · rw [ite_eq_right hh]
    have hp : 0<normValue h := norm_pos _ (Ideal.span_singleton_eq_bot.not.mpr hh)
    have he : retainedWeight R (normValue h) +(discardedWeight R (normValue h):ℂ)=1 := by
      exact_mod_cast retained_add_discarded R (normValue h) hp
    grind

section
variable (I J : Ideal O) (hI : Supported I) (hJ : Supported J)

section
variable (E : Finset (CommonIndex I J)) (W : 𝓢(ℝ,ℂ)) (K : ℝ)

def canonicalRetainedTerm (Tsec Z ξ)  :=
  let e := primeSubsetGenerator (fun P => P.val) E
  let a := residualGenerator I J
  let b := residualGenerator J I
  let r := activeConductor I J
  let k := K/normValue e
  UniqueFactorizationMonoid.moebius (∏ P∈E,P.val) *
    tripleRow a b r (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) e*
    ((k/normValue (a*(b*r)):ℝ) *∑' h : O,
      retainedWeight (frequencyRadius Tsec Z ξ) (normValue h) *
        tripleFourier a b r (supported_element_ne_zero _ (residualGenerator_supported I J hI))
          (supported_element_ne_zero _ (residualGenerator_supported J I hJ)) (finitePrimeModulus_ne_zero _)
          (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) h*
        paperRadialFourier W (k/normValue (a*(b*r)) *normValue h))

def canonicalZeroTerm  :=
  let e := primeSubsetGenerator (fun P => P.val) E
  let a := residualGenerator I J
  let b := residualGenerator J I
  let r := activeConductor I J
  let k := K/normValue e
  UniqueFactorizationMonoid.moebius (∏ P∈E,P.val) *
    tripleRow a b r (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) e*
    ((k/normValue (a*(b*r)):ℝ) *
      (tripleFourier a b r (supported_element_ne_zero _ (residualGenerator_supported I J hI))
        (supported_element_ne_zero _ (residualGenerator_supported J I hJ)) (finitePrimeModulus_ne_zero _)
        (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) 0*paperRadialFourier W 0))

end

def canonicalZeroPair
    (W) (K)  :=
  ∑ E∈inactiveSubsets I J,canonicalZeroTerm I J hI hJ E W K

end

def zeroEnergy (η) (m A) (t)
    (S) (c : Ideal O → ℂ) (W) (K)  :=
  ∑ I : supportedColumns S,∑ J : supportedColumns S,
    c I*rowWeight η m A 1 t I *star (c J*rowWeight η m A 1 t J) *
      canonicalZeroPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K
