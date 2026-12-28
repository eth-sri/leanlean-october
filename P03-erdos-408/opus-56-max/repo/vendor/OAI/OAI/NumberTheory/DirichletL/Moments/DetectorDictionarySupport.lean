module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionary
public import OAI.NumberTheory.DirichletL.Detector.RayPoolGood

public section

namespace OAI

open Filter

open scoped Classical

namespace SevenEighths.CenteredMomentDetectorDictionary

open HeckeFamily CenteredMomentPrimeSlot

theorem eventually_primePool_power_coprime (η : Character) (a ell : ℝ) (ha : 0<a) (hell : 0<ell) :
    ∀ᶠZ : ℝ in atTop,∀(M : Ideal O)(H : Subgroup (O⧸M)ˣ)(W : ℝ→ℂ)(b : ℝ),
      Function.support W⊆Set.Ici a →
      ∀P∈primePool M H b (Z^ell),W ((P.absNorm:ℝ)/ Z^ell)≠0→IsCoprime P η.modulus :=
  (tendsto_rpow_atTop hell).eventually (show ∀ᶠD : ℝ in atTop,∀(M : Ideal O)(H : Subgroup (O⧸M)ˣ)(W : ℝ→ℂ)(b : ℝ), Function.support W⊆Set.Ici a → ∀P∈primePool M H b D,W ((P.absNorm:ℝ)/D)≠0→IsCoprime P η.modulus by
      filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (η.modulus.absNorm/a)] with D hD hlarge
      intro M H W b hs P hP hW
      apply ProbeRaySlots.prime_coprime_of_norm_gt η ⟨P, (Finset.mem_filter.mp hP).2.1⟩
      exact (show (η.modulus.absNorm:ℝ)<a*D by
          have hh := (div_lt_iff₀ ha).mp hlarge
          nlinarith).trans_le ((le_div_iff₀ hD).mp (hs hW)))
