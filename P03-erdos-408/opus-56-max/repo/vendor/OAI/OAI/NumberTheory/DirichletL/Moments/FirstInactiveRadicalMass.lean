module

public import OAI.NumberTheory.DirichletL.Moments.SecondBlockRadicalHarmonicMass
public import OAI.NumberTheory.DirichletL.Moments.FirstDiscardedEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstInactiveRadicalMass

open ActualEisensteinCubic CenteredMomentCanonicalFirst

variable (C D : Ideal O) (E : Finset (CommonIndex C D)) (a : ℝ)

def inactiveWeight :=
  ‖(UniqueFactorizationMonoid.moebius (∏P∈E,P.val):ℂ)‖/
    Ideal.absNorm (∏P∈E,P.val) ^a

lemma inactiveWeight_nonneg:
    0 ≤ inactiveWeight C D E a:=by
  unfold inactiveWeight
  positivity

lemma inactiveWeight_le_one(ha:0≤a):
    inactiveWeight C D E a≤1:=by
  unfold inactiveWeight
  exact (div_le_self (norm_nonneg _) (Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (by
      have he:=primeSubsetGenerator_ne_zero (fun P:CommonIndex C D=>P.val) E
      simpa only [primeSubsetGenerator,ConcretePrimeRowBridge.span_idealGenerator,
        Ideal.zero_eq_bot] using Ideal.span_singleton_eq_bot.not.mpr he))) ha)).trans (QuadraticInitialBound.norm_ideal_moebius_le_one _)
