module

public import OAI.NumberTheory.DirichletL.Moments.SecondNonexceptionalScalar

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondRetainedRatioScalar

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondPhysicalBlock CenteredMomentSecondCanonicalScalar CenteredMomentSecondCanonical CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalLedger CenteredMomentSecondWholeKernel CenteredMomentSectorLocalization CenteredMomentSecondRadicalBudget

local notation "O" => HeckeFamily.O

open CenteredMomentSecondNonexceptionalScalar

theorem ratio_penalty_le (r a:ℝ) (hr:0<r) (_ha:0≤a) (ha1:a≤1) :
    r/(1+r)* max 1 (1/r) ^a≤1 := by
  by_cases h:r≤1
  · have hi:1≤1/r:=(le_div_iff₀ hr).mpr (by linarith)
    rw [max_eq_right hi]
    calc
      _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hi ha1) (by positivity)
      _=1/(1+r):=by field_simp
      _≤1:=(div_le_one (by positivity)).mpr (by linarith)
  · rw [max_eq_left ((div_le_one hr).mpr (by linarith)),Real.one_rpow,mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)

def retainedRatio (n:Fin 4→ℤ) :=
  dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))

theorem actual_source_envelope_scalar_ratio (η)(t)(S:Finset (Ideal O))(β:Ideal O→ℂ)
    (C D:Ideal O)(hC:Supported C)(hD:Supported D)(U)
    (R)(rows:Finset O)(W)(K)(hK:0<K)(n)
    (Hsource)(hsource:∀I,β I≠0→(I.absNorm:ℝ)≤Hsource)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0)
    (a:ℝ)(ha:0≤a)(ha1:a≤1) :
    outerScalar C D K n*normalizer C D U /Real.sqrt (C.absNorm *D.absNorm)*
      childEnvelope η C D U n/
      (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))*
      max 1 (1/retainedRatio n) ^a≤
    4* fixedFactor *η.modulus.absNorm*Hsource/Real.sqrt (C.absNorm *D.absNorm) := by
  apply (show outerScalar C D K n*normalizer C D U /Real.sqrt ((C.absNorm:ℝ)*D.absNorm)* childEnvelope η C D U n/ (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))* max 1 (1/retainedRatio n) ^a≤ (fixedFactor:ℝ)*η.modulus.absNorm*Real.sqrt (dyadicScale (n 2)*dyadicScale (n 3)) by
      have hn (i:Fin 4):0<dyadicScale (n i):=dyadicScale_pos _
      let r:=dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))
      have hr := div_pos (mul_pos (hn 0) (hn 1)) (mul_pos (hn 2) (hn 3))
      rw [outerScalar,normalizer,actual_partitionNormalizer C D hC]
      change _≤fixedFactor*η.modulus.absNorm*Real.sqrt (dyadicScale (n 2)*dyadicScale (n 3))
      rw [childEnvelope,scalar_cancel _ _ _ _ _ _ _ _ _ r _ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC.1)) (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD.1))
        (dyadicScale_pos _) (dyadicScale_pos _) (by
            rw [map_prod,Nat.cast_prod]
            apply Finset.prod_pos
            intro P hP
            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
              (by rw [←commonPrime_span C D hC P]; exact (commonPrime_supported C D hC P).1))) hr.le, ←show secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K= K*(Ideal.span {commonFrequencyGenerator C D}).absNorm* (Ideal.span {nonunitFrequencyGenerator C D U}).absNorm/(C.absNorm*D.absNorm) by
          rw [secondEffectiveScale,←normValue_eq_embedding,normValue_mul]
          dsimp only [normValue]
          ring]
      calc
        _= fixedFactor*η.modulus.absNorm*Real.sqrt (dyadicScale (n 2)*dyadicScale (n 3)) *
          (secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K*
            dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)) /(1+r)* max 1 (1/r) ^a):=by
          dsimp only [retainedRatio,r];ring
        _≤_:=by
          simpa  using mul_le_mul_of_nonneg_left (show secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K* dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)) /(1+r)* max 1 (1/r) ^a≤1 by
              apply le_trans _ (ratio_penalty_le r a hr ha ha1)
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right ((show secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K< dyadicScale (n 0) by
                        obtain ⟨z,hzr,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
                        split_ifs at hz with hpart
                        · obtain ⟨I,hI,hIs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
                          obtain ⟨J,hJ,hterm⟩:=Finset.exists_ne_zero_of_sum_ne_zero hIs
                          exact (dyadicWeight_support (n 0) ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp hterm).2)).2)).1).1).1)).2
                        grind).le) (dyadicScale_pos _).le) (mul_pos (hn 2) (hn 3)).le) (by positivity)) (Real.rpow_nonneg (by positivity) _))
            (by positivity)).trans
  have hh:=mul_le_mul_of_nonneg_left
    (actual_residual_sqrt_cap η t S β C D hC hD U R rows W K n Hsource hsource hne)
    (show 0≤(fixedFactor:ℝ)*η.modulus.absNorm by positivity)
  grind
