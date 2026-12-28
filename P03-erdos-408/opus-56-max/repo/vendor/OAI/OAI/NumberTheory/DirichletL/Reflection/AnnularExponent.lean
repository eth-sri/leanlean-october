module

public import OAI.NumberTheory.DirichletL.Reflection.ThresholdError

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open InverseReflectedNormalization InverseKernelSourceUniform

noncomputable section

variable {φ : Type*} [Fintype φ]

theorem physical_scalar_hybrid_shape (F : PrimeFamily φ) (jF) (e)
    (Z r Qn Qb kn kb R A C X L ε : ℝ)
    (hZ : 1<Z) (hr : 0<r) (hn : 0<Qn) (hb : 0<Qb) (hkn : 0<kn) (hkb : 0<kb)
    (hR : 0<R) (hC : 0≤C) (hX : 0<X) (hL : 0<L) :
    let U := kn*Qn/Ideal.absNorm (frozenExtracted F jF e 1)
    let B := kb*Qb/Ideal.absNorm (frozenExtracted F jF e 2)
    (A/(r*Real.sqrt Qn*Qb)*smallScalar R)^2 * frozenBranchScale F jF e ^2 *
      (C*(X*U*B*L)^ε*(X+U*B)*B*(U+L+(U*L)^(2/3:ℝ))) ≤
      (A*Real.sqrt kn*kb)^2*(6*C)*Z^(
        InverseTerminalWidths.reflectedExponent 0 (Real.logb Z X)
          (InverseTerminalWidths.normWidth Z (frozenExtracted F jF e 0))
          (InverseTerminalWidths.normWidth Z (frozenExtracted F jF e 2))
          (Real.logb Z L) (Real.logb Z U) (Real.logb Z B) (3*Real.logb Z r)
          (Real.logb Z U+3*Real.logb Z B+3*Real.logb Z r-Real.logb Z R) +
        ε*(Real.logb Z X+Real.logb Z U+Real.logb Z B+Real.logb Z L)) := by
  let U := kn*Qn/Ideal.absNorm (frozenExtracted F jF e 1)
  let B := kb*Qb/Ideal.absNorm (frozenExtracted F jF e 2)
  have hp (v : Fin 3) : (0:ℝ)<Ideal.absNorm (frozenExtracted F jF e v) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (frozenExtracted_ne_zero F jF e v))
  have hU : 0<U := div_pos (mul_pos hkn hn) (hp 1)
  have hB : 0<B := div_pos (mul_pos hkb hb) (hp 2)
  have hpow (Q : ℝ) (hQ : 0<Q) : Z^ Real.logb Z Q =Q := Real.rpow_logb (lt_trans zero_lt_one hZ) (ne_of_gt hZ) hQ
  have hh := normalized_hybrid_shape hZ.le (Real.logb Z X) (Real.logb Z U) (Real.logb Z B)
    (3*Real.logb Z r) (InverseTerminalWidths.normWidth Z (frozenExtracted F jF e 0))
    (InverseTerminalWidths.normWidth Z (frozenExtracted F jF e 2))
    (Real.logb Z U+3*Real.logb Z B+3*Real.logb Z r-Real.logb Z R) (Real.logb Z L) ε
  rw [hpow X hX,hpow U hU,hpow B hB,hpow L hL,← show extractedOutsideScalar F jF e r U B R * frozenBranchScale F jF e = outsideScalar Z (Real.logb Z U) (Real.logb Z B) (3*Real.logb Z r) (InverseTerminalWidths.normWidth Z (frozenExtracted F jF e 0)) (InverseTerminalWidths.normWidth Z (frozenExtracted F jF e 2)) (Real.logb Z U+3*Real.logb Z B+3*Real.logb Z r-Real.logb Z R) by
      have hz0 := lt_trans zero_lt_one hZ
      have hn (v : Fin 3) : (0:ℝ)<Ideal.absNorm (frozenExtracted F jF e v) := by
        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (frozenExtracted_ne_zero F jF e v))
      rw [show extractedOutsideScalar F jF e r U B R * frozenBranchScale F jF e = smallScalar R / (r*Real.sqrt U*B* Real.sqrt ((Ideal.absNorm (frozenExtracted F jF e 0):ℝ)* (Ideal.absNorm (frozenExtracted F jF e 2):ℝ))) by
          have hn (v : Fin 3) : (0:ℝ)<Ideal.absNorm (frozenExtracted F jF e v) := by
            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (frozenExtracted_ne_zero F jF e v))
          unfold extractedOutsideScalar frozenBranchScale
          grind [sqrt_extraction_identity]]
      symm
      rw [← power_normalizer hZ.le]
      unfold InverseTerminalWidths.normWidth
      rw [show 3*Real.logb Z r/3=Real.logb Z r by ring,
        show Real.logb Z U+3*Real.logb Z B+3*Real.logb Z r-
          (Real.logb Z U+3*Real.logb Z B+3*Real.logb Z r-Real.logb Z R)=Real.logb Z R by ring]
      rw [Real.rpow_logb hz0 (ne_of_gt hZ) hr,Real.rpow_logb hz0 (ne_of_gt hZ) hU,
        Real.rpow_logb hz0 (ne_of_gt hZ) hB,Real.rpow_logb hz0 (ne_of_gt hZ) hR,
        Real.rpow_logb hz0 (ne_of_gt hZ) (hn 0),Real.rpow_logb hz0 (ne_of_gt hZ) (hn 2)]] at hh
  have hbnd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hC)
    (sq_nonneg (A*Real.sqrt kn*kb))
  dsimp only
  rw [show A/(r*Real.sqrt Qn*Qb)*smallScalar R = A*Real.sqrt kn*kb *extractedOutsideScalar F jF e r (kn*Qn/Ideal.absNorm (frozenExtracted F jF e 1)) (kb*Qb/Ideal.absNorm (frozenExtracted F jF e 2)) R by
      have hp (v : Fin 3) : (Ideal.absNorm (frozenExtracted F jF e v):ℝ)≠0 := by
        exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr (frozenExtracted_ne_zero F jF e v)
      unfold extractedOutsideScalar
      rw [mul_div_cancel₀ _ (hp 1),mul_div_cancel₀ _ (hp 2)]
      grind [reciprocal_annulus_normalization]]
  grind
