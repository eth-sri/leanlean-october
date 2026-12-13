/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ClassGroup.TwoTorsion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section
namespace CCDN
noncomputable section
open scoped NumberField nonZeroDivisors Real
open NumberField NumberField.InfinitePlace MeasureTheory MeasureTheory.Measure NNReal FractionalIdeal

variable (K : Type*) [Field K] [NumberField K]

lemma numberField_discriminant_natAbs_cast : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (discr K))

lemma one_le_abs_discr : 1 ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)

lemma three_le_abs_discr (hn : 2 ≤ Module.finrank ℚ K) : 3 ≤ |(discr K : ℝ)| := by
  have := abs_discr_gt_two (K := K) (by omega : 1 < Module.finrank ℚ K)
  exact_mod_cast (show (3 : ℤ) ≤ |discr K| by omega)

lemma one_le_log_abs_discr (hn : 2 ≤ Module.finrank ℚ K) : 1 ≤ Real.log |(discr K : ℝ)| := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
    (Real.exp_one_lt_three.le.trans (three_le_abs_discr K hn))

theorem exists_injective_balanced_two_torsion_generators :
    ∃ β : classGroupTwoTorsion K → 𝓞 K, Function.Injective β ∧
      ∀ c, β c ≠ 0 ∧
        (∀ w : InfinitePlace K, w (β c : K) < 9 * |(discr K : ℝ)| ^ (1 / (Module.finrank ℚ K : ℝ))) ∧
        ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = c ∧
          (J : Ideal (𝓞 K)) ^ 2 = Ideal.span {β c} ∧
          (Algebra.norm ℤ (β c)).natAbs = Ideal.absNorm (J : Ideal (𝓞 K)) ^ 2 := by
  classical
  have hD : 0 < |(discr K : ℝ)| := zero_lt_one.trans_le (one_le_abs_discr K)
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hn0 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let T : ℝ≥0 := ⟨3 * |(discr K : ℝ)| ^ (1 / (2 * (Module.finrank ℚ K : ℝ))), by positivity⟩
  have hTn : (T : ℝ) ^ Module.finrank ℚ K = 3 ^ Module.finrank ℚ K * Real.sqrt |(discr K : ℝ)| := by
    change (3 * |(discr K : ℝ)| ^ (1 / (2 * (Module.finrank ℚ K : ℝ)))) ^ Module.finrank ℚ K = _
    rw [mul_pow, ← Real.rpow_natCast (|(discr K : ℝ)| ^ _), ← Real.rpow_mul hD.le,
      show 1 / (2 * (Module.finrank ℚ K : ℝ)) * Module.finrank ℚ K = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow]
  have hT2 : (T : ℝ) ^ 2 = 9 * |(discr K : ℝ)| ^ (1 / (Module.finrank ℚ K : ℝ)) := by
    change (3 * |(discr K : ℝ)| ^ (1 / (2 * (Module.finrank ℚ K : ℝ)))) ^ 2 = _
    rw [mul_pow, ← Real.rpow_natCast (|(discr K : ℝ)| ^ _), ← Real.rpow_mul hD.le]
    norm_num only [Nat.cast_ofNat]
    rw [show 1 / (2 * (Module.finrank ℚ K : ℝ)) * 2 = 1 / (Module.finrank ℚ K : ℝ) by ring]
  have hTgt : (2 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(discr K : ℝ)| < (T : ℝ) ^ Module.finrank ℚ K := by
    rw [hTn]; exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne') (Real.sqrt_pos.mpr hD)
  have hex (c : classGroupTwoTorsion K) : ∃ J : (Ideal (𝓞 K))⁰, ∃ β : 𝓞 K,
      ClassGroup.mk0 J = c ∧ β ≠ 0 ∧ (J : Ideal (𝓞 K)) ^ 2 = Ideal.span {β} ∧
      (Algebra.norm ℤ β).natAbs = Ideal.absNorm (J : Ideal (𝓞 K)) ^ 2 ∧
      ∀ w : InfinitePlace K, w (β : K) < 9 * |(discr K : ℝ)| ^ (1 / (Module.finrank ℚ K : ℝ)) := by
    obtain ⟨I, α, hIc, hα, hIα, _, _⟩ := exists_two_torsion_integral_square_representative K c
    let f : InfinitePlace K → ℝ≥0 := fun w ↦ T / NNReal.sqrt (Real.toNNReal (w (α : K)))
    have hN : 0 < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
    have hp : (∏ w : InfinitePlace K, Real.toNNReal (w (α : K)) ^ mult w) = (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ≥0) ^ 2 := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_prod, NNReal.coe_pow, Real.coe_toNNReal _ (apply_nonneg _ _), NNReal.coe_natCast]
      rw [prod_eq_abs_norm, ← Algebra.coe_norm_int]; norm_cast
      rw [← Int.natCast_natAbs, generator_absolute_norm_of_ideal_square K _ hIα, Nat.cast_pow]
    have hprod : (∏ w : InfinitePlace K, f w ^ mult w) =
        T ^ Module.finrank ℚ K / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ≥0) := by
      simp_rw [f, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq]
      rw [show (∏ w : InfinitePlace K, NNReal.sqrt (Real.toNNReal (w (α : K))) ^ mult w) =
          NNReal.sqrt (∏ w : InfinitePlace K, Real.toNNReal (w (α : K)) ^ mult w) from by
        change (∏ w, (NNReal.sqrtHom _) ^ mult w) = NNReal.sqrtHom _; simp only [map_prod, map_pow], hp, NNReal.sqrt_sq]
    have hvol : volume (mixedEmbedding.convexBodyLT K f) =
        ((mixedEmbedding.convexBodyLTFactor K * (T ^ Module.finrank ℚ K / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ≥0)) : ℝ≥0) : ENNReal) := by
      rw [mixedEmbedding.convexBodyLT_volume, ← ENNReal.coe_mul, hprod]
    have hm : mixedEmbedding.minkowskiBound K (FractionalIdeal.mk0 K I)⁻¹ < volume (mixedEmbedding.convexBodyLT K f) := by
      refine (ENNReal.toReal_lt_toReal (ne_of_lt (mixedEmbedding.minkowskiBound_lt_top K _)) (by rw [hvol]; finiteness)).mp ?_
      rw [hvol, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
      simp only [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
        mixedEmbedding.volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.coe_toReal, ENNReal.toReal_ofNat, mixedEmbedding.finrank,
        Units.val_inv_eq_inv_val, map_inv₀, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
        Rat.cast_inv, Rat.cast_natCast, ENNReal.toReal_ofReal (inv_nonneg.mpr hN.le),
        Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
      have hc : (2⁻¹ : ℝ) ^ nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hf : (1 : ℝ) ≤ mixedEmbedding.convexBodyLTFactor K := NNReal.coe_le_coe.mpr (mixedEmbedding.one_le_convexBodyLTFactor K)
      calc _ ≤ ((2 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(discr K : ℝ)|) / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
            rw [div_eq_mul_inv]
            nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg |(discr K : ℝ)|))
              (show (0 : ℝ) ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ * (2 : ℝ) ^ Module.finrank ℚ K by positivity)]
        _ < (T : ℝ) ^ Module.finrank ℚ K / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := div_lt_div_of_pos_right hTgt hN
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hf
    obtain ⟨κ, hκI, hκ, hκw⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt K (FractionalIdeal.mk0 K I)⁻¹ hm
    let F : FractionalIdeal (𝓞 K)⁰ K := spanSingleton (𝓞 K)⁰ κ * (I : FractionalIdeal (𝓞 K)⁰ K)
    have hI0 : (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr (nonZeroDivisors.coe_ne_zero I)
    have hF0 : F ≠ 0 := mul_ne_zero (spanSingleton_ne_zero_iff.mpr hκ) hI0
    obtain ⟨J₀, hJ₀⟩ := le_one_iff_exists_coeIdeal.mp (show F ≤ 1 from fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_singleton_mul.mp hx; exact (mem_inv_iff hI0).mp hκI y hy)
    let J : (Ideal (𝓞 K))⁰ := ⟨J₀, mem_nonZeroDivisors_of_ne_zero fun h => hF0 (by simp [← hJ₀, h])⟩
    have hsqF : (J : FractionalIdeal (𝓞 K)⁰ K) ^ 2 = spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K α * κ ^ 2) := by
      rw [show (J : FractionalIdeal (𝓞 K)⁰ K) = F from hJ₀]; dsimp only [F]
      rw [mul_pow, ← coeIdeal_pow, hIα, coeIdeal_span_singleton, ← map_pow, ← map_mul, mul_comm]
    obtain ⟨β, hβeq⟩ := (mem_one_iff (𝓞 K)⁰).mp <| spanSingleton_le_iff_mem.mp <|
      hsqF ▸ (by rw [← coeIdeal_pow]; exact coeIdeal_le_one : (J : FractionalIdeal (𝓞 K)⁰ K) ^ 2 ≤ 1)
    have hβ0 : β ≠ 0 := fun hb => mul_ne_zero
      (fun hz => hα (IsFractionRing.injective (𝓞 K) K (by simpa only [map_zero] using hz))) (pow_ne_zero 2 hκ)
      (by rw [← hβeq, hb, map_zero])
    have hsq : (J : Ideal (𝓞 K)) ^ 2 = Ideal.span {β} := coeIdeal_injective (K := K) <| by
      change (((J : Ideal (𝓞 K)) ^ 2 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = ((Ideal.span {β} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
      rw [coeIdeal_pow, coeIdeal_span_singleton, hβeq]; exact hsqF
    refine ⟨J, β, (((ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring K).mpr ⟨κ, hκ, hJ₀.symm⟩).symm).trans hIc,
      hβ0, hsq, generator_absolute_norm_of_ideal_square K _ hsq, fun w => ?_⟩
    have hαw : 0 < w (α : K) := InfinitePlace.pos_iff.mpr (by simpa using hα)
    have hk : w κ < (T : ℝ) / Real.sqrt (w (α : K)) := by
      simpa only [f, NNReal.coe_div, Real.coe_sqrt, Real.coe_toNNReal _ (apply_nonneg _ _)] using hκw w
    change (β : K) = (α : K) * κ ^ 2 at hβeq
    rw [hβeq, map_mul, map_pow, ← hT2]
    refine (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hk (apply_nonneg _ _) (by decide)) hαw).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hαw.le]; field_simp
  choose J β hc hβ hsq hnorm hbound using hex
  exact ⟨β, fun c e hce => Subtype.ext (by rw [← hc c, ← hc e]; exact ideal_class_eq_of_square_generators_eq (J c) (J e) (hsq c) (hsq e) hce),
    fun c => ⟨hβ c, hbound c, J c, hc c, hsq c, hnorm c⟩⟩

end
end CCDN
