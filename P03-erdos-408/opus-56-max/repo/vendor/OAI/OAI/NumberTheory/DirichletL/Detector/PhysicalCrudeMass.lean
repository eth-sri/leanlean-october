module

public import OAI.NumberTheory.DirichletL.Detector.LowActualEnergies

public section

namespace OAI

open CompletedGauss

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve CanonicalRowCompletion ConcreteTraceCRT CubicEisenstein

local notation "O" => ActualEisensteinCubic.O

lemma calibration_elementNorm_ge_one (C : CalibrationData) : 1≤elementNorm C.generator := by
  unfold elementNorm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero))

lemma sexticGauss_norm_le (s) (hs : s≠0) (m) : ‖sexticGauss s hs m‖≤elementNorm s := by
  let := finite_quotient_span hs
  let : Fintype (O⧸Ideal.span {s}) := Fintype.ofFinite _
  rw [sexticGauss,tsum_fintype]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑_d : O⧸Ideal.span {s},1 := Finset.sum_le_sum (fun d _=>by
      rw [norm_mul,(quotientTrace s hs).norm_apply,mul_one]
      exact idealRowHom_norm _ _)
    _ = _ := by simp [elementNorm,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]

lemma physicalRowWeight_arithmetic_form (C) (W0 W1)
    (X Y) (r) :
    physicalRowWeight C W0 W1 X Y r=
      (Y:ℂ)⁻¹*W1 (Ideal.absNorm r.1.val /Y)*lowArithmeticCoefficient C r.1*
        (Real.sqrt (elementNorm C.generator* Ideal.absNorm r.1.val *X):ℂ)⁻¹*
        C.residueMonoid r.2*(Real.sqrt (Ideal.absNorm r.1.val):ℂ)⁻¹*
        sexticGauss (primaryGenerator r.1.val) (supported_primaryGenerator_ne_zero r.1.val r.1.property) (-r.2)*
        W0 (elementNorm r.2/(elementNorm C.generator* Ideal.absNorm r.1.val *X)) := by
  unfold physicalRowWeight lowArithmeticCoefficient
  grind

lemma lowNumeratorRows_card (a b : ℝ) (ha : 0<a) (hb : 0<b) (Q : ℝ) (hQ : 1≤Q) :
    ((lowNumeratorRows a b ha hb Q (lt_of_lt_of_le zero_lt_one hQ)).card:ℝ)≤256*max 1 b*Q := by
  have hh := DescentFiberCost.finite_element_count_real (lowNumeratorRows a b ha hb Q (lt_of_lt_of_le zero_lt_one hQ)) _ (show 1≤2*max 1 b*Q by nlinarith [le_max_left 1 b])
    (by
      intro m hm
      have h := (lowOuterCutoff_support a b ha hb ((lowNumeratorRows_mem a b ha hb Q (lt_of_lt_of_le zero_lt_one hQ) m).mp hm)).2
      rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
      exact ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one hQ)).mp h).trans (by gcongr;simp))
  linarith
