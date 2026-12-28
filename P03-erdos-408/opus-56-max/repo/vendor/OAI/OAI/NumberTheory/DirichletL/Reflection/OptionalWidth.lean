module

public import OAI.NumberTheory.DirichletL.Reflection.CanonicalWidth
public import OAI.NumberTheory.DirichletL.Reflection.PoolArithmetic

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss InverseTerminalWidths InverseMoment

noncomputable section

local notation "O" => ActualEisensteinCubic.O

theorem original_optional_terminal_saving
    (J I F B R Q₀ : Ideal O) (hJ : J≠0) (hI : I ≠ 0) (hF : F ≠ 0) (hB : B ≠ 0) (hR : R ≠ 0)
    (hpower : rowPowerfulPart J=rowPowerfulPart I)
    (hmask : rowMaskPart J (B*F*R)=rowMaskPart I (B*F*R))
    (A : Finset (FreeReflection.pool J (B*F*R) Q₀))
    (e : A→Fin 3)
    (Z F₀ N V M z₀ c cstar O₀ H za Nstar hhat v ell el d η τ π Ck CO CH Cf)
    (hZ : 1 < Z) (hCk : 0 < Ck) (hCO : 0 < CO) (hCH : 0 < CH) (hCf : 0 < Cf)
    (hk : (Ideal.absNorm I : ℝ) ≤ Ck * Z ^ M)
    (hpow : Z ^ O₀ / CO ≤ (Ideal.absNorm (rowPowerfulPart I) : ℝ))
    (hrow : Z ^ H / CH ≤ (Ideal.absNorm (rowResidualPart I (B * F * R)) : ℝ))
    (hf : (Ideal.absNorm F : ℝ) ≤ Cf * Z ^ V)
    (hlogH : Real.log (CH * Ck * CO) / Real.log Z ≤ η)
    (hlogT : Real.log (widthConstant B Ck CO CH Cf) / Real.log Z ≤ η)
    (hinv : CanonicalMargins F₀ M (normWidth Z R) z₀ c) (hF₀ : F₀ = N + V)
    (hscale : Nstar = N - 3 * hhat) (hV : V ≤ d) (hh : hhat ≤ d + η)
    (hM : 0 ≤ M) (hO : 0 ≤ O₀) (hz : 0 ≤ za) (hzcap : za ≤ z₀)
    (hv : 0 ≤ v) (hl : 0 ≤ ell) (he : -η ≤ el)
    (hret : v + 3 * ell + el ≤
      terminalDualWidth Z H za Nstar ((poolPrimeFamily J (B*F*R) Q₀).restrict A).ideal (fun a : A => completedLocalExponent J F a.val.val) e + τ)
    (hc : 0 < cstar) (hmargin : cstar / 2 ≤ c) (hd : d ≤ cstar / 200)
    (hη : η ≤ cstar / 1000) (hτ : τ ≤ cstar / 1000) (hπ : π ≤ cstar / 1000) :
    InverseTerminalWidths.reflectedExponent 0 H
      (normWidth Z (frozenExtracted ((poolPrimeFamily J (B*F*R) Q₀).restrict A) (fun a : A => completedLocalExponent J F a.val.val) e 0))
      (normWidth Z (frozenExtracted ((poolPrimeFamily J (B*F*R) Q₀).restrict A) (fun a : A => completedLocalExponent J F a.val.val) e 2))
      za v ell el (terminalDualWidth Z H za Nstar ((poolPrimeFamily J (B*F*R) Q₀).restrict A).ideal (fun a : A => completedLocalExponent J F a.val.val) e) + O₀/2 + π ≤
        F₀ - cstar / 4 := by
  let G := (poolPrimeFamily J (B*F*R) Q₀).restrict A
  let j := fun a : A => completedLocalExponent J F a.val.val
  have hQ : B*F*R≠0 := by positivity
  have hj : (fun i => completedLocalExponent I F (G.ideal i))=j := by
    funext i
    exact OAI.CanonicalRowCompletion.nonresidualPoolEquiv_exponent J I F (B*F*R) Q₀ hJ hI hQ hpower hmask i.val
  have hret' : v+3*ell+el≤terminalDualWidth Z H za Nstar G.ideal
      (fun i => completedLocalExponent I F (G.ideal i)) e+τ := by
    grind
  have hh := show OAI.SevenEighths.InverseTerminalWidths.reflectedExponent O₀ H (normWidth Z (reflectionExtractedDivisor G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e 0)) (normWidth Z (reflectionExtractedDivisor G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e 2)) za v ell el (terminalDualWidth Z H za Nstar G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e) + π ≤ F₀ - cstar / 4 by
      have hcop := ((poolPrimeFamily J (B*F*R) Q₀).restrict_pairwise (poolPrimeFamily_pairwise J (B*F*R) Q₀) A)
      have hH := physical_residual_width I (B * F * R) hI Z M O₀ H Ck CO CH hZ hCk hCO hCH hk hpow hrow
      have hT := show terminalDualWidth Z H za Nstar G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e - normWidth Z (reflectionExtractedDivisor G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e 0) - normWidth Z (reflectionExtractedDivisor G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e 2) ≤ 2 * M - O₀ + normWidth Z R + V - Nstar + 2 * za + Real.log (widthConstant B Ck CO CH Cf) / Real.log Z by
          have hb := show 2 * normWidth Z (rowResidualPart I (B * F * R)) + reflectionWidth Z G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e ≤ normWidth Z B + 2 * normWidth Z I - normWidth Z (rowPowerfulPart I) + normWidth Z F + normWidth Z R by
              have hi := actual_ideal_norm_pos I hI
              have hf := actual_ideal_norm_pos F hF
              have hb := actual_ideal_norm_pos B hB
              have hr := actual_ideal_norm_pos R hR
              have hp := actual_ideal_norm_pos (rowPowerfulPart I) (rowPowerfulPart_ne_zero I)
              have hx := actual_ideal_norm_pos (rowResidualPart I (B * F * R))
                (squarefreeResidualPart_ne_zero (rowSimplePart I) (B * F * R))
              have hc := show 0 < reflectionConductorCost G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e by
                  have hP := (fun i => NeZero.ne (G.ideal i))
                  have hp := actual_ideal_norm_pos (∏ i, G.ideal i) (Finset.prod_ne_zero_iff.mpr (fun i _ => hP i))
                  have hd (v : Fin 3) := actual_ideal_norm_pos (reflectionExtractedDivisor G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e v)
                    (reflectionExtractedDivisor_ne_zero G.ideal hP (fun i => completedLocalExponent I F (G.ideal i)) e v)
                  have h₀ := hd 0
                  have h₁ := hd 1
                  have h₂ := hd 2
                  unfold reflectionConductorCost
                  positivity
              have hh := Real.logb_le_logb_of_le hZ (mul_pos (sq_pos_of_pos hx) hc)
                (show (Ideal.absNorm (rowResidualPart I (B * F * R)) : ℝ)^2 * reflectionConductorCost G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e ≤ (Ideal.absNorm B : ℝ) * ((Ideal.absNorm I : ℝ)^2 / (Ideal.absNorm (rowPowerfulPart I) : ℝ)) * (Ideal.absNorm F : ℝ) * (Ideal.absNorm R : ℝ) by
                    convert show (Ideal.absNorm (rowResidualPart I (B * F * R)) : ℝ)^2 * reflectionConductorCost G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e ≤ (Ideal.absNorm I : ℝ)^2 / (Ideal.absNorm (rowPowerfulPart I) : ℝ) * (Ideal.absNorm (B * F * R) : ℝ) by
                        have hp := actual_ideal_norm_pos (rowPowerfulPart I) (rowPowerfulPart_ne_zero I)
                        have hm := actual_ideal_norm_pos (rowMaskPart I (B * F * R))
                          (squarefreeMaskPart_ne_zero (rowSimplePart I) (B * F * R))
                        have he := rowResidualPart_norm I (B * F * R) hI
                        calc
                          _ ≤ _ :=
                            mul_le_mul_of_nonneg_left (show reflectionConductorCost G.ideal (fun i => completedLocalExponent I F (G.ideal i)) e≤ (Ideal.absNorm (rowPowerfulPart I):ℝ)*(Ideal.absNorm (rowMaskPart I (B * F * R)):ℝ)^2*(Ideal.absNorm (B * F * R):ℝ) by
                                rw [reflectionConductorCost_eq_prod G.ideal (fun i => NeZero.ne (G.ideal i))]
                                apply (show ∏i,reflectionLocalCost (Ideal.absNorm (G.ideal i)) (completedLocalExponent I F (G.ideal i)) (e i) ≤ (Ideal.absNorm (∏i,nonresidualGain I (G.ideal i)):ℝ) by
                                    rw [map_prod,Nat.cast_prod]
                                    exact Finset.prod_le_prod₀ (fun i _ => by
                                        unfold reflectionLocalCost
                                        positivity)
                                      (fun i _ => by
                                          have hP := (Ideal.prime_of_isPrime (NeZero.ne (G.ideal i)) inferInstance)
                                          have hq : 1≤(Ideal.absNorm (G.ideal i):ℝ) := by
                                            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => hP.ne_zero (Ideal.absNorm_eq_zero_iff.mp hz))
                                          by_cases hd : G.ideal i ∣I
                                          · rw [nonresidualGain,ite_eq_left hd,map_pow,Nat.cast_pow]
                                            exact reflectionLocalCost_le_square _ hq _ _
                                          · rw [nonresidualGain,ite_eq_right hd]
                                            grind [reflectionLocalCost_le_single, completedLocalExponent_of_not_dvd])).trans
                                have hb := Nat.le_of_dvd (by
                                    apply Nat.pos_of_ne_zero
                                    intro hz
                                    exact (mul_ne_zero (mul_ne_zero (rowPowerfulPart_ne_zero I)
                                          (pow_ne_zero 2 (squarefreeMaskPart_ne_zero (rowSimplePart I) (B * F * R)))) (mul_ne_zero (mul_ne_zero hB hF) hR)) (Ideal.absNorm_eq_zero_iff.mp hz)) (map_dvd Ideal.absNorm (show ∏i,nonresidualGain I (G.ideal i) ∣ rowPowerfulPart I* rowMaskPart I (B * F * R) ^2*(B * F * R) by
                                              apply Fintype.prod_dvd_of_coprime
                                              · intro i j hij
                                                change IsCoprime (nonresidualGain I (G.ideal i)) (nonresidualGain I (G.ideal j))
                                                unfold nonresidualGain
                                                by_cases hi : G.ideal i∣I
                                                · rw [ite_eq_left hi]
                                                  by_cases hj : G.ideal j∣I
                                                  · rw [ite_eq_left hj]
                                                    exact (hcop hij).pow
                                                  · rw [ite_eq_right hj]
                                                    exact (hcop hij).pow_left
                                                · rw [ite_eq_right hi]
                                                  by_cases hj : G.ideal j∣I
                                                  · rw [ite_eq_left hj]
                                                    exact (hcop hij).pow_right
                                                  · rw [ite_eq_right hj]
                                                    exact hcop hij
                                              · intro i
                                                have hp := Ideal.prime_of_isPrime (NeZero.ne (G.ideal i)) inferInstance
                                                by_cases hi : G.ideal i∣I
                                                · rw [nonresidualGain,ite_eq_left hi]
                                                  exact dvd_mul_of_dvd_left (nonresidual_prime_square_dvd I (B * F * R) _ hI hp hi ((fun a => FreeReflection.pool_nonresidual I (B*F*R) Q₀ (CanonicalRowCompletion.nonresidualPoolEquiv J I (B*F*R) Q₀ hJ hI hQ hpower hmask a.val)) i)) (B * F * R)
                                                · rw [nonresidualGain,ite_eq_right hi]
                                                  exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp ((fun a => poolPrimeFamily_fiber_divides J I (B*F*R) Q₀ hJ hI hQ hpower hmask a.val) i)).resolve_left hi) _))
                                simpa  using show (Ideal.absNorm (∏i,nonresidualGain I (G.ideal i)):ℝ)≤ Ideal.absNorm (rowPowerfulPart I* rowMaskPart I (B * F * R) ^2*(B * F * R)) by exact_mod_cast hb)
                              (sq_nonneg _)
                          _ = _ := by grind using 1
                    simp only [map_mul, Nat.cast_mul]
                    ring)
              rw [Real.logb_mul (by positivity) hc.ne', Real.logb_pow,
                logb_reflectionConductorCost Z G.ideal (fun i => NeZero.ne (G.ideal i)),
                Real.logb_mul (by positivity) hr.ne', Real.logb_mul (by positivity) hf.ne',
                Real.logb_mul hb.ne' (by positivity), Real.logb_div (by positivity) hp.ne',
                Real.logb_pow] at hh
              unfold normWidth
              grind
          have h₁ := normWidth_upper I hI Z Ck M hZ hCk hk
          have h₂ := normWidth_lower _ Z CO O₀ hZ hCO hpow
          have h₃ := normWidth_lower _ Z CH H hZ hCH hrow
          have h₄ := normWidth_upper F hF Z Cf V hZ hCf hf
          change _ ≤ 2 * M - O₀ + normWidth Z R + V - Nstar + 2 * za +
            Real.logb Z (widthConstant B Ck CO CH Cf)
          rw [show Real.logb Z (widthConstant B Ck CO CH Cf) = 2 * Real.logb Z CH + normWidth Z B + 2 * Real.logb Z Ck + Real.logb Z CO + Real.logb Z Cf by
              have hb := actual_ideal_norm_pos B hB
              unfold widthConstant normWidth
              rw [Real.logb_mul (by positivity) hCf.ne', Real.logb_mul (by positivity) hCO.ne',
                Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) hb.ne',
                Real.logb_pow, Real.logb_pow]
              norm_num]
          unfold terminalDualWidth reflectionWidth at *
          linarith
      exact reflected_terminal_saving hinv (normWidth_nonneg Z hZ R hR) hM hO
        (normWidth_nonneg Z hZ _ (reflectionExtractedDivisor_ne_zero G.ideal (fun i => NeZero.ne (G.ideal i)) _ e 0))
        (normWidth_nonneg Z hZ _ (reflectionExtractedDivisor_ne_zero G.ideal (fun i => NeZero.ne (G.ideal i)) _ e 2))
        hz hzcap hv hl he hret' (by linarith) (by linarith [hinv.1]) hc hmargin hd hη hτ hπ
  rw [hj,← frozenExtracted_eq_ideal G j e 0,← frozenExtracted_eq_ideal G j e 2] at hh
  convert hh using 1
  unfold InverseTerminalWidths.reflectedExponent
  ring
