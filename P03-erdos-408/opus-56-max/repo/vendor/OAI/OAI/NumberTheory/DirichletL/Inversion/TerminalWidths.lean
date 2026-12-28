module

public import OAI.NumberTheory.DirichletL.Descent.Widths
public import OAI.NumberTheory.DirichletL.Descent.Basic

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseTerminalWidths

open CompletedGauss InverseMoment

local notation "O" => ActualEisensteinCubic.O

theorem physical_residual_width (I Q : Ideal O) (hI : I ≠ 0)
    (Z M O₀ H Ck CO CH) (hZ : 1 < Z) (hCk : 0 < Ck) (hCO : 0 < CO) (hCH : 0 < CH)
    (hk : (Ideal.absNorm I : ℝ) ≤ Ck * Z ^ M)
    (hpow : Z ^ O₀ / CO ≤ (Ideal.absNorm (rowPowerfulPart I) : ℝ))
    (hres : Z ^ H / CH ≤ (Ideal.absNorm (rowResidualPart I Q) : ℝ)) :
    H ≤ M - O₀ + Real.log (CH * Ck * CO) / Real.log Z := by
  have hz0 : 0 < Z := by linarith
  have hp := (div_le_iff₀ hCO).mp hpow
  have hr := (div_le_iff₀ hCH).mp hres
  have hl := Real.logb_le_logb_of_le hZ (Real.rpow_pos_of_pos hz0 _) (show Z ^ (H + O₀) ≤ CH * Ck * CO * Z ^ M by
      calc
        _ = Z ^ H * Z ^ O₀ := Real.rpow_add hz0 _ _
        _ ≤ _ :=
          mul_le_mul hr hp (Real.rpow_nonneg hz0.le _) (by positivity)
        _ = CH * CO * ((Ideal.absNorm (rowPowerfulPart I) : ℝ) *
            (Ideal.absNorm (rowResidualPart I Q) : ℝ)) := by ring
        _ ≤ CH * CO * (Ideal.absNorm I : ℝ) :=
          mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using (by
              have hm : 1 ≤ (Ideal.absNorm (rowMaskPart I Q) : ℝ) := by
                exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz =>
                  squarefreeMaskPart_ne_zero (rowSimplePart I) Q (Ideal.absNorm_eq_zero_iff.mp hz))
              have he := congrArg (fun J : Ideal Eis => (Ideal.absNorm J : ℝ))
                (row_powerful_mask_residual_product I Q hI)
              simp only [map_mul, Nat.cast_mul] at he
              nlinarith)) (by positivity)
        _ ≤ CH * CO * (Ck * Z ^ M) := mul_le_mul_of_nonneg_left hk (by positivity)
        _ = _ := by ring)
  rw [Real.logb_rpow hz0 (ne_of_gt hZ), Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow hz0 (ne_of_gt hZ)] at hl
  unfold Real.logb at hl
  linarith

theorem constant_log_error (C η) (_hC : 0 < C) (hη : 0 < η) :
    ∃ Z₀, 1 < Z₀ ∧ ∀ Z, Z₀ ≤ Z → Real.log C / Real.log Z ≤ η := by
  refine ⟨max 2 (Real.exp (Real.log C / η)), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro Z hZ
  have hl := Real.log_le_log (Real.exp_pos _) (show Real.exp (Real.log C / η) ≤ Z by grind)
  rw [Real.log_exp] at hl
  apply (div_le_iff₀ (Real.log_pos (lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hZ)))).mpr
  nlinarith [(div_le_iff₀ hη).mp hl]

def normWidth (Z) (I : Ideal O)  := Real.logb Z (Ideal.absNorm I)

section
variable {ι : Type*} [Fintype ι] (Z : ℝ) (P : ι → Ideal O)

def reflectionWidth (j) (e)  :=
  2 * normWidth Z (∏ i, P i) - normWidth Z (reflectionExtractedDivisor P j e 1) -
    normWidth Z (reflectionExtractedDivisor P j e 0) -
      4 * normWidth Z (reflectionExtractedDivisor P j e 2)

theorem logb_reflectionConductorCost (hP : ∀ i, P i ≠ 0) (j) (e) :
    Real.logb Z (reflectionConductorCost P j e) = reflectionWidth Z P j e := by
  have hp := actual_ideal_norm_pos (∏ i, P i) (Finset.prod_ne_zero_iff.mpr (fun i _ => hP i))
  have hd (v : Fin 3) := actual_ideal_norm_pos (reflectionExtractedDivisor P j e v)
    (reflectionExtractedDivisor_ne_zero P hP j e v)
  have h₀ := hd 0
  have h₁ := hd 1
  have h₂ := hd 2
  unfold reflectionConductorCost reflectionWidth normWidth
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (hd 1).ne' (hd 0).ne', Real.logb_pow, Real.logb_pow]
  norm_num
  ring

end

section
variable (I : Ideal O)

theorem normWidth_upper (hI : I ≠ 0) (Z C E)
    (hZ : 1 < Z) (hC : 0 < C) (h : (Ideal.absNorm I : ℝ) ≤ C * Z ^ E) :
    normWidth Z I ≤ E + Real.logb Z C := by
  have hh := Real.logb_le_logb_of_le hZ (actual_ideal_norm_pos I hI) h
  rw [Real.logb_mul hC.ne' (by positivity), Real.logb_rpow (by linarith) (ne_of_gt hZ)] at hh
  unfold normWidth
  linarith

theorem normWidth_lower (Z C E)
    (hZ : 1 < Z) (hC : 0 < C) (h : Z ^ E / C ≤ (Ideal.absNorm I : ℝ)) :
    E - Real.logb Z C ≤ normWidth Z I := by
  have hz0 : 0 < Z := by linarith
  have hh := Real.logb_le_logb_of_le hZ (div_pos (Real.rpow_pos_of_pos hz0 E) hC) h
  rwa [Real.logb_div (by positivity) hC.ne', Real.logb_rpow hz0 (ne_of_gt hZ)] at hh

end

def terminalDualWidth {ι } [Fintype ι] (Z H za Nstar)
    (P : ι → Ideal O) (j) (e)  :=
  2 * H + 2 * normWidth Z (∏ i, P i) + 2 * za - Nstar -
    normWidth Z (reflectionExtractedDivisor P j e 1) -
      3 * normWidth Z (reflectionExtractedDivisor P j e 2)

def widthConstant (B : Ideal O) (Ck CO CH Cf)  :=
  CH ^ 2 * (Ideal.absNorm B : ℝ) * Ck ^ 2 * CO * Cf

theorem normWidth_nonneg (Z) (hZ : 1 < Z) (I) (hI : I ≠ 0) :
    0 ≤ normWidth Z I := Real.logb_nonneg hZ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI))

def hybridSaving (v za : ℝ)  := min v (min za ((v + za) / 3))

def reflectedExponent (O₀ H S₀ B₀ za v ell el Td)  :=
  O₀ / 2 + max H (v + ell) - S₀ - B₀ + za - hybridSaving v za - ell -
    2 * el / 3 - max 0 (Td - v - 3 * ell - el) / 2

theorem reflected_terminal_saving
    {F₀ M Q z₀ c cstar O₀ H S₀ B₀ za v ell el Td d η τ π }
    (hinv : CanonicalMargins F₀ M Q z₀ c) (hQ : 0 ≤ Q) (hM : 0 ≤ M)
    (hO : 0 ≤ O₀) (hS : 0 ≤ S₀) (hB : 0 ≤ B₀)
    (hz : 0 ≤ za) (hzcap : za ≤ z₀) (hv : 0 ≤ v) (hl : 0 ≤ ell)
    (he : -η ≤ el) (hret : v + 3 * ell + el ≤ Td + τ)
    (hH : H ≤ M - O₀ + η)
    (hT : Td - S₀ - B₀ ≤ M - O₀ + 2 * za - z₀ - c + 5 * d + 4 * η)
    (hc : 0 < cstar) (hmargin : cstar / 2 ≤ c) (hd : d ≤ cstar / 200)
    (hη : η ≤ cstar / 1000) (hτ : τ ≤ cstar / 1000) (hπ : π ≤ cstar / 1000) :
    reflectedExponent O₀ H S₀ B₀ za v ell el Td + π ≤ F₀ - cstar / 4 := by
  obtain ⟨hr, hf, hp⟩ := show (v + ell ≤ H → reflectedExponent O₀ H S₀ B₀ za v ell el Td ≤ F₀ - c + 5 * η / 3) ∧ (H ≤ v + ell → hybridSaving v za = za → reflectedExponent O₀ H S₀ B₀ za v ell el Td ≤ F₀ - 2 * c + 5 * d + 17 * η / 3 + τ) ∧ (H ≤ v + ell → hybridSaving v za ≠ za → reflectedExponent O₀ H S₀ B₀ za v ell el Td ≤ F₀ - M / 4 - 3 * c / 4 + 5 * d / 2 + 19 * η / 6 + τ / 2) by
      obtain ⟨hi₁, hi₂⟩ := hinv
      refine ⟨?_, ?_, ?_⟩
      · intro hrow
        linarith [show reflectedExponent O₀ H S₀ B₀ za v ell el Td ≤ M + za + 5 * η / 3 by
            have hu := show 0 ≤ hybridSaving v za by
                unfold hybridSaving
                positivity
            have hm := le_max_left 0 (Td - v - 3 * ell - el)
            unfold reflectedExponent
            grind]
      · intro hcol hu
        linarith [show reflectedExponent O₀ H S₀ B₀ za v ell el Td ≤ O₀ / 2 + (Td - S₀ - B₀) + 5 * η / 3 + τ by
            have hm := le_max_left 0 (Td - v - 3 * ell - el)
            unfold reflectedExponent
            grind]
      · intro hcol hu
        linarith [show reflectedExponent O₀ H S₀ B₀ za v ell el Td ≤ O₀ / 2 + (Td - S₀ - B₀) / 2 + za + 7 * η / 6 + τ / 2 by
            have hu' := show v / 2 ≤ hybridSaving v za by
                unfold hybridSaving at *
                grind
            have hm := le_max_left 0 (Td - v - 3 * ell - el)
            unfold reflectedExponent
            grind]
  grind

def ramifiedWidth (Z) (m : ℕ)  := (m - 4) * Real.logb Z 3

theorem ramified_width_threshold (η) (hη : 0 < η) :
    ∃ Z₀, 1 < Z₀ ∧ ∀ Z, Z₀ ≤ Z → ∀ m, -η ≤ ramifiedWidth Z m := by
  obtain ⟨Z₀, hZ₀, hlog⟩ := constant_log_error (3 ^ 4) η (by norm_num) hη
  refine ⟨Z₀, hZ₀, ?_⟩
  intro Z hZ m
  have hl := hlog Z hZ
  change Real.logb Z (3 ^ 4) ≤ η at hl
  rw [Real.logb_pow] at hl
  have hn : 0 ≤ Real.logb Z 3 := Real.logb_nonneg (hZ₀.trans_le hZ) (by norm_num)
  unfold ramifiedWidth
  norm_num at hl
  nlinarith
