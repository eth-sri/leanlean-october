module

public import OAI.NumberTheory.DirichletL.Moments.FirstReferenceEnergy
public import OAI.NumberTheory.DirichletL.Moments.FirstWindowBudgets

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyFirstPhysicalNormalization

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentFirstReferenceEnergy CenteredMomentSecondWindowBudget CenteredMomentFirstPhysicalSource

theorem physical_power_identity (Z K q Mdecl ell) (hZ : 1 < Z)
    (hK : 0 < K) (hq : 0 < q) :
    K * q * Z ^ (Mdecl - (Real.logb Z K + Real.logb Z q) + ell) =
      Z ^ (Mdecl + ell) := by
  have hz := zero_lt_one.trans hZ
  rw [show K * q = Z ^ (Real.logb Z K + Real.logb Z q) by rw [Real.rpow_add hz, Real.rpow_logb hz hZ.ne' hK, Real.rpow_logb hz hZ.ne' hq], ← Real.rpow_add hz]
  congr 1
  ring

lemma character_power_identity (η : Character) (Z K Mdecl ell)
    (hZ : 1 < Z) (hK : 0 < K) :
    K * (η.modulus.absNorm : ℝ) *
      Z ^ (Mdecl - (Real.logb Z K + Real.logb Z (η.modulus.absNorm : ℝ)) + ell) =
      Z ^ (Mdecl + ell) := by
  apply physical_power_identity Z K _ Mdecl ell hZ hK
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr η.modulus_ne_bot)

section
variable (lowerProduct : ℝ)

def normalizationConstant  :=
  16 * (Real.exp (Real.log 4) / lowerProduct) * fixedPresentationCost

lemma normalizationConstant_pos (hlower : 0 < lowerProduct) :
    0 < normalizationConstant lowerProduct := by
  unfold normalizationConstant
  exact mul_pos (mul_pos (by norm_num) (div_pos (Real.exp_pos _) hlower))
    fixedPresentationCost_pos

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def polynomialConstant (lowerProduct) (J₁ J₂)  :=
  normalizationConstant lowerProduct * (1 + 2 * Real.pi) ^ (2 * (J₁ + J₂))

open Filter CenteredMomentFirstSourceReduction CenteredMomentFirstReferenceSource CenteredMomentFirstNonexceptionalWeightSum

theorem actual_physical_mass_of_columnBounds (W) (J₁ J₂)
    (hi : ι → ℝ) (b₁ b₂ B ξ ε lowerProduct : ℝ)
    (hB : 0 ≤ B) (hξ : 0 ≤ ξ) (hε : 0 < ε) (hlower : 0 < lowerProduct) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ s : Input ι, ∀ R seed : Ideal HeckeFamily.O,
      Squarefree seed → seed ≠ 0 → (∀ i, |s.hi i| ≤ hi i) → |s.b₁| ≤ b₁ → |s.b₂| ≤ b₂ →
      ∀ a₁ a₂ K : ℝ, 0 < a₁ → 0 < a₂ → 0 < K →
      lowerProduct ≤ (∏ i, s.lo i) * a₁ * a₂ →
      (∀ x, s.W₁ x ≠ 0 → a₁ ≤ x) → (∀ x, s.W₂ x ≠ 0 → a₂ ≤ x) →
      CenteredMomentExceptionalAmplitudePair.volume s.toData ≤ Z ^ B → K⁻¹ ≤ Z ^ B →
      ∀ (F Mdecl ell : ℝ) (lossL lossR EL ER : Fin 4 → ℝ), 0 ≤ F →
      (∀ i, 0 ≤ EL i) → (∀ j, 0 ≤ ER j) →
      (∀ i, EL i ≤ F * Z ^
        (Mdecl - (Real.logb Z K + Real.logb Z s.η.modulus.absNorm) + lossL i)) →
      (∀ j, ER j ≤ F * Z ^
        (Mdecl - (Real.logb Z K + Real.logb Z s.η.modulus.absNorm) + lossR j)) →
      (∀ i, lossL i ≤ ell) → (∀ j, lossR j ≤ ell) →
      (∀ p : Labels s R seed, ∀ E ∈ CenteredMomentFirstDiscardedEnergy.inactiveSubsets p.val.1 p.val.2,
        ∀ n : SourceBlocks s R seed K Z ξ p E,
        originalBlock s R seed W K Z ξ p E n ≠ 0 →
          ColumnBounds s R seed Z J₁ J₂ EL ER p E (fun i => (n i).val)) →
      physicalMass s R seed CenteredMomentSecondHeightFamily.fixedBadMask 1 W K Z ξ /
          CenteredMomentExceptionalAmplitudePair.volume s.toData ≤
        C * F * Z ^ (Mdecl + ell + ε) / seed.absNorm *
          (1 + ‖s.t‖) ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ := by
  obtain ⟨Cb, hCb, hbound⟩ := actual_physical_mass W J₁ J₂ hi b₁ b₂ B ξ ε hB hξ hε
  refine ⟨Cb * polynomialConstant lowerProduct J₁ J₂,
    mul_pos hCb (mul_pos (normalizationConstant_pos lowerProduct hlower) (pow_pos (by positivity) _)), ?_⟩
  filter_upwards [hbound, eventually_gt_atTop 1] with Z hbound hZ
  intro s R seed hseed hseed₀ hhi hb₁ hb₂ a₁ a₂ K ha₁ ha₂ hK hsupport hs₁ hs₂ hV hKi
    F Mdecl ell lossL lossR EL ER hF hEL hER hL hR heL heR hcols
  calc
    _ ≤ _ := hbound s R seed hseed hseed₀ hhi hb₁ hb₂ a₁ a₂ K ha₁ ha₂ hK
              hs₁ hs₂ hV hKi EL ER hEL hER hcols
    _ = Cb * Z ^ ε / seed.absNorm *
        (sourceFactor s a₁ a₂ K * pairedBudget J₁ J₂ s.t EL ER) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (show sourceFactor s a₁ a₂ K * pairedBudget J₁ J₂ s.t EL ER ≤ polynomialConstant lowerProduct J₁ J₂ * F * Z ^ (Mdecl + ell) * (1 + ‖s.t‖) ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ by
          have hconst := (normalizationConstant_pos lowerProduct hlower).le
          apply (show sourceFactor s a₁ a₂ K * pairedBudget J₁ J₂ s.t EL ER ≤ normalizationConstant lowerProduct * F * Z ^ (Mdecl + ell) * heightEnvelope s.t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ by
              apply ((mul_le_mul_of_nonneg_left (show pairedBudget J₁ J₂ s.t EL ER ≤ 16 * F * Z ^ (Mdecl - (Real.logb Z K + Real.logb Z ↑(Ideal.absNorm s.η.modulus)) + ell) * heightEnvelope s.t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ by
                  have hZ := hZ.le
                  have hcap := show pairedBudget J₁ J₂ s.t EL ER ≤ 16 * (F * Z ^ (Mdecl - (Real.logb Z K + Real.logb Z ↑(Ideal.absNorm s.η.modulus)) + ell)) * heightEnvelope s.t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ by
                      apply (show pairedBudget J₁ J₂ s.t EL ER ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, F * Z ^ (Mdecl - (Real.logb Z K + Real.logb Z ↑(Ideal.absNorm s.η.modulus)) + ell) * heightEnvelope s.t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ by
                          exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
                            by
                                convert mul_le_mul_of_nonneg_right (by
                                        calc
                                          _ ≤ _ :=
                                            mul_le_mul (Real.sqrt_le_sqrt ((fun i => (hL i).trans (mul_le_mul_of_nonneg_left
                                                (Real.rpow_le_rpow_of_exponent_le hZ (by grind)) hF)) i)) (Real.sqrt_le_sqrt ((fun j => (hR j).trans (mul_le_mul_of_nonneg_left
                                                (Real.rpow_le_rpow_of_exponent_le hZ (by grind)) hF)) j))
                                              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
                                          _ = F * Z ^ (Mdecl - (Real.logb Z K + Real.logb Z ↑(Ideal.absNorm s.η.modulus)) + ell) := Real.mul_self_sqrt (mul_nonneg hF (Real.rpow_nonneg (by linarith) _)))
                                      (show 0 ≤ heightEnvelope s.t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ by
                                        exact mul_nonneg (mul_nonneg (pow_nonneg (heightEnvelope_pos s.t).le _)
                                          (profileMoment_nonneg _)) (profileMoment_nonneg _)) using 1 <;> simp only [windowBudget, pow_add] <;> ring))).trans_eq
                      norm_num
                      ring
                  linarith) (sourceFactor_nonneg s a₁ a₂ K ha₁ ha₂ hK)).trans
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Real.exp_pos (Real.log 4)).le hlower hsupport) fixedPresentationCost_pos.le) hK.le) (Nat.cast_nonneg _))
                      (by
                        have hp₁ := profileMoment_nonneg J₁
                        have hp₂ := profileMoment_nonneg J₂
                        have hh := (heightEnvelope_pos s.t).le
                        positivity))).trans_eq
              dsimp [normalizationConstant]
              grind [character_power_identity]).trans
          calc
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by
                    have hh := pow_le_pow_left₀ (heightEnvelope_pos s.t).le (show heightEnvelope s.t ≤ (1 + 2 * Real.pi) ^ 2 * (1 + ‖s.t‖) by
                        unfold heightEnvelope
                        nlinarith [Real.pi_pos, mul_nonneg (norm_nonneg s.t) Real.pi_pos.le]) (J₁ + J₂)
                    simpa only [mul_pow, ← pow_mul] using hh)
                  (by positivity)) (profileMoment_nonneg J₁)) (profileMoment_nonneg J₂)
            _ = _ := by unfold polynomialConstant; ring) (by positivity)
    _ = _ := by
      rw [show Z ^ (Mdecl + ell + ε) = Z ^ (Mdecl + ell) * Z ^ ε from
        Real.rpow_add (zero_lt_one.trans hZ) (Mdecl + ell) ε]
      ring
