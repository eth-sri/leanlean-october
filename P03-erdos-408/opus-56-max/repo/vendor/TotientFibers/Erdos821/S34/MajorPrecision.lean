module

public import Erdos821.S34.PrecisionPowers

public section

namespace Erdos821.S34Core

theorem rpow_quot_product (L K a b c : ℝ) (hL : 0 < L) :
    L ^ a * (K * L ^ b) / L ^ c = K * L ^ (a + b - c) := by
  calc
    _ = K * (L ^ a * L ^ b / L ^ c) := by ring
    _ = _ := by rw [← Real.rpow_add hL, ← Real.rpow_sub hL]

theorem major_power_precision (L K B q d C₄ hExp ξExp DExp ζ NA NB) (Q : ℕ)
    (hL : 3 ≤ L) (hK : 0 < K) (hKL : 3 * K ≤ L)
    (hπL : 2 * (1 + 64 * Real.pi) ≤ L)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hC₄ : 0 ≤ C₄)
    (hhEq : hExp = comparisonPowerH B q C₄)
    (hξEq : ξExp = comparisonPowerXi B d hExp)
    (hDEq : DExp = comparisonPowerD B q ξExp)
    (hQ : (Q : ℝ) ≤ L ^ q) (hζ : |ζ| ≤ L ^ C₄)
    (hNA : NA ≤ L ^ (d + 1 + hExp)) (hNB : NB ≤ L ^ (d + 1 + hExp)) :
    Q ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp) ≤ 1 ∧
    Real.sqrt ((NA + NB) * L ^ (-ξExp)) +
        Q ^ 4 * (2 * L ^ (-hExp) * (|ζ| + 64 * Real.pi * L ^ q)) +
        3 * (Q ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp)) * Real.sqrt Q ≤ L ^ (-B) := by
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  let ε := (Q : ℝ) ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp)
  have hQ4 : (Q : ℝ) ^ 4 ≤ L ^ (4 * q) := by
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 4
    simpa only [rpow_nat_pow L q 4 hLp.le, Nat.cast_ofNat] using ht
  have hε : ε ≤ K * L ^ (-B - q - 20) := by
    calc
      _ ≤ _ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
            have ht := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
            simpa only [rpow_nat_pow L q 2 hLp.le, Nat.cast_ofNat] using ht) (by positivity)) (by positivity)
      _ = _ := by
        rw [rpow_quot_product L K _ _ _ hLp]
        congr 1
        congr 1
        rw [hDEq]
        unfold comparisonPowerD
        ring
  refine ⟨by
      calc
        _ ≤ _ := hε
        _ ≤ _ := rpow_cost_absorption L K 0 (-B - q - 20) hL1 (by linarith) (by linarith)
        _ = _ := Real.rpow_zero _, ?_⟩
  have hs := add_le_add (add_le_add (by
      calc
        _ ≤ _ := Real.sqrt_le_sqrt (show (NA + NB) * L ^ (-ξExp) ≤ 2 * L ^ (-2 * B - 20) by
            calc
              _ ≤ 2 * L ^ (d + 1 + hExp) * L ^ (-ξExp) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hLp.le _)
              _ = _ := by
                rw [mul_assoc, ← Real.rpow_add hLp]
                congr 1
                congr 1
                rw [hξEq]
                unfold comparisonPowerXi
                ring)
        _ = Real.sqrt 2 * L ^ (-B - 10) := by
          rw [Real.sqrt_mul (by norm_num), sqrt_rpow L _ hLp.le]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by simp) (Real.rpow_nonneg hLp.le _)
        _ ≤ _ := rpow_cost_absorption L 2 (-B - 2) (-B - 10) hL1 (by linarith) (by linarith)) (by
      calc
        _ ≤ L ^ (4 * q) * (2 * L ^ (-hExp) * ((1 + 64 * Real.pi) * L ^ (q + C₄))) :=
          mul_le_mul hQ4 (mul_le_mul_of_nonneg_left (show |ζ| + 64 * Real.pi * L ^ q ≤ (1 + 64 * Real.pi) * L ^ (q + C₄) by
              have hz : L ^ C₄ ≤ L ^ (q + C₄) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
              have ht := mul_le_mul_of_nonneg_left (show L ^ q ≤ L ^ (q + C₄) from Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity : 0 ≤ 64 * Real.pi)
              nlinarith) (by positivity)) (by positivity) (by positivity)
        _ = 2 * (1 + 64 * Real.pi) * L ^ (-B - 20) := by
          have he : L ^ (4 * q) * L ^ (-hExp) * L ^ (q + C₄) = L ^ (-B - 20) := by
            rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
            congr 1
            rw [hhEq]
            unfold comparisonPowerH
            ring
          grind
        _ ≤ _ := rpow_cost_absorption L _ (-B - 2) (-B - 20) hL1 hπL (by linarith))) (show 3 * ε * Real.sqrt Q ≤ L ^ (-B - 2) by
            calc
              _ ≤ _ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hε (by norm_num)) (by
                    calc
                      _ ≤ _ := Real.sqrt_le_sqrt hQ
                      _ = _ := sqrt_rpow L q hLp.le) (Real.sqrt_nonneg _) (by positivity)
              _ = _ := by
                have he : L ^ (-B - q - 20) * L ^ (q / 2) = L ^ (-B - q / 2 - 20) := by
                  rw [← Real.rpow_add hLp]
                  congr 1
                  ring
                grind
              _ ≤ _ := rpow_cost_absorption L (3 * K) (-B - 2) (-B - q / 2 - 20) hL1 hKL (by linarith))
  have hlast := rpow_cost_absorption L 3 (-B) (-B - 2) hL1 hL (by linarith)
  grind
