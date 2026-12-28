module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

namespace OAI.SevenEighths.Endpoint

section
variable (y : ℝ)

def denominator  := (37 + 34 * y) / 18

def primeWeight  := (7 + 18 * y + 8 * y ^ 2) / 9

end

def balanceDenominator (δ y)  :=
  (5 / 6 - δ) * denominator y + δ * primeWeight y

def certificateWeight (y : ℝ)  := 51 + 41 * y

section
variable (δ y : ℝ)

def balancedCutoff  :=
  1 + δ * primeWeight y / (2 * balanceDenominator δ y)

def balancedRowCount  :=
  1 - 5 / 6 + (5 / 6 - δ) * balancedCutoff δ y

def balancedExponent  :=
  -(1 / 48) + 2 / 3 * δ + δ * (1 / 2 - y) / 6 -
    13 / 16 * (1 - balancedRowCount δ y)

end

section
variable {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2)
include hy0 hy1

theorem denominator_bounds :
    7 / 9 ≤ denominator y ∧ denominator y ≤ 3 := by
  dsimp [denominator]
  grind

theorem primeWeight_bounds :
    7 / 9 ≤ primeWeight y ∧ primeWeight y ≤ 2 := by
  have hs := sq_nonneg y
  have ht := mul_nonneg hy0 (sub_nonneg.mpr hy1)
  dsimp [primeWeight]
  grind

end

variable {δ y : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2)
include hδ0 hδ1 hy0 hy1

theorem balanceDenominator_bounds :
    35 / 54 ≤ balanceDenominator δ y ∧ balanceDenominator δ y ≤ 5 / 2 := by
  obtain ⟨hd0, hd1⟩ := denominator_bounds hy0 hy1
  obtain ⟨hp0, hp1⟩ := primeWeight_bounds hy0 hy1
  have ha : 0 ≤ 5 / 6 - δ := sub_nonneg.mpr hδ1
  have hl1 := mul_le_mul_of_nonneg_left hd0 ha
  have hl2 := mul_le_mul_of_nonneg_left hp0 hδ0
  have hu1 := mul_le_mul_of_nonneg_left hd1 ha
  have hu2 := mul_le_mul_of_nonneg_left (le_trans hp1 (by norm_num : (2 : ℝ) ≤ 3)) hδ0
  dsimp [balanceDenominator]
  grind

theorem balanced_endpoint_margin :
    49 / 440640 ≤ -balancedExponent δ y := by
  obtain ⟨hJlo, hJhi⟩ := balanceDenominator_bounds hδ0 hδ1 hy0 hy1
  have hJpos : 0 < balanceDenominator δ y := by linarith
  have hvpos : 0 < certificateWeight y := by dsimp [certificateWeight]; linarith
  have hinner : 0 ≤ (1 + 3 * y) * (15 + 32 * y) * δ + 9 - 13 * y := by
    have hp : 0 ≤ (1 + 3 * y) * (15 + 32 * y) * δ := by positivity
    linarith
  have hrest : 0 ≤ 4 * y * (4 * certificateWeight y * δ *
      ((1 + 3 * y) * (15 + 32 * y) * δ + 9 - 13 * y) + 265 + 3485 * y) := by
    positivity
  have hcert : 49 * (3 + 5 * y) ≤
      10368 * certificateWeight y * balanceDenominator δ y * -balancedExponent δ y := by
    nlinarith only [show 10368 * certificateWeight y * balanceDenominator δ y * -balancedExponent δ y = (3 + 5 * y) * ((4 * certificateWeight y * δ - 79) ^ 2 + 49) + 4 * y * (4 * certificateWeight y * δ * ((1 + 3 * y) * (15 + 32 * y) * δ + 9 - 13 * y) + 265 + 3485 * y) by
        unfold balancedExponent balancedRowCount balancedCutoff
        field_simp
        simp only [balanceDenominator, denominator, primeWeight, certificateWeight]
        ring, hrest, show 0 ≤ (3 + 5 * y) * (4 * certificateWeight y * δ - 79) ^ 2 by positivity]
  have hvhi : certificateWeight y ≤ 17 * (3 + 5 * y) := by
    dsimp [certificateWeight]
    linarith
  have hcancel : 49 ≤ 176256 * balanceDenominator δ y * -balancedExponent δ y := by
    nlinarith only [show 49 * certificateWeight y ≤ 176256 * certificateWeight y * balanceDenominator δ y * -balancedExponent δ y by grind, hvpos]
  have hup := mul_le_mul_of_nonneg_right hJhi (le_of_lt (show 0 < -balancedExponent δ y by
      by_contra hn
      have hp := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hJpos) (le_of_not_gt hn)
      grind))
  grind
