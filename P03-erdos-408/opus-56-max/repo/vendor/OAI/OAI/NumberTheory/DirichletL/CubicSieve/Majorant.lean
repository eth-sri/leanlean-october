module

public import OAI.NumberTheory.DirichletL.CubicSieve.FrequencyDyads

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve

variable (M N : ℝ)

def frequencyMajorant (j)  :=
  elementSieveNorm (2 ^j) N / (1 + M * 2 ^j / N^2)^3

variable (hM : 0 < M) (hN : 1 ≤ N)
include hM hN

lemma frequencyMajorant_geometric (j) :
    frequencyMajorant M N j ≤
      QuadraticInitialBound.initialSieveConstant * (1 + ⌈N⌉₊ ^2) /
        (M / N^2)^3 * (1 / 4)^j := by
  let K : ℝ := (2 : ℝ)^j
  let c : ℝ := M / N^2
  let Q : ℝ := (⌈N⌉₊ : ℝ)^2
  let C : ℝ := QuadraticInitialBound.initialSieveConstant
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hc : 0 < c := by positivity
  have hQ : 0 ≤ Q := sq_nonneg _
  have hC : 0 ≤ C := QuadraticInitialBound.initialSieveConstant_pos.le
  have hgeom : (K^2)⁻¹ = (1/4)^j := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul, ← inv_pow]
    norm_num
  change elementSieveNorm K N / (1 + M*K/N^2)^3 ≤ _
  rw [show M*K/N^2 = c*K by ring]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right (show elementSieveNorm K N ≤ C * (1 + Q) * K by
        apply (elementSieveNorm_initial K N hK hN).trans
        nlinarith [mul_nonneg hC (mul_nonneg hQ (sub_nonneg.mpr hK))]) (by positivity)
    _ ≤ _ :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (show (c*K)^3 ≤ (1+c*K)^3 by exact pow_le_pow_left₀ (by positivity) (by linarith) 3)
    _ = C*(1+Q)/c^3 * (K^2)⁻¹ := by field_simp
    _ = _ := by grind

theorem frequencyMajorant_summable :
    Summable (frequencyMajorant M N) := ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).of_nonneg_of_le
    (by
        intro j
        unfold frequencyMajorant
        exact div_nonneg (elementSieveNorm_nonneg _ _) (by positivity)) (frequencyMajorant_geometric M N hM hN)
