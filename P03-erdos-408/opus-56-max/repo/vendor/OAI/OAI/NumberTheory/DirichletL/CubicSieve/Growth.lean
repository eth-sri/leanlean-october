module

public import OAI.NumberTheory.DirichletL.CubicSieve.ExtractionOptimization

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve

def HasCubicExponent (ξ : ℝ)  :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      sieveNorm M N ≤ C*(M*N)^ε*(M + N^ξ + (M*N)^(2/3 : ℝ))

theorem hasCubicExponent_initial : HasCubicExponent 2 := by
  intro ε hε
  let C := QuadraticInitialBound.initialSieveConstant
  have hC : 0 < C := QuadraticInitialBound.initialSieveConstant_pos
  refine ⟨4*C, by positivity, ?_⟩
  intro M N hM hN
  have hceil : ⌈N⌉₊ ≤ 2*N := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ N by linarith)]
  have hn : ⌈N⌉₊ ^2 ≤ 4*N^2 := by nlinarith
  have hx : 0 ≤ (M*N)^(2/3 : ℝ) := by positivity
  calc
    _ ≤ _ := sieveNorm_initial M N hM hN
    _ ≤ 4*C*(M + N^(2 : ℝ) + (M*N)^(2/3 : ℝ)) := by
      rw [Real.rpow_two]
      nlinarith
    _ ≤ _ := by
      have hs : 0 ≤ M + N^(2 : ℝ) + (M*N)^(2/3 : ℝ) := by positivity
      nlinarith [mul_nonneg (mul_nonneg (by positivity) hs) (sub_nonneg.mpr (show 1 ≤ (M*N)^ε from Real.one_le_rpow (by nlinarith) hε.le))]

variable {ξ : ℝ} (h : HasCubicExponent ξ) (ε : ℝ) (hε : 0 < ε)
include h hε

lemma HasCubicExponent.swapped : ∃ C, 0 < C ∧
      ∀ M N, 1 ≤ M → 1 ≤ N →
        sieveNorm M N ≤ C*(M*N)^ε*(M^ξ + N + (M*N)^(2/3 : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro M N hM hN
  rw [sieveNorm_reciprocity]
  grind

lemma HasCubicExponent.doubled : ∃ C, 0 < C ∧
      ∀ X N, 1 ≤ X → 1 ≤ N →
        sieveNorm (2*X) N ≤ C*(X*N)^ε*(X^ξ + N + (X*N)^(2/3 : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := h.swapped ε hε
  let A : ℝ := 1 + (2:ℝ)^ξ + (2:ℝ)^(2/3 : ℝ)
  refine ⟨C*2^ε*A, by positivity, ?_⟩
  intro X N hX hN
  have hX0 : 0 ≤ X := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hxξ := Real.rpow_nonneg hX0 ξ
  have hcross := Real.rpow_nonneg (mul_nonneg hX0 hN0) (2/3 : ℝ)
  calc
    _ ≤ _ := hb _ N (by linarith) hN
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (show (2*X)^ξ + N + (2*X *N)^(2/3 : ℝ) ≤ A*(X^ξ+N+(X*N)^(2/3 : ℝ)) by
          rw [Real.mul_rpow (by norm_num) hX0, show 2*X *N = 2*(X*N) by ring, Real.mul_rpow (by norm_num) (mul_nonneg hX0 hN0)]
          nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) ξ) hN0, mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (2/3 : ℝ)) hN0]) (by positivity)
    _ = _ := by
      rw [show 2*X *N = 2*(X*N) by ring, Real.mul_rpow (by norm_num) (mul_nonneg hX0 hN0)]
      ring
