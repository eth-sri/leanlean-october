module

public import OAI.NumberTheory.DirichletL.Fourier.LogDensity
public import OAI.NumberTheory.DirichletL.CubicSieve.TwistedProfiles

@[expose] public noncomputable section

namespace OAI

open Filter Finset Set

namespace CanonicalQuadraticSieve

def HasSieveExponent (α : ℝ)  :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
    sieveNorm M N ≤ C * (M * N) ^ ε * (M + N ^ α)

theorem hasSieveExponent_two : HasSieveExponent 2 := by
  intro ε hε
  let C := QuadraticInitialBound.initialSieveConstant
  have hC : 0 < C := QuadraticInitialBound.initialSieveConstant_pos
  refine ⟨4 * C, by positivity, ?_⟩
  intro M N hM hN
  have hc : (⌈N⌉₊ : ℝ) ≤ 2 * N := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ N by linarith)]
  have hc2 : ⌈N⌉₊ ^ 2 ≤ 4 * N ^ 2 := by nlinarith
  have he : 1 ≤ (M * N) ^ ε := Real.one_le_rpow (by nlinarith) hε.le
  rw [Real.rpow_two]
  calc
    _ ≤ _ := sieveNorm_initial M N hM hN
    _ ≤ 4 * C * (M + N ^ 2) := by nlinarith
    _ ≤ _ := by
      nlinarith [show 0 ≤ 4 * C * (M + N ^ 2) by positivity]

section
variable {α : ℝ} (h : HasSieveExponent α)
include h

theorem HasSieveExponent.reverse :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      sieveNorm M N ≤ C * (M * N) ^ ε * (N + M ^ α) := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨262144 * C, by positivity, ?_⟩
  intro M N hM hN
  calc
    _ ≤ _ := sieveNorm_reverse_le M N
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (hb N M hN hM) (by norm_num)
    _ = _ := by ring

theorem HasSieveExponent.divisor_pair :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M N D₁ D₂ : ℝ,
      1 ≤ M → 1 ≤ N → 1 ≤ D₁ → 1 ≤ D₂ → D₁ ≤ N → D₂ ≤ N →
      Real.sqrt (D₁ * D₂ * sieveNorm M (N / D₁) * sieveNorm M (N / D₂)) ≤
        C * (M * N) ^ ε * (N + M ^ α * (D₁ * D₂)) := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := h.reverse ε hε
  refine ⟨C, hC, ?_⟩
  intro M N D₁ D₂ hM hN hD₁ hD₂ hD₁N hD₂N
  have hbound (D : ℝ) (hD : 1 ≤ D) (hDN : D ≤ N) :
      sieveNorm M (N / D) ≤ C * (M * N) ^ ε * (N / D + M ^ α) := by
    apply (hb M _ hM ((le_div_iff₀ (by linarith)).mpr (by simpa using hDN))).trans
    have hprod : M * (N / D) ≤ M * N := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact div_le_self (by linarith) hD
    gcongr
  have hN : 0 ≤ N := (by linarith)
  have hQ : 0 ≤ M ^ α := (Real.rpow_nonneg (by linarith) _)
  have hC : 0 ≤ C * (M * N) ^ ε := (by positivity)
  have h₁ := (hbound D₁ hD₁ hD₁N)
  have h₂ := (hbound D₂ hD₂ hD₂N)
  have hD₁le : D₁ ≤ D₁ * D₂ := by nlinarith
  have hD₂le : D₂ ≤ D₁ * D₂ := by nlinarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ D₁ * D₂ * (C * (M * N) ^ ε * (N / D₁ + M ^ α)) * (C * (M * N) ^ ε * (N / D₂ + M ^ α)) := by
      gcongr
      exact sieveNorm_nonneg _ _
    _ = (C * (M * N) ^ ε) ^ 2 * ((N + M ^ α * D₁) * (N + M ^ α * D₂)) := by field_simp
    _ ≤ (C * (M * N) ^ ε) ^ 2 * ((N + M ^ α * (D₁ * D₂)) * (N + M ^ α * (D₁ * D₂))) := by gcongr
    _ = _ := by ring

end

open IdealCoprimeSieveOperator DivisorBlockCauchy

variable {n p : Type*} [Fintype n] [Fintype p]

variable (ε : ℝ) (hε : 0 < ε) (N : ℝ) (a : n → ℂ) (b : p → ℂ)

def divisorEnergyFactor  :=
  256 * (supportConstant ε hε * divisorConstant ε hε) * (N ^ ε) ^ 2 *
    Real.sqrt (∑ j, ‖a j‖ ^ 2) * Real.sqrt (∑ k, ‖b k‖ ^ 2)

theorem divisorEnergyFactor_nonneg :
    0 ≤ divisorEnergyFactor ε hε N a b := by
  have hs := (supportConstant_pos ε hε).le
  have hd := (divisorConstant_pos ε hε).le
  unfold divisorEnergyFactor
  positivity
