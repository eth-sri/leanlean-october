module

public import OAI.NumberTheory.DirichletL.CubicSieve.FrequencyShell

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open CompletedGauss ConcreteTraceCRT EisensteinSchwartzPoisson

open scoped Classical SchwartzMap

noncomputable section

local notation "O" => ActualEisensteinCubic.O

section
variable {n : Type*}

section
variable (cols : n → Ideal O) (hc : ∀ j, Admissible (cols j)) (a : n → ℂ) (j : n)

def cubicDualCoefficient  :=
  star (a j * gaussTwo (cols j) (hc j).2) / ‖eisEmbedding (primaryGenerator (cols j))‖

lemma cubicDualCoefficient_norm_sq :
    ‖cubicDualCoefficient cols hc a j‖ ^ 2 = ‖a j‖ ^ 2 / Ideal.absNorm (cols j) := by
  simp only [cubicDualCoefficient, norm_div, norm_star, norm_mul, gaussTwo_norm_one _ (hc j),
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_pow,
    primaryGenerator_norm_sq _ (hc j).2]

end

section
variable [Fintype n] (cols : n → Ideal O) (hc : ∀ j, Admissible (cols j)) (a : n → ℂ)

lemma cubicDualCoefficient_energy
    (N : ℝ) (hN : 0 < N) (hcols : ∀ j, N / 2 ≤ (Ideal.absNorm (cols j) : ℝ)) :
    ∑ j, ‖cubicDualCoefficient cols hc a j‖ ^ 2 ≤ 2 / N * ∑ j, ‖a j‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [cubicDualCoefficient_norm_sq]
  calc
    _ ≤ _ :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (hcols j)
    _ = _ := by field_simp

section
variable (W : 𝓢(ℝ, ℂ)) (M : ℝ) (h : O)

def cubicDualRow  :=
  ∑ j, ∑ k, if IsCoprime (cols j) (cols k) then
    star (a j) * a k * (star (gaussTwo (cols j) (hc j).2) * gaussTwo (cols k) (hc k).2) /
      (‖eisEmbedding (primaryGenerator (cols j))‖ * ‖eisEmbedding (primaryGenerator (cols k))‖) *
      (cubicRow (cols j) h * star (cubicRow (cols k) h)) *
      paperRadialFourier W (M * Ideal.absNorm (Ideal.span {h}) /
        (Ideal.absNorm (cols j) * Ideal.absNorm (cols k))) else 0

lemma cubicDualRow_eq_gram :
    cubicDualRow cols hc a W M h =
      ∑ j, ∑ k, (if IsCoprime (cols j) (cols k) then
        star (cubicRow (cols j) h * cubicDualCoefficient cols hc a j) *
          (cubicRow (cols k) h * cubicDualCoefficient cols hc a k) else 0) *
        paperRadialFourier W (M * Ideal.absNorm (Ideal.span {h}) /
          (Ideal.absNorm (cols j) * Ideal.absNorm (cols k))) := by
  unfold cubicDualRow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [isCoprime_comm (x := cols k) (y := cols j)]
  by_cases hcop : IsCoprime (cols j) (cols k)
  · rw [ite_eq_left hcop, ite_eq_left hcop, show (Ideal.absNorm (cols k) : ℝ) * Ideal.absNorm (cols j) = Ideal.absNorm (cols j) * Ideal.absNorm (cols k) from mul_comm _ _]
    congr 1
    simp only [cubicDualCoefficient, star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  grind

end

end

end

lemma cubicRow_zero_of_ne_one (I) (hI : Admissible I) (hI1 : I ≠ 1) :
    cubicRow I 0 = 0 := by
  have hI_top : I ≠ ⊤ := by grind
  have h := idealSymbol_cube_mask I 0 hI.2
  rw [ite_eq_right (by simpa only [Ideal.isCoprime_iff_sup_eq, Ideal.span_singleton_zero, sup_bot_eq] using hI_top)] at h
  exact eq_zero_of_pow_eq_zero h
