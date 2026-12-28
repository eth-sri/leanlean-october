module

public import OAI.NumberTheory.DirichletL.CubicSieve.DualCoefficients

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT EisensteinSchwartzPoisson

open scoped Classical SchwartzMap

noncomputable section

local notation "O" => ActualEisensteinCubic.O

lemma cubicRow_norm_le_one (I) (hI : Admissible I) (z) : ‖cubicRow I z‖ ≤ 1 :=
  elementCharacter_norm_le_one I hI.2 z

lemma cubic_pair_fourier_summable (I J) (hI : Admissible I) (hJ : Admissible J)
    (W : 𝓢(ℝ, ℂ)) (t) (ht : 0 < t) :
    Summable (fun h : O => cubicRow I h * star (cubicRow J h) *
      paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun h => norm_nonneg _) _
    (paperRadialFourier_lattice_summable_norm W t ht)
  intro h
  simp only [norm_mul, norm_star]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (cubicRow_norm_le_one I hI h) (norm_nonneg _)).trans
      (by simpa  using cubicRow_norm_le_one J hJ h))
    (norm_nonneg _)).trans_eq (one_mul _)

variable {n : Type*} [Fintype n] (cols : n → Ideal O)

def cubicSmoothedCoprime
    (a : n → ℂ) (W : 𝓢(ℝ, ℂ)) (M)  :=
  ∑ j, ∑ k, if IsCoprime (cols j) (cols k) then
    star (a j) * a k * ∑' z : O, star (cubicRow (cols j) z) * cubicRow (cols k) z *
      W (‖eisEmbedding z‖ ^ 2 / M) else 0

variable (hc : ∀ j, Admissible (cols j)) (a : n → ℂ) (W : 𝓢(ℝ, ℂ)) (M : ℝ) (hM : 0 < M)
include hM

lemma cubicDualRow_summable :
    Summable (cubicDualRow cols hc a W M) := by
  apply summable_sum
  intro j hj
  apply summable_sum
  intro k hk
  by_cases hcop : IsCoprime (cols j) (cols k)
  · have hjN : 0 < Ideal.absNorm (cols j) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (primaryGenerator_ne_zero_ideal _ (hc j).2))
    have hkN : 0 < Ideal.absNorm (cols k) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (primaryGenerator_ne_zero_ideal _ (hc k).2))
    convert (cubic_pair_fourier_summable (cols j) (cols k) (hc j) (hc k) W
          (M / (Ideal.absNorm (cols j) * Ideal.absNorm (cols k))) (by positivity)).mul_left
          (star (a j) * a k * (star (gaussTwo (cols j) (hc j).2) * gaussTwo (cols k) (hc k).2) /
            (‖eisEmbedding (primaryGenerator (cols j))‖ * ‖eisEmbedding (primaryGenerator (cols k))‖)) using 1
    ext z
    rw [eisEmbedding_norm_sq_eq_absNorm_span]
    grind
  · simp only [ite_eq_right hcop]
    exact summable_zero

theorem cubicSmoothedCoprime_poisson :
    cubicSmoothedCoprime cols a W M =
      M * ∑' h : O, cubicDualRow cols hc a W M h := by
  rw [show ∑' h : O, cubicDualRow cols hc a W M h = ∑ j, ∑ k, if IsCoprime (cols j) (cols k) then star (a j) * a k * (star (gaussTwo (cols j) (hc j).2) * gaussTwo (cols k) (hc k).2) / ((‖eisEmbedding (primaryGenerator (cols j))‖ : ℂ) * (‖eisEmbedding (primaryGenerator (cols k))‖ : ℂ)) * ∑' h : O, cubicRow (cols j) h * star (cubicRow (cols k) h) * paperRadialFourier W (M * (Ideal.absNorm (Ideal.span {h}) : ℝ) / ((Ideal.absNorm (cols j) : ℝ) * (Ideal.absNorm (cols k) : ℝ))) else 0 by
      have hs (j k : n) : Summable (fun h => cubicRow (cols j) h * star (cubicRow (cols k) h) *
          paperRadialFourier W (M * Ideal.absNorm (Ideal.span {h}) /
            ((Ideal.absNorm (cols j) : ℝ) * (Ideal.absNorm (cols k) : ℝ)))) := by
        have hjN : 0 < (Ideal.absNorm (cols j) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
            (primaryGenerator_ne_zero_ideal _ (hc j).2))
        have hkN : 0 < (Ideal.absNorm (cols k) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
            (primaryGenerator_ne_zero_ideal _ (hc k).2))
        convert cubic_pair_fourier_summable _ _ (hc j) (hc k) W
          (M / ((Ideal.absNorm (cols j) : ℝ) * (Ideal.absNorm (cols k) : ℝ))) (by positivity) using 1
        ext z
        rw [eisEmbedding_norm_sq_eq_absNorm_span]
        grind
      unfold cubicDualRow
      rw [Summable.tsum_finsetSum (fun j hj => summable_sum (fun k hk => by
        split_ifs
        · simpa only [mul_assoc] using (hs j k).mul_left
            (star (a j) * a k * (star (gaussTwo (cols j) (hc j).2) * gaussTwo (cols k) (hc k).2) /
              (‖eisEmbedding (primaryGenerator (cols j))‖ * ‖eisEmbedding (primaryGenerator (cols k))‖))
        · exact summable_zero))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Summable.tsum_finsetSum (fun k hk => by
        split_ifs
        · simpa only [mul_assoc] using (hs j k).mul_left
            (star (a j) * a k * (star (gaussTwo (cols j) (hc j).2) * gaussTwo (cols k) (hc k).2) /
              (‖eisEmbedding (primaryGenerator (cols j))‖ * ‖eisEmbedding (primaryGenerator (cols k))‖))
        · exact summable_zero)]
      apply Finset.sum_congr rfl
      intro k hk
      split_ifs <;> simp only [tsum_zero, mul_assoc, tsum_mul_left]]
  unfold cubicSmoothedCoprime
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hcop : IsCoprime (cols j) (cols k)
  · rw [ite_eq_left hcop, ite_eq_left hcop, cubic_pair_poisson _ _ (hc j) (hc k) hcop W M hM, show ‖eisEmbedding (primaryGenerator (cols j) * primaryGenerator (cols k))‖ ^ 2 = (Ideal.absNorm (cols j) : ℝ) * (Ideal.absNorm (cols k) : ℝ) by rw [map_mul, norm_mul, mul_pow, primaryGenerator_norm_sq (cols j) (hc j).2, primaryGenerator_norm_sq (cols k) (hc k).2]]
    simp_rw [eisEmbedding_norm_sq_eq_absNorm_span]
    rw [map_mul, norm_mul, Complex.ofReal_mul]
    ring
  grind
