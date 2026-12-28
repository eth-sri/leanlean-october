module

public import OAI.NumberTheory.DirichletL.CubicSieve.Smoothed
public import OAI.NumberTheory.DirichletL.CubicSieve.DescentEnergy

public section

namespace OAI.SevenEighths.CubicSieve

open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT ConcretePrimeRowBridge CanonicalQuadraticSieve IdealMobiusDivisorSum SecondPassArithmetic

open scoped Classical

noncomputable section

local notation "O" => ActualEisensteinCubic.O

lemma dividedMajorant_tsum (P : O → ℂ) (d) (hd : d ≠ 0)
    (M) (hM : 0 < M) :
    ∑ z ∈ dividedRows (rowMajorantBall M) d,
      rowMajorant (‖eisEmbedding (d*z)‖^2 / M) * P z =
      ∑' z : O, rowMajorant (‖eisEmbedding z‖^2 /
        (M / (Ideal.absNorm (Ideal.span {d}) : ℝ))) * P z := by
  symm
  rw [← show (fun z => rowMajorant (‖eisEmbedding (d*z)‖^2 / M) * P z) =
      fun z => rowMajorant (‖eisEmbedding z‖^2 /
        (M / Ideal.absNorm (Ideal.span {d}))) * P z by
          funext z; rw [show rowMajorant (‖eisEmbedding (d*z)‖^2 / M) = rowMajorant (‖eisEmbedding z‖^2 / (M / (Ideal.absNorm (Ideal.span {d}) : ℝ))) by
              rw [map_mul, norm_mul, mul_pow, eisEmbedding_norm_sq_eq_absNorm_span d]
              grind]]
  apply tsum_eq_sum
  intro z hz
  rw [rowMajorant_zero_outside M hM (d*z) (by
      intro hin
      apply hz
      apply Finset.mem_image.mpr
      refine ⟨d*z, Finset.mem_filter.mpr ⟨hin, dvd_mul_right d z⟩, ?_⟩
      apply mul_left_cancel₀ hd
      exact elementQuotient_mul d (d*z) (dvd_mul_right d z)), zero_mul]

variable {n : Type*} [Fintype n] (cols : n → Ideal O)

lemma majorant_coprime_tsum (a) (M) (hM : 0 < M) :
    (∑' z : O, rowMajorant (‖eisEmbedding z‖^2 / M) *
      ∑ j, ∑ k, if IsCoprime (cols j) (cols k) then
        star (cubicRow (cols j) z * a j) * (cubicRow (cols k) z * a k) else 0) =
      cubicSmoothedCoprime cols a rowMajorant M := by
  have hs (j k : n) := show Summable (fun z : O => rowMajorant (‖eisEmbedding z‖^2 / M) * (fun z => if IsCoprime (cols j) (cols k) then star (cubicRow (cols j) z * a j) * (cubicRow (cols k) z * a k) else 0) z) by
      apply (hasSum_sum_of_ne_finset_zero (s := rowMajorantBall M) ?_).summable
      intro z hz
      rw [rowMajorant_zero_outside M hM z hz, zero_mul]
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun j hj => summable_sum (fun k hk => hs j k))]
  unfold cubicSmoothedCoprime
  apply Finset.sum_congr rfl
  intro j hj
  rw [Summable.tsum_finsetSum (fun k hk => hs j k)]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hcop : IsCoprime (cols j) (cols k)
  · simp only [ite_eq_left hcop]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro z
    simp only [star_mul]
    ring
  · simp only [ite_eq_right hcop, mul_zero, tsum_zero]

lemma gcdPool_subset_columnDivisorPool (hc : ∀ j, cols j ≠ 0) :
    gcdPool cols ⊆ columnDivisorPool cols := by
  intro D hD
  obtain ⟨⟨j,k⟩, _, rfl⟩ := Finset.mem_image.mp hD
  exact mem_columnDivisorPool_of_dvd cols hc j _ (gcd_dvd_left _ _)

theorem finite_energy_le_compact_descendants (hc : ∀ j, Admissible (cols j)) (a)
    (R) (M : ℝ) (hM : 0 < M)
    (hR : ∀ z ∈ R, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ M) :
    ∑ z ∈ R, ‖∑ j, cubicRow (cols j) z * a j‖^2 ≤
      ∑ D ∈ gcdPool cols, ∑ E ∈ idealDivisors D,
        ‖cubicSmoothedCoprime (fun j => totalQuotient D (cols j))
          (descendedCoefficient D cols a (idealGenerator E)) rowMajorant
          (M / (Ideal.absNorm E : ℝ))‖ := by
  apply (finite_row_energy_le_rowMajorant
        (fun z => ∑ j, cubicRow (cols j) z * a j) R M hM hR).trans
  apply (Complex.re_le_norm _).trans
  rw [rowMajorant_tsum_eq_sum _ M hM,
    show ∑ z ∈ rowMajorantBall M, (fun z => OAI.SecondPassArithmetic.rowMajorant (‖OAI.ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / M)) z * (‖∑ j, cubicRow (cols j) z * a j‖ ^ 2 : ℝ) = ∑ D ∈ gcdPool cols, ∑ z ∈ rowMajorantBall M, (fun z => OAI.SecondPassArithmetic.rowMajorant (‖OAI.ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / M)) z * ∑ j, ∑ k, cubicGcdTerm D cols a z j k by
        have hp (z : O) (j k : n) :
            ∑ D ∈ gcdPool cols, cubicGcdTerm D cols a z j k =
            star (cubicRow (cols j) z * a j) * (cubicRow (cols k) z * a k) := by
          rw [Finset.sum_eq_single (gcd (cols j) (cols k))]
          · simp only [cubicGcdTerm, ite_true]
          · intro D hD hne
            exact ite_eq_right (Ne.symm hne)
          · exact fun h => (h (CanonicalQuadraticSieve.mem_gcdPool cols j k)).elim
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z hz
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        conv_rhs => arg 2; ext j; rw [Finset.sum_comm]
        simp_rw [hp]
        simpa  using CoprimeSieveOperator.square_norm_sum
          (fun j => cubicRow (cols j) z * a j)]
  have he (D : Ideal O) (hD : D ∈ gcdPool cols) :=
    show ∑ z ∈ rowMajorantBall M, rowMajorant (‖eisEmbedding z‖^2 / M) * ∑ j, ∑ k, cubicGcdTerm D cols a z j k = ∑ E ∈ idealDivisors D, (UniqueFactorizationMonoid.moebius E : ℂ) * cubicSmoothedCoprime (fun j => totalQuotient D (cols j)) (descendedCoefficient D cols a (idealGenerator E)) rowMajorant (M / (Ideal.absNorm E : ℝ)) by
        have hD := (show Admissible D by
            obtain ⟨⟨j,k⟩, _, rfl⟩ := Finset.mem_image.mp hD
            exact cubic_admissible_of_dvd (hc j) (gcd_dvd_left _ _)).2
        rw [cubic_gcd_mobius_descent D hD cols hc a]
        apply Finset.sum_congr rfl
        intro E hE
        have hE0 : E ≠ 0 := by
          intro he
          have hh := (mem_idealDivisors (primaryGenerator_ne_zero_ideal D hD)).mp hE
          rw [he, zero_dvd_iff] at hh
          exact primaryGenerator_ne_zero_ideal D hD hh
        congr 1
        rw [dividedMajorant_tsum _ _ (idealGenerator_ne_zero E hE0) M hM, span_idealGenerator]
        apply majorant_coprime_tsum
        have hNE : 0 < Ideal.absNorm E := by
          exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hE0)
        positivity
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro D hD
      rw [he D hD]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro E hE
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (QuadraticInitialBound.norm_ideal_moebius_le_one E)
        (norm_nonneg _)).trans_eq (one_mul _)
