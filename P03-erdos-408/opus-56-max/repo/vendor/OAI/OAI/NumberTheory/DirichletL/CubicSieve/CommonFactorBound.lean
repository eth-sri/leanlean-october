module

public import OAI.NumberTheory.DirichletL.CubicSieve.QuotientColumns
public import OAI.NumberTheory.DirichletL.CubicSieve.Recurrence

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open CompletedGauss ConcretePrimeRowBridge CanonicalQuadraticSieve IdealMobiusDivisorSum SecondPassArithmetic EisensteinSchwartzPoisson

open scoped Classical

noncomputable section

local notation "O" => ActualEisensteinCubic.O

def frequencyCost (C ε : ℝ) (hε : 0 < ε) (M N)  :=
  M * (2/N) * (‖paperRadialFourier rowMajorant 0‖ +
    C * (IdealCoprimeSieveOperator.supportConstant ε hε * N^ε) *
      ∑' l : ℕ, frequencyMajorant M N l)

theorem cubic_common_factor_frequency_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : Type*} [Fintype n] [DecidableEq n]
        (ε : ℝ) (hε : 0 < ε) (M N : ℝ) (_hM : 0 < M)
        (cols : n → Ideal O) (_hinj : Function.Injective cols)
        (_hc : ∀ j, Admissible (cols j))
        (_hcols : ∀ j, N/2 ≤ Ideal.absNorm (cols j) ∧ Ideal.absNorm (cols j) ≤ N)
        (a : n → ℂ) (R : Finset O)
        (_hR : ∀ z ∈ R, Ideal.absNorm (Ideal.span {z}) ≤ M),
        ∑ z ∈ R, ‖∑ j, cubicRow (cols j) z * a j‖^2 ≤
          ∑ D ∈ gcdPool cols, ∑ E ∈ idealDivisors D,
            frequencyCost C ε hε (M / Ideal.absNorm E) (N / Ideal.absNorm D) *
              ∑ j, ‖descendedCoefficient D cols a (idealGenerator E) j‖^2 := by
  obtain ⟨C,hC,hrec⟩ := cubic_smoothed_frequency_recurrence_all rowMajorant
  refine ⟨C,hC,?_⟩
  intro n _ _ ε hε M N hM cols hinj hc hcols a R hR
  apply (finite_energy_le_compact_descendants cols hc a R M hM hR).trans
  apply Finset.sum_le_sum
  intro D hD
  have hc0 (j : n) : cols j ≠ 0 := primaryGenerator_ne_zero_ideal _ (hc j).2
  have hDN := columnDivisorPool_norm_bounds cols hc0 N (fun j => (hcols j).2) D (gcdPool_subset_columnDivisorPool cols hc0 hD)
  have hD0 := gcdPool_ne_zero cols hc0 D hD
  have hDN0 : 0 < (Ideal.absNorm D : ℝ) := by linarith
  apply Finset.sum_le_sum
  intro E hE
  have hE0 : E ≠ 0 := ne_zero_of_dvd_ne_zero hD0 ((mem_idealDivisors hD0).mp hE)
  rw [compact_descendant_restrict]
  have hh := hrec ε hε _ _
    (div_pos hM (show 0 < (Ideal.absNorm E : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hE0))) (show 1 ≤ N / (Ideal.absNorm D : ℝ) from (one_le_div hDN0).mpr hDN.2) _ (show Function.Injective (quotientColumn D cols) by
        intro j k he
        exact Subtype.ext (hinj (idealQuotient_injective_on D j.property k.property he)))
    (fun j => ⟨cubic_admissible_quotient (hc j.val) j.property, show N / (Ideal.absNorm D : ℝ) /2 ≤ (Ideal.absNorm (quotientColumn D cols j) : ℝ) ∧ (Ideal.absNorm (quotientColumn D cols j) : ℝ) ≤ N / (Ideal.absNorm D : ℝ) by
        have hD0 := ne_zero_of_dvd_ne_zero (primaryGenerator_ne_zero_ideal _ (hc j.val).2) j.property
        have he : Ideal.absNorm (quotientColumn D cols j) * Ideal.absNorm D =
            (Ideal.absNorm (cols j.val) : ℝ) := by
          rw [mul_comm, ← Nat.cast_mul, ← map_mul, quotientColumn, idealQuotient_mul j.property]
        refine ⟨?_, idealQuotient_norm_le hD0 j.property N (hcols j.val).2⟩
        have hh : N/2 / Ideal.absNorm D ≤ Ideal.absNorm (quotientColumn D cols j) := by
          apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD0))).mpr
          grind
        grind⟩)
    (quotientCoefficient D cols a (idealGenerator E))
  rw [quotientCoefficient_energy] at hh
  convert hh using 1
  dsimp only [frequencyCost]
  ring

theorem common_factor_uniform_cost {n } [Fintype n]
    (C ε U M N : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hN : 0 ≤ N)
    (cols : n → Ideal O) (hc : ∀ j, Admissible (cols j))
    (hnorm : ∀ j, (Ideal.absNorm (cols j) : ℝ) ≤ N) (a)
    (hcost : ∀ D ∈ gcdPool cols, ∀ E ∈ idealDivisors D,
      frequencyCost C ε hε (M/ Ideal.absNorm E) (N/ Ideal.absNorm D) ≤ U) :
    ∑ D ∈ gcdPool cols, ∑ E ∈ idealDivisors D,
      frequencyCost C ε hε (M/(Ideal.absNorm E : ℝ)) (N/(Ideal.absNorm D : ℝ)) *
        ∑ j, ‖descendedCoefficient D cols a (idealGenerator E) j‖^2 ≤
      U*(DivisorBlockCauchy.divisorConstant ε hε*N^ε)^2*∑ j, ‖a j‖^2 := by
  have hsub := gcdPool_subset_columnDivisorPool cols
    (fun j => primaryGenerator_ne_zero_ideal _ (hc j).2)
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro D hD
      apply Finset.sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_right (hcost D hD E hE) (by positivity)
    _ = U* ∑ D ∈ gcdPool cols, ∑ E ∈ idealDivisors D,
        ∑ j, ‖descendedCoefficient D cols a (idealGenerator E) j‖^2 := by
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      gcongr
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (show ∑ D ∈ columnDivisorPool cols, ∑ E ∈ idealDivisors D, ∑ j, ‖descendedCoefficient D cols a (idealGenerator E) j‖^2 ≤ (OAI.DivisorBlockCauchy.divisorConstant ε hε * N^ε)^2 * ∑ j, ‖a j‖^2 by
          have hc0 (j : n) : cols j ≠ 0 := primaryGenerator_ne_zero_ideal _ (hc j).2
          let B := OAI.DivisorBlockCauchy.divisorConstant ε hε * N^ε
          have hcard (D : Ideal O) (hD : D ∈ columnDivisorPool cols) :
              (idealDivisors D).card ≤ B := by
            have hd := columnDivisorPool_norm_bounds cols hc0 N hnorm D hD
            exact ((IdealDivisorBound.ideal_divisor_small_power ε hε).choose_spec.2 D (by
                intro he
                have hh := hd.1
                norm_num [he] at hh)).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hd.2 hε.le)
                (OAI.DivisorBlockCauchy.divisorConstant_pos ε hε).le)
          calc
            _ ≤ _ := by
              apply Finset.sum_le_sum
              intro D hD
              calc
                _ ≤ _ := by
                  apply Finset.sum_le_sum
                  intro E hE
                  exact Finset.sum_le_sum (fun j hj => pow_le_pow_left₀ (norm_nonneg _)
                    (show ‖descendedCoefficient D cols a (OAI.ConcretePrimeRowBridge.idealGenerator E) j‖ ≤ ‖if D ∣ cols j then a j else 0‖ by
                        unfold descendedCoefficient
                        rw [norm_mul]
                        exact (mul_le_mul_of_nonneg_right
                          (elementCharacter_norm_le_one _ (totalQuotient_cubic_admissible D _ (hc j)).2 (OAI.ConcretePrimeRowBridge.idealGenerator E))
                          (norm_nonneg _)).trans_eq (one_mul _)) 2)
                _ = (idealDivisors D).card * ∑ j, ‖if D ∣ cols j then a j else 0‖^2 := by
                  simp
                _ ≤ _ := mul_le_mul_of_nonneg_right (hcard D hD) (by positivity)
            _ = B * ∑ D ∈ columnDivisorPool cols, ∑ j, ‖if D ∣ cols j then a j else 0‖^2 := by
              rw [Finset.mul_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (OAI.DivisorBlockCauchy.divisor_mask_energy_small_power ε hε _ cols hc0 N hnorm a) (mul_nonneg (OAI.DivisorBlockCauchy.divisorConstant_pos ε hε).le (Real.rpow_nonneg hN _))
            _ = _ := by ring) hU
    _ = _ := by ring
