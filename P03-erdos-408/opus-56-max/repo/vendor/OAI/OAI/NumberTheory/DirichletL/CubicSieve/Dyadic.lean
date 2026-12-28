module

public import OAI.NumberTheory.DirichletL.CubicSieve.ExtractionBounds

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve

local notation "O" => ActualEisensteinCubic.O

lemma extracted_norm_bounds (I : Ideal O) (hI : I ≠ 0) :
    (1 ≤ (Ideal.absNorm (firstPart I) : ℝ) ∧
      (Ideal.absNorm (firstPart I) : ℝ) ≤ Ideal.absNorm I) ∧
    1 ≤ (Ideal.absNorm (secondPart I) : ℝ) ∧
      (Ideal.absNorm (secondPart I) : ℝ) ≤ Ideal.absNorm I := by
  have hn := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hp := extracted_parts_ne_zero I hI
  have hdb : secondPart I ∣ I := ⟨firstPart I * secondPart I * cubePart I ^ 3, by
    calc
      I = _ := cubic_factorization I hI
      _ = _ := by ring⟩
  exact ⟨⟨by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hp.1), by exact_mod_cast Nat.le_of_dvd hn (map_dvd Ideal.absNorm ⟨secondPart I ^ 2 * cubePart I ^ 3, by
        simpa only [mul_assoc] using cubic_factorization I hI⟩)⟩,
    ⟨by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hp.2.1), by exact_mod_cast Nat.le_of_dvd hn (map_dvd Ideal.absNorm hdb)⟩⟩

def extractionLabel (M) (z : O)  :=
  (CanonicalQuadraticSieve.divisorDyadicLabel M (firstPart (Ideal.span {z})),
   CanonicalQuadraticSieve.divisorDyadicLabel M (secondPart (Ideal.span {z})))

section
variable (R : Finset O) (M : ℝ)

def extractionBin
    (j)  :=
  R.filter (fun z => extractionLabel M z = j)

lemma extractionBin_bounds
    (hR : ∀ z ∈ R, z ≠ 0 ∧ Ideal.absNorm (Ideal.span {z}) ≤ M)
    (j)
    (z) (hz : z ∈ extractionBin R M j) :
    (CanonicalQuadraticSieve.divisorDyadicScale j.1.val ≤
        Ideal.absNorm (firstPart (Ideal.span {z})) ∧
      Ideal.absNorm (firstPart (Ideal.span {z})) ≤
        2 * CanonicalQuadraticSieve.divisorDyadicScale j.1.val) ∧
    CanonicalQuadraticSieve.divisorDyadicScale j.2.val ≤
        Ideal.absNorm (secondPart (Ideal.span {z})) ∧
      Ideal.absNorm (secondPart (Ideal.span {z})) ≤
        2 * CanonicalQuadraticSieve.divisorDyadicScale j.2.val := by
  obtain ⟨hzR, hj⟩ := Finset.mem_filter.mp hz
  have hparts := extracted_norm_bounds (Ideal.span {z})
    (Ideal.span_singleton_eq_bot.not.mpr (hR z hzR).1)
  have hx := CanonicalQuadraticSieve.divisorDyadicLabel_bounds M _ hparts.1.1
    (hparts.1.2.trans (hR z hzR).2)
  have hy := CanonicalQuadraticSieve.divisorDyadicLabel_bounds M _ hparts.2.1
    (hparts.2.2.trans (hR z hzR).2)
  have hj1 := congrArg Prod.fst hj
  have hj2 := congrArg Prod.snd hj
  change CanonicalQuadraticSieve.divisorDyadicLabel M _ = j.1 at hj1
  change CanonicalQuadraticSieve.divisorDyadicLabel M _ = j.2 at hj2
  rw [hj1] at hx
  rw [hj2] at hy
  refine ⟨⟨max_le hparts.1.1 hx.1.le, ?_⟩, ⟨max_le hparts.2.1 hy.1.le, ?_⟩⟩
  · change _ ≤ 2 * max 1 _
    linarith [le_max_right 1 ((2 : ℝ)^j.1.val/2)]
  · change _ ≤ 2 * max 1 _
    linarith [le_max_right 1 ((2 : ℝ)^j.2.val/2)]

end

theorem full_element_dyadic_extraction {n } [Fintype n] [DecidableEq n]
    (R) (hRne : R.Nonempty) (M N : ℝ)
    (hR : ∀ z ∈ R, z ≠ 0 ∧ (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ M)
    (cols) (hinj : Function.Injective cols)
    (hcols : ∀ j, Admissible (cols j) ∧ (Ideal.absNorm (cols j) : ℝ) ≤ N)
    (coef : n → ℂ) :
    ∃ X Y : ℝ, 1 ≤ X ∧ 1 ≤ Y ∧ X * Y ^ 2 ≤ M ∧
      ∑ z ∈ R, ‖∑ j, coef j * elementCharacter (cols j) (hcols j).1.2 z‖ ^ 2 ≤
        (192 * 128 ^ 2 : ℝ) *
          (CanonicalQuadraticSieve.columnDyadicLength M + 1 : ℝ) ^ 2 *
          (M / (X * Y ^ 2)) ^ (1 / 3 : ℝ) *
          min (Y * sieveNorm (2 * X) N) (X * sieveNorm (2 * Y) N) *
          ∑ j, ‖coef j‖ ^ 2 := by
  let J := Fin (CanonicalQuadraticSieve.columnDyadicLength M + 1) ×
    Fin (CanonicalQuadraticSieve.columnDyadicLength M + 1)
  let active : Finset J := Finset.univ.filter (fun j => (extractionBin R M j).Nonempty)
  let E : O → ℝ := fun z => ‖∑ j, coef j * elementCharacter (cols j) (hcols j).1.2 z‖ ^ 2
  let b : J → ℝ := fun j => ∑ z ∈ extractionBin R M j, E z
  have hactive : active.Nonempty := by
    obtain ⟨z, hz⟩ := hRne
    refine ⟨extractionLabel M z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image active b hactive
  have hbnonneg : 0 ≤ b j := by positivity
  let X := CanonicalQuadraticSieve.divisorDyadicScale j.1.val
  let Y := CanonicalQuadraticSieve.divisorDyadicScale j.2.val
  have hX : 1 ≤ X := CanonicalQuadraticSieve.divisorDyadicScale_ge_one _
  have hY : 1 ≤ Y := CanonicalQuadraticSieve.divisorDyadicScale_ge_one _
  have hXY := show CanonicalQuadraticSieve.divisorDyadicScale j.1.val * CanonicalQuadraticSieve.divisorDyadicScale j.2.val ^ 2 ≤ M by
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hj).2
      have hzR := (Finset.mem_filter.mp hz).1
      have hI := Ideal.span_singleton_eq_bot.not.mpr (hR z hzR).1
      have hh := extractionBin_bounds R M hR j z hz
      calc
        _ ≤ _ :=
          mul_le_mul hh.1.1 (pow_le_pow_left₀
            (le_trans (by norm_num) (CanonicalQuadraticSieve.divisorDyadicScale_ge_one _)) hh.2.1 2)
            (sq_nonneg _) (Nat.cast_nonneg _)
        _ ≤ _ :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr
                (Ideal.absNorm_eq_zero_iff.not.mpr (extracted_parts_ne_zero _ hI).2.2)))
        _ = _ := (extracted_norm_product _ hI).symm
        _ ≤ M := (hR z hzR).2
  refine ⟨X, Y, hX, hY, hXY, ?_⟩
  calc
    _ ≤ _ := show ∑ z ∈ R, E z ≤ Fintype.card J * b j by
        rw [show ∑ z ∈ R, E z = ∑ j, ∑ z ∈ extractionBin R M j, E z by
            simp only [extractionBin, Finset.sum_filter]
            rw [Finset.sum_comm]
            simp]
        calc
          _ ≤ ∑ k : J, b j := by
            apply Finset.sum_le_sum
            intro k hk
            by_cases hka : k ∈ active
            · grind
            · have hempty : extractionBin R M k = ∅ := by
                exact Finset.not_nonempty_iff_eq_empty.mp (show ¬ (extractionBin R M k).Nonempty by simpa only [active, Finset.mem_filter, Finset.mem_univ, true_and] using hka)
              grind
          _ = _ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (full_element_dyadic_block_bound (extractionBin R M j)
          (fun z hz => (hR z (Finset.mem_filter.mp hz).1).1) M X Y N hX hY hXY
          (fun z hz => (extractionBin_bounds R M hR j z hz).1)
          (fun z hz => (extractionBin_bounds R M hR j z hz).2)
          (fun z hz => (hR z (Finset.mem_filter.mp hz).1).2) cols hinj hcols coef) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
