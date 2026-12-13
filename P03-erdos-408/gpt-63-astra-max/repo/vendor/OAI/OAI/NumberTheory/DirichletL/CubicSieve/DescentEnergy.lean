module

public import OAI.NumberTheory.DirichletL.CubicSieve.Gauss

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge
open CanonicalQuadraticSieve (idealQuotient totalQuotient gcdPool)

def elementQuotient (d z : Eis) : Eis := if h : d ∣ z then h.choose else 0

lemma elementQuotient_mul (d z : Eis) (h : d ∣ z) : d * elementQuotient d z = z := by
  rw [elementQuotient, dite_eq_left h]
  exact h.choose_spec.symm

lemma elementQuotient_injective (d : Eis) : Set.InjOn (elementQuotient d) {z | d ∣ z} := by
  intro x hx y hy he
  rw [← elementQuotient_mul d x hx, ← elementQuotient_mul d y hy, he]

section
variable (R : Finset Eis) (d : Eis)

def dividedRows : Finset Eis :=
  R.filter (fun z => d ∣ z) |>.image <| elementQuotient d

lemma sum_divisible_rows (f : Eis → ℂ) :
    (∑ z ∈ R, if d ∣ z then f z else 0) =
      ∑ w ∈ dividedRows R d, f (d * w) := by
  rw [← Finset.sum_filter]
  unfold dividedRows
  rw [Finset.sum_image <| by
    intro x hx y hy he
    exact elementQuotient_injective d (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 he]
  apply Finset.sum_congr rfl
  intro z hz
  rw [elementQuotient_mul d z (Finset.mem_filter.mp hz).2]

end

lemma cubicRow_mul_argument (I : EisIdeal) (hI : primaryGenerator I ≠ 0) (x y : Eis) :
    cubicRow I (x * y) = cubicRow I x * cubicRow I y := elementCharacter I hI |>.map_mul x y

lemma totalQuotient_cubic_admissible (D I : EisIdeal) (hI : Admissible I) :
    Admissible <| totalQuotient D I := by
  by_cases h : D ∣ I
  · rw [totalQuotient, ite_eq_left h]
    exact cubic_admissible_quotient hI h
  · rw [totalQuotient, ite_eq_right h]
    exact ⟨squarefree_one, by rw [primaryGenerator_one]; exact one_ne_zero⟩

section
variable {n : Type*}

def descendedCoefficient (D : EisIdeal) (cols : n → EisIdeal)
    (a : n → ℂ) (d : Eis) (j : n) : ℂ :=
  cubicRow (totalQuotient D <| cols j) d * (if D ∣ cols j then a j else 0)

variable [Fintype n] (D : EisIdeal) (cols : n → EisIdeal)

def residualGram (a : n → ℂ) (z : Eis) : ℂ :=
  ∑ j, ∑ k, if IsCoprime (totalQuotient D <| cols j) <| totalQuotient D <| cols k then
    star (cubicRow (totalQuotient D <| cols j) z * a j) *
      (cubicRow (totalQuotient D <| cols k) z * a k) else 0

lemma residualGram_rescale
    (hcols : ∀ j, Admissible <| cols j) (a : n → ℂ) (d w : Eis) :
    residualGram D cols (fun j => if D ∣ cols j then a j else 0) (d * w) =
      residualGram D cols (descendedCoefficient D cols a d) w := by
  unfold residualGram
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs
  · rw [cubicRow_mul_argument _ (totalQuotient_cubic_admissible D _ <| hcols j).2,
      cubicRow_mul_argument _ (totalQuotient_cubic_admissible D _ <| hcols k).2]
    simp only [descendedCoefficient, star_mul]
    ring
  · rfl

end

lemma ideal_dvd_span_iff_generator (E : EisIdeal) (z : Eis) :
    E ∣ ⟮z⟯ ↔ idealGenerator E ∣ z := by
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  have he : z ∈ ⟮idealGenerator E⟯ ↔ idealGenerator E ∣ z :=
    Ideal.mem_span_singleton
  rwa [span_idealGenerator] at he

section
variable {n : Type*} [Fintype n] (D : EisIdeal) (hD : primaryGenerator D ≠ 0) (cols : n → EisIdeal)
  (hcols : ∀ j, Admissible <| cols j) (a : n → ℂ) (R : Finset Eis) (w : Eis → ℂ)
include hcols

lemma sum_dividedRows_residualGram_rescale (d : Eis) :
    (∑ z ∈ dividedRows R d,
      w (d * z) * residualGram D cols (fun j => if D ∣ cols j then a j else 0) (d * z)) =
      ∑ z ∈ dividedRows R d,
        w (d * z) * residualGram D cols (descendedCoefficient D cols a d) z := by
  apply Finset.sum_congr rfl
  intro z _
  rw [residualGram_rescale D cols hcols a]

include hD in
theorem cubic_gcd_mobius_descent :
    (∑ z ∈ R, w z * ∑ j, ∑ k, cubicGcdTerm D cols a z j k) =
      ∑ E ∈ IdealMobiusDivisorSum.idealDivisors D,
        (UniqueFactorizationMonoid.moebius E : ℂ) *
          ∑ z ∈ dividedRows R <| idealGenerator E,
            w (idealGenerator E * z) *
              residualGram D cols (descendedCoefficient D cols a <| idealGenerator E) z := by
  let b := fun j => if D ∣ cols j then a j else 0
  have ht (z : Eis) : (∑ j, ∑ k, cubicGcdTerm D cols a z j k) =
      star (cubicRow D z) * cubicRow D z * residualGram D cols b z := by
    simp only [cubicGcdTerm_eq_quotient D <| primaryGenerator_ne_zero_ideal D hD,
      residualGram, b, Finset.mul_sum]
  calc
    _ = ∑ z ∈ R, ∑ E ∈ IdealMobiusDivisorSum.idealDivisors D,
        (UniqueFactorizationMonoid.moebius E : ℂ) *
          (if idealGenerator E ∣ z then w z * residualGram D cols b z else 0) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [ht, cubicRow_common_mobius D hD, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro E hE
      rw [ideal_dvd_span_iff_generator]
      split_ifs <;> ring
    _ = ∑ E ∈ IdealMobiusDivisorSum.idealDivisors D,
        (UniqueFactorizationMonoid.moebius E : ℂ) *
          ∑ z ∈ R, if idealGenerator E ∣ z then w z * residualGram D cols b z else 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro E hE
      rw [sum_divisible_rows]
      exact congrArg ((UniqueFactorizationMonoid.moebius E : ℂ) * ·)
        <| sum_dividedRows_residualGram_rescale D cols hcols a R w <| idealGenerator E

end
open CanonicalQuadraticSieve IdealMobiusDivisorSum DivisorBlockCauchy

lemma descendedCoefficient_norm_le {n : Type*} (D : EisIdeal) (cols : n → EisIdeal)
    (hc : ∀ j, Admissible <| cols j) (a : n → ℂ) (d : Eis) (j : n) :
    ‖descendedCoefficient D cols a d j‖ ≤ ‖if D ∣ cols j then a j else 0‖ := by
  unfold descendedCoefficient
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (elementCharacter_norm_le_one _ (totalQuotient_cubic_admissible D _ <| hc j).2 d)
    (norm_nonneg _) |>.trans_eq <| one_mul _

theorem descended_energy_small_power {n : Type*} [Fintype n]
    (ε : ℝ) (hε : 0 < ε) (cols : n → EisIdeal)
    (hc : ∀ j, Admissible <| cols j) (N : ℝ) (hN0 : 0 ≤ N)
    (hN : ∀ j, 𝒩 (cols j) ≤ N) (a : n → ℂ) :
    (∑ D ∈ columnDivisorPool cols, ∑ E ∈ idealDivisors D,
      ∑ j, ‖descendedCoefficient D cols a (idealGenerator E) j‖^2) ≤
        (divisorConstant ε hε * N^ε)^2 * ∑ j, ‖a j‖^2 := by
  have hc0 (j : n) : cols j ≠ 0 := primaryGenerator_ne_zero_ideal _ (hc j).2
  let B := divisorConstant ε hε * N^ε
  have hB : 0 ≤ B := mul_nonneg (divisorConstant_pos ε hε).le <| Real.rpow_nonneg hN0 _
  have hcard (D : EisIdeal) (hD : D ∈ columnDivisorPool cols) :
      (idealDivisors D |>.card : ℝ) ≤ B := by
    have hd := columnDivisorPool_norm_bounds cols hc0 N hN D hD
    exact IdealDivisorBound.ideal_divisor_small_power ε hε |>.choose_spec.2 D (by
      intro he
      have hh := hd.1
      norm_num [he] at hh) |>.trans
      <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hd.2 hε.le)
        (divisorConstant_pos ε hε).le
  calc
    _ ≤ ∑ D ∈ columnDivisorPool cols, B * ∑ j, ‖if D ∣ cols j then a j else 0‖^2 := by
      apply Finset.sum_le_sum
      intro D hD
      calc
        _ ≤ ∑ E ∈ idealDivisors D, ∑ j, ‖if D ∣ cols j then a j else 0‖^2 := by
          apply Finset.sum_le_sum
          intro E hE
          exact Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
            (descendedCoefficient_norm_le D cols hc a (idealGenerator E) j) 2
        _ ≤ _ := le_of_eq_of_le (by
          simp) <| mul_le_mul_of_nonneg_right (hcard D hD) <| by positivity
    _ ≤ B * (B * ∑ j, ‖a j‖^2) :=
      le_of_eq_of_le (by
      rw [Finset.mul_sum]) <| mul_le_mul_of_nonneg_left
      (divisor_mask_energy_small_power ε hε _ cols hc0 N hN a) hB
    _ = _ := by ring

end OAI.SevenEighths.CubicSieve
