module

public import OAI.NumberTheory.DirichletL.Descent.MarkBounds
public import OAI.NumberTheory.DirichletL.CubicSieve.Gauss

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open CanonicalQuadraticSieve

def quotientSupport (D : EisIdeal) (S : EisIdeals) : EisIdeals :=
  S.filter (fun I => D ∣ I) |>.image <| idealQuotient D

@[simp] theorem mem_quotientSupport (D J : EisIdeal) (hD : D ≠ 0)
    (S : EisIdeals) :
    J ∈ quotientSupport D S ↔ D * J ∈ S := by
  constructor
  · intro hJ
    obtain ⟨I, hI, he⟩ := Finset.mem_image.mp hJ
    obtain ⟨hIS, hDI⟩ := Finset.mem_filter.mp hI
    rw [← he, idealQuotient_mul hDI]
    exact hIS
  · intro hJ
    refine Finset.mem_image.mpr ⟨D * J, Finset.mem_filter.mpr ⟨hJ, dvd_mul_right _ _⟩, ?_⟩
    exact mul_left_cancel₀ hD <| idealQuotient_mul <| dvd_mul_right D J

theorem sum_quotientSupport {A : Type*} [AddCommMonoid A]
    (D : EisIdeal) (S : EisIdeals) (f : EisIdeal → A) :
    (∑ I ∈ S with D ∣ I, f I) = ∑ J ∈ quotientSupport D S, f (D * J) := by
  rw [quotientSupport, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro I hI
    rw [idealQuotient_mul (Finset.mem_filter.mp hI).2]
  · intro I hI J hJ he
    exact idealQuotient_injective_on D (Finset.mem_filter.mp hI).2
      (Finset.mem_filter.mp hJ).2 he

section
variable (D : EisIdeal) (hD : D ≠ 0) (S : EisIdeals)
include hD

theorem quotientSupport_nonzero (hS : ∀ I ∈ S, I ≠ 0)
    (J : EisIdeal) (hJ : J ∈ quotientSupport D S) : J ≠ 0 := by
  exact mul_ne_zero_iff.mp (hS (D * J) <| mem_quotientSupport D J hD S |>.mp hJ) |>.2

theorem quotientSupport_quadratic_admissible (hS : ∀ I ∈ S, CanonicalQuadraticSieve.Admissible I)
    (J : EisIdeal) (hJ : J ∈ quotientSupport D S) :
    CanonicalQuadraticSieve.Admissible J :=
  admissible_of_dvd (hS (D * J) <| mem_quotientSupport D J hD S |>.mp hJ)
    <| dvd_mul_left _ _

theorem quotientSupport_cubic_admissible (hS : ∀ I ∈ S, CubicSieve.Admissible I)
    (J : EisIdeal) (hJ : J ∈ quotientSupport D S) :
    CubicSieve.Admissible J :=
  CubicSieve.cubic_admissible_of_dvd
    (hS (D * J) <| mem_quotientSupport D J hD S |>.mp hJ) <| dvd_mul_left _ _

theorem quotientSupport_norm_le (N : ℝ)
    (hS0 : ∀ I ∈ S, I ≠ 0) (hS : ∀ I ∈ S, 𝒩 I ≤ N)
    (J : EisIdeal) (hJ : J ∈ quotientSupport D S) :
    𝒩 J ≤ N := by
  have hDJ := mem_quotientSupport D J hD S |>.mp hJ
  have hn : Ideal.absNorm J ≤ Ideal.absNorm (D * J) := by
    apply Nat.le_of_dvd
    · exact Nat.pos_of_ne_zero fun hz => hS0 _ hDJ <| Ideal.absNorm_eq_zero_iff.mp hz
    · simp
  exact Nat.cast_le.mpr hn |>.trans <| hS _ hDJ

theorem quotientSupport_shell (L : ℝ)
    (hS0 : ∀ I ∈ S, I ≠ 0)
    (hS : ∀ I ∈ S, L ≤ 𝒩 I ∧ 𝒩 I ≤ 2 * L)
    (J : EisIdeal) (hJ : J ∈ quotientSupport D S) :
    max 1 (L / 𝒩 D) ≤ 𝒩 J ∧
      𝒩 J ≤ 2 * max 1 (L / 𝒩 D) := by
  have hDJ := mem_quotientSupport D J hD S |>.mp hJ
  have hnD : 0 < 𝒩 D := by
    exact_mod_cast Nat.pos_of_ne_zero fun hz => hD <| Ideal.absNorm_eq_zero_iff.mp hz
  have hnJ : 1 ≤ 𝒩 J := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      fun hz => quotientSupport_nonzero D hD S hS0 J hJ <| Ideal.absNorm_eq_zero_iff.mp hz
  have hs := hS (D * J) hDJ
  simp only [map_mul, Nat.cast_mul] at hs
  constructor
  · refine max_le hnJ <| div_le_iff₀ hnD |>.mpr ?_
    linarith
  · have hj : 𝒩 J ≤ 2 * (L / 𝒩 D) := by
      have hj := le_div_iff₀ hnD |>.mpr <| show
          𝒩 J * 𝒩 D ≤ 2 * L by
        linarith
      simpa only [mul_div_assoc] using hj
    exact hj.trans <| mul_le_mul_of_nonneg_left (le_max_right _ _) <| by norm_num

end

theorem quotient_hybridCubicCoefficient_energy
    (R r h t : EisIdeal) (hR : R ≠ 0) (S : EisIdeals) (L : ℝ)
    (hS0 : ∀ I ∈ S, I ≠ 0)
    (hS : ∀ I ∈ S, L ≤ 𝒩 I ∧ 𝒩 I ≤ 2 * L)
    (a : EisIdeal → ℂ) (ha : ∀ I ∈ S, ‖a I‖ ≤ 1) :
    (∑ P ∈ quotientSupport R S, ‖hybridCubicCoefficient R r h t a P‖ ^ 2) ≤ 256 := by
  apply hybridCubicCoefficient_energy R r h t (quotientSupport R S)
    (max 1 <| L / 𝒩 R) <| le_max_left _ _
  · apply quotientSupport_shell <;> assumption
  · intro P hP
    exact ha (R * P) <| mem_quotientSupport R P hR S |>.mp hP

open CompletedGauss IdealMobiusDivisorSum

theorem inverseCubicKernel_divisor_overlap_zero (R r P c m : EisIdeal)
    (hP : primaryGenerator P ≠ 0) (hcm : primaryGenerator (c * m) ≠ 0)
    (hRP : R ∣ P) (hrc : r ∣ c) (hRr : ¬ IsCoprime R r) :
    inverseCubicKernel P (c * m) = 0 := by
  apply inverseCubicKernel_eq_zero_of_not_coprime P (c * m) hP hcm
  intro hcop
  exact hRr <| hcop.of_isCoprime_of_dvd_right (dvd_mul_right c m) |>.of_isCoprime_of_dvd_left hRP |>.of_isCoprime_of_dvd_right hrc

theorem double_divisor_row_reindex {A : Type*} [AddCommMonoid A]
    (rows : EisIdeals) (hrows : ∀ k ∈ rows, k ≠ 0)
    (R r : EisIdeal) (hRr : IsCoprime R r) (F : EisIdeal → A) :
    (∑ k ∈ rows, if (R, r) ∈ (idealDivisors k) ×ˢ (idealDivisors k) then F k else 0) =
      ∑ k ∈ quotientSupport (R * r) rows, F (R * r * k) := by
  have hsel (k : EisIdeal) (hk : k ∈ rows) :
      (R, r) ∈ (idealDivisors k) ×ˢ (idealDivisors k) ↔ R * r ∣ k := by
    rw [Finset.mem_product, mem_idealDivisors <| hrows k hk, mem_idealDivisors <| hrows k hk]
    exact ⟨fun h => hRr.mul_dvd h.1 h.2,
      fun h => ⟨dvd_trans (dvd_mul_right R r) h, dvd_trans (dvd_mul_left r R) h⟩⟩
  exact Eq.trans
    (by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [hsel k hk])
    <| Eq.trans (Finset.sum_filter _ _).symm <| sum_quotientSupport (R * r) rows F

variable (rows : EisIdeals)

def hybridDivisorPool : EisIdeals :=
  rows.biUnion idealDivisors

def hybridDivisorPairPool : Finset (EisIdeal × EisIdeal) :=
  rows.biUnion fun k => (idealDivisors k) ×ˢ (idealDivisors k)

theorem hybridDivisorPool_bounds (K : ℝ)
    (hrows : ∀ k ∈ rows, k ≠ 0 ∧ 𝒩 k ≤ K)
    (D : EisIdeal) (hD : D ∈ hybridDivisorPool rows) :
    D ≠ 0 ∧ 𝒩 D ≤ K := by
  obtain ⟨k, hk, hDk⟩ := Finset.mem_biUnion.mp hD
  have hdiv := mem_idealDivisors (hrows k hk).1 |>.mp hDk
  exact ⟨ne_zero_of_dvd_ne_zero (hrows k hk).1 hdiv,
    QuadraticMainBoundary.norm_le_of_dvd (hrows k hk).1 hdiv |>.trans (hrows k hk).2⟩

theorem hybridDivisorPairPool_subset :
    hybridDivisorPairPool rows ⊆ (hybridDivisorPool rows) ×ˢ (hybridDivisorPool rows) := by
  intro D hD
  obtain ⟨k, hk, hDk⟩ := Finset.mem_biUnion.mp hD
  exact Finset.mem_product.mpr
    ⟨Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_product.mp hDk |>.1⟩,
      Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_product.mp hDk |>.2⟩⟩

theorem hybrid_divisor_pair_inverse_norm_sum (K : ℝ)
    (hrows : ∀ k ∈ rows, k ≠ 0 ∧ 𝒩 k ≤ K) :
    (∑ D ∈ hybridDivisorPairPool rows,
      1 / (𝒩 D.1 * 𝒩 D.2)) ≤
      (256 * (columnDyadicLength K + 1 : ℝ)) ^ 2 := by
  have hb := hybridDivisorPool_bounds rows K hrows
  calc
    _ ≤ ∑ D ∈ (hybridDivisorPool rows) ×ˢ (hybridDivisorPool rows),
        1 / (𝒩 D.1 * 𝒩 D.2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg <| hybridDivisorPairPool_subset rows
      intro D hD hn
      positivity
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [Finset.sum_product, pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro R hR
      apply Finset.sum_congr rfl
      intro r hr
      ring) <| pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (finite_inverse_norm_sum (hybridDivisorPool rows) K
      (fun D hD => hb D hD |>.1) fun D hD => hb D hD |>.2) 2

end OAI.SevenEighths.InverseMoment
