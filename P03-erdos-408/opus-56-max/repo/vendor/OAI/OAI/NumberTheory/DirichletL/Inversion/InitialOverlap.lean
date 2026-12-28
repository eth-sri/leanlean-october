module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Descent.Overlap

@[expose] public noncomputable section

namespace OAI

open ActualEisensteinCubic CanonicalQuadraticSieve IdealMobiusDivisorSum UniqueFactorizationMonoid

open scoped Classical

namespace SevenEighths.InverseInitialOverlap

abbrev O := ActualEisensteinCubic.O

section
variable (P j : Ideal O)

def residual : Ideal O := idealQuotient j P

def column (n : Ideal O) : Ideal O := idealQuotient j n * residual P j

def reconstruct (c : Ideal O)  := j * idealQuotient (residual P j) c

end

section
variable (S : Finset (Ideal O)) (P j : Ideal O)

def original  :=
  S.filter fun n => Squarefree n ∧ gcd n P = j

def columns  :=
  (original S P j).image (column P j)

end

theorem mem_original {S } {P j n } :
    n ∈ original S P j ↔ n ∈ S ∧ Squarefree n ∧ gcd n P = j := by
  simp only [original, Finset.mem_filter]

section
variable {P j : Ideal O}

theorem residual_mul (hj : j ∣ P) : j * residual P j = P :=
  idealQuotient_mul hj

theorem residual_squarefree (hP : Squarefree P) (hj : j ∣ P) :
    Squarefree (residual P j) :=
  hP.squarefree_of_dvd (idealQuotient_dvd hj)

end

theorem quotient_mul_cancel {D H : Ideal O} (hD : D ≠ 0) :
    idealQuotient D (D * H) = H :=
  mul_left_cancel₀ hD (idealQuotient_mul (dvd_mul_right D H))

section
variable {P j n : Ideal O} (hP : Squarefree P) (hj : j ∣ P)
include hP hj

theorem column_properties
    (hn : Squarefree n) (hg : gcd n P = j) :
    Squarefree (column P j n) ∧ IsCoprime (column P j n) j ∧
      residual P j ∣ column P j n := by
  have hHP : IsCoprime (idealQuotient j n) P := by
    rw [← hg]
    exact squarefree_quotient_gcd_coprime n P hn
  refine ⟨squarefree_mul_iff.mpr ⟨(hHP.mono (dvd_refl _) (idealQuotient_dvd hj)).isRelPrime,
    hn.squarefree_of_dvd (idealQuotient_dvd (hg ▸ GCDMonoid.gcd_dvd_left n P)), residual_squarefree hP hj⟩,
    (hHP.mono (dvd_refl _) hj).mul_left (ideals_coprime_of_relprime _ _ (squarefree_mul_iff.mp
          (by rwa [residual_mul hj])).1).symm, dvd_mul_left _ _⟩

theorem reconstruct_column
    (hg : gcd n P = j) : reconstruct P j (column P j n) = n := by
  unfold reconstruct column
  rw [mul_comm (idealQuotient j n), quotient_mul_cancel ((residual_squarefree hP hj).ne_zero), idealQuotient_mul (hg ▸ GCDMonoid.gcd_dvd_left n P)]

end

section
variable {P j c : Ideal O} (hP : Squarefree P) (hj : j ∣ P)
include hP hj

theorem reconstruct_properties
    (hc : Squarefree c) (hcj : IsCoprime c j) (hPc : residual P j ∣ c) :
    Squarefree (reconstruct P j c) ∧ gcd (reconstruct P j c) P = j := by
  let H := idealQuotient (residual P j) c
  have hHc := idealQuotient_dvd hPc
  have hHj := hcj.mono hHc (dvd_refl _)
  exact ⟨squarefree_mul_iff.mpr ⟨hHj.symm.isRelPrime,
    hP.squarefree_of_dvd hj, hc.squarefree_of_dvd hHc⟩,
    gcd_mul_of_coprime_divisor j H P hj (by
        rw [← residual_mul hj]
        exact hHj.mul_right ((ideals_coprime_of_relprime _ _ (squarefree_mul_iff.mp
              (by rwa [idealQuotient_mul hPc])).1).symm))⟩

theorem column_reconstruct
    (hPc : residual P j ∣ c) : column P j (reconstruct P j c) = c := by
  unfold column reconstruct
  rw [quotient_mul_cancel (ne_zero_of_dvd_ne_zero hP.ne_zero hj), mul_comm, idealQuotient_mul hPc]

end

theorem mem_columns {S } {P j c }
    (hP : Squarefree P) (hj : j ∣ P) :
    c ∈ columns S P j ↔ Squarefree c ∧ IsCoprime c j ∧
      residual P j ∣ c ∧ reconstruct P j c ∈ S := by
  constructor
  · intro hc
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hc
    grind [mem_original, column_properties, reconstruct_column]
  · rintro ⟨hc, hcj, hPc, hnS⟩
    obtain ⟨hn, hg⟩ := reconstruct_properties hP hj hc hcj hPc
    exact Finset.mem_image.mpr ⟨reconstruct P j c,
      mem_original.mpr ⟨hnS, hn, hg⟩, column_reconstruct hP hj hPc⟩

section
variable {P j c : Ideal O}

theorem norm_reconstruct (hPc : residual P j ∣ c) :
    Ideal.absNorm (reconstruct P j c) * Ideal.absNorm (residual P j) =
      Ideal.absNorm j * Ideal.absNorm c := by
  simpa  using congrArg Ideal.absNorm (show reconstruct P j c * residual P j = j * c by
      unfold reconstruct
      rw [mul_assoc, mul_comm (idealQuotient _ _), idealQuotient_mul hPc])

theorem cutoff_argument (hP : Squarefree P) (hj : j ∣ P)
    (hPc : residual P j ∣ c) (X : ℝ) :
    Ideal.absNorm (reconstruct P j c) / X =
      Ideal.absNorm j * Ideal.absNorm c /
        (Ideal.absNorm (residual P j) * X) := by
  have hn : Ideal.absNorm (reconstruct P j c) =
      (Ideal.absNorm j : ℝ) * Ideal.absNorm c / Ideal.absNorm (residual P j) := by
    apply (eq_div_iff (by
        exact_mod_cast fun h => (residual_squarefree hP hj).ne_zero
          (Ideal.absNorm_eq_zero_iff.mp h))).mpr
    exact_mod_cast norm_reconstruct hPc
  grind

end

theorem sum_reconstruct (S) {P j }
    (hP : Squarefree P) (hj : j ∣ P) (F : Ideal O → ℂ) :
    ∑ n ∈ original S P j, F n =
      ∑ c ∈ columns S P j, F (reconstruct P j c) := by
  rw [columns, Finset.sum_image (by
      intro n hn m hm he
      grind [reconstruct_column, mem_original])]
  apply Finset.sum_congr rfl
  grind [reconstruct_column, mem_original]

theorem coefficient_identity (ψ : Ideal O →* ℂ) {P j n : Ideal O}
    (hP : Squarefree P) (hj : j ∣ P) (hn : Squarefree n) (hg : gcd n P = j) :
    (moebius n : ℂ) * ψ n * ψ P =
      (moebius j : ℂ) * (moebius (residual P j) : ℂ) * ψ j ^ 2 *
        ((moebius (column P j n) : ℂ) * ψ (column P j n)) := by
  have hH : IsCoprime (idealQuotient j n) P := by
    rw [← hg]
    exact squarefree_quotient_gcd_coprime n P hn
  have h := InverseMoment.moebius_character_overlap ψ
    (hH.mono (dvd_refl _) hj).symm.isRelPrime
    (hH.mono (dvd_refl _) (idealQuotient_dvd hj)).isRelPrime
    (residual_squarefree hP hj)
  rw [idealQuotient_mul (hg ▸ GCDMonoid.gcd_dvd_left n P), idealQuotient_mul hj] at h
  rw [h]
  unfold column residual
  ring

section
variable (S : Finset (Ideal O)) {P : Ideal O}

theorem polynomial_fixed_overlap {j : Ideal O}
    (hP : Squarefree P) (hj : j ∣ P) (ψ : Ideal O →* ℂ)
    (a : Ideal O → ℂ) (W : ℝ → ℂ) (X) :
    ∑ n ∈ original S P j,
      (moebius n : ℂ) * ψ n * ψ P * a n * W ((Ideal.absNorm n : ℝ) / X) =
    (moebius j : ℂ) * (moebius (residual P j) : ℂ) * ψ j ^ 2 *
      ∑ c ∈ columns S P j, (moebius c : ℂ) * ψ c * a (reconstruct P j c) *
        W ((Ideal.absNorm j : ℝ) * Ideal.absNorm c /
          ((Ideal.absNorm (residual P j) : ℝ) * X)) := by
  rw [sum_reconstruct S hP hj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨hcs, hcj, hPc, _⟩ := (mem_columns hP hj).mp hc
  obtain ⟨hn, hg⟩ := reconstruct_properties hP hj hcs hcj hPc
  rw [coefficient_identity ψ hP hj hn hg, column_reconstruct hP hj hPc,
    cutoff_argument hP hj hPc]
  ring

theorem sum_original_partition
    (hP : Squarefree P) (F : Ideal O → ℂ) :
    ∑ n ∈ S.filter Squarefree, F n =
      ∑ j ∈ idealDivisors P, ∑ n ∈ original S P j, F n := by
  have hmap : ∀ n ∈ S.filter Squarefree, gcd n P ∈ idealDivisors P := by
    intro n _
    exact (mem_idealDivisors hP.ne_zero).mpr (GCDMonoid.gcd_dvd_right _ _)
  simpa only [original, Finset.filter_filter] using (Finset.sum_fiberwise_of_maps_to hmap F).symm

end

theorem scaled_cutoff_argument {P j c } (hP : Squarefree P) (hj : j ∣ P)
    (hPc : residual P j ∣ c) {Z : ℝ} (hZ : 0 < Z) (r z G : ℝ) :
    Ideal.absNorm (reconstruct P j c) / Z ^ r =
      Ideal.absNorm j / Z ^ G *
        (Ideal.absNorm c / Z ^ (r + z - 2 * G)) /
        (Ideal.absNorm (residual P j) / Z ^ (z - G)) := by
  have hscale : Z ^ G * Z ^ (r + z - 2 * G) = Z ^ r * Z ^ (z - G) := by
    rw [← Real.rpow_add hZ, ← Real.rpow_add hZ]
    congr 1
    ring
  rw [cutoff_argument hP hj hPc, div_mul_div_comm, div_div_eq_mul_div]
  field_simp [by
      exact_mod_cast fun h => (residual_squarefree hP hj).ne_zero
        (Ideal.absNorm_eq_zero_iff.mp h), (Real.rpow_pos_of_pos hZ r).ne',
    (Real.rpow_pos_of_pos hZ G).ne',
    (Real.rpow_pos_of_pos hZ (r + z - 2 * G)).ne',
    (Real.rpow_pos_of_pos hZ (z - G)).ne']
  grind

variable (S : Finset (Ideal O))

theorem normalized_polynomial_fixed_overlap {P j : Ideal O}
    (hP : Squarefree P) (hj : j ∣ P) (ψ : Ideal O →* ℂ)
    (a : Ideal O → ℂ) (W : ℝ → ℂ) {Z } (hZ : 0 < Z) (r z G : ℝ) :
    (Z ^ (-(r + z) / 2) : ℝ) *
      ∑ n ∈ original S P j,
        (moebius n : ℂ) * ψ n * ψ P * a n * W ((Ideal.absNorm n : ℝ) / Z ^ r) =
    (moebius j : ℂ) * (moebius (residual P j) : ℂ) *
      (Z ^ (-G) : ℝ) * ψ j ^ 2 * (Z ^ (-(r + z - 2 * G) / 2) : ℝ) *
      ∑ c ∈ columns S P j, (moebius c : ℂ) * ψ c * a (reconstruct P j c) *
        W ((Ideal.absNorm j : ℝ) / Z ^ G *
          ((Ideal.absNorm c : ℝ) / Z ^ (r + z - 2 * G)) /
          ((Ideal.absNorm (residual P j) : ℝ) / Z ^ (z - G))) := by
  rw [polynomial_fixed_overlap S hP hj ψ a W, show Z ^ (-(r + z) / 2) = Z ^ (-G) * Z ^ (-(r + z - 2 * G) / 2) by
      rw [← Real.rpow_add hZ]
      congr 1
      ring,
    Complex.ofReal_mul]
  have hs : ∑ c ∈ columns S P j, moebius c * ψ c * a (reconstruct P j c) *
        W (Ideal.absNorm j * Ideal.absNorm c /
          (Ideal.absNorm (residual P j) * Z ^ r)) =
      ∑ c ∈ columns S P j, moebius c * ψ c * a (reconstruct P j c) *
        W (Ideal.absNorm j / Z ^ G *
          (Ideal.absNorm c / Z ^ (r + z - 2 * G)) /
          (Ideal.absNorm (residual P j) / Z ^ (z - G))) := by
    apply Finset.sum_congr rfl
    intro c hc
    have hPc := ((mem_columns hP hj).mp hc).2.2.1
    rw [← cutoff_argument hP hj hPc, scaled_cutoff_argument hP hj hPc hZ]
  grind

theorem sum_moebius_filter (F : Ideal O → ℂ) :
    ∑ n ∈ S, (moebius n : ℂ) * F n =
      ∑ n ∈ S.filter Squarefree, (moebius n : ℂ) * F n := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro n hn hnf
  simp only [moebius_of_not_squarefree (show ¬ Squarefree n by grind), Int.cast_zero, zero_mul]
