module

public import OAI.NumberTheory.DirichletL.Foundation

@[expose] public section

namespace OAI.SevenEighths.InverseInitialFibers

open ActualEisensteinCubic

open CompletedGauss (primaryGenerator)

open IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)

noncomputable section

@[ext] structure InitialTuple (J : ℕ) where
  common : Ideal O
  divisor : Ideal O
  residual : Ideal O
  frequency : O
  assigned : Fin J → SmoothMobiusCorrection.PrimeIdeal

structure Valid {J : ℕ} (x : InitialTuple J) (t f : Ideal O) (k : O) : Prop where
  common_eq : t * x.divisor = x.common
  label_eq : x.divisor * x.residual = f
  divisor_good : primaryGenerator x.divisor ≠ 0
  row_eq : primaryGenerator x.divisor * x.frequency = k
  assigned_dvd : ∀ i, (x.assigned i).val ∣ t * f

section
variable {J : ℕ}

section
variable {x : InitialTuple J} {t f : Ideal O} {k : O} (hx : Valid x t f k)
include t k hx

lemma divisor_dvd : x.divisor ∣ f := ⟨x.residual, hx.label_eq.symm⟩

lemma divisor_ne_zero (hf : f ≠ 0) : x.divisor ≠ 0 := by
  intro hz
  have he := hx.label_eq
  grind

end

theorem valid_key_injective (t f) (k) (hf : f ≠ 0)
    {x y : InitialTuple J} (hx : Valid x t f k) (hy : Valid y t f k)
    (hd : x.divisor = y.divisor) (ha : x.assigned = y.assigned) : x = y := by
  have hc : x.common = y.common := by rw [← hx.common_eq, ← hy.common_eq, hd]
  have hg : primaryGenerator x.divisor ≠ 0 := hx.divisor_good
  exact InitialTuple.ext hc hd (show x.residual = y.residual by
      apply mul_left_cancel₀ (divisor_ne_zero hx hf)
      exact hx.label_eq.trans (by simpa only [hd] using hy.label_eq.symm)) (by
      apply mul_left_cancel₀ hg
      exact hx.row_eq.trans (by simpa only [hd] using hy.row_eq.symm)) ha

end

lemma divisor_card_mul_le (I J : Ideal O) (hI : I ≠ 0) (hJ : J ≠ 0) :
    (idealDivisors (I*J)).card ≤ (idealDivisors I).card * (idealDivisors J).card := by
  rw [show idealDivisors (I*J) = (idealDivisors I ×ˢ idealDivisors J).image (fun p => p.1*p.2) by
      ext D
      rw [mem_idealDivisors (mul_ne_zero hI hJ), Finset.mem_image]
      constructor
      · intro hD
        obtain ⟨A, B, hA, hB, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hD
        exact ⟨(A,B), Finset.mem_product.mpr
          ⟨(mem_idealDivisors hI).mpr hA, (mem_idealDivisors hJ).mpr hB⟩, hab.symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact mul_dvd_mul ((mem_idealDivisors hI).mp (Finset.mem_product.mp hp).1)
          ((mem_idealDivisors hJ).mp (Finset.mem_product.mp hp).2), ← Finset.card_product]
  exact Finset.card_image_le

lemma divisor_card_pos (I : Ideal O) (hI : I ≠ 0) : 1 ≤ (idealDivisors I).card := Finset.one_le_card.mpr ⟨1, (mem_idealDivisors hI).mpr (one_dvd I)⟩
