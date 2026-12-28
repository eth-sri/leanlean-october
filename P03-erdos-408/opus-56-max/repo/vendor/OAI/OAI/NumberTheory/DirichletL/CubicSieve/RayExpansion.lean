module

public import OAI.NumberTheory.DirichletL.CubicSieve.LocalBrackets

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

namespace FirstPassCubeLabels

section

open MixedCrossSeparation (quadraticCrossPhase)

open FirstCauchyArithmetic (supportMobius supportRay firstPassColumnMinus firstPassColumnPlus)

open RayFourExpansion (RayCharacter crossCoeff)

variable {ι : Type*}

def fixedRayExpansion (p : ι → O) (F S)  :=
  ∑ χ : RayCharacter, ∑ η : RayCharacter,
    crossCoeff χ η * supportRay p χ S * supportRay p η F

theorem fixedRayExpansion_eq_cross [DecidableEq ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, lambda ∉ Ideal.span {p i})
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (F S : Finset ι) (hd : Disjoint S F) :
    fixedRayExpansion p F S = quadraticCrossPhase p hg S F :=
  (RayFourExpansion.quadraticCrossPhase_character_expansion p hp hcop hg hc S F hd).symm

variable [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i, lambda ∉ Ideal.span {p i})

section
variable (B : Finset ι) (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (C : Finset ι → ℂ) (d : O) (S : Finset ι)

def cubeMinusCoefficient  :=
  star (fixedRayExpansion p (cubeOddSupport B v ε₁ ε₂) S) *
    firstPassColumnMinus p hp hcop hg C (d * crtLabel p B v ε₁ ε₂ true) S

def cubePlusCoefficient  :=
  fixedRayExpansion p (cubeOddSupport B v ε₁ ε₂) S *
    firstPassColumnPlus p hp hcop hg C (d * crtLabel p B v ε₁ ε₂ false) S

end

theorem threeGaussRowFactor_eq_ray_columns
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
    (N P B) (hNP : Disjoint N P) (hNB : Disjoint N B) (hPB : Disjoint P B)
    (v) (ε₁ ε₂) (C₁ C₂) (d h) :
    threeGaussRowFactor p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ d h =
      cubeBaseFactor p hp hg B v ε₁ ε₂ d h * quadraticCrossPhase p hg N P *
        star (supportMobius (fun i => Ideal.span {p i}) N *
          cubeMinusCoefficient p hp hcop hg B v ε₁ ε₂ C₁ d N *
          star (finiteSquarefreeRow (fun i => Ideal.span {p i}) hg N h)) *
        (supportMobius (fun i => Ideal.span {p i}) P *
          cubePlusCoefficient p hp hcop hg B v ε₁ ε₂ C₂ d P *
          star (finiteSquarefreeRow (fun i => Ideal.span {p i}) hg P h)) := by
  rw [threeGaussRowFactor_eq_transformedPair p hp hcop hg hc hpr N P B hNP hNB hPB]
  unfold cubeTransformedPair cubeMinusCoefficient cubePlusCoefficient
  rw [fixedRayExpansion_eq_cross p hp hcop hg hc (cubeOddSupport B v ε₁ ε₂) N
      (hNB.mono_right (Finset.filter_subset _ _)),
    fixedRayExpansion_eq_cross p hp hcop hg hc (cubeOddSupport B v ε₁ ε₂) P
      (hPB.mono_right (Finset.filter_subset _ _))]
  simp only [star_mul, star_star]
  ring

end

section

open FourierBridge (logPhase)

variable {ι : Type*} (C : Finset ι → ℂ) (V : ℝ → ℂ) (y : Finset ι → ℝ) (t : ℝ) (S : Finset ι)

def logTwistMinus  :=
  C S * star (V (y S) * logPhase t (- y S))

def logTwistPlus  :=
  C S * (V (y S) * logPhase t (- y S))

end

open ConcreteTraceCRT (eisEmbedding eisEmbedding_ne_zero)

variable {ι : Type*}

section
variable (p : ι → O)

def primeProductNorm (S)  :=
  ‖eisEmbedding (∏ i ∈ S, p i)‖ ^ 2

theorem primeProductNorm_pos (hp : ∀ i, p i ≠ 0) (S) :
    0 < primeProductNorm p S :=
  pow_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)))) 2

end

theorem primeProductNorm_union [DecidableEq ι]
    (p) (S T : Finset ι) (hd : Disjoint S T) :
    primeProductNorm p (S ∪ T) = primeProductNorm p S * primeProductNorm p T := by
  simp only [primeProductNorm, Finset.prod_union hd, map_mul, norm_mul, mul_pow]

def columnLog (p) (X) (S : Finset ι)  :=
  Real.log (primeProductNorm p S / X)

end FirstPassCubeLabels

namespace QuadraticDivisorSplit

abbrev O := ActualEisensteinCubic.O

theorem exists_unique_split (B C D) (hBC : IsCoprime B C)
    (hD : D ∣ B * C) :
    ∃! x : Ideal O × Ideal O, x.1 ∣ B ∧ x.2 ∣ C ∧ x.1 * x.2 = D := by
  obtain ⟨D₁, D₂, h₁, h₂, hprod⟩ := exists_dvd_and_dvd_of_dvd_mul hD
  refine ⟨(D₁, D₂), ⟨h₁, h₂, hprod.symm⟩, ?_⟩
  intro y hy
  apply Prod.ext
  · apply associated_iff_eq.mp
    apply associated_of_dvd_dvd
    · apply (hBC.mono hy.1 h₂).dvd_of_dvd_mul_right
      rw [← hprod, ← hy.2.2]
      simp
    · apply (hBC.mono h₁ hy.2.1).dvd_of_dvd_mul_right
      rw [hy.2.2, hprod]
      simp
  · apply associated_iff_eq.mp
    apply associated_of_dvd_dvd
    · apply (hBC.symm.mono hy.2.1 h₁).dvd_of_dvd_mul_left
      rw [← hprod, ← hy.2.2]
      simp
    · apply (hBC.symm.mono h₂ hy.1).dvd_of_dvd_mul_left
      rw [hy.2.2, hprod]
      simp

theorem split_product_injective (B C) (hBC : IsCoprime B C) :
    Function.Injective (fun x : {x : Ideal O × Ideal O // x.1 ∣ B ∧ x.2 ∣ C} =>
      x.val.1 * x.val.2) := by
  intro x y hxy
  obtain ⟨z, hz, huniq⟩ := exists_unique_split B C _ hBC (mul_dvd_mul x.property.1 x.property.2)
  grind

open IdealMobiusDivisorSum

theorem sum_divisors_coprime_product (B C : Ideal O) (hB : B ≠ 0) (hC : C ≠ 0)
    (hBC : IsCoprime B C) (f : Ideal O → ℂ) :
    ∑ D ∈ idealDivisors (B * C), f D =
      ∑ D₁ ∈ idealDivisors B, ∑ D₂ ∈ idealDivisors C, f (D₁ * D₂) := by
  rw [show idealDivisors (B * C) = (idealDivisors B ×ˢ idealDivisors C).image (fun x => x.1 * x.2) by
      ext D
      rw [mem_idealDivisors (mul_ne_zero hB hC), Finset.mem_image]
      constructor
      · intro hD
        obtain ⟨x, hx, _⟩ := exists_unique_split B C D hBC hD
        exact ⟨x, Finset.mem_product.mpr
          ⟨(mem_idealDivisors hB).mpr hx.1, (mem_idealDivisors hC).mpr hx.2.1⟩, hx.2.2⟩
      · rintro ⟨x, hx, rfl⟩
        exact mul_dvd_mul ((mem_idealDivisors hB).mp (Finset.mem_product.mp hx).1)
          ((mem_idealDivisors hC).mp (Finset.mem_product.mp hx).2), Finset.sum_image]
  · exact Finset.sum_product _ _ _
  · intro x hx y hy hxy
    have he : (⟨x, ⟨(mem_idealDivisors hB).mp (Finset.mem_product.mp hx).1,
          (mem_idealDivisors hC).mp (Finset.mem_product.mp hx).2⟩⟩ : {z : Ideal O × Ideal O // z.1 ∣ B ∧ z.2 ∣ C}) = ⟨y, ⟨(mem_idealDivisors hB).mp (Finset.mem_product.mp hy).1,
          (mem_idealDivisors hC).mp (Finset.mem_product.mp hy).2⟩⟩ :=
      split_product_injective B C hBC hxy
    grind
