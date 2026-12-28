module

public import OAI.NumberTheory.DirichletL.Descent.Hybrid
public import OAI.NumberTheory.DirichletL.CubicSieve.Gcd

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CanonicalQuadraticSieve

open scoped Classical

noncomputable section

def quotientSupport (D : Ideal Eis) (S : Finset (Ideal Eis)) : Finset (Ideal Eis) :=
  (S.filter (fun I => D ∣ I)).image (idealQuotient D)

@[simp] theorem mem_quotientSupport (D J : Ideal Eis) (hD : D ≠ 0)
    (S : Finset (Ideal Eis)) :
    J ∈ quotientSupport D S ↔ D * J ∈ S := by
  constructor
  · intro hJ
    obtain ⟨I, hI, he⟩ := Finset.mem_image.mp hJ
    obtain ⟨hIS, hDI⟩ := Finset.mem_filter.mp hI
    rwa [← he, idealQuotient_mul hDI]
  · intro hJ
    refine Finset.mem_image.mpr ⟨D * J, Finset.mem_filter.mpr ⟨hJ, dvd_mul_right _ _⟩, ?_⟩
    exact mul_left_cancel₀ hD (idealQuotient_mul (dvd_mul_right D J))

theorem sum_quotientSupport {A } [AddCommMonoid A]
    (D) (S) (f : Ideal Eis → A) :
    ∑ I ∈ S with D ∣ I, f I = ∑ J ∈ quotientSupport D S, f (D * J) := by
  rw [quotientSupport, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro I hI
    rw [idealQuotient_mul (Finset.mem_filter.mp hI).2]
  · intro I hI J hJ he
    exact idealQuotient_injective_on D (Finset.mem_filter.mp hI).2
      (Finset.mem_filter.mp hJ).2 he

variable (D : Ideal Eis) (hD : D ≠ 0) (S : Finset (Ideal Eis))
include hD

theorem quotientSupport_cubic_admissible (hS : ∀ I ∈ S, CubicSieve.Admissible I)
    (J) (hJ : J ∈ quotientSupport D S) :
    CubicSieve.Admissible J :=
  CubicSieve.cubic_admissible_of_dvd
    (hS (D * J) ((mem_quotientSupport D J hD S).mp hJ)) (dvd_mul_left _ _)

theorem quotientSupport_norm_le (N : ℝ)
    (hS0 : ∀ I ∈ S, I ≠ 0) (hS : ∀ I ∈ S, (Ideal.absNorm I : ℝ) ≤ N)
    (J) (hJ : J ∈ quotientSupport D S) :
    (Ideal.absNorm J : ℝ) ≤ N := by
  have hDJ := (mem_quotientSupport D J hD S).mp hJ
  exact (Nat.cast_le.mpr (by
      apply Nat.le_of_dvd
      · exact Nat.pos_of_ne_zero (fun hz => hS0 _ hDJ (Ideal.absNorm_eq_zero_iff.mp hz))
      simp)).trans (hS _ hDJ)
