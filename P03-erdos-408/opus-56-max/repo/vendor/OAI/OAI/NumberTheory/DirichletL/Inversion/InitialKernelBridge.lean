module

public import OAI.NumberTheory.DirichletL.Inversion.InitialPoissonBridge
public import OAI.NumberTheory.DirichletL.Inversion.InitialProfile
public import OAI.NumberTheory.DirichletL.Inversion.InitialArithmetic

@[expose] public noncomputable section

namespace OAI

open ActualEisensteinCubic ConcretePrimeRowBridge ConcreteTraceCRT EisensteinSchwartzPoisson UniqueFactorizationMonoid SevenEighths.InverseInitialPoissonBridge SevenEighths.InverseInitialOverlap SevenEighths.InverseInitialProfile

open scoped SchwartzMap

namespace SevenEighths.InverseInitialKernelBridge

local notation "N" => fun I : Ideal Eis => (Ideal.absNorm I : ℝ)

variable {ι : Type*} [DecidableEq ι] (P : ι → Ideal Eis) [∀ i, (P i).IsMaximal]

private theorem physicalKernel_vector (W₁ W₂) (Φ)
    (Z D m q₀ q₁ q₂ q₃ q₄ q₅) :
    physicalKernel W₁ W₂ Φ Z D m ![q₀,q₁,q₂,q₃,q₄,q₅] =
      (Z^(-D)*Z^m/(q₁*q₂*Real.sqrt (q₄*q₅)) : ℝ) *
        W₁ (q₀*q₂*q₄/Z^D)*W₂ (q₀*q₂*q₅/Z^D)*
          paperRadialFourier Φ (Z^m*q₃/(q₁*q₂^2*q₄*q₅)) := rfl

section
variable (P j : Ideal Eis)

def bareOverlapCoefficient (η : Ideal Eis →* ℂ)
    (a : Ideal Eis → ℂ) (c)  :=
  moebius c *η c*a (reconstruct P j c)

def residualOverlapWindow (W : ℝ → ℂ) (Z z G x : ℝ)  :=
  W (N j/Z^G *x /(N (residual P j) /Z^(z-G)))

theorem overlapCoefficient_residual (c) (η)
    (a) (W) (Z r z G) :
    overlapResidualCoefficient P j η a W Z r z G c =
      bareOverlapCoefficient P j η a c *
        residualOverlapWindow P j W Z z G (N c/Z^(r+z-2*G)) := rfl

end

section
variable (C d s n₁ n₂ : Ideal Eis) (h : Eis)

def physicalCoordinates : Fin 6 → ℝ :=
  ![N C,N d,N s,‖eisEmbedding h‖^2,N n₁,N n₂]

theorem physicalCoordinates_pos
    (hC : C ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0) (h₁ : n₁ ≠ 0) (h₂ : n₂ ≠ 0) (hh : h ≠ 0) :
    ∀ i, 0 < physicalCoordinates C d s n₁ n₂ h i := by
  have hp (I : Ideal Eis) (hI : I ≠ 0) : 0 < N I := by
    change 0 < (Ideal.absNorm I : ℝ)
    exact_mod_cast Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  intro i
  fin_cases i
  · exact hp C hC
  · exact hp d hd
  · exact hp s hs
  · exact sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hh))
  · exact hp n₁ h₁
  · exact hp n₂ h₂

theorem physicalKernel_common_factor
    (W₁ W₂) (Φ) (Z D m) :
    physicalKernel W₁ W₂ Φ Z D m (physicalCoordinates C d 1 (s*n₁) (s*n₂) h) =
      physicalKernel W₁ W₂ Φ Z D m (physicalCoordinates C d s n₁ n₂ h) := by
  have hroot : Real.sqrt (N s*N n₁ *(N s*N n₂)) = N s*Real.sqrt (N n₁*N n₂) := by
    rw [show N s*N n₁ *(N s*N n₂) = N s ^2*(N n₁*N n₂) from by ring_nf,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  unfold physicalCoordinates
  rw [physicalKernel_vector,physicalKernel_vector]
  simp only [map_one,Nat.cast_one,map_mul,Nat.cast_mul,mul_one,one_pow]
  grind

end

omit [DecidableEq ι] [∀ i, (P i).IsMaximal] in
theorem pairDivisor_span (E) :
    Ideal.span {primeSubsetGenerator P E} = ∏ i ∈ E,P i :=
  span_idealGenerator _
