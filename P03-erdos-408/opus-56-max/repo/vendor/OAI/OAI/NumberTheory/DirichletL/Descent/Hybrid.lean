module

public import OAI.NumberTheory.DirichletL.Descent.IdealMasks
public import OAI.NumberTheory.DirichletL.Descent.Fibers
public import OAI.NumberTheory.DirichletL.CubicSieve.Ideal

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open scoped Classical

section
variable (P n : Ideal Eis)

def inverseCubicKernel  :=
  star (ConcreteTraceCRT.eisEmbedding
    (CubicJacobiGlobal.idealSymbol P (CompletedGauss.primaryGenerator n)))

theorem inverseCubicKernel_eq_inverse_square :
    inverseCubicKernel P n =
      (CanonicalRowCompletion.idealRowHom (CompletedGauss.primaryGenerator n) P)⁻¹ ^ 2 := by
  rw [inv_pow, CanonicalRowCompletion.idealRowHom_square,
    inverse_eq_square_of_fourth_eq (CubicSieve.idealSymbol_fourth P _)]
  exact (CubicSieve.idealKernel_square_eq_star P n).symm

theorem inverseCubicKernel_norm_le_one :
    ‖inverseCubicKernel P n‖ ≤ 1 := by
  simpa only [inverseCubicKernel, norm_star, CubicSieve.idealKernel] using
    CubicSieve.idealKernel_norm_le_one P n

end

def hybridCubicCoefficient (R r h t) (a : Ideal Eis → ℂ)
    (P)  :=
  a (R * P) * inverseCubicKernel P r * (if IsCoprime P (h * t) then 1 else 0) /
    Real.sqrt (Ideal.absNorm P)

theorem dyadic_normalized_coefficient_energy
    (S) (L : ℝ) (hL : 1 ≤ L)
    (hS : ∀ P ∈ S, L ≤ Ideal.absNorm P ∧ Ideal.absNorm P ≤ 2 * L)
    (a : Ideal Eis → ℂ) (ha : ∀ P ∈ S, ‖a P‖ ≤ 1) :
    ∑ P ∈ S, ‖a P / (Real.sqrt (Ideal.absNorm P))‖ ^ 2 ≤ 256 := by
  have hL0 : 0 < L := by linarith
  have hP0 (P : Ideal Eis) (hP : P ∈ S) : 0 < (Ideal.absNorm P : ℝ) :=
    by grind
  have hterm (P : Ideal Eis) (hP : P ∈ S) :
      ‖a P / (Real.sqrt (Ideal.absNorm P))‖ ^ 2 ≤ 1 / L := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ 1 / (Ideal.absNorm P : ℝ) :=
        div_le_div_of_nonneg_right
          (by simpa using pow_le_pow_left₀ (norm_nonneg _) (ha P hP) 2) (hP0 P hP).le
      _ ≤ _ := one_div_le_one_div_of_le hL0 (hS P hP).1
  calc
    _ ≤ _ := Finset.sum_le_sum hterm
    _ = S.card / L := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by
        apply DescentFiberCost.finite_ideal_count_real S (2 * L) (by linarith)
        · intro P hP hz
          have hn := hP0 P hP
          simp [hz] at hn
        grind) hL0.le
    _ = 256 := by field_simp; ring

theorem hybridCubicCoefficient_energy
    (R r h t) (S) (L : ℝ) (hL : 1 ≤ L)
    (hS : ∀ P ∈ S, L ≤ Ideal.absNorm P ∧ Ideal.absNorm P ≤ 2 * L)
    (a) (ha : ∀ P ∈ S, ‖a (R * P)‖ ≤ 1) :
    ∑ P ∈ S, ‖hybridCubicCoefficient R r h t a P‖ ^ 2 ≤ 256 := by
  apply dyadic_normalized_coefficient_energy S L hL hS
  intro P hP
  by_cases hc : IsCoprime P (h * t)
  · simp only [hc, ite_eq_left, mul_one, norm_mul]
    exact (mul_le_mul (ha P hP) (inverseCubicKernel_norm_le_one P r)
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · simp [hc]

theorem inverseCubicKernel_mul_left (R P n) :
    inverseCubicKernel (R * P) n = inverseCubicKernel R n * inverseCubicKernel P n := by
  simp only [inverseCubicKernel, CubicJacobiGlobal.idealSymbol_mul, map_mul, star_mul]
  ring

theorem inverseCubicKernel_mul_right (P n m : Ideal Eis)
    (hP : CompletedGauss.primaryGenerator P ≠ 0) :
    inverseCubicKernel P (n * m) = inverseCubicKernel P n * inverseCubicKernel P m := by
  change star (CubicSieve.idealNumeratorHom P hP (n * m)) =
    star (CubicSieve.idealNumeratorHom P hP n) * star (CubicSieve.idealNumeratorHom P hP m)
  simp

theorem inverseCubicKernel_eq_zero_of_not_coprime (P n : Ideal Eis)
    (hP : CompletedGauss.primaryGenerator P ≠ 0)
    (hn : CompletedGauss.primaryGenerator n ≠ 0) (hcop : ¬ IsCoprime P n) :
    inverseCubicKernel P n = 0 := by
  have hc := CubicSieve.idealSymbol_cube_mask P (CompletedGauss.primaryGenerator n) hP
  rw [(CompletedGauss.primaryGenerator_spec n hn).1, ite_eq_right hcop] at hc
  simp only [inverseCubicKernel, (pow_eq_zero_iff (by decide)).mp hc, star_zero]

theorem hybrid_original_kernel_decomposition
    (k P n b c m h t : Ideal Eis)
    (hk : CanonicalQuadraticSieve.Admissible k)
    (hP : CompletedGauss.primaryGenerator P ≠ 0)
    (hngen : CompletedGauss.primaryGenerator n ≠ 0)
    (hn : n = c * m) (hb : b = c * h * t ^ 2)
    (hct : CompletedGauss.primaryGenerator (c * t) ≠ 0) :
    CanonicalQuadraticSieve.quadraticRow k (CompletedGauss.primaryGenerator (n * b)) *
      inverseCubicKernel P n * (if IsCoprime P b then 1 else 0) *
      (if IsCoprime k P then 1 else 0) =
    (if IsCoprime k t then 1 else 0) * (if IsCoprime k (P * c) then 1 else 0) *
      CanonicalQuadraticSieve.quadraticRow k (CompletedGauss.primaryGenerator (m * h)) *
      inverseCubicKernel P n * if IsCoprime P (h * t) then 1 else 0 := by
  calc
    _ = (if IsCoprime k P then 1 else 0) * (if IsCoprime k (c * t) then 1 else 0) *
        CanonicalQuadraticSieve.quadraticRow k (CompletedGauss.primaryGenerator (m * h)) *
        (inverseCubicKernel P n * if IsCoprime P b then 1 else 0) := by
      rw [show CanonicalQuadraticSieve.quadraticRow k (CompletedGauss.primaryGenerator (n * b)) = (if IsCoprime k (c * t) then 1 else 0) * CanonicalQuadraticSieve.quadraticRow k (CompletedGauss.primaryGenerator (m * h)) by
          rw [show n * b = (c * t) ^ 2 * (m * h) by
              rw [hn, hb]
              ring, CanonicalQuadraticSieve.canonical_quadraticRow_primary_squarefree k hk,
            show CanonicalQuadraticSieve.idealZeroMask k (CompletedGauss.primaryGenerator (c * t)) = if IsCoprime (c * t) k then 1 else 0 by
                rw [CanonicalQuadraticSieve.idealZeroMask_span_eq k _ _ (show Ideal.span {CompletedGauss.primaryGenerator (c * t)} = Ideal.span {ConcretePrimeRowBridge.idealGenerator (c * t)} by
                    rw [(CompletedGauss.primaryGenerator_spec (c * t) hct).1,
                      ConcretePrimeRowBridge.span_idealGenerator]),
                  CanonicalQuadraticSieve.idealZeroMask_generator_eq_indicator k (c * t) hk.1], isCoprime_comm]]
      ring
    _ = _ := by rw [show (if IsCoprime k P then (1 : ℂ) else 0) * (if IsCoprime k (c * t) then 1 else 0) = (if IsCoprime k t then 1 else 0) * if IsCoprime k (P * c) then 1 else 0 by
        simp only [IsCoprime.mul_right_iff]
        grind, show inverseCubicKernel P n * (if IsCoprime P b then 1 else 0) = inverseCubicKernel P n * if IsCoprime P (h * t) then 1 else 0 by
            by_cases hc : IsCoprime P c
            · have he : IsCoprime P b ↔ IsCoprime P (h * t) := by
                rw [hb]
                simp only [IsCoprime.mul_right_iff, IsCoprime.pow_right_iff (by decide : 0 < 2),
                  hc, true_and]
              grind
            · rw [inverseCubicKernel_eq_zero_of_not_coprime P n hP hngen (by
                  rw [hn, IsCoprime.mul_right_iff]
                  grind)]
              simp]; ring

def hybridColumnCoefficient (R r : Ideal Eis)
    (beta : Ideal Eis → Ideal Eis → Ideal Eis → ℂ) (c m h)  :=
  beta (r * c) m h *
    CanonicalQuadraticSieve.quadraticRow (R * r) (CompletedGauss.primaryGenerator (m * h)) *
    inverseCubicKernel R (r * c * m)

theorem normalized_ideal_product_weight (R P : Ideal Eis) (z) :
    z / (Real.sqrt (Ideal.absNorm (R * P) : ℝ) : ℂ) =
      (Real.sqrt (Ideal.absNorm R : ℝ) : ℂ)⁻¹ *
        (z / (Real.sqrt (Ideal.absNorm P : ℝ) : ℂ)) := by
  rw [map_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  ring

def hybridInner (nset bset)
    (beta : Ideal Eis → Ideal Eis → ℂ) (k P : Ideal Eis)  :=
  ∑ n ∈ nset, ∑ b ∈ bset,
    beta n b * CanonicalQuadraticSieve.quadraticRow k
      (CompletedGauss.primaryGenerator (n * b)) * inverseCubicKernel P n *
        if IsCoprime P b then 1 else 0

def hybridRow (Pset nset bset)
    (a : Ideal Eis → ℂ) (beta) (k)  :=
  ∑ P ∈ Pset, a P / Real.sqrt (Ideal.absNorm P) *
    (if IsCoprime k P then 1 else 0) * hybridInner nset bset beta k P
