module

public import OAI.NumberTheory.DirichletL.Reflection.Extraction

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment

open scoped Classical

noncomputable section

def extractedRowFactor (D1 D2 K : Ideal Eis)  := quadraticRow K (primaryGenerator (D1*D2))

def extractedSlotFactor (D1 D2 P)  :=
  inverseCubicKernel P D1 * if IsCoprime P D2 then 1 else 0

lemma extractedRowFactor_norm_le_one (D1 D2 K) : ‖extractedRowFactor D1 D2 K‖ ≤ 1 :=
  quadraticRow_norm_le_one K _

lemma coprime_product_mask (P D b : Ideal Eis) :
    (if IsCoprime P (D*b) then (1:ℂ) else 0) =
      (if IsCoprime P D then 1 else 0)* if IsCoprime P b then 1 else 0 := by
  by_cases hD : IsCoprime P D <;> by_cases hb : IsCoprime P b
  · simp [hD,hb,hD.mul_right hb]
  · have hn : ¬IsCoprime P (D*b) := fun h => hb (h.of_isCoprime_of_dvd_right (dvd_mul_left _ _))
    grind
  · have hn : ¬IsCoprime P (D*b) := fun h => hD (h.of_isCoprime_of_dvd_right (dvd_mul_right _ _))
    grind
  · have hn : ¬IsCoprime P (D*b) := fun h => hD (h.of_isCoprime_of_dvd_right (dvd_mul_right _ _))
    grind

theorem forced_dual_kernel_factor (D1 D2 K P n b : Ideal Eis)
    (hK : Admissible K) (hP : primaryGenerator P ≠ 0) :
    quadraticRow K (primaryGenerator (D1*n *(D2*b)))*inverseCubicKernel P (D1*n)*
      (if IsCoprime P (D2*b) then 1 else 0)*(if IsCoprime K P then 1 else 0) =
      extractedRowFactor D1 D2 K*extractedSlotFactor D1 D2 P *
        quadraticRow K (primaryGenerator (n*b))*inverseCubicKernel P n*
        (if IsCoprime P b then 1 else 0)* if IsCoprime K P then 1 else 0 := by
  rw [show D1*n *(D2*b)= D1*D2 *(n*b) by ring,primaryGenerator_mul,
    canonical_quadraticRow_argument_mul K hK,inverseCubicKernel_mul_right P D1 n hP,
    coprime_product_mask]
  unfold extractedRowFactor extractedSlotFactor
  ring

variable {φ : Type*} [Fintype φ] (F : PrimeFamily φ) (jF : φ → ℕ) (e : φ → Fin 3) (A : Ideal Eis → Ideal Eis → ℂ)

def extractedFrozenColumn (n b)  :=
  normalizedFrozenColumn F jF e A (frozenExtracted F jF e 1 *n) (frozenExtracted F jF e 2 *b)

lemma extractedFrozenColumn_norm_le_one
    (hA : ∀ n b, ‖A n b‖ ≤ 1) (n b) : ‖extractedFrozenColumn F jF e A n b‖ ≤ 1 :=
  show ‖normalizedFrozenColumn F jF e A (OAI.SevenEighths.InverseReflectedPhase.frozenExtracted F jF e 1 * n) (OAI.SevenEighths.InverseReflectedPhase.frozenExtracted F jF e 2 * b)‖ ≤ 1 by
      have hp := frozenBranchScale_pos F jF e
      rw [normalizedFrozenColumn,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (by
              rw [frozenBranchColumn,norm_mul]
              calc
                _ ≤ _ := mul_le_mul_of_nonneg_right (hA (OAI.SevenEighths.InverseReflectedPhase.frozenExtracted F jF e 1 * n) (OAI.SevenEighths.InverseReflectedPhase.frozenExtracted F jF e 2 * b)) (norm_nonneg _)
                _ ≤ _ := by
                  rw [one_mul]
                  exact reflectedBranch_norm_bound _ F.generator_good jF e _ _) (inv_nonneg.mpr hp.le)
        _ = 1 := inv_mul_cancel₀ hp.ne'
