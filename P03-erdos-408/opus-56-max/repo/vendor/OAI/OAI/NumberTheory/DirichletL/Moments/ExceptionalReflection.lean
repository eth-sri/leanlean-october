module

public import OAI.NumberTheory.DirichletL.Moments.ExceptionalPair

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentExceptionalReflection

open HeckeFamily HeckeRowClosure CenteredExceptionalProfile CenteredMomentChildRows CenteredMomentExceptionalPair RayFourExpansion CanonicalRowCompletion CanonicalQuadraticSieve CanonicalUnitEuler

local notation "O" => HeckeFamily.O

variable (η : Character) (χ ξ : RayCharacter)

theorem child_rows_zero_off_support
    (m A z n : O) (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m)
    (hn : ¬Supported (Ideal.span {n})) :
    rowTwist (elementHom (childCharacter η χ)) m 1 (A*z) n = 0 ∧
      rowTwist (elementHom (childCharacter η ξ)) m 1 (A* -z) n = 0 := ⟨rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 hn,
    rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 hn⟩

theorem fixedInducingRow_reflected
    (Q) (hQ : Q ≤ Ideal.span { 72 })
    (m A z : O) (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m)
    (hex : FixedInducingRow (childCharacter η χ) Q m A z) :
    FixedInducingRow (childCharacter η ξ) Q m A (-z) := fixedInducingRow_of_product (childCharacter η χ) (childCharacter η ξ)
    (reflectionRatio χ ξ) Q m A z (-z) (by refine le_inf (le_inf (hQ.trans (Ideal.span_singleton_le_span_singleton.mpr ⟨6,by norm_num⟩)) (hQ.trans (Ideal.span_singleton_le_span_singleton.mpr ⟨6,by norm_num⟩))) (hQ.trans (Ideal.span_singleton_le_span_singleton.mpr ⟨2,by norm_num⟩)))
    (by
        intro n
        by_cases hn : Supported (Ideal.span {n})
        · rw [rowTwist_extract_sixth_mask _ m 1 (A* -z) n hn,
            rowTwist_extract_sixth_mask _ m 1 (A*z) n hn]
          simp only [one_pow, one_mul]
          change elementCoeff (childCharacter η ξ) n * coprimalityMask m n *
              idealRowHom (A* -z) (Ideal.span {n}) =
            elementCoeff (childCharacter η χ) n * coprimalityMask m n *
              idealRowHom (A*z) (Ideal.span {n}) * elementCoeff (reflectionRatio χ ξ) n
          rw [childCharacter_ratio, reflectionRatio, elementCoeff_product,
            HeckeUnitRows.elementCoeff_character, show unitSupplement (-1) n = idealRowHom (-1) (Ideal.span {n}) by
              change (if Supported (Ideal.span {n}) then
                idealRowHom (-1 : Oˣ) (Ideal.span {n}) else 0) = _
              rw [ite_eq_left hn]
              rfl, show A* -z = -1 *(A*z) by ring, idealRowHom_argument_mul]
          ring
        grind [child_rows_zero_off_support]) hex
