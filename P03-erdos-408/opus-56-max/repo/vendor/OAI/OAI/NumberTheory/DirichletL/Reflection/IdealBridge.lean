module

public import OAI.NumberTheory.DirichletL.Reflection.Branch

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss LocalReflectionBrackets CanonicalQuadraticSieve CanonicalRowCompletion

open scoped Classical

noncomputable section

noncomputable local instance idealBridgeFinite (P : Ideal Eis) [P.IsMaximal] : Fintype (Eis ⧸ P) := Fintype.ofFinite _

section
variable (K : Ideal Eis) (hK : Admissible K)
include hK

theorem admissible_primeIndex_product :
    ∏ P : PrimeIndex K, P.val = K := by
  have hn := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hK.1).mp hK.2.1
  calc
    _ = _ := Finset.prod_coe_sort _ _
    _ = _ := (Finset.prod_val _).symm
    _ = K := by rw [show (CompletedGauss.primeSupport K).val = UniqueFactorizationMonoid.normalizedFactors K by simpa only [CompletedGauss.primeSupport, Multiset.toFinset_val] using hn.dedup]; exact Ideal.prod_normalizedFactors_eq_self hK.1

theorem idealRowHom_cube_eq_quadratic (z) :
    idealRowHom z K ^ 3 = quadraticRow K z := by
  conv_lhs => rw [← admissible_primeIndex_product K hK,map_prod,← Finset.prod_pow]
  rw [quadraticRow_eq_primeIndex K hK]
  simp only [finiteSexticRow,MulChar.pow_apply' _ (by decide : (3:ℕ) ≠ 0)]
  apply Finset.prod_congr rfl
  intro P hP
  rw [idealRowHom_prime z P.val (admissiblePrimeGood K hK P)]

end

theorem full_branch_sum_hybrid {ι } [Fintype ι]
    (P : ι → Ideal Eis) [∀ i, (P i).IsMaximal]
    (hg : ∀ i, λ₀ ∉ P i) (R S F)
    (hRS : Disjoint R S) (hF : Disjoint (R ∪ S) F) (hu : R ∪ S ∪ F = Finset.univ)
    (j) (hRj : ∀ i ∈ R, j i = 1) (hSj : ∀ i ∈ S, j i = 0)
    (hR : Admissible (∏ i ∈ R, P i)) (n b : Ideal Eis) (hb : primaryGenerator b ≠ 0) :
    ∑ e : ι → Fin 3, reflectedBranch P hg j e (primaryGenerator n) (primaryGenerator b) =
      (∏ i ∈ F, bracket (actualSextic (P i) (hg i)) (j i)
        (Ideal.Quotient.mk (P i) (primaryGenerator n* primaryGenerator b ^3))) *
      (Real.sqrt (Ideal.absNorm (∏ i ∈ S, P i)) : ℂ)⁻¹ *
      quadraticRow (∏ i ∈ R, P i) (primaryGenerator (n*b)) *
      InverseMoment.inverseCubicKernel (∏ i ∈ S, P i) n *
      if IsCoprime (∏ i ∈ S, P i) b then 1 else 0 := by
  trans ∏ i, bracket (actualSextic (P i) (hg i)) (j i)
    (Ideal.Quotient.mk (P i) (primaryGenerator n* primaryGenerator b ^3))
  · exact (prod_bracket_eq_full_branches P hg j (primaryGenerator n) (primaryGenerator b)).symm
  let v := fun i => bracket (actualSextic (P i) (hg i)) (j i)
    (Ideal.Quotient.mk (P i) (primaryGenerator n* primaryGenerator b ^3))
  have hr : ∏ i ∈ R, v i = quadraticRow (∏ i ∈ R, P i) (primaryGenerator (n*b)) := by
    rw [← show ∏ i ∈ R, bracket (actualSextic (P i) (hg i)) 1 (Ideal.Quotient.mk (P i) (primaryGenerator n* primaryGenerator b ^3)) = quadraticRow (∏ i ∈ R, P i) (primaryGenerator (n*b)) by
        have hl (i : ι) : bracket (actualSextic (P i) (hg i)) 1
            (Ideal.Quotient.mk (P i) (primaryGenerator n* primaryGenerator b ^3)) =
            idealRowHom (primaryGenerator (n*b)) (P i)^3 := by
          have he := residual_bracket_cube (P i) (hg i) 1 (primaryGenerator n) (primaryGenerator b)
          simpa only [one_mul,map_one,one_pow,primaryGenerator_mul,idealRowHom_prime _ (P i) (hg i)] using he
        simp_rw [hl]
        rw [Finset.prod_pow,← map_prod,idealRowHom_cube_eq_quadratic _ hR]]
    apply Finset.prod_congr rfl
    grind
  have hs : ∏ i ∈ S, v i =
      (Real.sqrt (Ideal.absNorm (∏ i ∈ S, P i)) : ℂ)⁻¹ *
      InverseMoment.inverseCubicKernel (∏ i ∈ S, P i) n *
      if IsCoprime (∏ i ∈ S, P i) b then 1 else 0 := by
    rw [← show ∏ i ∈ S, bracket (actualSextic (P i) (hg i)) 0 (Ideal.Quotient.mk (P i) (primaryGenerator n* primaryGenerator b ^3)) = (Real.sqrt (Ideal.absNorm (∏ i ∈ S, P i) : ℝ) : ℂ)⁻¹ * InverseMoment.inverseCubicKernel (∏ i ∈ S, P i) n * if IsCoprime (∏ i ∈ S, P i) b then 1 else 0 by
        have he := show ∏ i, bracket (actualSextic ((fun i : S => P i.val) i) (hg i)) 0 (Ideal.Quotient.mk ((fun i : S => P i.val) i) (primaryGenerator n* primaryGenerator b ^3)) = (Real.sqrt (Ideal.absNorm (∏ i, (fun i : S => P i.val) i) : ℝ) : ℂ)⁻¹ * InverseMoment.inverseCubicKernel (∏ i, (fun i : S => P i.val) i) n * if IsCoprime (∏ i, (fun i : S => P i.val) i) b then 1 else 0 by
            rw [marked_bracket_product,InverseMoment.inverseCubicKernel_eq_inverse_square,
              (primaryGenerator_spec b hb).1]
        rw [Finset.prod_coe_sort S (fun i => bracket (actualSextic (P i) (hg i)) 0
            (Ideal.Quotient.mk (P i) (primaryGenerator n* primaryGenerator b ^3)))] at he
        simpa only [Finset.prod_coe_sort] using he]
    apply Finset.prod_congr rfl
    grind
  have hv : ∏ i, v i = (∏ i ∈ R, v i)*(∏ i ∈ S, v i)* ∏ i ∈ F, v i := by
    rw [← Finset.prod_union hRS,← Finset.prod_union hF,hu]
  grind
