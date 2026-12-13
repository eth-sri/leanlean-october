module

public import OAI.NumberTheory.DirichletL.Reflection.Static
public import OAI.NumberTheory.DirichletL.Descent.MarkBounds

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical
open ActualEisensteinCubic CompletedGauss LocalReflectionBrackets CanonicalRowCompletion

noncomputable local instance bracketField (P : EisIdeal) [P.IsMaximal] : Field <| Eis ⧸ P := Ideal.Quotient.field P
noncomputable local instance bracketFinite (P : EisIdeal) [P.IsMaximal] : Fintype <| Eis ⧸ P := Fintype.ofFinite _

theorem marked_bracket_cube (P : EisIdeal) [P.IsMaximal]
    (hg : λ₀ ∉ P) (n b : Eis) :
    bracket (actualSextic P hg) 0 (Ideal.Quotient.mk P <| n*b^3) =
      (Real.sqrt 𝒩 P : ℂ)⁻¹ *
      (idealRowHom n P)⁻¹^2 * (if IsCoprime P ⟮b⟯ then 1 else 0) := by
  have h6 : (actualSextic P hg <| Ideal.Quotient.mk P b)^6 =
      if b ∈ P then 0 else 1 := by
    simpa only [map_pow] using canonicalSextic_sixth_power_mask P hg b
  have h6' : (actualSextic P hg <| Ideal.Quotient.mk P b)^6 = 0 ∨
      (actualSextic P hg <| Ideal.Quotient.mk P b)^6 = 1 := by
    rw [h6]; split_ifs <;> simp
  let ψ := (actualSextic P hg).toMonoidHom.comp (Ideal.Quotient.mk P).toMonoidHom
  have he := InverseMoment.inverse_square_cube_mask ψ n b h6'
  change ((actualSextic P hg) <| Ideal.Quotient.mk P <| n*b^3)⁻¹^2 =
    ((actualSextic P hg) <| Ideal.Quotient.mk P n)⁻¹^2 *
      ((actualSextic P hg) <| Ideal.Quotient.mk P b)^6 at he
  simp only [bracket,show (0:ℕ) ≠ 4 by decide,↓reduceIte,
    MulChar.inv_apply_eq_inv',MulChar.pow_apply' _ (by decide : (2:ℕ) ≠ 0),inv_pow]
  simp only [inv_pow] at he
  rw [he,rootCard_eq_sqrt_absNorm,idealRowHom_prime n P hg,h6,
    SixthPowerAverage.prime_coprime_span_iff]
  simp

section
variable {ι : Type*} [Fintype ι] (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal] (hg : ∀ i, λ₀ ∉ P i)

theorem marked_bracket_product (n b : Eis) :
    (∏ i, bracket (actualSextic (P i) <| hg i) 0 (Ideal.Quotient.mk (P i) <| n*b^3)) =
      (Real.sqrt 𝒩 (∏ i, P i) : ℂ)⁻¹ *
      (idealRowHom n <| ∏ i, P i)⁻¹^2 *
      (if IsCoprime (∏ i, P i) ⟮b⟯ then 1 else 0) := by
  simp_rw [marked_bracket_cube]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  have hn : (∏ i, (Real.sqrt 𝒩 (P i) : ℂ)⁻¹) =
      (Real.sqrt 𝒩 (∏ i, P i) : ℂ)⁻¹ := by
    rw [map_prod,Nat.cast_prod,Real.sqrt_prod,Complex.ofReal_prod,Finset.prod_inv_distrib]
    intro i hi
    positivity
  have hc : (∏ i, (idealRowHom n <| P i)⁻¹^2) = (idealRowHom n <| ∏ i, P i)⁻¹^2 := by
    rw [map_prod,Finset.prod_pow,Finset.prod_inv_distrib]
  have hm : (∏ i, if IsCoprime (P i) ⟮b⟯ then (1:ℂ) else 0) =
      if IsCoprime (∏ i, P i) ⟮b⟯ then 1 else 0 := by
    classical
    by_cases h : ∀ i, IsCoprime (P i) ⟮b⟯
    · simp [h,IsCoprime.prod_left fun i _ => h i]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [ite_eq_right <| by
        intro hp
        exact hi <| hp.of_isCoprime_of_dvd_left <| Finset.dvd_prod_of_mem P <| Finset.mem_univ i]
      exact Finset.prod_eq_zero (Finset.mem_univ i) <| ite_eq_right hi
  rw [hn,hc,hm]

theorem marked_bracket_hybrid (n b : EisIdeal) (hb : primaryGenerator b ≠ 0) :
    (∏ i, bracket (actualSextic (P i) <| hg i) 0
      (Ideal.Quotient.mk (P i) <| primaryGenerator n*primaryGenerator b^3)) =
      (Real.sqrt 𝒩 (∏ i, P i) : ℂ)⁻¹ *
      InverseMoment.inverseCubicKernel (∏ i, P i) n *
      (if IsCoprime (∏ i, P i) b then 1 else 0) := by
  rw [marked_bracket_product,InverseMoment.inverseCubicKernel_eq_inverse_square,
    primaryGenerator_spec b hb |>.1]

end
open CanonicalQuadraticSieve

noncomputable local instance idealBridgeFinite (P : EisIdeal) [P.IsMaximal] : Fintype <| Eis ⧸ P := Fintype.ofFinite _

section
variable (K : EisIdeal) (hK : Admissible K)
include hK

theorem admissible_primeIndex_product :
    (∏ P : PrimeIndex K, P.val) = K := by
  have hv : (CompletedGauss.primeSupport K).val = UniqueFactorizationMonoid.normalizedFactors K := by
    simpa only [CompletedGauss.primeSupport, Multiset.toFinset_val] using UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hK.1 |>.mp hK.2.1 |>.dedup
  calc
    _ = ∏ P ∈ CompletedGauss.primeSupport K, P := Finset.prod_coe_sort _ _
    _ = (CompletedGauss.primeSupport K).val.prod := Finset.prod_val _ |>.symm
    _ = K := by rw [hv]; exact Ideal.prod_normalizedFactors_eq_self hK.1

theorem idealRowHom_cube_eq_quadratic (z : Eis) :
    idealRowHom z K ^ 3 = quadraticRow K z := by
  conv_lhs => rw [← admissible_primeIndex_product K hK,map_prod,← Finset.prod_pow]
  rw [quadraticRow_eq_primeIndex K hK]
  simp only [finiteSexticRow,MulChar.pow_apply' _ (by decide : (3:ℕ) ≠ 0)]
  apply Finset.prod_congr rfl
  intro P hP
  rw [idealRowHom_prime z P.val <| admissiblePrimeGood K hK P]

end

variable {ι : Type*} [Fintype ι] (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal] (hg : ∀ i, λ₀ ∉ P i)

theorem residual_bracket_finset (R : Finset ι) (hR : Admissible <| ∏ i ∈ R, P i)
    (n b : EisIdeal) :
    (∏ i ∈ R, bracket (actualSextic (P i) <| hg i) 1
      (Ideal.Quotient.mk (P i) <| primaryGenerator n*primaryGenerator b^3)) =
      quadraticRow (∏ i ∈ R, P i) (primaryGenerator <| n*b) := by
  have hl (i : ι) : bracket (actualSextic (P i) <| hg i) 1
      (Ideal.Quotient.mk (P i) <| primaryGenerator n*primaryGenerator b^3) =
      idealRowHom (primaryGenerator <| n*b) (P i)^3 := by
    simpa only [one_mul,map_one,one_pow,primaryGenerator_mul,idealRowHom_prime _ (P i) <| hg i] using (residual_bracket_cube (P i) (hg i) 1 (primaryGenerator n) <| primaryGenerator b)
  simp_rw [hl]
  rw [Finset.prod_pow,← map_prod,idealRowHom_cube_eq_quadratic _ hR]

theorem marked_bracket_finset (S : Finset ι) (n b : EisIdeal) (hb : primaryGenerator b ≠ 0) :
    (∏ i ∈ S, bracket (actualSextic (P i) <| hg i) 0
      (Ideal.Quotient.mk (P i) <| primaryGenerator n*primaryGenerator b^3)) =
      (Real.sqrt 𝒩 (∏ i ∈ S, P i) : ℂ)⁻¹ *
      InverseMoment.inverseCubicKernel (∏ i ∈ S, P i) n *
      (if IsCoprime (∏ i ∈ S, P i) b then 1 else 0) := by
  have he := marked_bracket_hybrid (fun i : S => P i.val) (fun i => hg i.val) n b hb
  have hl := Finset.prod_coe_sort S fun i => bracket (actualSextic (P i) <| hg i) 0
      <| Ideal.Quotient.mk (P i) <| primaryGenerator n*primaryGenerator b^3
  rw [hl] at he
  simpa only [Finset.prod_coe_sort] using he

theorem full_branch_sum_hybrid (R S F : Finset ι)
    (hRS : Disjoint R S) (hF : Disjoint (R ∪ S) F) (hu : R ∪ S ∪ F = Finset.univ)
    (j : ι → ℕ) (hRj : ∀ i ∈ R, j i = 1) (hSj : ∀ i ∈ S, j i = 0)
    (hR : Admissible <| ∏ i ∈ R, P i) (n b : EisIdeal) (hb : primaryGenerator b ≠ 0) :
    (∑ e : ι → Fin 3, reflectedBranch P hg j e (primaryGenerator n) (primaryGenerator b)) =
      (∏ i ∈ F, bracket (actualSextic (P i) <| hg i) (j i)
        (Ideal.Quotient.mk (P i) <| primaryGenerator n*primaryGenerator b^3)) *
      (Real.sqrt 𝒩 (∏ i ∈ S, P i) : ℂ)⁻¹ *
      quadraticRow (∏ i ∈ R, P i) (primaryGenerator <| n*b) *
      InverseMoment.inverseCubicKernel (∏ i ∈ S, P i) n *
      (if IsCoprime (∏ i ∈ S, P i) b then 1 else 0) := by
  trans ∏ i, bracket (actualSextic (P i) <| hg i) (j i)
    (Ideal.Quotient.mk (P i) <| primaryGenerator n*primaryGenerator b^3)
  · exact prod_bracket_eq_full_branches P hg j (primaryGenerator n) (primaryGenerator b) |>.symm
  let v := fun i => bracket (actualSextic (P i) <| hg i) (j i)
    <| Ideal.Quotient.mk (P i) <| primaryGenerator n*primaryGenerator b^3
  have hr : (∏ i ∈ R, v i) = quadraticRow (∏ i ∈ R, P i) (primaryGenerator <| n*b) := by
    rw [← residual_bracket_finset P hg R hR n b]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [v,hRj i hi]
  have hs : (∏ i ∈ S, v i) =
      (Real.sqrt 𝒩 (∏ i ∈ S, P i) : ℂ)⁻¹ *
      InverseMoment.inverseCubicKernel (∏ i ∈ S, P i) n *
      (if IsCoprime (∏ i ∈ S, P i) b then 1 else 0) := by
    rw [← marked_bracket_finset P hg S n b hb]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [v,hSj i hi]
  have hv : (∏ i, v i) = (∏ i ∈ R, v i)*(∏ i ∈ S, v i)*(∏ i ∈ F, v i) := by
    rw [← Finset.prod_union hRS,← Finset.prod_union hF,hu]
  rw [hv,hr,hs]
  ring

end OAI.SevenEighths.InverseReflectedPhase
