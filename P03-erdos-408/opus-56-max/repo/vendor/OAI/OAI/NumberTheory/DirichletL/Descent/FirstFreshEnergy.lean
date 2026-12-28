module

public import OAI.NumberTheory.DirichletL.Descent.FirstCommonChild

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels FirstCauchyArithmetic RayFourExpansion

noncomputable section

theorem first_fresh_energy_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ,0 < K ∧ ∀ {ι : Type*} [DecidableEq ι]
      (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [∀ i,(Ideal.span {p i}).IsMaximal]
      (_hinj : Function.Injective (fun i => Ideal.span {p i}))
      (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
      (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})
      (F D B : Finset ι) (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (_hv : ∀ j ∈ B,0 < v j)
      (negative : Bool) (χ : RayCharacter) (C : Finset ι → ℂ)
      (ω : ℝ → ℂ) (X t : ℝ),0 < X → ∀ (c d : Eis)
      (source : Finset (Ideal Eis × Eis)) (rows : Finset Eis) (w : Ideal Eis × Eis → ℂ) (M Y : ℝ),
      0 ≤ M → 0 ≤ Y → (∀ x ∈ source,Squarefree x.1) →
      (∀ x ∈ source,DescentWeightedCauchy.firstElementRowMap (dilationLabel p B v ε₁ ε₂) x ∈ rows) →
      (∀ z ∈ rows,z ≠ 0) → (∀ z ∈ rows,(Ideal.absNorm (Ideal.span {z}):ℝ) ≤ Y) →
      (∀ x ∈ source,‖w x‖ ≤ M) →
      ∑ x ∈ source,‖w x‖ * ‖firstCommonColumn p hg F D
        (firstBareCubeCoefficient p hp hg hcop B v ε₁ ε₂ negative
          (originalLabelColumn p hg B ε₁ ε₂ negative C c (ConcretePrimeRowBridge.idealGenerator x.1)) d)
        negative χ ω X t x.2‖^2 ≤
      M*K*Y^ε * ∑ z ∈ rows,‖dilatedCoreRow p hp hcop hg F D B v ε₁ ε₂ negative χ C
        (fun u => ω (Real.exp u)) (columnLog p (primeProductNorm p D*X)) c d (-t) z‖^2 := by
  obtain ⟨K,hK,hpush⟩ := SquarefreeDivisorBound.first_element_energy_small_power ε hε
  refine ⟨K,hK,?_⟩
  intro ι _ p hp _ hinj hcop hg F D B v ε₁ ε₂ hv negative χ C ω X t hX c d source rows w M Y hM hY hs hmap hrows hnorm hw
  apply le_trans _ (hpush source rows _ w
    _ M Y hM hY hs hmap hrows hnorm hw)
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [show firstCommonColumn p hg F D (firstBareCubeCoefficient p hp hg hcop B v ε₁ ε₂ negative (originalLabelColumn p hg B ε₁ ε₂ negative C c (ConcretePrimeRowBridge.idealGenerator x.1)) d) negative χ ω X t x.2 = (if negative then star (supportRay p χ D) else supportRay p χ D) * (beforeDilationLabel (fun i => Ideal.span {p i}) hg p B v ε₁ ε₂ negative c d (ConcretePrimeRowBridge.idealGenerator x.1) D * dilatedCoreRow p hp hcop hg F D B v ε₁ ε₂ negative χ C (fun u => ω (Real.exp u)) (columnLog p (primeProductNorm p D*X)) c d (-t) (x.2* ConcretePrimeRowBridge.idealGenerator x.1 ^2*dilationLabel p B v ε₁ ε₂)) by
      rw [show firstCommonColumn p hg F D (OAI.SevenEighths.InverseMoment.firstBareCubeCoefficient p hp hg hcop B v ε₁ ε₂ negative (OAI.FirstPassCubeLabels.originalLabelColumn p hg B ε₁ ε₂ negative C c (ConcretePrimeRowBridge.idealGenerator x.1)) d) negative χ ω X t x.2 = (if negative then star (supportRay p χ D) else supportRay p χ D) * rayIdealRow p hg F (fun S => (OAI.SevenEighths.InverseMoment.firstBareCubeCoefficient p hp hg hcop B v ε₁ ε₂ negative (OAI.FirstPassCubeLabels.originalLabelColumn p hg B ε₁ ε₂ negative C c (ConcretePrimeRowBridge.idealGenerator x.1)) d) S * if negative then star (ω (Real.exp (columnLog p (primeProductNorm p D*X) S)) * OAI.FourierBridge.logPhase t (columnLog p (primeProductNorm p D*X) S)) else ω (Real.exp (columnLog p (primeProductNorm p D*X) S)) * OAI.FourierBridge.logPhase t (columnLog p (primeProductNorm p D*X) S)) negative χ D x.2 by
          rw [rayIdealRow_eq_supportRow p hinj hg F D
            (fun S => (OAI.SevenEighths.InverseMoment.firstBareCubeCoefficient p hp hg hcop B v ε₁ ε₂ negative (OAI.FirstPassCubeLabels.originalLabelColumn p hg B ε₁ ε₂ negative C c (ConcretePrimeRowBridge.idealGenerator x.1)) d) S * if negative then
              star (ω _ *
                OAI.FourierBridge.logPhase t (columnLog p (primeProductNorm p D*X) S)) else
              ω _ *
                OAI.FourierBridge.logPhase t (columnLog p (primeProductNorm p D*X) S)) negative χ x.2]
          simp only [firstCommonColumn,supportConjugateSum,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro U hU
          have hdU := Finset.disjoint_of_subset_right
            (Finset.mem_powerset.mp hU) disjoint_sdiff_self_right
          rw [show columnLog p (primeProductNorm p D*X) (D∪U) = Real.log (primeProductNorm p U/X) by
              unfold columnLog
              rw [primeProductNorm_union p D U hdU,mul_div_mul_left _ _ (primeProductNorm_pos p hp D).ne'],Real.exp_log (div_pos (primeProductNorm_pos p hp U) hX),show supportRay p χ (D∪U) = supportRay p χ D*supportRay p χ U by
              rw [supportRay,Finset.prod_union hdU,rayCharacter_mul]
              rfl]
          cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true,star_mul] <;> ring,
        firstBareCubeCoefficient_window p hp hg hcop B v ε₁ ε₂ negative
          (originalLabelColumn p hg B ε₁ ε₂ negative C c (ConcretePrimeRowBridge.idealGenerator x.1))
          (fun u => ω _) _ t d,
        rayIdealRow_cube_labels p hp hinj hcop hg F D B v ε₁ ε₂ hv]
      rfl]
  simp only [norm_mul]
  calc
    _ ≤ _ :=
      mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by
          cases negative <;> simpa 
            using show ‖supportRay p χ D‖ ≤ 1 from FiniteRayExpansion.norm_char_le_one χ _)
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (by
        have hm : ‖rowCoprimeMask (fun i => Ideal.span {p i}) D (cubeRadical p B)‖ ≤ 1 := by
          unfold rowCoprimeMask
          split_ifs <;> simp
        simp only [beforeDilationLabel, norm_mul, norm_pow]
        calc
          _ ≤ (1:ℝ)^4 * 1 * (1 * 1^4 * 1) * 1^4 := by
            gcongr <;> exact finiteSquarefreeRow_norm_le_one (fun i => Ideal.span {p i}) hg D _
          _ = 1 := by norm_num)
