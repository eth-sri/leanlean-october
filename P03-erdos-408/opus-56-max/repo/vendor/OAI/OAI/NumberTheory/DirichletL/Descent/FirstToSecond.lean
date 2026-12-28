module

public import OAI.NumberTheory.DirichletL.Descent.FirstFreshEnergy

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels SecondPassArithmetic RayFourExpansion

noncomputable section

variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

variable (hinj : Function.Injective (fun i => Ideal.span {p i}))

def firstFreshSecondPoisson
    (F D B) (v) (ε₁ ε₂)
    (negative) (χ) (Ψ : Eis →* ℂ) (m : Eis)
    (H) (ω : ℝ → ℂ) (X) (c d : Eis)
    (r) (t Y)  :=
  ∑ G ∈ (F\D).powerset, ∑ U ∈ ((F\D)\G).powerset, ∑ V ∈ ((F\D)\G).powerset,
    if Disjoint U V then overlapPairWeight p hg (firstCoreTwist negative χ Ψ r)
      (m*b0Label p B v ε₁ ε₂) (c*jLabel p B v ε₁ ε₂) d
      (firstCoreTest H (fun u => ω (Real.exp u))
        (columnLog p (primeProductNorm p D*X)) negative (-t) D) G U V *
      maskedSecondDual p hg hp hinj G U V rowMajorant Y else 0

variable (hc : ∀ i,ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2)
include hc

theorem firstFreshSecondPoisson_fixed_pool
    (F D B) (v) (ε₁ ε₂)
    (negative) (χ) (Ψ) (m)
    (H) (ω) (X) (c d)
    (r) (t Y) (hY : 0 < Y) :
    firstFreshSecondPoisson p hp hg hinj F D B v ε₁ ε₂ negative χ Ψ m H ω X c d r t Y =
    ∑ G∈F.powerset,∑ U∈(F\G).powerset,∑ V∈(F\G).powerset,
      if Disjoint U V then overlapPairWeight p hg (firstCoreTwist negative χ Ψ r)
        (m*b0Label p B v ε₁ ε₂ *∏ i∈D,p i) (c*jLabel p B v ε₁ ε₂) d
        (firstCoreTest H (fun u => ω (Real.exp u))
          (columnLog p (primeProductNorm p D*X)) negative (-t) D) G U V *
        maskedSecondDual p hg hp hinj G U V rowMajorant Y else 0 := by
  unfold firstFreshSecondPoisson
  rw [← firstCoreInputRow_smoothed_second_poisson p hg hp hinj hc F D B v ε₁ ε₂ negative χ Ψ m
    H (fun u => ω _) (columnLog p (primeProductNorm p D*X)) c d r (-t) rowMajorant Y hY, firstCoreInputRow_smoothed_sign p hg F D B v ε₁ ε₂ negative χ Ψ m H
    (fun u => ω _) (columnLog p (primeProductNorm p D*X)) c d r (-t) rowMajorant Y]
  simp_rw [inputConjugateRow_fixed_pool p hg hinj F D]
  exact inputConjugateRow_smoothed_second_poisson p hg hp hinj hc F
    (firstCoreTwist negative χ Ψ r) (m*b0Label p B v ε₁ ε₂ *∏ i∈D,p i)
    (c*jLabel p B v ε₁ ε₂) d
    (firstCoreTest H (fun u => ω _)
      (columnLog p (primeProductNorm p D*X)) negative (-t) D) rowMajorant Y hY

theorem first_fresh_core_energy_to_second
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    (F D B) (v) (ε₁ ε₂)
    (negative) (χ) (Ψ : Eis →* ℂ) (m : Eis)
    (H) (ω) (X) (c d : Eis) (t)
    (rows : Finset Eis) (Y : ℝ) (hY : 0 < Y)
    (hrows : ∀ z ∈ rows,(Ideal.absNorm (Ideal.span {z}):ℝ) ≤ Y)
    (hΨ : ‖Ψ (∏ i∈D,p i)‖ ≤ 1) :
    ∑ z∈rows,‖dilatedCoreRow p hp hcop hg F D B v ε₁ ε₂ negative χ
      (multiplicativeCoreColumn p Ψ m H) (fun u => ω (Real.exp u))
      (columnLog p (primeProductNorm p D*X)) c d (-t) z‖^2 ≤
    32*512 * ∑ r : FirstCoreIndex,‖firstCoreOuter p hg B v ε₁ ε₂ negative Ψ m D r‖ *
      (firstFreshSecondPoisson p hp hg hinj F D B v ε₁ ε₂ negative χ Ψ m H ω X c d r t Y).re := by
  calc
    _ ≤ ∑ z∈rows, 32*512 * ∑ r : FirstCoreIndex,
        ‖firstCoreOuter p hg B v ε₁ ε₂ negative Ψ m D r‖ *
          ‖firstCoreInputRow p hg F D B v ε₁ ε₂ negative χ Ψ m H
            (fun u => ω (Real.exp u)) (columnLog p (primeProductNorm p D*X)) c d r (-t) z‖^2 := by
      apply Finset.sum_le_sum
      intro z hz
      rw [dilatedCoreRow_eq_input_family p hp hcop hg hc hpr]
      let w := firstCoreOuter p hg B v ε₁ ε₂ negative Ψ m D
      let Q := fun r => inputConjugateRow p hg (F \ D) (firstCoreTwist negative χ Ψ r)
        (m * b0Label p B v ε₁ ε₂) (c * jLabel p B v ε₁ ε₂) d
        (firstCoreTest H (fun u => ω (Real.exp u)) (columnLog p (primeProductNorm p D*X)) negative (-t) D) (if negative then -z else z)
      have h := DescentWeightedCauchy.weighted_cauchy_sq Finset.univ w (fun _ => 1) (fun r => star (Q r))
      simp only [mul_one, star_star, norm_one, one_pow, norm_star] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (firstCoreOuter_mass p hg B v ε₁ ε₂ negative Ψ m D hΨ) (by positivity))
    _ = 32*512 * ∑ r : FirstCoreIndex,‖firstCoreOuter p hg B v ε₁ ε₂ negative Ψ m D r‖ *
        ∑ z∈rows,‖firstCoreInputRow p hg F D B v ε₁ ε₂ negative χ Ψ m H
          (fun u => ω (Real.exp u)) (columnLog p (primeProductNorm p D*X)) c d r (-t) z‖^2 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact show ∑ z ∈ rows, ‖firstCoreInputRow p hg F D B v ε₁ ε₂ negative χ Ψ m H (fun u => ω _) (columnLog p (primeProductNorm p D*X)) c d r (-t) z‖ ^ 2 ≤ (∑ G ∈ (F \ D).powerset, ∑ U ∈ ((F \ D) \ G).powerset, ∑ V' ∈ ((F \ D) \ G).powerset, if Disjoint U V' then overlapPairWeight p hg (firstCoreTwist negative χ Ψ r) (m * FirstPassCubeLabels.b0Label p B v ε₁ ε₂) (c * FirstPassCubeLabels.jLabel p B v ε₁ ε₂) d (firstCoreTest H (fun u => ω _) (columnLog p (primeProductNorm p D*X)) negative (-t) D) G U V' * maskedSecondDual p hg hp hinj G U V' rowMajorant Y else 0).re by
          rw [← firstCoreInputRow_smoothed_second_poisson p hg hp hinj hc F D B v ε₁ ε₂
                negative χ Ψ m H (fun u => ω _) (columnLog p (primeProductNorm p D*X)) c d r (-t) rowMajorant Y hY]
          exact finite_row_energy_le_rowMajorant _ rows Y hY hrows
