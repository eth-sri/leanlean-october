module

public import OAI.NumberTheory.DirichletL.Descent.ReopenedOriginalRow

public section

namespace OAI.SevenEighths.InverseMoment

open MeasureTheory ActualEisensteinCubic CanonicalRowCompletion CanonicalCubeSeparation JointLogSeparation FirstPassCubeLabels SecondPassArithmetic

open scoped SchwartzMap ContDiff

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

theorem varyingReopenedRow_integrand
    (pool) (Q) (β)
    (Ψ) (m f z) (H) :
    varyingReopenedRow p hp hcop hg pool Q β Ψ m f H z =
      ∑ v ∈ Q, ∑ T ∈ pool.powerset,
        β v * (multiplicityRow (fun i => Ideal.span {p i}) hg pool v z ^ 3 *
          canonicalSourceCoefficient p hp hcop hg Ψ m f (fun _ => 1) T *
          finiteSquarefreeRow (fun i => Ideal.span {p i}) hg T z) * H v T := by
  unfold varyingReopenedRow
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro T hT
  simp only [canonicalSourceCoefficient]
  ring

theorem varying_canonical_bin_separation
    (W) (a b) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (V) (hV : ∀ u, |u| ≤ columnWindowRadius a b → V u = 1)
    (pool) (Q) (β)
    (n : (ι →₀ ℕ) → ℝ) (mark : (ι→₀ℕ)→Finset ι→ℂ) (Ψ : O →* ℂ) (m f z : O) (B ell X)
    (hB : 0 < B) (hell : 0 < ell) (hX : X = B^3*ell)
    (hn : ∀ v ∈ Q, B ≤ n v) (hn' : ∀ v ∈ Q, n v ≤ Real.exp 1*B) :
    ∑ v ∈ Q, β v * (n v : ℂ)⁻¹ * (Real.sqrt (X/ n v ^3) : ℂ)⁻¹ *
      multiplicityRow (fun i => Ideal.span {p i}) hg pool v z ^ 3 *
      fixedChildRow p hp hcop hg pool Ψ m
        (fun T => mark v T*W (primeProductNorm p T/(X/ n v ^3))) f z =
      ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, reopeningCoefficient W a b ha hs hW ξ *
          varyingReopenedRow p hp hcop hg pool Q
            (separatedCubeCoefficient β n B ξ) Ψ m f
            (fun v T => mark v T*frequencyTwist V ξ (columnLog p ell T)) z := by
  let A : (ι →₀ ℕ) → Finset ι → ℂ := fun v T =>
    multiplicityRow (fun i => Ideal.span {p i}) hg pool v z ^ 3 *
      canonicalSourceCoefficient p hp hcop hg Ψ m f (fun _ => 1) T *
      finiteSquarefreeRow (fun i => Ideal.span {p i}) hg T z*mark v T
  have hsep := show ∑v∈Q,∑j∈pool.powerset, β v*A v j * ((n v : ℂ)⁻¹ * (Real.sqrt (X/ n v ^3) : ℂ)⁻¹ * W ((primeProductNorm p) j/(X/ n v ^3))) = ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ, reopeningCoefficient W a b ha hs hW ξ * ∑v∈Q,∑j∈pool.powerset, separatedCubeCoefficient β n B ξ v * A v j * frequencyTwist V ξ (Real.log ((primeProductNorm p) j/ell)) by
      let G : ℝ → (ι →₀ ℕ) → Finset ι → ℂ := fun ξ v j => β v*A v j *
        (reopeningCoefficient W a b ha hs hW ξ * cubeFrequencyFactor (Real.log (n v/B)) ξ *
          frequencyTwist V ξ (Real.log ((primeProductNorm p) j/ell)))
      have hi (v : (ι →₀ ℕ)) (j : (Finset ι)) : Integrable (fun ξ => G ξ v j) :=
        (reopening_integrable _ V _ _).const_mul _
      have hterm (v : (ι →₀ ℕ)) (hv : v∈Q) (j : (Finset ι)) (hj : j∈pool.powerset) :
          β v*A v j *((n v : ℂ)⁻¹ * (Real.sqrt (X/ n v ^3) : ℂ)⁻¹ * W ((primeProductNorm p) j/(X/ n v ^3))) =
            ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ,G ξ v j := by
        rw [show (n v : ℂ)⁻¹ * (Real.sqrt (X/ n v ^3) : ℂ)⁻¹ * W ((primeProductNorm p) j /(X/ n v ^3)) = ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ, reopeningCoefficient W a b ha hs hW ξ * cubeFrequencyFactor (Real.log (n v /B)) ξ * frequencyTwist V ξ (Real.log ((primeProductNorm p) j /ell)) by
            have hn := (hn v hv)
            have hXp : 0 < X := hX ▸ mul_pos (pow_pos hB _) hell
            rw [show (n v : ℂ)⁻¹ * (Real.sqrt (X/ n v ^3) : ℂ)⁻¹ = (Real.sqrt X : ℂ)⁻¹ * (Real.sqrt (n v) : ℂ) by
                have hn := (lt_of_lt_of_le hB hn)
                exact_mod_cast by
                    rw [Real.sqrt_div hXp.le, show Real.sqrt (n v ^3) = n v *Real.sqrt (n v) by rw [show n v ^3= n v ^2* n v by ring, Real.sqrt_mul (sq_nonneg (n v)), Real.sqrt_sq hn.le], inv_div]
                    field_simp, div_div_eq_mul_div]
            have hsep := reopening_separation_with_window W a b ha hs hW V hV
              (Real.log (n v /B)) (Real.log ((primeProductNorm p) j /ell)) (cube_log_bin B (n v) hB hn (hn' v hv))
            rw [show Real.exp (Real.log ((primeProductNorm p) j /ell) + 3*Real.log (n v /B)) = (primeProductNorm p) j * n v ^3/(B^3*ell) by
                rw [Real.exp_add, Real.exp_log (div_pos ((fun T _ => primeProductNorm_pos p hp T) j hj) hell)]
                have he : Real.exp (3*Real.log (n v /B)) = (n v /B)^3 := by
                  rw [show 3*Real.log (n v /B) =
                    Real.log (n v /B)+Real.log (n v /B)+Real.log (n v /B) by ring, Real.exp_add, Real.exp_add, Real.exp_log (div_pos (lt_of_lt_of_le hB hn) hB)]
                  ring
                grind] at hsep
            grind [cube_half_normalization_complex]]
        rw [show ∫ ξ : ℝ,G ξ v j = β v*A v j *∫ ξ : ℝ,
            reopeningCoefficient W a b ha hs hW ξ * cubeFrequencyFactor (Real.log (n v/B)) ξ *
              frequencyTwist V ξ (Real.log ((primeProductNorm p) j/ell)) from integral_const_mul _ _]
        ring
      calc
        _ = ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * ∑v∈Q,∑j∈pool.powerset,∫ ξ : ℝ,G ξ v j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v hv
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j hj => hterm v hv j hj)
        _ = ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ,∑v∈Q,∑j∈pool.powerset,G ξ v j := by
          congr 1
          rw [integral_finsetSum _ (fun v hv => integrable_finsetSum _ (fun j hj => hi v j))]
          apply Finset.sum_congr rfl
          intro v hv
          exact (integral_finsetSum _ (fun j hj => hi v j)).symm
        _ = _ := by
          congr 1
          apply integral_congr_ae
          filter_upwards [] with ξ
          simp only [Finset.mul_sum, separatedCubeCoefficient]
          grind
  calc
    _ = ∑ v ∈ Q, ∑ T ∈ pool.powerset, β v * A v T *
        ((n v : ℂ)⁻¹ * (Real.sqrt (X/ n v ^3) : ℂ)⁻¹ *
          W (primeProductNorm p T/(X/ n v ^3))) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [fixedChildRow_coefficient_expansion p hp hcop hg, Finset.mul_sum]
      grind
    _ = _ := by
      rw [hsep]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [varyingReopenedRow_integrand p hp hcop hg]
      simp only [A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro T hT
      dsimp only [columnLog]
      ring
