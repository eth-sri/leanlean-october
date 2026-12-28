module

public import OAI.NumberTheory.DirichletL.Descent.MarkedReflection

public section

namespace OAI.SevenEighths.InverseMoment

open MeasureTheory CompletedGauss CubicEisenstein

open scoped Classical ContDiff

noncomputable section

variable {ι : Type*}

private theorem cusp_sum_kernel_integral [Fintype ι]
    (d : ι → SourceCuspDatum) (w : ι → ℂ) (F)
    (hF : ∀ v : ℝ, 0 < v → F v = ∑ i, w i * cuspBarProfile cubicSourceConjugateFunction (d i).point v)
    (W) (lo hi) (hlo : 0 < lo)
    (hsupp : Function.support W ⊆ Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
    (X) (hX : 0 < X) :
    ∑ i, w i * (d i).smoothedKernel W X =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        besselSmoothingIntegrand F thetaBesselScale (Vstar W) X (-1 + t * Complex.I) := by
  let : Countable Eis := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  let G : ι → ℝ → ℂ := fun i => cuspBarProfile cubicSourceConjugateFunction (d i).point
  let J : ι → ℝ → ℂ := fun i t =>
    besselSmoothingIntegrand (G i) thetaBesselScale (Vstar W) X (-1 + t * Complex.I)
  have hVs := Vstar_support W lo hi hsupp
  have hV := Vstar_contDiff W lo hi hlo hsupp hW
  have hint (i : ι) : Integrable (J i) :=
    besselSmoothingIntegrand_reflected_integrable (G i) sourceCuspRadialLength
      sourceCuspRadialLength_pos (sourceCuspRadialCoefficient (d i).index (d i).dualPoint)
      thetaBesselScale (sourceCuspRadialScale (d i).index) (d i).heightScale
      thetaBesselScale_pos (sourceCuspRadialScale_pos _) (d i).heightScale_pos
      (d i).multiplier (d i).reflection_radial
      (sourceCuspRadialCoefficient_weighted_summable _ _) (Vstar W) lo hi hlo hVs hV X hX
  have hline (i : ι) : 1 / (2 * Real.pi) * ∫ t : ℝ, J i t =
      (d i).smoothedKernel W X :=
    besselSmoothingIntegral_reflected_kernel (G i) sourceCuspRadialLength
      sourceCuspRadialLength_pos (sourceCuspRadialCoefficient (d i).index (d i).dualPoint)
      thetaBesselScale (sourceCuspRadialScale (d i).index) (d i).heightScale
      thetaBesselScale_pos (sourceCuspRadialScale_pos _) (d i).heightScale_pos
      (d i).multiplier (d i).reflection_radial
      (sourceCuspRadialCoefficient_weighted_summable _ _) (Vstar W) lo hi hlo hVs hV X hX
  have hexpand (t : ℝ) :
      besselSmoothingIntegrand F thetaBesselScale (Vstar W) X (-1 + t * Complex.I) =
        ∑ i, w i * J i t :=
    besselSmoothingIntegrand_finite_sum F G w hF thetaBesselScale (Vstar W) X _
      (fun i => (d i).cuspBarProfile_mellin_entire.1 _)
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ (fun i _ => (hint i).const_mul (w i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul, ← hline]
  ring

variable {κ : Type*}

theorem cusp_kernel_sum_congr [Fintype ι] [Fintype κ]
    (d : ι → SourceCuspDatum) (w : ι → ℂ)
    (e : κ → SourceCuspDatum) (z : κ → ℂ)
    (hmult : ∀ n : Eis,
      ∑ i, w i * ShortDraftTrace.breveE (-cuspFrequency n * (d i).point) =
        ∑ k, z k * ShortDraftTrace.breveE (-cuspFrequency n * (e k).point))
    (W : ℝ → ℂ) (lo hi) (hlo : 0 < lo)
    (hsupp : Function.support W ⊆ Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
    (X) (hX : 0 < X) :
    ∑ i, w i * (d i).smoothedKernel W X = ∑ k, z k * (e k).smoothedKernel W X := by
  let F : ℝ → ℂ := fun v => ∑ i, w i * cuspBarProfile cubicSourceConjugateFunction (d i).point v
  have hprofile (v : ℝ) (hv : 0 < v) :
      F v = ∑ k, z k * cuspBarProfile cubicSourceConjugateFunction (e k).point v := by
    rw [show F v = ∑ i, w i * cuspBarProfile cubicSourceConjugateFunction (d i).point v from rfl,
      ← finiteConjugateSource_wirtingerBar_sum _ _ v hv,
      ← finiteConjugateSource_wirtingerBar_sum _ _ v hv,
      finiteConjugateSource_wirtingerBar, finiteConjugateSource_wirtingerBar]
    simp_rw [hmult]
  rw [cusp_sum_kernel_integral d w F (fun _ _ => rfl) W lo hi hlo hsupp hW X hX,
    cusp_sum_kernel_integral e z F hprofile W lo hi hlo hsupp hW X hX]

theorem markedCompletedT_of_cusp_multiplier [Fintype κ]
    (p : ι → Eis) (S : Finset ι) (hp : ∀ i ∈ S, Prime (p i))
    (Ψ) (hΨ : ∀ x, ‖Ψ x‖ ≤ 1)
    (Q) (hperiod : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c) (hc : c ≠ 0) [Fintype (Eis ⧸ Ideal.span {c})]
    (hcQ : Ideal.span {c} ≤ Ideal.span {(9 : Eis)} * (Q * Ideal.span {∏ i ∈ S, p i}))
    (d : κ → SourceCuspDatum) (w : κ → ℂ)
    (hmult : ∀ n : Eis, ∑ k, w k * ShortDraftTrace.breveE (-cuspFrequency n * (d k).point) =
      markedThetaQuotient p S Ψ c (Ideal.Quotient.mk _ n))
    (W) (hWcompact : HasCompactSupport W)
    (lo hi) (hlo : 0 < lo) (hsupp : Function.support W ⊆ Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X) (hX : 0 < X) :
    markedCompletedT Ψ W X (fun A => ∏ i ∈ S, if Ideal.span {p i} ∣ A then 1 else 0) =
      thetaDerivativeScalar⁻¹ * ∑ k, w k * (d k).smoothedKernel W X := by
  rw [show markedCompletedT Ψ W X (fun A => ∏ i ∈ S, if Ideal.span {p i} ∣ A then 1 else 0) = thetaDerivativeScalar⁻¹ * ∑ h : Eis ⧸ Ideal.span {c}, finiteAdditiveFourierCoeff (quotientTrace c hc) (markedThetaQuotient p S Ψ c) h * (finiteTwistCusp c hc h).smoothedKernel W X by
      have hnorm (T : Finset ι) : ∀ x, ‖(markTwist p T * Ψ) x‖ ≤ 1 := by
        intro x
        rw [MonoidHom.mul_apply, norm_mul]
        exact (mul_le_mul_of_nonneg_right (by
            simp only [markTwist, MonoidHom.finsetProd_apply, norm_prod]
            exact Finset.prod_le_one₀ (fun i hi => norm_nonneg _) (fun i hi => OAI.CanonicalRowCompletion.coprimalityMask_norm _ _)) (norm_nonneg _)).trans
          ((one_mul _).le.trans (hΨ x))
      have hper (T : Finset ι) (hT : T ∈ S.powerset) :
          CanonicalCoefficientClass.FactorsModulo (Q * Ideal.span {∏ i ∈ S, p i})
            (markTwist p T * Ψ) := by
        intro x y hxy
        simp only [MonoidHom.mul_apply]
        rw [markTwist_periodic p S T (Finset.mem_powerset.mp hT) x y (Ideal.mul_le_right hxy),
          hperiod x y (Ideal.mul_le_left hxy)]
      have hcoeff (h : Eis ⧸ Ideal.span {c}) :
          finiteAdditiveFourierCoeff (quotientTrace c hc) (markedThetaQuotient p S Ψ c) h =
            ∑ T ∈ S.powerset, (-1) ^ T.card *
              finiteAdditiveFourierCoeff (quotientTrace c hc)
                (fixedThetaQuotient (markTwist p T * Ψ) c) h := by
        unfold finiteAdditiveFourierCoeff
        simp_rw [markedThetaQuotient_twists p S hp Ψ c]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [Finset.sum_div, Finset.mul_sum, mul_div_assoc, mul_assoc]
      rw [show markedCompletedT Ψ W X (fun A => ∏ i ∈ S, if Ideal.span {p i} ∣ A then 1 else 0) = ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card * completedT ((∏ i ∈ T, OAI.CanonicalRowCompletion.coprimalityMask (p i)) * Ψ) W X by
          rw [show markedCompletedT Ψ W X (fun A => ∏ i ∈ S, if Ideal.span {p i} ∣ A then 1 else 0) = markedCompletedT Ψ W X (fun A => ∑ T ∈ S.powerset, (-1) ^ T.card * (∏ i ∈ T, OAI.CanonicalRowCompletion.coprimalityMask (p i)) (primaryGenerator A)) by
              apply markedCompletedT_congr_primary
              intro A hA
              calc
                _ = ∏ i ∈ S, (1 - OAI.CanonicalRowCompletion.coprimalityMask (p i) (primaryGenerator A)) := by
                  apply Finset.prod_congr rfl
                  grind [whole_prime_mark_eq_mask_complement]
                _ = _ := by
                  rw [Finset.prod_sub]
                  simp, markedCompletedT_finset_sum S.powerset Ψ W hWcompact X hX]
          apply Finset.sum_congr rfl
          intro T hT
          rw [markedCompletedT_const_mul, markedCompletedT_monoid]]
      change ∑ T ∈ S.powerset, (-1) ^ T.card * completedT (markTwist p T * Ψ) W X = _
      calc
        _ = _ := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [completedT_canonical_smoothed_reflection _ (hnorm T) _ (hper T hT)
            c hc hcQ W lo hi hlo hsupp hW X hX]
        _ = _ := by
          simp_rw [hcoeff]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          ring]
  congr 1
  apply cusp_kernel_sum_congr _
    _ d w _ W lo hi hlo hsupp hW X hX
  intro n
  simp_rw [finiteTwistCusp_point]
  rw [thetaFourierTranslation_inversion c hc, hmult]
