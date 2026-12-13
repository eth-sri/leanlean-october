module

public import OAI.NumberTheory.DirichletL.Descent.MarkedReflection
public import OAI.NumberTheory.DirichletL.Descent.MarkedStratum

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical ContDiff
open MeasureTheory CompletedGauss CubicEisenstein

private theorem cusp_sum_kernel_integral {ι : Type*} [Fintype ι]
    (d : ι → SourceCuspDatum) (w : ι → ℂ) (F : ℝ → ℂ)
    (hF : ∀ v : ℝ, 0 < v → F v = ∑ i, w i * cuspBarProfile cubicSourceConjugateFunction (d i).point v)
    (W : ℝ → ℂ) (lo hi : ℝ) (hlo : 0 < lo)
    (hsupp : Function.support W ⊆ Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
    (X : ℝ) (hX : 0 < X) :
    (∑ i, w i * (d i).smoothedKernel W X) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        besselSmoothingIntegrand F thetaBesselScale (Vstar W) X ((-1 : ℂ) + t * Complex.I) := by
  let := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  let G := fun i => cuspBarProfile cubicSourceConjugateFunction (d i).point
  let J : ι → ℝ → ℂ := fun i t =>
    besselSmoothingIntegrand (G i) thetaBesselScale (Vstar W) X <| (-1 : ℂ) + t * Complex.I
  have hVs := Vstar_support W lo hi hsupp
  have hV := Vstar_contDiff W lo hi hlo hsupp hW
  have hint (i : ι) : Integrable <| J i :=
    besselSmoothingIntegrand_reflected_integrable (G i) sourceCuspRadialLength
      sourceCuspRadialLength_pos (sourceCuspRadialCoefficient (d i).index (d i).dualPoint)
      thetaBesselScale (sourceCuspRadialScale (d i).index) (d i).heightScale
      thetaBesselScale_pos (sourceCuspRadialScale_pos _) (d i).heightScale_pos
      (d i).multiplier (d i).reflection_radial
      (sourceCuspRadialCoefficient_weighted_summable _ _) (Vstar W) lo hi hlo hVs hV X hX
  have hline (i : ι) : (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, J i t) =
      (d i).smoothedKernel W X :=
    besselSmoothingIntegral_reflected_kernel (G i) sourceCuspRadialLength
      sourceCuspRadialLength_pos (sourceCuspRadialCoefficient (d i).index (d i).dualPoint)
      thetaBesselScale (sourceCuspRadialScale (d i).index) (d i).heightScale
      thetaBesselScale_pos (sourceCuspRadialScale_pos _) (d i).heightScale_pos
      (d i).multiplier (d i).reflection_radial
      (sourceCuspRadialCoefficient_weighted_summable _ _) (Vstar W) lo hi hlo hVs hV X hX
  have hexpand (t : ℝ) :
      besselSmoothingIntegrand F thetaBesselScale (Vstar W) X ((-1 : ℂ) + t * Complex.I) =
        ∑ i, w i * J i t :=
    besselSmoothingIntegrand_finite_sum F G w hF thetaBesselScale (Vstar W) X _
      fun i => d i |>.cuspBarProfile_mellin_entire.1 _
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun i _ => hint i |>.const_mul <| w i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul, ← hline]
  ring

theorem cusp_kernel_sum_congr {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : ι → SourceCuspDatum) (w : ι → ℂ)
    (e : κ → SourceCuspDatum) (z : κ → ℂ)
    (hmult : ∀ n : Eis,
      (∑ i, w i * ShortDraftTrace.breveE (-cuspFrequency n * (d i).point)) =
        ∑ k, z k * ShortDraftTrace.breveE (-cuspFrequency n * (e k).point))
    (W : ℝ → ℂ) (lo hi : ℝ) (hlo : 0 < lo)
    (hsupp : Function.support W ⊆ Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
    (X : ℝ) (hX : 0 < X) :
    (∑ i, w i * (d i).smoothedKernel W X) = ∑ k, z k * (e k).smoothedKernel W X := by
  let F := fun v => ∑ i, w i * cuspBarProfile cubicSourceConjugateFunction (d i).point v
  have hprofile (v : ℝ) (hv : 0 < v) :
      F v = ∑ k, z k * cuspBarProfile cubicSourceConjugateFunction (e k).point v := by
    rw [show F v = ∑ i, w i * cuspBarProfile cubicSourceConjugateFunction (d i).point v from rfl,
      ← finiteConjugateSource_wirtingerBar_sum _ _ v hv,
      ← finiteConjugateSource_wirtingerBar_sum _ _ v hv,
      finiteConjugateSource_wirtingerBar, finiteConjugateSource_wirtingerBar]
    simp_rw [hmult]
  rw [cusp_sum_kernel_integral d w F (fun _ _ => rfl) W lo hi hlo hsupp hW X hX,
    cusp_sum_kernel_integral e z F hprofile W lo hi hlo hsupp hW X hX]

theorem markedCompletedT_of_cusp_multiplier {ι κ : Type*} [Fintype κ]
    (p : ι → Eis) (S : Finset ι) (hp : ∀ i ∈ S, Prime (p i))
    (Ψ : Eis →* ℂ) (hΨ : ∀ x, ‖Ψ x‖ ≤ 1)
    (Q : EisIdeal) (hperiod : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c : Eis) (hc : c ≠ 0) [Fintype <| Eis ⧸ ⟮c⟯]
    (hcQ : ⟮c⟯ ≤ ⟮(9 : Eis)⟯ * (Q * ⟮∏ i ∈ S, p i⟯))
    (d : κ → SourceCuspDatum) (w : κ → ℂ)
    (hmult : ∀ n : Eis, (∑ k, w k * ShortDraftTrace.breveE (-cuspFrequency n * (d k).point)) =
      markedThetaQuotient p S Ψ c (Ideal.Quotient.mk _ n))
    (W : ℝ → ℂ) (hWcompact : HasCompactSupport W)
    (lo hi : ℝ) (hlo : 0 < lo) (hsupp : Function.support W ⊆ Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0 < X) :
    markedCompletedT Ψ W X (∏ i ∈ S, if ⟮p i⟯ ∣ · then 1 else 0) =
      thetaDerivativeScalar⁻¹ * ∑ k, w k * (d k).smoothedKernel W X := by
  rw [markedCompletedT_canonical_reflection p S hp Ψ hΨ Q hperiod c hc hcQ
    W hWcompact lo hi hlo hsupp hW X hX]
  congr 1
  apply cusp_kernel_sum_congr (finiteTwistCusp c hc)
    (finiteAdditiveFourierCoeff (quotientTrace c hc)
      <| markedThetaQuotient p S Ψ c) d w ?_ W lo hi hlo hsupp hW X hX
  intro n
  simp_rw [finiteTwistCusp_point]
  rw [thetaFourierTranslation_inversion c hc, hmult]

end

section
open scoped Classical
open CubicEisenstein ConcreteTraceCRT

noncomputable local instance activeQuotientFintype (P : EisIdeal) [P.IsMaximal] :
    Fintype <| Eis ⧸ P := Fintype.ofFinite _

variable {ι : Type*} [Fintype ι]

variable (p : ι → Eis) [MaximalSpans p] (hp : ∀ i, p i ≠ 0)

section
variable (F : ∀ i, Eis ⧸ ⟮p i⟯ → ℂ)

def localInactiveWeight (A : Finset ι) : ℂ :=
  ∏ i ∈ (Finset.univ : Finset ι) \ A,
    finiteAdditiveFourierCoeff (quotientTrace (p i) <| hp i) (F i) 0

def localActiveWeight
    (A : Finset ι) (v : ∀ i : A, (Eis ⧸ ⟮p i.val⟯)ˣ) : ℂ :=
  ∏ i : A, finiteAdditiveFourierCoeff (quotientTrace (p i.val) <| hp i.val) (F i.val) (v i)

theorem primeFunction_fourier_by_active (n : Eis) :
    (∏ i, F i (Ideal.Quotient.mk _ n)) =
      ∑ A : Finset ι, localInactiveWeight p hp F A *
        ∑ v : ∀ i : A, (Eis ⧸ ⟮p i.val⟯)ˣ,
          localActiveWeight p hp F A v *
            ∏ i : A, quotientTrace (p i.val) (hp i.val)
              ((v i : Eis ⧸ ⟮p i.val⟯) * Ideal.Quotient.mk _ n) := by
  let (i : ι) : Field <| Eis ⧸ ⟮p i⟯ := Ideal.Quotient.field _
  have hpow : (Finset.univ : Finset ι).powerset = (Finset.univ : Finset (Finset ι)) := by
    ext A
    simp
  exact FixedRayActiveSet.fourier_inversion_by_active_set (fun i => Eis ⧸ ⟮p i⟯)
      (fun i => quotientTrace (p i) <| hp i)
      (fun i => GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive (p i) <| hp i) F
      fun i => Ideal.Quotient.mk _ n

end

theorem activeStratum_function_multiplier (hprimary : ∀ i, λ₀ ^ 2 ∣ p i - 1)
    (F : ∀ i, Eis ⧸ ⟮p i⟯ → ℂ)
    {N a0 c0 : Eis} {mode : Bool}
    (D : ∀ A : Finset ι, ControlledStratumArithmetic (fun i : A => p i.val) N a0 c0 mode)
    (hN : (9 : Eis) * c0 ∣ N) (hc0 : c0 ≠ 0)
    (hbase : if mode then λ₀ ^ 2 ∣ a0 - 1 else λ₀ ^ 2 ∣ c0 - 1)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a0 c0 mode) (n : Eis) :
    (∑ A : Finset ι, localInactiveWeight p hp F A *
      ∑ v : ∀ i : A, (Eis ⧸ ⟮p i.val⟯)ˣ,
        localActiveWeight p hp F A v * ShortDraftTrace.breveE (-cuspFrequency n *
          (activeStratumDatum p hp hprimary D hN hc0 hbase s A v).point)) =
      ShortDraftTrace.breveE (-cuspFrequency n * (eisEmbedding a0 / eisEmbedding c0)) *
        ∏ i, F i (Ideal.Quotient.mk _ n) := by
  have hlocal (A : Finset ι) (v : ∀ i : A, (Eis ⧸ ⟮p i.val⟯)ˣ) :
      ShortDraftTrace.breveE (-cuspFrequency n *
        (activeStratumDatum p hp hprimary D hN hc0 hbase s A v).point) =
      ShortDraftTrace.breveE (-cuspFrequency n * (eisEmbedding a0 / eisEmbedding c0)) *
        ∏ i : A, quotientTrace (p i.val) (hp i.val)
          ((v i : Eis ⧸ ⟮p i.val⟯) * Ideal.Quotient.mk _ n) :=
    D A |>.datum_fourier_phase hN
      (primary_finset_product Finset.univ (fun i : A => p i.val) fun i _ => hprimary i.val)
      hbase s (fun i => hp i.val) hc0 v n
  simp_rw [hlocal]
  rw [primeFunction_fourier_by_active p hp F n]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr rfl
  intro v hv
  ring

variable (hprimary : ∀ i, λ₀ ^ 2 ∣ p i - 1) (F : ∀ i, Eis ⧸ ⟮p i⟯ → ℂ) (c : Eis)
  (hc : c ≠ 0) [Fintype <| Eis ⧸ ⟮c⟯]

def fixedActiveFunctionWeight
    (φ : Eis →* ℂ) (t : FixedActiveCuspIndex c p) : ℂ :=
  fixedThetaRowCoeff c hc φ t.1 * localInactiveWeight p hp F t.2.1 *
    localActiveWeight p hp F t.2.1 t.2.2

theorem fixedActiveFunction_multiplier
    (G : ∀ h : Eis ⧸ ⟮c⟯, FixedFourierGeometry c h) (N : Eis)
    (hN : ∀ h, (9 : Eis) * (G h).c0 ∣ N)
    (D : ∀ h : Eis ⧸ ⟮c⟯, ∀ A : Finset ι,
      ControlledStratumArithmetic (fun i : A => p i.val) N (G h).a0 (G h).c0 (G h).mode)
    (Q : EisIdeal) (hcQ : ⟮c⟯ ≤ ⟮(9 : Eis)⟯ * Q)
    (φ : Eis →* ℂ) (hφ : CanonicalCoefficientClass.FactorsModulo Q φ) (n : Eis) :
    (∑ t : FixedActiveCuspIndex c p, fixedActiveFunctionWeight p hp F c hc φ t *
      ShortDraftTrace.breveE (-cuspFrequency n *
        (fixedActiveCuspDatum p hp hprimary c G N hN D t).point)) =
      fixedThetaTwist φ n * ∏ i, F i (Ideal.Quotient.mk _ n) := by
  simp only [FixedActiveCuspIndex, Fintype.sum_sigma, fixedActiveFunctionWeight, fixedActiveCuspDatum]
  rw [← show (∑ h : Eis ⧸ ⟮c⟯, fixedThetaRowCoeff c hc φ h *
      ShortDraftTrace.breveE (-cuspFrequency n * thetaFourierTranslation c h)) = fixedThetaTwist φ n by
    simp only [fixedThetaRowCoeff]
    rw [thetaFourierTranslation_inversion c hc,
      fixedThetaQuotient_mk φ Q hφ c hcQ], Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  calc
    _ = fixedThetaRowCoeff c hc φ h *
        (∑ A : Finset ι, localInactiveWeight p hp F A *
          ∑ v : ∀ i : A, (Eis ⧸ ⟮p i.val⟯)ˣ,
            localActiveWeight p hp F A v * ShortDraftTrace.breveE (-cuspFrequency n *
              (activeStratumDatum p hp hprimary (D h) (hN h) (G h).denominator_ne_zero
                (G h).primary (G h).shape A v).point)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ = _ := by
      rw [activeStratum_function_multiplier p hp hprimary F (D h) (hN h)
        (G h).denominator_ne_zero (G h).primary (G h).shape n, G h |>.point]
      ring

end

section
open scoped Classical
open CompletedGauss CubicEisenstein

noncomputable local instance mixedQuotientFintype (P : EisIdeal) [P.IsMaximal] :
    Fintype <| Eis ⧸ P := Fintype.ofFinite _

variable {ι : Type*} [Fintype ι]

variable (p : ι → Eis)

section
variable [MaximalSpans p] (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (j : ι → ℕ)
  (S : Finset ι)

def unmarkedSexticTwist : Eis →* ℂ where
  toFun n := ∏ i ∈ (Finset.univ : Finset ι) \ S,
    (actualSextic ⟮p i⟯ (hg i) ^ j i) (Ideal.Quotient.mk _ n)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, Finset.prod_mul_distrib]

def mixedPrimeFunction (i : ι) (x : Eis ⧸ ⟮p i⟯) : ℂ :=
  if i ∈ S then zeroMark x else (actualSextic ⟮p i⟯ (hg i) ^ j i) x

theorem unmarkedSexticTwist_norm (n : Eis) :
    ‖unmarkedSexticTwist p hg j S n‖ ≤ 1 := by
  change ‖∏ i ∈ (Finset.univ : Finset ι) \ S,
    (actualSextic ⟮p i⟯ (hg i) ^ j i) (Ideal.Quotient.mk _ n)‖ ≤ 1
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i hi => norm_nonneg _)
    fun i hi => FiniteRayExpansion.norm_char_le_one _ _

theorem unmarkedSexticTwist_periodic :
    CanonicalCoefficientClass.FactorsModulo ⟮∏ i, p i⟯ <| unmarkedSexticTwist p hg j S := by
  intro x y hxy
  change (∏ i ∈ (Finset.univ : Finset ι) \ S, _) = ∏ i ∈ (Finset.univ : Finset ι) \ S, _
  apply Finset.prod_congr rfl
  intro i hi
  rw [show Ideal.Quotient.mk ⟮p i⟯ x = Ideal.Quotient.mk _ y by
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    exact Finset.dvd_prod_of_mem p (Finset.mem_univ i) |>.trans <| Ideal.mem_span_singleton.mp hxy]

theorem mixedPrimeFunction_product (n : Eis) :
    (∏ i, mixedPrimeFunction p hg j S i (Ideal.Quotient.mk _ n)) =
      unmarkedSexticTwist p hg j S n * ∏ i ∈ S, if p i ∣ n then 1 else 0 := by
  rw [← Finset.prod_sdiff <| Finset.subset_univ S]
  rw [show (∏ i ∈ S, mixedPrimeFunction p hg j S i (Ideal.Quotient.mk _ n)) =
      ∏ i ∈ S, if p i ∣ n then (1 : ℂ) else 0 by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [mixedPrimeFunction, hi, ite_true, zeroMark,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [mixedPrimeFunction, Finset.mem_sdiff.mp hi |>.2, ite_false]

end

omit [Fintype ι] in
theorem markedThetaQuotient_mk (S : Finset ι)
    (Ψ : Eis →* ℂ) (Q : EisIdeal) (hΨ : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c : Eis) (hcQ : ⟮c⟯ ≤ ⟮(9 : Eis)⟯ * (Q * ⟮∏ i ∈ S, p i⟯))
    (n : Eis) :
    markedThetaQuotient p S Ψ c (Ideal.Quotient.mk _ n) =
      fixedThetaTwist Ψ n * ∏ i ∈ S, if p i ∣ n then 1 else 0 := by
  unfold markedThetaQuotient
  rw [fixedThetaQuotient_mk Ψ Q hΨ c <| hcQ.trans <| Ideal.mul_mono_right Ideal.mul_le_left]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hp :=
    Finset.dvd_prod_of_mem p hi |>.trans <| Ideal.mem_span_singleton.mp
      <| Ideal.mul_le_right <| Ideal.mul_le_right <| hcQ <| Ideal.Quotient.eq.mp <| Ideal.Quotient.mk_out <| Ideal.Quotient.mk ⟮c⟯ n
  simp only [dvd_iff_dvd_of_dvd_sub hp]

end

section
open scoped Classical ContDiff
open CubicEisenstein

noncomputable local instance activeReflectionQuotientFintype (P : EisIdeal) [P.IsMaximal] :
    Fintype <| Eis ⧸ P := Fintype.ofFinite _

theorem markedCompletedT_fixed_active_strata {ι : Type*} [Fintype ι]
    (p : ι → Eis) [MaximalSpans p]
    (hp : ∀ i, p i ≠ 0) (hprime : ∀ i, Prime <| p i)
    (hprimary : ∀ i, λ₀ ^ 2 ∣ p i - 1)
    (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (j : ι → ℕ) (S : Finset ι)
    (φ : Eis →* ℂ) (hφnorm : ∀ n, ‖φ n‖ ≤ 1)
    (Q : EisIdeal) (hφperiod : CanonicalCoefficientClass.FactorsModulo Q φ)
    (c : Eis) (hc : c ≠ 0) [Fintype <| Eis ⧸ ⟮c⟯]
    (hcQ : ⟮c⟯ ≤ ⟮(9 : Eis)⟯ * Q)
    (G : ∀ h : Eis ⧸ ⟮c⟯, FixedFourierGeometry c h) (N : Eis)
    (hN : ∀ h, (9 : Eis) * (G h).c0 ∣ N)
    (D : ∀ h : Eis ⧸ ⟮c⟯, ∀ A : Finset ι,
      ControlledStratumArithmetic (fun i : A => p i.val) N (G h).a0 (G h).c0 (G h).mode)
    (call : Eis) (hcall : call ≠ 0) [Fintype <| Eis ⧸ ⟮call⟯]
    (hcallQ : ⟮call⟯ ≤ ⟮(9 : Eis)⟯ *
      (Q * ⟮∏ i, p i⟯ * ⟮∏ i ∈ S, p i⟯))
    (W : ℝ → ℂ) (hWcompact : HasCompactSupport W)
    (lo hi : ℝ) (hlo : 0 < lo) (hsupp : Function.support W ⊆ Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0 < X) :
    markedCompletedT (φ * unmarkedSexticTwist p hg j S) W X
      (∏ i ∈ S, if ⟮p i⟯ ∣ · then 1 else 0) =
      thetaDerivativeScalar⁻¹ * ∑ t : FixedActiveCuspIndex c p,
        fixedActiveFunctionWeight p hp (mixedPrimeFunction p hg j S) c hc φ t *
          (fixedActiveCuspDatum p hp hprimary c G N hN D t).smoothedKernel W X := by
  have hnorm (n : Eis) : ‖(φ * unmarkedSexticTwist p hg j S) n‖ ≤ 1 := by
    rw [MonoidHom.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφnorm n) |>.trans
      <| unmarkedSexticTwist_norm p hg j S n
  have hperiod : CanonicalCoefficientClass.FactorsModulo (Q * ⟮∏ i, p i⟯)
      <| φ * unmarkedSexticTwist p hg j S := by
    intro x y hxy
    simp only [MonoidHom.mul_apply]
    rw [hφperiod x y <| Ideal.mul_le_left hxy,
      unmarkedSexticTwist_periodic p hg j S x y <| Ideal.mul_le_right hxy]
  apply markedCompletedT_of_cusp_multiplier p S (fun i _ => hprime i) _ hnorm _ hperiod
    call hcall hcallQ (fixedActiveCuspDatum p hp hprimary c G N hN D)
    (fixedActiveFunctionWeight p hp (mixedPrimeFunction p hg j S) c hc φ) ?_
    W hWcompact lo hi hlo hsupp hW X hX
  intro n
  rw [fixedActiveFunction_multiplier p hp hprimary (mixedPrimeFunction p hg j S)
    c hc G N hN D Q hcQ φ hφperiod,
    markedThetaQuotient_mk p S _ _ hperiod call hcallQ,
    fixedThetaTwist_mul, mixedPrimeFunction_product]
  ring

open CompletedGauss ConcreteTraceCRT CubicKubota CubicJacobiGlobal ShortDraftCusp
open LocalReflectionBrackets

noncomputable local instance controlledField (P : EisIdeal) [P.IsMaximal] :
    Field <| Eis ⧸ P := Ideal.Quotient.field _

noncomputable local instance controlledFintype (P : EisIdeal) [P.IsMaximal] :
    Fintype <| Eis ⧸ P := Fintype.ofFinite _

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a0 c0 : Eis} {mode : Bool}

theorem controlled_phase_product (D : ControlledStratumArithmetic p N a0 c0 mode)
    [MaximalSpans p]
    (hN : (9 : Eis) * c0 ∣ N) (hr : λ₀ ^ 2 ∣ (∏ i, p i) - 1)
    (hbase : if mode then λ₀ ^ 2 ∣ a0 - 1 else λ₀ ^ 2 ∣ c0 - 1)
    (hp : ∀ i, p i ≠ 0) (hc0 : c0 ≠ 0)
    (hcop : CoprimeSpans p)
    (hg : ∀ i, λ₀ ∉ ⟮p i⟯)
    (v : ∀ i, (Eis ⧸ ⟮p i⟯)ˣ) (x : Eis) :
    star (complexCharacter <| D.relativeGamma hN hr hbase v) *
      ShortDraftTrace.breveE (-(eisEmbedding (D.matrix v 1 1) * (eisEmbedding x / eisLam ^ 4)) /
        (eisEmbedding c0 * eisEmbedding (∏ i, p i))) =
    star D.fixedFactor * A4BadPhase c0 hc0 (D.matrix (fun _ => 1) 1 1) D.U x *
      ∏ i, frequencyMultiplier (actualSextic ⟮p i⟯ <| hg i)
        (quotientTrace (p i) <| hp i) (D.sigma i) (D.epsilon i) (Ideal.Quotient.mk _ x) (v i) := by
  have hbad : A4BadPhase c0 hc0 (D.matrix v 1 1) D.U x =
      A4BadPhase c0 hc0 (D.matrix (fun _ => 1) 1 1) D.U x := by
    apply A4BadPhase_eq_of_residue
    convert dvd_mul_of_dvd_left (D.inverse_fixed hN v) D.U using 1 ; ring
  have hlocal := A3_A4_frequency_product p hp hcop hg (D.matrix v 0 0) (D.matrix v 0 1)
    c0 (D.matrix v 1 1) D.U D.w x hc0 (D.determinant v) D.bezout D.sigma D.epsilon
    (fun i => (v i : Eis ⧸ ⟮p i⟯)) (D.frequency_congruence v) D.epsilon_value
  rw [D.relative_character hN hr hbase v, star_mul]
  grind

def fullLocalFourierWeight [MaximalSpans p]
    (hp : ∀ i, p i ≠ 0) (F : ∀ i, Eis ⧸ ⟮p i⟯ → ℂ)
    (v : ∀ i, (Eis ⧸ ⟮p i⟯)ˣ) : ℂ :=
  ∏ i, finiteAdditiveFourierCoeff (quotientTrace (p i) <| hp i) (F i) (v i)

theorem controlled_local_multiplier (D : ControlledStratumArithmetic p N a0 c0 mode)
    [MaximalSpans p]
    (hN : (9 : Eis) * c0 ∣ N) (hr : λ₀ ^ 2 ∣ (∏ i, p i) - 1)
    (hbase : if mode then λ₀ ^ 2 ∣ a0 - 1 else λ₀ ^ 2 ∣ c0 - 1)
    (hp : ∀ i, p i ≠ 0) (hc0 : c0 ≠ 0)
    (hcop : CoprimeSpans p)
    (hg : ∀ i, λ₀ ∉ ⟮p i⟯)
    (F : ∀ i, Eis ⧸ ⟮p i⟯ → ℂ) (x : Eis) :
    (∑ v : ∀ i, (Eis ⧸ ⟮p i⟯)ˣ, fullLocalFourierWeight hp F v *
      star (complexCharacter <| D.relativeGamma hN hr hbase v) *
      ShortDraftTrace.breveE (-(eisEmbedding (D.matrix v 1 1) * (eisEmbedding x / eisLam ^ 4)) /
        (eisEmbedding c0 * eisEmbedding (∏ i, p i)))) =
    star D.fixedFactor * A4BadPhase c0 hc0 (D.matrix (fun _ => 1) 1 1) D.U x *
      ∏ i, ∑ v : (Eis ⧸ ⟮p i⟯)ˣ,
        finiteAdditiveFourierCoeff (quotientTrace (p i) <| hp i) (F i) v *
          frequencyMultiplier (actualSextic ⟮p i⟯ <| hg i)
            (quotientTrace (p i) <| hp i) (D.sigma i) (D.epsilon i) (Ideal.Quotient.mk _ x) v := by
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [mul_assoc, controlled_phase_product D hN hr hbase hp hc0 hcop hg v x]
  simp only [fullLocalFourierWeight, Finset.prod_mul_distrib]
  ring

section
variable [MaximalSpans p] (hp : ∀ i, p i ≠ 0)
  (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (hc : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2) (j : ι → ℕ)
  (hj : ∀ i, j i < 6) (S : Finset ι) (D : ControlledStratumArithmetic p N a0 c0 mode) (i : ι)
  (x : Eis)

def mixedActiveBracket : ℂ :=
  if i ∈ S then
    (rootCard <| Eis ⧸ ⟮p i⟯ : ℂ)⁻¹ *
      tau (actualSextic ⟮p i⟯ <| hg i) (quotientTrace (p i) <| hp i) 2 *
        (((actualSextic ⟮p i⟯ <| hg i) ^ 2)⁻¹)
          ((D.sigma i : Eis ⧸ ⟮p i⟯) * (D.epsilon i : Eis ⧸ ⟮p i⟯) *
            Ideal.Quotient.mk _ x)
  else (((actualSextic ⟮p i⟯ <| hg i)⁻¹) ^ 2) (D.sigma i) *
    phase (actualSextic ⟮p i⟯ <| hg i) (quotientTrace (p i) <| hp i) (j i) (D.epsilon i) *
      bracket (actualSextic ⟮p i⟯ <| hg i) (j i) (Ideal.Quotient.mk _ x)

include hc hj in
theorem mixedActiveBracket_eq_units :
    (∑ v : (Eis ⧸ ⟮p i⟯)ˣ,
      finiteAdditiveFourierCoeff (quotientTrace (p i) <| hp i) (mixedPrimeFunction p hg j S i) v *
        frequencyMultiplier (actualSextic ⟮p i⟯ <| hg i)
          (quotientTrace (p i) <| hp i) (D.sigma i) (D.epsilon i) (Ideal.Quotient.mk _ x) v) =
      mixedActiveBracket hp hg j S D i x := by
  have hh := actual_mixed_frequency_units ⟮p i⟯ (hg i) (hc i)
    (quotientTrace (p i) <| hp i)
    (GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive (p i) <| hp i)
    (decide (i ∈ S)) (j i) (hj i) (D.sigma i) (D.epsilon i) <| Ideal.Quotient.mk _ x
  have hfun : mixedPrimeFunction p hg j S i = fun t =>
      if i ∈ S then zeroMark t else (actualSextic ⟮p i⟯ (hg i) ^ j i) t := rfl
  rw [hfun]
  by_cases hi : i ∈ S
  · simpa only [hi, decide_true, mixedFrequencyRow, mixedPrimeFunction, mixedActiveBracket,
      ite_true, markedFrequencyRow] using hh
  · simpa only [hi, decide_false, mixedFrequencyRow, mixedPrimeFunction, mixedActiveBracket,
      Bool.false_eq_true, ite_false, frequencyRow] using hh

end

theorem controlled_mixed_multiplier (D : ControlledStratumArithmetic p N a0 c0 mode)
    [MaximalSpans p]
    (hN : (9 : Eis) * c0 ∣ N) (hr : λ₀ ^ 2 ∣ (∏ i, p i) - 1)
    (hbase : if mode then λ₀ ^ 2 ∣ a0 - 1 else λ₀ ^ 2 ∣ c0 - 1)
    (hp : ∀ i, p i ≠ 0) (hc0 : c0 ≠ 0)
    (hcop : CoprimeSpans p)
    (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (hc : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
    (j : ι → ℕ) (hj : ∀ i, j i < 6) (S : Finset ι) (x : Eis) :
    (∑ v : ∀ i, (Eis ⧸ ⟮p i⟯)ˣ,
      fullLocalFourierWeight hp (mixedPrimeFunction p hg j S) v *
      star (complexCharacter <| D.relativeGamma hN hr hbase v) *
      ShortDraftTrace.breveE (-(eisEmbedding (D.matrix v 1 1) * (eisEmbedding x / eisLam ^ 4)) /
        (eisEmbedding c0 * eisEmbedding (∏ i, p i)))) =
    star D.fixedFactor * A4BadPhase c0 hc0 (D.matrix (fun _ => 1) 1 1) D.U x *
      ∏ i, mixedActiveBracket hp hg j S D i x := by
  rw [controlled_local_multiplier D hN hr hbase hp hc0 hcop hg]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  apply mixedActiveBracket_eq_units <;> assumption

end

section
open scoped Classical ContDiff MatrixGroups
open CompletedGauss CubicEisenstein CubicKubota CompletedDyadic ShortDraftCusp

noncomputable local instance dualQuotientFintype (P : EisIdeal) [P.IsMaximal] :
    Fintype <| Eis ⧸ P := Fintype.ofFinite _

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a0 c0 : Eis} {mode : Bool}

variable (D : ControlledStratumArithmetic p N a0 c0 mode) [MaximalSpans p]

section
variable (hN : (9 : Eis) * c0 ∣ N) (hr : λ₀ ^ 2 ∣ (∏ i, p i) - 1)
  (hbase : if mode then λ₀ ^ 2 ∣ a0 - 1 else λ₀ ^ 2 ∣ c0 - 1)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a0 c0 mode) (hp : ∀ i, p i ≠ 0)
  (hc0 : c0 ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (j : ι → ℕ) (S : Finset ι) (W : ℝ → ℂ) (X : ℝ)

def mixedSmoothedValue : ℂ :=
  ∑ v : ∀ i, (Eis ⧸ ⟮p i⟯)ˣ,
    fullLocalFourierWeight hp (mixedPrimeFunction p hg j S) v *
      (D.datum hN hr hbase s hp hc0 v).smoothedKernel W X

def mixedReflectedValue : ℂ :=
  fixedRadialCoefficientScalar * s.stratumShapeFactor (c0 * ∏ i, p i) *
    ∑' t : ThetaFullIndex,
      s.amplitude t.1 t.2.1 t.2.2.1.val t.2.2.2.val /
        ((ramifiedScale 1 completedRamifiedStep t.2.1 *
          Real.sqrt 𝒩 t.2.2.1.val * 𝒩 t.2.2.2.val : ℝ) : ℂ) *
      CubicReflectionKernel.paperKernel (Vstar W)
        (X / (27 * sourceCuspScale s.index ^ 2 * 𝒩 ⟮c0 * ∏ i, p i⟯ ^ 2) *
          ramifiedScale 1 completedRamifiedStep t.2.1 ^ 3 *
          𝒩 t.2.2.1.val * 𝒩 t.2.2.2.val ^ 3) *
      (star D.fixedFactor * A4BadPhase c0 hc0 (D.matrix (fun _ => 1) 1 1) D.U
          (sourceCuspPhaseNumerator s.index (s.upper 0 0) <| thetaFullFrequency t) *
        ∏ i, mixedActiveBracket hp hg j S D i
          (sourceCuspPhaseNumerator s.index (s.upper 0 0) <| thetaFullFrequency t))

end

theorem mixed_smoothed_eq_reflected
    (hN : (9 : Eis) * c0 ∣ N) (hr : λ₀ ^ 2 ∣ (∏ i, p i) - 1)
    (hbase : if mode then λ₀ ^ 2 ∣ a0 - 1 else λ₀ ^ 2 ∣ c0 - 1)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a0 c0 mode)
    (hp : ∀ i, p i ≠ 0) (hc0 : c0 ≠ 0)
    (hcop : CoprimeSpans p)
    (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (hc : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
    (j : ι → ℕ) (hj : ∀ i, j i < 6) (S : Finset ι)
    (W : ℝ → ℂ) (lo hi : ℝ) (hlo : 0 < lo) (hsupp : Function.support W ⊆ Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0 < X) :
    mixedSmoothedValue D hN hr hbase s hp hc0 hg j S W X =
      mixedReflectedValue D s hp hc0 hg j S W X := by
  have hden : c0 * (∏ i, p i) ≠ 0 :=
    mul_ne_zero hc0 <| Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  have hmat (v : ∀ i, (Eis ⧸ ⟮p i⟯)ˣ) :=
    D.sourceGamma_mul hN hr hbase v
  have hchar (v : ∀ i, (Eis ⧸ ⟮p i⟯)ˣ) :=
    D.sourceGamma_character hN hr hbase v
  have he := s.sum_smoothedKernel_integral_phase (D.sourceGamma hN hr hbase) _ hden (by
    intro v
    exact congrArg (fun M : SL(2, Eis) => M 1 0) (hmat v) |>.trans <| D.denominator v)
    (fullLocalFourierWeight hp <| mixedPrimeFunction p hg j S) W lo hi hlo hsupp hW X hX
  change mixedSmoothedValue D hN hr hbase s hp hc0 hg j S W X = _ at he
  rw [he]
  unfold mixedReflectedValue
  apply congrArg (fixedRadialCoefficientScalar * s.stratumShapeFactor (c0 * ∏ i, p i) * ·)
  apply tsum_congr
  intro t
  congr 1
  simpa only [hchar, hmat, map_mul] using
    controlled_mixed_multiplier D hN hr hbase hp hc0 hcop hg hc j hj S
      <| sourceCuspPhaseNumerator s.index (s.upper 0 0) <| thetaFullFrequency t

end
open scoped Classical
open CompletedGauss CubicEisenstein LocalReflectionBrackets

noncomputable local instance markedPhaseFintype (P : EisIdeal) [P.IsMaximal] :
    Fintype <| Eis ⧸ P := Fintype.ofFinite _

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a0 c0 : Eis} {mode : Bool}

def markedActiveExponent (S : Finset ι) (j : ι → ℕ) (i : ι) : ℕ := if i ∈ S then 0 else j i

variable [MaximalSpans p]

section
variable (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (j : ι → ℕ) (S : Finset ι)
  (D : ControlledStratumArithmetic p N a0 c0 mode)

theorem mixedActiveBracket_eq_signed (i : ι) (x : Eis) :
    mixedActiveBracket hp hg j S D i x = (if i ∈ S then (-1 : ℂ) else 1) *
      ((((actualSextic ⟮p i⟯ <| hg i)⁻¹) ^ 2) (D.sigma i) *
        phase (actualSextic ⟮p i⟯ <| hg i) (quotientTrace (p i) <| hp i)
          (markedActiveExponent S j i) (D.epsilon i) *
        bracket (actualSextic ⟮p i⟯ <| hg i) (markedActiveExponent S j i)
          (Ideal.Quotient.mk _ x)) := by
  by_cases hi : i ∈ S
  · simp only [mixedActiveBracket, markedActiveExponent, hi,
      phase, bracket, show (0 : ℕ) ≠ 4 by decide, ↓reduceIte, inv_pow, map_mul]
    ring
  · simp only [mixedActiveBracket, markedActiveExponent, hi, ite_false, one_mul]

theorem mixedActiveBracket_product (x : Eis) :
    (∏ i, mixedActiveBracket hp hg j S D i x) =
      (-1 : ℂ) ^ S.card * D.bracketProduct hp hg (markedActiveExponent S j) x := by
  simp_rw [mixedActiveBracket_eq_signed]
  rw [Finset.prod_mul_distrib]
  rw [show (∏ i : ι, if i ∈ S then (-1 : ℂ) else 1) = (-1 : ℂ) ^ S.card by
    rw [Finset.prod_ite]
    simp]
  rfl

end

theorem mixed_model_coefficient (D : ControlledStratumArithmetic p N a0 c0 mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a0 c0 mode)
    (hp : ∀ i, p i ≠ 0) (hc0 : c0 ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯)
    (j : ι → ℕ) (S : Finset ι) (u : Eisˣ) (m : ℕ) (I J : EisIdeal) :
    s.amplitude u m I J *
      (star D.fixedFactor * ShortDraftCusp.A4BadPhase c0 hc0
        (D.matrix (fun _ => 1) 1 1) D.U (s.modelDualNumerator u m I J)) *
      (∏ i, mixedActiveBracket hp hg j S D i (s.modelDualNumerator u m I J)) =
    (-1 : ℂ) ^ S.card * D.modelRowPhase s hp hg (markedActiveExponent S j) u m *
      ∑ e : ι → Fin 3,
        fixedCuspArrayWithPhase s.index u
          (s.reflectionStaticPhase c0 hc0
            (Ideal.Quotient.mk _ <| -(D.matrix (fun _ => 1) 1 1) * D.U)
            (s.modelDualNumerator u) u) m I J *
        reflectedBranch (spans p) hg (markedActiveExponent S j) e
          (primaryGenerator I) (primaryGenerator J) := by
  rw [mixedActiveBracket_product]
  exact Eq.trans (by ring)
    ((congrArg ((-1 : ℂ) ^ S.card * ·)
        <| D.model_coefficient s hp hc0 hg (markedActiveExponent S j) u m I J).trans
          (mul_assoc _ _ _).symm)

end OAI.SevenEighths.InverseMoment
