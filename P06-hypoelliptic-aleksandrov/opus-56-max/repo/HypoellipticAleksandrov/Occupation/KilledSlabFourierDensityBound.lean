module

public import HypoellipticAleksandrov.Decay.FourierKernelComposition
public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Occupation.VariationLeRemainderAddOfCancellation
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Decay.InfinityBarrier
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.Linarith
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import HypoellipticAleksandrov.Interval.IntervalBallSubsetOfDistance
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.IntervalExtensionCovariance
public import HypoellipticAleksandrov.Green.BorelKineticBoundaryNonempty
public import HypoellipticAleksandrov.Green.AeEnormLeOfSetIntegralEnormLe
public import HypoellipticAleksandrov.Occupation.GreenPhase

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory MatrixOrder Topology NNReal

namespace KineticAleksandrovChallenge

theorem scaledDrift_apply {d : ℕ} (b : Vec d → Vec d) (v₀ : Vec d) (r : {r : ℝ // 0 < r}) (Y : Vec d) :
    scaledDrift b v₀ r Y = r.1⁻¹ • (b (v₀ + r.1 • Y) - b v₀) := rfl

/-- The affine rescaling of the drift has the shifted derivative. -/
theorem fderiv_scaledDrift {d : ℕ} (b : Vec d → Vec d) (v₀ : Vec d) (r : {r : ℝ // 0 < r}) (Y : Vec d) :
    fderiv ℝ (scaledDrift b v₀ r) Y = fderiv ℝ b (v₀ + r.1 • Y) := by
  have hr := r.2.ne'
  by_cases hb : DifferentiableAt ℝ b (v₀ + r.1 • Y)
  · have hA :=
      ((hasFDerivAt_id (𝕜 := ℝ) Y).const_smul r.1).const_add v₀
    have h1 := ((hb.hasFDerivAt.comp Y hA).sub_const (b v₀)).const_smul r.1⁻¹
    have h2 : (r.1⁻¹ • ((fderiv ℝ b (v₀ + r.1 • Y)).comp
        (r.1 • ContinuousLinearMap.id ℝ (Vec d)))) = fderiv ℝ b (v₀ + r.1 • Y) := by
      ext v
      simp [smul_smul, hr]
    rw [h2] at h1
    exact h1.fderiv
  · have hnd : ¬ DifferentiableAt ℝ (scaledDrift b v₀ r) Y := by
      intro hd
      apply hb
      have hA : DifferentiableAt ℝ (fun y => r.1⁻¹ • (y - v₀)) (v₀ + r.1 • Y) := by
        fun_prop
      have hpt : r.1⁻¹ • ((v₀ + r.1 • Y) - v₀) = Y := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]
      have hd' : DifferentiableAt ℝ (scaledDrift b v₀ r) (r.1⁻¹ • ((v₀ + r.1 • Y) - v₀)) := by
        rw [hpt]
        exact hd
      have hcomp := ((hd'.comp (v₀ + r.1 • Y) hA).const_smul r.1).add_const (b v₀)
      have hfun : b = fun y => r.1 • ((scaledDrift b v₀ r ∘ fun y => r.1⁻¹ • (y - v₀)) y) +
          b v₀ := by
        funext y
        simp only [Function.comp_apply, scaledDrift_apply, smul_smul, smul_sub,
          mul_inv_cancel₀ hr, one_smul, add_sub_cancel, sub_add_cancel]
      convert hcomp using 1
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hb]

/-- Source setting and all constants are preserved under interval scaling. -/
theorem scaled_interval_setting (lam Lam m Lb a c σ₀ : ℝ) (hac : a < c)
    (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hs : SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b)
    (v₀ : Vec 1) (r : {r // 0 < r}) :
    SourceSetting lam Lam m Lb (scaledDomain (oneDimensionalAxisBox a c) v₀ r)
      (scaledCoefficient B σ₀ v₀ r) (scaledDrift b v₀ r) := by
  rw [scaledDomain_interval]
  -- Smoothness of the drift is preserved.
  -- Assemble the source interval setting from exactly its coefficient and transport data.
  -- Both transport bounds are unchanged (`D b_r (Y) = D b (v_* + r Y)`).
  exact ⟨(scaledCoefficient_sectionTwo lam Lam B hs.1 σ₀ v₀ r), (by
          have hA : ContDiff ℝ (⊤ : ℕ∞) (fun y => v₀ + r.1 • y) := by fun_prop
          have h1 := (hs.2.1.comp hA).sub (contDiff_const (c := b v₀))
          exact h1.const_smul r.1⁻¹), hs.2.2.1, hs.2.2.2.1, (⟨(by
                  intro Y Y'
                  have hr := r.2.ne'
                  have hsub : scaledDrift b v₀ r Y - scaledDrift b v₀ r Y' =
                      r.1⁻¹ • (b (v₀ + r.1 • Y) - b (v₀ + r.1 • Y')) := by
                    rw [scaledDrift_apply, scaledDrift_apply]
                    module
                  have harg : (v₀ + r.1 • Y) - (v₀ + r.1 • Y') = r.1 • (Y - Y') := by module
                  rw [hsub, vecEuclideanNorm_smul, abs_of_pos (inv_pos.2 r.2)]
                  have h1 := hs.2.2.2.2.1.1 (v₀ + r.1 • Y) (v₀ + r.1 • Y')
                  rw [harg, vecEuclideanNorm_smul, abs_of_pos r.2] at h1
                  calc r.1⁻¹ * vecEuclideanNorm (b (v₀ + r.1 • Y) - b (v₀ + r.1 • Y'))
                      ≤ r.1⁻¹ * (Lb * (r.1 * vecEuclideanNorm (Y - Y'))) := by
                        gcongr
                        exact inv_nonneg.2 r.2.le
                    _ = Lb * vecEuclideanNorm (Y - Y') := by field_simp), (by
                  intro Y ξ hξ
                  rw [fderiv_scaledDrift]
                  exact hs.2.2.2.2.1.2 _ ξ hξ)⟩), (Or.inr ⟨rfl, ((a - v₀ 0) / ↑r), ((c - v₀ 0) / ↑r), (scaled_interval_endpoints hac v₀ r), rfl⟩)⟩

/-- Fourier affine image and exact total-variation equality on the rescaled interval. -/
theorem realizes_ofRadius_interval_fourier_tv (a c σ₀ : ℝ) (hac : a < c)
    (v₀ z₀ : Vec 1) (b : Vec 1 → Vec 1) (r : {r // 0 < r})
    {B : CoefficientField 1}
    {S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary}
    {K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary}
    (hreal : RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary
      (measurableSet_of_isAdmissibleEvolutionDomain (interval_admissible hac))
      (zIndependentCoefficient B) b S K)
    {S' : TerminalOperatorFamily (scaledDomain (oneDimensionalAxisBox a c) v₀ r)
      stationary}
    {K' : MovingFiberKernel (scaledDomain (oneDimensionalAxisBox a c) v₀ r) stationary}
    (hreal' : RealizesTerminalEvolution (scaledDomain (oneDimensionalAxisBox a c) v₀ r)
      stationary (measurableSet_of_isAdmissibleEvolutionDomain
        (scaled_interval_admissible hac v₀ r))
      (zIndependentCoefficient (scaledCoefficient B σ₀ v₀ r)) (scaledDrift b v₀ r) S' K')
    (q' : EvolutionQuery (scaledDomain (oneDimensionalAxisBox a c) v₀ r) stationary)
    (ξ : Vec 1) (ν ν' : ComplexMeasure (Vec 1))
    (hν : IsFourierProjection K (KineticAffineScaling.queryMap
      (mapsDomain_interval a c σ₀ v₀ z₀ b r) q') ξ ν)
    (hν' : IsFourierProjection K' q' (r.1 ^ 3 • ξ) ν') :
    (∀ E , MeasurableSet E →
      ν E = Complex.exp (-Complex.I *
        (r.1 ^ 2 * (q'.1.2.1 - q'.1.1) * vecDot ξ (b v₀) : ℝ)) *
        ν' ((fun Y => v₀ + r.1 • Y) ⁻¹' E)) ∧
      totalVariationNorm ν = totalVariationNorm ν' := by
  have hreal'' : RealizesTerminalEvolution (scaledDomain (oneDimensionalAxisBox a c) v₀ r)
      stationary (measurableSet_of_isAdmissibleEvolutionDomain
        (scaled_interval_admissible hac v₀ r))
      ((KineticAffineScaling.ofRadius σ₀ v₀ z₀ b r).coefficient (zIndependentCoefficient B))
      ((KineticAffineScaling.ofRadius σ₀ v₀ z₀ b r).drift b) S' K' := by
    rw [KineticAffineScaling.ofRadius_coefficient, KineticAffineScaling.ofRadius_drift]
    exact hreal'
  exact KineticAffineScaling.realizes_fourier_tv _ (interval_admissible hac)
    (zeroCurve_piecewiseC1 1) (scaled_interval_admissible hac v₀ r)
    hreal hreal'' q' ξ ν ν' hν hν'

/-- Real bounds for the two factors imply a real product bound for composition. -/
theorem interval_composition_real_bound {a c F G : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary hJ K)
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hhead : TV (intervalFourierKernel K σ r hσr ξ v) ≤ F)
    (htail : ∀ w ,
      TV (intervalFourierKernel K r τ hrτ ξ w) ≤ G) :
    TV (intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v) ≤ F * G := by
  have hfinite :=
    fun s t hst w => ne_of_lt
      ((intervalFourierKernel_totalVariation_le_one K s t hst ξ w).trans_lt
        ENNReal.one_lt_top)
  have hhead' : totalVariationNorm (intervalFourierKernel K σ r hσr ξ v) ≤
      ENNReal.ofReal F := by
    rw [← ENNReal.ofReal_toReal (hfinite σ r hσr v)]
    exact ENNReal.ofReal_le_ofReal hhead
  have htail' : (⨆ w ,
      totalVariationNorm (intervalFourierKernel K r τ hrτ ξ w)) ≤ ENNReal.ofReal G := by
    apply iSup_le
    intro w
    rw [← ENNReal.ofReal_toReal (hfinite r τ hrτ w)]
    exact ENNReal.ofReal_le_ofReal (htail w)
  simpa [ENNReal.toReal_ofReal hF,
    ENNReal.toReal_ofReal hG] using ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ((intervalFourierKernel_totalVariation_composition K hJ hcomp hcov
    σ r τ hσr hrτ ξ v).trans (mul_le_mul' hhead' htail'))

/-- The case-I decay estimate, conditional only on Hörmander's theorem and Lieberman's Theorem 5.14.
-/
theorem interval_fourier_decay
    (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hlength : 0 < length) :
    ∃ C k , 0 < C ∧ 0 < k ∧
      ∀ a c (_hac : a < c) B b,
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ hJ
      S
      K,
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ σ τ hστ v ξ
      hv
      ν,
      IsFourierProjection K (movingQuery σ τ hστ v 0 hv) ξ ν →
      TV ν ≤ C * Real.exp (-k * (τ - σ) *
        (1 + vecEuclideanNorm ξ ^ (2 / 3 : ℝ))) := by
  -- The frequency decay constants depend only on the structural source bounds.
  obtain ⟨C₁, k₁, hC₁, hk₁, hfreq⟩ : ∃ C k , 0 < C ∧ 0 < k ∧
        ∀ a c (_hac : a < c) B b,
        SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
        ∀ hJ
        S
        K,
        RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
          (zIndependentCoefficient B) b S K →
        ∀ σ τ hστ ξ
        v,
        TV (intervalFourierKernel K σ τ hστ ξ v) ≤
          C * Real.exp (-k * (τ - σ) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ)) := by
    -- Arbitrary nonzero frequencies conditions on their kinetic time scale.
    obtain ⟨L, δ, hL, hδ, hδ1, hsteps⟩ : ∃ L δ , 0 < L ∧ 0 < δ ∧ δ < 1 ∧
          ∀ a c (_hac : a < c) B b,
          SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
          ∀ hJ
          S
          K,
          RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
            (zIndependentCoefficient B) b S K →
          ∀ ξ, ξ ≠ 0 → ∀ σ v,
          ∀ ht,
          TV (intervalFourierKernel K σ
            (σ + L * vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))) ht ξ v) ≤ 1 - δ := by
      -- Case-I unit blocks have constants depending only on the source bounds.
      obtain ⟨L, δ, hL, hδ, hδ1, hunit⟩ : ∃ L δ , 0 < L ∧ 0 < δ ∧ δ < 1 ∧
            ∀ a c (_hac : a < c) B b,
            SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
            ∀ hJ
            S
            K,
            RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
              (zIndependentCoefficient B) b S K →
            ∀ ξ, vecNormSq ξ = 1 →
            ∀ σ v
            hv
            hL ν,
            IsFourierProjection K (movingQuery σ (σ + L) hL v 0 hv) ξ ν → TV ν ≤ 1 - δ := by
        obtain ⟨δ₁, hδ₁, -, hi⟩ := interior_block 1 le_rfl lam Lam m Lb
          hlam hlamLam hm hmLb
        have ht : 0 < blockTime m Lb := by
          unfold blockTime
          have h := blockL0_pos hm
          positivity
        have hR : 0 < blockOuter Lb := by
          unfold blockOuter
          have h := blockRho_pos (hm.trans_le hmLb)
          positivity
        let δ₂ := 1 - intervalHeat lam (blockTime m Lb) (blockOuter Lb)
        have hδ₂ : 0 < δ₂ := sub_pos.mpr (intervalErf_lt_one (div_nonneg hR.le (by positivity)))
        let δ := min δ₁ (min δ₂ (1 / 2))
        refine ⟨blockTime m Lb, δ, ht, lt_min hδ₁ (lt_min hδ₂ (by norm_num)),
          (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)), ?_⟩
        intro a c hac B b hs hJ S K hr ξ hξ σ v hv hL ν hν
        obtain ⟨hmono, hpar, _hcov⟩ := interval_evolution_clauses hac B b hs hJ S K hr
        by_cases hfit : euclideanBall v (blockOuter Lb) ⊆ oneDimensionalAxisBox a c
        · exact (hi _ B b hs hJ S K hr hmono hpar ξ hξ σ v hv hfit hL ν hν).trans
            (sub_le_sub_left (min_le_left _ _) 1)
        · have hb : min (v 0 - a) (c - v 0) ≤ blockOuter Lb := by
            by_contra hn
            exact hfit (interval_ball_subset_of_distance hR v (lt_of_not_ge hn))
          -- The length-independent boundary branch of the unit block.
          have hbound := by
            have ht : 0 < blockTime m Lb := by
              unfold blockTime
              have h := blockL0_pos hs.2.2.1
              positivity
            have hkill := interval_killing hac B b hs hJ S K hr
              σ (σ + blockTime m Lb) (lt_add_of_pos_right σ ht) v hv
            have hnorm : σ + blockTime m Lb - σ = blockTime m Lb := by ring
            rw [hnorm] at hkill
            exact (interval_fourier_tv_le_mass hJ K B (interval_evolution_clauses hac B b hs hJ S K hr).2.1 σ (σ + blockTime m Lb) hL
              v 0 ξ hv ν hν).trans (hkill.trans (intervalHeat_mono_distance hs.1.1 ht hb))
          have hδle : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
          linarith
      refine ⟨L, δ, hL, hδ, hδ1, ?_⟩
      intro a c hac B b hs hJ S K hr ξ hξ σ v ht
      obtain ⟨hrpos, hr2, hrunit⟩ := frequency_radius_identities hξ
      let r : {r : ℝ // 0 < r} := ⟨vecEuclideanNorm ξ ^ (-(1 / 3)), hrpos⟩
      let D := scaledDomain (oneDimensionalAxisBox a c) v.1 r
      let hmap := mapsDomain_interval a c σ v.1 0 b r
      let hDr := measurableSet_of_isAdmissibleEvolutionDomain (scaled_interval_admissible hac v.1 r)
      let K' := KineticAffineScaling.pushKernel hmap K
      let S' := fiberOperator K' hDr
      -- The rescaled interval realization is the affine pushforward of the original realization.
      have hr' := by
        have h := KineticAffineScaling.realizes_pushKernel
          (mapsDomain_interval a c σ v.1 0 b r)
          (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac)) continuous_const
          (measurableSet_of_isAdmissibleEvolutionDomain (scaled_interval_admissible hac v.1 r)) hr
        rwa [KineticAffineScaling.ofRadius_coefficient, KineticAffineScaling.ofRadius_drift] at h
      have hs' := scaled_interval_setting lam Lam m Lb a c σ hac B b hs v.1 r
      have hv' : 0 ∈ movingDomain D stationary 0 := by
        rw [movingDomain_stationary]
        change v.1 + r.1 • 0 ∈ oneDimensionalAxisBox a c
        simpa using v.2
      let q' := movingQuery 0 L hL.le 0 0 hv'
      let ν' := fourierProjection K' q' (r.1 ^ 3 • ξ)
      have hν' := fourierProjection_spec K' q' (r.1 ^ 3 • ξ)
      have hunit' := hunit ((a - v.1 0) / r.1) ((c - v.1 0) / r.1)
        (scaled_interval_endpoints hac v.1 r) (scaledCoefficient B σ v.1 r) (scaledDrift b v.1 r)
      rw [← scaledDomain_interval a c v.1 r] at hunit'
      have hνunit : IsFourierProjection K' (movingQuery 0 (0 + L)
          (by simpa using hL.le) 0 0 hv') (r.1 ^ 3 • ξ) ν' := by
        simpa using hν'
      have hbound := hunit' hs' hDr S' K' hr' (r.1 ^ 3 • ξ) hrunit
        0 0 hv' (by simpa using hL.le) ν' hνunit
      let ν := intervalFourierKernel K σ
        (σ + L * vecEuclideanNorm ξ ^ (-(2 / 3))) ht ξ v
      have hquery : KineticAffineScaling.queryMap hmap q' =
          movingQuery σ (σ + L * vecEuclideanNorm ξ ^ (-(2 / 3))) ht v.1 0
            (by simpa using v.2) := by
        apply Subtype.ext
        change (σ + r.1 ^ 2 * 0, σ + r.1 ^ 2 * L,
          v.1 + r.1 • 0, 0 +
            (r.1 ^ 2 * 0) • b v.1 + r.1 ^ 3 • 0) =
          (σ, σ + L * vecEuclideanNorm ξ ^ (-(2 / 3)), v.1, 0)
        simp
        have hr2' := hr2
        rw [hr2', mul_comm L]
      have hν : IsFourierProjection K (KineticAffineScaling.queryMap hmap q') ξ ν := by
        rw [hquery]
        exact intervalFourierKernel_spec K _ _ ht ξ v
      have htv := (realizes_ofRadius_interval_fourier_tv a c σ hac v.1 0 b r hr hr'
        q' ξ ν ν' hν hν').2
      change (totalVariationNorm ν).toReal ≤ 1 - δ
      rw [htv]
      exact hbound
    have hq := sub_pos.mpr hδ1
    obtain ⟨hC, hk⟩ := decay_constants hδ hδ1 hL
    refine ⟨(1 - δ)⁻¹, -Real.log (1 - δ) / L, zero_lt_one.trans_le hC, hk, ?_⟩
    intro a c hac B b hs hJ S K hr σ τ hστ ξ v
    by_cases hξ : ξ = 0
    · subst ξ
      have htv := intervalFourierKernel_totalVariation_le_one K σ τ hστ 0 v
      have hr := ENNReal.toReal_mono ENNReal.one_ne_top htv
      simp at hr
      simpa only [vecEuclideanNorm, vecNormSq, vecDot, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, Real.sqrt_zero,
        Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero,
        Real.exp_zero, mul_one] using hr.trans hC
    · have hN := frequency_norm_pos hξ
      let N := vecEuclideanNorm ξ ^ (2 / 3 : ℝ)
      have hNp : 0 < N := Real.rpow_pos_of_pos hN _
      let T := L * vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))
      have hTdef : T = L / N := by
        dsimp [T, N]
        rw [Real.rpow_neg hN.le]
        rfl
      have hT : 0 < T := by rw [hTdef]; exact div_pos hL hNp
      have hc := (interval_evolution_clauses hac B b hs hJ S K hr).2.2
      have hb := interval_exponential_of_blocks K hJ hr.2.2.2 hc hT hq
        (by linarith only [hδ]) ξ
        (fun s w => hsteps a c hac B b hs hJ S K hr ξ hξ s w
          (le_add_of_nonneg_right hT.le)) σ τ hστ v
      have he : -(-Real.log (1 - δ) / T) * (τ - σ) =
          -(-Real.log (1 - δ) / L) * (τ - σ) * N := by
        rw [hTdef]
        field_simp
      rw [he] at hb
      exact hb
  obtain ⟨C₂, k₂, hC₂, hk₂, hkill⟩ := interval_fourier_killing_decay
    lam Lam m Lb length hlam hlength
  let k := min k₁ k₂ / 2
  have hk : 0 < k := div_pos (lt_min hk₁ hk₂) (by norm_num)
  refine ⟨C₁ * C₂, k, mul_pos hC₁ hC₂, hk, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ τ hστ v ξ hv ν hν
  let w : oneDimensionalAxisBox a c :=
    ⟨v, by simpa using hv⟩
  have heq : ν = intervalFourierKernel K σ τ hστ ξ w := by
    apply VectorMeasure.ext
    intro E hE
    exact (hν E hE).trans ((intervalFourierKernel_spec K σ τ hστ ξ w E hE).symm)
  rw [heq]
  let r := (σ + τ) / 2
  have hσr : σ ≤ r := by dsimp [r]; linarith only [hστ]
  have hrτ : r ≤ τ := by dsimp [r]; linarith only [hστ]
  have hc := (interval_evolution_clauses hac B b hs hJ S K hr).2.2
  have hb := interval_composition_real_bound K hJ hr.2.2.2 hc σ r τ hσr hrτ ξ w
    (mul_pos hC₁ (Real.exp_pos _)).le (mul_pos hC₂ (Real.exp_pos _)).le
    (hfreq a c hac B b hs hJ S K hr σ r hσr ξ w)
    (hkill a c hac B b hs hJ S K hr hlen r τ hrτ ξ)
  have hexp : -k₁ * (r - σ) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ) +
      -k₂ * (τ - r) ≤ -k * (τ - σ) *
        (1 + vecEuclideanNorm ξ ^ (2 / 3 : ℝ)) := by
    have hN : 0 ≤ vecEuclideanNorm ξ ^ (2 / 3 : ℝ) := Real.rpow_nonneg
      (by exact Real.sqrt_nonneg _) _
    have htime := sub_nonneg.mpr hστ
    have h1 := mul_le_mul_of_nonneg_right (min_le_left k₁ k₂)
      (mul_nonneg htime hN)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right k₁ k₂) htime
    dsimp only [r, k]
    nlinarith only [h1, h2]
  have hmul :
      (C₁ * Real.exp (-k₁ * (r - σ) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ))) *
        (C₂ * Real.exp (-k₂ * (τ - r))) =
      (C₁ * C₂) * Real.exp (-k₁ * (r - σ) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ) +
        -k₂ * (τ - r)) := by rw [Real.exp_add]; ring
  rw [hmul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
    (mul_pos hC₁ hC₂).le)

/-- Interior Fourier measures of the carrier adapter are exactly the interval Fourier measures. -/
theorem intervalExtension_fourier_inside {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1) (v : oneDimensionalAxisBox a c) :
    fourierKernel (intervalExtension hJ K) σ τ hστ ξ v.1 =
      intervalFourierKernel K σ τ hστ ξ v := by
  have he : (intervalExtension hJ K).master (wholeSpaceQuery σ τ hστ v.1 0) =
      K.master (movingQuery σ τ hστ v.1 0
        (by simp)) := by
    change intervalExtensionMaster hJ K (intervalQueryInclusion
      (movingQuery σ τ hστ v.1 0
        (by simpa only [movingDomain_stationary] using v.2))) = _
    exact intervalExtensionMaster_inside hJ K _
  apply VectorMeasure.ext
  intro E hE
  rw [fourierKernel_spec _ _ _ _ _ _ E hE,
    intervalFourierKernel_spec _ _ _ _ _ _ E hE, he]
  rfl

/-- The uniform interval killing and frequency decay also hold for the carrier adapter. -/
theorem intervalExtension_fourier_decay
    (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hlength : 0 < length) :
    ∃ C k , 0 < C ∧ 0 < k ∧
    ∀ a c (_hac : a < c) B b,
    SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
    ∀ hJ
      S
      K,
    RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    c - a = length → ∀ σ τ hστ ξ v,
    totalVariationNorm (fourierKernel (intervalExtension hJ K) σ τ hστ ξ v) ≤
      ENNReal.ofReal (C * Real.exp (-k * (τ - σ) *
        (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) := by
  obtain ⟨C, k, hC, hk, hdec⟩ := interval_fourier_decay lam Lam m Lb length
    hlam hlamLam hm hmLb hlength
  refine ⟨C, k, hC, hk, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ τ hστ ξ v
  by_cases hv : v ∈ oneDimensionalAxisBox a c
  · rw [intervalExtension_fourier_inside hJ K σ τ hστ ξ ⟨v, hv⟩]
    rw [← ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top
          (intervalFourierKernel_totalVariation_le_one K σ τ hστ ξ ⟨v, hv⟩))]
    exact ENNReal.ofReal_le_ofReal (hdec a c hac B b hs hJ S K hr hlen σ τ hστ v ξ
      (by simpa using hv) _
      (intervalFourierKernel_spec K σ τ hστ ξ ⟨v, hv⟩))
  · -- Exterior Fourier measures of the carrier adapter vanish.
    have intervalExtension_fourier_outside : fourierKernel (intervalExtension hJ K) σ τ hστ ξ v = 0 := by
      have he : (intervalExtension hJ K).master (wholeSpaceQuery σ τ hστ v 0) = 0 :=
        intervalExtensionMaster_outside hJ K _ hv
      apply VectorMeasure.ext
      intro E hE
      rw [fourierKernel_spec _ _ _ _ _ _ E hE, he]
      simp
    rw [intervalExtension_fourier_outside]
    simp [totalVariationNorm, Pi.zero_apply]

end KineticAleksandrovChallenge
