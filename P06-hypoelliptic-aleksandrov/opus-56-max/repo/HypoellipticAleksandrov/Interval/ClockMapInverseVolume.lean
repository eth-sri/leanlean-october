module

public import HypoellipticAleksandrov.Green.BorelKineticBoundaryNonempty
public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Occupation.GreenPhase
public import HypoellipticAleksandrov.Green.GreenArith
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Green.AeEnormLeOfSetIntegralEnormLe
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Occupation.KilledSlabFourierDensityBound
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import HypoellipticAleksandrov.Autonomous.IntervalExtensionCovariance
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Interval.IntervalBallSubsetOfDistance
public import HypoellipticAleksandrov.Maximum.TruncLe
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import HypoellipticAleksandrov.Autonomous.ClockMapVelocityLine
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace KineticAleksandrovChallenge

/-- The inverse-time weight combines with the killed slab power exactly. -/
theorem lintegral_inv_killed_power (δ k : ℝ) (A : ℝ≥0∞) :
    (∫⁻ T in Ioi 0, ENNReal.ofReal T⁻¹ *
      (A * ENNReal.ofReal (T ^ δ * Real.exp (-k * T)))) =
    A * ∫⁻ T in Ioi 0, ENNReal.ofReal
      (T ^ (δ - 1) * Real.exp (-k * T)) := by
  have hm : Measurable (fun T : ℝ => ENNReal.ofReal
      (T ^ (δ - 1) * Real.exp (-k * T))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const _).mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_id)))
  rw [← lintegral_const_mul A hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  have ht : T ^ (δ - 1) = T⁻¹ * T ^ δ := by
    rw [Real.rpow_sub hT, Real.rpow_one]
    field_simp
  rw [ht, ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hT.le)
    (Real.rpow_nonneg hT.le _)), ENNReal.ofReal_mul (inv_nonneg.mpr hT.le),
    ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
  ring

/-- Logarithmic averaging over all positive times, obtained by increasing finite horizons. -/
theorem log_mul_measure_univ_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {h : X → ℝ} (hh : Measurable h)
    (hpos : ∀ x, 0 < h x) :
    ENNReal.ofReal (Real.log 2) * ν univ ≤
      ∫⁻ T in Ioi 0, ENNReal.ofReal T⁻¹ * ν {x | T < h x ∧ h x < 2 * T} := by
  have hm : Monotone (fun S => {x | h x < S}) := fun S R hSR x hx => hx.trans_le hSR
  have hu : (⋃ S , {x | h x < S}) = univ := by
    ext x
    simp
    exact ⟨h x + 1, by linarith⟩
  rw [← hu, hm.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun S => (log_mul_measure_le ν hh hpos S).trans ?_
  exact lintegral_mono_set (fun T hT => hT.1)

/-- Killed local bounds imply the global norm, with no finite horizon factor. -/
theorem killed_green_norm_bound {d : ℕ} (G : GreenCarrier d → ℝ≥0∞)
    (hGm : Measurable G) (A δ k q : ℝ) (M : ℝ≥0∞) (hq : 0 < q)
    (hslab : ∀ T , 0 < T →
      ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue d ≤
        ENNReal.ofReal A * M ^ q *
          ENNReal.ofReal (T ^ δ * Real.exp (-k * T))) :
    eLpNorm G (ENNReal.ofReal q) (greenLebesgue d) ≤
      killedGreenConstant A δ k q * M := by
  let ν := (greenLebesgue d).withDensity (fun p => G p ^ q)
  have hν : ∀ T , 0 < T → ν (slabSet T) ≤
      ENNReal.ofReal A * M ^ q *
        ENNReal.ofReal (T ^ δ * Real.exp (-k * T)) := by
    intro T hT
    rw [withDensity_apply _ (measurableSet_slabSet T)]
    grind
  have hint : ENNReal.ofReal (Real.log 2) * ν univ ≤
      (ENNReal.ofReal A * M ^ q) * (∫⁻ T in Ioi 0, ENNReal.ofReal
        (T ^ (δ - 1) * Real.exp (-k * T))) := by
    refine (log_mul_measure_univ_le ν
    (measurable_subtype_coe.comp measurable_fst) (fun p => p.1.2.1)).trans ?_
    rw [← lintegral_inv_killed_power]
    exact setLIntegral_mono' measurableSet_Ioi fun T hT => mul_le_mul_right (hν T hT) _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    hGm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  simp only [enorm_eq_self]
  have hmass : (∫⁻ p, G p ^ q ∂greenLebesgue d) = ν univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hmass]
  refine (ENNReal.rpow_le_rpow ((ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne' ENNReal.ofReal_ne_top).mp hint) (by positivity)).trans (le_of_eq ?_)
  unfold killedGreenConstant
  rw [show (ENNReal.ofReal (Real.log 2))⁻¹ *
      ((ENNReal.ofReal A * M ^ q) * (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal
        (T ^ (δ - 1) * Real.exp (-k * T)))) =
      (ENNReal.ofReal A * (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal
        (T ^ (δ - 1) * Real.exp (-k * T))) *
        (ENNReal.ofReal (Real.log 2))⁻¹) * M ^ q by ring]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- The interval Green theorem: uniform density norm and finite infinite-horizon mass. -/
theorem interval_green_density
    (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hlength : 0 < length)
    (q : ℝ) (hq : 1 < q) (hq2 : q < 3 / 2) :
    ∃ C , 0 < C ∧
    ∀ a c (_hac : a < c) B b,
    SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
    ∀ hJ
      S
      K,
    RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    c - a = length → ∀ σ,
    ∀ μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)), IsGreenMeasure K σ ⊤ μ Γ →
    ∃ G , Measurable G ∧
      Γ = (greenLebesgue 1).withDensity G ∧
      eLpNorm G (ENNReal.ofReal q) (greenLebesgue 1) ≤ ENNReal.ofReal C * μ univ ∧
      Γ univ < ⊤ := by
  -- Uniform infinite-horizon interval density and norm, obtained from killed slabs.
  have hq1 : 0 < q - 1 := by linarith
  have hqd : q < 1 + 1 / (1 : ℕ) := by norm_num; linarith
  obtain ⟨Co, hoc⟩ := intervalExtension_occupation lam Lam hlam hlamLam
  obtain ⟨Cd, kd, hCd, hkd, hdec⟩ := intervalExtension_fourier_decay
    lam Lam m Lb length hlam hlamLam hm hmLb hlength
  obtain ⟨_, hmass⟩ := interval_green_finite_mass lam Lam m Lb length hlam hlength
  let A : ℝ := slabConstant 1 q (slabConstant' 1 Co Cd kd)
  let k := kd / 2 * 1 * (q - 1)
  have hk : 0 < k := by positivity
  let N := killedGreenConstant A (3 - 2 * q) k q
  -- The averaging constant is finite.
  have hN : N ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    apply ENNReal.mul_ne_top
    · -- The killed power moment is finite whenever its exponent at zero is integrable.
      have killed_power_moment_finite : (∫⁻ T in Ioi 0, ENNReal.ofReal
            (T ^ ((3 - 2 * q) - 1) * Real.exp (-k * T))) < ⊤ := by
        have hi : IntegrableOn (fun T => T ^ ((3 - 2 * q) - 1) * Real.exp (-k * T)) (Ioi 0) := by
          simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
            (p := 1) (by linarith) (by norm_num) hk
        rw [← ofReal_integral_eq_lintegral_ofReal hi]
        · simp
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with T hT
          exact mul_nonneg (Real.rpow_nonneg hT.le _) (Real.exp_pos _).le
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (killed_power_moment_finite).ne
    · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
        (Real.log_pos one_lt_two)).ne'
  refine ⟨N.toReal + 1, by positivity, fun a c hac B b hs hJ S K hr hlen σ μ _ Γ hΓ => ?_⟩
  have hM : μ.map (intervalStateInclusion σ) univ = μ univ := by
    rw [Measure.map_apply (measurable_intervalStateInclusion σ) MeasurableSet.univ, preimage_univ]
  have hloc T : ∃ G , 0 < T → Measurable G ∧
      Γ.restrict (slabSet T) = ((greenLebesgue 1).restrict (slabSet T)).withDensity G ∧
      ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue 1 ≤ ENNReal.ofReal A * μ univ ^ q *
        ENNReal.ofReal (T ^ (3 - 2 * q) * Real.exp (-k * T)) := by
    by_cases hT : 0 < T
    · have hΓw := intervalExtension_isGreenMeasure hJ K σ μ Γ hΓ
      obtain ⟨G, h1, h2, h3⟩ := slab_density_of_fourier_marginals _ _ _ σ _ Γ hΓw hq hqd hT
        (slabFourierBounds_of_decay (κ := 1) one_pos _ (intervalExtension_covariance hJ K
          (interval_evolution_clauses hac B b hs hJ S K hr).2.2)
          (intervalExtension_composition hJ K hr.2.2.2) Co (hoc m Lb hm hmLb a c hac B b hs hJ S K hr)
          hCd hkd (fun σ τ h => hdec a c hac B b hs hJ S K hr hlen σ τ h.le) σ _ Γ hΓw hT)
      rw [hM, show (1 : ℝ) - 2 * (1 : ℕ) * (q - 1) = 3 - 2 * q by push_cast; ring] at h3
      exact ⟨G, fun _ => ⟨h1, h2, by simpa only [A, ENNReal.ofReal_coe_nnreal] using h3⟩⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose Gl hGl using hloc
  obtain ⟨G, hGm, hGE, hGae⟩ := exists_global_density K σ μ Γ hΓ Gl
    (fun T hT => (hGl T hT).1) (fun T hT => (hGl T hT).2.1)
  refine ⟨G, hGm, hGE, (killed_green_norm_bound G hGm A (3 - 2 * q) k q (μ univ) (by linarith)
    fun T hT => (lintegral_congr_ae ((hGae T hT).mono fun p hp => by rw [hp])).trans_le
      (hGl T hT).2.2).trans (mul_le_mul' ?_ le_rfl), (hmass a c hac B b hs hJ S K hr hlen σ μ Γ hΓ).2⟩
  exact (ENNReal.ofReal_toReal hN).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- The native-to-physical product coordinate map preserves the literal kinetic volume. -/
theorem poleDensityPhysical_volumePreserving :
    MeasurePreserving poleDensityPhysicalHomeomorph volume volume := by
  have hp : MeasurePreserving (KineticPoint.equivProd 1).symm volume volume :=
    ⟨KineticPoint.measurable_equivProd_symm 1, rfl⟩
  exact hp.comp ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap)

/-- The Green Lebesgue reference maps to the literal positive-time physical Lebesgue restriction. -/
theorem poleDensityElapsed_map_volume :
    (greenLebesgue 1).map (elapsedPhysicalPoint 0) =
      volume.restrict {p | 0 < p.time} := by
  have heq : elapsedPhysicalPoint 0 (R := ⊤) = poleDensityPhysicalHomeomorph ∘
      Prod.map Subtype.val id := by
    funext q
    apply (KineticPoint.equivProd 1).injective
    change (0 + q.1.1, q.2.2, q.2.1) = (q.1.1, q.2.2, q.2.1)
    simp
  have ht : (elapsedVolume ⊤).map Subtype.val =
      volume.restrict (Ioi 0) := by
    have h := map_comap_subtype_coe (measurableSet_elapsedTime ⊤) volume
    aesop

  rw [heq, greenLebesgue, ← Measure.map_map poleDensityPhysicalHomeomorph.continuous.measurable
    (measurable_subtype_coe.prodMap measurable_id), ← Measure.map_prod_map _ _
      measurable_subtype_coe measurable_id, ht, Measure.map_id,
    Measure.restrict_prod_eq_prod_univ]
  have hpre : poleDensityPhysicalHomeomorph ⁻¹' {p | 0 < p.time} =
      Ioi 0 ×ˢ univ := by
    aesop
  exact (congrArg (fun s =>
    (volume.restrict s).map poleDensityPhysicalHomeomorph) hpre).symm.trans
      ((poleDensityPhysicalHomeomorph.measurableEmbedding.restrict_map
    volume {p | 0 < p.time}).symm.trans (congrArg (fun μ => μ.restrict {p | 0 < p.time})
        poleDensityPhysical_volumePreserving.map_eq))

/-- The extension equals the native density at every genuine elapsed point. -/
theorem poleDensityExtend_apply (G : GreenCarrier 1 → ℝ≥0∞) (q : GreenCarrier 1) :
    poleDensityExtend G (elapsedPhysicalPoint 0 q) = G q :=
  poleDensityElapsed_measurableEmbedding.injective.extend_apply _ _ _

/-- Positive physical time is the exact range of the normalized Green carrier embedding. -/
theorem poleDensityElapsed_range :
    range (elapsedPhysicalPoint 0 (R := ⊤)) = {p | 0 < p.time} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change 0 < 0 + q.1.1
    simpa using q.1.2.1
  · intro hp
    refine ⟨(⟨p.time, hp, ENNReal.ofReal_lt_top⟩, p.velocity, p.position), ?_⟩
    ext i <;> simp [elapsedPhysicalPoint]

/-- The physical zero extension has support only at strictly positive physical clock times. -/
theorem poleDensityExtend_support (G : GreenCarrier 1 → ℝ≥0∞) :
    Function.support (poleDensityExtend G) ⊆ {p | 0 < p.time} := by
  intro p hp
  by_contra ht
  apply hp
  exact Function.extend_apply' _ _ _ (fun h => ht (poleDensityElapsed_range ▸ h))

/-- The actual normalized physical Green has a uniformly bounded measurable real density.
Only ellipticity and the exponent enter the constant; the three classical inputs are explicit. -/
theorem clockGreen_real_density
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
      (he : e.velocity 0 ∈ c.active), ∃ F : Point → ℝ,
      Measurable F ∧ (∀ p, 0 ≤ F p) ∧
      clockGreen A c e he = volume.withDensity (fun p => ENNReal.ofReal (F p)) ∧
      eLpNorm F (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C := by
  -- The landed interval theorem gives a uniform density for the actual normalized clock Green.
  -- The constant depends only on ellipticity and the exponent, not on the clock or coefficient jets.
  obtain ⟨C, hC, hc⟩ : ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) c e
        he,
        ∃ G , Measurable G ∧
          clockNativeGreen A c e he = (greenLebesgue 1).withDensity G ∧
          eLpNorm G (ENNReal.ofReal q) (greenLebesgue 1) ≤ ENNReal.ofReal C ∧
          clockNativeGreen A c e he univ < ⊤ := by
    obtain ⟨C, hC, hc⟩ := interval_green_density
      (3 * lam / 5) (3 * Lam) (9 / 25) 9 (3 / 2)
      (by positivity) (by linarith) (by norm_num) (by norm_num) (by norm_num) q hq hq2
    refine ⟨C, hC, ?_⟩
    intro A c e he
    obtain ⟨G, hm, hd, hn, hf⟩ := @hc (-3 / 4) (3 / 4) (by norm_num)
      (c.extendedCoefficient lam A.a e) c.extendedVectorDrift
      (c.extended_sourceSetting A e)
      (intervalDomain_measurable clockNormalizedInterval)
      (clockEvolution A c e).1
      (clockEvolution A c e).2
      (clockEvolution_spec A c e) (by norm_num) 0
      (Measure.dirac (clockInitialState c e he)) isFiniteMeasure_dirac
      (clockNativeGreen A c e he)
      (clockNativeGreen_spec A c e he)
    exact ⟨G, hm, hd, hn.trans (le_of_eq ((congrArg (fun x => ENNReal.ofReal C * x) (Measure.dirac_apply_of_mem (mem_univ _))).trans
      (mul_one _))), hf⟩
  refine ⟨C, hC, ?_⟩
  intro A c e he
  obtain ⟨G, hm, hd, hn, -⟩ := hc A c e he
  -- Mapping a native density through the actual elapsed embedding yields its physical extension.
  have hphysical : clockGreen A c e he =
      volume.withDensity (poleDensityExtend G) :=
    (congrArg (fun μ : Measure (GreenCarrier 1) => μ.map (elapsedPhysicalPoint 0)) hd).trans
      (by
          have hmap : ((greenLebesgue 1).withDensity G).map (elapsedPhysicalPoint 0) =
              ((greenLebesgue 1).map (elapsedPhysicalPoint 0)).withDensity (poleDensityExtend G) := by
            apply Measure.ext
            intro S hS
            rw [poleDensityElapsed_measurableEmbedding.map_apply,
              withDensity_apply _ (poleDensityElapsed_measurableEmbedding.measurable hS),
              withDensity_apply _ hS,
              setLIntegral_map hS (poleDensityExtend_measurable hm)
                poleDensityElapsed_measurableEmbedding.measurable]
            apply lintegral_congr
            intro q
            exact (poleDensityExtend_apply G q).symm
          have hres : (volume.restrict {p | 0 < p.time}).withDensity
              (poleDensityExtend G) = volume.withDensity (poleDensityExtend G) := by
            apply Measure.ext
            intro S hS
            rw [withDensity_apply _ hS, withDensity_apply _ hS,
              Measure.restrict_restrict hS]
            rw [← lintegral_indicator hS, ← lintegral_indicator
              (hS.inter (isOpen_lt continuous_const continuous_time).measurableSet)]
            have hi : (S ∩ {p | 0 < p.time}).indicator (poleDensityExtend G) =
                S.indicator (poleDensityExtend G) := by
              funext p
              by_cases hp : p ∈ S
              · by_cases ht : 0 < p.time
                · simp_all
                · have hz : poleDensityExtend G p = 0 := by
                    by_contra hn
                    exact ht (poleDensityExtend_support G hn)
                  simp_all
              simp_all
            grind

          exact hmap.trans ((congrArg (fun μ => μ.withDensity (poleDensityExtend G))
            poleDensityElapsed_map_volume).trans hres))
  -- Exact zero extension preserves the full ambient physical Lebesgue norm.
  have hnorm : eLpNorm (poleDensityExtend G) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal C := ((eLpNorm_restrict_eq_of_support_subset
            (poleDensityExtend_measurable hm).aestronglyMeasurable (poleDensityExtend_support G)).symm.trans ((congrArg (fun μ : Measure Point =>
            eLpNorm (poleDensityExtend G) (ENNReal.ofReal q) μ) poleDensityElapsed_map_volume).symm.trans
              ((poleDensityElapsed_measurableEmbedding.eLpNorm_map_measure
              ).trans (congrArg (fun f =>
                eLpNorm f (ENNReal.ofReal q) (greenLebesgue 1)) (funext (poleDensityExtend_apply G)))))).le.trans hn
  obtain ⟨F, hFm, hFn, hFd, hFN, hFLp⟩ := real_density_of_eLpNorm_bound volume
    (clockGreen A c e he) (poleDensityExtend G)
    (poleDensityExtend_measurable hm) hphysical q C (by linarith) hC.le hnorm
  refine ⟨F, hFm, hFn, hFd, ?_⟩
  exact (ENNReal.ofReal_toReal hFLp.eLpNorm_ne_top).symm.le.trans
    (ENNReal.ofReal_le_ofReal hFN)

/-- The actual matrix of the inverse clock's linear part. -/
def Clock.inverseMatrix (c : Clock) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c.r ^ 2, -(c.r ^ 3 / c.vbar), 0;
    c.vbar * c.r ^ 2, 0, 0;
    0, 0, c.r]

/-- The inverse clock written on native scalar coordinates. -/
def Clock.inverseCoordinates (c : Clock) (e : Point) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  scalarCoordinates (c.inverse e (scalarPoint q))

/-- Its linear part plus its physical starting-point translation is exactly the inverse clock. -/
theorem Clock.inverseCoordinates_eq (c : Clock) (e : Point) (q : Fin 3 → ℝ) :
    c.inverseCoordinates e q = c.inverseMatrix.mulVec q + ![e.time, e.position 0, c.vbar] := by
  ext i
  fin_cases i <;>
    simp [Clock.inverseCoordinates, Clock.inverseMatrix, Clock.inverse,
      scalarCoordinates, scalarPoint, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The coordinate reconstruction is an inverse in the other direction as well. -/
theorem scalarCoordinates_point (p : Fin 3 → ℝ) : scalarCoordinates (scalarPoint p) = p := by
  ext i
  fin_cases i <;> rfl

/-- The literal scalar-coordinate measurable equivalence. -/
def scalarMeasurableEquiv : Point ≃ᵐ (Fin 3 → ℝ) where
  toFun := scalarCoordinates
  invFun := scalarPoint
  left_inv := scalarPoint_coordinates
  right_inv := scalarCoordinates_point
  measurable_toFun := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact continuous_time.measurable
    · exact (continuous_apply 0 |>.comp continuous_position).measurable
    · exact (continuous_apply 0 |>.comp continuous_velocity).measurable
  measurable_invFun := by
    change Measurable ((KineticPoint.equivProd 1).symm ∘
      fun p : Fin 3 → ℝ => (p 0, (fun _ => p 1, fun _ => p 2)))
    exact (KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_pi_apply 0).prodMk
        ((Measurable.of_eval fun _ => measurable_pi_apply 1).prodMk
          (Measurable.of_eval fun _ => measurable_pi_apply 2)))

/-- The inverse clock determinant is positive and equals the source factor `r^6`. -/
theorem Clock.det_inverseMatrix (c : Clock) : c.inverseMatrix.det = c.r ^ 6 := by
  simp [Clock.inverseMatrix, Matrix.det_fin_three]
  field_simp [c.nonzero]

/-- In scalar coordinates, the inverse clock pushes volume to `r^(-6)` times volume. -/
theorem Clock.map_inverseCoordinates_volume (c : Clock) (e : Point) :
    Measure.map (c.inverseCoordinates e) volume =
      ENNReal.ofReal ((c.r ^ 6)⁻¹) • volume := by
  have hdet : c.inverseMatrix.det ≠ 0 := by
    rw [c.det_inverseMatrix]
    exact pow_ne_zero _ (ne_of_gt c.positive)
  have heq : c.inverseCoordinates e =
      (fun p => p + ![e.time, e.position 0, c.vbar]) ∘
        Matrix.toLin' c.inverseMatrix := by
    funext q
    exact c.inverseCoordinates_eq e q
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop),
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, map_add_right_eq_self]
  -- The absolute Jacobian of the inverse is exactly the source normalization.
  rw [abs_inv, (by rw [c.det_inverseMatrix, abs_of_nonneg (pow_nonneg c.positive.le 6)] : |c.inverseMatrix.det| = c.r ^ 6)]

/-- The scalar coordinates preserve the source product volume without any factor. -/
theorem scalarCoordinates_volumePreserving :
    MeasurePreserving scalarMeasurableEquiv volume volume := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm.comp (((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ => ℝ)).symm).comp (((MeasurePreserving.id volume).prod (volumePreserving_vecOneEquivReal.prod
    volumePreserving_vecOneEquivReal)).comp (KineticPoint.measurePreserving_equivProd 1)))
  aesop

/-- The inverse clock rescales the actual kinetic volume, not a replacement measure. -/
theorem Clock.map_inverse_volume (c : Clock) (e : Point) :
    Measure.map (c.inverse e) volume = ENNReal.ofReal ((c.r ^ 6)⁻¹) •
      volume := by
  have heq : c.inverse e = scalarPoint ∘ c.inverseCoordinates e ∘ scalarCoordinates := by
    rfl
  have hc : Measurable scalarCoordinates := scalarMeasurableEquiv.measurable
  have hp : Measurable scalarPoint := scalarMeasurableEquiv.symm.measurable
  have hi : Measurable (c.inverseCoordinates e) := by
    rw [funext (c.inverseCoordinates_eq e)]
    fun_prop
  have hm : Measure.map scalarCoordinates volume = volume :=
    scalarCoordinates_volumePreserving.map_eq
  rw [heq, ← Measure.map_map hp (hi.comp hc), ← Measure.map_map hi hc,
    hm, c.map_inverseCoordinates_volume,
    Measure.map_smul _ hp.aemeasurable]
  exact congrArg (fun m => ENNReal.ofReal ((c.r ^ 6)⁻¹) • m) scalarCoordinates_volumePreserving.symm.map_eq

end KineticAleksandrovChallenge
