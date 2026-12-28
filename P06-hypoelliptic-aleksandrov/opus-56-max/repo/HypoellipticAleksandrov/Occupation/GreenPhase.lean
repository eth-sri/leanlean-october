module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.ElapsedQuery
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.Prod
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import HypoellipticAleksandrov.Occupation.VariationLeRemainderAddOfCancellation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Decay.FourierKernelComposition
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Semiring
public import HypoellipticAleksandrov.Holder.CenteredCylinderEventuallySubsetOpen
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory NNReal Topology MatrixOrder

namespace KineticAleksandrovChallenge

/-- Source Green action, with elapsed time and (v,z) kept in that order. -/
def IsGreenMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞)
    (μ : Measure (EvolutionState Ω γ σ₀))
    (Γ : Measure (ElapsedTime S × EvolutionAmbientState d)) : Prop :=
  ∀ F , Measurable F →
    (∫⁻ q, F q ∂Γ) =
      ∫⁻ p, ∫⁻ τ, ∫⁻ w, F (τ, w) ∂K.master (elapsedQuery σ₀ p τ)
        ∂elapsedVolume S ∂μ

/-- The exponent `δ_q = 1 - 2d(q-1)`. -/
def greenDelta (d : ℕ) (q : ℝ) : ℝ := 1 - 2 * d * (q - 1)

/-- The decay profile `exp(-c |ζ|^{2/3})` (Euclidean norm), as an `ℝ≥0∞`-valued function. -/
def decayProfile (d : ℕ) (c : ℝ) (ζ : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c * vecEuclideanNorm ζ ^ ((2 : ℝ) / 3))))

/-- The Gauss-type constant `∫ exp(-c|ζ|^{2/3}) dζ` of the frequency integral. -/
def slabFreqConstant (d : ℕ) (c : ℝ) : ℝ := (∫⁻ ζ, decayProfile d c ζ).toReal

/-- The structural constant `K₁(γ) = 2^{β_γ} (1 + C)(1 + (2π)^{-d} A_{c/2})`. -/
def slabK1 (d : ℕ) (Cdec cdec γ : ℝ) : ℝ :=
  2 ^ slabBeta d γ * (1 + Cdec) *
    (1 + ((2 * Real.pi) ^ d)⁻¹ * slabFreqConstant d (cdec / 2))

/-- The constants `C_γ` of Lemma 5.1: `C_γ^{occ} · K₁(γ)`. -/
def slabConstant' (d : ℕ) (Cocc : ℝ → ℝ) (Cdec cdec : ℝ) (γ : ℝ) : ℝ≥0 :=
  Real.toNNReal (Cocc γ * slabK1 d Cdec cdec γ)

/-- The master kernel of any realization of the rescaled problem, in the pushforward form
`K̂'.master q' = (K.master (Φ q')).map (Φ_{τ'})⁻¹`. -/
theorem KineticAffineScaling.realizes_master_eq_map {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ')
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hΩ' : IsAdmissibleEvolutionDomain Ω')
    {B : FullKineticCoefficient d} {b : Vec d → Vec d}
    {S : TerminalOperatorFamily Ω γ} {K : MovingFiberKernel Ω γ}
    (hreal : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S K)
    {S' : TerminalOperatorFamily Ω' γ'} {K' : MovingFiberKernel Ω' γ'}
    (hreal' : RealizesTerminalEvolution Ω' γ'
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ') (Φ.coefficient B) (Φ.drift b) S' K')
    (q : EvolutionQuery Ω' γ') :
    K'.master q = (K.master (queryMap h q)).map (Φ.ambientEquiv q.1.2.1).symm := by
  rw [(realizes_unique_pushKernel h hΩ hγ hΩ' hreal hreal')]
  exact pushKernel_master_apply h K q

/-- **Translation covariance from the realization.** -/
theorem isTranslationCovariant_of_realizes {d : ℕ} (B : CoefficientField d)
    (S : TerminalOperatorFamily (wholeSpace d) (fun _ => 0))
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => 0)
      MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K) :
    IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K := by
  intro σ τ hστ h0 p
  let r1 : {r : ℝ // 0 < r} := ⟨1, one_pos⟩
  let Φ := KineticAffineScaling.ofRadius 0 0 h0 (identityDrift d) r1
  have hmaps : Φ.MapsDomain (wholeSpace d) (fun _ => (0 : Vec d)) (wholeSpace d)
      (fun _ => (0 : Vec d)) := KineticAffineScaling.mapsDomain_wholeSpace Φ
  have hB : scaledCoefficient B 0 0 r1 = B := by
    funext t Y
    simp [scaledCoefficient, r1]
  have hreal' : RealizesTerminalEvolution (wholeSpace d) (fun _ => 0)
      (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d))
      (Φ.coefficient (zIndependentCoefficient B)) (Φ.drift (identityDrift d)) S K := by
    rw [KineticAffineScaling.ofRadius_coefficient, KineticAffineScaling.ofRadius_drift,
      scaledDrift_identity, hB]
    exact hreal
  set q' := evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ p with hq'
  have hqm : KineticAffineScaling.queryMap hmaps q' =
      evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ
        (evolutionStateShift (wholeSpace d) (fun _ => 0) σ h0 p) := by
    apply Subtype.ext
    simp [KineticAffineScaling.queryMap, KineticAffineScaling.rawQuery, KineticAffineScaling.time,
      KineticAffineScaling.position, KineticAffineScaling.transport, Φ,
      KineticAffineScaling.ofRadius,
      r1, hq', evolutionQueryOfState, evolutionStateShift, evolutionAmbientStateShift,
      identityDrift, add_comm]
  have hM : Measure.map (evolutionAmbientStateShift h0) (K.master q') =
      K.master (evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ
        (evolutionStateShift (wholeSpace d) (fun _ => 0) σ h0 p)) := by
    rw [(KineticAffineScaling.realizes_master_eq_map hmaps
      (wholeSpace_admissible d) (zeroCurve_piecewiseC1 d) (wholeSpace_admissible d) hreal hreal') q', hqm, Measure.map_map (measurable_evolutionAmbientStateShift h0)
      (Φ.ambientEquiv _).symm.measurable]
    have hid : evolutionAmbientStateShift h0 ∘ (Φ.ambientEquiv (q'.1.2.1)).symm = id := by
      funext x
      simp [evolutionAmbientStateShift, KineticAffineScaling.positionInv,
        KineticAffineScaling.transportInv, Φ, KineticAffineScaling.ofRadius, r1, identityDrift]
    rw [hid, Measure.map_id]
  have hU : MeasurableSet (wholeSpace d) := MeasurableSet.univ
  -- pass from master measures to fibre kernels
  have hemb := MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet (γ := fun _ => (0 : Vec d)) hU τ)
  rw [← hemb.comap_map (Measure.map (evolutionStateShift (wholeSpace d) (fun _ => 0) τ h0)
      (K.fiberKernel hU σ τ hστ p)),
    ← hemb.comap_map (K.fiberKernel hU σ τ hστ
      (evolutionStateShift (wholeSpace d) (fun _ => 0) σ h0 p))]
  congr 1
  rw [Measure.map_map measurable_subtype_coe (measurable_evolutionStateShift _ _ _ _),
    K.map_fiberKernel_eq_master hU σ τ hστ _]
  have hc : ((↑) : EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) τ →
      EvolutionAmbientState d) ∘ evolutionStateShift (wholeSpace d) (fun _ => 0) τ h0 =
      evolutionAmbientStateShift h0 ∘ ((↑) : EvolutionState (wholeSpace d)
        (fun _ => (0 : Vec d)) τ → EvolutionAmbientState d) := rfl
  rw [hc, ← Measure.map_map (measurable_evolutionAmbientStateShift h0) measurable_subtype_coe,
    K.map_fiberKernel_eq_master hU σ τ hστ p]
  exact hM

/-- The slab `(T,2T) × ℝ^d × ℝ^d` inside the Green carrier. -/
def slabSet {d : ℕ} (T : ℝ) : Set (GreenCarrier d) := Prod.fst ⁻¹' slabTimeSet T

/-- Set-wise Green mass controls slabs and infinite-horizon local mass. -/
theorem greenMeasure_timeMarginal_le {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ]
    (Γ : Measure (ElapsedTime S × EvolutionAmbientState d))
    (hΓ : IsGreenMeasure K σ₀ S μ Γ) (A : Set (ElapsedTime S))
    (hA : MeasurableSet A) : Γ (Prod.fst ⁻¹' A) ≤ μ univ * elapsedVolume S A := by
  have hpre : MeasurableSet ((Prod.fst : ElapsedTime S × EvolutionAmbientState d →
      ElapsedTime S) ⁻¹' A) := measurable_fst hA
  rw [← lintegral_indicator_one hpre]
  rw [hΓ ((Prod.fst ⁻¹' A).indicator 1) (measurable_one.indicator hpre)]
  calc
    _ ≤ ∫⁻ p, ∫⁻ τ, A.indicator (fun _ => 1) τ ∂elapsedVolume S ∂μ := by
      apply lintegral_mono
      intro p
      apply lintegral_mono
      intro τ
      by_cases ht : τ ∈ A
      · simp
        simpa [ht, lintegral_one] using K.mass_le_one (elapsedQuery σ₀ p τ)
      simp_all
    _ = μ univ * elapsedVolume S A := by
      have he : (∫⁻ τ, A.indicator (fun _ => (1 : ℝ≥0∞)) τ ∂elapsedVolume S) =
          elapsedVolume S A := lintegral_indicator_one hA
      rw [he, lintegral_const]
      ring

lemma measurableSet_slabTimeSet (T : ℝ) : MeasurableSet (slabTimeSet T) := by
  have h : slabTimeSet T = (Subtype.val : ElapsedTime ⊤ → ℝ) ⁻¹' Set.Ioo T (2 * T) := by
    ext τ; simp [slabTimeSet]
  rw [h]
  exact measurable_subtype_coe measurableSet_Ioo

/-- The slab has elapsed Lebesgue measure `T`. -/
lemma elapsedVolume_slabTimeSet {T : ℝ} (hT : 0 < T) :
    elapsedVolume ⊤ (slabTimeSet T) = ENNReal.ofReal T := by
  rw [elapsedVolume_apply _ _]
  have : (Subtype.val : ElapsedTime ⊤ → ℝ) '' slabTimeSet T = Set.Ioo T (2 * T) := by
    ext t
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact hτ
    · intro ht
      exact ⟨⟨t, by linarith [ht.1], ENNReal.ofReal_lt_top⟩, ht, rfl⟩
  rw [this, Real.volume_Ioo]
  congr 1
  ring

/-- A Green measure has mass at most `M T` on the slab `(T, 2T)`. -/
lemma green_slab_le {d : ℕ} {γ : ℝ → Vec d} {Ω : Set (Vec d)}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (μ : Measure (EvolutionState Ω γ σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d))
    (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ) {T : ℝ} (hT : 0 < T) :
    Γ (slabSet T) ≤ μ univ * ENNReal.ofReal T := by
  have := greenMeasure_timeMarginal_le K σ₀ ⊤ μ Γ hΓ (slabTimeSet T)
    (measurableSet_slabTimeSet T)
  rwa [elapsedVolume_slabTimeSet hT] at this

/-- The decay profile is Lebesgue integrable: `∫ exp(-c |ζ|^{2/3}) dζ < ∞`. -/
theorem lintegral_decayProfile_lt_top {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ζ, decayProfile d c ζ < ⊤ := by
  have : Nontrivial (Vec d) := ⟨⟨0, 1, fun h => by simpa using congrFun h ⟨0, hd⟩⟩⟩
  have hint : Integrable (fun ζ : Vec d => Real.exp (-(c * ‖ζ‖ ^ ((2 : ℝ) / 3)))) := by
    refine (integrable_fun_norm_addHaar volume
      (f := fun y : ℝ => Real.exp (-(c * y ^ ((2 : ℝ) / 3))))).2 ?_
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ) / 3) (s := (d : ℝ) - 1)
       (by simp_all) (by norm_num) hc).congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp
    rw [← Real.rpow_natCast, Nat.cast_sub hd]
    simp
  have hle : ∀ ζ , decayProfile d c ζ ≤
      ENNReal.ofReal (Real.exp (-(c * ‖ζ‖ ^ ((2 : ℝ) / 3)))) := by
    intro ζ
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 := norm_le_vecEuclideanNorm ζ
    gcongr
  exact (lintegral_mono hle).trans_lt hint.lintegral_lt_top

lemma measurable_decayProfile (d : ℕ) (c : ℝ) : Measurable (decayProfile d c) := by
  have h : Measurable (fun ζ : Vec d => vecEuclideanNorm ζ) := by
    unfold vecEuclideanNorm vecNormSq vecDot
    fun_prop
  unfold decayProfile
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_const.mul (h.pow_const _))).neg))

/-- **Scaling `ζ = T^{3/2} ξ`.** -/
theorem lintegral_decayProfile_scaling (d : ℕ) (c T : ℝ) (hT : 0 < T) :
    ∫⁻ ξ : Vec d,
        ENNReal.ofReal (Real.exp (-(c * T * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) =
      ENNReal.ofReal (T ^ (-(3 * (d : ℝ) / 2))) * ∫⁻ ζ, decayProfile d c ζ := by
  set a : ℝ := T ^ ((3 : ℝ) / 2) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hT _
  have hfun : ∀ ξ : Vec d,
      ENNReal.ofReal (Real.exp (-(c * T * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) =
        decayProfile d c (a • ξ) := by
    intro ξ
    unfold decayProfile
    rw [vecEuclideanNorm_smul, abs_of_pos ha0, Real.mul_rpow ha0.le
      (vecEuclideanNorm_nonneg ξ), ha, ← Real.rpow_mul hT.le]
    norm_num
    ring_nf
  simp_rw [hfun]
  rw [← lintegral_map (measurable_decayProfile d c) (measurable_const_smul a), Measure.map_addHaar_smul volume ha0.ne', lintegral_smul_measure]
  congr 1
  simp [abs_pow, abs_of_pos ha0]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, ← Real.rpow_neg hT.le]
  congr 1
  ring

/-- The time-shifted real-line image of a slab point: `(τ, w) ↦ (τ - s, w)`. -/
def slabShift (d : ℕ) (s : ℝ) (y : SlabBase d) : ℝ × Vec d := (y.1.1 - s, y.2)

lemma measurableEmbedding_elapsed_sub (s : ℝ) :
    MeasurableEmbedding (fun τ : ElapsedTime ⊤ => τ.1 - s) := by
  have h1 : MeasurableEmbedding (Subtype.val : ElapsedTime ⊤ → ℝ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime ⊤)
  have h2 : MeasurableEmbedding (fun t : ℝ => t - s) :=
    (Homeomorph.subRight s).measurableEmbedding
  exact h2.comp h1

lemma measurableEmbedding_slabShift (d : ℕ) (s : ℝ) :
    MeasurableEmbedding (slabShift d s) :=
  (measurableEmbedding_elapsed_sub s).prodMap MeasurableEmbedding.id

lemma measurable_slabShift (d : ℕ) (s : ℝ) : Measurable (slabShift d s) :=
  (measurableEmbedding_slabShift d s).measurable

/-- Translating Lebesgue measure on an interval. -/
lemma map_sub_restrict_Ioo (a b s : ℝ) :
    (volume.restrict (Ioo a b)).map (fun t : ℝ => t - s) =
      volume.restrict (Ioo (a - s) (b - s)) := by
  have hf : Measurable (fun t : ℝ => t - s) := measurable_id.sub_const s
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) hf
    (measurableSet_Ioo (a := a - s) (b := b - s))
  have hpre : (fun t : ℝ => t - s) ⁻¹' Ioo (a - s) (b - s) = Ioo a b := by
    ext t; simp
  have hm : (volume : Measure ℝ).map (fun t : ℝ => t - s) = volume := by
    have := map_add_right_eq_self (volume : Measure ℝ) (-s)
    simpa only [sub_eq_add_neg] using this
  rw [hpre, hm] at h
  exact h.symm

/-- The slab time measure, as a measure on the real line. -/
lemma map_slabTime (T : ℝ) (hT : 0 ≤ T) :
    ((elapsedVolume ⊤).restrict (slabTimeSet T)).map (Subtype.val : ElapsedTime ⊤ → ℝ) =
      volume.restrict (Ioo T (2 * T)) := by
  have hset : slabTimeSet T = (Subtype.val : ElapsedTime ⊤ → ℝ) ⁻¹' Ioo T (2 * T) := by
    ext τ; simp [slabTimeSet]
  rw [hset, ← Measure.restrict_map measurable_subtype_coe measurableSet_Ioo]
  have key : (elapsedVolume ⊤).map (Subtype.val : ElapsedTime ⊤ → ℝ) =
      volume.restrict {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ⊤} :=
    map_comap_subtype_coe (measurableSet_elapsedTime ⊤) volume
  rw [key, Measure.restrict_restrict measurableSet_Ioo]
  congr 1
  apply inter_eq_left.2
  intro t ht
  exact ⟨by linarith [ht.1], ENNReal.ofReal_lt_top⟩

/-- The slab base measure is Lebesgue measure on `(T - s, 2T - s) × ℝ^d` under `slabShift`. -/
lemma map_slabBase_slabShift (d : ℕ) (T s : ℝ) (hT : 0 ≤ T) :
    (slabBase d T).map (slabShift d s) =
      volume.restrict (Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (Vec d))) := by
  have h1 : slabShift d s =
      Prod.map (fun τ : ElapsedTime ⊤ => τ.1 - s) (id : Vec d → Vec d) := rfl
  have hmeas : Measurable (fun τ : ElapsedTime ⊤ => τ.1 - s) :=
    (measurableEmbedding_elapsed_sub s).measurable
  unfold slabBase
  rw [h1, ← Measure.map_prod_map _ _ hmeas measurable_id, Measure.map_id]
  have h2 : ((elapsedVolume ⊤).restrict (slabTimeSet T)).map (fun τ : ElapsedTime ⊤ => τ.1 - s) =
      volume.restrict (Ioo (T - s) (2 * T - s)) := by
    have hg : Measurable (fun t : ℝ => t - s) := measurable_id.sub_const s
    have := Measure.map_map (μ := (elapsedVolume ⊤).restrict (slabTimeSet T)) hg
      (measurable_subtype_coe (p := fun τ : ℝ => 0 < τ ∧ ENNReal.ofReal τ < ⊤))
    refine this.symm.trans ?_
    rw [map_slabTime T hT, map_sub_restrict_Ioo]
  rw [h2, Measure.volume_eq_prod]
  have := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Vec d)))
    (Ioo (T - s) (2 * T - s)) univ
  rw [Measure.restrict_univ] at this
  exact this

lemma occupationKernel_univ_le {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ t : ℝ) (v : Vec d) :
    occupationKernel K σ t v univ ≤ 1 := by
  unfold occupationKernel
  rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  exact K.mass_le_one _

/-- Bounded Borel indicator of a measurable set. -/
def indicatorBB {α : Type*} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A) :
    BoundedBorel α :=
  ⟨A.indicator (fun _ => 1), measurable_const.indicator hA, 1, zero_le_one,
    fun x => by by_cases hx : x ∈ A <;> simp [hx]⟩

lemma measurable_occupationQuery {d : ℕ} (σ : ℝ) :
    Measurable (fun x : ℝ × Vec d =>
      wholeSpaceQuery σ (σ + max x.1 0) (le_add_of_nonneg_right (le_max_right x.1 0)) x.2 0) := by
  apply Measurable.subtype_mk
  fun_prop

lemma measurable_occupationKernel_section {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ : ℝ)
    {A : Set (ℝ × Vec d)} (hA : MeasurableSet A) :
    Measurable (fun x : ℝ × Vec d => occupationKernel K σ x.1 x.2 {w | (x.1, w) ∈ A}) := by
  let κ : ProbabilityTheory.Kernel (ℝ × Vec d) (Vec d) :=
    K.firstMarginal.comap _ (measurable_occupationQuery σ)
  have hS : MeasurableSet {z : (ℝ × Vec d) × Vec d | (z.1.1, z.2) ∈ A} :=
    hA.preimage (by fun_prop)
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hS

lemma integral_indicatorBB_occupation {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ t : ℝ) (v : Vec d)
    {A : Set (ℝ × Vec d)} (hA : MeasurableSet A) :
    ∫ w, indicatorBB hA (t, w) ∂occupationKernel K σ t v =
      (occupationKernel K σ t v {w | (t, w) ∈ A}).toReal := by
  have hs : MeasurableSet {w : Vec d | (t, w) ∈ A} := measurable_prodMk_left hA
  have hf : (fun w => indicatorBB hA (t, w)) =
      {w : Vec d | (t, w) ∈ A}.indicator (fun _ => (1 : ℝ)) := by
    funext w; simp [indicatorBB, Set.indicator]
  rw [hf, integral_indicator_const _ hs]
  simp [measureReal_def]

/-- The right-hand side of (4.2) for an indicator, as a real number. -/
lemma occupation_rhs_indicator {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ S : ℝ) (hS : 0 < S)
    (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] {A : Set (ℝ × Vec d)}
    (hA : MeasurableSet A) :
    (∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal S), ∫ w, indicatorBB hA (τ.1, w)
        ∂K.firstMarginal (wholeSpaceQuery σ (σ + τ.1)
          (le_add_of_nonneg_right τ.2.1.le) v 0)
        ∂elapsedVolume (ENNReal.ofReal S) ∂ρ) =
      (∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ).toReal := by
  have hmeas := measurable_occupationKernel_section K σ hA
  have h1 : ∀ v, (∫ τ : ElapsedTime (ENNReal.ofReal S), ∫ w, indicatorBB hA (τ.1, w)
        ∂K.firstMarginal (wholeSpaceQuery σ (σ + τ.1)
          (le_add_of_nonneg_right τ.2.1.le) v 0) ∂elapsedVolume (ENNReal.ofReal S)) =
      (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}).toReal := by
    intro v
    have h2 : ∀ τ : ElapsedTime (ENNReal.ofReal S),
        (∫ w, indicatorBB hA (τ.1, w) ∂K.firstMarginal (wholeSpaceQuery σ (σ + τ.1)
          (le_add_of_nonneg_right τ.2.1.le) v 0)) =
        (fun t : ℝ => (occupationKernel K σ t v {w | (t, w) ∈ A}).toReal) τ.1 := by
      intro τ
      rw [← occupationKernel_of_nonneg K σ τ.1 τ.2.1.le v]
      exact integral_indicatorBB_occupation K σ τ.1 v hA
    refine (integral_congr_ae (Filter.Eventually.of_forall h2)).trans ?_
    refine (integral_elapsed_finite S hS
      (fun t : ℝ => (occupationKernel K σ t v {w | (t, w) ∈ A}).toReal)).trans ?_
    refine integral_toReal ?_ ?_
    · exact ((hmeas.comp (measurable_id.prodMk measurable_const))).aemeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      exact (measure_lt_top _ _)
  simp_rw [h1]
  refine integral_toReal ?_ ?_
  · refine Measurable.aemeasurable ?_
    exact (hmeas.comp measurable_swap).lintegral_prod_right'
  · refine Filter.Eventually.of_forall (fun v => ?_)
    calc ∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}
        ≤ ∫⁻ t in Ioo 0 S, 1 := by
          refine lintegral_mono (fun t => ?_)
          exact (measure_mono (subset_univ _)).trans (occupationKernel_univ_le K σ t v)
      _ < ⊤ := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
            Real.volume_Ioo]
          simp

/-- **Occupation identity for sets.**  (4.2) tested on `1_A`, as lower integrals. -/
theorem occupation_set_identity {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)) (σ S : ℝ) (hS : 0 < S)
    (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] (g : ℝ × Vec d → ℝ)
    (hg : SlabOccupationDensity K σ S ρ g)
    (hint : Integrable g (volume.restrict (Ioo 0 S ×ˢ univ)))
    {A : Set (ℝ × Vec d)} (hA : MeasurableSet A)
    (hAS : A ⊆ Ioo 0 S ×ˢ univ) :
    ∫⁻ q in A, ENNReal.ofReal (g q) =
      ∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ := by
  obtain ⟨hgm, hgn, hchar⟩ := hg
  have h := hchar (indicatorBB hA)
  rw [occupation_rhs_indicator K σ S hS ρ hA] at h
  set R := Ioo 0 S ×ˢ univ with hR
  have hrestr : (volume.restrict R).restrict A = volume.restrict A := by
    rw [Measure.restrict_restrict hA, inter_eq_left.2 hAS]
  have hL : (∫ q, indicatorBB hA q * g q ∂volume.restrict R) =
      (∫⁻ q in A, ENNReal.ofReal (g q)).toReal := by
    have h1 : (fun q => indicatorBB hA q * g q) = A.indicator g := by
      funext q; by_cases hq : q ∈ A <;> simp [indicatorBB, Set.indicator]
    rw [h1, integral_indicator hA, hrestr]
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgn)
      hgm.aestronglyMeasurable
  rw [hL] at h
  have hfin1 : ∫⁻ q in A, ENNReal.ofReal (g q) ≠ ⊤ := by
    have hle : ∫⁻ q in A, ENNReal.ofReal (g q) ≤ ∫⁻ q, ‖g q‖ₑ ∂volume.restrict R := by
      rw [← hrestr]
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono (fun q => ?_))
      simpa [Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (le_abs_self (g q))
    exact ne_top_of_le_ne_top hint.hasFiniteIntegral.ne hle
  have hfin2 : (∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ) ≠ ⊤ := by
    have hle : (∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ) ≤
        ∫⁻ _v, ENNReal.ofReal S ∂ρ := by
      refine lintegral_mono (fun v => ?_)
      calc ∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}
          ≤ ∫⁻ t in Ioo 0 S, 1 := lintegral_mono (fun t => (measure_mono (subset_univ _)).trans (occupationKernel_univ_le K σ t v))
        _ = ENNReal.ofReal S := by
            simp
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).1 h

/-- The real-line set carried by `E ⊆ SlabBase`: shift and cut to the slab. -/
def slabImage (d : ℕ) (T s : ℝ) (E : Set (SlabBase d)) : Set (ℝ × Vec d) :=
  slabShift d s '' E ∩ (Ioo (T - s) (2 * T - s) ×ˢ univ)

lemma lintegral_slabTime (T : ℝ) (hT : 0 ≤ T) (F : ℝ → ℝ≥0∞) :
    ∫⁻ τ in slabTimeSet T, F τ.1 ∂elapsedVolume ⊤ = ∫⁻ t in Ioo T (2 * T), F t := by
  have he : MeasurableEmbedding (Subtype.val : ElapsedTime ⊤ → ℝ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime ⊤)
  rw [← map_slabTime T hT, he.lintegral_map]

lemma lintegral_Ioo_sub (a b s : ℝ) (H : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo a b, H (t - s) = ∫⁻ t in Ioo (a - s) (b - s), H t := by
  have he : MeasurableEmbedding (fun t : ℝ => t - s) := (Homeomorph.subRight s).measurableEmbedding
  rw [← map_sub_restrict_Ioo a b s, he.lintegral_map]

lemma slabBase_ae_slab (d : ℕ) (T s : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ y ∂slabBase d T, y.1.1 ∈ Ioo T (2 * T) := by
  have hB : MeasurableSet (Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (Vec d))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have h0 : slabBase d T ((slabShift d s) ⁻¹' (Ioo (T - s) (2 * T - s) ×ˢ univ)ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_slabShift d s) hB.compl, map_slabBase_slabShift d T s hT,
      Measure.restrict_apply hB.compl]
    simp
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) h0
  simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_prod, mem_Ioo, mem_univ, and_true,
    slabShift] at hy ⊢
  intro h
  exact hy ⟨by linarith [h.1], by linarith [h.2]⟩

lemma measurableSet_slabImage {d : ℕ} (T s : ℝ) {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    MeasurableSet (slabImage d T s E) :=
  ((measurableEmbedding_slabShift d s).measurableSet_image.2 hE).inter
    (measurableSet_Ioo.prod MeasurableSet.univ)

lemma preimage_slabImage {d : ℕ} (T s : ℝ) (E : Set (SlabBase d)) :
    slabShift d s ⁻¹' slabImage d T s E = E ∩ {y | y.1.1 ∈ Ioo T (2 * T)} := by
  ext y
  simp only [slabImage, mem_preimage, mem_inter_iff, mem_image, mem_prod, mem_Ioo, mem_univ,
    and_true, mem_ofPred_eq, slabShift]
  constructor
  · rintro ⟨⟨y', hy', hyy'⟩, h1, h2⟩
    have : y' = y := (measurableEmbedding_slabShift d s).injective hyy'
    subst this
    exact ⟨hy', by linarith, by linarith⟩
  · rintro ⟨hy, h1, h2⟩
    exact ⟨⟨y, hy, rfl⟩, by linarith, by linarith⟩

lemma section_shift_image {d : ℕ} (s : ℝ) (E : Set (SlabBase d)) (τ : ElapsedTime ⊤) :
    {w | (τ.1 - s, w) ∈ slabShift d s '' E} = {w | (τ, w) ∈ E} := by
  ext w
  constructor
  · intro ⟨y, hy, hyψ⟩
    have h1 : y.1.1 - s = τ.1 - s := congrArg Prod.fst hyψ
    have h2 : y.2 = w := congrArg Prod.snd hyψ
    have h3 : y.1 = τ := Subtype.ext (by linarith)
    have h4 : y = (τ, w) := Prod.ext h3 h2
    rwa [h4] at hy
  · intro hw
    exact ⟨(τ, w), hw, rfl⟩

lemma section_slabImage {d : ℕ} (T s : ℝ) (E : Set (SlabBase d)) (t : ℝ) :
    {w | (t, w) ∈ slabImage d T s E} =
      if t ∈ Ioo (T - s) (2 * T - s) then {w | (t, w) ∈ slabShift d s '' E} else ∅ := by
  by_cases ht : t ∈ Ioo (T - s) (2 * T - s)
  · ext w
    simp [slabImage, ht, mem_prod]
  · ext w
    simp [slabImage, ht, mem_prod]

/-- **Occupation identity on the slab.**  If `g` is the occupation density (at horizon `S`, start
time `σ₁`) of `ρ`, then for measurable `E ⊆ SlabBase`, the `slabBase`-mass of `E` under the density
`ofReal (g ∘ slabShift s)` equals the occupation of `ρ` over the slab sections of `E`. -/
theorem slab_occupation_identity {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)) (σ₁ s T S : ℝ)
    (hs : s ≤ T) (hT : 0 < T) (hTS : 2 * T - s ≤ S) (hS : 0 < S)
    (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] (g : ℝ × Vec d → ℝ)
    (hg : SlabOccupationDensity K σ₁ S ρ g)
    (hint : Integrable g (volume.restrict (Ioo 0 S ×ˢ univ)))
    {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    ∫⁻ y in E, ENNReal.ofReal (g (slabShift d s y)) ∂slabBase d T =
      ∫⁻ v, (∫⁻ τ in slabTimeSet T, occupationKernel K σ₁ (τ.1 - s) v {w | (τ, w) ∈ E}
        ∂elapsedVolume ⊤) ∂ρ := by
  have hA := measurableSet_slabImage T s hE
  have hAB : slabImage d T s E ⊆ Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (Vec d)) :=
    inter_subset_right
  have hAS : slabImage d T s E ⊆ Ioo 0 S ×ˢ univ := by
    grind
  have hid := occupation_set_identity K σ₁ S hS ρ g hg hint hA hAS
  -- left side
  have hL : ∫⁻ q in slabImage d T s E, ENNReal.ofReal (g q) =
      ∫⁻ y in E, ENNReal.ofReal (g (slabShift d s y)) ∂slabBase d T := by
    have h1 : ∫⁻ q in slabImage d T s E, ENNReal.ofReal (g q) =
        ∫⁻ q in slabImage d T s E, ENNReal.ofReal (g q) ∂(slabBase d T).map (slabShift d s) := by
      rw [map_slabBase_slabShift d T s hT.le, Measure.restrict_restrict hA, inter_eq_left.2 hAB]
    have hm : Measurable (fun q : ℝ × Vec d => ENNReal.ofReal (g q)) :=
      ENNReal.measurable_ofReal.comp hg.1
    rw [h1, setLIntegral_map hA hm (measurable_slabShift d s), preimage_slabImage]
    have hae : (E ∩ {y | y.1.1 ∈ Ioo T (2 * T)}) =ᵐ[slabBase d T] E := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [slabBase_ae_slab d T s hT.le] with y hy
      grind
    rw [Measure.restrict_congr_set hae]
  rw [hL] at hid
  rw [hid]
  refine lintegral_congr (fun v => ?_)
  have hBt : MeasurableSet (Ioo (T - s) (2 * T - s)) := measurableSet_Ioo
  have hBsub : Ioo (T - s) (2 * T - s) ⊆ Ioo (0 : ℝ) S := fun t ht =>
    ⟨by grind, by grind⟩
  set H := fun t =>
    occupationKernel K σ₁ t v {w | (t, w) ∈ slabShift d s '' E} with hH
  have h1 : ∀ t , occupationKernel K σ₁ t v {w | (t, w) ∈ slabImage d T s E} =
      (Ioo (T - s) (2 * T - s)).indicator H t := by
    intro t
    rw [section_slabImage]
    by_cases ht : t ∈ Ioo (T - s) (2 * T - s) <;> simp [hH, ht]
  simp_rw [h1]
  rw [lintegral_indicator hBt, Measure.restrict_restrict hBt, inter_eq_left.2 hBsub,
    ← lintegral_Ioo_sub T (2 * T) s H, ← lintegral_slabTime T hT.le (fun t => H (t - s))]
  refine lintegral_congr (fun τ => ?_)
  simp only [hH, section_shift_image]

/-- `L^γ` norms of a time-shifted occupation density on the slab. -/
lemma eLpNorm_slabShift_le {d : ℕ} (g : ℝ × Vec d → ℝ) (hgm : Measurable g)
    (hgn : ∀ q, 0 ≤ g q) (s T S γ Cn : ℝ) (hT : 0 ≤ T) (hs : 0 ≤ T - s) (hTS : 2 * T - s ≤ S)
    (hbound : eLpNorm g (ENNReal.ofReal γ)
      (volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (Vec d)))) ≤ ENNReal.ofReal Cn) :
    eLpNorm (fun y => ENNReal.ofReal (g (slabShift d s y))) (ENNReal.ofReal γ) (slabBase d T) ≤
      ENNReal.ofReal Cn := by
  have hemb := measurableEmbedding_slabShift d s
  have h1 : eLpNorm (fun y => ENNReal.ofReal (g (slabShift d s y))) (ENNReal.ofReal γ)
      (slabBase d T) = eLpNorm g (ENNReal.ofReal γ) ((slabBase d T).map (slabShift d s)) := by
    rw [hemb.eLpNorm_map_measure]
    have hm1 : Measurable (fun y => ENNReal.ofReal (g (slabShift d s y))) :=
      ENNReal.measurable_ofReal.comp (hgm.comp hemb.measurable)
    refine eLpNorm_congr_enorm_ae hm1.aestronglyMeasurable
      (hgm.comp hemb.measurable).aestronglyMeasurable (Filter.Eventually.of_forall (fun y => ?_))
    rw [Function.comp_apply, enorm_eq_self, Real.enorm_of_nonneg (hgn _)]
  rw [h1, map_slabBase_slabShift d T s hT]
  refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)) hbound
  intro q hq
  simp only [mem_prod, mem_Ioo, mem_univ, and_true] at hq ⊢
  constructor <;> linarith [hq.1, hq.2]

lemma one_le_slabGamma0 {d : ℕ} (hd : 0 < d) : 1 ≤ slabGamma0 d := by
  unfold slabGamma0
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ this]
  linarith

lemma measurableSet_slabSet {d : ℕ} (T : ℝ) : MeasurableSet (slabSet (d := d) T) :=
  measurable_fst (measurableSet_slabTimeSet T)

/-- The first marginal of the master kernel is independent of the starting `z` (case W). -/
theorem firstMarginal_startingPosition {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec d) :
    K.firstMarginal (wholeSpaceQuery σ τ hστ v z) =
      K.firstMarginal (wholeSpaceQuery σ τ hστ v 0) := by
  let p : EvolutionState (wholeSpace d) (fun _ => 0) σ :=
    ⟨(v, 0), (wholeSpaceQuery σ τ hστ v 0).property.2⟩
  have hq : evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ
      (evolutionStateShift (wholeSpace d) (fun _ => 0) σ z p) = wholeSpaceQuery σ τ hστ v z := by
    apply Subtype.ext
    simp [evolutionQueryOfState, evolutionStateShift, evolutionAmbientStateShift,
      wholeSpaceQuery, p, zero_add]
  have hp : evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ p =
      wholeSpaceQuery σ τ hστ v 0 := rfl
  have hmt := master_translation (Ω := wholeSpace d) MeasurableSet.univ K hcov
    σ τ hστ p z
  rw [hq] at hmt
  rw [hp] at hmt
  unfold MovingFiberKernel.firstMarginal
  rw [ProbabilityTheory.Kernel.fst_apply, ← hmt,
    Measure.map_map measurable_fst (measurable_evolutionAmbientStateShift z)]
  rfl

/-- Measurability of the occupation kernel evaluated on a measurable family of sections. -/
lemma measurable_occupationKernel_sectionGen {d : ℕ} {γ : Type*} [MeasurableSpace γ]
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ : ℝ)
    {f : γ → ℝ} (hf : Measurable f) {u : γ → Vec d} (hu : Measurable u)
    {E : Set (γ × Vec d)} (hE : MeasurableSet E) :
    Measurable (fun x : γ => occupationKernel K σ (f x) (u x) {w | (x, w) ∈ E}) := by
  have hq : Measurable (fun x : γ =>
      wholeSpaceQuery σ (σ + max (f x) 0)
        (le_add_of_nonneg_right (le_max_right (f x) 0)) (u x) 0) := by
    apply Measurable.subtype_mk
    fun_prop
  let κ : ProbabilityTheory.Kernel γ (Vec d) := K.firstMarginal.comap _ hq
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hE

/-- The occupation-kernel integral over the slab sections of `E`, as a function of `v`. -/
lemma measurable_slab_occupation {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ₁ s T : ℝ)
    {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    Measurable (fun v : Vec d => ∫⁻ τ in slabTimeSet T,
      occupationKernel K σ₁ (τ.1 - s) v {w | (τ, w) ∈ E} ∂elapsedVolume ⊤) := by
  have hE' : MeasurableSet {z : (Vec d × ElapsedTime ⊤) × Vec d | (z.1.2, z.2) ∈ E} :=
    hE.preimage (by fun_prop)
  have hm := measurable_occupationKernel_sectionGen K σ₁
    (f := fun x : Vec d × ElapsedTime ⊤ => x.2.1 - s) (u := fun x => x.1)
    (by fun_prop) (by fun_prop) hE'
  exact hm.lintegral_prod_right'

/-- The `ofReal` arithmetic of the marginal bound. -/
lemma ofReal_marginal_bound (C a M b : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (T : ℝ) (hT : 0 ≤ T)
    (β : ℝ) (hb : b = (2 * T) ^ β) (ha : a = (2 : ℝ) ^ β) :
    ENNReal.ofReal (C * M * b) =
      ENNReal.ofReal (C * a) * ENNReal.ofReal M * ENNReal.ofReal (T ^ β) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [hb, ha, Real.mul_rpow h2 hT, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
    (by positivity)]
  congr 1
  ring

/-- **Lemma 5.1, first sentence ((5.1)).**  The `(τ,w)`-marginal of the Green
measure on `T < τ < 2T` has a density with `‖g‖_{L^γ} ≤ C_γ 2^{β_γ} M T^{β_γ}`. -/
theorem slab_marginal_density {d : ℕ} (hd : 0 < d)
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (C : ℝ → ℝ) (hocc : OccupationBoundedBy K C)
    (σ₀ : ℝ) (μ : Measure (EvolutionState (wholeSpace d) (fun _ => 0) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) :
    ∃ g , Measurable g ∧
      (∀ E : Set (SlabBase d), MeasurableSet E →
        Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} = ∫⁻ y in E, g y ∂slabBase d T) ∧
      ∀ γ , 1 ≤ γ → γ ≤ slabGamma0 d →
        eLpNorm g (ENNReal.ofReal γ) (slabBase d T) ≤
          ENNReal.ofReal (C γ * 2 ^ slabBeta d γ) * μ univ *
            ENNReal.ofReal (T ^ slabBeta d γ) := by
  have hmapm : Measurable (fun p : EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀ =>
      p.1.1) := measurable_fst.comp measurable_subtype_coe
  have : IsFiniteMeasure (μ.map (fun p : EvolutionState (wholeSpace d)
      (fun _ => (0 : Vec d)) σ₀ => p.1.1)) := Measure.isFiniteMeasure_map _ _
  obtain ⟨g, hg, hnorm⟩ := hocc.2 (μ.map (fun p => p.1.1)) σ₀ (2 * T) (by linarith)
  have hint : Integrable g (volume.restrict (Ioo 0 (2 * T) ×ˢ univ)) := by
    have := (hnorm 1 le_rfl (one_le_slabGamma0 hd)).1
    rw [ENNReal.ofReal_one] at this
    exact memLp_one_iff_integrable.1 this
  refine ⟨fun y => ENNReal.ofReal (g (slabShift d 0 y)), ?_, ?_, ?_⟩
  · exact ENNReal.measurable_ofReal.comp (hg.1.comp (measurable_slabShift d 0))
  · intro E hE
    -- Slab mass of the Green measure in terms of the occupation kernel of the velocity marginal.
    have green_slab_marginal_eq : Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
          ∫⁻ v, (∫⁻ τ in slabTimeSet T, occupationKernel K σ₀ τ.1 v {w | (τ, w) ∈ E}
            ∂elapsedVolume ⊤) ∂μ.map (fun p => p.1.1) := by
      have hSE : {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
          (fun p => (p.1, p.2.1)) ⁻¹' E ∩ slabSet T := by
        rfl
      have hSEm : MeasurableSet
          {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} := by
        rw [hSE]
        exact (hE.preimage (by fun_prop)).inter (measurableSet_slabSet T)
      have hmapm : Measurable (fun p : EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀ =>
          p.1.1) := measurable_fst.comp measurable_subtype_coe
      rw [← lintegral_indicator_one hSEm, hΓ _ (measurable_one.indicator hSEm),
        lintegral_map (measurable_slab_occupation K σ₀ 0 T hE |> fun h => by grind) hmapm]
      refine lintegral_congr (fun p => ?_)
      rw [← lintegral_indicator (measurableSet_slabTimeSet T)]
      refine lintegral_congr (fun τ => ?_)
      by_cases hτ : τ ∈ slabTimeSet T
      · rw [indicator_of_mem hτ]
        have hsec : MeasurableSet {w' : Vec d | (τ, w') ∈ E} := measurable_prodMk_left hE
        have hfun : (fun w =>
            {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T}.indicator
              1 (τ, w)) =
            {w | w.1 ∈ {w' | (τ, w') ∈ E}}.indicator
              (1 : EvolutionAmbientState d → ℝ≥0∞) := by
          funext w
          by_cases h : (τ, w.1) ∈ E
          · have h1 : (τ, w) ∈ {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} :=
              ⟨h, hτ.1, hτ.2⟩
            simp_all
          simp_all
        rw [hfun, lintegral_indicator_one
          (s := {w : EvolutionAmbientState d | w.1 ∈ {w' : Vec d | (τ, w') ∈ E}})
          (measurable_fst hsec), ← K.firstMarginal_apply _ {w' | (τ, w') ∈ E} hsec]
        have hq : elapsedQuery σ₀ p τ =
            wholeSpaceQuery σ₀ (σ₀ + τ.1) (le_add_of_nonneg_right τ.2.1.le) p.1.1 p.1.2 := rfl
        rw [hq, firstMarginal_startingPosition K hcov, occupationKernel_of_nonneg K σ₀ τ.1 τ.2.1.le]
      · rw [indicator_of_notMem hτ]
        exact (lintegral_congr (fun w => Set.indicator_of_notMem (fun h => hτ ⟨h.2.1, h.2.2⟩) _)).trans lintegral_zero
    rw [green_slab_marginal_eq]
    have := slab_occupation_identity K σ₀ 0 T (2 * T) hT.le hT (by linarith) (by linarith)
      (μ.map (fun p => p.1.1)) g hg hint hE
    grind
  · intro γ hγ1 hγ2
    obtain ⟨hmem, hbd⟩ := hnorm γ hγ1 hγ2
    set Cn := C γ * ((μ.map (fun p => p.1.1)) univ).toReal * (2 * T) ^ slabBeta d γ with hCn_def
    have hbd' : eLpNorm g (ENNReal.ofReal γ)
        (volume.restrict (Ioo 0 (2 * T) ×ˢ univ)) ≤
          ENNReal.ofReal Cn := by
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hbd
    have := eLpNorm_slabShift_le g hg.1 hg.2.1 0 T (2 * T) γ Cn hT.le (by linarith)
      (by linarith) hbd'
    refine this.trans (le_of_eq ?_)
    rw [hCn_def, Measure.map_apply hmapm MeasurableSet.univ, preimage_univ]
    rw [ofReal_marginal_bound (C γ) (2 ^ slabBeta d γ) ((μ univ).toReal)
      ((2 * T) ^ slabBeta d γ) (hocc.1 γ hγ1 hγ2) ENNReal.toReal_nonneg T hT.le (slabBeta d γ) rfl rfl,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The Fourier phase on the Green carrier. -/
def greenPhase (d : ℕ) (ξ : Vec d) (p : GreenCarrier d) : ℂ :=
  Complex.exp (-((vecDot ξ p.2.2) * Complex.I))

end KineticAleksandrovChallenge
