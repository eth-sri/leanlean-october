module

public import DOZZ.FourPoint.BPZ.WardStarPrep
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.FourPoint.BPZ.WardPsiKernel
public import DOZZ.FourPoint.BPZ.WardPsiPath
public import DOZZ.FourPoint.BPZ.WardTilt
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The deterministic data of the cutoff Ward identity. -/
structure BPZWardData (γ q r δ : ℝ) (ρ kt k₂ φ : ℂ → ℝ) (D : Set ℂ) : Prop where
  γ_pos : 0 < γ
  q_ge : 1 ≤ q
  r_nonneg : 0 ≤ r
  δ_pos : 0 < δ
  δ_r : Real.exp (-r) ≤ δ
  ρ_meas : Measurable ρ
  ρ_nonneg : ∀ y, 0 ≤ ρ y
  ρ_le_one : ∀ y, ρ y ≤ 1
  ρ_bdd : ∃ R : ℝ, ∀ y, R < ‖y‖ → ρ y = 0
  kt_meas : Measurable kt
  kt_nonneg : ∀ y, 0 ≤ kt y
  kt_bdd : ∃ B : ℝ, ∀ y, ρ y ≠ 0 → kt y ≤ B
  k₂_meas : Measurable k₂
  k₂_nonneg : ∀ y, 0 ≤ k₂ y
  f_C1 : ContDiff ℝ 1 (fun x => φ x * kt x)
  φ_compact : HasCompactSupport φ
  kt_pos : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ tsupport φ, c ≤ kt x
  sep : ∀ x ∈ tsupport φ, ∀ y, ρ y < 1 → 2 * δ ≤ ‖x - y‖
  D_meas : MeasurableSet D
  D_rho : ∀ y ∈ D, ρ y = 0
  D_low : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D, c ≤ k₂ y
  D_bdd : ∃ R : ℝ, ∀ y ∈ D, ‖y‖ ≤ R

/-- The cutoff-region weight with the pinning exponent `q`. -/
def bpzWardCutWeight (γ q r : ℝ) (kt : ℂ → ℝ) (y : ℂ) : ℝ :=
  kt y * normPlus y ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r y)

/-- The left weight of the cutoff Ward identity. -/
def bpzWardLeftWeight (γ q r : ℝ) (kt φ : ℂ → ℝ) (v x : ℂ) : ℝ :=
  fderiv ℝ (fun x => φ x * kt x) x v * normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The probabilistic setup of the cutoff Ward identity. -/
structure BPZWardProb (P : Measure Ω) (X : Ω → Distr) (γ : ℝ) (M : Ω → Measure ℂ)
    (Xc : Ω → ℂ → ℝ → ℝ) (ρ k₂ : ℂ → ℝ) (D : Set ℂ) : Prop where
  hX : IsEquatorGFF P X
  γ2 : γ < 2
  hM : IsGMCOf P X γ M
  hMm : Measurable M
  hXc : IsCircleAverage P X Xc
  k₂_int : ∀ᵐ ω ∂P, Integrable (fun y => (1 - ρ y) * k₂ y) (M ω)
  D_neg : ∀ p : ℝ, 0 ≤ p → ∫⁻ ω, M ω D ^ (-p) ∂P < ⊤

section Bounds

variable {γ q r δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}

theorem bpzPin_le_log_normPlus_add (r : ℝ) (y : ℂ) :
    bpzPin r y ≤ Real.log (normPlus y) + Real.exp (-r) := by
  have := abs_bpzPin_sub_le r y
  grind

theorem measurable_bpzWardCutWeight (hd : BPZWardData γ q r δ ρ kt k₂ φ D) :
    Measurable (bpzWardCutWeight γ q r kt) := (hd.kt_meas.mul (bpz_measurable_normPlus.pow_const _)).mul
                                          (Real.measurable_exp.comp ((continuous_bpzPin r).measurable.const_mul _))

theorem bpzWardCutWeight_nonneg (hd : BPZWardData γ q r δ ρ kt k₂ φ D) (y : ℂ) :
    0 ≤ bpzWardCutWeight γ q r kt y := by
  unfold bpzWardCutWeight
  have := hd.kt_nonneg y
  have := Real.rpow_nonneg (bpz_normPlus_pos y).le (4 : ℝ)
  positivity

end Bounds

section Measurability

/-- Parametric integrals against the cutoff chaos are jointly measurable. -/
theorem measurable_integral_regularizedGMC_param (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (g : ℂ → ℂ → ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable  fun p : Ω × ℂ => ∫ y, g p.2 y ∂regularizedGMC P Xc γ r p.1  := by
  let _  := hX.1
  set dens : Ω → ℂ → ℝ≥0∞ := fun ω y => ENNReal.ofReal
    (Real.exp (γ * Xc ω y r - γ ^ 2 / 2 * ∫ ω', Xc ω' y r ^ 2 ∂P) *
      normPlus y ^ (-4 : ℝ)) with hdens
  have hdm : Measurable  fun p : Ω × ℂ => dens p.1 p.2  := ENNReal.measurable_ofReal.comp (Measurable.mul (Real.measurable_exp.comp (((hXc.1 r).const_mul γ).sub
                                                                                                        (((measurable_bpz_circle_variance P Xc hXc.1 r).comp measurable_snd).const_mul _))) ((bpz_measurable_normPlus.comp measurable_snd).pow_const _))
  simp_rw [show ∀ p : Ω × ℂ, ∫ y, g p.2 y ∂regularizedGMC P Xc γ r p.1 =
      ∫ y, (dens p.1 y).toReal * g p.2 y by
      intro p
      change ∫ y, g p.2 y ∂ volume.withDensity _  = _
      have hd1 : Measurable (dens p.1) :=
        hdm.comp (f := fun y : ℂ => (p.1, y)) (measurable_const.prodMk measurable_id)
      rw [integral_withDensity_eq_integral_toReal_smul hd1
        (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
      rfl]
  exact (StronglyMeasurable.integral_prod_right' 
    (((hdm.comp 
       (measurable_fst.fst.prodMk measurable_snd)).ennreal_toReal).mul
       (hg.comp 
         (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable).measurable

end Measurability

section Measurability2

variable {γ r : ℝ} {ρ k₁ k₂ : ℂ → ℝ}

theorem continuous_bpzCutRootKernel (γ r : ℝ) :
    Continuous  fun p : ℂ × ℂ => bpzCutRootKernel γ r p.1 p.2  := Real.continuous_exp.comp (continuous_const.mul
                                                              (((continuous_bpzLam r).comp (continuous_fst.sub continuous_snd)).add
                                                                ((continuous_bpzPin r).comp continuous_snd)))

theorem continuous_bpzLimRootKernel (γ r : ℝ) :
    Continuous  fun p : ℂ × ℂ => bpzLimRootKernel γ r p.1 p.2  := by
  refine Real.continuous_exp.comp (continuous_const.mul
    (((continuous_bpzTruncLog r).comp (continuous_fst.sub continuous_snd)).add ?_))
  exact (Real.continuousOn_log.comp_continuous bpz_continuous_normPlus
    fun y => (bpz_normPlus_pos y).ne').comp continuous_snd

theorem measurable_bpzWard_J (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (M : Ω → Measure ℂ) (hMm : Measurable M) (hMfin : ∀ ω, IsFiniteMeasure (M ω))
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) :
    Measurable  fun p : Ω × ℂ =>
      bpzRootedMixedReal γ r ρ k₁ k₂ p.2 (regularizedGMC P Xc γ r p.1) (M p.1)  := Measurable.add (measurable_integral_regularizedGMC_param P X hX Xc hXc γ r
                                                                                                (fun x y => ρ y * k₁ y * bpzCutRootKernel γ r x y)
                                                                                                (((hρm.mul hk₁).comp measurable_snd).mul (continuous_bpzCutRootKernel γ r).measurable)) (measurable_integral_finite_family (m := M) (g := fun x y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y) hMm hMfin ((((measurable_const.sub hρm).mul hk₂).comp measurable_snd).mul
                                                                                                     (continuous_bpzLimRootKernel γ r).measurable))

theorem measurable_bpzWard_S (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (M : Ω → Measure ℂ) (hMm : Measurable M) (hMfin : ∀ ω, IsFiniteMeasure (M ω))
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) (v : ℂ) :
    Measurable  fun p : Ω × ℂ =>
      bpzRootedMixedDerivApply γ r ρ k₁ k₂ p.2 v (regularizedGMC P Xc γ r p.1) (M p.1)  := Measurable.add (measurable_integral_regularizedGMC_param P X hX Xc hXc γ r
                                                                                                        (fun x y => ρ y * k₁ y * (bpzCutRootKernel γ r x y * γ ^ 2) * bpzLamDeriv r (x - y) v)
                                                                                                        ((((hρm.mul hk₁).comp measurable_snd).mul
                                                                                                          ((continuous_bpzCutRootKernel γ r).measurable.mul_const _)).mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
                                                                                                                                                                             ((measurable_bpzLamDeriv r).comp (measurable_fst.sub measurable_snd))))) (measurable_integral_finite_family (m := M) (g := fun x y => (1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x y * γ ^ 2) *
                                                                                                             bpzTruncLogDeriv r _ v) hMm hMfin (((((measurable_const.sub hρm).mul hk₂).comp measurable_snd).mul
                                                                                                             ((continuous_bpzLimRootKernel γ r).measurable.mul_const _)).mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
                                                                                                                                                                                ((measurable_bpzTruncLogDeriv r).comp (measurable_fst.sub measurable_snd)))))

end Measurability2

section Lower

/-- An integral of a nonnegative function dominates its lower bound on a set. -/
theorem bpz_integral_lower_on_set {m : Measure ℂ} {f : ℂ → ℝ} {D : Set ℂ} (hD : MeasurableSet D)
    (hf : Integrable f m) (hf0 : ∀ y, 0 ≤ f y) {c : ℝ} (hc : ∀ y ∈ D, c ≤ f y) :
    c * (m D).toReal ≤ ∫ y, f y ∂m := by
  rcases eq_or_ne (m D) ⊤ with htop | htop
  · rw [htop, ENNReal.toReal_top, mul_zero]
    exact integral_nonneg hf0
  · exact Eq.trans_le (by simp [measureReal_def, mul_comm]) ((setIntegral_mono_on (integrableOn_const htop) hf.integrableOn hD hc).trans (setIntegral_le_integral hf (Eventually.of_forall hf0)))

end Lower

section LowerProb

variable {γ q r δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

/-- The mixed mass dominates a multiple of the chaos mass of the far set. -/
theorem bpzWard_mixed_lower (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (k₁ : ℂ → ℝ) (hk₁0 : ∀ y, 0 ≤ k₁ y) :
    ∃ c , 0 < c ∧ ∀ᵐ ω ∂P, c * (M ω D).toReal ≤
      bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) := by
  obtain ⟨c, hc, hck⟩ := hd.D_low
  refine ⟨c, hc, ?_⟩
  filter_upwards [hp.k₂_int] with ω hint
  have hA : 0 ≤ ∫ y, _ * k₁ y ∂regularizedGMC P Xc γ r ω :=
    integral_nonneg fun y => mul_nonneg (hd.ρ_nonneg y) (hk₁0 y)
  have hB := bpz_integral_lower_on_set hd.D_meas hint
    (fun y => mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)) (c := c)
    fun y hy => by rw [hd.D_rho y hy, sub_zero, one_mul]; grind
  unfold bpzMixedReal
  linarith

/-- The rooted mixed mass dominates a multiple of the chaos mass of the far set, for roots in a
bounded region where the limit part is integrable. -/
theorem bpzWard_J_lower (hd : BPZWardData γ q r δ ρ kt k₂ φ D) (k₁ : ℂ → ℝ)
    (hk₁0 : ∀ y, 0 ≤ k₁ y) (R' : ℝ) :
    ∃ c , 0 < c ∧ ∀ m₁ m₂ x, ‖x‖ ≤ R' →
      Integrable (fun y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y) m₂ →
      c * (m₂ D).toReal ≤ bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ := by
  obtain ⟨c, hc, hck⟩ := hd.D_low
  obtain ⟨RD, hRD⟩ := hd.D_bdd
  set R'' : ℝ := max R' 0 with hR''
  set RD' : ℝ := max RD 0
  refine ⟨c * (1 + R'' + RD') ^ (-γ ^ 2), by positivity, ?_⟩
  intro m₁ m₂ x hx hint
  have hA : 0 ≤ ∫ y, _ * _ * bpzCutRootKernel γ r x y ∂m₁ :=
    integral_nonneg fun y => mul_nonneg (mul_nonneg (hd.ρ_nonneg y) (hk₁0 y))
      (bpzCutRootKernel_pos ..).le
  have hB := bpz_integral_lower_on_set hd.D_meas hint
    (fun y => mul_nonneg (mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y))
      (bpzLimRootKernel_pos ..).le) 
    (fun y hy => by
      rw [hd.D_rho y hy, sub_zero, one_mul]
      calc _ ≤ _ :=
            mul_le_mul (hck y hy) ((show (1 + R'' + RD') ^ (-γ ^ 2) ≤ (1 + ‖x‖ + ‖y‖) ^ (-γ ^ 2) by
          apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by nlinarith)
          grind).trans (by
          have hr := hd.r_nonneg
          unfold bpzLimRootKernel bpzTruncLog
          rw [Real.rpow_def_of_pos (by positivity)]
          apply Real.exp_le_exp.mpr
          have hmax : max (Real.exp (-r)) ‖x - y‖ ≤ 1 + ‖x‖ + ‖y‖ := by
            apply max_le
            · have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              grind [norm_nonneg]
            grind [norm_sub_le]
          have hlog := Real.log_le_log (by positivity) hmax
          have hnp := Real.log_nonneg (bpz_one_le_normPlus y)
          nlinarith)) (by positivity) (hd.k₂_nonneg y))
  unfold bpzRootedMixedReal
  linarith

end LowerProb

section NegPow

variable {γ : ℝ} {ρ k₂ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

/-- The far-set chaos mass is almost surely positive. -/
theorem bpzWard_far_mass_pos (hp : BPZWardProb P X γ M Xc ρ k₂ D) (hD : MeasurableSet D) :
    ∀ᵐ ω ∂P, 0 < (M ω D).toReal := by
  filter_upwards [ae_lt_top' (((Measure.measurable_coe hD).comp hp.hMm).aemeasurable.pow_const _) (hp.D_neg 1 zero_le_one).ne] with ω hω
  exact ENNReal.toReal_pos (by
      intro h0
      simp_all) (by
      have := hp.hM.1 ω
      simp)

/-- A real random variable dominating a multiple of the far-set mass has all negative moments. -/
theorem bpzWard_integrable_rpow_neg (hp : BPZWardProb P X γ M Xc ρ k₂ D) (hD : MeasurableSet D)
    {Y : Ω → ℝ} (hYm : AEStronglyMeasurable Y P) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ᵐ ω ∂P, c * (M ω D).toReal ≤ Y ω) {p : ℝ} (hp0 : 0 ≤ p) :
    Integrable (fun ω => Y ω ^ (-p)) P := by
  have hmD : Measurable  fun ω => M ω D  := (Measure.measurable_coe hD).comp hp.hMm
  have hg  :=
    integrable_toReal_of_lintegral_ne_top (hmD.aemeasurable.pow_const _) (hp.D_neg p hp0).ne
  refine (hg.const_mul (c ^ (-p))).mono' (hYm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hlow, bpzWard_far_mass_pos hp hD] with ω hω hpos
  have hY : 0 < Y ω := lt_of_lt_of_le (by positivity) hω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← ENNReal.toReal_rpow,
    ← Real.mul_rpow hc.le hpos.le]
  grind [Real.rpow_le_rpow_of_nonpos, mul_pos]

end NegPow

end DOZZ.Proofs

end
