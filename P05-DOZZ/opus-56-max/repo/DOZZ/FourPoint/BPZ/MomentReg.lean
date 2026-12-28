module

public import DOZZ.FourPoint.BPZ.MomentLimitB
import DOZZ.FourPoint.Fusion.RootOnlySmallBall
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.BPZ.WardDefs
public import DOZZ.FourPoint.Reflected.FreezingInput
public import DOZZ.FourPoint.BPZ.SoftLimitB
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.BPZ.SoftUniform
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.BPZ.FourPointWard
public import DOZZ.FourPoint.BPZ.MomentLimitA
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- An integrable lower bound of the softened mass, uniform in bounded roots and in the
softening. -/
theorem bpz_farBall_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) {R : ℝ} (hR : 0 ≤ R) {s : ℝ} (hs : 0 ≤ s) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ᵐ ω ∂P, 0 < Y ω) ∧ Integrable (fun ω => Y ω ^ (-s)) P ∧
      ∀ ω z, ‖z‖ ≤ R → ∀ ε , 0 ≤ ε → ε ≤ 1 →
        Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
          bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) →
        Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z := by
  obtain ⟨c, hc, hcle⟩ := bpzMass_ge_farBall    
    (α₃ := α₃) R hR
  have hBm : Measurable fun ω => M ω _ :=
    (Measure.measurable_coe (bpzFarBall_measurableSet R)).comp hMm
  refine ⟨fun ω => c * (M ω _).toReal, hBm.ennreal_toReal.const_mul c, ?_, ?_, ?_⟩
  · -- positivity: the far ball has positive finite mass almost surely
    filter_upwards [ ae_lt_top' (hBm.pow_const (-1 : ℝ)).aemeasurable (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R 1 zero_le_one).ne ] with ω hω
    exact mul_pos hc (ENNReal.toReal_pos (by
        intro h0
        simp_all) (by
        have := hM.1 ω
        simp))
  · -- integrability of `Y^{-s}`
    refine ⟨((hBm.ennreal_toReal.const_mul c).pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω =>
      Real.rpow_nonneg (by positivity) _), lintegral_congr_ae (by
        filter_upwards [ ae_lt_top' (hBm.pow_const (-1 : ℝ)).aemeasurable (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R 1 zero_le_one).ne ] with ω hω
        have hlt : M ω (bpzFarBall R) ≠ ⊤ := by
          have := hM.1 ω
          simp
        have ht  := ENNReal.toReal_pos (by
            intro h0
            simp_all) hlt
        rw [Real.mul_rpow hc.le ht.le, ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_toReal hlt]), lintegral_const_mul _ (hBm.pow_const _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R s hs)
  · intro ω z hz ε hε0 hε1 hint
    have hb : bpzMass .. ≠ ⊤ := hint.lintegral_lt_top.ne
    have h := ENNReal.toReal_mono hb (hcle z hz ε hε0 hε1 _)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← bpzSoftI_eq_toReal] at h
    assumption

/-- The real form of the near-root expectation bound, for roots near a regular root `z₀`. -/
theorem bpz_near_real_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ} (hz0 : z₀ ≠ 0)
    (hz1 : z₀ ≠ 1) :
    ∃ r₀ , 0 < r₀ ∧ ∃ C , 0 ≤ C ∧ ∀ r , 0 < r → r ≤ r₀ → ∀ z ,
      ‖z - z₀‖ ≤ r / 2 → ∀ ε , 0 ≤ ε → ε ≤ 1 → ∀ β , -2 < β →
        Integrable (fun ω => bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (M ω) z ^ (-(s + 1)) * ∫ x, (if ‖x - z₀‖ < r then bpzBaseWeight γ χ α₁ α₂ α₃ x
            else 0) * ‖x - z‖ ^ β ∂M ω) P ∧
        ∫ ω, bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ^ (-(s + 1)) *
          ∫ x, (if ‖x - z₀‖ < r then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) * ‖x - z‖ ^ β ∂M ω
            ∂P ≤ C * (2 * Real.pi * (2 * r) ^ (β + 2) / (β + 2)) ∧
        ∀ᵐ ω ∂P, Integrable (fun x => (if ‖x - z₀‖ < r then bpzBaseWeight γ χ α₁ α₂ α₃ x
          else 0) * ‖x - z‖ ^ β) (M ω) := by
  obtain ⟨r₁, hr₁, C, hC0, hC⟩ := (show ∃ r₀ , 0 < r₀ ∧ ∃ C , 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ z : ℂ, ‖z - z₀‖ ≤ r / 2 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ β : ℝ, -2 < β → ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-(s + 1)) * ∫⁻ x, ENNReal.ofReal (bpzNearWeight γ χ α₁ α₂ α₃ z₀ r x * ‖x - z‖ ^ β) ∂M ω ∂P ≤ ENNReal.ofReal (C * (2 * Real.pi * (2 * r) ^ (β + 2) / (β + 2))) by
      have hp : 0 ≤ (s + 1) := (by linarith)
      obtain ⟨r₁, hr₁, CB, hCB0, hCB⟩ := bpz_base_bdd_near (γ := γ) (χ := χ) (α₁ := α₁)
        (α₂ := α₂) (α₃ := α₃) hz0 hz1
      obtain ⟨Cn, hCn0, hCn⟩ := bpz_near_root_bound (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (R := ‖z₀‖ + r₁) hX hγ hγ2 hM (by positivity) hp
      refine ⟨r₁, hr₁, Cn * CB, by positivity, fun r hr hrr₁ z hz ε hε0 hε1 β hβ => ?_⟩
      set f : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal _
        with hf
      refine (hCn z (by
          have := norm_le_norm_add_norm_sub' z z₀
          linarith) ε hε0 hε1 f (ENNReal.measurable_ofReal.comp
        ((measurable_bpzNearWeight z₀ r).mul (by fun_prop)))).trans ?_
      -- the Lebesgue integral
      have hpt x : f x ≤ (Metric.ball z (2 * r)).indicator
          (fun x => ENNReal.ofReal (CB * ‖x - z‖ ^ β)) x := by
        by_cases hx : ‖x - z₀‖ < r
        · rw [Set.indicator_of_mem (by
              rw [Metric.mem_ball, dist_eq_norm]
              have := norm_sub_le_norm_sub_add_norm_sub x z₀ z
              grind [norm_sub_rev]), hf]
          apply ENNReal.ofReal_le_ofReal
          unfold bpzNearWeight
          rw [ite_eq_left hx]
          have hxB : x ∈ Metric.closedBall z₀ r₁ := by
            grind [Metric.mem_closedBall, dist_eq_norm]
          bound
        · rw [show f x = 0 by simp [hf, bpzNearWeight, hx]]; positivity
      calc ENNReal.ofReal Cn * ∫⁻ x, f x ∂volume ≤ ENNReal.ofReal Cn * (ENNReal.ofReal CB *
              ∫⁻ x in Metric.ball z (2 * r), ENNReal.ofReal (‖x - z‖ ^ β)) := (mul_le_mul_right (lintegral_mono hpt) _).trans_eq (by
              rw [lintegral_indicator measurableSet_ball]
              congr 1
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              simp_all)
        _ ≤ ENNReal.ofReal Cn * (ENNReal.ofReal CB *
              ENNReal.ofReal _) := by
            gcongr
            apply bpz_lintegral_ball_rpow_le <;> grind
        _ = _ := by
            rw [← ENNReal.ofReal_mul hCB0, ← ENNReal.ofReal_mul hCn0]
            ring_nf)
  refine ⟨min r₁ (min ‖z₀‖ ‖z₀ - 1‖), lt_min hr₁ (lt_min (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))), C, hC0,
    fun r hr hrr z hz ε hε0 hε1 β hβ => ?_⟩
  have hr0  := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr1  := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact bpz_real_bound_of_lintegral P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃ hε0 hε1 (by
      intro h
      rw [h, zero_sub, norm_neg] at hz
      linarith) (by
      grind [norm_sub_rev])
    ((measurable_bpzNearWeight z₀ r).mul (by fun_prop)) (fun x =>
mul_nonneg (by
      unfold bpzNearWeight; split_ifs
      · exact bpzBaseWeight_nonneg x
      positivity) (by positivity)) (mul_nonneg hC0 (by
      have : 0 < β + 2 := by linarith
      positivity)) (hC r hr (hrr.trans (by simp)) z hz ε hε0 hε1 β hβ)

/-- A small radius making `K (2r)^p` small. -/
theorem bpz_exists_small_radius {K p r₁ η : ℝ} (hp : 0 < p) (hr₁ : 0 < r₁) (hη : 0 < η) :
    ∃ r , 0 < r ∧ r ≤ r₁ ∧ K * (2 * r) ^ p ≤ η := by
  obtain ⟨r, hr1, hr2⟩ := (((show Tendsto (fun r : ℝ => K * (2 * r) ^ p) _ _ by
      have := ((show Tendsto _ (𝓝[>] (0 : ℝ)) _ by
          have : Tendsto (fun r : ℝ => 2 * r) _ (𝓝 (2 * 0)) :=
            (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hp).const_mul K
      grind).eventually (gt_mem_nhds hη)).and (Ioc_mem_nhdsGT hr₁)).exists
  grind

/-- The almost sure data used in the dominated convergence arguments. -/
theorem bpz_tendsto_mom0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℂ} (hMm : Measurable M) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {z₀ : ℂ}
    {Y : Ω → ℝ} (hYint : Integrable (fun ω => Y ω ^ (-s)) P)
    (hgood : ∀ᵐ ω ∂P, 0 < Y ω ∧ Integrable w (M ω) ∧
      Integrable (fun x => Complex.normSq (x - z₀) ^ a * w x) (M ω) ∧
      ∀ z , ‖z - z₀‖ ≤ 1 → ∀ ε , 0 ≤ ε → ε ≤ 1 → Y ω ≤ bpzSoftMassReal a ε w (M ω) z)
    {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1) (hε : Tendsto εs atTop (𝓝 0))
    {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => ∫ ω, bpzSoftMassReal a (εs n) w (M ω) (zs n) ^ (-s) ∂P) atTop
      (𝓝 (∫ ω, bpzSoftMassReal a 0 w (M ω) z₀ ^ (-s) ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n =>
                                                                             (((bpz_measurable_softMassReal a _ hw _).comp hMm).pow_const _).aestronglyMeasurable) ?_ hYint ?_
  · filter_upwards [ (tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually (ge_mem_nhds one_pos) ] with n hn
    filter_upwards [hgood] with ω hω
    obtain ⟨hY, -, -, hlow⟩ := hω
    grind [Real.norm_of_nonneg, Real.rpow_nonneg, bpzRpow_neg_le]
  · filter_upwards [hgood] with ω hω
    obtain ⟨hY, hintw, hint, hlow⟩ := hω
    exact (bpz_tendsto_softMassReal ha ha1 hw hintw hε0 hε1 hε hw0 hint hz).rpow_const (Or.inl (hY.trans_le (hlow z₀ (by simp) 0 le_rfl zero_le_one)).ne')

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The almost sure data at a regular root `z₀`, with an integrable lower bound `Y` of the mass
at all roots within distance `1` of `z₀`. -/
theorem bpz_moment_setup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) :
    ∃ Y : Ω → ℝ, Integrable (fun ω => Y ω ^ (-s)) P ∧
      ∀ᵐ ω ∂P, (∀ x, M ω {x} = 0) ∧ 0 < Y ω ∧ Integrable (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) ∧
        Integrable (fun x => Complex.normSq (x - z₀) ^ (γ * χ / 2) *
          bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
        ∀ z , ‖z - z₀‖ ≤ 1 → ∀ ε , 0 ≤ ε → ε ≤ 1 →
          Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
            bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
          Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z := by
  obtain ⟨Y, -, hYpos, hYint, hYle⟩ := bpz_farBall_lower   
     P X hX hγ hγ2 M hM hMm (R := ‖z₀‖ + 1) (by positivity) hs
  refine ⟨Y, hYint, ?_⟩
  filter_upwards [(show ∀ᵐ ω ∂P, (∀ x, M ω _ = 0) ∧ Integrable (bpzBaseWeight γ χ α₁ α₂ α₃) _ ∧ Integrable (fun x => Complex.normSq (x - z₀) ^ (γ * χ / 2) * bpzBaseWeight γ χ α₁ α₂ α₃ x) _ by
      filter_upwards [gmc_noAtoms_ae hX hγ hγ2 hM hMm,
        bpz_fourPoint_integrable_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ hz0 hz1,
        bpzMass_lt_top_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ 1 z₀ hz0 hz1] with ω h0 h1 h2
      refine ⟨h0, ?_, ?_⟩
      · refine (show Integrable (bpzSoftWeight γ χ α₁ α₂ α₃ 1 z₀) _ by
            refine ⟨(measurable_bpzSoftWeight ..).aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (bpzSoftWeight_nonneg 1 z₀))]
            assumption).mono' measurable_bpzBaseWeight.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (bpzBaseWeight_nonneg x)]
        exact le_mul_of_one_le_left (bpzBaseWeight_nonneg x) (by
            refine Real.one_le_rpow ?_ (by positivity)
            grind [Complex.normSq_nonneg])
      · rw [← show bpzSoftWeight γ χ α₁ α₂ α₃ 0 z₀ = fun x => Complex.normSq _ ^ (γ * χ / 2) *
            bpzBaseWeight .. by
            funext x
            simp [bpzSoftWeight]]
        assumption), hYpos]
    with ω hω hY
  obtain ⟨h0, hintw, hint⟩ := hω
  refine ⟨h0, hY, hintw, hint, fun z hz ε hε0 hε1 => ?_⟩
  have hintz := bpzSoft_integrable_near (by positivity) ha1 measurable_bpzBaseWeight hintw hε0 hε1 bpzBaseWeight_nonneg hint hz
  refine ⟨hintz, hYle ω z ?_ ε hε0 hε1 hintz⟩
  have := norm_le_norm_add_norm_sub' z z₀
  linarith

/-- Bounds at a fixed softening and root for the first moment field and its far part. -/
theorem bpz_momField1_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) {Y : Ω → ℝ} (hYint : Integrable (fun ω => Y ω ^ (-s)) P)
    (hG : ∀ᵐ ω ∂P, (∀ x, M ω {x} = 0) ∧ 0 < Y ω ∧
        ∀ z , ‖z - z₀‖ ≤ 1 → ∀ ε , 0 ≤ ε → ε ≤ 1 →
          Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
            bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
          Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) :
    ∃ r₀ , 0 < r₀ ∧ ∃ C , 0 ≤ C ∧ ∀ r , 0 < r → r ≤ r₀ → ∀ ε , 0 ≤ ε → ε ≤ 1 →
      ∀ z , ‖z - z₀‖ ≤ min 1 (r / 2) →
        Integrable (fun ω => bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P ∧
        Integrable (fun ω => bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z) P ∧
        ∫ ω, ‖bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z -
          bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z‖ ∂P ≤
          s * (2 * (γ * χ / 2)) * (C * (2 * Real.pi * (2 * r) ^ (2 * (γ * χ / 2) - 1 + 2) /
            (2 * (γ * χ / 2) - 1 + 2))) ∧
        ∀ᵐ ω ∂P, ‖bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z‖ ≤
          s * (4 * (γ * χ / 2) / r) * Y ω ^ (-s) := by
  have ha : 0 < γ * χ / 2 := by positivity
  obtain ⟨r₀, hr₀, C, hC0, hC⟩ := bpz_near_real_bound P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃
    hs hz0 hz1
  refine ⟨r₀, hr₀, C, hC0, fun r hr hrr ε hε0 hε1 z hz => ?_⟩
  have hz1'  := hz.trans (min_le_left _ _)
  have hz2'  := hz.trans (min_le_right _ _)
  obtain ⟨hBint, hB, hnear⟩ := hC r hr hrr z hz2' ε hε0 hε1 (2 * (γ * χ / 2) - 1)
    (by linarith)
  refine bpz_momField1_near hMm ha ha1 hs measurable_bpzBaseWeight bpzBaseWeight_nonneg hr hz2'
    hYint ?_ hnear hBint hB
  filter_upwards [hG] with ω h
  grind

/-- Bounds at a fixed softening and root for the second moment field and its far part. -/
theorem bpz_momField2_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) {Y : Ω → ℝ} (hYint : Integrable (fun ω => Y ω ^ (-s)) P)
    (hG : ∀ᵐ ω ∂P, (∀ x, M ω {x} = 0) ∧ 0 < Y ω ∧
        ∀ z , ‖z - z₀‖ ≤ 1 → ∀ ε , 0 ≤ ε → ε ≤ 1 →
          Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
            bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
          Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) :
    ∃ r₀ , 0 < r₀ ∧ ∃ C , 0 ≤ C ∧ ∀ r , 0 < r → r ≤ r₀ → ∀ ε , 0 ≤ ε → ε ≤ 1 →
      ∀ z , ‖z - z₀‖ ≤ min 1 (r / 2) →
        Integrable (fun ω => bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P ∧
        Integrable (fun ω => bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z) P ∧
        ∫ ω, ‖bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z -
          bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z‖ ∂P ≤
          (4 * (γ * χ / 2) ^ 2 * s * (s + 1) +
              s * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2))) *
            (C * (2 * Real.pi * (2 * r) ^ (2 * (γ * χ / 2) - 2 + 2) /
              (2 * (γ * χ / 2) - 2 + 2))) +
          16 * (γ * χ / 2) ^ 2 * s * (s + 1) / r *
            (C * (2 * Real.pi * (2 * r) ^ (2 * (γ * χ / 2) - 1 + 2) /
              (2 * (γ * χ / 2) - 1 + 2))) ∧
        ∀ᵐ ω ∂P, ‖bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z‖ ≤
          (s * (s + 1) * (4 * (γ * χ / 2) / r) ^ 2 +
            s * (4 * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2)) / r ^ 2)) *
            Y ω ^ (-s) := by
  have ha : 0 < γ * χ / 2 := by positivity
  obtain ⟨r₀, hr₀, C, hC0, hC⟩ := bpz_near_real_bound P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃
    hs hz0 hz1
  refine ⟨r₀, hr₀, C, hC0, fun r hr hrr ε hε0 hε1 z hz => ?_⟩
  have hz1'  := hz.trans (min_le_left _ _)
  have hz2'  := hz.trans (min_le_right _ _)
  obtain ⟨hB1int, hB1, hnear1⟩ := hC r hr hrr z hz2' ε hε0 hε1 (2 * (γ * χ / 2) - 1)
    (by linarith)
  obtain ⟨hB2int, hB2, hnear2⟩ := hC r hr hrr z hz2' ε hε0 hε1 (2 * (γ * χ / 2) - 2)
    (by linarith)
  refine bpz_momField2_near hMm ha ha1 hs measurable_bpzBaseWeight bpzBaseWeight_nonneg hr hz2'
    hYint ?_ hnear1 hnear2 hB1int hB1 hB2int hB2
  filter_upwards [hG] with ω h
  grind

/-- Rewriting the second-field bound as a multiple of `(2r)^{2a}`. -/
theorem bpz_mom2_bound_eq {a s C r K₂ : ℝ} (hr : 0 < r) :
    (4 * a ^ 2 * s * (s + 1) + s * K₂) * (C * (2 * Real.pi * (2 * r) ^ (2 * a - 2 + 2) /
        (2 * a - 2 + 2))) +
      16 * a ^ 2 * s * (s + 1) / r * (C * (2 * Real.pi * (2 * r) ^ (2 * a - 1 + 2) /
        (2 * a - 1 + 2))) =
    ((4 * a ^ 2 * s * (s + 1) + s * K₂) * (C * (2 * Real.pi) / (2 * a - 2 + 2)) +
      32 * a ^ 2 * s * (s + 1) * (C * (2 * Real.pi) / (2 * a - 1 + 2))) *
        (2 * r) ^ (2 * a - 2 + 2) := by
  have e : (2 * r) ^ (2 * a - 1 + 2) = (2 * r) ^ (2 * a - 2 + 2) * (2 * r) := by
    rw [show 2 * a - 1 + 2 =  2 * a - 2 + 2  + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
  grind

/-- Convergence of the first moment field along `(εₙ, zₙ) → (0, z₀)`. -/
theorem bpz_tendsto_momField1_gmc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1)
    (hε : Tendsto εs atTop (𝓝 0)) {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => ∫ ω, bpzMomField1 (γ * χ / 2) s (εs n) (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) (zs n) ∂P) atTop
      (𝓝 (∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀ ∂P)) := by
  have ha : 0 < γ * χ / 2 := by positivity
  obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  have hG' : ∀ᵐ ω ∂P, (∀ x, M ω {x} = 0) ∧ 0 < Y ω ∧
      ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
          bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
        Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z :=
    hG.mono fun ω h => ⟨h.1, h.2.1, h.2.2.2.2⟩
  have hgood : ∀ᵐ ω ∂P, 0 < Y ω ∧ Integrable (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) ∧
      Integrable (fun x => Complex.normSq (x - z₀) ^ (γ * χ / 2) *
        bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
      ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z :=
    hG.mono fun ω h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun z hz ε h0 h1 => (h.2.2.2.2 z hz ε h0 h1).2⟩
  obtain ⟨r₀, hr₀, C, hC0, hQ⟩ := bpz_momField1_bounds P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂
    hα₃ hs hz0 hz1 hYint hG'
  refine bpz_tendsto_integral_of_approx fun η hη => ?_
  obtain ⟨r, hr, hrr, hrη⟩ := bpz_exists_small_radius
    (K := s * (2 * (γ * χ / 2)) * (C * (2 * Real.pi) / (2 * (γ * χ / 2) - 1 + 2)))
    (p := 2 * (γ * χ / 2) - 1 + 2) (by linarith) hr₀ hη
  have hev : ∀ᶠ n in atTop, ‖zs n - z₀‖ ≤ min 1 (r / 2) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually
      (ge_mem_nhds (by positivity))
  refine ⟨fun n ω => bpzMomField1 (γ * χ / 2) s (εs n) (bpzBaseWeight γ χ α₁ α₂ α₃)
      (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) (zs n),
    fun ω => bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z₀,
    by
      have hw : Measurable (bpzBaseWeight γ χ α₁ α₂ α₃) := measurable_bpzBaseWeight
      have hw0 : ∀ x, 0 ≤ (bpzBaseWeight γ χ α₁ α₂ α₃) x := bpzBaseWeight_nonneg
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω => s * (4 * (γ * χ / 2) / r) * Y ω ^ (-s)) (Eventually.of_forall fun n => (bpz_stronglyMeasurable_momField1 hMm (γ * χ / 2) s _ hw
                                             (bpz_measurable_farPart hw z₀ r) _).aestronglyMeasurable) ?_ (hYint.const_mul _) ?_
      · filter_upwards [ (tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually
                           (ge_mem_nhds (lt_min one_pos (half_pos hr))) ] with n hn
        filter_upwards [hgood] with ω hω
        obtain ⟨hY, hintw, hint, hlow⟩ := hω
        have hz1  := hn.trans (min_le_left _ _)
        exact norm_bpzMomentField_le hs hY (hlow _ hz1 _ (hε0 n) (hε1 n)) (by positivity) (norm_bpzSoftMassDeriv_far_le ha hr (hn.trans (by simp)) hw0 (bpzSoft_integrable_near ha ha1 hw hintw (hε0 n) (hε1 n) hw0 hint hz1))
      · filter_upwards [hgood] with ω hω
        obtain ⟨hY, hintw, hint, hlow⟩ := hω
        exact (tendsto_const_nhds.mul ((bpz_tendsto_softMassReal ha ha1 hw hintw hε0 hε1 hε hw0 hint hz).rpow_const (Or.inl (hY.trans_le (hlow z₀ (by simp) 0 le_rfl zero_le_one)).ne'))).smul (bpz_tendsto_softMassDeriv_far ha ha1 hw hintw hr hε0 hε1 hε hw0 hint hz), ?_, ?_⟩
  · filter_upwards [hev] with n hn
    obtain ⟨h1, h2, h3, -⟩ := hQ r hr hrr (εs n) (hε0 n) (hε1 n) (zs n) hn
    grind
  · have h0 : ‖z₀ - z₀‖ ≤ min 1 (r / 2) := by
      rw [sub_self, norm_zero]
      positivity
    obtain ⟨h1, h2, h3, -⟩ := hQ r hr hrr 0 le_rfl zero_le_one z₀ h0
    grind

/-- Convergence of the second moment field along `(εₙ, zₙ) → (0, z₀)`. -/
theorem bpz_tendsto_momField2_gmc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1)
    (hε : Tendsto εs atTop (𝓝 0)) {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => ∫ ω, bpzMomField2 (γ * χ / 2) s (εs n) (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) (zs n) ∂P) atTop
      (𝓝 (∫ ω, bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀ ∂P)) := by
  have ha : 0 < γ * χ / 2 := by positivity
  obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  obtain ⟨r₀, hr₀, C, hC0, hQ⟩ := bpz_momField2_bounds P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂
    hα₃ hs hz0 hz1 hYint (hG.mono fun ω h => ⟨h.1, h.2.1, h.2.2.2.2⟩ : ∀ᵐ ω ∂P, (∀ x, M ω {x} = 0) ∧ 0 < Y ω ∧
      ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
          bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
        Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z)
  refine bpz_tendsto_integral_of_approx fun η hη => ?_
  obtain ⟨r, hr, hrr, hrη⟩ := bpz_exists_small_radius
    
    (p := 2 * (γ * χ / 2) - 2 + 2) (by linarith) hr₀ hη
  have hbound := (bpz_mom2_bound_eq (a := γ * χ / 2) (s := s) (C := C)
    (K₂ := 4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2)) hr).le.trans hrη
  refine ⟨fun n ω => bpzMomField2 (γ * χ / 2) s (εs n) (bpzBaseWeight γ χ α₁ α₂ α₃)
      (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) (zs n),
    fun ω => bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z₀,
    by
      have hw : Measurable (bpzBaseWeight γ χ α₁ α₂ α₃) := measurable_bpzBaseWeight
      have hw0 : ∀ x, 0 ≤ (bpzBaseWeight γ χ α₁ α₂ α₃) x := bpzBaseWeight_nonneg
      have hgood : ∀ᵐ ω ∂P, 0 < Y ω ∧ Integrable (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) ∧ Integrable (fun x => Complex.normSq (x - z₀) ^ (γ * χ / 2) * (bpzBaseWeight γ χ α₁ α₂ α₃) x) (M ω) ∧ ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z := (hG.mono fun ω h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun z hz ε h0 h1 => (h.2.2.2.2 z hz ε h0 h1).2⟩ : ∀ᵐ ω ∂P, 0 < Y ω ∧ Integrable (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) ∧ Integrable (fun x => Complex.normSq (x - z₀) ^ (γ * χ / 2) * bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧ ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z)
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω => (s * (s + 1) * (4 * (γ * χ / 2) / r) ^ 2 + s * (4 * (4 * (γ * χ / 2) * (1 - (γ * χ / 2)) + 2 * (γ * χ / 2)) / r ^ 2)) *
          Y ω ^ (-s)) (Eventually.of_forall fun n => (bpz_stronglyMeasurable_momField2 hMm (γ * χ / 2) s _ hw
                   (bpz_measurable_farPart hw z₀ r) _).aestronglyMeasurable) ?_ (hYint.const_mul _) ?_
      · filter_upwards [ (tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually
                           (ge_mem_nhds (lt_min one_pos (half_pos hr))) ] with n hn
        filter_upwards [hgood] with ω hω
        obtain ⟨hY, hintw, hint, hlow⟩ := hω
        have hz1  := hn.trans (min_le_left _ _)
        have hz2  := hn.trans (min_le_right _ _)
        have hintz := bpzSoft_integrable_near ha ha1 hw hintw (hε0 n) (hε1 n) hw0 hint hz1
        exact norm_bpzMomentField2_le hs hY (hlow _ hz1 _ (hε0 n) (hε1 n)) (by positivity) (norm_bpzSoftMassDeriv_far_le ha hr hz2 hw0 hintz) (norm_bpzSoftMassDeriv2_far_le ha ha1 hr hz2 hw0 hintz)
      · filter_upwards [hgood] with ω hω
        obtain ⟨hY, hintw, hint, hlow⟩ := hω
        have hI := bpz_tendsto_softMassReal ha ha1 hw hintw hε0 hε1 hε hw0 hint hz
        have hpos  :=
          hY.trans_le (hlow z₀ (by simp) 0 le_rfl zero_le_one)
        exact ((tendsto_const_nhds.mul (hI.rpow_const (Or.inl hpos.ne'))).smul
          ((((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).continuous₂.comp
               (continuous_id.prodMk continuous_id)).tendsto _).comp (bpz_tendsto_softMassDeriv_far ha ha1 hw hintw hr hε0 hε1 hε hw0 hint hz))).add
          ((tendsto_const_nhds.mul (hI.rpow_const (Or.inl hpos.ne'))).smul (by
            refine bpz_tendsto_integral_far (K := 4 * (4 * (γ * χ / 2) * (1 - (γ * χ / 2)) + 2 * (γ * χ / 2)) / r ^ 2) ha ha1 hw (by positivity) hintw hr hε0 hε1 hε hw0 hint (fun ε x => bpzSoftDeriv2 (γ * χ / 2) ε x) (fun ε z => bpzSoftDeriv2_aestronglyMeasurable (a := γ * χ / 2) (ε := ε) (z := z) (m := M ω)) ?_ ?_ hz
            · intro x hx
              exact continuousAt_bpzSoftDeriv2 x (bpzSoft_base_pos_of_le_norm hr hx)
            · intro ε x z hx hz
              have h := norm_bpzSoftDeriv2_le_far (ε := ε) ha ha1 (half_pos hr)
                (bpzSoft_half_le_norm_sub hz hx)
              have e : (4 * (γ * χ / 2) * (1 - (γ * χ / 2)) + 2 * (γ * χ / 2)) / (r / 2) ^ 2 =
                  4 * (4 * (γ * χ / 2) * (1 - (γ * χ / 2)) + 2 * (γ * χ / 2)) / r ^ 2 := by ring
              grind)), ?_, ?_⟩
  · filter_upwards [ (tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually
                       (ge_mem_nhds (lt_min one_pos (half_pos hr))) ] with n hn
    obtain ⟨h1, h2, h3, -⟩ := hQ r hr hrr (εs n) (hε0 n) (hε1 n) (zs n) hn
    grind
  · obtain ⟨h1, h2, h3, -⟩ := hQ r hr hrr 0 le_rfl zero_le_one z₀ (by
        grind [norm_zero, le_min])
    grind

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The plane without the roots `0` and `1` is open. -/
theorem bpz_isOpen_regularPlane : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
  have : {z  | z ≠ 0 ∧ z ≠ 1} = {z  | z ≠ 0} ∩ {z : ℂ | z ≠ 1} := rfl
  rw [this]
  exact isOpen_ne.inter isOpen_ne

/-- Bounds on the expectations of the moment fields, uniform near `z₀` and in the softening. -/
theorem bpz_momField_uniform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) :
    ∃ ρ , 0 < ρ ∧ ∃ K , ∀ ε , 0 ≤ ε → ε ≤ 1 → ∀ z , ‖z - z₀‖ < ρ →
      ‖∫ ω, bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P‖ ≤ K ∧
      ‖∫ ω, bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P‖ ≤ K := by
  obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  have hG' : ∀ᵐ ω ∂P, _ ∧ _ ∧
      _ :=
    hG.mono fun ω h => ⟨h.1, h.2.1, h.2.2.2.2⟩
  obtain ⟨r₁, hr₁, C₁, -, hQ1⟩ := bpz_momField1_bounds P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂
    hα₃ hs hz0 hz1 hYint hG'
  obtain ⟨r₂, hr₂, C₂, -, hQ2⟩ := bpz_momField2_bounds P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂
    hα₃ hs hz0 hz1 hYint hG'
  -- an abstract bound: `‖∫ F‖ ≤ ∫ ‖F - G‖ + c ∫ Y^{-s}`
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F G : Ω → E) (c : ℝ), Integrable F P → Integrable G P →
      (∀ᵐ ω ∂P, ‖G ω‖ ≤ c * Y ω ^ (-s)) →
      ‖∫ ω, F ω ∂P‖ ≤ ∫ ω, ‖F ω - G ω‖ ∂P + c * ∫ ω, Y ω ^ (-s) ∂P := by
    intro E _ _ _ F G c hF hG hb
    calc _ ≤ _ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω,  ‖F ω - G ω‖ + c * Y ω ^ (-s)  ∂P := by
          refine integral_mono_ae hF.norm ((hF.sub hG).norm.add (hYint.const_mul c)) ?_
          filter_upwards [hb] with ω h
          exact Eq.trans_le (by simp) ((norm_add_le _ _).trans (add_le_add le_rfl h))
      _ = _ := by
          have hi1 : Integrable (fun ω => ‖_ - G ω‖) P := (hF.sub hG).norm
          have hi2 : Integrable (fun ω => c * _) P := hYint.const_mul c
          rw [integral_add hi1 hi2, integral_const_mul]
  refine ⟨min (min 1 (r₁ / 2)) (min 1 (r₂ / 2)), by positivity, max
      (s * (2 * (γ * χ / 2)) * (C₁ * (2 * Real.pi * (2 * r₁) ^ (2 * (γ * χ / 2) - 1 + 2) /
        (2 * (γ * χ / 2) - 1 + 2))) + s * (4 * (γ * χ / 2) / r₁) * ∫ ω, Y ω ^ (-s) ∂P)
      ((4 * (γ * χ / 2) ^ 2 * s * (s + 1) +
          s * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2))) *
        (C₂ * (2 * Real.pi * (2 * r₂) ^ (2 * (γ * χ / 2) - 2 + 2) /
          (2 * (γ * χ / 2) - 2 + 2))) +
        16 * (γ * χ / 2) ^ 2 * s * (s + 1) / r₂ *
          (C₂ * (2 * Real.pi * (2 * r₂) ^ (2 * (γ * χ / 2) - 1 + 2) /
            (2 * (γ * χ / 2) - 1 + 2))) +
        (s * (s + 1) * (4 * (γ * χ / 2) / r₂) ^ 2 +
          s * (4 * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2)) / r₂ ^ 2)) *
          ∫ ω, Y ω ^ (-s) ∂P), fun ε hε0 hε1 z hz => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hQ1 r₁ hr₁ le_rfl ε hε0 hε1 z (hz.le.trans (by simp))
    refine (key _ _ _ h1 h2 h4).trans (le_trans ?_ (le_max_left ..))
    exact add_le_add h3 le_rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hQ2 r₂ hr₂ le_rfl ε hε0 hε1 z (hz.le.trans (by simp))
    refine (key _ _ _ h1 h2 h4).trans (le_trans ?_ (le_max_right ..))
    exact add_le_add h3 le_rfl

/-- Sequential continuity at regular roots gives continuity on the regular plane. -/
theorem bpz_continuousOn_of_seq {F : Type*} [TopologicalSpace F] {g : ℂ → F}
    (h : ∀ z₀ , z₀ ≠ 0 → z₀ ≠ 1 → ∀ zs : ℕ → ℂ, Tendsto zs atTop (𝓝 z₀) →
      Tendsto (fun n => g (zs n)) atTop (𝓝 (g z₀))) :
    ContinuousOn g {z  | z ≠ 0 ∧ z ≠ 1} := by
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  exact tendsto_nhds_iff_seq_tendsto.mpr (h z₀ hz₀.1 hz₀.2)

/-- The expectation of the second moment field at `ε = 0` is continuous on the regular plane. -/
theorem bpz_continuousOn_momField2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun z => ∫ ω, bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) {z  | z ≠ 0 ∧ z ≠ 1} :=
  bpz_continuousOn_of_seq fun _ hz0 hz1 _ =>
    bpz_tendsto_momField2_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
      (fun _ => le_rfl) (fun _ => zero_le_one) tendsto_const_nhds

/-- The softening parameters `1/(n+1)`. -/
theorem bpz_softSeq_props :
    (∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1)) ∧ (∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1) ∧
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  refine ⟨fun n => by positivity, fun n => ?_, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  bound

/-- Derivatives of the softened moments, at a regular root. -/
theorem bpz_hasFDerivAt_softMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 < s) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) :
    HasFDerivAt (fun z => ∫ ω, bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃)
        (M ω) z ^ (-s) ∂P)
      (∫ ω, bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀ ∂P) z₀ ∧
    HasFDerivAt (fun z => ∫ ω, bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P)
      (∫ ω, bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀ ∂P) z₀ := by
  obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le
    hz0 hz1
  have hw := measurable_bpzBaseWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
  have hmeasI : ∀ z, AEStronglyMeasurable (fun ω => bpzSoftMassReal (γ * χ / 2) ε
      _ _ z) P := fun z =>
    ((bpz_measurable_softMassReal _ ε hw z).comp hMm).aestronglyMeasurable
  have hmeasD : ∀ z, AEStronglyMeasurable (fun ω => bpzSoftMassDeriv (γ * χ / 2) ε
      _ _ z) P := fun z =>
    ((bpz_stronglyMeasurable_softMassDeriv _ ε hw z).comp_measurable hMm).aestronglyMeasurable
  have hint : ∀ᵐ ω ∂P, Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ (γ * χ / 2) *
      bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) := by
    filter_upwards [hG] with ω h
    exact (h.2.2.2.2 z₀ (by simp) ε hε.le hε1).1
  have hYpos  := hG.mono fun ω h => h.2.1
  have hlow : ∀ᵐ ω ∂P, ∀ z ∈ Metric.ball z₀ 1, Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z := by
    filter_upwards [hG] with ω h z hz
    grind [Metric.mem_ball, dist_eq_norm]
  exact ⟨by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P)
        (F := fun z ω => bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) _ z ^ (-s))
        (F' := fun z ω => (-s * bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ^ (-s - 1)) •
          bpzSoftMassDeriv (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z)
        (bound := fun ω => s * (2 * |(γ * χ / 2)| / ε) * Y ω ^ (-s))
        (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall fun z =>
                                       ((hmeasI z).aemeasurable.pow_const _).aestronglyMeasurable) (by
          refine Integrable.mono' hYint ((hmeasI z₀).aemeasurable.pow_const _).aestronglyMeasurable ?_
          filter_upwards [hYpos, hlow] with ω hY hl
          have h1 := hl z₀ (Metric.mem_ball_self one_pos)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
          exact bpzRpow_neg_le hs.le hY h1) ((((hmeasI z₀).aemeasurable.pow_const _).const_mul _).aestronglyMeasurable.smul
                                             (hmeasD z₀)) ?_ (hYint.const_mul _) ?_
      · filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
        exact norm_bpzSoftMassField_le hε hs.le hw bpzBaseWeight_nonneg (integrable_bpzSoftMass_of hε hw bpzBaseWeight_nonneg hω z) hY
          (hl z hz)
      · filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
        exact (hasFDerivAt_bpzSoftMassReal hε hw bpzBaseWeight_nonneg (integrable_bpzSoftMass_of hε hw bpzBaseWeight_nonneg hω z)).rpow_const (Or.inl (hY.trans_le (hl z hz)).ne'),
    by
      have hw0 : ∀ x, 0 ≤ (bpzBaseWeight γ χ α₁ α₂ α₃) x := bpzBaseWeight_nonneg
      have hmeasD2 : AEStronglyMeasurable (fun ω => bpzSoftMassDeriv2 (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀) P := ((bpz_stronglyMeasurable_softMassDeriv2 _ ε hw z₀).comp_measurable hMm).aestronglyMeasurable
      have hz₀ : z₀ ∈ _ := Metric.mem_ball_self one_pos
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P)
        (F := fun z ω => (-s * bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) _ z ^ (-s - 1)) •
          bpzSoftMassDeriv (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) _ z)
        (F' := fun z ω => (s * (s + 1) * bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ^ (-s - 2)) •
              (bpzSoftMassDeriv (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z).smulRight (bpzSoftMassDeriv (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) +
            (-s * bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ^ (-s - 1)) • bpzSoftMassDeriv2 (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z)
        (bound := fun ω => (s * (s + 1) * (2 * |(γ * χ / 2)| / ε) ^ 2 +
          s * ((4 * |(γ * χ / 2) * ((γ * χ / 2) - 1)| + 2 * |(γ * χ / 2)|) / ε ^ 2)) * Y ω ^ (-s))
        (Metric.ball_mem_nhds z₀ one_pos) (eventually_of_mem (Metric.ball_mem_nhds z₀ one_pos) fun z hz =>
                                       (((hmeasI z).aemeasurable.pow_const _).const_mul _).aestronglyMeasurable.smul
                                         (((fun z x => hmeasD z) : ∀ z ∈ Metric.ball z₀ 1, AEStronglyMeasurable (fun ω => bpzSoftMassDeriv (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P) z hz)) (by
          refine Integrable.mono' (hYint.const_mul (s * (2 * |(γ * χ / 2)| / ε))) (((((hmeasI z₀).aemeasurable.pow_const _).const_mul _).aestronglyMeasurable).smul
                                                                     (((fun z x => hmeasD z) : ∀ z ∈ Metric.ball z₀ 1, AEStronglyMeasurable (fun ω => bpzSoftMassDeriv (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P) z₀ hz₀)) ?_
          · filter_upwards [hint, hYpos, hlow] with ω hω hY hl
            apply norm_bpzSoftMassField_le <;> grind) (by
          have hmeasI := (hmeasI z₀)
          have h2  := ((hmeasI.aemeasurable.pow_const (-s - 2)).const_mul (s * (s + 1))).aestronglyMeasurable
          have h1  :=
            ((hmeasI.aemeasurable.pow_const (-s - 1)).const_mul (-s)).aestronglyMeasurable
          fun_prop) ?_ (hYint.const_mul _) ?_
      · filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
        have hint := (integrable_bpzSoftMass_of hε hw hw0 hω z)
        exact norm_bpzMomentField2_le hs.le hY (hl z hz) (by positivity) (norm_bpzSoftMassDeriv_le hε hw hw0 hint)
                ((rfl.trans_le (norm_integral_le_integral_norm _)).trans ((integral_mono (show Integrable (fun x => (bpzBaseWeight γ χ α₁ α₂ α₃) x • bpzSoftDeriv2 (γ * χ / 2) ε x z) (M ω) by
            refine Integrable.mono' (by fun_prop) ?_
              (Eventually.of_forall fun x => bpzSoftDeriv2_norm_smul_le_self hε x hw0 z)
            exact hw.aestronglyMeasurable.smul (bpzSoftDeriv2_continuous_left (a := γ * χ / 2) hε z).aestronglyMeasurable).norm (by fun_prop) fun x => bpzSoftDeriv2_norm_smul_le_self hε x hw0 z).trans_eq (integral_const_mul _ _)))
      · filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
        have hint := (integrable_bpzSoftMass_of hε hw hw0 hω z)
        exact hasFDerivAt_bpzMomentField s (hasFDerivAt_bpzSoftMassReal hε hw hw0 hint)
                (by
            refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (M ω))
              (F := fun z x => (bpzBaseWeight γ χ α₁ α₂ α₃) x • bpzSoftDeriv (γ * χ / 2) ε x z)
              (F' := fun z x => (bpzBaseWeight γ χ α₁ α₂ α₃) x • bpzSoftDeriv2 (γ * χ / 2) ε x z)
              (bound := fun x => (4 * |(γ * χ / 2) * ((γ * χ / 2) - 1)| + 2 * |(γ * χ / 2)|) / ε ^ 2 * (2 * (1 + 1 / ε ^ 2)) ^ |(γ * χ / 2)| *
                ((Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) * (bpzBaseWeight γ χ α₁ α₂ α₃) x))
              (Metric.ball_mem_nhds z one_pos) (Eventually.of_forall fun z =>
                                             hw.aestronglyMeasurable.smul (bpzSoftDeriv_continuous_left (a := γ * χ / 2) hε z).aestronglyMeasurable) (bpzSoftMassDeriv_integrable_integrand hε hw hw0 hint) (hw.aestronglyMeasurable.smul (bpzSoftDeriv2_continuous_left (a := γ * χ / 2) hε z).aestronglyMeasurable) ?_ (hint.const_mul _) ?_
            · refine Eventually.of_forall fun x z hz => ?_
              rw [Metric.mem_ball', dist_eq_norm] at hz
              refine (bpzSoftDeriv2_norm_smul_le_self hε x hw0 z).trans ?_
              exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bpzSoft_rpow_le_of_norm_le_one (a := γ * χ / 2) hε x _ hz.le) (hw0 x)) (by positivity)).trans_eq (by ring)
            · refine Eventually.of_forall fun x z _ => ?_
              exact (hasFDerivAt_bpzSoftDeriv (a := γ * χ / 2) x z (bpzSoft_base_pos hε x z)).const_smul ((bpzBaseWeight γ χ α₁ α₂ α₃) x)) (hY.trans_le (hl z hz))⟩

/-- **Two derivatives of the negative moment.** On the regular plane, `z ↦ E[I(z)^{-s}]` has
derivative the expectation of the first moment field, which in turn has derivative the
expectation of the second moment field. -/
theorem bpz_hasFDerivAt_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 < s) :
    (∀ z ∈ {z  | z ≠ 0 ∧ z ≠ 1},
      HasFDerivAt (fun z => ∫ ω, bpzSoftMassReal (γ * χ / 2) 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (M ω) z ^ (-s) ∂P)
        (∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) z) ∧
     ∀ z ∈ {z  | z ≠ 0 ∧ z ≠ 1},
      HasFDerivAt (fun z => ∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P)
        (∫ ω, bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) z  := by
  obtain ⟨hεpos, hεle, hεlim⟩ := bpz_softSeq_props
  have hbd : ∀ z ∈ {z  | z ≠ 0 ∧ z ≠ 1}, ∃ r > 0, ∃ C , ∀ n : ℕ, ∀ w ∈ Metric.ball z r,
      ‖∫ ω, bpzMomField1 (γ * χ / 2) s (1 / (n + 1)) (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) w ∂P‖ ≤ C ∧
      ‖∫ ω, bpzMomField2 (γ * χ / 2) s (1 / (n + 1)) (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) w ∂P‖ ≤ C := by
    intro z hz
    obtain ⟨ρ, hρ, K, hK⟩ := bpz_momField_uniform P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃
      hs.le hz.1 hz.2
    refine ⟨ρ, hρ, K, fun n w hw => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    apply hK <;> grind
  have h1 := bpz_hasFDerivAt_of_tendsto_deriv 
    
    
    bpz_isOpen_regularPlane
    (fun n z hz => (bpz_hasFDerivAt_softMoments P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs
      (hεpos n) (hεle n) hz.1 hz.2).1)
    (fun z hz => (by
      obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1 hz.2
      refine bpz_tendsto_mom0 hMm (by positivity) ha1 hs.le measurable_bpzBaseWeight bpzBaseWeight_nonneg hYint ?_
        (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds
      filter_upwards [hG] with ω h
      grind))
    (fun z hz => bpz_tendsto_momField1_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1
      hz.2 (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds)
    (fun z hz => by
      obtain ⟨r, hr, C, hC⟩ := hbd z hz
      exact ⟨r, hr, C, fun n w hw => (hC n w hw).1⟩)
    (bpz_continuousOn_of_seq fun _ hz0 hz1 _ =>
       bpz_tendsto_momField1_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz0 hz1
         (fun _ => le_rfl) (fun _ => zero_le_one) tendsto_const_nhds)
  have h2 := bpz_hasFDerivAt_of_tendsto_deriv 
    
    
    bpz_isOpen_regularPlane
    (fun n z hz => (bpz_hasFDerivAt_softMoments P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs
      (hεpos n) (hεle n) hz.1 hz.2).2)
    (fun z hz => bpz_tendsto_momField1_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1
      hz.2 (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds)
    (fun z hz => bpz_tendsto_momField2_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1
      hz.2 (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds)
    (fun z hz => by
      obtain ⟨r, hr, C, hC⟩ := hbd z hz
      exact ⟨r, hr, C, fun n w hw => (hC n w hw).2⟩)
    (bpz_continuousOn_momField2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le)
  grind

end DOZZ.Proofs

end
