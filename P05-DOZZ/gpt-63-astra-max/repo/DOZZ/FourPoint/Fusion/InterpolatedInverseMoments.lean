/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Fusion.RootOnlyPieces
public import DOZZ.Hypergeom.Planar.WirtingerIntegral

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # The inverse expectation appearing in the scaled fusion integrand -/

/-- The fused subcritical charge leaves room for a small positive moment. -/
theorem fusion_small_moment_order (γ α₁ : ℝ) (hγ : 0 < γ) (hα₁ : α₁ < 2 / γ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      p < min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2))) := by
  have hgap : 0 < Q γ - (α₁ + γ / 2) := by unfold Q; linarith
  let b := min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2)))
  refine ⟨min 1 b / 2, by positivity, ?_, ?_⟩
  · have := min_le_left 1 b
    linarith
  · have := min_le_right 1 b
    have : 0 < min 1 b := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    linarith

/-- The limiting inverse expectation is finite, as needed for `toReal` continuity. -/
theorem fusionMovingMass_inverse_expectation_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (hs : s ≤ 0) (y : ℂ) :
    (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P) < ⊤ := by
  obtain ⟨C, hC, hbound⟩ := fusionPairMass_inverse_moment_uniform true P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ s hs
  exact (hbound y 0 (by simp)).trans_lt hC

/-! # Joint measurability of the moving inverse expectation -/

theorem fusionPairKernel_joint_measurable (moving : Bool) (γ α₁ α₂ α₃ : ℝ) :
    Measurable (fun q : (ℂ × ℂ) × ℂ => fusionPairKernel moving γ α₁ α₂ α₃ q.1.1 q.1.2 q.2) := by
  have hm : Measurable (fusionInsertion moving) := by
    cases moving
    · exact measurable_const
    exact measurable_id
  have hp : Measurable (fun q : (ℂ × ℂ) × ℂ => (fusionInsertion moving q.1.2, q.2)) := by fun_prop
  exact ENNReal.measurable_ofReal.comp (((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp hp).mul
    ((measurable_pointRootPotential.comp (show Measurable
      (fun q : (ℂ × ℂ) × ℂ => (q.1.1 * q.1.2, q.2)) by fun_prop)).const_mul (γ ^ 2)).exp)

/-! # The bounded factor in the rescaled local rooting integrals -/

/-- The unit-chart cutoff and the remaining insertion weight after `x = y*z`. -/
def fusionScaledFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ s : ℝ) (y z : ℂ) : ℝ :=
  if ‖y * z‖ < 1 / 2 then ‖y * z - 1‖ ^ (-γ * α₂) *
    (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y z (M ω) ^ s ∂P).toReal else 0

theorem fusionScaledFactor_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) :
    Measurable (fun q : ℂ × ℂ => fusionScaledFactor P M γ α₁ α₂ α₃ s q.1 q.2) := by
  apply Measurable.ite
  · measurability
  · have fusionMovingMass_expectation_measurable :
        Measurable (fun q : ℂ × ℂ => ∫⁻ ω,
          fusionPairMass true γ α₁ α₂ α₃ q.1 q.2 (M ω) ^ s ∂P) := by
      let _ : IsProbabilityMeasure P := hX.1
      obtain ⟨N, hN, hf, he⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
      have heq : (fun q : ℂ × ℂ => ∫⁻ ω,
          fusionPairMass true γ α₁ α₂ α₃ q.1 q.2 (M ω) ^ s ∂P) =
          (fun q => ∫⁻ ω,
          fusionPairMass true γ α₁ α₂ α₃ q.1 q.2 (N ω) ^ s ∂P) := by
        funext q
        exact lintegral_congr_ae (he.mono fun ω h => by simp [h])
      exact heq ▸ (Measurable.pow_const (by
        apply measurable_lintegral_finite_family (fun q : (ℂ × ℂ) × Ω => N q.2)
          (hN.comp measurable_snd) (fun q => hf q.2)
          (fun q : ((ℂ × ℂ) × Ω) × ℂ =>
            fusionPairKernel true γ α₁ α₂ α₃ q.1.1.1 q.1.1.2 q.2)
        have hp : Measurable (fun q : ((ℂ × ℂ) × Ω) × ℂ => (q.1.1, q.2)) :=
          (measurable_fst.comp measurable_fst).prodMk measurable_snd
        simpa only [Function.comp_def] using (fusionPairKernel_joint_measurable true γ α₁ α₂ α₃).comp hp) s).lintegral_prod_right'
    exact (((measurable_fst.mul measurable_snd).sub_const 1).norm.pow_const _).mul
      (fusionMovingMass_expectation_measurable).ennreal_toReal
  · exact measurable_const

/-- A uniform inverse moment bound also controls the entire remaining scaled factor. -/
theorem fusionScaledFactor_uniform_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (hs : s ≤ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y z : ℂ, ‖z‖ ≤ 1 →
      |fusionScaledFactor P M γ α₁ α₂ α₃ s y z| ≤ B := by
  obtain ⟨C, hC, hbound⟩ := fusionPairMass_inverse_moment_uniform true P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ s hs
  let b := max ((1 / 2 : ℝ) ^ (-γ * α₂)) ((3 / 2) ^ (-γ * α₂))
  have hb : 0 ≤ b := le_trans (by positivity) (le_max_left _ _)
  refine ⟨b * C.toReal, mul_nonneg hb ENNReal.toReal_nonneg, ?_⟩
  intro y z hz
  dsimp only [fusionScaledFactor]
  split_ifs with hyz
  · have hu : ‖y * z - 1‖ ≤ (3 / 2 : ℝ) := by
      have h := norm_sub_le (y * z) (1 : ℂ)
      rw [norm_one] at h
      linarith
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg)]
    exact mul_le_mul (by
      by_cases he : 0 ≤ -γ * α₂
      · exact (Real.rpow_le_rpow (norm_nonneg _) hu he).trans (le_max_right _ _)
      · refine (Real.rpow_le_rpow_of_nonpos (by norm_num) ?_ (le_of_not_ge he)).trans
          (le_max_left _ _)
        have h := norm_sub_norm_le (1 : ℂ) (y * z)
        rw [norm_one, norm_sub_rev] at h
        linarith) (ENNReal.toReal_mono hC.ne (hbound y z hz))
      ENNReal.toReal_nonneg hb
  · simpa using mul_nonneg hb ENNReal.toReal_nonneg

/-- At each nonzero rescaled root the remaining factor tends to the common inverse expectation. -/
theorem fusionScaledFactor_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (y : ℂ) (hy : y ≠ 0)
    (s : ℝ) (hs : s < 0) :
    Tendsto (fusionScaledFactor P M γ α₁ α₂ α₃ s y) (nhds 0)
      (nhds ((∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P).toReal)) := by
  /- Inverse expectations converge at zero without a first moment assumption on the mass. -/
  have fusionMovingMass_inverse_expectation :
      Tendsto (fun z => ∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y z (M ω) ^ s ∂P)
        (nhds 0) (nhds (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P)) := by
    obtain ⟨p, hp, hp1, hpRange⟩ := fusion_small_moment_order γ α₁ hγ hα₁
    apply tendsto_iff_seq_tendsto.mpr
    intro z hz
    exact fusionMovingMass_inverse_expectation_seq P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p
      hα hα₁ hα₂ hα₃ hp hp1 hpRange y hy z hz s hs
  have hw : Tendsto (‖y * · - 1‖ ^ (-γ * α₂)) (nhds 0) (nhds 1) := by
    have hn : Tendsto (‖y * · - 1‖) (nhds 0) (nhds 1) := by
      have hc : Continuous (y * · - (1 : ℂ)) :=
        (continuous_const.mul continuous_id).sub continuous_const
      simpa using hc.norm.tendsto 0
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp hn
  have hcut : ∀ᶠ z : ℂ in nhds 0, ‖y * z‖ < 1 / 2 := by
    exact ((continuous_const.mul continuous_id).norm.tendsto (0 : ℂ)).eventually_lt_const (by norm_num)
  have h := hw.mul ((ENNReal.continuousAt_toReal (fusionMovingMass_inverse_expectation_finite P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ s hs.le y).ne).tendsto.comp (fusionMovingMass_inverse_expectation))
  simp only [one_mul, Function.comp_def] at h
  apply h.congr'
  filter_upwards [hcut] with z hz
  simp only [fusionScaledFactor, ite_eq_left hz]

/-! # Dominated convergence for the signed rescaled spatial integral -/

/-! # Uniform absolute bounds on scaled spatial integrals -/

/-- The uniform rooted factor bounds every absolutely integrable signed planar kernel. -/
theorem fusionScaledIntegral_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (hs : s ≤ 0) (K : ℂ → ℂ) (hK : Integrable K volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖∫ y : ℂ, K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := fusionScaledFactor_uniform_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s hs
  refine ⟨(∫ y : ℂ, ‖K y‖) * B, mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hB, ?_⟩
  intro z hz
  rw [← integral_mul_const _ _]
  apply norm_integral_le_of_norm_le (hK.norm.mul_const B)
  exact ae_of_all _ fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    bound

/-! # Finiteness of both rooted interpolation endpoints near the collision -/

/-- Local positive moments and exterior domination make this rooted endpoint finite. -/
theorem fusionPairMass_finite_near (moving : Bool) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2))))
    (y z : ℂ) (hy : y ≠ 0) (hz : ‖z‖ ≤ 1 / 16) (hyz : ‖y * z‖ ≤ 1 / 32) :
    ∀ᵐ ω ∂P, fusionPairMass moving γ α₁ α₂ α₃ y z (M ω) ≠ ⊤ := by
  obtain ⟨_, C, hC, hb⟩ := fusion_rootedKernel_smallBall_moment moving P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ p hα hp hp1 hpRange y hy
  have hgood0 : ∀ᵐ ω ∂P, fusionPairGoodMass moving γ α₁ α₂ α₃ y 0 (1 / 16) (M ω) ≠ ⊤ := by
    filter_upwards [fusion_limitingRootedKernel_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃] with ω hω
    exact (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (by
      simpa [fusionPairKernel, fusionInsertion_zero, mul_zero] using hω)).ne
  filter_upwards [(fusion_mass_finite_of_moment (fusionPairBadMass_aemeasurable moving P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y z (1 / 16))
    hp (lt_of_le_of_lt (hb (1 / 16) (by norm_num) le_rfl z (by linarith))
      (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top))), hgood0] with ω hωb hωg
  rw [fusionPairMass_split moving]
  exact ENNReal.add_ne_top.mpr ⟨hωb, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωg) (fusionPairGoodMass_le moving γ α₁ α₂ α₃ y z (1 / 16) (by norm_num) hz
      (by linarith) (by linarith) (M ω))⟩
/-! # Positive segments of extended masses -/

/-- Every nonpositive moment of a convex mass segment is bounded by the two endpoint moments. -/
theorem fusion_convexMass_inverse_bound (a b : ℝ≥0∞) (t s : ℝ)
    (ht : t ∈ Icc 0 1) (hs : s ≤ 0) :
    (ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b) ^ s ≤ a ^ s + b ^ s := by
  have hsum : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
    simp [← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
  rcases le_total a b with hab | hba
  · refine (ennreal_rpow_antitone_of_nonpos ?_ hs).trans le_self_add
    calc
      a = (ENNReal.ofReal t + ENNReal.ofReal (1 - t)) * a := by rw [hsum, one_mul]
      _ ≤ _ := by rw [add_mul]; gcongr
  · exact (ennreal_rpow_antitone_of_nonpos (by
      calc
        b = (ENNReal.ofReal t + ENNReal.ofReal (1 - t)) * b := by rw [hsum, one_mul]
        _ ≤ _ := by rw [add_mul]; gcongr) hs).trans le_add_self

/-- Positive finite endpoints give a positive finite segment, including its endpoints. -/
theorem fusion_convexMass_pos_finite (a b : ℝ≥0∞) (t : ℝ) (ht : t ∈ Icc 0 1)
    (ha0 : a ≠ 0) (hat : a ≠ ⊤) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
    ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b ≠ 0 ∧
      ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b ≠ ⊤ := by
  refine ⟨?_, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hat,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbt⟩⟩
  by_cases ht0 : t = 0
  · simpa [ht0, ENNReal.ofReal_zero, zero_mul, sub_zero, ENNReal.ofReal_one, one_mul, zero_add] using hb0
  · exact ne_of_gt ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (lt_of_le_of_ne ht.1 (Ne.symm ht0))).ne' ha0).trans_le le_self_add)

/-- Convex combinations of finite endpoint masses converging to the same limit also converge
in probability. Independence is not needed. -/
theorem fusion_convexMass_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (a b : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞)
    (ha : ∀ n, AEMeasurable (a n) P) (hb : ∀ n, AEMeasurable (b n) P)
    (haf : ∀ n, ∀ᵐ ω ∂P, a n ω ≠ ⊤) (hbf : ∀ n, ∀ᵐ ω ∂P, b n ω ≠ ⊤)
    (hac : TendstoInMeasure P (fun n ω => (a n ω).toReal) atTop (fun ω => (g ω).toReal))
    (hbc : TendstoInMeasure P (fun n ω => (b n ω).toReal) atTop (fun ω => (g ω).toReal))
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    TendstoInMeasure P (fun n ω =>
      (ENNReal.ofReal t * a n ω + ENNReal.ofReal (1 - t) * b n ω).toReal)
      atTop (fun ω => (g ω).toReal) := by
  let f := fun n ω => t * (a n ω).toReal + (1 - t) * (b n ω).toReal
  have ham : ∀ n, AEStronglyMeasurable (fun ω => (a n ω).toReal) P :=
    fun n => (ha n).ennreal_toReal.aestronglyMeasurable
  have hbm : ∀ n, AEStronglyMeasurable (fun ω => (b n ω).toReal) P :=
    fun n => (hb n).ennreal_toReal.aestronglyMeasurable
  have hc : TendstoInMeasure P f atTop (fun ω => (g ω).toReal) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      ((ham n).const_mul t).add ((hbm n).const_mul _))).mpr
    intro ns hns
    obtain ⟨u, hu, hua⟩ := (exists_seq_tendstoInMeasure_atTop_iff ham).mp hac ns hns
    obtain ⟨v, hv, hvb⟩ := (exists_seq_tendstoInMeasure_atTop_iff hbm).mp hbc (ns ∘ u) (hns.comp hu)
    refine ⟨u ∘ v, hu.comp hv, ?_⟩
    filter_upwards [hua, hvb] with ω hωa hωb
    have h := ((hωa.comp hv.tendsto_atTop).const_mul t).add (hωb.const_mul (1 - t))
    conv at h => arg 3; rhs; ring
    exact h
  apply TendstoInMeasure.congr_left _ hc
  intro n
  filter_upwards [haf n, hbf n] with ω hωa hωb
  simp only [f, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωa)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωb), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

/-! # Vitali convergence for the KRV interpolation segment -/

def fusionInterpolatedMass (γ α₁ α₂ α₃ t : ℝ) (y z : ℂ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal t * fusionPairMass true γ α₁ α₂ α₃ y z μ +
    ENNReal.ofReal (1 - t) * fusionPairMass false γ α₁ α₂ α₃ y z μ
/-- The larger inverse order is uniform over the complete interpolation segment. -/
theorem fusionInterpolatedMass_inverse_uniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (hs : s ≤ 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Icc 0 1, ∀ y z : ℂ, ‖z‖ ≤ 1 →
      (∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t y z (M ω) ^ s ∂P) ≤ C := by
  obtain ⟨C1, hC1, hb1⟩ := fusionPairMass_inverse_moment_uniform true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s hs
  obtain ⟨C2, hC2, hb2⟩ := fusionPairMass_inverse_moment_uniform false P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s hs
  refine ⟨C1 + C2, ENNReal.add_lt_top.mpr ⟨hC1, hC2⟩, ?_⟩
  intro t ht y z hz
  refine le_trans ?_ (add_le_add (hb1 y z hz) (hb2 y z hz))
  exact (lintegral_add_left' ((fusionPairMass_aemeasurable true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y z).pow_const s) _).symm ▸ lintegral_mono fun ω => fusion_convexMass_inverse_bound _ _ t s ht hs
/-- The two rooted endpoints converge to the same mass; uniform larger inverse moments give
Vitali convergence of their interpolated inverse expectation. -/
theorem fusionInterpolatedMass_inverse_expectation_seq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (t : ℝ) (ht : t ∈ Icc 0 1)
    (y : ℂ) (hy : y ≠ 0) (z : ℕ → ℂ) (hz : Tendsto z atTop (nhds 0))
    (s : ℝ) (hs : s < 0) :
    Tendsto (fun n => ∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t y (z n) (M ω) ^ s ∂P)
      atTop (nhds (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P)) := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨p, hp, hp1, hpR⟩ := fusion_small_moment_order γ α₁ hγ hα₁
  obtain ⟨C, hC, hb⟩ := fusionInterpolatedMass_inverse_uniform P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (2 * s) (by linarith)
  have hn : ∀ᶠ n in atTop, ‖z n‖ ≤ 1 / 16 ∧ ‖y * z n‖ ≤ 1 / 32 := by
    have h2 : Tendsto (‖y * z ·‖) atTop (nhds 0) := by
      have hc : Continuous (‖y * ·‖) := by fun_prop
      simpa only [Function.comp_def, mul_zero, norm_zero] using hc.continuousAt.tendsto.comp hz
    exact (((continuous_norm.continuousAt.tendsto.comp hz).eventually_lt_const (by norm_num)).and
      (h2.eventually_lt_const (by norm_num))).mono fun _ h => ⟨h.1.le, h.2.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  let a := fun n ω => fusionPairMass true γ α₁ α₂ α₃ y (z (n + N)) (M ω)
  let b := fun n ω => fusionPairMass false γ α₁ α₂ α₃ y (z (n + N)) (M ω)
  let f := fun n ω => fusionInterpolatedMass γ α₁ α₂ α₃ t y (z (n + N)) (M ω)
  let g := fun ω => fusionPairMass true γ α₁ α₂ α₃ y 0 (M ω)
  have ham : ∀ n, AEMeasurable (a n) P := fun n => fusionPairMass_aemeasurable true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y _
  have hbm : ∀ n, AEMeasurable (b n) P := fun n => gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _ (fusionPairKernel_measurable false _ _ _ _ _ _)
  have hfm : ∀ n, AEMeasurable (f n) P := fun n => (ham n).const_mul _ |>.add ((hbm n).const_mul _)
  have hc := fusion_convexMass_tendstoInMeasure P a b g ham hbm (fun n => fusionPairMass_finite_near true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p
    hα hα₁ hα₂ hα₃ hp hp1 hpR y _ hy (hN _ (Nat.le_add_left N n)).1 (hN _ (Nat.le_add_left N n)).2) (fun n => fusionPairMass_finite_near false P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p
    hα hα₁ hα₂ hα₃ hp hp1 hpR y _ hy (hN _ (Nat.le_add_left N n)).1 (hN _ (Nat.le_add_left N n)).2) (fusionPairMass_tendstoInMeasure_seq true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p
    hα hα₁ hα₂ hα₃ hp hp1 hpR y hy (fun n => z (n + N)) (hz.comp (tendsto_add_atTop_nat N))) (by
    simpa only [b, g, fusionPairMass, fusionPairKernel, fusionInsertion_zero, mul_zero] using
      fusionPairMass_tendstoInMeasure_seq false P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p
        hα hα₁ hα₂ hα₃ hp hp1 hpR y hy (fun n => z (n + N)) (hz.comp (tendsto_add_atTop_nat N))) t ht
  have hfb : ∀ n, ∫⁻ ω, f n ω ^ (2 * s) ∂P ≤ C := fun n => hb t ht y _ (by grind)
  have hgb : ∫⁻ ω, g ω ^ (2 * s) ∂P ≤ C := by
    have he : fusionInterpolatedMass γ α₁ α₂ α₃ t y 0 = fusionPairMass true γ α₁ α₂ α₃ y 0 := by
      funext μ
      unfold fusionInterpolatedMass fusionPairMass fusionPairKernel
      simp only [fusionInsertion_zero, mul_zero, ← add_mul, ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
      simp
    simpa only [he] using hb t ht y 0 (by simp)
  exact (tendsto_add_atTop_iff_nat N).mp
    (momentConv_tendsto_of_rpow_ne_top P f g hfm (by
      simpa only [g, fusionPairMass, fusionPairKernel, fusionInsertion_zero, mul_zero] using
        (fusion_limitingRootedKernel_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃).mono fun _ h => h.ne) hc hs.ne (by rw [mul_div_cancel_right₀ _ hs.ne]; norm_num) hC.ne hfb (fun n =>
      momentConv_ae_rpow_ne_top_of_neg P (f n) (hfm n) hs (by linarith) hC.ne (hfb n)) (momentConv_ae_rpow_ne_top_of_neg P g (fusionPairMass_aemeasurable true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y 0) hs (by linarith) hC.ne hgb))

/-! # Joint measurability of the interpolated inverse expectation -/

/-- Measurability of a rooted mass in an arbitrary finite measurable family. -/
theorem fusionPairMass_family_measurable (moving : Bool) {U : Type*} [MeasurableSpace U]
    (γ α₁ α₂ α₃ : ℝ) (μ : U → Measure ℂ) (hμ : Measurable μ) (hfin : ∀ u, IsFiniteMeasure (μ u))
    (y z : U → ℂ) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun u => fusionPairMass moving γ α₁ α₂ α₃ (y u) (z u) (μ u)) := by
  apply measurable_lintegral_finite_family μ hμ hfin
    (fun q => fusionPairKernel moving γ α₁ α₂ α₃ (y q.1) (z q.1) q.2)
  simpa [Function.comp_def] using (fusionPairKernel_joint_measurable moving γ α₁ α₂ α₃).comp (((hy.comp measurable_fst).prodMk (hz.comp measurable_fst)).prodMk measurable_snd)
/-! # The bounded factor in the rescaled local rooting integrals -/

/-- The unit-chart cutoff and the remaining insertion weight after `x = y*z`. -/
def fusionInterpolatedFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ s t : ℝ) (y z : ℂ) : ℝ :=
  if ‖y * z‖ < 1 / 2 then ‖y * z - 1‖ ^ (-γ * α₂) *
    (∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t y z (M ω) ^ s ∂P).toReal else 0

/-- Joint measurability includes the interpolation time. -/
theorem fusionInterpolatedFactor_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) :
    Measurable (fun q : ℝ × (ℂ × ℂ) => fusionInterpolatedFactor P M γ α₁ α₂ α₃ s q.1 q.2.1 q.2.2) := by
  apply Measurable.ite
  · measurability
  · have fusionInterpolatedMass_expectation_measurable :
        Measurable (fun q : ℝ × (ℂ × ℂ) => ∫⁻ ω,
          fusionInterpolatedMass γ α₁ α₂ α₃ q.1 q.2.1 q.2.2 (M ω) ^ s ∂P) := by
      let _ : IsProbabilityMeasure P := hX.1
      obtain ⟨N, hN, hf, he⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
      have hy : Measurable (fun q : (ℝ × (ℂ × ℂ)) × Ω => q.1.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_fst)
      have hz : Measurable (fun q : (ℝ × (ℂ × ℂ)) × Ω => q.1.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_fst)
      have hm1 := fusionPairMass_family_measurable true γ α₁ α₂ α₃ (fun q : (ℝ × (ℂ × ℂ)) × Ω => N q.2)
        (hN.comp measurable_snd) (fun q => hf q.2) _ _ hy hz
      have ht : Measurable (fun q : (ℝ × (ℂ × ℂ)) × Ω => q.1.1) := measurable_fst.comp measurable_fst
      have heq : (fun q : ℝ × (ℂ × ℂ) => ∫⁻ ω,
          fusionInterpolatedMass γ α₁ α₂ α₃ q.1 q.2.1 q.2.2 (M ω) ^ s ∂P) =
          (fun q => ∫⁻ ω,
          fusionInterpolatedMass γ α₁ α₂ α₃ q.1 q.2.1 q.2.2 (N ω) ^ s ∂P) := by
        funext q
        exact lintegral_congr_ae (he.mono fun ω h => by simp [h])
      exact heq ▸ ((((ENNReal.measurable_ofReal.comp ht).mul hm1).add
        ((ENNReal.measurable_ofReal.comp (measurable_const.sub ht)).mul (fusionPairMass_family_measurable false γ α₁ α₂ α₃ (fun q : (ℝ × (ℂ × ℂ)) × Ω => N q.2)
          (hN.comp measurable_snd) (fun q => hf q.2) _ _ hy hz))).pow_const s).lintegral_prod_right'
    exact ((((measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd)).sub_const (1 : ℂ)).norm.pow_const _).mul
      (fusionInterpolatedMass_expectation_measurable).ennreal_toReal
  · exact measurable_const

/-- A uniform inverse moment bound also controls the entire remaining scaled factor. -/
theorem fusionInterpolatedFactor_uniform_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (hs : s ≤ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z : ℂ, ‖z‖ ≤ 1 →
      |fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z| ≤ B := by
  obtain ⟨C, hC, hbound⟩ := fusionInterpolatedMass_inverse_uniform P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ s hs
  let b := max ((1 / 2 : ℝ) ^ (-γ * α₂)) ((3 / 2) ^ (-γ * α₂))
  have hb : 0 ≤ b := le_trans (by positivity) (le_max_left _ _)
  refine ⟨b * C.toReal, mul_nonneg hb ENNReal.toReal_nonneg, ?_⟩
  intro t ht y z hz
  dsimp only [fusionInterpolatedFactor]
  split_ifs with hyz
  · have hu : ‖y * z - 1‖ ≤ (3 / 2 : ℝ) := by
      have h := norm_sub_le (y * z) (1 : ℂ)
      rw [norm_one] at h
      linarith
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg)]
    exact mul_le_mul (by
      by_cases he : 0 ≤ -γ * α₂
      · exact (Real.rpow_le_rpow (norm_nonneg _) hu he).trans (le_max_right _ _)
      · refine (Real.rpow_le_rpow_of_nonpos (by norm_num) ?_ (le_of_not_ge he)).trans
          (le_max_left _ _)
        have h := norm_sub_norm_le (1 : ℂ) (y * z)
        rw [norm_one, norm_sub_rev] at h
        linarith) (ENNReal.toReal_mono hC.ne (hbound t ht y z hz))
      ENNReal.toReal_nonneg hb
  · simpa using mul_nonneg hb ENNReal.toReal_nonneg

/-- At each nonzero rescaled root the remaining factor tends to the common inverse expectation. -/
theorem fusionInterpolatedFactor_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (t : ℝ) (ht : t ∈ Set.Icc 0 1) (y : ℂ) (hy : y ≠ 0)
    (s : ℝ) (hs : s < 0) :
    Tendsto (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y) (nhds 0)
      (nhds ((∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P).toReal)) := by
  have he : Tendsto (fun z => ∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t y z (M ω) ^ s ∂P)
      (nhds 0) (nhds (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P)) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro z hz
    exact fusionInterpolatedMass_inverse_expectation_seq P X hX γ hγ hγ2 M hM α₁ α₂ α₃
      hα hα₁ hα₂ hα₃ t ht y hy z hz s hs
  have hw : Tendsto (‖y * · - 1‖ ^ (-γ * α₂)) (nhds 0) (nhds 1) := by
    have hn : Tendsto (‖y * · - 1‖) (nhds 0) (nhds 1) := by
      have hc : Continuous (y * · - (1 : ℂ)) :=
        (continuous_const.mul continuous_id).sub continuous_const
      simpa using hc.norm.tendsto 0
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp hn
  have hcut : ∀ᶠ z : ℂ in nhds 0, ‖y * z‖ < 1 / 2 := by
    exact ((continuous_const.mul continuous_id).norm.tendsto (0 : ℂ)).eventually_lt_const (by norm_num)
  have h := hw.mul ((ENNReal.continuousAt_toReal (fusionMovingMass_inverse_expectation_finite P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ s hs.le y).ne).tendsto.comp he)
  simp only [one_mul, Function.comp_def] at h
  apply h.congr'
  filter_upwards [hcut] with z hz
  simp only [fusionInterpolatedFactor, ite_eq_left hz]

/-! # Dominated convergence for the signed rescaled spatial integral -/

/-! # Signed spatial and time dominated convergence for KRV -/

/-- A single uniform majorant gives spatial and time dominated convergence over the mass
segment. -/
theorem fusionInterpolatedTimeIntegral_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (s : ℝ) (hs : s < 0)
    (K : ℂ → ℂ) (hKm : Measurable K) (hK : Integrable K volume) :
    Tendsto (fun z : ℂ => ∫ t in Icc (0 : ℝ) 1,
      (∫ y : ℂ, K y * (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z : ℂ)))
      (nhds 0) (nhds ((∫ y : ℂ, K y) *
        (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P).toReal)) := by
  obtain ⟨B, hB, hb⟩ := fusionInterpolatedFactor_uniform_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s hs.le
  let D := (∫ y : ℂ, ‖K y‖) * B
  have hD : 0 ≤ D := mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hB
  have hm := fusionInterpolatedFactor_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s
  have hmeas : ∀ᶠ z : ℂ in nhds 0, AEStronglyMeasurable
      (fun t : ℝ => ∫ y : ℂ, K y * (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z : ℂ))
      (volume.restrict (Icc 0 1)) := by
    apply Eventually.of_forall
    intro z
    have hp : Measurable (fun q : ℝ × ℂ => (q.1, (q.2, z))) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    have hfactor : Measurable (fun q : ℝ × ℂ =>
        (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s q.1 q.2 z : ℂ)) := by
      fun_prop
    exact ((hKm.comp measurable_snd).mul hfactor).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hdom : ∀ᶠ z : ℂ in nhds 0, ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1),
      ‖∫ y : ℂ, K y * (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z : ℂ)‖ ≤ D := by
    have hz : ∀ᶠ z : ℂ in nhds 0, ‖z‖ ≤ 1 :=
      ((continuous_norm.tendsto 0).eventually_lt_const (by simp)).mono fun _ h => h.le
    filter_upwards [hz] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine le_of_le_of_eq (norm_integral_le_of_norm_le (hK.norm.mul_const B)
      (ae_of_all _ fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        bound)) ?_
    exact integral_mul_const _ _
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => D)
    hmeas hdom (integrable_const D) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      /- An arbitrary integrable planar kernel can be multiplied by the uniformly bounded rooted
factor. This includes its signed real and complex components. -/
      obtain ⟨B, hB, hbound⟩ := fusionInterpolatedFactor_uniform_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s hs.le
      have hF : ∀ᶠ z : ℂ in nhds 0, AEStronglyMeasurable
          (fun y => K y * (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z : ℂ)) volume := by
        apply Eventually.of_forall
        intro z
        exact hK.aestronglyMeasurable.mul
          (Complex.measurable_ofReal.comp ((fusionInterpolatedFactor_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
      have hlim : ∀ᵐ y : ℂ ∂volume, Tendsto
          (fun z : ℂ => K y * (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z : ℂ)) (nhds 0)
          (nhds (K y * ((∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P).toReal : ℂ))) := by
        filter_upwards [Measure.ae_ne volume 0] with y hy
        have hf := fusionInterpolatedFactor_tendsto P X hX γ hγ hγ2 M hM α₁ α₂ α₃
          hα hα₁ hα₂ hα₃ t ht y hy s hs
        conv at hf => arg 3; rhs; rhs; equals ∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P =>
          simp [fusionPairMass, fusionPairKernel, mul_zero]
        exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hf)
      simpa [integral_mul_const] using tendsto_integral_filter_of_dominated_convergence _
        hF (by
          have hz : ∀ᶠ z : ℂ in nhds 0, ‖z‖ ≤ 1 := ((continuous_norm.tendsto 0).eventually_lt_const (by simp)).mono fun z h => h.le
          filter_upwards [hz] with z hz
          exact ae_of_all _ fun y => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            bound) (hK.norm.mul_const B) hlim)
  simpa using h

/-! # Absolute majorants controlled by one inverse mass -/

/-- A common endpoint majorant is also a majorant for every positive segment. -/
theorem fusion_convex_mass_majorant (J a b C : ℝ≥0∞) (t : ℝ) (ht : t ∈ Icc 0 1)
    (ha : J ≤ C * a) (hb : J ≤ C * b) :
    J ≤ C * (ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b) := by
  refine le_of_eq_of_le (b := ENNReal.ofReal t * J + ENNReal.ofReal (1 - t) * J) ?_ ?_
  · rw [← add_mul]
    conv_rhs => lhs; simp [← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
    rw [one_mul]
  refine le_of_le_of_eq (add_le_add (mul_le_mul' le_rfl ha) (mul_le_mul' le_rfl hb)) ?_
  ring
/-- A linear numerator bounded by the full mass consumes one inverse order, including zero
and infinite extended-mass values. -/
theorem fusion_linear_inverse_mass_bound (A I C : ℝ≥0∞) (p : ℝ) (hp : 0 ≤ p)
    (hA : A ≤ C * I) : A * I ^ (-p - 1) ≤ C * I ^ (-p) := by
  by_cases hI0 : I = 0
  · have hA0 : A = 0 := le_zero_iff.mp (by grind)
    simp only [hA0, zero_mul]
    exact zero_le
  by_cases hIt : I = ⊤
  · simp only [hIt, ENNReal.top_rpow_of_neg (by linarith : -p - 1 < 0), mul_zero]
    exact zero_le
  refine le_of_le_of_eq (mul_le_mul' hA le_rfl) ?_
  rw [mul_assoc]
  nth_rw 1 [← ENNReal.rpow_one I]
  rw [← ENNReal.rpow_add 1 (-p - 1) hI0 hIt]
  congr 1
  ring

/-! # Absolute integrability of the local second derivative kernel -/

/-- The absolute pure derivative kernel is the mixed kernel. -/
theorem fusion_secondKernel_norm (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) :
    ‖gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2‖ =
      gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (by unfold normPlus; positivity) _))
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))), norm_pow]

/-- On the half-unit chart the insertion at one is a bounded factor. -/
theorem fusion_localSecondKernel_bound (γ α₁ α₂ α₃ : ℝ) (z x : ℂ)
    (hx : ‖x‖ < 1 / 2) (hx0 : x ≠ 0) (hxz : x ≠ z) :
    gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2 ≤
      2 ^ |γ * α₂| * planarMixedKernel (γ ^ 2 / 2) (γ * α₁) z x := by
  have hn : normPlus x = 1 := max_eq_left (by linarith)
  have hlo : (1 / 2) ≤ ‖x - 1‖ := by
    have h := norm_sub_norm_le 1 x
    rw [norm_one, norm_sub_rev] at h
    linarith
  conv_lhs => equals planarMixedKernel (γ ^ 2 / 2) (γ * α₁) z x * ‖x - 1‖ ^ (-γ * α₂) =>
    unfold gammaHalfKernel planarMixedKernel
    rw [hn, Real.one_rpow, mul_one, Real.rpow_sub (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)), Real.rpow_two,
      neg_mul γ α₂, Real.rpow_neg ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hlo).le]
    ring
  rw [mul_comm ((2 : ℝ) ^ |γ * α₂|)]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [neg_mul, abs_neg] using coulombWeight_rpow_le
      (by norm_num) (by norm_num; exact hlo) (by
        have h := norm_sub_le x 1
        rw [norm_one] at h
        linarith) (-γ * α₂)) (by unfold planarMixedKernel; positivity)

/-- The cutoff pure derivative kernel is absolutely integrable against the reference measure. -/
theorem fusion_localSecondKernel_integrable (γ α₁ α₂ α₃ : ℝ)
    (hk : 0 < γ ^ 2 / 2) (hβ : γ ^ 2 / 2 < γ * α₁) (hβ2 : γ * α₁ < 2)
    (z : ℂ) (hz : z ≠ 0) :
    Integrable ((Metric.ball 0 (1 / 2)).indicator
      (fun x => gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2)) gmcReferenceMeasure := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let f := fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z) ^ 2
  have hf : Measurable f := (Complex.measurable_ofReal.comp
    ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
      (measurable_const.prodMk measurable_id))).div ((measurable_id.sub_const z).pow_const 2)
  have hmix := (planar_mixed_integral (γ ^ 2 / 2) (γ * α₁) hk hβ hβ2 z hz).1
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
  change Integrable f (gmcReferenceMeasure.restrict B)
  rw [gmcReferenceMeasure_restrict_unit_chart B Metric.isOpen_ball.measurableSet
    (fun x hx => by
      have h := hx
      simp [B, Metric.mem_ball, dist_zero_right] at h
      linarith)]
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp
  apply (hmix.const_mul _).mono' (hf.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
  filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume z] with x hx0 hxz
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, fusion_secondKernel_norm]
    exact fusion_localSecondKernel_bound γ α₁ α₂ α₃ z x
      (by simpa [B, Metric.mem_ball, dist_zero_right] using hx) hx0 hxz
  · rw [Set.indicator_of_notMem hx, norm_zero]
    unfold planarMixedKernel
    positivity

/-! # The exterior second derivative kernel has a bounded denominator -/

/-- Outside the half-unit disk, the denominator costs at most sixteen. -/
theorem fusion_exteriorSecondKernel_bound (γ α₁ α₂ α₃ : ℝ) (z x : ℂ)
    (hz : ‖z‖ ≤ 1 / 4) (hx : 1 / 2 ≤ ‖x‖) :
    ‖gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2‖ ≤
      16 * gammaHalfKernel γ α₁ α₂ α₃ z x := by
  have hl : (1 / 4) ≤ ‖x - z‖ := by
    have h := norm_sub_norm_le x z
    linarith
  have hd : 0 < ‖x - z‖ ^ 2 := pow_pos (by linarith) 2
  have hk : 0 ≤ gammaHalfKernel γ α₁ α₂ α₃ z x := div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (by unfold normPlus; positivity) _))
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  rw [fusion_secondKernel_norm, div_le_iff₀ hd]
  have hs : 1 ≤ 16 * ‖x - z‖ ^ 2 := by nlinarith
  nlinarith

/-- Finiteness of the mass makes the exterior absolute integral finite, sample by sample. -/
theorem fusion_exteriorSecondKernel_integrable (γ α₁ α₂ α₃ : ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 4) (μ : Measure ℂ)
    (hkernel : (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ) < ⊤) :
    IntegrableOn (fun x => gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2)
      (Metric.ball 0 (1 / 2))ᶜ μ := by
  refine ⟨((Complex.measurable_ofReal.comp ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
    (measurable_const.prodMk measurable_id))).div ((measurable_id.sub_const z).pow_const 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (b := ∫⁻ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
    ENNReal.ofReal (16 * gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
    exact ENNReal.ofReal_le_ofReal (fusion_exteriorSecondKernel_bound γ α₁ α₂ α₃ z x hz (by simpa using hx))
  refine lt_of_eq_of_lt (b := ENNReal.ofReal 16 * ∫⁻ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ) ?_ ?_
  · simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  exact lt_of_le_of_lt (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hkernel)

/-! # The exterior second derivative kernel has a bounded denominator -/

/-! # The exterior spatial integral is bounded by the unrooted Coulomb mass -/

/-- Multiplying by an inverse power improves the exterior bound to the preceding inverse order. -/
theorem fusion_exterior_inverse_integral_bound (γ α₁ α₂ α₃ s : ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 4) (μ : Measure ℂ)
    (hm0 : coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ≠ 0)
    (hm : coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ < ⊤)
    (hzμ : μ {z} = 0) (h0μ : μ {0} = 0) (h1μ : μ {1} = 0) :
    ‖(coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal *
      (∫ x in (Metric.ball 0 (1 / 2))ᶜ,
        gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2 ∂μ)‖ ≤
      16 * (coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (s + 1)).toReal := by
  /- The exterior error has a samplewise bound by sixteen times the full mass. -/
  have fusion_exteriorSecondKernel_integral_bound :
      ‖∫ x in (Metric.ball 0 (1 / 2))ᶜ,
        gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2 ∂μ‖ ≤
        16 * (coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃).toReal := by
    let f := fun x => gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2
    have hbound : (∫⁻ x in (Metric.ball 0 (1 / 2))ᶜ, ENNReal.ofReal ‖f x‖ ∂μ) ≤
        ENNReal.ofReal 16 * coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ := by
      calc
        _ ≤ ∫⁻ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
            ENNReal.ofReal (16 * gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
          exact ENNReal.ofReal_le_ofReal (fusion_exteriorSecondKernel_bound γ α₁ α₂ α₃ z x hz (by simpa using hx))
        _ = ENNReal.ofReal 16 * ∫⁻ x in (Metric.ball 0 (1 / 2))ᶜ,
            ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
          simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal 16 * ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      rw [← fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ z μ hzμ h0μ h1μ]
    trans (∫⁻ x in (Metric.ball 0 (1 / 2))ᶜ, ENNReal.ofReal ‖f x‖ ∂μ).toReal
    · exact norm_integral_le_lintegral_norm _
    refine le_of_le_of_eq (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.ne) hbound) ?_
    simp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (fusion_exteriorSecondKernel_integral_bound)
    ENNReal.toReal_nonneg) ?_
  rw [ENNReal.rpow_add s 1 hm0 hm.ne, ENNReal.rpow_one, ENNReal.toReal_mul]
  ring

/-! # The exterior spatial integral is bounded by the unrooted Coulomb mass -/

/-- Multiplying by an inverse power improves the exterior bound to the preceding inverse order. -/
theorem fusion_exterior_mixed_inverse_integral_bound (γ α₁ α₂ α₃ s : ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 4) (μ : Measure ℂ)
    (hm0 : coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ≠ 0)
    (hm : coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ < ⊤)
    (hzμ : μ {z} = 0) (h0μ : μ {0} = 0) (h1μ : μ {1} = 0) :
    ‖((coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal : ℂ) *
      (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
        (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂μ)‖ ≤
      16 * (coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (s + 1)).toReal := by
  /- The exterior error has a samplewise bound by sixteen times the full mass. -/
  have fusion_exteriorMixedKernel_integral_bound :
      ‖∫ x in (Metric.ball 0 (1 / 2))ᶜ,
        (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂μ‖ ≤
        16 * (coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃).toReal := by
    let f := fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ)
    have hbound : (∫⁻ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, ENNReal.ofReal ‖f x‖ ∂μ) ≤
        ENNReal.ofReal 16 * coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ := by
      calc
        _ ≤ ∫⁻ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
            ENNReal.ofReal (16 * gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
          apply ENNReal.ofReal_le_ofReal
          have h := fusion_exteriorSecondKernel_bound γ α₁ α₂ α₃ z x hz (by simpa using hx)
          rw [fusion_secondKernel_norm] at h
          rw [norm_div, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by unfold gammaHalfKernel normPlus; positivity),
            Real.norm_of_nonneg (sq_nonneg _)]
          exact h
        _ = ENNReal.ofReal 16 * ∫⁻ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
            ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
          simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal 16 * ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      rw [← fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ z μ hzμ h0μ h1μ]
    trans (∫⁻ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, ENNReal.ofReal ‖f x‖ ∂μ).toReal
    · exact norm_integral_le_lintegral_norm _
    refine le_of_le_of_eq (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.ne) hbound) ?_
    simp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (fusion_exteriorMixedKernel_integral_bound)
    ENNReal.toReal_nonneg) ?_
  rw [ENNReal.rpow_add s 1 hm0 hm.ne, ENNReal.rpow_one, ENNReal.toReal_mul]
  ring

end DOZZ.Proofs
