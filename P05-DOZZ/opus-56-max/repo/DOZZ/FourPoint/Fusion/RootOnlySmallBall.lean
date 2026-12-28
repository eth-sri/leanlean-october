module

public import DOZZ.FourPoint.BPZ.FourPointWard
public import DOZZ.FourPoint.BPZ.SoftUniform
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.FourPoint.Fusion.RootedKernelBound
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.TaylorTimeIntegration
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
import DOZZ.GMC.SharpMoments.SeibergPieces
import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import DOZZ.GMC.Construction.RootedMeasureKernel

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

theorem continuousOn_bpzBaseWeight :
    ContinuousOn (bpzBaseWeight γ χ α₁ α₂ α₃) {x | x ≠ 0 ∧ x ≠ 1} := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  exact ((continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx.1))).mul
    ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.2))))).mul
    (bpz_continuous_normPlus.continuousAt.rpow_const (Or.inl (bpz_normPlus_pos x).ne'))

/-- The base factor is bounded near a regular root. -/
theorem bpz_base_bdd_near {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∃ r , 0 < r ∧ ∃ C , 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall z r, bpzBaseWeight γ χ α₁ α₂ α₃ x ≤ C := by
  set r : ℝ := min ‖z‖ ‖z - 1‖ / 2 with hr
  have hz1'  := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hr0 : 0 < r := by positivity
  have hsub : Metric.closedBall z r ⊆ {x | x ≠ 0 ∧ x ≠ 1} := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hm1 := min_le_left ‖z‖ ‖z - 1‖
    have hm2 := min_le_right ‖z‖ ‖z - 1‖
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, zero_sub, norm_neg] at hx; linarith
    · rw [h, ← norm_neg, neg_sub] at hx; linarith
  obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
    (continuousOn_bpzBaseWeight.mono hsub)
  refine ⟨r, hr0, max C 0, by positivity, fun x hx => ?_⟩
  have := hC x hx
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (by simp))

theorem bpzSoftWeight_zero_norm (z x : ℂ) :
    bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x = ‖x - z‖ ^ (γ * χ) * bpzBaseWeight γ χ α₁ α₂ α₃ x := by
  unfold bpzSoftWeight
  rw [show  (0 : ℝ) ^ 2  = 0 by norm_num, add_zero, Complex.normSq_eq_norm_sq,
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  ring_nf

theorem bpz_rpow_neg_mul_le_rpow_sub (x : ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    x ^ (-q) * x ≤ x ^ (-(q - 1)) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  rcases eq_or_ne x ⊤ with rfl | ht
  · rw [ENNReal.top_rpow_of_neg (by linarith), zero_mul]; positivity
  · refine le_of_eq ?_
    calc _ = x ^ (-q + 1) := Eq.trans (by simp) (ENNReal.rpow_add _ _ h0 ht).symm
      _ = x ^ (-(q - 1)) := by ring_nf

/-- **A singular negative moment of the four-point mass.** -/
theorem bpz_singular_moment_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hχ : 0 < χ) {q : ℝ} (hq1 : 1 ≤ q) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) *
      ∫⁻ x, ENNReal.ofReal ((1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) ∂M ω
        ∂P < ⊤ := by
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨r, hr0, CB, hCB0, hCB⟩ := bpz_base_bdd_near (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) hz0 hz1
  set k : ℂ → ℝ := bpzSoftWeight γ χ α₁ α₂ α₃ 0 z with hk
  have hkm : Measurable k := measurable_bpzSoftWeight 0 z
  have hk0 : ∀ x, 0 ≤ k x := bpzSoftWeight_nonneg 0 z
  set B : Set ℂ := Metric.closedBall z r with hB
  set f : ℂ → ℝ≥0∞ := B.indicator fun x => ENNReal.ofReal (CB * ‖x - z‖ ^ (γ * χ - 2)) with hf
  have hfm : Measurable f :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_id.sub measurable_const).norm.pow_const _))).indicator measurableSet_closedBall
  -- the pointwise splitting
  have hpt x : ENNReal.ofReal ((1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) ≤
      ENNReal.ofReal (1 + r ^ (-2 : ℝ)) * ENNReal.ofReal (k x) + f x := by
    rcases eq_or_ne x z with rfl | hxz
    · have : k x = 0 := by
        rw [hk, bpzSoftWeight_zero_norm, sub_self, norm_zero,
          Real.zero_rpow (by positivity), zero_mul]
      simp_all
    by_cases hxB : x ∈ B
    · have hfx : f x = ENNReal.ofReal _ := Set.indicator_of_mem hxB _
      have hsing : ‖x - z‖ ^ (-2 : ℝ) * k x ≤ CB * ‖x - z‖ ^ (γ * χ - 2) := by
        rw [hk, bpzSoftWeight_zero_norm, ← mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)), show (-2 : ℝ) + γ * χ = γ * χ - 2 by ring, mul_comm]
        bound
      rw [hfx, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg (by positivity) (hk0 x)) (mul_nonneg hCB0 (Real.rpow_nonneg (norm_nonneg _) _))]
      apply ENNReal.ofReal_le_ofReal
      have : k x ≤ (1 + r ^ (-2 : ℝ)) * k x := by
        have := Real.rpow_nonneg hr0.le (-2 : ℝ)
        nlinarith [hk0 x]
      nlinarith
    · have hfx : f x = 0 := Set.indicator_of_notMem hxB _
      rw [hfx, add_zero, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have : ‖x - z‖ ^ (_ : ℝ) ≤ r ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hr0 (by grind [Metric.mem_closedBall, dist_eq_norm]) (by norm_num)
      bound
  -- integrate over the chaos
  obtain ⟨Bq, hBq, hBqz⟩ := bpzMass_negMoment_uniform   
     P X hX hγ hγ2 M hM ‖z‖ (norm_nonneg z) (q - 1) (by linarith)
  obtain ⟨C, hC0, hCz⟩ := bpz_near_root_bound (α₂ := α₂) (α₃ := α₃) hX hγ hγ2 hM (norm_nonneg z) hq0
  have hmeasI : AEMeasurable (fun ω => bpzMass .. ^ (-q)) P :=
    (gmc_lintegral_aemeasurable hX hγ hγ2 hM (ENNReal.measurable_ofReal.comp hkm)).pow_const _
  have h1 : ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) *
      (ENNReal.ofReal (1 + r ^ (-2 : ℝ)) * bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z) ∂P < ⊤ := by
    calc _ = ENNReal.ofReal (1 + r ^ (-2 : ℝ)) *
          ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) * bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ∂P := by
          grind [lintegral_const_mul', ENNReal.ofReal_ne_top]
      _ < ⊤ := LE.le.trans_lt (by
            gcongr
            exact (lintegral_mono fun ω => bpz_rpow_neg_mul_le_rpow_sub _ hq1).trans (hBqz z le_rfl 0 le_rfl zero_le_one)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBq)
  calc _ ≤ ∫⁻ ω,  bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) *
        (ENNReal.ofReal (1 + r ^ (-2 : ℝ)) * bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z) +
        bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) * ∫⁻ x, f x ∂M ω  ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← mul_add]
        gcongr
        exact (fun ω => (lintegral_mono hpt).trans_eq (by
                          rw [lintegral_add_right _ hfm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                          rfl) : ∀ ω, ∫⁻ x, ENNReal.ofReal _ ∂M ω ≤
      ENNReal.ofReal _ * bpzMass .. + ∫⁻ x, f x ∂M ω) ω
    _ < ⊤ := Eq.trans_lt (by
          refine lintegral_add_left' ?_ _
          exact hmeasI.mul (aemeasurable_const.mul (gmc_lintegral_aemeasurable hX hγ hγ2 hM (ENNReal.measurable_ofReal.comp hkm)))) (ENNReal.add_lt_top.mpr ⟨h1, by
      refine lt_of_le_of_lt (hCz z le_rfl 0 le_rfl zero_le_one f hfm) ?_
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      refine lt_of_le_of_lt (by
          rw [hf, lintegral_indicator measurableSet_closedBall]
          exact Eq.trans_le (by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  congr 1; funext x
                  rw [ENNReal.ofReal_mul hCB0]) (mul_le_mul_right (lintegral_mono_set
             (Metric.closedBall_subset_ball  (show r < 2 * r by linarith))) _)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      exact lt_of_le_of_lt (bpz_lintegral_ball_rpow_le (by nlinarith)
        (by positivity) z) ENNReal.ofReal_lt_top⟩)

end DOZZ.Proofs

end

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ α₁ : ℝ} (hγ : 0 < γ) (hα : γ / 2 ≤ α₁) (y : ℂ) (hy : y ≠ 0)

include hγ hα hy

/-- The local rooted kernel is bounded by the sum of the two fused-charge weights. -/
theorem fusion_rootOnlyKernel_local_bound (α₂ α₃ : ℝ) {z x : ℂ} (hx : x ≠ 0) (hxu : x ≠ y * z) (hsmall : ‖x‖ ≤ 1 / 2) (hu : ‖y * z‖ ≤ 1) :
    gammaHalfKernel γ α₁ α₂ α₃ 0 x * Real.exp (γ ^ 2 * gffKernel (y * z) x) ≤
       2 ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2)  *
        (‖x‖ ^ (-γ * (α₁ + γ / 2)) + ‖x - y * z‖ ^ (-γ * (α₁ + γ / 2))) := by
  have hpx : normPlus x = 1 := max_eq_left (by linarith)
  have hpu : normPlus _ = 1 := max_eq_left hu
  have hd  := norm_pos_iff.mpr (sub_ne_zero.mpr hxu)
  rw [show Real.exp _ = ‖x - y * z‖ ^ (-γ ^ 2) by
      grind [gffKernel, Real.log_one, norm_sub_rev, Real.rpow_def_of_pos]]
  unfold gammaHalfKernel
  rw [hpx, Real.one_rpow, mul_one, Real.rpow_neg hd.le, sub_zero]
  have hmix := fusion_mixed_power_bound  (b := ‖x - y * z‖) (c := ‖x‖) (L := 1 + 2 / ‖y‖) (γ ^ 2 / 2) (γ * α₁) (norm_pos_iff.mpr hx) (by positivity) (norm_nonneg _) (by positivity) (by positivity) (by nlinarith) ((le_max_left ..).trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))))
  simp only [show 2 * (γ ^ 2 / 2) = γ ^ 2 by ring, show -(γ * α₁ + γ ^ 2 / 2) = -γ * (α₁ + γ / 2) by ring] at hmix
  exact (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left (fusion_oneRoot_factor_bound x hsmall _) (by positivity))).trans ((mul_le_mul_of_nonneg_right hmix (by positivity)).trans_eq (by ring))

/-- The small-ball error of the moving rooted kernel has a uniformly vanishing positive moment. -/
theorem fusion_rootOnlyKernel_smallBall_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (α₂ α₃ : ℝ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2)))) :
    let ξ := γ * (Q γ - (α₁ + γ / 2)) * p - γ ^ 2 * p ^ 2 / 2
    0 < ξ ∧ ∃ C , C < ⊤ ∧ ∀ δ, 0 < δ → δ ≤ 1 / 16 →
      ∀ z , ‖y * z‖ ≤ δ →
       ∫⁻ ω, (∫⁻ x in Metric.ball 0 δ,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x *
          Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂M ω) ^ p ∂P  ≤
        C * ENNReal.ofReal (δ ^ ξ) := by
  obtain ⟨hξ, D, hD, hbound⟩ := fusion_weightedMoment_small_uniform hγ hX hγ2 hM hp hpRange
  let ξ := γ * (Q γ - (α₁ + γ / 2)) * p - γ ^ 2 * p ^ 2 / 2
  let A  := ENNReal.ofReal
    ((2 : ℝ) ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2))
  refine ⟨hξ, A ^ p * (D + D * ENNReal.ofReal ((2 : ℝ) ^ ξ)), ENNReal.mul_lt_top
                                                          (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top).lt_top
                                                          (ENNReal.add_lt_top.mpr ⟨hD, ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top⟩), ?_⟩
  · intro δ hδ hδ16 z hz
    have hw0 := gmc_weighted_mass_aemeasurable hX hγ hγ2 hM (α₁ + γ / 2) 0 δ
    have hwu := gmc_weighted_mass_aemeasurable hX hγ hγ2 hM (α₁ + γ / 2) (y * z) (2 * δ)
    have hae : ∀ᵐ ω ∂P, (∫⁻ x in Metric.ball (0 : ℂ) δ,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x *
          Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂M ω) ^ p ≤
        A ^ p * (weightedGmcBallMass γ (M ω) (α₁ + γ / 2) 0 δ ^ p +
          weightedGmcBallMass γ (M ω) (α₁ + γ / 2) (y * z) (2 * δ) ^ p) := by
      filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (y * z)] with ω h0 hu
      have h := ENNReal.rpow_le_rpow
        (show  ∫⁻ x in Metric.ball (0 : ℂ) δ, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x * Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂( M ω  : Measure ℂ)  ≤ ENNReal.ofReal ((2 : ℝ) ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2)) * (weightedGmcBallMass γ ( M ω  : Measure ℂ) (α₁ + γ / 2) 0 δ + weightedGmcBallMass γ ( M ω  : Measure ℂ) (α₁ + γ / 2) (y * z) ..) by
          let C  := (2 : ℝ) ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2)
          let w (x : ℂ) := ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * (α₁ + γ / 2))
          let v (x : ℂ) := ENNReal.rpow (ENNReal.ofReal ‖x - y * z‖) (-γ * (α₁ + γ / 2))
          have hw : Measurable w := by
            measurability
          have ha0 : ∀ᵐ x ∂( M ω  : Measure ℂ).restrict (Metric.ball (0 : ℂ) δ), x ≠ 0 := by
            apply ae_restrict_of_ae
            rw [ae_iff]
            simpa using h0
          have hau : ∀ᵐ x ∂( M ω  : Measure ℂ).restrict (Metric.ball (0 : ℂ) δ), x ≠ y * z := by
            apply ae_restrict_of_ae
            rw [ae_iff]
            simpa using hu
          have hsub : Metric.ball (0 : ℂ) δ ⊆ Metric.ball (y * z) (2 * δ) := by
            intro x hx
            have hxδ : ‖x‖ < δ := by simp_all
            grind [norm_sub_le, Metric.mem_ball, dist_eq_norm]
          calc
            _ ≤ ENNReal.ofReal C * ( ∫⁻ x in Metric.ball (0 : ℂ) δ, w x ∂( M ω  : Measure ℂ)  +
                ∫⁻ x in Metric.ball (0 : ℂ) δ, v x ∂( M ω  : Measure ℂ)) := (show  ∫⁻ x in Metric.ball (0 : ℂ) δ,
              ENNReal.ofReal (gammaHalfKernel .. *
                Real.exp (γ ^ 2 * gffKernel ..)) ∂( M ω  : Measure ℂ)  ≤
              ∫⁻ x in Metric.ball (0 : ℂ) δ, ENNReal.ofReal C * (w x + v x) ∂( M ω  : Measure ℂ) by
              apply lintegral_mono_ae
              filter_upwards [ha0, hau, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx0 hxu hx
              have hxδ : ‖x‖ < δ := by simp_all
              have h := ENNReal.ofReal_le_ofReal
                (fusion_rootOnlyKernel_local_bound hγ hα y hy α₂ α₃ hx0 hxu (by linarith) (by linarith))
              have he : ENNReal.ofReal (C * (‖x‖ ^ (-γ * (α₁ + γ / 2)) +
                  ‖x - y * z‖ ^ (-γ * (α₁ + γ / 2)))) = ENNReal.ofReal C * (w x + v x) := by
                rw [ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_add (by positivity) (by positivity)]
                dsimp [w, v]
                rw [ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx0),
                  ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxu))]
              grind).trans_eq (by
                  have hsum : Measurable  fun x => _ + v x  := hw.add (by measurability)
                  simp_all)
            _ ≤ _ := by
              apply mul_le_mul' le_rfl
              simp only [weightedGmcBallMass, sub_zero]
              gcongr) hp.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le] at h
      exact h.trans (mul_le_mul' le_rfl (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1))
    have hb0 := hbound 0 (by simp) δ hδ (by linarith)
    have hbu := hbound _ (by linarith) (2 * δ) (by positivity) (by linarith)
    have hr : ENNReal.ofReal ((2 * δ) ^ ξ) =
        ENNReal.ofReal ((2 : ℝ) ^ ξ) * ENNReal.ofReal (δ ^ ξ) := by
      grind [Real.mul_rpow, ENNReal.ofReal_mul, Real.rpow_nonneg]
    exact ((lintegral_mono_ae hae).trans_eq (by
have hm : AEMeasurable (fun ω =>
_ +
weightedGmcBallMass .. ^ p) P :=
(hw0.pow_const p).add (hwu.pow_const p)
rw [lintegral_const_mul'' _ hm,
lintegral_add_left' (hw0.pow_const p)]
rfl)).trans ((mul_le_mul' le_rfl (add_le_add hb0 hbu)).trans_eq (by rw [hr]; ring))

end DOZZ.Proofs
