module

public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.Hypergeom.Planar.WirtingerIntegral
public import DOZZ.GMC.Annulus.ReferenceIntensity
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.GMC.GmcRootedMeasure
import DOZZ.GMC.Construction.RootedMeasureKernel
import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.SharpMoments.ExteriorScale
import DOZZ.GMC.SharpMoments.ArbitraryCenter
import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.GMC.SharpMoments.SeibergPieces

@[expose] public noncomputable section

section

open MeasureTheory Filter Topology

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-- `J^(r-1) * J = J^r` for `J > 0`. -/
theorem bpzRpow_pred_mul {J : ℝ} (hJ : 0 < J) (r : ℝ) : J ^ (r - 1) * J = J ^ r := by
  grind [Real.rpow_sub_one]

/-- The negative power is antitone: `J^(-s) ≤ Y^(-s)` for `0 < Y ≤ J` and `0 ≤ s`. -/
theorem bpzRpow_neg_le {s J Y : ℝ} (hs : 0 ≤ s) (hY : 0 < Y) (hYJ : Y ≤ J) :
    J ^ (-s) ≤ Y ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos hY hYJ (by linarith)

/-- The derivative of the vector field `y ↦ (−s J(y)^(−s−1)) • DJ(y)`, where `J` is a positive
differentiable function with derivative `DJ`, and `DJ` is differentiable with derivative `DDJ`. -/
theorem hasFDerivAt_bpzMomentField {J : ℂ → ℝ} {DJ : ℂ → ℂ →L[ℝ] ℝ}
    {DDJ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {z : ℂ} (s : ℝ)
    (hJ : HasFDerivAt J (DJ z) z) (hDJ : HasFDerivAt DJ DDJ z) (hpos : 0 < J z) :
    HasFDerivAt (fun y => (-s * J y ^ (-s - 1)) • DJ y)
      ((s * (s + 1) * J z ^ (-s - 2)) • (DJ z).smulRight (DJ z) +
        (-s * J z ^ (-s - 1)) • DDJ) z := by
  have h3 := ((show HasFDerivAt (fun y => J y ^ (-s - 1)) (((-s - 1) * J z ^ (-s - 2)) • DJ z) z by
      have h := hJ.rpow_const (p := -s - 1) (Or.inl hpos.ne')
      grind).const_mul (-s)).fun_smul hDJ
  have e : ( -s  •  ((-s - 1) * J z ^ (-s - 2)) • DJ z ).smulRight (DJ z) =
      (s * (s + 1) * J z ^ (-s - 2)) • (DJ z).smulRight (DJ z) := by
    ext h
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, smul_smul]
    ring
  grind

/-- Norm bound for the first-moment vector field `(−s J^(−s−1)) • D`: if `‖D‖ ≤ A J` and
`0 < Y ≤ J`, the norm is at most `s A Y^(−s)`. -/
theorem norm_bpzMomentField_le {s J Y A : ℝ} {D : ℂ →L[ℝ] ℝ} (hs : 0 ≤ s) (hY : 0 < Y)
    (hYJ : Y ≤ J) (hA : 0 ≤ A) (hD : ‖D‖ ≤ A * J) :
    ‖(-s * J ^ (-s - 1)) • D‖ ≤ s * A * Y ^ (-s) := by
  have hJ  := hY.trans_le hYJ
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg (Real.rpow_nonneg hJ.le _)]
  exact ((mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by grind [bpzRpow_pred_mul])).trans (mul_le_mul_of_nonneg_left (bpzRpow_neg_le hs hY hYJ) (by positivity))

/-- Norm bound for the derivative of the first-moment vector field: if `‖D‖ ≤ A J`, `‖DD‖ ≤ B J`
and `0 < Y ≤ J`, the norm is at most `(s (s+1) A² + s B) Y^(−s)`. -/
theorem norm_bpzMomentField2_le {s J Y A B : ℝ} {D : ℂ →L[ℝ] ℝ} {DD : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hs : 0 ≤ s) (hY : 0 < Y) (hYJ : Y ≤ J) (hA : 0 ≤ A)
    (hD : ‖D‖ ≤ A * J) (hDD : ‖DD‖ ≤ B * J) :
    ‖(s * (s + 1) * J ^ (-s - 2)) • D.smulRight D + (-s * J ^ (-s - 1)) • DD‖ ≤
      (s * (s + 1) * A ^ 2 + s * B) * Y ^ (-s) := by
  have hJ  := hY.trans_le hYJ
  have h1 : 0 ≤ J ^ (-s - 1) := Real.rpow_nonneg hJ.le _
  have hk : 0 ≤ s * (s + 1) * J ^ (-s - 2) := mul_nonneg (by positivity) (by positivity)
  have hT1 : ‖(s * (s + 1) * J ^ (-s - 2)) • D.smulRight D‖ ≤ s * (s + 1) * A ^ 2 * J ^ (-s) := by
    rw [norm_smul, Real.norm_of_nonneg hk, ContinuousLinearMap.norm_smulRight_apply]
    calc s * (s + 1) * J ^ (-s - 2) * (‖D‖ * ‖D‖) ≤ s * (s + 1) * A ^ 2 * (J ^ (-s - 2) * (J * J)) := (mul_le_mul_of_nonneg_left (mul_le_mul hD hD (norm_nonneg _) (by positivity)) hk).trans_eq (by ring)
      _ = s * (s + 1) * A ^ 2 * J ^ (-s) := by rw [show ∀ (r : ℝ), J ^ (r - 2) * (J * J) = J ^ r by
                                                   intro r
                                                   have h1 := bpzRpow_pred_mul hJ (r - 1)
                                                   grind [bpzRpow_pred_mul]]
  have hT2 : ‖(-s * J ^ (-s - 1)) • DD‖ ≤ s * B * J ^ (-s) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg h1]
    exact (mul_le_mul_of_nonneg_left hDD (by positivity)).trans_eq (by grind [bpzRpow_pred_mul])
  have hsum : (s * (s + 1) * A ^ 2 + s * B) * J ^ (-s) ≤
      (s * (s + 1) * A ^ 2 + s * B) * Y ^ (-s) := by
    refine mul_le_mul_of_nonneg_left (bpzRpow_neg_le hs hY hYJ) ?_
    have hB  := nonneg_of_mul_nonneg_left ((norm_nonneg DD).trans hDD) hJ
    positivity
  exact ((norm_add_le _ _).trans (add_le_add hT1 hT2)).trans (Eq.trans_le (by ring) hsum)

/-- Domination of the first-moment vector field by `s (2|a|/ε) Y^(−s)`. -/
theorem norm_bpzSoftMassField_le {a ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {μ : Measure ℂ} {z : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) μ)
    {Y : ℝ} (hY : 0 < Y) (hYI : Y ≤ bpzSoftMassReal a ε w μ z) :
    ‖(-s * bpzSoftMassReal a ε w μ z ^ (-s - 1)) • bpzSoftMassDeriv a ε w μ z‖ ≤
      s * (2 * |a| / ε) * Y ^ (-s) :=
  norm_bpzMomentField_le hs hY hYI (by positivity) (norm_bpzSoftMassDeriv_le hε hw hw0 hint)

end DOZZ.Proofs

end

open MeasureTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {X : Ω → Distr} (α₁ : ℝ)
  (hX : IsEquatorGFF P X) {N : ℕ} (α₂ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (α₃ : ℝ) {M : Ω → Measure ℂ}
  (hM : IsGMCOf P X γ M) {μ : Measure ℂ} (α : Fin N → ℝ) (y : ℂ) {x : ℂ} (z : ℂ) (αinf : ℝ)

/-- The absolute pure derivative kernel is the mixed kernel. -/
theorem fusion_secondKernel_norm :
    ‖ gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2‖ =
      gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by
      exact div_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (by unfold normPlus; positivity) _))
        (by positivity)), norm_pow]

/-- On the half-unit chart the insertion at one is a bounded factor. -/
theorem fusion_localSecondKernel_bound (hx : ‖x‖ < 1 / 2) (hx0 : x ≠ 0) (hxz : x ≠ z) :
    gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2 ≤
      2 ^ |γ * α₂| * planarMixedKernel (γ ^ 2 / 2) (γ * α₁) z x := by
  have hn : normPlus x = 1 := max_eq_left (by linarith)
  have hlo :  1 / 2  ≤ ‖x - 1‖ := by
    have h := norm_sub_norm_le (1 : ℂ) x
    grind [norm_one, norm_sub_rev]
  rw [show gammaHalfKernel .. / ‖x - z‖ ^ 2 =
      planarMixedKernel (γ ^ 2 / 2) _ .. * ‖x - 1‖ ^ (-γ * α₂) by
      unfold gammaHalfKernel planarMixedKernel
      rw [hn, Real.one_rpow, mul_one, Real.rpow_sub (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)), Real.rpow_two,
        neg_mul .., Real.rpow_neg ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hlo).le]
      ring, mul_comm ((2 : ℝ) ^ |γ * α₂|)]
  exact mul_le_mul_of_nonneg_left (by
      simpa only [neg_mul, abs_neg] using coulombWeight_rpow_le  
        (by norm_num) (by linarith) (by
          grind [norm_sub_le, norm_one]) (-γ * α₂)) (by unfold planarMixedKernel; positivity)

/-- The cutoff pure derivative kernel is absolutely integrable against the reference measure. -/
theorem fusion_localSecondKernel_integrable (hk : 0 < γ ^ 2 / 2) (hβ : γ ^ 2 / 2 < γ * α₁) (hβ2 : γ * α₁ < 2) (hz : z ≠ 0) :
    Integrable ((Metric.ball 0 (1 / 2)).indicator
       fun x  =>  gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2 ) gmcReferenceMeasure := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let f x :=  gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2
  have hf : Measurable f := (Complex.measurable_ofReal.comp
    ((fusion_measurable_gammaHalfKernel ..).comp
      (measurable_const.prodMk measurable_id))).div (by fun_prop)
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
  change Integrable f (gmcReferenceMeasure.restrict B)
  rw [gmcReferenceMeasure_restrict_unit_chart Metric.isOpen_ball.measurableSet fun x hx => by
     grind [Metric.mem_ball, dist_zero_right]]
  exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp (by
      apply ((planar_mixed_integral hk hβ hβ2 z hz).1.const_mul _).mono' (hf.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
      filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume z] with x hx0 hxz
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, fusion_secondKernel_norm]
        exact fusion_localSecondKernel_bound α₁ α₂ α₃ z (by grind [Metric.mem_ball, dist_zero_right]) hx0 hxz
      · rw [Set.indicator_of_notMem hx, norm_zero]
        unfold planarMixedKernel
        positivity)

/-- Rooting uniformly preserves a lower bound for any Coulomb mass. -/
theorem fusion_rootedCoulombMass_lower (u : ℂ) (z : Fin N → ℂ) :
    ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) * coulombMass γ μ α z αinf ≤
      coulombMass γ (gmcRootedMeasure γ u μ) α z αinf := by
  have hd : Measurable  fun x : ℂ =>
      ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x))  := ENNReal.measurable_ofReal.comp
                                                         (measurable_const.mul (measurable_pointRootPotential.comp
                                                          (measurable_const.prodMk measurable_id))).exp 
  rw [coulombMass_eq_lintegral_coulombWeight, coulombMass_eq_lintegral_coulombWeight,
    gmcRootedMeasure, lintegral_withDensity_eq_lintegral_mul μ hd
      (measurable_coulombWeight ..),
    ← lintegral_const_mul _ (measurable_coulombWeight ..)]
  exact lintegral_mono fun x => mul_le_mul' (by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (show -Real.log 2 ≤ gffKernel u x by
          have hu : 1 ≤ normPlus u := le_max_left ..
          have hx : 1 ≤ normPlus x := le_max_left ..
          have hu0  := lt_of_lt_of_le zero_lt_one hu
          have hx0  := lt_of_lt_of_le zero_lt_one hx
          have hud : _ ≤ normPlus u := le_max_right ..
          have hxd : _ ≤ normPlus x := le_max_right ..
          have hb : ‖u - x‖ ≤ 2 * (normPlus u * normPlus x) := by
            have h1  := le_mul_of_one_le_right hu0.le hx
            have h2  := le_mul_of_one_le_left hx0.le hu
            grind [norm_sub_le]
          by_cases hdiag : u = x
          · grind [gffKernel, sub_self, norm_zero, Real.log_zero, Real.log_nonneg]
          · have hd  := norm_pos_iff.mpr (sub_ne_zero.mpr hdiag)
            have hlog := Real.log_le_log hd hb
            rw [Real.log_mul (by norm_num) (by positivity),
              Real.log_mul hu0.ne' hx0.ne'] at hlog
            unfold gffKernel
            linarith) (sq_nonneg γ)
      linarith) le_rfl

include hX hγ hγ2 hM in
/-- The fixed-disk domination gives a uniform finite inverse moment for all rooting points. -/
theorem fusion_rootedMass_inverse_moment_uniform {s : ℝ} (hs : s ≤ 0) :
    ∃ C , C < ⊤ ∧ ∀ u z, (∀ j, ‖z j‖ ≤ 1) →
       ∫⁻ ω, ENNReal.rpow (coulombMass γ (gmcRootedMeasure γ u (M ω)) α z αinf) s ∂P  ≤ C := by
  refine ⟨ENNReal.rpow (ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-∑ j, |γ * α j|)) *
            ENNReal.ofReal ((4 : ℝ) ^ (-|γ * αinf|)))) s * gmcMassMoment ..,
    ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                                          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))).lt_top (gmc_ball_moment_lt_top_any_center hX hγ hγ2 hM s 3 _ (by norm_num) le_rfl (lt_of_le_of_lt hs (by positivity))), ?_⟩
  intro u z hz
  exact (lintegral_mono fun ω =>  show ENNReal.rpow .. ≤ ENNReal.rpow .. * ENNReal.rpow .. by
      have h := ennreal_rpow_antitone_of_nonpos
        (show  ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) * (ENNReal.ofReal ((2 : ℝ) ^ (-∑ j, |γ * α j|)) * ENNReal.ofReal ((4 : ℝ) ^ (-|γ * αinf|)))  * ( M ω  : Measure ℂ) (Metric.ball (3 : ℂ) (1 / 8)) ≤ coulombMass .. by
          apply le_trans ?_ (fusion_rootedCoulombMass_lower (γ := γ) (μ := ( M ω  : Measure ℂ)) α αinf u z)
          simpa only [show (2 : ℝ) + 2 = 4 by norm_num,
            show (((2 : ℝ) + 1 : ℝ) : ℂ) = 3 by norm_num, mul_assoc] using
            mul_le_mul' (le_refl _) (coulombMass_ge_exterior_ball (Rr := 2) _ α γ z αinf (by norm_num) fun j => by grind)) hs
      rwa [ennreal_mul_rpow_of_ne_zero_ne_top (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                                                   (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))] at h ).trans_eq (by
          simp only [ENNReal.rpow_eq_pow]
          rw [lintegral_const_mul'' _ ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
                                          Metric.isOpen_ball.measurableSet).pow_const s)]
          rfl)

/-- The real density in the scaled one-rooted fusion integrals. -/
def fusionRootOnlyKernel (γ α₁ α₂ α₃ : ℝ) (y z x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x * Real.exp (γ ^ 2 * gffKernel (y * z) x))

/-- The moving rooted mass, including both colliding insertion points. -/
def fusionRootOnlyMass (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x, fusionRootOnlyKernel γ α₁ α₂ α₃ y z x ∂μ

/-- The part of the moving mass in the disk about zero. -/
def fusionRootOnlyBadMass (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (δ : ℝ)
    (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball (0 : ℂ) δ, fusionRootOnlyKernel γ α₁ α₂ α₃ y z x ∂μ

/-- The part of the moving mass outside the disk about zero. -/
def fusionRootOnlyGoodMass (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (δ : ℝ)
    (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x in {x : ℂ | δ ≤ ‖x‖}, fusionRootOnlyKernel γ α₁ α₂ α₃ y z x ∂μ

theorem fusionRootOnlyKernel_measurable :
    Measurable (fusionRootOnlyKernel γ α₁ α₂ α₃ y z) := by
  apply ENNReal.measurable_ofReal.comp
  exact Measurable.mul ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp 
       (measurable_const.prodMk measurable_id)) (measurable_const.mul (measurable_pointRootPotential.comp
      (measurable_const.prodMk measurable_id))).exp

theorem fusionRootOnlyMass_split {δ : ℝ} :
    fusionRootOnlyMass γ α₁ α₂ α₃ y z μ =
      fusionRootOnlyBadMass γ α₁ α₂ α₃ y z δ μ + fusionRootOnlyGoodMass γ α₁ α₂ α₃ y z δ μ := (lintegral_add_compl _ Metric.isOpen_ball.measurableSet).symm.trans
                                                                                          (by rw [show (Metric.ball (0 : ℂ) δ)ᶜ = {x  | δ ≤ ‖x‖} by
                                                                                                  ext x
                                                                                                  simp]; rfl)

include hX hγ hγ2 hM

theorem fusionRootOnlyMass_eq_rooted_ae :
    ∀ᵐ ω ∂P, fusionRootOnlyMass γ α₁ α₂ α₃ y z (M ω) =
      coulombMass γ (gmcRootedMeasure γ (y * z) (M ω)) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ := by
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hz h0 h1
  have hrz : gmcRootedMeasure γ (y * z) ((M ω) : Measure ℂ) _ = 0 := withDensity_absolutelyContinuous _ _ hz
  have hr0 : gmcRootedMeasure γ (y * z) ((M ω) : Measure ℂ) _ = 0 := withDensity_absolutelyContinuous _ _ h0
  have hr1 : gmcRootedMeasure γ (y * z) ((M ω) : Measure ℂ) _ = 0 := withDensity_absolutelyContinuous _ _ h1
  rw [Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ 0 hrz hr0 hr1), gmcRootedMeasure]
  have hd : Measurable  fun x : ℂ => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel (y * z) x))  :=
    ENNReal.measurable_ofReal.comp  (measurable_const.mul (measurable_pointRootPotential.comp
      (measurable_const.prodMk measurable_id))).exp 
  have hk : Measurable  fun x : ℂ => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x)  :=
    ENNReal.measurable_ofReal.comp ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
      (f := fun x : ℂ => ((0 : ℂ), x)) (measurable_const.prodMk measurable_id))
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hk]
  apply lintegral_congr
  intro x
  dsimp [fusionRootOnlyKernel]
  rw [mul_comm, ENNReal.ofReal_mul (Real.exp_nonneg _)]

end DOZZ.Proofs
