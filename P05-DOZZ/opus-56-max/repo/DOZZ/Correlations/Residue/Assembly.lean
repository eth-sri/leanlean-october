module

import DOZZ.Correlations.SeparatedTail.MixedMoment
public import DOZZ.Correlations.Residue.ChartMass
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Correlations.Residue.TailMoments
import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.Correlations.Tails.ParameterIntegralLimit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import DOZZ.GMC.SharpMoments.SeibergUniform
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import DOZZ.Correlations.SumTail.Reduction
public import DOZZ.Complex.Basic
import DOZZ.ShiftEquations.Strip.SmallPower
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GMC.SharpMoments.SeibergPieces
import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Correlations.Tails.OneInsertionTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Brownian.IsSourceLateralProjection

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal Classical

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (a S γ : ℝ) {P : Measure Ω} (b : ℝ) {X : Ω → Distr}
  (α : ℝ) {M : Ω → Measure ℂ} (c β : ℝ) {Y : Ω → ℝ≥0∞} (d₀ : ℝ) {r : ℝ} (α2 Rbar : ℝ) (z : ℂ)
  (hY : AEMeasurable Y P) (α3 : ℝ) {dT η : ℝ} (w : ℂ) {C : ℝ} (x : ℂ) (hγ : 0 < γ) (hβ : 0 < β)
  (hz : 2 ≤ ‖z‖) (hγ2 : γ < 2) (hd₀ : 0 < d₀) {q : ℝ} (hz8 : ‖z‖ ≤ 8) (hη : 0 < η)
  (hX : IsEquatorGFF P X) (hzw : 3 ≤ ‖z - w‖) (hC : 0 ≤ C) (hx : x ∈ Metric.ball z 1)
  (hM : IsGMCOf P X γ M) (hdT : 0 < dT)

include hγ hγ2 hX hM in
/-- Exact normalization of the finite-chart moment residue. One critical root gives factor
2, while the coalesced pair gives factor 4. No large-position limiting theorem is used. -/
theorem residue_unit_limit_from_chart_limit (m : ℝ) (hmass : Tendsto (fun ε  => ε *
        (∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α3, α2] ![3, 7] (α3 - α2 + ε))
          (reflectionExponent γ α3 - ε / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 (m * γ * reflectionExponent γ α3 *
        4 ^ (-(γ * α2 * reflectionExponent γ α3)) * Rbar))) :
    Tendsto (fun ε  => ε * unitVolumeStructureConstant P M γ
      (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
      (𝓝 (2 * m * reflectionExponent γ α3 * Rbar)) := by
  let p := reflectionExponent γ α3
  have hs ε : sExp γ α3 α2 (α3 - α2 + ε) = -p + ε / γ := by
    dsimp only [p]
    unfold sExp reflectionExponent
    ring
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) _ := tendsto_id.mono_left nhdsWithin_le_nhds
  have hexplim : Tendsto (fun ε  =>
      -(γ * (2 * α2 - ε) * (-p + ε / γ) / 2)) (𝓝[>] 0) (𝓝 (γ * α2 * p)) := by
    have hl : Tendsto (fun ε  => 2 * α2 - ε) (𝓝[>] 0) (𝓝 (2 * α2)) := by
      simpa using  tendsto_const_nhds.sub he 
    have hr : Tendsto (fun ε  => -p + ε / γ) (𝓝[>] 0) (𝓝 (-p)) := by
      simpa using  tendsto_const_nhds.add (he.div_const γ) 
    have hh := (((hl.const_mul γ).mul hr).div_const 2).neg
    grind
  convert  (((Real.continuous_const_rpow (by norm_num : (4 : ℝ) ≠ 0)).continuousAt.tendsto.comp hexplim).const_mul (2 / γ)).mul hmass  using 1
  · grind [unitVolumeStructureConstant_swap13, residue_unitVolume_finite_chart]
  · have hpowers : (4 : ℝ) ^ (γ * α2 * p) * 4 ^ (-(γ * α2 * p)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
    grind

/-- Only the real weight outside the insertion ball is truncated. The local insertion mass
uses its exact Coulomb density on the whole unit ball. -/
def residueLocalWeight (γ S α : ℝ) (w x : ℂ) : ℝ :=
  (min (max 1 ‖x‖) 10) ^ (γ * S) / (max 1 ‖x - w‖) ^ (γ * α)

include hz hz8 hzw hx in
/-- The truncations are inactive throughout each admissible insertion ball. -/
theorem residue_localWeight_eq :
    residueLocalWeight γ S α w x = ‖x‖ ^ (γ * S) / ‖x - w‖ ^ (γ * α) := by
  have hd : ‖x - z‖ < 1 := by simp_all [dist_eq_norm]
  have hzx : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
    grind [norm_sub_rev, sub_add_cancel, norm_add_le] 
  have hxx : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
    simpa using norm_add_le (x - z) z
  have hsep : ‖z - w‖ ≤ ‖x - z‖ + ‖x - w‖ := by
    have hh := norm_add_le (z - x) (x - w)
    simp_all [norm_sub_rev ..]
  unfold residueLocalWeight
  grind

/-- A local weight is positive, including its globally truncated values. -/
theorem residue_localWeight_pos :
    0 < residueLocalWeight γ S α w x := div_pos (by positivity) (by positivity)

/-- Jointly smooth untruncated local density, away from zero and the other insertion. -/
theorem residue_localDensity_contDiffAt {t : ℝ × ℂ} (h0 : t.2 ≠ 0) (hw : t.2 ≠ w) :
    ContDiffAt ℝ 1 (fun u  => ‖u.2‖ ^ (γ * (S + u.1)) /
      ‖u.2 - w‖ ^ (γ * α)) t := ((contDiffAt_snd.norm ℂ h0).rpow (by fun_prop) (norm_ne_zero_iff.mpr h0)).div
                            (((contDiffAt_snd.sub contDiffAt_const).norm ℂ (sub_ne_zero.mpr hw)).rpow_const_of_ne (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)))
                            (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) _).ne'

include hz hz8 hzw hx

/-- The actual Coulomb density is the local singular density of `DOZZ.localSingularMass` on the
unit ball. Only the atomless roots themselves are excluded. -/
theorem residue_local_coulomb_integrand (hxz : x ≠ z) (hxw : x ≠ w) :
    ENNReal.ofReal (residueLocalWeight γ (a + b + c) b w x) *
      ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * a) =
        coulombWeight γ ![a, b] ![z, w] c x := by
  have hd : ‖x - z‖ < 1 := by simp_all [dist_eq_norm]
  have hzbound : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
    grind [norm_sub_rev, sub_add_cancel, norm_add_le]
  have hn : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one (by linarith)
  have hnp : normPlus x = _ := max_eq_right (by linarith)
  have hzpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hwpos : 0 < ‖x - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxw)
  rw [residue_localWeight_eq _ γ b z w x hz hz8 hzw hx]
  unfold coulombWeight
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ENNReal.rpow_eq_pow, hnp]
  rw [ENNReal.ofReal_rpow_of_pos hzpos,
    ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    Real.div_rpow hn.le hzpos.le, Real.div_rpow hn.le hwpos.le,
    show -γ * a = -(γ * a) by ring, Real.rpow_neg hzpos.le]
  congr 1
  rw [show γ * (a + b + c) = γ * a + γ * b + γ * c by ring,
    Real.rpow_add hn, Real.rpow_add hn]
  ring

omit hx

/-- Exact decomposition, including the entire noncritical root and infinity region in the
complement. Root atomlessness makes the integrand convention of `DOZZ.coulombMass` at the roots
irrelevant. -/
theorem residue_mass_decomposition {μ : Measure ℂ} (hμz : μ {z} = 0) (hμw : μ {w} = 0) :
    coulombMass γ μ ![a, b] ![z, w] c =
       ∫⁻ x, if x ∈ Metric.ball z 1 then
          ENNReal.ofReal (residueLocalWeight γ (a + b + c) b w x) *
            ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * a) else 0 ∂μ  +
      ∫⁻ x, if x ∉ Metric.ball z 1 then coulombWeight γ ![a, b] ![z, w] c x else 0 ∂μ := by
  have hF : Measurable (residueLocalWeight γ (a + b + c) b w) := by
    unfold residueLocalWeight
    fun_prop
  have hloc : Measurable  fun x  => if x ∈ Metric.ball z 1 then
      ENNReal.ofReal _ *
        ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * a) else 0  :=
    Measurable.ite Metric.isOpen_ball.measurableSet
      ((ENNReal.measurable_ofReal.comp hF).mul
        (ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp (by fun_prop))))
      measurable_const
  rw [coulombMass_eq_lintegral_coulombWeight, ← lintegral_add_left hloc]
  apply lintegral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμz, measure_eq_zero_iff_ae_notMem.mp hμw]
    with x hxz hxw
  by_cases hx : x ∈ Metric.ball z 1
  · simp only [hx, ite_true, not_true_eq_false, ite_false, add_zero]
    exact (residue_local_coulomb_integrand a γ b c z w x hz hz8 hzw hx hxz hxw).symm
  simp [hx]

omit hz hz8 hzw

include hβ hη

/-- A strictly decaying power-tail estimate excludes infinite insertion mass. -/
theorem residue_ae_finite_of_tail [IsProbabilityMeasure P] (htail : ∀ t , 1 ≤ t →
      |(P {ω | ENNReal.ofReal t < Y ω}).toReal - c * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    ∀ᵐ ω ∂P, Y ω ≠ ⊤ := by
  have hbound : ∀ᶠ t  in atTop,
      (P {ω | Y ω = ⊤}).toReal ≤ c * t ^ (-β) + C * t ^ (-β - η) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hmr := ENNReal.toReal_mono (by simp) (measure_mono  fun ω hω => by simp_all  : P {ω | Y ω = ⊤} ≤ P {ω | ENNReal.ofReal t < Y ω})
    grind
  exact measure_eq_zero_iff_ae_notMem.mp ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (by
                                                                                            simpa using ((tendsto_rpow_neg_atTop hβ).const_mul c).add
                                                                                                          ((by simpa only [neg_add_rev, add_comm, sub_eq_add_neg] using tendsto_rpow_neg_atTop (add_pos hβ hη) :
                                                                                                            Tendsto (fun t : ℝ => t ^ (-β - η)) atTop (𝓝 0)).const_mul C)) hbound) ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top P _))

include hγ hd₀ hC in
/-- Extended masses with the uniform tail remainder have the real moment residue used in the
three-to-two residue bridge. Almost-sure finiteness is derived from the tail estimate for each
member of the family. -/
theorem residue_extended_uniform_tail_limit [IsProbabilityMeasure P] (Y : ℝ → Ω → ℝ≥0∞) {c : ℝ → ℝ} (c₀ : ℝ) (hY : ∀ d, 0 < d → d < d₀ → AEMeasurable (Y d) P) (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀)) (htail : ∀ d, 0 < d → d < d₀ → ∀ t , 1 ≤ t →
      |(P {ω | ENNReal.ofReal t < Y d ω}).toReal - c d * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    Tendsto (fun d => d * ∫ ω, (Y d ω).toReal ^ (β - d / γ) ∂P)
      (𝓝[>] 0) (𝓝 (γ * β * c₀)) := by
  apply residue_real_uniform_tail_limit  (Y := fun d ω => (Y d ω).toReal) (c := c) (c₀ := c₀) (β := β) (η := η) (γ := γ) (d₀ := d₀) (C := C) hβ hη hγ hd₀ hC (fun d hd hd' => ENNReal.measurable_toReal.comp_aemeasurable (by fun_prop)) (fun _ _ _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg) hc
  intro d hd hd' t ht
  rw [residue_realUpperTail_toReal (P := P) t (by positivity) (by fun_prop) (residue_ae_finite_of_tail (P := P) (η := η) (C := C) _ β hβ hη (htail d hd hd'))]
  grind

omit hβ hη

include hY

/-- A finite positive moment excludes infinite mass and gives real-power integrability. -/
theorem residue_real_moment_of_extended_bound (hr : 0 < r) (hfinite :  ∫⁻ ω, ENNReal.rpow (Y ω) r ∂P  ≠ ⊤) :
    (∀ᵐ ω ∂P, Y ω ≠ ⊤) ∧ Integrable (fun ω => (Y ω).toReal ^ r) P ∧
       ∫ ω, (Y ω).toReal ^ r ∂P  = (∫⁻ ω, ENNReal.rpow (Y ω) r ∂P).toReal := by
  have hpow  := hY.pow_const r
  have hf  := ae_lt_top' hpow hfinite
  refine ⟨hf.mono fun ω hω =>
(ENNReal.rpow_eq_top_iff_of_pos hr).not.mp hω.ne, ?_, ?_⟩
  · simpa only [ENNReal.toReal_rpow] using  integrable_toReal_of_lintegral_ne_top hpow hfinite 
  · simpa only [ENNReal.rpow_eq_pow, ENNReal.toReal_rpow] using integral_toReal hpow hf

/-- Finite masses permit conversion between their literal extended moment and real moment. -/
theorem residue_integral_toReal_rpow (hfinite : ∀ᵐ ω ∂P, Y ω ≠ ⊤) (hq : 0 ≤ q) :
     ∫ ω, (Y ω).toReal ^ q ∂P  = (∫⁻ ω, ENNReal.rpow (Y ω) q ∂P).toReal := by
  simpa only [ENNReal.rpow_eq_pow, ENNReal.toReal_rpow] using integral_toReal (hY.pow_const q) (hfinite.mono fun ω => ENNReal.rpow_lt_top_of_nonneg hq)

include hβ hη hC in
/-- Tail-derived integrability inside the convergent moment strip. -/
theorem residue_real_power_integrable_of_extended_tail [IsProbabilityMeasure P] (hq : 0 < q) (hqβ : q < β) (htail : ∀ t , 1 ≤ t →
      |(P {ω | ENNReal.ofReal t < Y ω}).toReal - c * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    Integrable (fun ω => (Y ω).toReal ^ q) P := by
  apply (realMoment_tail_error (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (ENNReal.measurable_toReal.comp_aemeasurable hY) hη hq c hqβ hC ?_).1
  intro t ht
  rw [residue_realUpperTail_toReal t (by positivity) hY (residue_ae_finite_of_tail c β hβ hη htail)]
  grind

omit hY

include hγ hβ hd₀ in
/-- Adding a uniformly higher-integrable extended mass preserves the moment
residue. All real/extended conversions and finiteness conditions are proved explicitly. -/
theorem residue_extended_addition_preserves_limit [IsProbabilityMeasure P] {A : ℝ → Ω → ℝ≥0∞} (R : ℝ → Ω → ℝ≥0∞) {L : ℝ} {K : ℝ≥0∞} (hdβ : d₀ ≤ γ * β) (hβr : β < r) (hK : K < ⊤) (hA : ∀ d, 0 < d → d < d₀ → AEMeasurable (A d) P) (hR : ∀ d, 0 < d → d < d₀ → AEMeasurable (R d) P) (hAfin : ∀ d, 0 < d → d < d₀ → ∀ᵐ ω ∂P, A d ω ≠ ⊤) (hiA : ∀ d, 0 < d → d < d₀ → Integrable (fun ω => (A d ω).toReal ^ (β - d / γ)) P) (hRbound : ∀ d, 0 < d → d < d₀ → ∫⁻ ω, ENNReal.rpow (R d ω) r ∂P ≤ K) (hlim : Tendsto (fun d => d * ∫ ω, (A d ω).toReal ^ (β - d / γ) ∂P)
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun d => d * (∫⁻ ω, ENNReal.rpow (A d ω + R d ω) (β - d / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 L) := by
  have hr  := hβ.trans hβr
  have hq d (hd : 0 < d) (hd' : d < d₀) : 0 < β - d / γ ∧ β - d / γ < β := by
    have hh : d / γ < β := (div_lt_iff₀ hγ).mpr (by linarith)
    simp_all
  have hRp d hd hd' :=
    residue_real_moment_of_extended_bound (P := P) (r := r) (by fun_prop) hr ((hRbound d hd hd').trans_lt hK).ne
  have hRlower d (hd : 0 < d) (hd' : d < d₀) :
      Integrable (fun ω => (R d ω).toReal ^ (β - d / γ)) P ∧
        (∫ ω, (R d ω).toReal ^ (β - d / γ) ∂P) ≤ 1 + K.toReal := by
    have hh := residue_integral_lower_power_le (P := P) (Y := fun ω => (R d ω).toReal) r (hq d hd hd').1.le ((hq d hd hd').2.trans hβr).le (by fun_prop) (by simp) (hRp d hd hd').2.1
    refine ⟨hh.1, hh.2.trans ?_⟩
    grind [add_le_add, ENNReal.toReal_mono]
  have hadd := residue_addition_preserves_limit (P := P) (A := fun d ω => (A d ω).toReal) (β := β) (d₀ := d₀) (L := L) (fun d ω => (R d ω).toReal) hd₀ (fun d hd hd' => ENNReal.measurable_toReal.comp_aemeasurable (by fun_prop)) (fun d hd hd' => ENNReal.measurable_toReal.comp_aemeasurable (by fun_prop)) (fun _ _ _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg) (fun _ _ _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg) (fun d hd hd' => ⟨(hq d hd hd').1.le, (hq d hd hd').2.le⟩) hiA (fun d hd hd' => (hRlower d hd hd').1) (fun d hd hd' => (hRlower d hd hd').2) hlim
  have hnear : ∀ᶠ d  in 𝓝[>] 0, 0 < d ∧ d < d₀ := by
    filter_upwards [self_mem_nhdsWithin,
      (Filter.eventually_of_mem (Iio_mem_nhds hd₀) fun _ h => h).filter_mono nhdsWithin_le_nhds]
      with d hd hd'
    grind
  apply hadd.congr'
  filter_upwards [hnear] with d hd
  congr 1
  have hfin  :=
    (hAfin d hd.1 hd.2).and (hRp d hd.1 hd.2).1 |>.mono (fun _ => ENNReal.add_ne_top.mpr)
  rw [← residue_integral_toReal_rpow (P := P) (Y := fun ω => A d ω + R d ω) ((hA d hd.1 hd.2).add (hR d hd.1 hd.2)) hfin (hq d hd.1 hd.2).1.le]
  apply integral_congr_ae
  filter_upwards [hAfin d hd.1 hd.2, (hRp d hd.1 hd.2).1] with ω ha hr
  rw [ENNReal.toReal_add ha hr]

include hz hz8 hzw

/-- The background norm cancels the zero-mode power at the critical total charge. The
remaining epsilon-dependent factor tends to one; the insertion separation remains explicit. -/
theorem residue_chart_tail_coefficient {ε : ℝ} (hγ : γ ≠ 0) :
    oneInsertionTailCoefficient γ α z
      (residueLocalWeight γ (2 * α + ε) β w z) Rbar =
      ‖z‖ ^ (γ * ε * reflectionExponent γ α) *
        ‖z - w‖ ^ (-(γ * β * reflectionExponent γ α)) * Rbar := by
  have hn  := lt_of_lt_of_le (by positivity) hz
  have hd  := lt_of_lt_of_le (by positivity) hzw
  rw [residue_localWeight_eq _ γ β z w z hz hz8 hzw (by simp)]
  unfold oneInsertionTailCoefficient
  change _ ^ (-4 * α * _) *
    _ ^  reflectionExponent ..  * Rbar = _
  rw [Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hn.le, ← Real.rpow_mul hd.le, div_eq_mul_inv,
    ← Real.rpow_neg hd.le]
  calc _ =  ‖z‖ ^ (-4 * α * (Q γ - α)) *
        ‖z‖ ^ (γ * (2 * α + ε) * reflectionExponent γ α)  *
        ‖z - w‖ ^ (-(γ * β * reflectionExponent γ α)) * Rbar := by ring
    _ = _ := by rw [← Real.rpow_add hn, show -4 * α * (Q γ - α) + γ * (2 * α + ε) * reflectionExponent γ α =
      γ * ε * reflectionExponent γ α by
                    unfold reflectionExponent
                    grind]

/-- Exact limiting coefficient for any of the admissible chart insertion points. -/
theorem residue_chart_tail_coefficient_limit (hγ : γ ≠ 0) :
    Tendsto (fun ε  => oneInsertionTailCoefficient γ α z
      (residueLocalWeight γ (2 * α + ε) β w z) Rbar) (𝓝[>] 0)
      (𝓝 (‖z - w‖ ^ (-(γ * β * reflectionExponent γ α)) * Rbar)) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) _ := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow := (Real.continuous_const_rpow (by positivity)).continuousAt.tendsto.comp
    ((he.const_mul γ).mul_const (reflectionExponent γ α))
  simpa only [residue_chart_tail_coefficient γ α β Rbar z w hz hz8 hzw hγ,
    mul_zero, zero_mul, Real.rpow_zero, one_mul, Function.comp_def] using
    (hpow.mul_const _).mul_const Rbar

omit hz hz8 hzw

include hγ hγ2 hX hM hdT

include hη hC in
/-- All moment, complement, chart and normalization steps of the unequal-charge residue are
proved. The remaining input is the one-insertion estimate, uniform in the actual epsilon family. -/
theorem residue_unit_unequal_of_oneInsertion_estimate (hα2 : 0 < α2) (hα23 : α2 < α3) (hα3 : γ / 2 < α3) (hα3Q : α3 < Q γ) (htail : ∀ ε, 0 < ε → ε < dT → ∀ t , 1 ≤ t →
      |(P {ω | ENNReal.ofReal t < localSingularMass M
        (residueLocalWeight γ (2 * α3 + ε) α2 7) 3 γ α3 ω}).toReal -
        oneInsertionTailCoefficient γ α3 3 (residueLocalWeight γ (2 * α3 + ε) α2 7 3) Rbar *
          t ^ (-reflectionExponent γ α3)| ≤ C * t ^ (-reflectionExponent γ α3 - η)) :
    Tendsto (fun ε  => ε * unitVolumeStructureConstant P M γ
      (α3 - α2 + ε) α2 α3) (𝓝[>] 0) (𝓝 (2 * reflectionExponent γ α3 * Rbar)) := by
  let _ : IsProbabilityMeasure P := hX.1
  let p := reflectionExponent γ α3
  have hp := (residue_critical_order_bounds hγ hα3 hα3Q).1
  obtain ⟨dR, ρ, hdR, hρ, K, hK, hKb⟩ := (show ∃ d₀ ρ , 0 < d₀ ∧ 0 < ρ ∧ ∃ K , K < ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε < d₀ → ∫⁻ ω, ENNReal.rpow (∫⁻ x, if x ∉ Metric.ball (3 : ℂ) 1 then coulombWeight γ ![α3, α2] ![3, 7] (α3 - α2 + ε) x else 0 ∂M ω) (reflectionExponent γ α3 + ρ) ∂P ≤ K by
      obtain ⟨d₀, ρ, hd₀, hρ, K, hK, hKb⟩ := (show ∃ d₀ ρ , 0 < d₀ ∧ 0 < ρ ∧ ∃ K , K < ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε < d₀ → ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α2] ![7] (α3 - α2 + ε)) (reflectionExponent γ α3 + ρ) ∂P ≤ K by
          let p := reflectionExponent γ α3
          let τ := min (2 * (α3 - γ / 2) / γ)
            (min (2 * α2 / γ) (2 * (α3 - α2) / γ))
          have hτ : 0 < τ := residue_unequal_threshold_gap hγ hα2 hα23 hα3
          have hτb : τ ≤ _ := min_le_left _ _
          have hτi : τ ≤ _ := (min_le_right _ _).trans (min_le_right _ _)
          have hτinf : τ ≤ _ := (min_le_right _ _).trans (min_le_left _ _)
          obtain ⟨K, hK, hKb⟩ := coulombMass_moment_uniform_pos (δ := 1 / 8) (Rr := 14) (Zs := 7) (A := α3 + 1) (g := τ / 8) hX hγ hγ2 hM 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
          refine ⟨min (α2 / 2) (γ * τ / 8), τ / 8, lt_min (by positivity) (by positivity), by positivity, K, hK, ?_⟩
          intro ε hε hεd
          have hετ : ε < _ := hεd.trans_le (min_le_right _ _)
          have hεloss : 2 * ε / γ < τ / 4 := by
            apply (div_lt_iff₀ hγ).mpr
            linarith
          have hp : 0 < p := (residue_critical_order_bounds hγ hα3 hα3Q).1
          have hbulk : 4 / γ ^ 2 - p = 2 * (α3 - γ / 2) / γ := by
            dsimp only [p]
            unfold reflectionExponent Q
            ring
          have hi : 2 / γ * (Q γ - α2) - p = 2 * (α3 - α2) / γ := by
            dsimp only [p]
            unfold reflectionExponent
            ring
          have hinf : 2 / γ * (Q γ - (α3 - α2 + ε)) - p = 2 * α2 / γ - 2 * ε / γ := by
            grind
          apply hKb _ _ _ (p + τ / 8)
          · norm_num
          · norm_num
          · intro j; fin_cases j; norm_num
          · intro j; fin_cases j
            change |α2| ≤ _
            grind
          · grind
          · positivity
          · linarith
          · intro k; fin_cases k
            change _ ≤ _ * (_ - α2)
            linarith
          linarith)
      let t := reflectionExponent γ α3 + ρ
      have ht  := (add_pos (residue_critical_order_bounds hγ hα3 hα3Q).1 hρ).le
      refine ⟨d₀, ρ, hd₀, hρ,  ENNReal.ofReal ((5 : ℝ) ^ (γ * α3))  ^ t * K,
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ht ENNReal.ofReal_ne_top) hK, ?_⟩
      intro ε hε hεd
      have hh : (∫⁻ ω, ENNReal.rpow (∫⁻ x, if x ∉ Metric.ball (3 : ℂ) 1 then coulombWeight γ ![α3, α2] ![(3 : ℂ), (7 : ℂ)] (α3 - α2 + ε) x else 0 ∂M ω) t ∂P) ≤ (ENNReal.ofReal ((‖(3 : ℂ)‖ + 2) ^ (γ * α3))) ^ t * ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α2] ![(7 : ℂ)] (α3 - α2 + ε)) t ∂P := by
          rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg ht ENNReal.ofReal_ne_top).ne]
          apply lintegral_mono
          intro ω
          exact (ENNReal.rpow_le_rpow (residue_complement_mass_le (α3 - α2 + ε) α2 (mul_nonneg hγ.le (by linarith)) (3 : ℂ) (7 : ℂ)) ht).trans_eq (by
                  rw [inversionMoment_mul_rpow (by positivity) ENNReal.ofReal_ne_top]
                  rfl)
      norm_num only [Complex.norm_ofNat] at hh
      exact hh.trans (mul_le_mul_right (hKb ε hε hεd) _))
  let d₀ := min dT (min dR (γ * p))
  have hd₀  := lt_min hdT (lt_min hdR (mul_pos hγ hp))
  have hdT' : d₀ ≤ dT := min_le_left _ _
  have hdR' : d₀ ≤ dR := (min_le_right _ _).trans (min_le_left _ _)
  have hdβ : d₀ ≤ _ := (min_le_right _ _).trans (min_le_right _ _)
  let A : ℝ → Ω → ℝ≥0∞ := fun ε =>
    localSingularMass M (residueLocalWeight γ (2 * α3 + ε) α2 7) 3 γ α3
  let R : ℝ → Ω → ℝ≥0∞ := fun ε ω => ∫⁻ x, if x ∉ Metric.ball (3 : ℂ) 1 then
    coulombWeight γ ![α3, α2] ![3, 7] (α3 - α2 + ε) x else 0 ∂M ω
  have hA (ε : ℝ) : AEMeasurable (A ε) P :=
    localSingularMass_aemeasurable _ hX hγ hγ2 hM (by unfold residueLocalWeight; fun_prop) _
  have hR (ε : ℝ) : AEMeasurable (R ε) P := by
    have hf : Measurable (fun x  => if x ∉ Metric.ball (3 : ℂ) 1 then
        coulombWeight γ ![α3, α2] ![3, 7] (α3 - α2 + ε) x else 0) :=
      Measurable.ite Metric.isOpen_ball.measurableSet.compl (measurable_coulombWeight _ _ _ _) measurable_const
    exact (Measure.measurable_lintegral hf).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM)
  have hlimA : Tendsto (fun ε  => ε * ∫ ω, (localSingularMass M (residueLocalWeight γ (2 * α3 + ε) α2 7) 3 γ α3 ω).toReal ^ (reflectionExponent γ α3 - ε / γ) ∂P) (𝓝[>] 0) (𝓝 (γ * reflectionExponent γ α3 * (4 : ℝ) ^ (-(γ * α2 * reflectionExponent γ α3)) * Rbar)) := by
      let _  := hX.1
      have hcoef := residue_chart_tail_coefficient_limit γ α3 α2 Rbar 3 7 (by norm_num) (by norm_num) (by norm_num) hγ.ne'
      have hn : ‖(3 : ℂ) - 7‖ = 4 := by norm_num
      have hh := residue_extended_uniform_tail_limit  γ _ d₀ hγ (residue_critical_order_bounds hγ hα3 hα3Q).1 hd₀ hη hC _ ((4 : ℝ) ^ (-(γ * α2 * reflectionExponent γ α3)) * Rbar) (fun ε _ _ => localSingularMass_aemeasurable _ hX hγ hγ2 hM (by unfold residueLocalWeight; fun_prop) _) (by grind) fun ε hε hεd => htail ε hε (hεd.trans_le hdT')
      grind
  have hq (ε : ℝ) (hε : 0 < ε) (hεd : ε < d₀) : 0 < p - ε / γ ∧ p - ε / γ < p := by
    have hh : ε / γ < p := (div_lt_iff₀ hγ).mpr (by linarith)
    simp_all
  have htail' (ε : ℝ) (hε : 0 < ε) (hεd : ε < d₀) := htail ε hε (hεd.trans_le hdT')
  have hAfin ε hε hεd  :=
    residue_ae_finite_of_tail _ p hp hη (htail' ε hε hεd)
  have hiA ε hε hεd  :=
    residue_real_power_integrable_of_extended_tail _ p (hA ε) hp hη hC (hq ε hε hεd).1 (hq ε hε hεd).2 (htail' ε hε hεd)
  have hsum := residue_extended_addition_preserves_limit γ p d₀ hγ hp hd₀ R hdβ (lt_add_of_pos_right _ hρ) hK (fun ε _ _ => hA ε) (fun ε _ _ => hR ε) hAfin hiA (fun ε hε hεd => hKb ε hε (hεd.trans_le hdR')) hlimA
  have hdecomp ε : ∀ᵐ ω ∂P,
      coulombMass γ (M ω) ![α3, α2] ![3, 7] (α3 - α2 + ε) = A ε ω + R ε ω := by
    filter_upwards [((gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 3).and
                       (gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 7))] with ω hω
    rw [residue_mass_decomposition α3 γ α2 _ 3 7 (by norm_num) (by norm_num) (by norm_num) hω.1 hω.2, show α3 + α2 + (α3 - α2 + ε) = 2 * α3 + ε by ring]
    rfl
  simpa only [mul_one] using residue_unit_limit_from_chart_limit γ α2 Rbar α3 hγ hγ2 hX hM 1 (by simpa using (by
          apply hsum.congr'
          filter_upwards [] with ε
          congr 2
          exact lintegral_congr_ae ((hdecomp ε).mono fun ω hω => congrArg (fun v  => ENNReal.rpow v (p - ε / γ)) hω.symm)))

/-- The coalesced two-insertion estimate gives the factor-four unit-volume residue. All
remaining moment, complement and chart obligations are supplied by proved source helpers. -/
theorem residue_unit_equal_of_twoInsertion_estimate (hα : γ / 2 < α) (hαQ : α < Q γ) (htail : ∀ θ , 0 < θ → ∃ C , 0 ≤ C ∧
      ∀ ε, 0 < ε → ε < dT → ∀ t , 1 ≤ t →
        |(P {ω | ENNReal.ofReal t <
            localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω +
            localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω}).toReal -
          (oneInsertionTailCoefficient γ α 3 (residueLocalWeight γ (2 * α + ε) α 7 3) Rbar * t ^ (-reflectionExponent γ α) +
           oneInsertionTailCoefficient γ α 7 (residueLocalWeight γ (2 * α + ε) α 3 7) Rbar * t ^ (-reflectionExponent γ α))| ≤
          C * t ^ (-(twoInsertionTailCeiling γ α α - θ))) :
    Tendsto (fun ε  => ε * unitVolumeStructureConstant P M γ ε α α)
      (𝓝[>] 0) (𝓝 (4 * reflectionExponent γ α * Rbar)) := by
  let _ : IsProbabilityMeasure P := hX.1
  let p := reflectionExponent γ α
  have hp := (residue_critical_order_bounds hγ hα hαQ).1
  let θ := (twoInsertionTailCeiling γ α α - p) / 2
  have hθ : 0 < θ := div_pos (sub_pos.mpr (residue_equal_twoInsertionTailCeiling_gt hγ hα hαQ)) (by norm_num)
  have hexp : -(twoInsertionTailCeiling γ α α - θ) = -p - θ := by ring
  obtain ⟨C, hC, hCb⟩ := htail θ hθ
  obtain ⟨dR, ρ, hdR, hρ, K, hK, hKb⟩ := (show ∃ d₀ ρ : ℝ, 0 < d₀ ∧ 0 < ρ ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε < d₀ → ∫⁻ ω, ENNReal.rpow (∫⁻ x, if ∀ k : Fin 2, x ∉ Metric.ball (![3, 7] k) 1 then coulombWeight γ ![α, α] ![3, 7] ε x else 0 ∂M ω) (reflectionExponent γ α + ρ) ∂P ≤ K by
      obtain ⟨d₀, ρ, hd₀, hρ, K, hK, hKb⟩ := (show ∃ d₀ ρ : ℝ, 0 < d₀ ∧ 0 < ρ ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε < d₀ → ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![] ![] ε) (reflectionExponent γ α + ρ) ∂P ≤ K by
          let p := reflectionExponent γ α
          let τ := min (2 * (α - γ / 2) / γ) (2 * α / γ)
          have hα0 : 0 < α := lt_trans (by positivity) hα
          have hτ : 0 < τ := lt_min (by positivity) (by positivity)
          have hτb : τ ≤ _ := min_le_left _ _
          have hτinf : τ ≤ _ := min_le_right _ _
          obtain ⟨K, hK, hKb⟩ := coulombMass_moment_uniform_pos (δ := 1 / 8) (Rr := 1) (Zs := 0) (A := α + 1) (g := τ / 8) hX hγ hγ2 hM 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
          refine ⟨min (α / 2) (γ * τ / 8), τ / 8, lt_min (by positivity) (by positivity), by positivity, K, hK, ?_⟩
          intro ε hε hεd
          have hετ : ε < _ := hεd.trans_le (min_le_right _ _)
          have hεloss : 2 * ε / γ < τ / 4 := by
            apply (div_lt_iff₀ hγ).mpr
            linarith
          have hp : 0 < p := (residue_critical_order_bounds hγ hα hαQ).1
          have hbulk : 4 / γ ^ 2 - p = 2 * (α - γ / 2) / γ := by
            dsimp only [p]
            unfold reflectionExponent Q
            ring
          have hinf : 2 / γ * (Q γ - ε) - p = 2 * α / γ - 2 * ε / γ := by
            dsimp only [p]
            unfold reflectionExponent
            ring
          apply hKb _ _ ε (p + τ / 8)
          · simp
          · simp
          · simp
          · simp
          · grind
          · positivity
          · linarith
          · simp
          linarith)
      let t := reflectionExponent γ α + ρ
      let A := ∏ k : Fin 2, ENNReal.ofReal ((‖(![3, 7] : Fin 2 → ℂ) k‖ + 2) ^ (γ * α))
      have ht : 0 ≤ t := (add_pos (by positivity) hρ).le
      refine ⟨d₀, ρ, hd₀, hρ, A ^ t * K, ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ht ((ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne : A ≠ ⊤)) hK, ?_⟩
      intro ε hε hεd
      exact (residue_all_complement_moment_le (P := P) (γ := γ) M ε t ht (fun k => by fin_cases k <;> exact mul_nonneg hγ.le (lt_trans (by positivity) hα).le)).trans (mul_le_mul_right (hKb ε hε hεd) _))
  let d₀ := min dT (min dR (γ * p))
  have hd₀ : 0 < d₀ := lt_min hdT (by positivity)
  have hdT' : d₀ ≤ dT := min_le_left _ _
  have hdR' : d₀ ≤ dR := (min_le_right _ _).trans (by simp)
  have hdβ : d₀ ≤ γ * p := (min_le_right _ _).trans (by simp)
  let A : ℝ → Ω → ℝ≥0∞ := fun ε ω =>
    localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω +
    localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω
  let R : ℝ → Ω → ℝ≥0∞ := fun ε ω => ∫⁻ x, if ∀ k : Fin 2, x ∉ Metric.ball (![3, 7] k) 1 then
    coulombWeight γ ![α, α] ![3, 7] ε x else 0 ∂M ω
  let c : ℝ → ℝ := fun ε =>
    oneInsertionTailCoefficient γ α 3 (residueLocalWeight γ (2 * α + ε) α 7 3) Rbar +
    oneInsertionTailCoefficient γ α 7 (residueLocalWeight γ (2 * α + ε) α 3 7) Rbar
  have hA (ε : ℝ) : AEMeasurable (A ε) P :=
    (localSingularMass_aemeasurable _ hX hγ hγ2 hM (by unfold residueLocalWeight; fun_prop) _).add
    (localSingularMass_aemeasurable _ hX hγ hγ2 hM (by unfold residueLocalWeight; fun_prop) _)
  have hR (ε : ℝ) : AEMeasurable (R ε) P := by
    have hset : MeasurableSet {x : ℂ | ∀ k : Fin 2, x ∉ Metric.ball (![3, 7] k) 1} := by
      measurability
    have hf : Measurable (fun x  => if ∀ k : Fin 2, x ∉ Metric.ball (![3, 7] k) 1 then
        coulombWeight γ ![α, α] ![3, 7] ε x else 0) :=
      Measurable.ite hset (measurable_coulombWeight _ _ _ _) measurable_const
    exact (Measure.measurable_lintegral hf).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM)
  have hlimA : Tendsto (fun ε : ℝ => ε * ∫ ω, (localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω + localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω).toReal ^ (reflectionExponent γ α - ε / γ) ∂P) (𝓝[>] 0) (𝓝 (2 * γ * reflectionExponent γ α * (4 : ℝ) ^ (-(γ * α * reflectionExponent γ α)) * Rbar)) := by
      have htail : ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε < d₀ → ∀ t : ℝ, 1 ≤ t → |(P {ω | ENNReal.ofReal t < localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω + localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω}).toReal - (oneInsertionTailCoefficient γ α 3 (residueLocalWeight γ (2 * α + ε) α 7 3) Rbar * t ^ (-reflectionExponent γ α) + oneInsertionTailCoefficient γ α 7 (residueLocalWeight γ (2 * α + ε) α 3 7) Rbar * t ^ (-reflectionExponent γ α))| ≤ C * t ^ (-(twoInsertionTailCeiling γ α α - θ)) := (by
intro θ hθ
obtain ⟨C, hC, hh⟩ := htail θ hθ
grind)
      let _  := hX.1
      let p := reflectionExponent γ α
      let θ := (twoInsertionTailCeiling γ α α - p) / 2
      have hθ : 0 < θ := div_pos (by linarith) (by norm_num)
      obtain ⟨C, hC, hCb⟩ := htail θ hθ
      have hexp : -(twoInsertionTailCeiling γ α α - θ) = -p - θ := by ring
      have hc1 := residue_chart_tail_coefficient_limit γ α α Rbar 3 7 (by norm_num) (by norm_num) (by norm_num) hγ.ne'
      have hc2 := residue_chart_tail_coefficient_limit γ α α Rbar 7 3 (by norm_num) (by norm_num) (by norm_num) hγ.ne'
      rw [show ‖(3 : ℂ) - 7‖ = 4 by norm_num] at hc1
      rw [show ‖(7 : ℂ) - 3‖ = 4 by norm_num] at hc2
      have hh := residue_extended_uniform_tail_limit (P := P) γ p d₀ hγ (by positivity) hd₀ hθ hC (fun ε ω => localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω +
          localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω) ((4 : ℝ) ^ (-(γ * α * p)) * Rbar + (4 : ℝ) ^ (-(γ * α * p)) * Rbar) (fun ε _ _ =>
          (localSingularMass_aemeasurable _ hX hγ hγ2 hM (by unfold residueLocalWeight; fun_prop) _).add
          (localSingularMass_aemeasurable _ hX hγ hγ2 hM (by unfold residueLocalWeight; fun_prop) _)) (hc1.add hc2) (by
          grind)
      grind
  have hq ε (hε : 0 < ε) (hεd : ε < d₀) : 0 < p - ε / γ ∧ p - ε / γ < p := by
    have hh : ε / γ < p := (div_lt_iff₀ hγ).mpr (by linarith)
    simp_all
  have htail' ε (hε : 0 < ε) (hεd : ε < d₀) t (ht : 1 ≤ t) :
      |(P {ω | ENNReal.ofReal t < A ε ω}).toReal - c ε * t ^ (-p)| ≤ C * t ^ (-p - θ) := by
    grind
  have hAfin ε hε hεd  :=
    residue_ae_finite_of_tail (c ε) p hp hθ (htail' ε hε hεd)
  have hiA ε hε hεd  :=
    residue_real_power_integrable_of_extended_tail (c ε) p (hA ε) hp hθ hC (hq ε hε hεd).1 (hq ε hε hεd).2 (htail' ε hε hεd)
  have hsum := residue_extended_addition_preserves_limit γ p d₀ hγ hp hd₀ R hdβ (by linarith) hK (fun ε _ _ => hA ε) (fun ε _ _ => hR ε) hAfin hiA (fun ε hε hεd => hKb ε hε (hεd.trans_le hdR')) hlimA
  have hatoms  :=
    (gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 3).and
      (gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 7)
  have hdecomp ε : ∀ᵐ ω ∂P,
      coulombMass γ (M ω) ![α, α] ![3, 7] ε = A ε ω + R ε ω := by
    filter_upwards [hatoms] with ω hω
    show coulombMass γ (M ω) ![α, α] ![3, 7] ε = (localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω + localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω) + ∫⁻ x, if ∀ k : Fin 2, x ∉ Metric.ball (![3, 7] k) 1 then coulombWeight γ ![α, α] ![3, 7] ε x else 0 ∂M ω
    have hloc z w : Measurable  fun x  => if x ∈ Metric.ball z 1 then
        ENNReal.ofReal (residueLocalWeight γ (2 * α + ε) α w x) *
          ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α) else 0  := Measurable.ite Metric.isOpen_ball.measurableSet
                                                                ((ENNReal.measurable_ofReal.comp (by unfold residueLocalWeight; fun_prop)).mul
                                                                  (ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp (by fun_prop))))
                                                                measurable_const
    have hS : α + α + ε = 2 * α + ε := by ring
    unfold localSingularMass
    have hsum : Measurable  fun x : ℂ =>
        _ +
         if x ∈ _ then _ *
          ENNReal.rpow _ _ else 0   := (hloc 3 7).add (hloc 7 3)
    rw [coulombMass_eq_lintegral_coulombWeight, ← lintegral_add_left (by fun_prop),
      ← lintegral_add_left hsum]
    apply lintegral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hω.1, measure_eq_zero_iff_ae_notMem.mp hω.2]
      with x hx3 hx7
    have hswap : coulombWeight γ ![α, α] ![3, 7] ε x = coulombWeight γ ![α, α] ![7, 3] ε x := by
      unfold coulombWeight
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hxb3 : x ∈ Metric.ball (3 : ℂ) 1
    · simp only [hxb3,  Set.disjoint_left.mp (Metric.ball_disjoint_ball (by norm_num [dist_eq_norm] : (1 : ℝ) + 1 ≤ dist (3 : ℂ) 7)) hxb3 , ite_true, ite_false, not_true_eq_false, false_and, add_zero]
      have hh := residue_local_coulomb_integrand α γ α ε 3 7 x (by norm_num) (by norm_num) (by norm_num) hxb3 hx3 hx7
      grind
    · by_cases hxb7 : x ∈ Metric.ball (7 : ℂ) 1
      · simp only [hxb3, hxb7, ite_true, ite_false, not_true_eq_false, and_false, zero_add, add_zero]
        have hh := residue_local_coulomb_integrand α γ α ε 7 3 x (by norm_num) (by norm_num) (by norm_num) hxb7 hx7 hx3
        grind
      simp [hxb3, hxb7]
  have hh : Tendsto (fun ε  => ε *
      (∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α, α] ![3, 7] ε) (p - ε / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 (2 * γ * p * (4 : ℝ) ^ (-(γ * α * p)) * Rbar)) := by
    apply hsum.congr'
    filter_upwards [] with ε
    congr 2
    exact lintegral_congr_ae ((hdecomp ε).mono fun ω hω => congrArg (fun v  => ENNReal.rpow v (p - ε / γ)) hω.symm)
  have hunit := residue_unit_limit_from_chart_limit γ α Rbar α hγ hγ2 hX hM 2 (by simpa only [sub_self, zero_add] using hh)
  simpa only [sub_self, zero_add, show (2 : ℝ) * 2 = 4 by norm_num] using hunit

omit hγ hγ2 hX hM hdT

include hz hz8 hzw in
/-- All hypotheses of the local-tail weight class `DOZZ.UniformPositiveC1Family` are verified,
uniformly over epsilon in a compact interval. The derivative bound comes from joint smoothness on
a neighborhood. -/
theorem residue_localWeight_uniform_family (hγ : 0 ≤ γ) (hS : 0 ≤ S) (hα : 0 ≤ α) :
    ∃ supBound derivBound lowerBound : ℝ,
      UniformPositiveC1Family {z}
        (fun _ => {F | ∃ ε ∈ Icc 0 d₀, F = residueLocalWeight γ (S + ε) α w})
        (1 / 2) supBound derivBound lowerBound := by
  let H : ℝ × ℂ → ℝ := fun t => ‖t.2‖ ^ (γ * (S + t.1)) / ‖t.2 - w‖ ^ (γ * α)
  have hgeo x (hx : x ∈ Metric.ball z 1) : x ≠ 0 ∧ x ≠ w := by
    grind [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod (isCompact_closedBall z _)).exists_bound_of_continuousOn
    (((show ContDiffOn ℝ 1 H _ by
      intro t ht
      exact (residue_localDensity_contDiffAt S γ α w (hgeo t.2 ht.2).1 (hgeo t.2 ht.2).2).contDiffWithinAt).continuousOn_fderiv_of_isOpen (isOpen_univ.prod Metric.isOpen_ball) le_rfl).mono (by
      intro t ht
      refine ⟨mem_univ _, ?_⟩
      have hd : dist t.2 z ≤ 1 / 2 := ht.2
      exact lt_of_le_of_lt hd (by norm_num)))
  refine ⟨(10 : ℝ) ^ (γ * (S + d₀)), max D 0, ‖z‖ ^ (γ * S) / ‖z - w‖ ^ (γ * α), by norm_num, by positivity,
    by positivity, by positivity, ?_⟩
  intro z' hz' F hF
  have hzz  := hz'
  subst z'
  obtain ⟨ε, hε, rfl⟩ := hF
  have heq x (hx : x ∈ Metric.ball z 1) :
      residueLocalWeight γ (S + ε) α w =ᶠ[𝓝 x] fun y => H (ε, y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    apply residue_localWeight_eq <;> assumption
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold residueLocalWeight
    fun_prop
  · intro x
    refine ⟨(residue_localWeight_pos ..).le, ?_⟩
    rw [abs_of_pos (residue_localWeight_pos ..)]
    exact ((div_le_self (by positivity) (Real.one_le_rpow (by simp) (by positivity))).trans (Real.rpow_le_rpow (le_min (by positivity) (by norm_num)) (by simp) (mul_nonneg hγ (add_nonneg hS hε.1)))).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε.2) hγ))
  · rw [residue_localWeight_eq _ γ α z w z hz hz8 hzw (by simp)]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_left (by grind : S ≤ S + ε) hγ))
      (by positivity)
  · rw [show Metric.ball z _ = Metric.ball z 1 by norm_num]
    intro x hx
    exact (((residue_localDensity_contDiffAt S γ α w (hgeo x hx).1 (hgeo x hx).2).comp x
              (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq (heq x hx)).contDiffWithinAt
  · intro x hx
    have hxball : x ∈ Metric.ball z 1 :=
      lt_of_le_of_lt  hx  (by norm_num : (1 / 2 : ℝ) < 1)
    rw [(heq x hxball).fderiv_eq, (show HasFDerivAt _
        ((fderiv ℝ H (ε, x)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) x by exact ((residue_localDensity_contDiffAt S γ α w (hgeo x hxball).1 (hgeo x hxball).2).differentiableAt one_ne_zero).hasFDerivAt.comp x (hasFDerivAt_prodMk_right ..)).fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ))).trans ((hD _ ⟨hε, hx⟩).trans (by simp))

/-- Enlarge common upper bounds and decrease the positive center lower bound. -/
theorem residue_uniformFamily_mono_bounds {K : Set ℂ} {F : ℂ → Set (ℂ → ℝ)} {s d l s' d' l' : ℝ} (hF : UniformPositiveC1Family K F r s d l) (hs : s ≤ s') (hd : d ≤ d') (hl : l' ≤ l) (hl' : 0 < l') :
    UniformPositiveC1Family K F r s' d' l' := by
  rcases hF with ⟨hr, hs0, hd0, _, hF⟩
  refine ⟨hr, hs0.trans hs, hd0.trans hd, hl', ?_⟩
  intro z hz f hf
  rcases hF z hz f hf with ⟨hm, hb, hlz, hc, hder⟩
  grind

/-- Two separately constructed positive C1 classes admit the shared bounds required by the
exact two-insertion tail statement. -/
theorem residue_uniformFamilies_common_bounds {K1 K2 : Set ℂ} {F1 F2 : ℂ → Set (ℂ → ℝ)} {s1 d1 l1 s2 d2 l2 : ℝ} (h1 : UniformPositiveC1Family K1 F1 r s1 d1 l1) (h2 : UniformPositiveC1Family K2 F2 r s2 d2 l2) :
    ∃ s d l , UniformPositiveC1Family K1 F1 r s d l ∧
      UniformPositiveC1Family K2 F2 r s d l := ⟨max s1 s2, max d1 d2, min l1 l2, residue_uniformFamily_mono_bounds h1 (by simp) (by simp) (by simp) (lt_min h1.2.2.2.1 h2.2.2.2.1), residue_uniformFamily_mono_bounds h2 (by simp) (by simp) (by simp) (lt_min h1.2.2.2.1 h2.2.2.2.1)⟩

include hγ hγ2 hX hM

theorem unitVolumeStructureConstant_threeToTwo_residue_bridge (hα : 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
      IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧
      Tendsto (fun ε  => ε * unitVolumeStructureConstant P M γ
          (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
        (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 *
          reflectionBarR P γ α3 (B α3) Z)) := by
  have hone := (oneInsertion_tail_uniform P X M γ hγ hγ2 hX hM)
  apply (show ∀ (hone : ∀ (Kz : Set ℂ) (_hKz : IsCompact Kz) (_hz : ∀ z ∈ Kz, 2 ≤ ‖z‖) (Kα : Set ℝ) (_hKα : IsCompact Kα) (_hα : ∀ α ∈ Kα, γ / 2 < α ∧ α < Q γ) (Family : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ) (_hFamily : UniformPositiveC1Family Kz Family radius supBound derivBound lowerBound), ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ, IsSourceLateralProjection P X γ M Z ∧ (∀ α ∈ Kα, IsReflectionData P γ α (B α) Z) ∧ ∀ η : ℝ, 0 < η → (∀ α ∈ Kα, η < oneInsertionErrorCeiling γ α) → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ F ∈ Family z, ∀ x : ℝ, 1 ≤ x → |(P {ω | ENNReal.ofReal x < localSingularMass M F z γ α ω}).toReal - oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z) * Real.rpow x (-reflectionExponent γ α)| ≤ C * Real.rpow x (-reflectionExponent γ α - η) ) (htwo : ∀ (K2 K3 : Set ℂ) (_hK2 : IsCompact K2) (_hK3 : IsCompact K3) (_hpos2 : ∀ z ∈ K2, 2 ≤ ‖z‖) (_hpos3 : ∀ z ∈ K3, 2 ≤ ‖z‖) (_hsep : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖) (A2 A3 : Set ℝ) (_hA2 : IsCompact A2) (_hA3 : IsCompact A3) (_hα2 : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ) (_hα3 : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ) (F2s F3s : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ) (_hF2 : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound) (_hF3 : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound), ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ, IsSourceLateralProjection P X γ M Z ∧ (∀ α, (α ∈ A2 ∨ α ∈ A3) → IsReflectionData P γ α (B α) Z) ∧ ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3, ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ x : ℝ, 1 ≤ x → |(P {ω | ENNReal.ofReal x < localSingularMass M F2 z2 γ α2 ω + localSingularMass M F3 z3 γ α3 ω}).toReal - (oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z) * Real.rpow x (-reflectionExponent γ α2) + oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z) * Real.rpow x (-reflectionExponent γ α3))| ≤ C * Real.rpow x (-(twoInsertionTailCeiling γ α2 α3 - θ)) ), ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ, IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧ Tendsto (fun ε  => ε * unitVolumeStructureConstant P M γ (α3 - α2 + ε) α2 α3) (𝓝[>] 0) (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 * reflectionBarR P γ α3 (B α3) Z)) by
      intro hone htwo
      have hα3pos  := lt_trans (by positivity) hα.2.2.1
      have hcharge : ∀ α ∈ ({α3} : Set ℝ), γ / 2 < α ∧ α < Q γ := by
        grind
      have hpos3 : ∀ z ∈ ({3} : Set ℂ), 2 ≤ ‖z‖ := by
        norm_num
      by_cases heq : α2 = α3
      · subst α2
        obtain ⟨s3, d3, l3, hF3⟩ := residue_localWeight_uniform_family (2 * α3) γ α3 1 3 7 (by norm_num) (by norm_num) (by norm_num) hγ.le (by positivity) hα3pos.le
        obtain ⟨s7, d7, l7, hF7⟩ := residue_localWeight_uniform_family (2 * α3) γ α3 1 7 3 (by norm_num) (by norm_num) (by norm_num) hγ.le (by positivity) hα3pos.le
        obtain ⟨s, d, l, hF3', hF7'⟩ := residue_uniformFamilies_common_bounds hF3 hF7
        obtain ⟨B, Z, hZ, hB, htail⟩ := htwo _ _ isCompact_singleton isCompact_singleton
          hpos3 (by norm_num) (by norm_num) _ _ isCompact_singleton isCompact_singleton hcharge hcharge
          (fun _ => {F | ∃ ε ∈ Icc 0 1, F = residueLocalWeight γ (2 * α3 + ε) α3 7}) (fun _ => {F | ∃ ε ∈ Icc 0 1, F = residueLocalWeight γ (2 * α3 + ε) α3 3} : ℂ → Set (ℂ → ℝ)) _ s d l hF3' hF7'
        refine ⟨B, Z, hZ, hB α3 (Or.inl rfl), ?_⟩
        simpa only [bridgeMultiplicity, ite_true, sub_self, zero_add] using  residue_unit_equal_of_twoInsertion_estimate γ α3 _ hγ hγ2 hX hM zero_lt_one hα.2.2.1 hα.2.2.2 (by
                                                                    intro θ hθ
                                                                    obtain ⟨C, hC, hCb⟩ := htail θ hθ
                                                                    refine ⟨C, hC, ?_⟩
                                                                    intro ε hε hε1 t ht
                                                                    exact hCb 3 rfl 7 rfl α3 rfl α3 rfl _ ⟨ε, ⟨hε.le, hε1.le⟩, rfl⟩
                                                                      _ ⟨ε, ⟨hε.le, hε1.le⟩, rfl⟩ t ht) 
      · obtain ⟨s, d, l, hF⟩ := residue_localWeight_uniform_family (2 * α3) γ α2 1 3 7 (by norm_num) (by norm_num) (by norm_num) hγ.le (by positivity) hα.1.le
        obtain ⟨B, Z, hZ, hB, htail⟩ := hone _ isCompact_singleton hpos3 _
          isCompact_singleton hcharge _ _ s d l hF
        let η := oneInsertionErrorCeiling γ α3 / 2
        have he  := residue_oneInsertionErrorCeiling_pos hγ hα.2.2.1 hα.2.2.2
        obtain ⟨C, hC, hCb⟩ := htail η (by positivity) (by
            intro α hαs
            rw [hαs]
            dsimp only [η]
            linarith only [he])
        refine ⟨B, Z, hZ, hB α3 rfl, ?_⟩
        simpa only [bridgeMultiplicity, ite_eq_right heq] using  residue_unit_unequal_of_oneInsertion_estimate γ α2 _ α3 hγ hγ2 (by positivity) hX hC hM zero_lt_one hα.1 (lt_of_le_of_ne hα.2.1 heq) hα.2.2.1 hα.2.2.2 fun ε hε hε1 t => hCb 3 rfl α3 rfl _ ⟨ε, ⟨hε.le, hε1.le⟩, rfl⟩ t)
  · exact hone
  · intro K2 K3 hK2 hK3 hpos2 hpos3 hsep A2 A3 hA2 hA3 hα2 hα3
      F2s F3s radius supBound derivBound lowerBound hF2 hF3
    apply sumtail_twoInsertion_tail_sum_uniform_of_oneInsertion_tail <;> assumption

end DOZZ.Proofs
