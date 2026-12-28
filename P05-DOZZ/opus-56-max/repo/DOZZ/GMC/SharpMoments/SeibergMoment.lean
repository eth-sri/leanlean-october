module

public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.SharpMoments.SeibergPieces
import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) {f : Ω → ℝ≥0∞} (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hf : AEMeasurable f P)
  {N : ℕ} (hM : IsGMCOf P X γ M) (z : Fin N → ℂ) (hz : Function.Injective z) (α : Fin N → ℝ)
  {t : ℝ} (αinf : ℝ) (ht : 0 < t)

include hX hγ hγ2 hM

/-- Integrals against an `IsGMCOf` version of a fixed measurable function are a.e. measurable. -/
theorem gmc_lintegral_aemeasurable {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun ω => ∫⁻ x, f x ∂M ω) P := by
  simpa using gmc_setLIntegral_aemeasurable hX hγ hγ2 hM hf MeasurableSet.univ

/-- Coulomb masses of an `IsGMCOf` version are a.e. measurable. -/
theorem gmc_coulombMass_aemeasurable :
    AEMeasurable (fun ω => coulombMass γ (M ω) α z αinf) P := gmc_lintegral_aemeasurable hX hγ hγ2 hM (measurable_coulombWeight α γ z αinf)

omit hX hγ hγ2 hM in
include hf ht in
/-- A constant multiple of a positive power of an a.e. measurable function with finite
expectation has finite expectation. -/
theorem lintegral_const_mul_rpow_lt_top {c : ℝ≥0∞} (hc : c ≠ ⊤) (hfin : ∫⁻ ω, f ω ^ t ∂P < ⊤) :
    ∫⁻ ω, (c * f ω) ^ t ∂P < ⊤ := by
  rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg c _ ht.le,
    lintegral_const_mul'' _ (hf.pow_const t)]
  grind [ENNReal.mul_lt_top, ENNReal.rpow_lt_top_of_nonneg]

include ht hz in
/-- Below the bulk threshold and every insertion threshold, the Coulomb mass has a finite moment
of every positive order. -/
theorem coulombMass_moment_lt_top_of_pos (htb : t < 4 / γ ^ 2) (hti : ∀ k, t < 2 / γ * (Q γ - α k)) (htinf : t < 2 / γ * (Q γ - αinf)) :
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ∂P < ⊤ := by
  obtain ⟨δ, hδ, hδ8, hsep⟩ :=  show ∃ δ , 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖ by
      have h j k : ∀ᶠ δ in 𝓝[>] (0 : ℝ), j ≠ k → 2 * δ ≤ ‖z j - z k‖ := by
        by_cases hjk : j = k
        · simp_all
        · filter_upwards [Ioo_mem_nhdsGT (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hjk))))] with δ hδ _
          grind
      obtain ⟨δ, hδ1, hδ2⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖ by simp_all).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).exists
      grind 
  set Rr : ℝ := 1 + 2 * ∑ j, ‖z j‖ with hRr
  obtain ⟨hRr1, hzRr⟩ := coulomb_exterior_radius_bounds z
  set cR : ℝ≥0∞ := ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^
    (∑ j, |γ * α j| + |γ * αinf|)) with hcR
  set cB : ℝ≥0∞ := ENNReal.ofReal (((1 + Rr + ∑ j, ‖z j‖) / δ) ^
    (∑ j, |γ * α j| + |γ * αinf|)) with hcB
  set cE : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^  ∑ j, |γ * α j| ) with hcE
  set W : Fin N → Ω → ℝ≥0∞ := fun k ω => weightedGmcBallMass γ (M ω) (α k) (z k) δ with hW
  set MB : Ω → ℝ≥0∞ := fun ω => M ω (Metric.closedBall 0 Rr) with hMB
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in {x  | Rr < ‖x‖},
    ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂M ω with hV
  set L : ℝ≥0∞ := ENNReal.LpAddConst (ENNReal.ofReal t)⁻¹ with hL
  have hLtop : L ≠ ⊤ := (ENNReal.LpAddConst_lt_top _).ne
  set n : ℝ≥0∞ := ((Finset.univ : Finset (Fin N)).card : ℝ≥0∞) with hn
  -- measurability of the pieces
  have hWm k : AEMeasurable (W k) P := gmc_weighted_mass_aemeasurable hX hγ hγ2 hM _ _ δ
  have hMBm : AEMeasurable MB P :=
    gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      Metric.isClosed_closedBall.measurableSet
  have hVm : AEMeasurable V P :=
    gmc_setLIntegral_aemeasurable hX hγ hγ2 hM ((ENNReal.continuous_rpow_const (y := γ * αinf)).measurable.comp
                                                            (ENNReal.measurable_ofReal.comp measurable_norm)) (measurableSet_lt measurable_const measurable_norm)
  -- finiteness of the piece moments
  have hWfin k : ∫⁻ ω, (cR * _) ^ t ∂P < ⊤ := lintegral_const_mul_rpow_lt_top (hWm k) ht ENNReal.ofReal_ne_top (weightedGmcBallMoment_lt_top_of_sharp_range hX hγ hγ2 hM _ _ δ hδ ht (lt_min htb (hti k)))
  have hMBfin : ∫⁻ ω, (cB * _) ^ t ∂P < ⊤ :=
    lintegral_const_mul_rpow_lt_top hMBm ht ENNReal.ofReal_ne_top (gmc_bounded_moment_lt_top hX hγ hγ2 hM t htb Metric.isBounded_closedBall ht.le)
  have hpt : ∀ᵐ ω ∂P, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ≤
      L * (L * (n ^ t * ∑ k, (cR * W k ω) ^ t + (cB * MB ω) ^ t) +
        (cE * V ω) ^ t) := by
    filter_upwards [ ae_all_iff.mpr fun k => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z k) ] with ω hω
    have hdec := coulombMass_le_pieces _ α γ z αinf hRr1 hzRr hδ (by linarith) hsep hω
    calc _ ≤ L * (L * ((∑ k, cR * W k ω) ^ t + (cB * MB ω) ^ t) + (cE * V ω) ^ t) := (ENNReal.rpow_le_rpow hdec ht.le).trans ((ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ ht.le).trans (by
gcongr
exact ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ ht.le))
      _ ≤ _ := by
          gcongr
          exact ennreal_finset_sum_rpow_le_card_rpow_sum_of_pos ht
  -- integrate the bound
  have hsumm : ∀ k ∈ Finset.univ, AEMeasurable (fun ω => (cR * _) ^ t) P := fun k _ =>
    (aemeasurable_const.mul (hWm k)).pow_const t
  have hS  :=
    Finset.aemeasurable_fun_sum _ hsumm
  have hA : AEMeasurable (fun ω => n ^ t * _) P :=
    aemeasurable_const.mul hS
  have hAfin : ∫⁻ ω, n ^ t * ∑ k, (cR * W k ω) ^ t ∂P < ⊤ := by
    rw [lintegral_const_mul'' _ hS]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ht.le (ENNReal.natCast_ne_top _))
      (by
        rw [lintegral_finsetSum' _ hsumm]
        simp_all)
  have hAB : AEMeasurable (fun ω => _ +
      (cB * MB ω) ^ t) P := hA.add (by fun_prop)
  have hLAB : AEMeasurable (fun ω => L * _) P := aemeasurable_const.mul hAB
  have hall : ∫⁻ ω, L * (L * (n ^ t * ∑ k, (cR * W k ω) ^ t +
      (cB * MB ω) ^ t) + (cE * V ω) ^ t) ∂P < ⊤ := by
    have hLABV : AEMeasurable (fun ω => _ + (cE * V ω) ^ t) P :=
      hLAB.add (by fun_prop)
    rw [lintegral_const_mul'' _ hLABV, lintegral_add_left' hLAB]
    exact ENNReal.mul_lt_top hLtop.lt_top (ENNReal.add_lt_top.mpr ⟨by
        rw [lintegral_const_mul'' _ hAB]
        exact ENNReal.mul_lt_top hLtop.lt_top (by
            rw [lintegral_add_left' hA]
            apply ENNReal.add_lt_top.mpr <;> grind), lintegral_const_mul_rpow_lt_top hVm ht ENNReal.ofReal_ne_top (lt_of_le_of_lt (gmc_exterior_moment_le_weighted hX hγ hγ2 hM αinf (by linarith) ht.le)
                                                                                 (weightedGmcBallMoment_lt_top_of_sharp_range hX hγ hγ2 hM αinf 0 _ (by positivity) ht (lt_min htb htinf)))⟩)
  exact lt_of_le_of_lt (lintegral_mono_ae hpt) hall

omit hX hγ hγ2 hM in
include hf in
/-- A lower integral of an a.e. positive a.e. measurable function against a probability measure
is positive. -/
theorem lintegral_pos_of_ae_pos [IsProbabilityMeasure P] (h : ∀ᵐ ω ∂P, 0 < f ω) :
    0 < ∫⁻ ω, f ω ∂P := by
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨ω, hω1, hω2⟩ := (h.and ((lintegral_eq_zero_iff' hf).mp h0)).exists
  exact (ne_of_gt hω1) hω2

include hz

/-- The global extended moment on `U_N`. -/
theorem equatorGFF_extendedSeiberg_moment (hαQ : ∀ k, α k < Q γ) (hαinf : αinf < Q γ) (hbulk : (2 * Q γ - (∑ k, α k + αinf)) / γ < 4 / γ ^ 2) (hins : ∀ k, (2 * Q γ - (∑ k, α k + αinf)) / γ < 2 / γ * (Q γ - α k)) (hinsinf : (2 * Q γ - (∑ k, α k + αinf)) / γ < 2 / γ * (Q γ - αinf)) :
    0 < ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf)
        ((2 * Q γ - (∑ k, α k + αinf)) / γ) ∂P ∧
      ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf)
        ((2 * Q γ - (∑ k, α k + αinf)) / γ) ∂P < ⊤ := by
  let _  := hX.1
  set s : ℝ := (2 * Q γ - (∑ k, α k + αinf)) / γ with hs
  set Z : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) α z αinf with hZ
  have hZm : AEMeasurable Z P := gmc_coulombMass_aemeasurable hX hγ hγ2 hM z α αinf
  -- the lower bound by a fixed exterior disk
  set c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-∑ j, |γ * α j|)) *
    ENNReal.ofReal ((1 + 2 * ∑ j, ‖z j‖ + 2) ^ (-|γ * αinf|)) with hc
  set B : Set ℂ := Metric.ball ( (1 + 2 * ∑ j, ‖z j‖ + 1 : ℝ)  : ℂ) (1 / 8) with hB
  have hc0 : c ≠ 0 := by
    positivity
  have hctop : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨hRr1, hzRr⟩ := coulomb_exterior_radius_bounds z
  have hlow ω : c * M ω B ≤ Z ω := coulombMass_ge_exterior_ball _ α γ z αinf hRr1 hzRr
  have hBm  :=
    gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM B Metric.isOpen_ball.measurableSet
  -- almost surely the Coulomb mass is positive and finite
  have e1 : ∀ᶠ t in 𝓝[>] _, t ∈ Set.Ioo 0 (4 / γ ^ 2) := Ioo_mem_nhdsGT (by positivity)
  have e2 : ∀ᶠ t in 𝓝[>] _, t ∈ Set.Ioo 0 (2 / γ * (_ - αinf)) := Ioo_mem_nhdsGT (mul_pos (by positivity) (sub_pos.mpr hαinf))
  obtain ⟨t, ht⟩ := (e1.and (e2.and (eventually_all.mpr fun k => Ioo_mem_nhdsGT ((fun k => mul_pos (by positivity) (sub_pos.mpr (hαQ k)) : ∀ k, 0 < 2 / γ * (Q γ - α k)) k)))).exists
  have hZfin : ∀ᵐ ω ∂P, Z ω < ⊤ := by
    filter_upwards [ae_lt_top' (hZm.pow_const t) (coulombMass_moment_lt_top_of_pos hX hγ hγ2 hM z hz α αinf ht.1.1 ht.1.2 (fun k => (ht.2.2 k).2) ht.2.1.2).ne] with ω hω
    by_contra hcon
    simp_all
  refine ⟨lintegral_pos_of_ae_pos (hZm.pow_const s) ?_, ?_⟩
  · filter_upwards [hZfin,  by
        filter_upwards [ gmc_ball_mass_pos_ae hX hγ hγ2 hM (1 + 2 * ∑ j, ‖z j‖ + 1 : ℝ) (1 / 8) (by norm_num) ] with ω hω
        exact lt_of_lt_of_le (by positivity) (hlow ω) ] with ω h1 h2
    exact ENNReal.rpow_pos h2 h1.ne
  rcases lt_trichotomy s 0 with hneg | hzero | hpos
  · -- negative Seiberg exponent: the inverse moments of a fixed disk
    exact ((lintegral_mono fun ω => ennreal_rpow_antitone_of_nonpos (hlow ω) hneg.le).trans_eq (by
rw [lintegral_congr fun ω => ennreal_mul_rpow_of_ne_zero_ne_top hc0 hctop s,
lintegral_const_mul'' _ (hBm.pow_const s)]
rfl)).trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero hc0 hctop).lt_top
     (gmc_ball_moment_lt_top_any_center hX hγ hγ2 hM s _ (1 / 8) (by norm_num) le_rfl (by linarith)))
  · -- zero Seiberg exponent
    simp [hzero]
  · -- positive Seiberg exponent
    apply coulombMass_moment_lt_top_of_pos <;> assumption

end DOZZ.Proofs
