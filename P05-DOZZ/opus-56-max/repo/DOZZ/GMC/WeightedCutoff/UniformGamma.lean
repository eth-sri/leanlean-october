module

public import DOZZ.GMC.Annulus.CutoffScale
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.WeightedCutoff.SmallBound
public import DOZZ.GMC.WeightedCutoff.ReferenceUniform
public import DOZZ.GMC.WeightedCutoff.RadiusDecomposition
import DOZZ.GMC.Moments.CutoffBallScale
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
import Mathlib.MeasureTheory.Measure.GiryMonad
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.WeightedCutoff.OrderCap
public import DOZZ.GMC.WeightedCutoff.SmallScaleUniform
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {Γ : Set ℝ} {Xc : Ω → ℂ → ℝ → ℝ} (hΓ : IsCompact Γ) (hXc : IsCircleAverage P X Xc)
  (hΓ2 : Γ ⊆ Set.Ioo (0 : ℝ) 2) {T : Set (ℝ × ℝ)} (hT : IsCompact T) {K : Set ℂ}
  (hK : IsCompact K) {r₀ : ℝ} (hr₀ : 0 < r₀)

include hX hXc in
theorem regularizedGMC_moment_upper_of_variance_bound (γ r : ℝ) {p : ℝ} (V : ℝ) (hp : 1 ≤ p) {O : Set ℂ} (hO : MeasurableSet O) (hvar : ∀ x ∈ O, gaussianVariance P (fun ω => Xc ω x r) ≤ V) :
    gmcMassMoment P (regularizedGMC P Xc γ r) O p ≤
       gmcReferenceMeasure O  ^ p * ENNReal.ofReal
        (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * V)) := by
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  have hW := measurable_gmcCircleWickDensity hXc γ r
  have hWp : Measurable  fun q : _ => _ ^ p  :=
    ENNReal.continuous_rpow_const.measurable.comp hW
  have hf ω : AEMeasurable (gmcCircleWickDensity P Xc γ r ω)
      (gmcReferenceMeasure.restrict O) :=
    (hW.comp (measurable_const.prodMk measurable_id)).aemeasurable
  calc
    _ ≤ ∫⁻ ω,  gmcReferenceMeasure O  ^ (p - 1) *
        ∫⁻ x in O,  gmcCircleWickDensity P Xc γ r ω x  ^ p ∂gmcReferenceMeasure ∂P := by
      apply lintegral_mono
      intro ω
      change _ ^ p ≤ _ *
        ∫⁻ x in O, _ ∂gmcReferenceMeasure
      rw [regularizedGMC_mass_eq_wick_lintegral hXc γ r hO ω]
      have h := ennreal_lintegral_rpow_le_mass_rpow_mul_lintegral_rpow p hp (hf ω)
      simp_all
    _ =  gmcReferenceMeasure O  ^ (p - 1) *
        ∫⁻ x in O, ∫⁻ ω,  gmcCircleWickDensity P Xc γ r ω x  ^ p ∂P ∂gmcReferenceMeasure := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
        (by simp)), lintegral_lintegral_swap hWp.aemeasurable]
    _ ≤  gmcReferenceMeasure O  ^ (p - 1) * (gmcReferenceMeasure O *
        ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * V))) := by
      apply mul_le_mul' le_rfl
      calc
        _ ≤ ∫⁻ _x in O, ENNReal.ofReal (Real.exp
            (γ ^ 2 * (p ^ 2 - p) / 2 * V)) ∂gmcReferenceMeasure := by
          apply setLIntegral_mono' hO
          intro x hx
          rw [gmcCircleWickDensity_moment hX hXc ..]
          bound
        _ = _ := by simp [mul_comm]
    _ = _ := by
      rw [← mul_assoc, show  gmcReferenceMeasure O  ^ (p - 1) * gmcReferenceMeasure O =
           gmcReferenceMeasure O  ^ p by
          calc
            _ =  gmcReferenceMeasure O  ^ ( p - 1  + 1) := Eq.trans (by simp) (ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)).symm
            _ = _ := by simp]

theorem lintegral_lower_rpow_const_mul_le [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (c : ℝ≥0∞) {D : ℝ≥0∞} {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hD :  ∫⁻ ω, f ω ^ q ∂P  ≤ D) :
     ∫⁻ ω, (c * f ω) ^ p ∂P  ≤ 1 + c ^ q * D := by
  have hq : 0 ≤ q := hp.trans hpq
  have hmeas : AEMeasurable (fun ω => _ ^ q) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf
  exact ((lintegral_rpow_le_measure_add_larger_order (hf.const_mul c) hp hpq).trans_eq (by simp [ENNReal.mul_rpow_of_nonneg _ _ hq, lintegral_const_mul'' _ hmeas])).trans (add_le_add le_rfl (mul_le_mul_right hD _))

include hX hXc hΓ hΓ2 hT hK hr₀

theorem cutoffWeightedGmcBallMoment_compact_gamma_large_uniform (hTadm : ∀ γ ∈ Γ, ∀ t ∈ T, 0 < t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1))) :
    ∃ E , E < ⊤ ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ z ∈ K, ∀ R δ ,
      1 / 8 ≤ R → R ≤ r₀ → 0 < δ → δ ≤ R →
       ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P  ≤ E := by
  let _ := hX.1
  classical
  rcases Set.eq_empty_or_nonempty Γ with hΓe | hΓn
  · refine ⟨0, by simp, ?_⟩
    grind
  rcases Set.eq_empty_or_nonempty T with hTe | hTn
  · refine ⟨0, by simp, ?_⟩
    grind
  obtain ⟨q, hq, hqcrit, hqorders⟩ := exists_weighted_cutoff_order_cap (Γ := Γ) (T := T) hΓ hΓn hΓ2 hT hTn fun γ hγ t ht => lt_of_lt_of_le (hTadm γ hγ t ht).2 (by simp)
  obtain ⟨B₀, hB₀, hnorm⟩ := hK.isBounded.exists_pos_norm_le
  let B  := B₀ + r₀ + 1
  have hB : 0 < B := by positivity
  obtain ⟨Dfine, hDfine, hfine⟩ := (show ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ γ ∈ Γ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 → (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball 0 B)) ^ q ∂P) ≤ D by
      classical
      let K : Set ℂ := Metric.closedBall 0 B
      let U := {w : ℂ // w ∈ K}
      obtain ⟨S, hcover⟩ := (isCompact_closedBall _ B).elim_finite_subcover
        (fun w : U => Metric.ball (w : ℂ) (1 / 8 : ℝ)) (fun _ => Metric.isOpen_ball)
        (by intro x hx; exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by simp⟩)
      obtain ⟨A, hA, hroot⟩ := regularizedGMC_openBall_root_bound_compact_gamma_small_chart (P := P) (X := X) (Xc := Xc) (Γ := Γ) (q := q) hX hXc hΓ (fun γ hγ => (hΓ2 hγ).1) hq hqcrit
      obtain ⟨M, hM, hmove⟩ := cutoffWeightedGmcBallMoment_translate_compact (P := P) (X := X) (Xc := Xc) (Γ := Γ) (T := {(0, q)}) (K := K) hX hXc hΓ isCompact_singleton (isCompact_closedBall _ B)
      let H  := ENNReal.ofReal M * A ^ q
      let D  := S.card ^ q * S.card * H
      refine ⟨D, ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg
    (by linarith) (ENNReal.natCast_ne_top _))) (by simp)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                                          (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) hA.ne))), ?_⟩
      intro γ hγ δ hδ hδsmall
      let μ := regularizedGMC P Xc γ (Real.log (1 / δ))
      let f : U → Ω → ℝ≥0∞ := fun w ω => μ ω (Metric.ball (w : ℂ) (1 / 8))
      have heq z ω : cutoffWeightedGmcBallMass P Xc γ 0 z (1 / 8) δ ω =
          μ ω (Metric.ball z (1 / 8)) := by simp [cutoffWeightedGmcBallMass, μ]
      have hlocal w : (∫⁻ ω, (f w ω) ^ q ∂P) ≤ H := by
        have h := hmove γ hγ (0, q) (by simp) _ w.property _ δ
          (by norm_num) (by norm_num) hδ hδsmall
        simp only [heq] at h
        exact h.trans (mul_le_mul_right ((ENNReal.rpow_inv_le_iff (by linarith)).mp (by simpa [μ] using (hroot γ hγ q hq.le le_rfl 0 (1 / 8) δ (by norm_num)
                                                                                                         (by norm_num) hδ hδsmall (by norm_num)).1)) _)
      have hmass ω : μ ω (Metric.ball 0 B) ≤ ∑ w ∈ S, f w ω := (measure_mono (Metric.ball_subset_closedBall.trans hcover)).trans (measure_biUnion_finset_le _ _)
      have hmeas w : AEMeasurable (fun ω => (f w ω) ^ q) P :=
        ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
          (regularizedGMC_mass_aemeasurable (P := P) (X := X) (Xc := Xc) γ _ hX hXc Metric.isOpen_ball.measurableSet)
      calc
        _ ≤ ∫⁻ ω, S.card ^ q * ∑ w ∈ S, (f w ω) ^ q ∂P := by
          apply lintegral_mono
          intro ω
          exact (ENNReal.rpow_le_rpow (hmass ω) (by linarith)).trans
            (ennreal_finset_sum_rpow_le_card_rpow_sum q S (by
              have hzero : (0 : ℂ) ∈ K := by simp [K]; positivity
              have hc := hcover hzero
              simp only [Set.mem_iUnion] at hc
              obtain ⟨w, hw, _⟩ := hc
              exact ⟨w, hw⟩) _ (by linarith))
        _ = S.card ^ q * ∑ w ∈ S, ∫⁻ ω, (f w ω) ^ q ∂P := by
          rw [lintegral_const_mul'' _ (by fun_prop),
            lintegral_finsetSum' S  fun w hw => hmeas w]
        _ ≤ S.card ^ q * ∑ _w ∈ S, H := by
          bound
        _ = D := by simp [D]; ac_rfl)
  obtain ⟨Dcoarse, hDcoarse, hcoarse⟩ := (show ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ γ : ℝ, 0 < γ → γ < 2 → ∀ δ : ℝ, 1 / 8 ≤ δ → δ ≤ r₀ → (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball 0 B)) ^ q ∂P) ≤ D by
      let V  := Real.log 8 + 2 * Real.log (1 + B + r₀)
      have hV : 0 ≤ V := by
        bound
      refine ⟨gmcReferenceMeasure (Metric.ball (0 : ℂ) B) ^ q *
       ENNReal.ofReal (Real.exp (4 * (q ^ 2 - q) / 2 * V)), ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _)))))
    ENNReal.ofReal_lt_top, ?_⟩
      intro γ hγ hγ2 δ hδa hδr
      let r  := Real.log (1 / δ)
      have hcut : Real.exp (-r) = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
      have hexp : γ ^ 2 * (q ^ 2 - q) / 2 * V ≤ 4 * (q ^ 2 - q) / 2 * V := by
        have hγsq : γ ^ 2 ≤ 4 := by nlinarith
        bound
      apply (regularizedGMC_moment_upper_of_variance_bound (P := P) (X := X) (Xc := Xc) (p := q) hX hXc γ r V hq.le Metric.isOpen_ball.measurableSet (by
       intro x hx
       have hrT : r ≤ (Real.log 8) := (by
         apply Real.log_le_log (by positivity)
         apply (div_le_iff₀ (by linarith)).mpr
         linarith)
       have hx : ‖x‖ ≤ B := (le_of_lt (by simpa using hx))
       let _ := circleMeasure_isProbability x r
       have hpin := integrable_log_normPlus_circleMeasure x r
       have hpoint : ∀ᵐ z ∂circleMeasure x r, Real.log (normPlus z) ≤ Real.log (1 + B + r₀) := by
         filter_upwards [ae_norm_sub_center_circleMeasure x r] with z hz
         have hn : ‖z‖ ≤ r₀ + B := by
           calc
             ‖z‖ ≤ ‖z - x‖ + ‖x‖ := Eq.trans_le (by congr 1; abel) (norm_add_le _ _)
             _ ≤ r₀ + B := by grind
         grind [normPlus, Real.log_le_log]
       have hpinUpper : (∫ z, Real.log (normPlus z) ∂circleMeasure x r) ≤ Real.log (1 + B + r₀) := by
         have h := integral_mono_ae hpin (by fun_prop) hpoint
         simpa using h
       rw [gaussianVariance, isCircleAverage_covariance (P := P) (X := X) (Xc := Xc) hX x hXc r x r]
       change circleSelfEnergy x r ≤ _
       rw [circleSelfEnergy_eq]
       linarith)).trans
      apply mul_le_mul_right
      gcongr)
  obtain ⟨W, hW, hweight⟩ := (show ∃ W : ℝ, 0 < W ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ s ∈ Set.Icc ((1 / 8 : ℝ) : ℝ) (2 * r₀), s ^ (-γ * t.1) ≤ W by
      let S  := Γ ×ˢ  T ×ˢ Set.Icc ((1 / 8 : ℝ) : ℝ) (2 * r₀) 
      have hS : IsCompact S := hΓ.prod (hT.prod isCompact_Icc)
      let f : ℝ ×  (ℝ × ℝ) × ℝ  → ℝ := fun u => u.2.2 ^ (-u.1 * u.2.1.1)
      have hf : ContinuousOn f S := by
        apply ContinuousOn.rpow
        · fun_prop
        · fun_prop
        grind
      obtain ⟨W, hW, hnorm⟩ := (hS.image_of_continuousOn hf).isBounded.exists_pos_norm_le
      refine ⟨W, hW, ?_⟩
      intro γ hγ t ht s hs
      have h := hnorm _ ⟨(γ, t, s), ⟨hγ, ht, hs⟩, rfl⟩
      exact (le_abs_self _).trans (by assumption))
  obtain ⟨Cs, hCs, hsmall⟩ := cutoffWeightedGmcBallMoment_compact_gamma_small_bound (P := P) (X := X) (Xc := Xc) (Γ := Γ) (T := T) (K := K) hX hXc hΓ hΓ2 hT hTadm hK
  obtain ⟨L, U, hL, hU, hupper, hlower⟩ := exists_compact_cutoff_scale_bounds (Γ := Γ) (T := T) hΓ (fun γ hγ => (hΓ2 hγ).1) hT (1 / 8 : ℝ) r₀ (by norm_num)
  let c  := ENNReal.ofReal W
  have hcq : c ^ q < ⊤ := lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  have htwo : (2 : ℝ≥0∞) ^ q < ⊤ := lt_top_iff_ne_top.mpr
    (by simp)
  refine ⟨ (2 : ℝ≥0∞) ^ q * ( ENNReal.ofReal (Cs * U)  + (1 + c ^ q * Dfine))  + (1 + c ^ q * Dcoarse), ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top htwo
                        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.add_lt_top.mpr
                                                      ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hcq hDfine⟩⟩), ENNReal.add_lt_top.mpr
                                ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hcq hDcoarse⟩⟩, ?_⟩
  intro γ hγ t ht z hz R δ hRa hR₀ hδ hδR
  have hp0 := (hTadm γ hγ t ht).1
  have hpq := hqorders t ht
  have hzB : ‖z‖ + R ≤ B := by
    grind
  let f : Ω → ℝ≥0∞ := fun ω => regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball 0 B)
  have hf : AEMeasurable f P := regularizedGMC_mass_aemeasurable (P := P) (X := X) (Xc := Xc) (A := Metric.ball 0 B) γ (Real.log (1 / δ)) hX hXc Metric.isOpen_ball.measurableSet
  by_cases hδfine : δ ≤ 1 / 8
  · have ha : AEMeasurable (fun ω => (cutoffWeightedGmcBallMass P Xc γ t.1 z (1 / 8) δ) ω ^ t.2) P :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (show AEMeasurable (fun ω => cutoffWeightedGmcBallMass P Xc γ t.1 z ((1 / 8) : ℝ) δ ω) P by
        let f : ℂ → ℝ≥0∞ := fun x => (Metric.ball z ((1 / 8) : ℝ)).indicator
          (fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * t.1))) x
        have hf : Measurable f := by
          dsimp [f]
          apply Measurable.indicator
          · fun_prop
          measurability
        have hμ  :=
          regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ (Real.log (1 / δ)) hX hXc
        have hmeas : Measurable
            (fun ω => ∫⁻ x, _ ∂_) :=
          (Measure.measurable_lintegral hf).comp hμ
        apply hmeas.aemeasurable.congr
        filter_upwards [] with ω
        rw [cutoffWeightedGmcBallMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet])
    exact (LE.le.trans (by
             apply lintegral_mono
             intro ω
             exact (ENNReal.rpow_le_rpow (show cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ≤ cutoffWeightedGmcBallMass P Xc γ t.1 z ((1 / 8) : ℝ) δ ω + ENNReal.ofReal W * regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball 0 B) by
                 let μ := regularizedGMC P Xc γ (Real.log (1 / δ)) ω
                 let w : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * t.1))
                 have hball : Metric.ball z R ⊆ Metric.ball (0 : ℂ) B := by
                   intro x hx
                   have hx' : ‖x - z‖ < R := by simpa [dist_eq_norm] using hx
                   have hn := norm_add_le (x - z) z
                   rw [sub_add_cancel] at hn
                   simpa using lt_of_le_of_lt hn (by linarith)
                 change  ∫⁻ x in Metric.ball z R, w x ∂μ  ≤ _
                 calc
                   _ ≤ ∫⁻ x in Metric.ball z R, (Metric.ball z ((1 / 8) : ℝ)).indicator w x + ENNReal.ofReal W ∂μ := by
                     apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
                     intro x hx
                     by_cases hxa : x ∈ Metric.ball z ((1 / 8) : ℝ)
                     · simp_all
                     · have hx' : ‖x - z‖ < R := by simpa [dist_eq_norm] using hx
                       have hxa' : ((1 / 8) : ℝ) ≤ ‖x - z‖ := by simpa [dist_eq_norm] using hxa
                       simp only [Set.indicator_of_notMem hxa, zero_add]
                       exact ENNReal.ofReal_le_ofReal ((hweight γ hγ t ht) _ ⟨by linarith, by linarith⟩)
                   _ =  ∫⁻ x in Metric.ball z R, (Metric.ball z ((1 / 8) : ℝ)).indicator w x ∂μ  +
                       ENNReal.ofReal W * μ (Metric.ball z R) := by
                     simp
                   _ ≤ _ := (add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl)
                         (mul_le_mul_right (measure_mono hball) _)).trans_eq (by rw [lintegral_indicator Metric.isOpen_ball.measurableSet]; rfl)) hp0.le).trans
               (ennreal_rpow_add_le_uniform_order_cap (p := t.2) (q := q) hp0.le hpq)) (Eq.trans_le (by rw [lintegral_const_mul' _ _ htwo.ne, lintegral_add_left' ha]) (mul_le_mul_right (add_le_add (by
         apply (hsmall γ hγ t ht z hz (1 / 8) δ (by norm_num) (by norm_num) hδ hδfine).trans
         bound) (lintegral_lower_rpow_const_mul_le (P := P) (f := f) (D := Dfine) (p := t.2) (q := q) hf c hp0.le hpq (hfine γ hγ δ hδ hδfine))) _))).trans (le_add_of_nonneg_right (by positivity))
  · have hδa  := le_of_not_ge hδfine
    exact ((lintegral_mono fun ω => ENNReal.rpow_le_rpow (by
        let μ := regularizedGMC P Xc γ (Real.log (1 / δ)) ω
        calc
          _ ≤ ∫⁻ _x in Metric.ball z R, ENNReal.ofReal W ∂μ := by
            apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
            intro x hx
            have hx' : ‖x - z‖ < R := by simpa [dist_eq_norm] using hx
            exact ENNReal.ofReal_le_ofReal ((hweight γ hγ t ht) _
              ⟨by grind [norm_nonneg], by linarith⟩)
          _ = ENNReal.ofReal W * μ (Metric.ball z R) := by
            simp
          _ ≤ _ := mul_le_mul_right (measure_mono (by
            intro x hx
            have hx' : ‖x - z‖ < R := by simpa [dist_eq_norm] using hx
            have hn := norm_add_le (x - z) z
            rw [sub_add_cancel] at hn
            simpa using lt_of_le_of_lt hn (by linarith))) _) hp0.le).trans (lintegral_lower_rpow_const_mul_le (P := P) (f := f) (D := Dcoarse) (p := t.2) (q := q) hf c hp0.le hpq (hcoarse γ (hΓ2 hγ).1 (hΓ2 hγ).2 δ hδa (hδR.trans hR₀)))).trans (by simp)

theorem equatorGFF_GMC_weighted_cutoff_bound_uniform_gamma (hTadm : ∀ γ ∈ Γ, ∀ t ∈ T, t.1 < Q γ ∧ 0 < t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1))) :
    ∃ C , 0 < C ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ z ∈ K, ∀ δ R ,
      0 < δ → δ ≤ R → R ≤ r₀ →
       ∫⁻ ω, ENNReal.rpow
        (cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω) t.2 ∂P  ≤
        ENNReal.ofReal (C * Real.rpow R
          (γ * (Q γ - t.1) * t.2 - γ ^ 2 * t.2 ^ 2 / 2)) := by
  have hadm : ∀ γ _, _ :=
    fun γ hγ t ht => (hTadm γ hγ t ht).2
  obtain ⟨Cs, hCs, hsmall⟩ := cutoffWeightedGmcBallMoment_compact_gamma_small_bound hX hXc hΓ hΓ2 hT hadm hK
  obtain ⟨E, hE, hlarge⟩ := cutoffWeightedGmcBallMoment_compact_gamma_large_uniform hX hΓ hXc hΓ2 hT hK hr₀ hadm
  obtain ⟨L, U, hL, hU, hupper, hlower⟩ := exists_compact_cutoff_scale_bounds hΓ (fun γ hγ => (hΓ2 hγ).1) hT (1 / 8) r₀ (by norm_num)
  let Cl  := (E.toReal + 1) / L
  refine ⟨max Cs Cl, hCs.trans_le (le_max_left ..), ?_⟩
  intro γ hγ t ht z hz δ R hδ hδR hR₀
  have hR  := hδ.trans_le hδR
  by_cases hRsmall : R ≤ 1 / 2
  · apply (hsmall γ hγ t ht z hz R δ hR hRsmall hδ hδR).trans
    bound
  exact (hlarge γ hγ t ht z hz R δ (by linarith) hR₀ hδ hδR).trans ((show E ≤ ENNReal.ofReal _ by
      rw [← ENNReal.ofReal_toReal hE.ne]
      apply ENNReal.ofReal_le_ofReal
      calc
        E.toReal ≤ E.toReal + 1 := by linarith
        _ ≤ _ := Eq.trans_le (by dsimp [Cl]; field_simp) (mul_le_mul_of_nonneg_left (hlower γ hγ t ht R ⟨ by linarith , hR₀⟩) (by positivity))).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
(le_max_right Cs Cl) (Real.rpow_nonneg hR.le _))))

end DOZZ.Proofs
