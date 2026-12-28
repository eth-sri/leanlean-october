module

public import DOZZ.GMC.WeightedCutoff.SmallScaleUniform
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.Annulus.CutoffScale
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.WeightedCutoff.ReferenceUniform
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

theorem regularizedGMC_openBall_root_bound_compact_gamma_chart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {Γ : Set ℝ} (hΓ : IsCompact Γ) (hΓpos : ∀ γ ∈ Γ, 0 < γ) {q : ℝ} (hq : 1 < q) (hcrit : ∀ γ ∈ Γ, q < 4 / γ ^ 2) :
    ∃ A , A < ⊤ ∧ ∀ γ ∈ Γ, ∀ p , 1 ≤ p → p ≤ q →
      ∀ z R δ, 0 < R → R ≤ 1 / 2 → 0 < δ → δ ≤ R →
      ‖z‖ + 2 * R ≤ 1 →
       (∫⁻ ω,  regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)  ^ p ∂P) ^
        (1 / p) ≤ A * ENNReal.ofReal ((R / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p))  ∧
       ∫⁻ ω,  regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)  ^ p ∂P  < ⊤ := by
  let _ := hX.1
  obtain ⟨Asmall, hAsmall, hsmall⟩ := regularizedGMC_openBall_root_bound_compact_gamma_small_chart hX hXc hΓ hΓpos hq hcrit
  obtain ⟨D, hD, hlarge⟩ := (show ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Γ, ∀ (z : ℂ) (R δ : ℝ), 1 / 8 ≤ R → R ≤ 1 / 2 → 0 < δ → δ ≤ R → ‖z‖ + 2 * R ≤ 1 → (∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) q ∂P) ≤ C by
      classical
      rcases Set.eq_empty_or_nonempty Γ with hEmpty | hNonempty
      · refine ⟨0, by simp, ?_⟩
        grind
      obtain ⟨g, hg, hmax⟩ := hΓ.exists_isMaxOn hNonempty continuousOn_id
      let r₀ : ℝ := 1 / 32
      let K : Set ℂ := Metric.closedBall 0 (7 / 8 : ℝ)
      let U : Type := {w : ℂ // w ∈ K}
      obtain ⟨S, hcover⟩ := (isCompact_closedBall (0 : ℂ) (7 / 8 : ℝ)).elim_finite_subcover
        (fun w : U => Metric.ball (w : ℂ) r₀) (fun _ => Metric.isOpen_ball)
        (by
          intro x hx
          exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by positivity)⟩)
      have hSne : S.Nonempty := by
        have hzero : (0 : ℂ) ∈ K := by simp [K]; positivity
        have hc := hcover hzero
        simp only [Set.mem_iUnion] at hc
        obtain ⟨w, hwS, _⟩ := hc
        exact ⟨w, hwS⟩
      have hsmallChart : ∀ w : U, ‖(w : ℂ)‖ + 2 * r₀ ≤ 1 := by
        intro w
        grind [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨A, hA, hsmall⟩ := regularizedGMC_openBall_root_bound_compact_gamma_small_chart hX hXc hΓ hΓpos hq hcrit
      let Hcover  := A ^ q
      let Ccover  := (S.card : ℝ≥0∞) ^ q * (S.card : ℝ≥0∞) * Hcover
      have hCcover : Ccover < ⊤ := by
        grind [ENNReal.mul_lt_top, ENNReal.rpow_ne_top_of_nonneg, ENNReal.natCast_ne_top, hA.ne]
      let T  := Real.log 32
      let Ccoarse  :=
        (gmcReferenceMeasure Set.univ) ^ q * ENNReal.ofReal
          (Real.exp (g ^ 2 * (q ^ 2 - q) / 2 * (T + gmcCircleChartRemainder 1)))
      have hCcoarse : Ccoarse < ⊤ := by
        grind [ENNReal.mul_lt_top, ENNReal.rpow_ne_top_of_nonneg, gmcReferenceMeasure_univ_ne_top, ENNReal.ofReal_lt_top]
      let C  := Ccover + Ccoarse
      refine ⟨C, by
          dsimp [C]
          apply ENNReal.add_lt_top.mpr <;> grind, ?_⟩
      intro γ hγ z R δ hRlo hRhi hδ hδR hchart
      let t  := Real.log (1 / δ)
      by_cases hδcoarse : 1 / 32 < δ
      · have hδupper : 1 / δ ≤ 32 := by
          apply (div_le_iff₀ hδ).2
          linarith
        have hcoarse := regularizedGMC_coarse_chart_moment_upper (R := 1) (r := t) hX γ hXc q (by linarith) T (by norm_num) Metric.isOpen_ball.measurableSet (by
            intro x hx
            have hdist : ‖x - z‖ < R := by
              simpa only [Metric.mem_ball, dist_eq_norm] using hx
            have hnorm : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by
              calc
                ‖x‖ ≤ ‖x - z‖ + ‖z‖ := Eq.trans_le (by simp) (norm_add_le _ _)
                _ = ‖z‖ + ‖x - z‖ := by ring
            linarith) (by bound) (by bound)
        have hmeasure : gmcReferenceMeasure (Metric.ball z R) ≤ gmcReferenceMeasure Set.univ :=
          measure_mono (Set.subset_univ _)
        have hpow := ENNReal.rpow_le_rpow hmeasure (by positivity)
        have hγsq : γ ^ 2 ≤ g ^ 2 := by
          have hpos := hΓpos γ hγ
          bound
        have hrem := gmcCircleChartRemainder_nonneg (R := 1) (by norm_num)
        have hTpos : 0 ≤ T := Real.log_nonneg (by norm_num)
        have hexp : γ ^ 2 * (q ^ 2 - q) / 2 * (T + gmcCircleChartRemainder 1) ≤
            g ^ 2 * (q ^ 2 - q) / 2 * (T + gmcCircleChartRemainder 1) := by
          bound
        dsimp [C]
        exact (show (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) ^ q ∂P) ≤ Ccoarse by
            apply hcoarse.trans
            bound).trans (by simp)
      · have htargetDisk : Metric.ball z R ⊆ K := by
          intro x hx
          have hdist : ‖x - z‖ < R := by
            grind [Metric.mem_ball, dist_eq_norm]
          have hRnorm : ‖z‖ + R ≤ 7 / 8 := by
            linarith [hchart]
          have hxnorm : ‖x‖ ≤ 7 / 8 := le_trans (by
              calc
                ‖x‖ ≤ ‖x - z‖ + ‖z‖ := Eq.trans_le (by congr 1; abel) (norm_add_le _ _)
                _ = ‖z‖ + ‖x - z‖ := by ring) (by linarith)
          grind [Metric.mem_closedBall, dist_zero_right]
        let μ : Ω → Measure ℂ := regularizedGMC P Xc γ t
        let f : U → Ω → ℝ≥0∞ := fun w ω => μ ω (Metric.ball (w : ℂ) r₀)
        have hmeas w : AEMeasurable (fun ω => (f w ω) ^ q) P := ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
                                                            ((regularizedGMC_mass_aemeasurable γ t hX hXc Metric.isOpen_ball.measurableSet))
        have hlocal w : (∫⁻ ω, (f w ω) ^ q ∂P) ≤ Hcover := by
          have hroot := (hsmall γ hγ q hq.le le_rfl w r₀ δ (by positivity) (by linarith)
            hδ (by
              dsimp [r₀]
              linarith) (hsmallChart w)).1
          have hxi : 0 < 2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2 := by
            have hcrit' := (lt_div_iff₀ (sq_pos_of_pos (hΓpos γ hγ))).mp (hcrit γ hγ)
            have hfac : 0 < 2 + γ ^ 2 / 2 - γ ^ 2 * q / 2 := by linarith only [hcrit', sq_nonneg γ]
            linarith only [mul_pos (by positivity) hfac]
          have hscale : ENNReal.ofReal ((r₀ / (1 / 8)) ^
              ((2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2) / q)) ≤ 1 := by
            apply ENNReal.ofReal_le_one.mpr
            exact Real.rpow_le_one (by norm_num [r₀]) (by norm_num [r₀]) (by positivity)
          have hrootA : (∫⁻ ω, (f w ω) ^ q ∂P) ^ q⁻¹ ≤ A := by
            change (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball (w : ℂ) r₀)) ^ q ∂P) ^ q⁻¹ ≤ A
            simpa only [one_div] using hroot.trans (by simpa using mul_le_mul_right hscale A)
          exact (ENNReal.rpow_inv_le_iff (by positivity)).mp hrootA
        calc
          _ ≤ ∫⁻ ω, (S.card ^ q) * ∑ w ∈ S, (f w ω) ^ q ∂P := by
            apply lintegral_mono
            intro ω
            exact (ENNReal.rpow_le_rpow ((show ∀ ω, μ ω (Metric.ball z R) ≤ ∑ w ∈ S, f w ω by
                intro ω
                exact LE.le.trans (by
                        apply measure_mono
                        exact htargetDisk.trans hcover) (measure_biUnion_finset_le _ _)) ω) (by linarith)).trans
              (ennreal_finset_sum_rpow_le_card_rpow_sum q S hSne (fun w => f w ω) (by linarith))
          _ = S.card ^ q * ∑ w ∈ S, ∫⁻ ω, (f w ω) ^ q ∂P := by
            rw [lintegral_const_mul'' _ (by fun_prop),
              lintegral_finsetSum' S 
                fun w hw => hmeas w]
          _ ≤ S.card ^ q * ∑ _w ∈ S, Hcover := by
            gcongr
            exact hlocal _
          _ = Ccover := by simp [Ccover]; ac_rfl
          _ ≤ C := by exact le_add_of_nonneg_right (by positivity))
  let B  := 1 + D
  have hB  := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hD⟩
  let A  := Asmall + B
  refine ⟨A, ENNReal.add_lt_top.mpr ⟨hAsmall, hB⟩, ?_⟩
  intro γ hγ p hp hpq z R δ hR hRhalf hδ hδR hchart
  have hp0  := lt_of_lt_of_le zero_lt_one hp
  by_cases hRsmall : R ≤ 1 / 8
  · obtain ⟨hs, htop⟩ := hsmall γ hγ p hp hpq z R δ hR hRsmall hδ hδR hchart
    refine ⟨hs.trans ?_, htop⟩
    apply mul_le_mul_left
    exact le_add_of_nonneg_right (by positivity)
  have hqbound := hlarge γ hγ z R δ (le_of_not_ge hRsmall) hRhalf hδ hδR hchart
  have hmoment :  ∫⁻ ω, _ ^ p ∂P  ≤ B := (lintegral_rpow_le_measure_add_larger_order (regularizedGMC_mass_aemeasurable γ _ hX hXc Metric.isOpen_ball.measurableSet) hp0.le hpq).trans (by bound)
  have hcritp : γ ^ 2 * p < 4 := by
    have hcritq := (lt_div_iff₀ (sq_pos_of_pos (hΓpos γ hγ))).mp (hcrit γ hγ)
    nlinarith
  have hxi : 0 < 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 := by
    nlinarith
  have hscale : 1 ≤ ENNReal.ofReal ((R / (1 / 8)) ^
      ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p)) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_rpow (by linarith)
    positivity
  refine ⟨?_, hmoment.trans_lt hB⟩
  calc
    _ ≤ A := (((ENNReal.rpow_le_rpow hmoment (by positivity)).trans (ENNReal.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
    ((div_le_iff₀ hp0).mpr (by linarith)))).trans_eq (ENNReal.rpow_one B)).trans (le_add_of_nonneg_left (by positivity))
    _ ≤ _ := by simpa using mul_le_mul_right hscale A

end DOZZ.Proofs
