module

public import DOZZ.GMC.Annulus.HigherScales
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.WeightedCutoff.ReferenceUniform
import DOZZ.GMC.SharpMoments.InverseGamma
public import DOZZ.GMC.Annulus.CutoffScale
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Reference moment uniformity combined with the exact local scaling law, including the
order one endpoint. -/
theorem regularizedGMC_openBall_root_bound_compact_gamma_small_chart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {Γ : Set ℝ} (hΓ : IsCompact Γ) (hΓpos : ∀ γ ∈ Γ, 0 < γ) {q : ℝ} (hq : 1 < q) (hcrit : ∀ γ ∈ Γ, q < 4 / γ ^ 2) :
    ∃ A , A < ⊤ ∧ ∀ γ ∈ Γ, ∀ p , 1 ≤ p → p ≤ q →
      ∀ z R δ, 0 < R → R ≤ 1 / 8 → 0 < δ → δ ≤ R →
      ‖z‖ + 2 * R ≤ 1 →
       (∫⁻ ω,  regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)  ^ p ∂P) ^
        (1 / p) ≤ A * ENNReal.ofReal ((R / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p))  ∧
       ∫⁻ ω,  regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)  ^ p ∂P  < ⊤ := by
  let _ := hX.1
  obtain ⟨Cref, hCref, hRef⟩ := (show ∃ C , C < ⊤ ∧ ∀ γ ∈ Γ, ∀ r : ℝ, 0 ≤ r → (∫⁻ ω, (regularizedGMC P Xc γ r ω _) ^ q ∂P) ≤ C by
      classical
      rcases Set.eq_empty_or_nonempty Γ with hEmpty | hNonempty
      · refine ⟨0, by simp, ?_⟩
        grind
      obtain ⟨g, hg, hmax⟩ := hΓ.exists_isMaxOn hNonempty continuousOn_id
      obtain ⟨D, hD, hfine⟩ := (show ∃ C , C < ⊤ ∧ ∀ γ ∈ Γ, ∀ r : ℝ, 1 ≤ r → (∫⁻ ω, (regularizedGMC P Xc γ r ω _) ^ q ∂P) ≤ C by
          classical
          rcases Set.eq_empty_or_nonempty Γ with hEmpty | hNonempty
          · refine ⟨0, by simp, ?_⟩
            grind
          obtain ⟨g, hg, hmax⟩ := hΓ.exists_isMaxOn hNonempty continuousOn_id
          obtain ⟨C, hC, hbound⟩ := regularizedGMC_reference_positive_moment_uniform (P := P) (X := X) (Xc := Xc) (γ := g) (p := q) (R := (1 / 8 : ℝ)) hX hXc (hΓpos g hg) (hcrit g hg) (by norm_num) (by norm_num) hq
          refine ⟨C, hC, ?_⟩
          intro γ hγ r hr
          exact (regularizedGMC_convex_moment_le_of_gamma_le (P := P) (X := X) (Xc := Xc) (γ := γ) (g := g) (p := q) hX hXc r (hΓpos γ hγ) (hmax hγ) Metric.isOpen_ball.measurableSet (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))) (fun x hx => circleField_covariance_nonneg_reference (P := P) (X := X) (Xc := Xc) (x := x) hX hXc r hr hx) (Or.inr hq.le)).trans (hbound r (by linarith)))
      let A  := (q ^ 2 - q) / 2 * (1 + gmcCircleChartRemainder 1)
      have hA : 0 ≤ A := by
        have hrem := gmcCircleChartRemainder_nonneg (R := 1) (by norm_num)
        bound
      let E  := gmcReferenceMeasure (Metric.ball (0 : ℂ) (1 / 8)) ^ q *
        ENNReal.ofReal (Real.exp (g ^ 2 * A))
      refine ⟨D + E, ENNReal.add_lt_top.mpr ⟨hD, ENNReal.mul_lt_top
                                              (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _)))))
                                              ENNReal.ofReal_lt_top⟩, ?_⟩
      intro γ hγ r hr
      by_cases hr1 : 1 ≤ r
      · exact (hfine γ hγ r hr1).trans (by simp)
      have hcoarse := regularizedGMC_coarse_chart_moment_upper (P := P) (X := X) (Xc := Xc) (R := 1) (O := Metric.ball 0 (1 / 8)) (r := r) hX γ hXc q hq.le 1 (by norm_num) Metric.isOpen_ball.measurableSet (by
          intro x hx
          have hx' : ‖x‖ < 1 / 8 := by simpa using hx
          linarith) hr (le_of_not_ge hr1)
      have hγsq : γ ^ 2 ≤ g ^ 2 := by
        have hγpos := hΓpos γ hγ
        bound
      have hexp : γ ^ 2 * (q ^ 2 - q) / 2 * (1 + gmcCircleChartRemainder 1) ≤ _ := Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right hγsq hA)
      exact (show  ∫⁻ ω,  regularizedGMC P Xc γ r ω _  ^ q ∂P  ≤ E by
          apply hcoarse.trans
          apply mul_le_mul_right
          gcongr).trans (by simp))
  let R₀ : ℝ := 1 / 8
  let Csmall : ℝ≥0∞ := 1 + Cref
  let A  := Csmall
  have hCsmall  := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCref⟩
  have hCsmallA : Csmall ≤ A := le_rfl
  refine ⟨A, hCsmall, ?_⟩
  intro γ hγ p hp hpq z R δ hR hRsmall hδ hδR hchart
  have hp0  := lt_of_lt_of_le zero_lt_one hp
  let t : ℝ := Real.log (1 / δ)
  have hR₀pos : 0 < R₀ := by positivity
  have hδeq : Real.exp (-t) = δ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hratio : δ * (R₀ / R) ≤ R₀ := by
    have hmul := mul_le_mul_of_nonneg_right hδR (div_nonneg (le_of_lt hR₀pos) hR.le)
    grind
  have hbase : R₀ + Real.exp (-t) * (R₀ / R) ≤ 1 := by
    nlinarith
  have htarget : ‖z‖ + R + Real.exp (-t) ≤ 1 := by
    linarith
  let massQ (ω : Ω) := regularizedGMC P Xc γ (t + Real.log (R / R₀)) ω (Metric.ball 0 R₀)
  have hqbound := hRef γ hγ (t + Real.log (R / R₀)) (by
      have hquot : 1 ≤ R / (δ * R₀) := by
        apply (le_div_iff₀ (by positivity)).2
        grind
      have hlog  := Real.log_nonneg hquot
      have hlogmul : Real.log (R / (δ * R₀)) = t + Real.log (R / R₀) := by
        have hmul :  1 / δ  * (R / R₀) = R / (δ * R₀) := by
          ring
        grind [Real.log_mul]
      linarith)
  have hRefp :  ∫⁻ ω, ENNReal.rpow (massQ ω) p ∂P  ≤ Csmall := by
    calc
      _ ≤ 1 + gmcMassMoment P
          (regularizedGMC P Xc γ (t + Real.log (R / R₀)))
          (Metric.ball 0 R₀) q := (lintegral_rpow_le_measure_add_larger_order (P := P) (f := massQ) (regularizedGMC_mass_aemeasurable (P := P) (X := X) (Xc := Xc) (A := Metric.ball 0 R₀) γ (t + Real.log (R / R₀)) hX hXc Metric.isOpen_ball.measurableSet) (by linarith) hpq ).trans_eq (by
            change _ + gmcMassMoment .. = _
            simp)
      _ ≤ Csmall := by
        bound
  have hRefpMass : gmcMassMoment P
      (regularizedGMC P Xc γ (t + Real.log (R / R₀))) (Metric.ball 0 R₀) p ≤ Csmall := by
    assumption
  have hmoment :  ∫⁻ ω, ENNReal.rpow
      (regularizedGMC P Xc γ t ω (Metric.ball z R)) p ∂P  ≤
        Csmall * ENNReal.ofReal ((R / R₀) ^
          (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) := by
    change gmcMassMoment .. ≤ _
    rw [regularizedGMC_local_ball_moment_scale (P := P) (X := X) (Xc := Xc) hX γ hXc hR₀pos p z hR hRsmall (by grind) (by linarith) hbase htarget]
    exact Eq.trans_le (by ac_rfl) (mul_le_mul' hRefpMass le_rfl)
  have hmomentTop := hmoment.trans_lt (ENNReal.mul_lt_top hCsmall ENNReal.ofReal_lt_top)
  have hrootConst := ennreal_root_mul_ofReal_rpow_eq (C := Csmall) (a := R / R₀) (p := p) hp0 hCsmall (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) (by positivity)
  have hroot :
      _ ^ (1 / p) ≤
        Csmall * _ := ((ENNReal.rpow_le_rpow hmoment (one_div_nonneg.mpr hp0.le)).trans_eq (by assumption)).trans (mul_le_mul_of_nonneg_right (by
                                                                                                calc
                                                                                                  Csmall ^ (1 / p) ≤ Csmall ^ (1 : ℝ) :=
                                                                                                    ENNReal.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
                                                                                                      ((div_le_iff₀ hp0).2 (by linarith))
                                                                                                  _ = Csmall := by simp) (by positivity))
  tauto

end DOZZ.Proofs
