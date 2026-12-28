module

public import DOZZ.Correlations.Continuity.UnitVolume
import DOZZ.Correlations.SeparatedTail.SingularMoment
public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.Correlations.Tails.OriginPolarMass
public import DOZZ.Correlations.Tails.TranslatedPolar
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Correlations.Residue.ChartMass
public import DOZZ.Correlations.Tails.OffCenterMultiplier
import DOZZ.ShiftEquations.Strip.SmallPower
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.Complex.Basic

public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {N : ℕ} (M : Ω → Measure ℂ)
  (c t : ℝ) {z : Fin N → ℂ} (ht : 0 ≤ t)

/-- The actual complex cutoff observable, on real charges, equals the literal retained Coulomb
moment with the final charge at infinity. No additional analytic identity is assumed. -/
theorem normalized_vertex_moment_ofReal {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (β : Fin (N + 1) → ℝ) {r : ℝ} (hr : 0 ≤ r) {O : Set ℂ} (ho : IsOpen O) (hb : Bornology.IsBounded O) (hn : O.Nonempty) (hO : O ⊆ retainedRegion z r) :
    normalizedVertexMoment P Xc M O γ z r (fun i => (β i)) =
      (∫⁻ ω, (∫⁻ x in O,
        coulombWeight γ (fun i => β i.castSucc) z (β (Fin.last N)) x ∂M ω) ^
          ((2 * Q γ - ∑ i, β i) / γ) ∂P).toReal := by
  let p := (2 * Q γ - ∑ i, β i) / γ
  let L ω := ∑ i, β i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)
  let F ω := Real.exp (L ω - gaussianVariance P L / 2 -
    p * γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r) * (M ω O).toReal ^ p
  have he ω :
      Complex.exp (normalizedVertexPolynomial P Xc γ z r (fun i => (β i : ℂ)) +
        ∑ i, (β i : ℂ) * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i) : ℂ)) *
        ((M ω O).toReal : ℂ) ^ complexMomentPower γ (fun i => (β i : ℂ)) =
      (F ω : ℂ) := by
    rw [show ∀ (γ : ℝ) (z : Fin N → ℂ) (r : ℝ) (β : Fin _ → ℝ), normalizedVertexPolynomial P Xc γ z r (fun i => (β i : ℂ)) = ((-gaussianVariance .. / 2 - ((2 * Q γ - ∑ i, β i) / γ) * γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r : ℝ) : ℂ) by
        intro γ z r β
        unfold normalizedVertexPolynomial
        rw [jointVertexPolynomial_ofReal (P := P) (Xc := Xc) _ (fun i => hXc.2.1 _ _) β,
          complexMomentPower_ofReal]
        push_cast
        rfl,
      complexMomentPower_ofReal, ← Complex.ofReal_cpow ENNReal.toReal_nonneg]
    dsimp only [F, L, p]
    push_cast
    ring_nf
  unfold normalizedVertexMoment
  simp_rw [he]
  rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω =>
                        mul_nonneg (Real.exp_nonneg _) (by positivity)) (((Real.measurable_exp.comp (((show Measurable L by
      apply Finset.measurable_sum
      intro i _
      exact (circleAverage_measurable_eval X Xc hXc ..).const_mul _).sub_const _).sub_const _)).aemeasurable).mul
                                                         ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM O ho.measurableSet).ennreal_toReal.pow_const p)).aestronglyMeasurable, show  ∫⁻ ω, ENNReal.ofReal _ ∂P  =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2 -
        p * γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r)) * M ω O ^ p ∂P by
      apply lintegral_congr_ae
      filter_upwards [ open_mass_pos_finite_ae hX hγ hγ2 hM ho hb hn ] with ω hω
      grind [ENNReal.ofReal_mul, Real.exp_nonneg, ENNReal.ofReal_rpow_of_pos, ENNReal.toReal_pos, ENNReal.ofReal_toReal],
    show (∫⁻ ω, ENNReal.ofReal _ * M ω O ^ p ∂P) = ∫⁻ ω, (∫⁻ x in O, coulombWeight γ _ z _ x ∂M ω) ^ p ∂P by
      let A := γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r
      let C := ENNReal.ofReal (Real.exp A)
      let K := ENNReal.ofReal (Real.exp (-p * A))
      have hc0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      let L ω := ∑ i, β i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)
      have he ω : ENNReal.ofReal (Real.exp
          (L ω - gaussianVariance P L / 2 - p * γ *
            ∑ i, β i.castSucc * equatorCircleMean (z i) r)) =
          K * ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        grind
      change  ∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2 -
        _)) * _ ∂P  = _
      simp_rw [he, mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        mixed_vertex_tilt_retained_mass γ hγ hγ2 hX hM β _ hXc ho.measurableSet p]
      simp_rw [mixed_tilted_retained_measure_eq γ β r z hr ho.measurableSet _ hO]
      change K *  ∫⁻ ω, (C * ∫⁻ x in O,
        coulombWeight .. ∂M ω) ^ p ∂P  = _
      simp_rw [ennreal_mul_rpow_of_ne_zero_ne_top hc0 ENNReal.ofReal_ne_top p]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hc0 ENNReal.ofReal_ne_top),
        ← mul_assoc, show K * C ^ p = 1 by
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
            ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, show -p * A + A * p = 0 by ring, Real.exp_zero, ENNReal.ofReal_one], one_mul]]

/-- The extended insertion factor has the same deterministic bound. -/
theorem residue_coulomb_factor_le {α : ℝ} (hγα : 0 ≤ γ * α) {z x : ℂ} (hx : x ∉ Metric.ball z 1) :
    ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - z‖)) (γ * α) ≤
      ENNReal.ofReal ((‖z‖ + 2) ^ (γ * α)) := by
  have hd : 0 < ‖x - z‖ := by
    grind [Metric.mem_ball, dist_eq_norm]
  rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos (div_pos (normPlus_pos x) hd)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (div_pos (normPlus_pos x) hd).le
    (by
      have hd : 1 ≤ ‖x - z‖ := by grind [Metric.mem_ball, dist_eq_norm]
      have hn : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
        simpa using norm_add_le (x - z) z
      have hnp : normPlus x ≤ ‖x - z‖ + ‖z‖ + 1 := max_le (by grind [norm_nonneg]) (by linarith)
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hnp, hd, norm_nonneg z]) hγα)

/-- Factor the critical root off the two-root Coulomb weight. -/
theorem residue_coulombWeight_two_split (a b : ℝ) (z w x : ℂ) :
    coulombWeight γ ![a, b] ![z, w] c x =
      ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - z‖)) (γ * a) *
        coulombWeight γ ![b] ![w] c x := by
  unfold coulombWeight
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The whole complement of the critical ball is dominated by the subcritical one-root
Coulomb mass. This includes the second insertion and the background at infinity. -/
theorem residue_complement_mass_le {a : ℝ} (b : ℝ) (hγα : 0 ≤ γ * a) (z w : ℂ) {μ : Measure ℂ} :
     ∫⁻ x, if x ∉ Metric.ball z 1 then coulombWeight γ ![a, b] ![z, w] c x else 0 ∂μ  ≤
      ENNReal.ofReal ((‖z‖ + 2) ^ (γ * a)) * coulombMass γ μ ![b] ![w] c := by
  rw [coulombMass_eq_lintegral_coulombWeight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : x ∈ Metric.ball z 1
  · simp [hx]
  · rw [ite_eq_left hx, residue_coulombWeight_two_split]
    grind [mul_le_mul_left, residue_coulomb_factor_le]

include ht in
/-- Moment version of the all-critical-ball complement domination. -/
theorem residue_all_complement_moment_le {α : Fin N → ℝ} (hα : ∀ k, 0 ≤ γ * α k) :
     ∫⁻ ω, ENNReal.rpow
      (∫⁻ x, if ∀ k, x ∉ Metric.ball (z k) 1 then coulombWeight γ α z c x else 0 ∂M ω) t ∂P  ≤
      (∏ k, ENNReal.ofReal ((‖z k‖ + 2) ^ (γ * α k))) ^ t *
        ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![] ![] c) t ∂P := by
  have hAtop :  ∏ k, ENNReal.ofReal ((‖z k‖ + 2) ^ (γ * α k))  ≠ ⊤ := (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg ht hAtop).ne]
  apply lintegral_mono
  intro ω
  exact (ENNReal.rpow_le_rpow (show  ∫⁻ x, if ∀ k, x ∉ Metric.ball _ 1 then coulombWeight .. else 0 ∂ M ω   ≤ (∏ k, ENNReal.ofReal ((‖z k‖ + 2) ^ (γ * α k))) * coulombMass γ _ ![] ![] c by
      rw [coulombMass_eq_lintegral_coulombWeight, ← lintegral_const_mul' _ _ (ENNReal.prod_lt_top  fun _ _ => ENNReal.ofReal_lt_top ).ne]
      apply lintegral_mono
      intro x
      change (if ∀ k, x ∉ Metric.ball _ 1 then coulombWeight .. else 0) ≤ _
      by_cases hx : ∀ k, x ∉ Metric.ball (z k) 1
      · rw [ite_eq_left hx]
        unfold coulombWeight
        grind [Fin.prod_univ_zero, mul_le_mul_left, Finset.prod_le_prod, residue_coulomb_factor_le]
      · rw [ite_eq_right hx]
        positivity) ht).trans_eq (by rw [inversionMoment_mul_rpow (Finset.prod_ne_zero_iff.mpr fun k _ =>
                                                                                                             (ENNReal.ofReal_pos.mpr (by positivity)).ne') hAtop]; rfl)

/-- The complex Abelian limit `DOZZ.complexMoment_uniform_tail_bridge` gives the real moment
residue, with the same uniform family and coefficient. No limiting-variable-only tail assumption
is substituted. -/
theorem residue_real_uniform_tail_limit [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} {c : ℝ → ℝ} {c₀ β η d₀ C : ℝ} (hβ : 0 < β) (hη : 0 < η) (hγ : 0 < γ) (hd₀ : 0 < d₀) (hC : 0 ≤ C) (hY : ∀ d, 0 < d → d < d₀ → AEMeasurable (Y d) P) (hpos : ∀ d, 0 < d → d < d₀ → ∀ᵐ ω ∂P, 0 ≤ Y d ω) (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀)) (htail : ∀ d hd hd' t, 1 ≤ t →
      |realUpperTail P (Y d) (hY d hd hd') t - c d * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    Tendsto (fun d => d * ∫ ω, Y d ω ^ (β - d / γ) ∂P)
      (𝓝[>] 0) (𝓝 (γ * β * c₀)) := by
  have h := (complexMoment_uniform_tail_bridge hη hβ hγ hd₀ hC hY hpos hc htail).2
  have hnear : ∀ᶠ d  in 𝓝[>] 0, 0 < d ∧ d < d₀ := by
    filter_upwards [self_mem_nhdsWithin, (Filter.eventually_of_mem (Iio_mem_nhds hd₀) fun _ h => h).filter_mono nhdsWithin_le_nhds] with d hd hd'
    grind
  apply (Complex.continuous_re.continuousAt.tendsto.comp h).congr'
  filter_upwards [hnear] with d hd
  dsimp
  rw [integral_congr_ae ((hpos d hd.1 hd.2).mono fun ω hω => (Complex.ofReal_cpow hω _).symm), integral_complex_ofReal, ← Complex.ofReal_mul]
  rfl

include ht

/-- A finite extended mass has exactly the same upper tail as its real value. -/
theorem residue_realUpperTail_toReal [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P) (hfinite : ∀ᵐ ω ∂P, Y ω ≠ ⊤) :
    realUpperTail P (fun ω => (Y ω).toReal) (ENNReal.measurable_toReal.comp_aemeasurable hY) t =
      (P {ω | ENNReal.ofReal t < Y ω}).toReal := by
  unfold realUpperTail
  congr 1
  apply measure_congr
  filter_upwards [hfinite] with ω hω
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal ht hω).symm

end DOZZ.Proofs
