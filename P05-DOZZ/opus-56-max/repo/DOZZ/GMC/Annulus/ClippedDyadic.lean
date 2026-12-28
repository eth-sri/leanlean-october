module

public import DOZZ.GMC.Annulus.CutoffScale
public import DOZZ.GMC.Moments.WeightedDyadic
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

/-- Dyadic reference radii for the rooted mass decomposition. -/
def gmcDyadicRadius (R : ℝ) (n : ℕ) : ℝ := R / (2 : ℝ) ^ n

/-- Only scales at least as large as the cutoff enter the dyadic sum. -/
def gmcClippedDyadicTerm
    (μ : Measure ℂ) (γ R δ : ℝ) (u : ℂ) (n : ℕ) : ℝ≥0∞ :=
  if δ ≤ gmcDyadicRadius R n then
    ENNReal.ofReal ((gmcDyadicRadius R (n + 1)) ^ (-γ ^ 2)) *
      μ (Metric.ball u (gmcDyadicRadius R n))
  else 0

/-- Spatial indicator for one active dyadic root scale. -/
def gmcClippedDyadicIndicator
    (γ R δ : ℝ) (u : ℂ) (n : ℕ) : ℂ → ℝ≥0∞ :=
  if δ ≤ gmcDyadicRadius R n then
    (Metric.ball u (gmcDyadicRadius R n)).indicator
      (fun _ => ENNReal.ofReal ((gmcDyadicRadius R (n + 1)) ^ (-γ ^ 2)))
  else fun _ => 0

/-- The clipped singular kernel is covered pointwise by the innermost disk, a bounded outer
piece, and the active dyadic indicators. The inner disk includes the cutoff boundary. -/
theorem gmc_clipped_kernel_le_dyadic
    (γ R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (u x : ℂ) :
    ENNReal.ofReal ( max ‖x - u‖ δ  ^ (-γ ^ 2)) ≤
      (Metric.ball u (2 * δ)).indicator (fun _ => ENNReal.ofReal (δ ^ (-γ ^ 2))) x +
        ENNReal.ofReal (R ^ (-γ ^ 2)) +
          ∑' n , gmcClippedDyadicIndicator γ R δ u n x := by
  have hpow  := neg_nonpos.mpr (sq_nonneg γ)
  by_cases hdδ : ‖x - u‖ ≤ δ
  · rw [max_eq_right hdδ, Set.indicator_of_mem (by
        grind [Metric.mem_ball, dist_eq_norm])]
    exact (le_add_of_nonneg_right  zero_le ).trans (le_add_of_nonneg_right  zero_le )
  · by_cases hdR : R ≤ ‖x - u‖
    · exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR (hdR.trans (by simp)) hpow)).trans ((le_add_of_nonneg_left  zero_le ).trans
        (le_add_of_nonneg_right  zero_le ))
    · obtain ⟨n, hlo, hhi⟩ := exists_dyadic_shell_index (by linarith) (lt_of_not_ge hdR)
      exact ((show ENNReal.ofReal _ ≤
          gmcClippedDyadicIndicator .. by
          rw [gmcClippedDyadicIndicator, ite_eq_left ((le_of_not_ge hdδ).trans hhi.le : δ ≤ gmcDyadicRadius ..), Set.indicator_of_mem (by grind [gmcDyadicRadius, Metric.mem_ball, dist_eq_norm])]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
                              (show 0 < R / (2 : ℝ) ^ (n + 1) by positivity)
                              (hlo.trans (by simp)) hpow)).trans (ENNReal.le_tsum (f := fun k : ℕ => gmcClippedDyadicIndicator γ R δ u k x) n)).trans (le_add_of_nonneg_left  zero_le )

variable {Ω : Type*} (μ : Measure ℂ) [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) (γ : ℝ) {Xc : Ω → ℂ → ℝ → ℝ} (q : ℝ) (hXc : IsCircleAverage P X Xc)
  {δ R : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hR : 0 < R) {t : ℝ} (hRsmall : R ≤ 1 / 8) (u : ℂ) (n : ℕ)
  (O : Set ℂ)

/-- Integrating one active indicator gives exactly its actual dyadic ball mass. -/
theorem lintegral_gmcClippedDyadicIndicator :
     ∫⁻ x, gmcClippedDyadicIndicator γ R δ u n x ∂μ  =
      gmcClippedDyadicTerm μ γ R δ u n := by
  unfold gmcClippedDyadicIndicator gmcClippedDyadicTerm
  split_ifs
  · exact lintegral_indicator_const Metric.isOpen_ball.measurableSet _
  simp

include hR in
/-- The actual clipped insertion mass is bounded by the inner disk, bounded outer piece,
and active dyadic ball masses. In particular, the cutoff is never silently discarded. -/
theorem gmc_clipped_mass_le_dyadic (hδ : 0 < δ) :
     ∫⁻ x in O, ENNReal.ofReal ( max ‖x - u‖ δ  ^ (-γ ^ 2)) ∂μ  ≤
      ENNReal.ofReal (δ ^ (-γ ^ 2)) * μ (Metric.ball u (2 * δ)) +
        ENNReal.ofReal (R ^ (-γ ^ 2)) * μ O +
          ∑' n , gmcClippedDyadicTerm μ γ R δ u n := by
  have hinner : Measurable ((Metric.ball u (2 * δ)).indicator
      fun _ => ENNReal.ofReal (δ ^ (-γ ^ 2))) :=
    measurable_const.indicator Metric.isOpen_ball.measurableSet
  calc
    _ ≤ ENNReal.ofReal (δ ^ (-γ ^ 2)) * (μ.restrict O) (Metric.ball u (2 * δ)) +
        ENNReal.ofReal (R ^ (-γ ^ 2)) * μ O +
          ∑' n , gmcClippedDyadicTerm (μ.restrict O) γ R δ u n := (lintegral_mono (gmc_clipped_kernel_le_dyadic γ R δ hR hδ u)).trans_eq (by
          let f  := (Metric.ball u (2 * δ)).indicator
            fun _ => ENNReal.ofReal (δ ^ (-γ ^ 2))
          let g : ℂ → ℝ≥0∞ := fun _ => ENNReal.ofReal (R ^ (-γ ^ 2))
          change (∫⁻ x, ((f + g) + (fun x => ∑' n , gmcClippedDyadicIndicator γ R δ u n x)) x ∂_) = _
          simp
          have hfg : AEMeasurable (fun x => f x + g x) (μ.restrict O) :=
            (hinner.add measurable_const).aemeasurable
          have hf : AEMeasurable f (μ.restrict O) := hinner.aemeasurable
          rw [lintegral_add_left' hfg, lintegral_add_left' hf,
            show f = (Metric.ball u _).indicator
              _ by rfl,
            show g = (fun _ => ENNReal.ofReal _) by rfl,
            lintegral_indicator_const Metric.isOpen_ball.measurableSet,
            lintegral_const, Measure.restrict_apply_univ, lintegral_tsum fun n => (show Measurable _ by
              unfold gmcClippedDyadicIndicator
              split_ifs
              · exact measurable_const.indicator Metric.isOpen_ball.measurableSet
              fun_prop).aemeasurable]
          simp_rw [lintegral_gmcClippedDyadicIndicator])
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)) le_rfl)
      (ENNReal.tsum_le_tsum (by
      grind [gmcClippedDyadicTerm, mul_le_mul', Measure.restrict_apply_le]))

include hX hXc hq hq1

/-- The finite-cutoff starting range needs only the exact first moment, at every cutoff. -/
theorem regularizedGMC_subunit_moment_uniform (r : ℝ) (hO : MeasurableSet O) :
    gmcMassMoment P (regularizedGMC P Xc γ r) O q ≤ 1 + gmcReferenceMeasure O := by
  let _ := hX.1
  have hp (v : ℝ≥0∞) : v ^ q ≤ 1 + v := by
    by_cases hv : v ≤ 1
    · have h := ENNReal.rpow_le_rpow hv hq
      rw [ENNReal.one_rpow] at h
      exact h.trans (le_add_of_nonneg_right zero_le)
    · have h := ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hv) hq1
      rw [ENNReal.rpow_one] at h
      exact h.trans (le_add_of_nonneg_left zero_le)
  exact (lintegral_mono fun ω => hp _).trans_eq (by
          simp [regularizedGMC_lintegral_eq_reference γ hX hXc r hO])

include hR hRsmall

/-- Fine-cutoff ball moments in the starting subunit range carry the exact sharp scaling
exponent. The rescaled cutoff is allowed to be coarse and uses only its proved first moment. -/
theorem regularizedGMC_local_subunit_ball_moment_scale_upper {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hcut : Real.exp (-t) ≤ s) {z : ℂ} (hz : ‖z‖ ≤ R) :
    gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball z s) q ≤
      ENNReal.ofReal ((s / R) ^ (2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2)) *
        (1 + gmcReferenceMeasure (Metric.ball 0 R)) := by
  rw [regularizedGMC_local_ball_moment_scale hX γ hXc hR q z hs hsR (by linarith) (by linarith) (by
have hm := mul_le_mul_of_nonneg_right hcut (div_nonneg hR.le hs.le)
have he : s * (R / s) = R := by field_simp
linarith) (by linarith)]
  exact mul_le_mul' le_rfl (regularizedGMC_subunit_moment_uniform hX γ q hXc hq hq1 _ _ Metric.isOpen_ball.measurableSet)

omit hX hXc hq hq1 hRsmall

/-- The dyadic coefficient is an exact geometric progression with exponent `xi-gamma²q`.
This is the scalar cancellation giving the sharp positive-moment threshold. -/
theorem gmc_dyadic_weight_scale_eq_geometric (ξ : ℝ) :
     gmcDyadicRadius R (n + 1)  ^ (-γ ^ 2 * q) *
        ( gmcDyadicRadius R n  / R) ^ ξ =
       R ^ (-γ ^ 2 * q) * 2 ^ (γ ^ 2 * q)  *
        (2 ^ (-(ξ - γ ^ 2 * q))) ^ n := by
  have hn : 0 < gmcDyadicRadius R n := by unfold gmcDyadicRadius; positivity
  have hlog k : Real.log (gmcDyadicRadius R k) = Real.log R - k * Real.log 2 := by
    rw [gmcDyadicRadius, Real.log_div hR.ne' (by positivity), Real.log_pow]
  rw [Real.rpow_def_of_pos (by unfold gmcDyadicRadius; positivity), Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos hR, Real.rpow_def_of_pos (by positivity),
    ← Real.rpow_natCast _ n,
    ← Real.rpow_mul (by positivity),
    Real.rpow_def_of_pos (by positivity),
    hlog, show Real.log (gmcDyadicRadius R n / R) = -n * Real.log 2 by
      simp [Real.log_div hn.ne' hR.ne', hlog], Nat.cast_add, Nat.cast_one, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  ring_nf

omit hR

include hX hXc in
/-- The actual active dyadic term is measurable on every finite-cutoff source space. -/
theorem measurable_regularizedGMC_clipped_dyadic_term :
    Measurable  fun ω => gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω)
      γ R (Real.exp (-t)) u n  := by
  unfold gmcClippedDyadicTerm
  split_ifs
  · exact measurable_const.mul ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
      (regularizedGMC_measurable γ t hX hXc))
  fun_prop

/-- The dyadic ratio is strictly below one at precisely the subcritical next order. -/
theorem gmc_clipped_dyadic_ratio_lt_one (hγ : 0 < γ) (hq : 0 < q) (hcrit : q + 1 < 4 / γ ^ 2) :
    ENNReal.ofReal (2 ^ (-( 2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2  - γ ^ 2 * q))) < 1 := by
  have hc  := (lt_div_iff₀ (sq_pos_of_pos hγ)).mp hcrit
  exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith))

include hR hX hXc hq1 hRsmall

/-- The innermost cutoff disk has the same sharp exponent as the dyadic shells. Its
rescaled cutoff is coarse, but its subunit reference moment is already uniformly bounded. -/
theorem regularizedGMC_inner_clipped_subunit_moment_bound (hq : 0 < q) (hcut : 2 * Real.exp (-t) ≤ R) (hu : ‖u‖ ≤ R) :
     ∫⁻ ω, (ENNReal.ofReal ( Real.exp (-t)  ^ (-γ ^ 2)) *
      regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))) ^ q ∂P  ≤
      ENNReal.ofReal (2 ^ (2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2) *
        R ^ (-(2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2)) *
           Real.exp (-t)  ^ ( 2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2  - γ ^ 2 * q)) *
        (1 + gmcReferenceMeasure (Metric.ball 0 R)) := by
  let δ := Real.exp (-t)
  let ξ := 2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2
  have hδ : 0 < δ := Real.exp_pos _
  rw [show  ∫⁻ ω, (ENNReal.ofReal (δ ^ (-γ ^ 2)) *
      regularizedGMC P Xc γ t ω _) ^ q ∂P  =
      ENNReal.ofReal _ *
        gmcMassMoment P _ (Metric.ball u (2 * δ)) q by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hδ _),
        ← Real.rpow_mul hδ.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl]
  have h := mul_le_mul' (le_refl (ENNReal.ofReal (δ ^ (-γ ^ 2 * q)))) (regularizedGMC_local_subunit_ball_moment_scale_upper hX γ q hXc hq.le hq1 hR hRsmall (by positivity) hcut (by linarith) hu)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show δ ^ (-γ ^ 2 * q) * ( 2 * δ  / R) ^ ξ =
      (2 : ℝ) ^ ξ * R ^ (-ξ) * δ ^ (ξ - γ ^ 2 * q) by
      rw [Real.div_rpow (by positivity) hR.le, Real.mul_rpow (by norm_num) hδ.le,
        div_eq_mul_inv, ← Real.rpow_neg hR.le, sub_eq_add_neg, Real.rpow_add hδ]
      ring_nf] at h
  assumption

end DOZZ.Proofs
