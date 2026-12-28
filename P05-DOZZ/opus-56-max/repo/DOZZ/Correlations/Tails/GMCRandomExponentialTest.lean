module

public import DOZZ.GMC.WeightedCutoff.Bound
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Correlations.Tails.ExponentialParameterTest
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.Moments.InversionKernelLaw
import DOZZ.Correlations.Tails.CopiedMultiplierParameter
import DOZZ.Correlations.Tails.ParameterIntegralLimit
public import DOZZ.GMC.Assembly.CircleIntensity
public import DOZZ.GMC.Construction.GMCMeasurableVersion

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
  {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M)

include hX hc hγ hγ2 hM

/-- Hölder combines an envelope moment with the uniform cutoff and limiting GMC
moments. The same finite bound controls every integer cutoff and the actual limit; no
independence between the envelope and the field is assumed. -/
theorem regularized_mass_envelope_uniform {R : ℝ} (hR : 0 ≤ R) {E : Ω → ℝ≥0∞} (hE : AEMeasurable E P) {p q : ℝ} (hpq : p.HolderConjugate q) (hqc : q < 4 / γ^2) (hEp :  ∫⁻ ω, E ω ^ p ∂P  < ⊤) :
    ∃ C , C < ⊤ ∧
      (∀ n : ℕ, ∫⁻ ω, E ω * regularizedGMC P Xc γ n ω (Metric.closedBall 0 R) ∂P ≤ C) ∧
       ∫⁻ ω, E ω * M ω (Metric.closedBall 0 R) ∂P ≤ C  := by
  have hp  := hpq.pos
  have hq  := hpq.symm.pos
  obtain ⟨B, hB, hb⟩ :=  show ∃ C , C < ⊤ ∧ ∀ n : ℕ,  ∫⁻ ω,  regularizedGMC P Xc γ n ω (Metric.closedBall 0 R)  ^ q ∂P  ≤ C by
      have hQ : 0 < Q γ := by unfold Q; positivity
      have heq : 2 / γ * (Q γ - 0) = 4 / γ^2 + 1 := by
        unfold Q
        grind
      obtain ⟨C, hC, hbound⟩ := equatorGFF_GMC_weighted_cutoff_bound     (T := {(0,q)}) (K := {0}) hX hc hγ hγ2 isCompact_singleton (by grind) isCompact_singleton (R+1) (by linarith)
      refine ⟨ENNReal.ofReal (C * (R+1) ^ (γ*Q γ*q - γ^2*q^2/2)),
        ENNReal.ofReal_lt_top, fun n => ?_⟩
      have hb := hbound _ (Set.mem_singleton _) 0 (Set.mem_singleton _)
        _ _ (Real.exp_pos _) (by
          have he : Real.exp (-n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith) le_rfl
      have hmass ω : cutoffWeightedGmcBallMass P Xc γ 0 0 (R+1)
          (Real.exp (-n)) ω = regularizedGMC P Xc γ n ω (Metric.ball 0 (R+1)) := by
        simp [cutoffWeightedGmcBallMass]
      simp only [hmass, sub_zero] at hb
      refine (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono ?_) hpq.symm.pos.le).trans hb
      exact Metric.closedBall_subset_ball (by linarith) 
  let A  := (∫⁻ ω, E ω ^ p ∂P) ^ (1/p)
  let D  := gmcMassMoment P M (Metric.closedBall 0 R) q
  have hA : A < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hEp.ne
  refine ⟨A * B ^ (1/q) + A * D ^ (1/q), ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hA (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB.ne),
    ENNReal.mul_lt_top hA (ENNReal.rpow_lt_top_of_nonneg (by positivity) (gmc_bounded_moment_lt_top (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM q hqc Metric.isBounded_closedBall hpq.symm.nonneg).ne : D ^ (1/q) < ⊤)⟩, ?_, (ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hE (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
                                                                                                                                         _ Metric.isClosed_closedBall.measurableSet)).trans (le_add_left le_rfl)⟩
  · intro n
    exact ((ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hE ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
                                                          (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ n hX hc)).aemeasurable).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hb n)
      (by positivity)))).trans (le_add_right le_rfl)

/-- The actual integer-cutoff GMC converges against a compact exponential test whose
parameter can depend on the same field. Exponential moments of the parameter, combined
with the cutoff moments, give the mixed approximation estimate. -/
theorem gmc_correlated_exponential_test_limit (f c : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f) {θ : Ω → ℝ} (hθ : Measurable θ) (hθexp : ∀ l , (∫⁻ ω, ENNReal.ofReal (Real.exp (l*|θ ω|)) ∂P) < ⊤) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ x, f x * Real.exp (c x * θ ω) ∂regularizedGMC P Xc γ n ω)
      atTop (fun ω => ∫ x, f x * Real.exp (c x * θ ω) ∂M ω) := by
  let  := hX.1
  obtain ⟨q, hq1, hqc⟩ := exists_between ((lt_div_iff₀ (by positivity)).mpr (by nlinarith) : 1 < 4 / γ^2)
  let p := Real.conjExponent q
  have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq1).symm
  let Lcoef (t : ℝ) := ‖f‖ * ‖c‖ * Real.exp (‖c‖ * (|t|+1))
  let E (ω : Ω) := ENNReal.ofReal (Lcoef (θ ω))
  obtain ⟨R, hRs⟩ : ∃ R , tsupport _ ⊆ Metric.closedBall _ R :=
    hfc.isBounded.subset_closedBall 0
  let R' := max R 0
  let K := Metric.closedBall (0 : ℂ) R'
  have hFK (t : ℝ) : _ ⊆ K :=
    (show tsupport (exponentialParameterTest f c t : _) ⊆ tsupport _ from tsupport_mul_subset_left).trans
      (hRs.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  obtain ⟨C, hC, hcut, hlim⟩ := regularized_mass_envelope_uniform (P := P) (X := X) (Xc := Xc) (γ := γ) (R := R') (M := M) (E := E) (p := p) (q := q) hX hc hγ hγ2 hM (by positivity) (by fun_prop) hpq hqc (by
      let B  := ‖f‖ * ‖c‖ * Real.exp ‖c‖
      have heq ω : E ω ^ p = ENNReal.ofReal B ^ p *
          ENNReal.ofReal (Real.exp ((p*‖c‖)*|θ ω|)) := by
        change ENNReal.ofReal _ ^ p = _
        rw [show Lcoef _ = B * Real.exp (‖c‖ * |θ ω|) by
            grind [mul_add, Real.exp_add], ENNReal.ofReal_mul (by positivity),
          ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        ring_nf
      simp_rw [heq]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hpq.pos.le ENNReal.ofReal_ne_top).ne]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpq.pos.le ENNReal.ofReal_ne_top)
        (hθexp _))
  obtain ⟨M', hM'm, hM'f, hM'e⟩ := equatorGFF_GMC_measurable_version     hX hγ hγ2 hM
  have hversions (n : ℕ) := exists_everywhere_finite_measure_version P (regularizedGMC_measurable    γ n hX hc) (regularizedGMC_finite_ae P X hX Xc hc ..)
  choose N hNm hNf hNe using hversions
  have hNmK (n : ℕ) ω : N n ω K < ⊤ := by
    norm_num
  have hM'mK ω : M' ω K < ⊤ := by
    norm_num
  have hconv (t : ℝ) : TendstoInMeasure P
      (fun n ω => ∫ x, exponentialParameterTest f c t x ∂N n ω)
      atTop (fun ω => ∫ x, exponentialParameterTest f c t x ∂M' ω) := by
    have hleft (n : ℕ) : (fun ω => ∫ x, exponentialParameterTest f c t x
        ∂regularizedGMC P Xc γ n ω) =ᵐ[P]
        fun ω => ∫ x, exponentialParameterTest f c t x ∂N n ω := by
      filter_upwards [hNe n] with ω hω
      grind
    have hright : (fun ω => ∫ x, exponentialParameterTest f c t x ∂M ω) =ᵐ[P]
        fun ω => ∫ x, exponentialParameterTest f c t x ∂M' ω := by
      filter_upwards [hM'e] with ω hω
      grind
    exact (((DOZZ.Assembly.isGMCOf_tendstoInMeasure    (M := M) hX hc γ hM _).comp tendsto_natCast_atTop_atTop).congr_left hleft).congr_right hright
  have hcut' (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (Lcoef (θ ω)) * N n ω K ∂P) ≤ C := by
    have heq : (fun ω => ENNReal.ofReal (Lcoef (θ ω)) * N n ω K) =ᵐ[P]
        fun ω => E ω * regularizedGMC P Xc γ n ω K := by
      filter_upwards [hNe n] with ω hω
      grind
    rw [lintegral_congr_ae heq]
    exact hcut n
  have h := tendstoInMeasure_parameter_integral       P hθ hC.ne hNm hM'm (isCompact_closedBall ..) hNmK hM'mK ((f.continuous.measurable.comp measurable_snd).mul
         (by fun_prop)) hFK hconv (fun t => by positivity) (fun t u htu x _ => (by
      have hi := exp_parameter_increment    (c x) 0 (norm_nonneg _) (by exact c.norm_coe_le_norm x) htu
      change |f x * Real.exp _ - f x * Real.exp _| ≤ _
      rw [← mul_sub, abs_mul]
      simp at hi
      exact (mul_le_mul (by exact f.norm_coe_le_norm x)
        hi (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring))) hcut' (by
      have heq : (fun ω => ENNReal.ofReal (Lcoef (θ ω)) * M' ω K) =ᵐ[P]
          fun ω => E ω * M ω K := by
        filter_upwards [hM'e] with ω hω
        grind
      rw [lintegral_congr_ae heq]
      assumption)
  have hleft n : (fun ω => ∫ x, exponentialParameterTest f c (θ ω) x ∂N n ω) =ᵐ[P]
      fun ω => ∫ x, f x * Real.exp (c x * θ ω) ∂regularizedGMC P Xc γ n ω := by
    filter_upwards [hNe n] with ω hω
    rw [hω]
    rfl
  exact (h.congr_left hleft).congr_right (by
      filter_upwards [hM'e] with ω hω
      rw [hω]
      rfl)

end DOZZ.Proofs
