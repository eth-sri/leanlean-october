module

public import DOZZ.Complex.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.MeanInequalities
public import DOZZ.Complex.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DOZZ.Complex.Identity
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex ProbabilityTheory
open scoped Real

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} {L : Ω → Fin N → ℝ} {A : Ω → ℝ}
  (hL : HasGaussianLaw L P) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω) {pstar : ℝ} (s₀ : ℂ)
  (hinv : ∀ q : ℝ, 0 < q → Integrable (fun ω => A ω ^ (-q)) P) (sL : (Fin N → ℂ) →L[ℂ] ℂ) {K : ℝ}
  (hmom : ∀ p : ℝ, 0 ≤ p → p < pstar → Integrable (fun ω => A ω ^ p) P) (hK : 0 ≤ K) {t : ℝ}
  (ht : t < pstar)

include hL

/-- The sum of coordinate absolute values is measurable. -/
theorem aemeasurable_gaussian_coordinate_sum :
    AEMeasurable (fun ω => ∑ i, |L ω i|) P := by
  have hcoord i : AEMeasurable (fun ω => |L ω i|) P := by
    have hi  :=
      (measurable_pi_apply i).comp_aemeasurable hL.aemeasurable
    fun_prop
  fun_prop

include hA hpos hinv hmom hK ht

/-- Young's inequality proves correlated Gaussian/mass integrability below the threshold. -/
theorem integrable_gaussian_exp_mass_power :
    Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t) P := by
  obtain ⟨p, hp, hpt⟩ := (show ∃ p , 1 < p ∧ p * t < pstar by
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp ((continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
                                                      (isOpen_Iio.mem_nhds (show (1 : ℝ) * t ∈ Iio pstar by grind)))
      refine ⟨1 + ε / 2, by linarith, hb ?_⟩
      grind [Metric.mem_ball, Real.dist_eq])
  have hpq := Real.HolderConjugate.conjExponent hp
  apply (((show Integrable (fun ω => A ω ^ (p * t)) P by
      by_cases h : 0 ≤ (p * t)
      · fun_prop
      · simpa using hinv (-(p * t)) (by linarith)).div_const p).add ((show Integrable _ P by
      apply (show Integrable _ P by
          let _ := hL.isGaussian_map
          obtain ⟨C, hC, hint⟩ := IsGaussian.exists_integrable_exp_sq (P.map L)
          have hgauss : Integrable (fun ω => Real.exp (C * ‖L ω‖ ^ 2)) P :=
            (integrable_map_measure (by fun_prop) hL.aemeasurable).mp hint
          apply (hgauss.const_mul _).mono'
            ((hL.aemeasurable.norm.const_mul ((K * Real.conjExponent p) * N)).exp.aestronglyMeasurable)
          exact Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hden : 0 < 4 * C := by positivity
            apply (mul_le_mul_iff_right₀ hden).mp
            have heq : (4 * C) * (((K * Real.conjExponent p) * N) ^ 2 / (4 * C) + C * ‖L ω‖ ^ 2) =
                ((K * Real.conjExponent p) * N) ^ 2 + 4 * C ^ 2 * ‖L ω‖ ^ 2 := by field_simp
            rw [heq]
            have hs' : 0 ≤ (2 * C * ‖L ω‖ - ((K * Real.conjExponent p) * N)) ^ 2 := sq_nonneg _
            nlinarith).mono'
         ((aemeasurable_gaussian_coordinate_sum hL).const_mul (K * Real.conjExponent p)).exp.aestronglyMeasurable 
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => by
                                                    exact norm_le_pi_norm (L ω) i).trans_eq (by simp)) (mul_nonneg hK hpq.symm.nonneg)).div_const (Real.conjExponent p))).mono'
     (((aemeasurable_gaussian_coordinate_sum hL).const_mul K).exp.mul
      (hA.pow_const t)).aestronglyMeasurable 
  filter_upwards [hpos] with ω hω
  change ‖Real.exp _ * A ω ^ t‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := Real.young_inequality_of_nonneg (Real.rpow_pos_of_pos hω t).le
    (Real.exp_pos (K * ∑ i, |L ω i|)).le hpq
  rw [← Real.rpow_mul hω.le, ← Real.exp_mul] at h
  change Real.exp _ * A ω ^ t ≤
    A ω ^ (p * t) / p + Real.exp _ / Real.conjExponent p
  grind [mul_comm]

/-- The full first-derivative envelope for a single mass power. -/
theorem integrable_gaussian_mass_envelope_power :
    Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t *
      (1 + ∑ i, |L ω i| + |Real.log (A ω)|)) P := by
  convert  ((integrable_gaussian_exp_mass_power hL hA hpos hinv hmom hK ht).add
   (show Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t *  ∑ i, |L ω i| ) P by
      apply (integrable_gaussian_exp_mass_power (K := K + 1) hL hA hpos hinv hmom (by positivity) ht).mono' ?_ ?_
      · exact ((((aemeasurable_gaussian_coordinate_sum hL).const_mul K).exp.mul
          (hA.pow_const t)).mul (aemeasurable_gaussian_coordinate_sum hL)).aestronglyMeasurable
      · filter_upwards [hpos] with ω hω
        change ‖Real.exp _ * A ω ^ t * (∑ i, |L ..|)‖ ≤
          Real.exp _ * A ω ^ t
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul, Real.exp_add]
        convert mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hω t).le) using 1
        ring)).add
   (show Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t * |Real.log (A ω)|) P by
      let δ := (pstar - t) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr ht)
      have hminus : t - δ < pstar := by linarith
      apply (((integrable_gaussian_exp_mass_power (t := t + δ) hL hA hpos hinv hmom hK (by grind)).add
    (integrable_gaussian_exp_mass_power hL hA hpos hinv hmom hK hminus)).const_mul δ⁻¹).mono' ?_ ?_
      · exact ((((aemeasurable_gaussian_coordinate_sum hL).const_mul K).exp.mul
          (hA.pow_const t)).mul (by
    fun_prop)).aestronglyMeasurable
      · filter_upwards [hpos] with ω hω
        change ‖Real.exp _ * A ω ^ t * |Real.log _|‖ ≤
          δ⁻¹ * (Real.exp _ * A ω ^ (t + δ) +
            Real.exp _ * A ω ^ (t - δ))
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h := mul_le_mul_of_nonneg_left (by
            have hb : Real.exp (δ * |Real.log (A ω)|) ≤  A ω  ^ δ +  A ω  ^ (-δ) := by
              rw [Real.rpow_def_of_pos hω, Real.rpow_def_of_pos hω]
              by_cases hlog : 0 ≤ Real.log (A ω)
              · rw [abs_of_nonneg hlog, mul_comm δ]
                apply le_add_of_nonneg_right <;> positivity
              · rw [abs_of_neg (lt_of_not_ge hlog), show δ * -Real.log (A ω) = Real.log (A ω) * -δ by ring]
                apply le_add_of_nonneg_left <;> positivity
            simpa only [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] using  mul_le_mul_of_nonneg_left (((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans hb) (inv_nonneg.mpr hδ.le))
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hω t).le)
        rw [Real.rpow_add hω, sub_eq_add_neg, Real.rpow_add hω]
        linarith)  using 1
  ext ω
  simp
  ring

omit ht

/-- The correlated Gaussian/mass/logarithm envelope that dominates the random exponential and
its first derivative. -/
theorem integrable_gaussian_mass_envelope {u v : ℝ} (huv : u ≤ v) (hv : v < pstar) :
    Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * (A ω ^ u + A ω ^ v) *
      (1 + ∑ i, |L ω i| + |Real.log (A ω)|)) P := by
  convert  (integrable_gaussian_mass_envelope_power hL hA hpos hinv hmom hK (huv.trans_lt hv)).add
   (integrable_gaussian_mass_envelope_power hL hA hpos hinv hmom hK hv)  using 1
  ext ω
  simp
  ring

omit hL hA hpos hinv hmom hK

/-- The random linear form in the charge exponential. -/
def chargeLinear {N : ℕ} (l : Fin N → ℝ) (a : ℝ)
    (sL : (Fin N → ℂ) →L[ℂ] ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  (∑ i, (l i : ℂ) • (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ)) - (a : ℂ) • sL

/-- The actual random charge kernel. -/
def chargeKernel {N : ℕ} (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ)
    (l : Fin N → ℝ) (A : ℝ) (z : Fin N → ℂ) : ℂ :=
  exp (∑ i, z i * (l i : ℂ)) * (A : ℂ) ^ (-(s₀ + sL z))

/-- The norm of a positive real base to a complex power is its real power. -/
theorem norm_cpow_positive {A : ℝ} (hA : 0 < A) (s : ℂ) :
    ‖(A : ℂ) ^ s‖ = A ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos hA s

/-- A uniform bound for the charge kernel on a parameter neighborhood. -/
theorem norm_chargeKernel_le {N : ℕ} {s₀ : ℂ} {sL : (Fin N → ℂ) →L[ℂ] ℂ} (l : Fin N → ℝ) {A : ℝ} (hA : 0 < A) {z : Fin N → ℂ} {K u v : ℝ} (hK : ‖z‖ ≤ K) (hu : u ≤ -(s₀ + sL z).re) (hv : -(s₀ + sL z).re ≤ v) :
    ‖chargeKernel s₀ sL l A z‖ ≤ Real.exp (K * ∑ i, |l i|) * (A ^ u + A ^ v) := by
  rw [chargeKernel, norm_mul, norm_cpow_positive hA, neg_re]
  exact mul_le_mul (by
      rw [norm_exp, Finset.mul_sum]
      apply Real.exp_le_exp.mpr
      change Complex.reCLM _ ≤ _
      rw [map_sum]
      apply Finset.sum_le_sum
      intro i _
      have hre : _ ≤ ‖z i * (l i)‖ := re_le_norm _
      rw [norm_mul, norm_real] at hre
      exact hre.trans (mul_le_mul_of_nonneg_right ((norm_le_pi_norm ..).trans hK) (abs_nonneg _)))
    (by
      by_cases h : 1 ≤ A
      · exact (Real.rpow_le_rpow_of_exponent_le h hv).trans
          (le_add_of_nonneg_left (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_ge hA (le_of_not_ge h) hu).trans
          (le_add_of_nonneg_right (by positivity))) (by positivity) (by positivity)

/-- The charge kernel is strongly measurable under the exact AE hypotheses. -/
theorem aestronglyMeasurable_chargeKernel {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω)
    (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ) (z : Fin N → ℂ) :
    AEStronglyMeasurable (fun ω => chargeKernel s₀ sL (L ω) (A ω) z) P := by
  apply (Complex.continuous_exp.measurable.comp_aemeasurable
((Finset.aemeasurable_fun_sum Finset.univ fun i _ => ((fun i =>
Complex.continuous_ofReal.measurable.comp_aemeasurable
((measurable_pi_apply i).comp_aemeasurable hL.aemeasurable)) i).const_mul (z i)).sub ((Complex.continuous_ofReal.measurable.comp_aemeasurable hA.log).const_mul (s₀ + sL z)))).aestronglyMeasurable.congr
  filter_upwards [hpos] with ω hω
  change exp ( ∑ i, _ * (L .. : ℂ)  - _ * (Real.log _ : ℂ)) = _
  rw [chargeKernel, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hω.ne'), ← ofReal_log hω.le, ← exp_add]
  ring_nf

include hL hA hpos hinv hmom

/-- Pointwise charge integrability follows from the strict moment margin. -/
theorem integrable_chargeKernel {z : Fin N → ℂ} (hz : -(s₀ + sL z).re < pstar) :
    Integrable (fun ω => chargeKernel s₀ sL (L ω) (A ω) z) P := by
  apply ((integrable_gaussian_exp_mass_power (P := P) (L := L) (A := A) (pstar := pstar) (K := ‖z‖) (t := -(s₀ + sL z).re) hL hA hpos hinv hmom (norm_nonneg _) hz).const_mul 2).mono' (aestronglyMeasurable_chargeKernel P L hL A hA hpos ..)
  filter_upwards [hpos] with ω hω
  have hb := norm_chargeKernel_le (s₀ := s₀) (sL := sL) (A := A ω) (z := z) (K := ‖z‖) (u := -(s₀ + sL z).re) (v := -(s₀ + sL z).re) (L ω) hω le_rfl le_rfl le_rfl
  linarith

omit hL

/-- Proof of `DOZZ.differentiableOn_gaussian_charge_moment`: the Gaussian charge moment, allowing
correlation with the positive mass. -/
theorem differentiableOn_gaussian_charge_moment [IsProbabilityMeasure P] {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hL : ProbabilityTheory.HasGaussianLaw L P) (hpstar : 0 < pstar) (c : (Fin N → ℂ) → ℂ) (hc : DifferentiableOn ℂ c U) :
    (∀ z ∈ {z ∈ U | -(s₀ + sL z).re < pstar},
      Integrable (fun ω => Complex.exp (c z + ∑ i, z i *  L ω i ) *
         A ω  ^ (-(s₀ + sL z))) P) ∧
    DifferentiableOn ℂ
      (fun z => ∫ ω, Complex.exp (c z + ∑ i, z i *  L ω i ) *
         A ω  ^ (-(s₀ + sL z)) ∂P)
      {z ∈ U | -(s₀ + sL z).re < pstar} := by
  constructor
  · intro z hz
    convert  (integrable_chargeKernel hL hA hpos s₀ hinv sL hmom hz.2).const_mul
     (exp (c z))  using 1
    ext ω
    grind [chargeKernel, exp_add]
  · rw [funext (show ∀ (z : Fin N → ℂ), (∫ ω, exp _ * (A ω) ^ (-(s₀ + sL z)) ∂P) = exp (c z) * ∫ ω, chargeKernel s₀ sL (L ω) (A ω) z ∂P by
        simp [← integral_const_mul, chargeKernel, exp_add, mul_assoc])]
    exact (hc.mono fun _ hz => hz.1).cexp.mul (by
        intro a ha
        let t := -(s₀ + sL a).re
        let δ := (pstar - t) / 2
        let u := t - δ
        let v := t + δ
        let K := ‖a‖ + 1
        have hδ : 0 < δ := half_pos (sub_pos.mpr ha.2)
        obtain ⟨R, hR, _, hsub⟩ := exists_closed_polydisc_subset_open a (U ∩ (fun z => -(s₀ + sL z).re) ⁻¹' Ioo u v ∩ (fun z => ‖z‖) ⁻¹' Iio K) ((hU.inter (isOpen_Ioo.preimage (by fun_prop))).inter
                                                     (isOpen_Iio.preimage continuous_norm)) ⟨⟨ha.1, by grind⟩,
                                                            by grind⟩
        exact ((show DifferentiableOn ℂ _ _ by
            have hK : 0 ≤ K := (by positivity)
            have huv : u ≤ v := (by linarith)
            have hv : v < pstar := (by grind)
            have hparam : ∀ z ∈ complexPolydisc a R, ‖z‖ ≤ K ∧ u ≤ -(s₀ + sL z).re ∧ -(s₀ + sL z).re ≤ v := fun z hz => ⟨(hsub hz).2.le, (hsub hz).1.2.1.le, (hsub hz).1.2.2.le⟩
            let F z ω := chargeKernel s₀ sL (L ω) (A ω) z
            have hmeas  :=
              aestronglyMeasurable_chargeKernel P L hL A hA hpos s₀ sL
            exact (differentiableOn_integral_polydisc a hR _ (fun z _ => hmeas z) (fun z _ => (fun z =>
          (hmeas z).smul (show AEStronglyMeasurable (fun ω => chargeLinear (L ω) (Real.log (A ω)) sL) P from (Finset.aestronglyMeasurable_fun_sum Finset.univ
                      fun i _ => ((fun i =>
                  (Complex.continuous_ofReal.measurable.comp_aemeasurable
                  ((measurable_pi_apply i).comp_aemeasurable hL.aemeasurable)).aestronglyMeasurable) i).smul aestronglyMeasurable_const).sub
                        ((Complex.continuous_ofReal.measurable.comp_aemeasurable hA.log).aestronglyMeasurable.smul aestronglyMeasurable_const))) z) (integrable_chargeKernel hL hA hpos s₀ hinv sL hmom (by linarith)) ((integrable_gaussian_mass_envelope hL hA hpos hinv hmom hK huv hv).const_mul _) (by
                filter_upwards [hpos] with ω hω
                intro z hz
                show ‖chargeKernel .. • chargeLinear ..‖ ≤ (1 + ‖sL‖) * (Real.exp (K * ∑ i, |(L ω) i|) * ((A ω) ^ u + (A ω) ^ v) * (1 + ∑ i, |(L ω) i| + |Real.log (A ω)|))
                rw [norm_smul]
                have hs :  ∑ i, |(L ω) i|  + ‖sL‖ * |Real.log (A ω)| ≤
                    (1 + ‖sL‖) * (1 + ∑ i, |(L ω) i| + |Real.log (A ω)|) := by
                  have hsum : 0 ≤ ∑ i, |(L ω) i| := Finset.sum_nonneg fun i _ => abs_nonneg _
                  nlinarith [norm_nonneg sL, abs_nonneg (Real.log (A ω))]
                have h := mul_le_mul (norm_chargeKernel_le (L ω) hω (hparam z hz).1 (hparam z hz).2.1 (hparam z hz).2.2)
                  ((show ‖chargeLinear (L ω) (Real.log (A ω)) sL‖ ≤ (∑ i, |(L ω) i|) + ‖sL‖ * |(Real.log (A ω))| by
                    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
                    · refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
                      rw [norm_smul, norm_real]
                      exact (mul_le_mul_of_nonneg_left (norm_coordinate_proj_le_one i) (abs_nonneg _)).trans_eq
                        (mul_one _)
                    simp [norm_smul, mul_comm]).trans hs) (norm_nonneg _) (by positivity)
                linarith) (by
                filter_upwards [hpos] with ω hω
                intro z _
                show HasFDerivAt (chargeKernel s₀ sL (L ω) (A ω)) (chargeKernel .. • chargeLinear ..) z
                rw [funext (show ∀ (z : Fin N → ℂ), chargeKernel s₀ sL (L ω) (A ω) z = exp (chargeLinear (L ω) (Real.log (A ω)) sL z - s₀ * (Real.log (A ω) : ℂ)) by
                    intro z
                    rw [chargeKernel, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hω.ne'), ← ofReal_log hω.le,
                      ← exp_add, show ∀ (l : Fin N → ℝ) (a : ℝ) (sL : (Fin N → ℂ) →L[ℂ] ℂ) (z : Fin N → ℂ), chargeLinear l a sL z = (∑ i, z i * (l i : ℂ)) - sL z * (a : ℂ) by
                        grind [chargeLinear, ContinuousLinearMap.proj_apply, smul_eq_mul]]
                    ring_nf)]
                exact ((chargeLinear ..).hasFDerivAt.sub_const _).cexp)).1).differentiableAt ((isOpen_complexPolydisc (R := R) a).mem_nhds
          (mem_complexPolydisc_center a hR))).differentiableWithinAt)

end DOZZ.Proofs
