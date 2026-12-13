/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Complex.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.MeanInequalities
public import DOZZ.Complex.Weierstrass

/-! # Holomorphic Gaussian charge moments -/

@[expose] public section

open MeasureTheory Filter Topology Set Complex ProbabilityTheory
open scoped Real

namespace DOZZ.Proofs

private theorem integrable_gaussian_exp_mass_power {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω) (pstar : ℝ)
    (hinv : ∀ q : ℝ, 0 < q → Integrable (fun ω => A ω ^ (-q)) P)
    (hmom : ∀ p : ℝ, 0 ≤ p → p < pstar → Integrable (fun ω => A ω ^ p) P)
    (K : ℝ) (hK : 0 ≤ K) (t : ℝ) (ht : t < pstar) :
    Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t) P := by
  have hsum_m : AEMeasurable (fun ω => ∑ i, |L ω i|) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ => by
      simpa [Real.norm_eq_abs] using ((measurable_pi_apply i).comp_aemeasurable hL.aemeasurable).norm
  have ⟨p, hp, hpt⟩ : ∃ p : ℝ, 1 < p ∧ p * t < pstar := by
    have hn : {p : ℝ | p * t < pstar} ∈ 𝓝 1 :=
      (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by simpa using ht))
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hn
    exact ⟨1 + ε / 2, by linarith, hb (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; exact half_lt_self hε)⟩
  have hpq := Real.HolderConjugate.conjExponent hp
  have hmass : Integrable (fun ω => A ω ^ (p * t)) P := by
    by_cases h : 0 ≤ p * t
    · exact hmom _ h hpt
    · simpa only [neg_neg] using hinv (-(p * t)) (neg_pos.2 (lt_of_not_ge h))
  let _ := hL.isGaussian_map
  obtain ⟨C, hC, hint⟩ := IsGaussian.exists_integrable_exp_sq (P.map L)
  have hgauss_sq : Integrable (fun ω => Real.exp (C * ‖L ω‖ ^ 2)) P :=
    (integrable_map_measure (by fun_prop) hL.aemeasurable).1 hint
  set K' : ℝ := K * Real.conjExponent p
  have hK' : 0 ≤ K' := mul_nonneg hK hpq.symm.nonneg
  have hgauss : Integrable (fun ω => Real.exp (K' * ∑ i, |L ω i|)) P :=
    (hgauss_sq.const_mul (Real.exp ((K' * N) ^ 2 / (4 * C)))).mono'
      ((hsum_m.const_mul K').exp.aestronglyMeasurable) <| Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
        apply Real.exp_le_exp.2
        have hs : ∑ i, |L ω i| ≤ (N : ℝ) * ‖L ω‖ :=
          (Finset.sum_le_sum fun i _ => by simpa [Real.norm_eq_abs] using norm_le_pi_norm (L ω) i).trans_eq (by simp)
        have h1 : K' * ∑ i, |L ω i| ≤ (K' * N) * ‖L ω‖ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hK'
        have h2 : (K' * N) * ‖L ω‖ ≤ (K' * N) ^ 2 / (4 * C) + C * ‖L ω‖ ^ 2 := by
          have : 0 < 4 * C := by positivity
          rw [← mul_le_mul_iff_right₀ this, show 4 * C * ((K' * N) ^ 2 / (4 * C) + C * ‖L ω‖ ^ 2) =
            (K' * N) ^ 2 + 4 * C ^ 2 * ‖L ω‖ ^ 2 by field_simp]
          nlinarith [sq_nonneg (2 * C * ‖L ω‖ - K' * N)]
        exact h1.trans h2
  refine ((hmass.div_const p).add (hgauss.div_const (Real.conjExponent p))).mono'
    (((hsum_m.const_mul K).exp.mul (hA.pow_const t)).aestronglyMeasurable) ?_
  filter_upwards [hpos] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hω _).le)]
  have hy := Real.young_inequality_of_nonneg (Real.rpow_pos_of_pos hω t).le (Real.exp_pos (K * ∑ i, |L ω i|)).le hpq
  rw [← Real.rpow_mul hω.le, ← Real.exp_mul, mul_comm t p,
    show (K * ∑ i, |L ω i|) * Real.conjExponent p = K' * ∑ i, |L ω i| by dsimp [K']; ring] at hy
  simpa only [Pi.add_apply, mul_comm (A ω ^ t)] using hy

theorem norm_cpow_positive (A : ℝ) (hA : 0 < A) (s : ℂ) :
    ‖(A : ℂ) ^ s‖ = A ^ s.re := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hA.ne'), norm_exp, ← ofReal_log hA.le,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Real.rpow_def_of_pos hA]

private noncomputable def chargeLinear {N : ℕ} (l : Fin N → ℝ) (a : ℝ)
    (sL : (Fin N → ℂ) →L[ℂ] ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  (∑ i, (l i : ℂ) • (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ)) - (a : ℂ) • sL

private noncomputable def chargeKernel {N : ℕ} (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ)
    (l : Fin N → ℝ) (A : ℝ) (z : Fin N → ℂ) : ℂ :=
  exp (∑ i, z i * (l i : ℂ)) * (A : ℂ) ^ (-(s₀ + sL z))

/-- Proof of `DOZZ.differentiableOn_gaussian_charge_moment`: the Gaussian charge moment, allowing
correlation with the positive mass. -/
theorem differentiableOn_gaussian_charge_moment {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set (Fin N → ℂ)) (hU : IsOpen U)
    (L : Ω → Fin N → ℝ) (hL : ProbabilityTheory.HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω)
    (pstar : ℝ) (_hpstar : 0 < pstar)
    (hinv : ∀ q : ℝ, 0 < q → Integrable (fun ω => A ω ^ (-q)) P)
    (hmom : ∀ p : ℝ, 0 ≤ p → p < pstar → Integrable (fun ω => A ω ^ p) P)
    (c : (Fin N → ℂ) → ℂ) (hc : DifferentiableOn ℂ c U)
    (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ) :
    (∀ z ∈ {z ∈ U | -(s₀ + sL z).re < pstar},
      Integrable (fun ω => Complex.exp (c z + ∑ i, z i * (L ω i : ℂ)) *
        (A ω : ℂ) ^ (-(s₀ + sL z))) P) ∧
    DifferentiableOn ℂ
      (fun z => ∫ ω, Complex.exp (c z + ∑ i, z i * (L ω i : ℂ)) *
        (A ω : ℂ) ^ (-(s₀ + sL z)) ∂P)
      {z ∈ U | -(s₀ + sL z).re < pstar} := by
  have hcoord : ∀ i, AEMeasurable (fun ω => (L ω i : ℂ)) P := fun i =>
    Complex.continuous_ofReal.measurable.comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hL.aemeasurable)
  have hsum_m : AEMeasurable (fun ω => ∑ i, |L ω i|) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ => by
      simpa [Real.norm_eq_abs] using ((measurable_pi_apply i).comp_aemeasurable hL.aemeasurable).norm
  have hker_meas : ∀ z, AEStronglyMeasurable (fun ω => chargeKernel s₀ sL (L ω) (A ω) z) P := fun z => by
    have he := Complex.continuous_exp.measurable.comp_aemeasurable
      ((Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hcoord i).const_mul (z i)).sub
        ((Complex.continuous_ofReal.measurable.comp_aemeasurable hA.log).const_mul (s₀ + sL z)))
    refine he.aestronglyMeasurable.congr ?_
    filter_upwards [hpos] with ω hω
    change exp ((∑ i, z i * (L ω i : ℂ)) - (s₀ + sL z) * (Real.log (A ω) : ℂ)) = _
    rw [chargeKernel, cpow_def_of_ne_zero (ofReal_ne_zero.2 hω.ne'), ← ofReal_log hω.le, ← exp_add]; congr 1; ring
  have hker_bd : ∀ l A (hA : 0 < A) z K u v, ‖z‖ ≤ K → u ≤ -(s₀ + sL z).re → -(s₀ + sL z).re ≤ v →
      ‖chargeKernel s₀ sL l A z‖ ≤ Real.exp (K * ∑ i, |l i|) * (A ^ u + A ^ v) := fun l A hA z K u v hK hu hv => by
    rw [chargeKernel, norm_mul, norm_cpow_positive A hA, neg_re]
    refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le
    · rw [norm_exp, Finset.mul_sum]
      apply Real.exp_le_exp.2
      change Complex.reCLM (∑ i, z i * (l i : ℂ)) ≤ _
      rw [map_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hre := re_le_norm (z i * (l i : ℂ))
      rw [norm_mul, norm_real] at hre
      exact hre.trans (mul_le_mul_of_nonneg_right ((norm_le_pi_norm z i).trans hK) (abs_nonneg _))
    · by_cases h : 1 ≤ A
      · exact (Real.rpow_le_rpow_of_exponent_le h hv).trans (le_add_of_nonneg_left (Real.rpow_pos_of_pos hA u).le)
      · exact (Real.rpow_le_rpow_of_exponent_ge hA (le_of_not_ge h) hu).trans (le_add_of_nonneg_right (Real.rpow_pos_of_pos hA v).le)
  have hker_int : ∀ z, -(s₀ + sL z).re < pstar → Integrable (fun ω => chargeKernel s₀ sL (L ω) (A ω) z) P := fun z hz =>
    ((integrable_gaussian_exp_mass_power P L hL A hA hpos pstar hinv hmom ‖z‖ (norm_nonneg _) _ hz).const_mul 2).mono'
      (hker_meas z) <| by
        filter_upwards [hpos] with ω hω
        convert hker_bd (L ω) (A ω) hω z ‖z‖ _ _ le_rfl le_rfl le_rfl using 1; ring
  have henv_pow : ∀ K (hK : 0 ≤ K) t (ht : t < pstar),
      Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t * (1 + ∑ i, |L ω i| + |Real.log (A ω)|)) P := fun K hK t ht => by
    have h1 := integrable_gaussian_exp_mass_power P L hL A hA hpos pstar hinv hmom K hK t ht
    have h2 : Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t * ∑ i, |L ω i|) P :=
      (integrable_gaussian_exp_mass_power P L hL A hA hpos pstar hinv hmom (K + 1) (by positivity) t ht).mono'
        ((((hsum_m.const_mul K).exp.mul (hA.pow_const t)).mul hsum_m).aestronglyMeasurable) <| by
          filter_upwards [hpos] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul, Real.exp_add]
          have hs : (∑ i, |L ω i|) ≤ Real.exp (∑ i, |L ω i|) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
          convert mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hω t).le) using 1; ring
    have h3 : Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t * |Real.log (A ω)|) P := by
      set δ := (pstar - t) / 2
      have hδ : 0 < δ := half_pos (sub_pos.2 ht)
      refine (((integrable_gaussian_exp_mass_power P L hL A hA hpos pstar hinv hmom K hK (t + δ) (by dsimp [δ]; linarith)).add
        (integrable_gaussian_exp_mass_power P L hL A hA hpos pstar hinv hmom K hK (t - δ) (by linarith))).const_mul δ⁻¹).mono'
        ((((hsum_m.const_mul K).exp.mul (hA.pow_const t)).mul (by simpa [Real.norm_eq_abs] using hA.log.norm)).aestronglyMeasurable) ?_
      filter_upwards [hpos] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hlog : |Real.log (A ω)| ≤ δ⁻¹ * (A ω ^ δ + A ω ^ (-δ)) := by
        have hexp : δ * |Real.log (A ω)| ≤ Real.exp (δ * |Real.log (A ω)|) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        have hb : Real.exp (δ * |Real.log (A ω)|) ≤ A ω ^ δ + A ω ^ (-δ) := by
          rw [Real.rpow_def_of_pos hω, Real.rpow_def_of_pos hω]
          by_cases hl : 0 ≤ Real.log (A ω)
          · rw [abs_of_nonneg hl, mul_comm δ]; exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [abs_of_neg (lt_of_not_ge hl), show δ * -Real.log (A ω) = Real.log (A ω) * -δ by ring]
            exact le_add_of_nonneg_left (Real.exp_pos _).le
        simpa [← mul_assoc, inv_mul_cancel₀ hδ.ne'] using mul_le_mul_of_nonneg_left (hexp.trans hb) (inv_nonneg.2 hδ.le)
      have hm := mul_le_mul_of_nonneg_left hlog (mul_nonneg (Real.exp_pos (K * ∑ i, |L ω i|)).le (Real.rpow_pos_of_pos hω t).le)
      simp only [Pi.add_apply]; rw [Real.rpow_add hω, sub_eq_add_neg, Real.rpow_add hω]; convert hm using 1; ring
    convert (h1.add h2).add h3 using 1; ext ω; simp only [Pi.add_apply]; ring
  have hlin_meas : AEStronglyMeasurable (fun ω => chargeLinear (L ω) (Real.log (A ω)) sL) P :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      (hcoord i).aestronglyMeasurable.smul aestronglyMeasurable_const).sub
      ((Complex.continuous_ofReal.measurable.comp_aemeasurable hA.log).aestronglyMeasurable.smul aestronglyMeasurable_const)
  have hcharge : DifferentiableOn ℂ (fun z => ∫ ω, chargeKernel s₀ sL (L ω) (A ω) z ∂P)
      {z ∈ U | -(s₀ + sL z).re < pstar} := fun a ha => by
    set t := -(s₀ + sL a).re; set δ := (pstar - t) / 2; set u := t - δ; set v := t + δ; set K := ‖a‖ + 1
    have ht : t < pstar := ha.2
    have hδ : 0 < δ := half_pos (sub_pos.2 ht)
    have hW : IsOpen (U ∩ (fun z => -(s₀ + sL z).re) ⁻¹' Ioo u v ∩ (fun z => ‖z‖) ⁻¹' Iio K) :=
      (hU.inter (isOpen_Ioo.preimage (by fun_prop))).inter (isOpen_Iio.preimage continuous_norm)
    obtain ⟨R, hR, _, hsub⟩ := exists_closed_polydisc_subset_open _ hW a
      ⟨⟨ha.1, by change u < t ∧ t < v; dsimp [u, v]; constructor <;> linarith⟩, by change ‖a‖ < K; dsimp [K]; linarith⟩
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hbound : Integrable (fun ω => (1 + ‖sL‖) * (Real.exp (K * ∑ i, |L ω i|) * (A ω ^ u + A ω ^ v) *
        (1 + ∑ i, |L ω i| + |Real.log (A ω)|))) P := by
      have h := ((henv_pow K hK u (by dsimp [u, δ]; linarith)).add (henv_pow K hK v (by dsimp [v, δ]; linarith))).const_mul (1 + ‖sL‖)
      convert h using 1; ext ω; simp only [Pi.add_apply]; ring
    have hd := (differentiableOn_integral_polydisc P a R hR
      (fun z ω => chargeKernel s₀ sL (L ω) (A ω) z)
      (fun z ω => chargeKernel s₀ sL (L ω) (A ω) z • chargeLinear (L ω) (Real.log (A ω)) sL) _
      (fun z _ => hker_meas z) (fun z _ => (hker_meas z).smul hlin_meas)
      (hker_int a ha.2) hbound
      (by
        filter_upwards [hpos] with ω hω z hz
        rw [norm_smul]
        have hlin : ‖chargeLinear (L ω) (Real.log (A ω)) sL‖ ≤ (1 + ‖sL‖) * (1 + ∑ i, |L ω i| + |Real.log (A ω)|) := by
          have h1 : ‖chargeLinear (L ω) (Real.log (A ω)) sL‖ ≤ (∑ i, |L ω i|) + ‖sL‖ * |Real.log (A ω)| :=
            (norm_sub_le _ _).trans (add_le_add
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
                rw [norm_smul, norm_real]
                exact (mul_le_mul_of_nonneg_left (norm_coordinate_proj_le_one i) (abs_nonneg _)).trans_eq (mul_one _)))
              (by rw [norm_smul, norm_real, Real.norm_eq_abs, mul_comm]))
          have hsum : 0 ≤ ∑ i, |L ω i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith [norm_nonneg sL, abs_nonneg (Real.log (A ω))]
        have hm := mul_le_mul (hker_bd (L ω) (A ω) hω z K u v (hsub hz).2.le (hsub hz).1.2.1.le (hsub hz).1.2.2.le)
          hlin (norm_nonneg _) (by positivity)
        convert hm using 1; ring)
      (by
        filter_upwards [hpos] with ω hω z _
        rw [show chargeKernel s₀ sL (L ω) (A ω) = fun w => exp (chargeLinear (L ω) (Real.log (A ω)) sL w - s₀ * (Real.log (A ω) : ℂ)) by
          funext w; rw [chargeKernel, cpow_def_of_ne_zero (ofReal_ne_zero.2 hω.ne'), ← ofReal_log hω.le, ← exp_add]
          congr 1; simp [chargeLinear, mul_comm]; ring]
        exact ((chargeLinear (L ω) (Real.log (A ω)) sL).hasFDerivAt.sub_const _).cexp)).1
    exact (hd.differentiableAt ((isOpen_complexPolydisc a R).mem_nhds (mem_complexPolydisc_center a R hR))).differentiableWithinAt
  refine ⟨fun z hz => ?_, ?_⟩
  · convert (hker_int z hz.2).const_mul (exp (c z)) using 1; ext ω; rw [chargeKernel, exp_add, mul_assoc]
  · rw [show (fun z => ∫ ω, exp (c z + ∑ i, z i * (L ω i : ℂ)) * (A ω : ℂ) ^ (-(s₀ + sL z)) ∂P) =
        (fun z => exp (c z) * ∫ ω, chargeKernel s₀ sL (L ω) (A ω) z ∂P) by
      funext z; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [chargeKernel, exp_add, mul_assoc])]
    exact (hc.mono fun _ hz => hz.1).cexp.mul hcharge

end DOZZ.Proofs
