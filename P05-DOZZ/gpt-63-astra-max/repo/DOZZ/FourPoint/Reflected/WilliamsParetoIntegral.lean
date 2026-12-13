/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Hypergeom.Planar.TaylorTail
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

public section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-! # The signed Pareto coefficient in the inner cluster

The maximum density contributes `a` times this convergent integral. This reuses the planar beta
integral (`beta_negative_power_integral`) at exponent `a + 1`, rather than a new endpoint-series
calculation.
-/

/-- The full signed integral from the independent exponential maximum. -/
theorem reflected_pareto_integral (p a : ℝ) (hp : 0 < p) (ha : 0 < a)
    (ha₁ : a < 1) :
    IntegrableOn (fun w : ℝ => ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) (Ioi 0) ∧
      (∫ w : ℝ in Ioi 0, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) =
        Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p := by
  simpa only [show -(a + 1) = -a - 1 by ring,
    show 1 - (a + 1) = -a by ring,
    show p + (a + 1) - 1 = p + a by ring] using beta_negative_power_integral p (a + 1) hp (by linarith)
      (by linarith)

/-- The omitted small Pareto values have a first-order bound, valid on the entire half-line. -/
theorem reflected_negative_power_increment (p v : ℝ) (hp : 0 < p) (hv : 0 ≤ v) :
    |(1 + v) ^ (-p) - 1| ≤ p * v := by
  have hd : ∀ x ∈ Ici 0,
      HasDerivAt (fun y : ℝ => (1 + y) ^ (-p))
        ((-p) * (1 + x) ^ (-p - 1)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hh := (Real.hasDerivAt_rpow_const (x := 1 + x) (p := -p)
      (Or.inl (by linarith))).comp x ((hasDerivAt_id x).const_add 1)
    simpa only [Function.comp_def, mul_one] using hh
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) (by
      intro x hx
      have hx0 : 0 ≤ x := hx
      rw [(hd x hx).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact mul_le_of_le_one_right hp.le
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
          (by linarith))) (convex_Ici 0)
    (show 0 ∈ Ici 0 from le_rfl) (show v ∈ Ici 0 from hv)
  simpa only [add_zero, Real.one_rpow, sub_zero, Real.norm_eq_abs, abs_of_nonneg hv]
    using hm

/-- The lower-cutoff Pareto error is bounded by its explicit integrable power primitive. -/
theorem reflected_pareto_lower_cut_bound (p a ε : ℝ) (hp : 0 < p) (ha : 0 < a)
    (ha₁ : a < 1) (hε : 0 ≤ ε) :
    |∫ w : ℝ in Ioc 0 ε, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)| ≤
      p * ε ^ (1 - a) / (1 - a) := by
  have hg := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ε)
    (by linarith : -1 < -a)).1.const_mul p
  rw [(Real.norm_eq_abs _).symm]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  refine le_of_le_of_eq (integral_mono_ae ((reflected_pareto_integral p a hp ha ha₁).1.mono_set
    (show Ioc 0 ε ⊆ Ioi (0 : ℝ) from fun _ hw => hw.1)).norm hg ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hwpos := hw.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hwpos _)]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (reflected_negative_power_increment p w hp hwpos.le)
      (Real.rpow_nonneg hwpos.le _)) ?_
    rw [mul_assoc, show w * w ^ (-a - 1) = w ^ (-a) by
      calc
        w * w ^ (-a - 1) = w ^ (1 : ℝ) * w ^ (-a - 1) := by simp
        _ = w ^ (1 + (-a - 1)) := (Real.rpow_add hwpos _ _).symm
        _ = w ^ (-a) := by ring]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hε,
    integral_rpow (Or.inl (by linarith : -1 < -a)), show -a + 1 = 1 - a by ring,
    Real.zero_rpow (by linarith : 1 - a ≠ 0), sub_zero]
  ring

/-- The Pareto expansion has an explicit first-order error after restoring the mass scale. -/
theorem reflected_pareto_scaled_error (p a A x : ℝ) (hp : 0 < p) (ha : 0 < a)
    (ha₁ : a < 1) (hA : 0 < A) (hx : 0 < x) :
    |a * A ^ (-p) * x ^ a *
        (∫ w : ℝ in Ioi x, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) -
      (a * Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p) * A ^ (-p) * x ^ a| ≤
        (a * p / (1 - a)) * A ^ (-p) * x := by
  /- Truncating the Pareto integral at ε changes its full coefficient by an explicit small error. -/
  have reflected_pareto_tail_coefficient_bound :
      |(∫ w : ℝ in Ioi x, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) -
        Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p| ≤
          p * x ^ (1 - a) / (1 - a) := by
    obtain ⟨hf, hfull⟩ := reflected_pareto_integral p a hp ha ha₁
    have hid := intervalIntegral.integral_Ioi_sub_Ioi hf hx.le
    rw [intervalIntegral.integral_of_le hx.le] at hid
    have he : (∫ w : ℝ in Ioi x, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) -
        Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p =
        -(∫ w : ℝ in Ioc 0 x, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) := by
      rw [← hfull, ← hid]
      ring
    rw [he, abs_neg]
    exact reflected_pareto_lower_cut_bound p a x hp ha ha₁ hx.le
  have hcoef : 0 ≤ a * A ^ (-p) * x ^ a :=
    mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hA.le _)) (Real.rpow_nonneg hx.le _)
  conv_lhs => rhs; equals (a * A ^ (-p) * x ^ a) *
    ((∫ w : ℝ in Ioi x, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) -
      Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p) =>
    ring
  rw [abs_mul, abs_of_nonneg hcoef]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (reflected_pareto_tail_coefficient_bound)
    hcoef) ?_
  have hpow : x ^ a * x ^ (1 - a) = x := by
    rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
  grind

/-! First-order domination of the discarded bounded-maximum part of Williams' model. -/

/-- The signed inverse-power increment has its exact first-order majorant. -/
theorem reflected_negative_add_increment_bound (p A t : ℝ) (hp : 0 < p)
    (hA : 0 < A) (ht : 0 ≤ t) :
    |(A+t)^(-p)-A^(-p)| ≤ p*A^(-p-1)*t := by
  have hratio := div_nonneg ht hA.le
  conv_lhs => rhs; equals A^(-p)*((1+t/A)^(-p)-1) =>
    rw [show A+t = A*(1+t/A) by field_simp, Real.mul_rpow hA.le (by linarith)]
    ring
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hA.le _)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (reflected_negative_power_increment p (t/A) hp hratio) (Real.rpow_nonneg hA.le (-p))) ?_
  rw [Real.rpow_sub_one hA.ne']; ring

/-- A bounded Williams maximum and a cut below the full reflection mass are dominated by
its first moment, with the explicit retained inverse-power factor. -/
theorem reflected_bounded_maximum_increment_bound (p A b γ H m J j : ℝ)
    (hp : 0 < p) (hA : 0 < A) (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (hm : m ≤ H) (hj : 0 ≤ j) (hjJ : j ≤ J) :
    |(A+b*Real.exp (γ*m)*j)^(-p)-A^(-p)| ≤
      p*A^(-p-1)*b*Real.exp (γ*H)*J := by
  refine le_trans (reflected_negative_add_increment_bound p A _ hp hA (by positivity)) ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hγ)) hb) hjJ hj (by positivity)) (by positivity)) ?_
  ring

/-! Signed inverse-power bounds for the last-cut Williams mass. -/

/-- The Williams increment lies between the full-mass increment and the fixed-cut
increment, with an explicit first-order correction for a bounded maximum. -/
theorem reflected_williams_increment_squeeze (p A b γ H m J K j : ℝ)
    (hp : 0 < p) (hA : 0 < A) (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (hj : 0 ≤ j) (hjJ : j ≤ J) (hK : 0 ≤ K) (hKJ : K ≤ J)
    (hcut : H < m → K ≤ j) :
    (A+b*Real.exp (γ*m)*J)^(-p)-A^(-p) ≤
      (A+b*Real.exp (γ*m)*j)^(-p)-A^(-p) ∧
    (A+b*Real.exp (γ*m)*j)^(-p)-A^(-p) ≤
      (A+b*Real.exp (γ*m)*K)^(-p)-A^(-p)+
        p*A^(-p-1)*b*Real.exp (γ*H)*J := by
  have hbe : 0 ≤ b*Real.exp (γ*m) := by positivity
  have hJ := hj.trans hjJ
  have hc : 0 ≤ p*A^(-p-1)*b*Real.exp (γ*H)*J := by positivity
  constructor
  · exact sub_le_sub_right (Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg hA (mul_nonneg hbe hj))
      (add_le_add_right (mul_le_mul_of_nonneg_left hjJ hbe) A) (neg_nonpos.mpr hp.le)) _
  · by_cases hm : m ≤ H
    · have hjneg :=
        sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hA
          (le_add_of_nonneg_right (mul_nonneg hbe hj)) (neg_nonpos.mpr hp.le))
      have hkbound := reflected_bounded_maximum_increment_bound p A b γ H m J K
        hp hA hb hγ hm hK hKJ
      have hkneg := neg_le_abs ((A+b*Real.exp (γ*m)*K)^(-p)-A^(-p))
      linarith
    · have horder := sub_le_sub_right (Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg hA (mul_nonneg hbe hK))
        (add_le_add_right (mul_le_mul_of_nonneg_left (hcut (lt_of_not_ge hm)) hbe) A)
          (neg_nonpos.mpr hp.le)) (A^(-p))
      bound

/-! Regrouping the independent past and lateral inputs in the reflected comparison. -/

/-- Independence of a pair from a third input, together with independence inside the pair,
retains independence when the second and third inputs are grouped. -/
theorem reflected_independence_regroup
    {Ω α β ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace ζ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → α) (H : Ω → β) (N : Ω → ζ)
    (hF : AEMeasurable F P) (hH : AEMeasurable H P) (hN : AEMeasurable N P)
    (hFH : IndepFun F H P) (hpair : IndepFun (fun ω => (F ω, H ω)) N P) :
    IndepFun F (fun ω => (H ω, N ω)) P := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hF (hH.prodMk hN)).mpr
  have he := (AEMeasurable.map_map_of_aemeasurable
    MeasurableEquiv.prodAssoc.measurable.aemeasurable ((hF.prodMk hH).prodMk hN)).symm
  change P.map (fun ω => (F ω, (H ω, N ω))) =
    (P.map (fun ω => ((F ω, H ω), N ω))).map MeasurableEquiv.prodAssoc at he
  rw [he, (indepFun_iff_map_prod_eq_prod_map_map (hF.prodMk hH) hN).mp hpair, (indepFun_iff_map_prod_eq_prod_map_map hF hH).mp hFH, Measure.prodAssoc_prod, (indepFun_iff_map_prod_eq_prod_map_map hH hN).mp (hpair.comp measurable_snd measurable_id)]

/-- Independent source copies push forward to the product of their actual marginal laws. -/
theorem reflected_map_prod_ae
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → α) (G : Ω → β)
    (hF : AEMeasurable F P) (hG : AEMeasurable G P) :
    (P.prod P).map (fun ω : Ω × Ω => (F ω.1, G ω.2)) = (P.map F).prod (P.map G) := by
  have he : (fun ω : Ω × Ω => (F ω.1, G ω.2)) =ᵐ[P.prod P]
      Prod.map (hF.mk F) (hG.mk G) := by
    filter_upwards [(measurePreserving_fst.quasiMeasurePreserving.ae hF.ae_eq_mk), (measurePreserving_snd.quasiMeasurePreserving.ae hG.ae_eq_mk)] with ω hω hω'
    exact Prod.ext hω hω'
  rw [Measure.map_congr he, ← Measure.map_prod_map P P hF.measurable_mk hG.measurable_mk,
    ← Measure.map_congr hF.ae_eq_mk, ← Measure.map_congr hG.ae_eq_mk]

/-- A copied inner input retains the joint outer-past law supplied by deterministic restart. -/
theorem reflected_copied_triple_law
    {Ω α β ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace ζ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → α) (D : Ω → β) (Z : Ω → ζ)
    (hY : AEMeasurable Y P) (hD : AEMeasurable D P) (hZ : AEMeasurable Z P)
    (hi : IndepFun Y D P) :
    (P.prod P).map (fun ω : Ω × Ω => (Y ω.1, (D ω.1, Z ω.2))) =
      (P.map Y).prod ((P.map D).prod (P.map Z)) := by
  have he := AEMeasurable.map_map_of_aemeasurable
    MeasurableEquiv.prodAssoc.measurable.aemeasurable
    ((hY.prodMk hD).comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving |>.prodMk
      (hZ.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving))
  change ((P.prod P).map (fun ω : Ω × Ω => ((Y ω.1, D ω.1), Z ω.2))).map
    MeasurableEquiv.prodAssoc = (P.prod P).map (fun ω : Ω × Ω => (Y ω.1, (D ω.1, Z ω.2))) at he
  rw [← he, reflected_map_prod_ae P _ Z (hY.prodMk hD) hZ,
    (indepFun_iff_map_prod_eq_prod_map_map hY hD).mp hi, Measure.prodAssoc_prod]

/-! Regrouping a common radial path and two independent lateral carriers. -/

theorem reflected_map_two_measures_prod_ae
    {Ω Λ α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (F : Ω → α) (G : Λ → β) (hF : AEMeasurable F P) (hG : AEMeasurable G R) :
    (P.prod R).map (fun ω : Ω × Λ => (F ω.1,G ω.2)) = (P.map F).prod (R.map G) := by
  have he : (fun ω : Ω × Λ => (F ω.1,G ω.2)) =ᵐ[P.prod R]
      Prod.map (hF.mk F) (hG.mk G) := by
    filter_upwards [(measurePreserving_fst.quasiMeasurePreserving.ae hF.ae_eq_mk),(measurePreserving_snd.quasiMeasurePreserving.ae hG.ae_eq_mk)] with ω hω hω'
    exact Prod.ext hω hω'
  rw [Measure.map_congr he,← Measure.map_prod_map P R hF.measurable_mk hG.measurable_mk,
    ← Measure.map_congr hF.ae_eq_mk,← Measure.map_congr hG.ae_eq_mk]

theorem reflected_copied_carrier_regroup
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → α) (N : Ω → β)
    (hA : AEMeasurable A P) (hN : Measurable N) (hi : IndepFun A N P)
    (G : α × (β × β) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p : α × (Ω × Ω), G (p.1,(N p.2.1,N p.2.2)) ∂(P.map A).prod (P.prod P)) =
      ∫⁻ ω : Ω × Ω, G (A ω.1,(N ω.2,N ω.1)) ∂P.prod P := by
  let H : α × (Ω × Ω) → α × (β × β) := fun p => (p.1,(N p.2.1,N p.2.2))
  have hH : Measurable H := measurable_fst.prodMk
    ((hN.comp (measurable_fst.comp measurable_snd)).prodMk
      (hN.comp (measurable_snd.comp measurable_snd)))
  have hlaw : ((P.map A).prod (P.prod P)).map H =
      (P.map A).prod ((P.map N).prod (P.map N)) := by
    erw [← Measure.map_prod_map _ _ measurable_id (hN.prodMap hN), Measure.map_id,
      Measure.map_prod_map P P hN hN]
  have hbase (F : α × (β × β) → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ p : α × (Ω × Ω), F (H p) ∂(P.map A).prod (P.prod P)) =
        ∫⁻ ω : Ω × Ω, F (A ω.1,(N ω.1,N ω.2)) ∂P.prod P := by
    rw [← lintegral_map hF hH, hlaw,
      ← reflected_copied_triple_law P A N N hA hN.aemeasurable hN.aemeasurable hi]
    exact lintegral_map' hF.aemeasurable
      ((hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
        ((hN.aemeasurable.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
          (hN.aemeasurable.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)))
  let F : α × (β × β) → ℝ≥0∞ := fun p => G (p.1,(p.2.2,p.2.1))
  have hF : Measurable F := hG.comp (measurable_fst.prodMk
    ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
  rw [← hbase F hF]
  change (∫⁻ p, (G ∘ H) p ∂(P.map A).prod (P.prod P)) =
    ∫⁻ p, (F ∘ H) p ∂(P.map A).prod (P.prod P)
  rw [lintegral_prod _ (hG.comp hH).aemeasurable,
    lintegral_prod _ (hF.comp hH).aemeasurable]
  apply lintegral_congr
  intro a
  exact (lintegral_prod_swap (fun p => G (a,(N p.1,N p.2)))).symm

/-! Signed inverse increments are dominated by the retained inverse moment. -/

/-- A nonnegative added mass has an integrable signed inverse increment whenever the actual
retained inverse moment is integrable; no moment of the added mass is required. -/
theorem reflected_inverse_increment_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (hp : 0 < p)
    (A T : Ω → ℝ) (hA : ∀ᵐ ω ∂P, 0 < A ω) (hT : ∀ᵐ ω ∂P, 0 ≤ T ω)
    (hAm : AEMeasurable A P) (hTm : AEMeasurable T P)
    (hInv : Integrable (fun ω => A ω^(-p)) P) :
    Integrable (fun ω => (A ω+T ω)^(-p)-A ω^(-p)) P := by
  have hpow : Measurable (fun x : ℝ => x^(-p)) := by fun_prop
  apply hInv.mono' ((hpow.comp_aemeasurable (hAm.add hTm)).sub
    (hpow.comp_aemeasurable hAm)).aestronglyMeasurable
  filter_upwards [hA,hT] with ω hAω hTω
  erw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hAω
    (le_add_of_nonneg_right hTω) (neg_nonpos.mpr hp.le))),neg_sub]
  exact sub_le_self _ (Real.rpow_nonneg (hAω.le.trans (le_add_of_nonneg_right hTω)) _)

/-! Integrating the signed Williams sandwich without a moment of the maximum. -/

/-- The actual last-cut sandwich integrates with precisely the retained inverse moment,
first-order source weight and full reflection first moment. -/
theorem reflected_williams_expectation_squeeze
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (p γ H : ℝ) (hp : 0 < p) (hγ : 0 ≤ γ)
    (A b : Ω → ℝ) (m J K j : Λ → ℝ)
    (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 ≤ b ω)
    (hcut : ∀ᵐ v ∂R, 0 ≤ j v ∧ j v ≤ J v ∧ 0 ≤ K v ∧ K v ≤ J v ∧ (H < m v → K v ≤ j v))
    (hAm : AEMeasurable A P) (hbm : AEMeasurable b P)
    (hm : AEMeasurable m R) (hJm : AEMeasurable J R)
    (hKm : AEMeasurable K R) (hjm : AEMeasurable j R)
    (hInv : Integrable (fun ω => A ω^(-p)) P)
    (hF : Integrable (fun ω => b ω*A ω^(-p-1)) P) (hJ : Integrable J R) :
    let D := fun S => fun v =>
      (A v.1+b v.1*Real.exp (γ*m v.2)*S v.2)^(-p)-(A v.1)^(-p)
    Integrable (D j) (P.prod R) ∧
    (∫ v, D J v ∂P.prod R) ≤ (∫ v, D j v ∂P.prod R) ∧
    (∫ v, D j v ∂P.prod R) ≤ (∫ v, D K v ∂P.prod R)+
      p*Real.exp (γ*H)*(∫ ω, b ω*(A ω)^(-p-1) ∂P)*(∫ v, J v ∂R) := by
  let D := fun S : Λ → ℝ => fun v : Ω × Λ =>
    (A v.1+b v.1*Real.exp (γ*m v.2)*S v.2)^(-p)-(A v.1)^(-p)
  have hAp := (measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving.ae hA
  have hbp := (measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving.ae hb
  have hcp := (measurePreserving_snd (μ := P) (ν := R)).quasiMeasurePreserving.ae hcut
  have hi (S : Λ → ℝ) (hS : ∀ᵐ v ∂R, 0 ≤ S v) (hSm : AEMeasurable S R) :
      Integrable (D S) (P.prod R) := by
    exact reflected_inverse_increment_integrable (P.prod R) p hp _ _ hAp (by
      filter_upwards [hbp,((measurePreserving_snd (μ := P) (ν := R)).quasiMeasurePreserving.ae hS)] with v hv hSv
      exact mul_nonneg (mul_nonneg hv (Real.exp_pos _).le) hSv) (hAm.comp_quasiMeasurePreserving
      (measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving)
      (((hbm.comp_quasiMeasurePreserving
        (measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving).mul (((hm.const_mul γ).exp).comp_quasiMeasurePreserving
        (measurePreserving_snd (μ := P) (ν := R)).quasiMeasurePreserving)).mul (hSm.comp_quasiMeasurePreserving
        (measurePreserving_snd (μ := P) (ν := R)).quasiMeasurePreserving)) (by simpa using hInv.mul_prod (integrable_const 1))
  have hiK := hi K (hcut.mono fun _ h => h.2.2.1) hKm
  have hij := hi j (hcut.mono fun _ h => h.1) hjm
  let F := fun ω => b ω*A ω^(-p-1)
  let E := fun v : Ω × Λ => (p*Real.exp (γ*H))*(F v.1*J v.2)
  have hiE : Integrable E (P.prod R) := (hF.mul_prod hJ).const_mul _
  have hbnd : ∀ᵐ v : Ω × Λ ∂P.prod R,
      D J v ≤ D j v ∧ D j v ≤ D K v+E v := by
    filter_upwards [hAp,hbp,hcp] with v hAv hbv hcv
    have hs := reflected_williams_increment_squeeze p _ _ γ H _
      _ _ _ hp hAv hbv hγ hcv.1 hcv.2.1 hcv.2.2.1
        hcv.2.2.2.1 hcv.2.2.2.2
    refine ⟨hs.1, ?_⟩
    convert hs.2 using 1
    ring
  refine ⟨hij,integral_mono_ae (hi J (hcut.mono fun _ h => h.1.trans h.2.1) hJm) hij (hbnd.mono fun _ h => h.1), ?_⟩
  have hh := integral_mono_ae hij (hiK.add hiE) (hbnd.mono fun _ h => h.2)
  simp only [Pi.add_apply] at hh
  rw [integral_add hiK hiE] at hh
  conv at hh => rhs; rhs; rw [show E = (fun v => (p*Real.exp (γ*H))*(F v.1*J v.2)) from rfl,
    integral_const_mul,integral_prod_mul]; ring
  exact hh

/-! # The full reflected charge window

Algebraic bounds for the window. No upper bound `ξ < 1/2` is used.
-/

/-! Linear coefficient bounds for the signed inverse-power kernel increment. -/

theorem reflected_convex_inverse_power (p : ℝ) (hp : 0 ≤ p) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x^(-p)) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := ((-p)*·^(-p-1))) (f'' := ((-p)*(-p-1)*·^(-p-2)))
  · exact fun x hx => (Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx))).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    convert ((Real.hasDerivAt_rpow_const
      (Or.inl (ne_of_gt hx))).const_mul (-p)).hasDerivWithinAt using 1; ring_nf
  · intro x hx
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp) (by linarith))
      (Real.rpow_nonneg (by rw [interior_Ioi] at hx; exact hx.le) _)

theorem reflected_inverse_increment_scale_small (p A t c : ℝ)
    (hp : 0 ≤ p) (hA : 0 < A) (ht : 0 ≤ t) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (A+t)^(-p)-A^(-p) ≤ (A+c*t)^(-p)-A^(-p) ∧
    (A+c*t)^(-p)-A^(-p) ≤ c*((A+t)^(-p)-A^(-p)) := by
  have hj := (reflected_convex_inverse_power p hp).2 hA
    (add_pos_of_pos_of_nonneg hA ht) (sub_nonneg.mpr hc1) hc (by ring)
  simp only [smul_eq_mul] at hj
  conv at hj => lhs; lhs; equals A+c*t => ring
  refine ⟨sub_le_sub_right (Real.rpow_le_rpow_of_nonpos
    (add_pos_of_pos_of_nonneg hA (mul_nonneg hc ht))
    (add_le_add_right (mul_le_of_le_one_left ht hc1) A) (neg_nonpos.mpr hp)) _,?_⟩
  linarith

theorem reflected_inverse_increment_scale_large (p A t c : ℝ)
    (hp : 0 ≤ p) (hA : 0 < A) (ht : 0 ≤ t) (hc : 1 ≤ c) :
    c*((A+t)^(-p)-A^(-p)) ≤ (A+c*t)^(-p)-A^(-p) ∧
    (A+c*t)^(-p)-A^(-p) ≤ (A+t)^(-p)-A^(-p) := by
  have hc0 := lt_of_lt_of_le zero_lt_one hc
  have hb := reflected_inverse_increment_scale_small p A _ c⁻¹ hp hA
    (mul_nonneg hc0.le ht) (inv_nonneg.mpr hc0.le) ((inv_le_one₀ hc0).mpr hc)
  rw [inv_mul_cancel_left₀ hc0.ne'] at hb
  refine ⟨?_,hb.1⟩
  simpa [mul_inv_cancel_left₀ hc0.ne'] using mul_le_mul_of_nonneg_left hb.2 hc0.le

/-! The cutoff is removed only after the spatial limit in the signed Williams squeeze. -/

/-- A common lower limit and fixed-cut upper limits tending to it determine the spatial
limit, even when each fixed-cut error has a cutoff-dependent constant. -/
theorem reflected_ordered_cut_squeeze {ι : Type*} (l : Filter ι)
    (f g : ι → ℝ) (k error : ℝ → ι → ℝ) (L : ℝ) (Lcut : ℝ → ℝ)
    (hg : Tendsto g l (𝓝 L)) (hk : ∀ H, 0 < H → Tendsto (k H) l (𝓝 (Lcut H)))
    (he : ∀ H, 0 < H → Tendsto (error H) l (𝓝 0))
    (hL : Tendsto Lcut atTop (𝓝 L))
    (hlow : ∀ᶠ i in l, g i ≤ f i)
    (hupp : ∀ H, 0 < H → ∀ᶠ i in l, f i ≤ k H i+error H i) :
    Tendsto f l (𝓝 L) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hg.eventually (lt_mem_nhds ha),hlow] with i hi hl
    exact hi.trans_le hl
  · intro b hb
    obtain ⟨H,hHb,hH⟩ := ((hL.eventually (gt_mem_nhds hb)).and (eventually_gt_atTop 0)).exists
    have ht : Tendsto (fun i => k H i+error H i) l (𝓝 (Lcut H)) := by
      simpa using (hk H hH).add (he H hH)
    filter_upwards [ht.eventually (gt_mem_nhds hHb),hupp H hH] with i hi hu
    exact hu.trans_lt hi

/-! Both kernel coefficient bounds are removed after the spatial limit. -/

/-! # The actual negative-drift maximum has the Pareto law after exponentiation -/

/-- The scale-one Pareto measure has the literal power tail above its lower endpoint. -/
theorem reflected_pareto_tail (a v : ℝ) (ha : 0 < a) (hv : 1 ≤ v) :
    paretoMeasure 1 a (Ioi v) = ENNReal.ofReal (v ^ (-a)) := by
  have hp := zero_lt_one.trans_le hv
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  conv_lhs => equals ∫⁻ y in Ioi v, ENNReal.ofReal (a * y ^ (-(a + 1))) =>
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    rw [paretoPDF_of_le (hv.trans hy.le), Real.one_rpow, mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt (by linarith) hp).const_mul a) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg ha.le (Real.rpow_nonneg (hp.trans hy).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(a + 1) < -1) hp]
  grind

/-- The Pareto variable is at least one almost surely. -/
theorem reflected_pareto_ge_one_ae (a : ℝ) : ∀ᵐ v ∂paretoMeasure 1 a, 1 ≤ v := by
  simp [ae_iff, not_le]
  erw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le le_rfl

/-- Exponentiating the literal Brownian maximum gives the scale-one Pareto law of order 2nu/gamma. -/
theorem reflected_brownian_maximum_pareto_law
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (γ ν : ℝ) (hγ : 0 < γ) (hν : 0 < ν) :
    P.map (fun p => Real.exp (γ * driftedBrownianMaximum ν p)) =
      paretoMeasure 1 (2 * ν / γ) := by
  let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have ha : 0 < 2 * ν / γ := div_pos (mul_pos (by norm_num) hν) hγ
  let _ := isProbabilityMeasure_paretoMeasure zero_lt_one ha
  have hmax := aemeasurable_driftedBrownianMaximum P hB ν hν
  have hm :=
    (hmax.const_mul γ).exp
  let _ : IsProbabilityMeasure (P.map (fun p => Real.exp (γ * driftedBrownianMaximum ν p))) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have htail (v : ℝ) : P.map (fun p => Real.exp (γ * driftedBrownianMaximum ν p)) (Ioi v) =
      paretoMeasure 1 (2 * ν / γ) (Ioi v) := by
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_Ioi]
    by_cases hv : 1 ≤ v
    · have hp := zero_lt_one.trans_le hv
      have he : (fun p => Real.exp (γ * driftedBrownianMaximum ν p)) ⁻¹' Ioi v =
          (driftedBrownianMaximum ν) ⁻¹' Ioi (Real.log v / γ) := by
        ext p
        simp only [mem_preimage, mem_Ioi, ← Real.log_lt_iff_lt_exp hp,
          div_lt_iff₀ hγ, mul_comm]
      rw [he, ← Measure.map_apply_of_aemeasurable hmax measurableSet_Ioi,
        brownianPath_globalMaximum_Ioi P hB ν (Real.log v / γ) hν
          (div_nonneg (Real.log_nonneg hv) hγ.le), reflected_pareto_tail _ v ha hv]
      congr 1
      rw [Real.rpow_def_of_pos hp]
      congr 1
      ring
    · have hv' := lt_of_not_ge hv
      have he : ∀ᵐ p ∂P, Real.exp (γ * driftedBrownianMaximum ν p) ∈ Ioi v := by
        filter_upwards [brownianPath_globalMaximum_nonneg_ae P hB ν hν] with p hp
        exact hv'.trans_le (Real.one_le_exp_iff.mpr (mul_nonneg hγ.le hp))
      have hy : ∀ᵐ y ∂paretoMeasure 1 (2 * ν / γ), y ∈ Ioi v :=
        (reflected_pareto_ge_one_ae _).mono fun y => hv'.trans_le
      exact ((measure_congr (he.mono fun p hp => propext ⟨fun _ => mem_univ p, fun _ => hp⟩)).trans
        (measure_univ)).trans ((measure_congr (hy.mono fun y hy => propext ⟨fun _ => mem_univ y, fun _ => hy⟩)).trans
        (measure_univ)).symm
  apply Measure.ext_of_Iic
  intro v
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, htail]

/-! # Integrating the actual maximum law in the signed reflected increment -/

/-- The Pareto-law expectation is the exact lower-cutoff integral used by Williams' squeeze. -/
theorem reflected_pareto_increment_integral (p a A b : ℝ) (ha : 0 < a)
    (hA : 0 < A) (hb : 0 < b) :
    (∫ v, ((A + b * v) ^ (-p) - A ^ (-p)) ∂paretoMeasure 1 a) =
      a * A ^ (-p) * (b / A) ^ a *
        ∫ w in Ioi (b / A), ((1 + w) ^ (-p) - 1) * w ^ (-a - 1) := by
  let x := b / A
  have hx : 0 < x := div_pos hb hA
  let g : ℝ → ℝ := fun w => ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)
  have hd : ∀ v, (paretoPDF 1 a v).toReal = paretoPDFReal 1 a v := by
    intro v
    exact ENNReal.toReal_ofReal (paretoPDFReal_nonneg (by norm_num) ha.le v)
  rw [paretoMeasure, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (paretoPDF 1 a) from ENNReal.measurable_ofReal.comp
      (measurable_paretoPDFReal 1 a))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [hd, smul_eq_mul]
  conv_lhs => rhs; equals (Ici 1).indicator (fun v => a * v ^ (-a - 1) * ((A + b * v) ^ (-p) - A ^ (-p))) =>
    funext v
    by_cases hv : 1 ≤ v
    · rw [indicator_of_mem (show v ∈ Ici 1 from hv), paretoPDFReal, ite_eq_left hv, Real.one_rpow, mul_one]
      ring
    · rw [indicator_of_notMem (show v ∉ Ici 1 from hv), paretoPDFReal, ite_eq_right hv, zero_mul]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hpoint (v : ℝ) (hv : v ∈ Ioi 1) :
      a * v ^ (-a - 1) * ((A + b * v) ^ (-p) - A ^ (-p)) =
        (a * A ^ (-p) * x ^ (a + 1)) * g (x * v) := by
    have hvp : 0 < v := zero_lt_one.trans hv
    have hsum : A + b * v = A * (1 + x * v) := by
      dsimp only [x]
      field_simp
    simp [g, hsum, Real.mul_rpow hA.le (by positivity : 0 ≤ 1 + x * v)]
    conv_lhs => lhs; rhs; equals x ^ (a + 1) * (x * v) ^ (-a - 1) =>
      symm
      rw [Real.mul_rpow hx.le hvp.le, ← mul_assoc, ← Real.rpow_add hx]
      conv_lhs => arg 1; arg 2; equals 0 => ring
      rw [Real.rpow_zero, one_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
    integral_comp_mul_left_Ioi g 1 hx, mul_one, smul_eq_mul]
  have hc : a * A ^ (-p) * x ^ (a + 1) * x⁻¹ = a * A ^ (-p) * x ^ a := by
    rw [Real.rpow_add hx, Real.rpow_one]
    field_simp
  grind

/-- The actual Pareto increment differs from its Gamma coefficient by an explicit first-order term. -/
theorem reflected_pareto_increment_error (p a A b : ℝ) (hp : 0 < p) (ha : 0 < a)
    (ha₁ : a < 1) (hA : 0 < A) (hb : 0 < b) :
    |(∫ v, ((A + b * v) ^ (-p) - A ^ (-p)) ∂paretoMeasure 1 a) -
      (a * Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p) *
        A ^ (-p) * (b / A) ^ a| ≤
      (a * p / (1 - a)) * A ^ (-p) * (b / A) := by
  exact reflected_pareto_increment_integral p a A b ha hA hb ▸ reflected_pareto_scaled_error p a A _ hp ha ha₁ hA (div_pos hb hA)

/-! Integrating the signed Pareto coefficient against independent outer and reflection masses. -/

/-- The scalar Pareto expectation is measurable for the actual random mass parameters. -/
theorem reflected_pareto_increment_aestronglyMeasurable
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (p a : ℝ) (ha : 0 < a) (A b : Ω → ℝ) (S : Λ → ℝ)
    (hA : AEMeasurable A P) (hb : AEMeasurable b P) (hS : AEMeasurable S R) :
    AEStronglyMeasurable (fun v => ∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p)) ∂paretoMeasure 1 a) (P.prod R) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 a) := isProbabilityMeasure_paretoMeasure zero_lt_one ha
  have hAA := (hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P.prod R) (ν := paretoMeasure 1 a)).quasiMeasurePreserving
  have hbb := (hb.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P.prod R) (ν := paretoMeasure 1 a)).quasiMeasurePreserving
  have hSS := (hS.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving).comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P.prod R) (ν := paretoMeasure 1 a)).quasiMeasurePreserving
  have hpow : Measurable (fun x : ℝ => x^(-p)) := by fun_prop
  exact ((hpow.comp_aemeasurable (hAA.add ((hbb.mul hSS).mul measurable_snd.aemeasurable))).sub
    (hpow.comp_aemeasurable hAA)).aestronglyMeasurable.integral_prod_right'

/-- Pareto's leading and first-order weights are exactly the powers supplied by the
Cameron-Martin charge shift and the freezing estimate. -/
theorem reflected_pareto_parameter_weights (p a A b : ℝ) (hA : 0 < A) (hb : 0 ≤ b) :
    A^(-p)*(b/A)^a = b^a*A^(-p-a) ∧ A^(-p)*(b/A) = b*A^(-p-1) := by
  constructor
  · rw [Real.div_rpow hb hA.le, Real.rpow_sub hA]
    ring
  · rw [Real.rpow_sub_one hA.ne']
    ring

/-- The full Pareto increment factors its leading term and keeps the explicit first-order
error after integration over the actual independent outer and reflection carriers. -/
theorem reflected_pareto_product_increment_error
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (p a : ℝ) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1)
    (A b : Ω → ℝ) (S : Λ → ℝ)
    (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 < b ω) (hS : ∀ᵐ v ∂R, 0 < S v)
    (hF0 : Integrable (fun ω => A ω^(-p)*(b ω/A ω)^a) P)
    (hF1 : Integrable (fun ω => A ω^(-p)*(b ω/A ω)) P)
    (hSa : Integrable (fun v => S v^a) R) (hS1 : Integrable S R)
    (hAm : AEMeasurable A P) (hbm : AEMeasurable b P) (hSm : AEMeasurable S R) :
    Integrable (fun v => ∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p)) ∂paretoMeasure 1 a) (P.prod R) ∧
    |(∫ v : Ω × Λ, (∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p)) ∂paretoMeasure 1 a) ∂P.prod R) -
      (a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫ ω, A ω^(-p)*(b ω/A ω)^a ∂P)*(∫ v, (S v)^a ∂R)| ≤
      (a*p/(1-a))*(∫ ω, (A ω)^(-p)*(b ω/A ω) ∂P)*(∫ v, S v ∂R) := by
  have hE := reflected_pareto_increment_aestronglyMeasurable P R p a ha A b S hAm hbm hSm
  let E := fun v : Ω × Λ => ∫ w,
    ((A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p)) ∂paretoMeasure 1 a
  let F0 := fun ω => A ω^(-p)*(b ω/A ω)^a
  let F1 := fun ω => A ω^(-p)*(b ω/A ω)
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let C := a*p/(1-a)
  let L := fun v : Ω × Λ => c*(F0 v.1*(S v.2)^a)
  have hL := (hF0.mul_prod hSa).const_mul c
  have hdom : Integrable (fun v : Ω × Λ => C*(F1 v.1*S v.2)) (P.prod R) :=
    (hF1.mul_prod hS1).const_mul C
  have hbound : ∀ᵐ v : Ω × Λ ∂P.prod R, ‖E v-L v‖ ≤ C*(F1 v.1*S v.2) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hA,
      measurePreserving_fst.quasiMeasurePreserving.ae hb,
      measurePreserving_snd.quasiMeasurePreserving.ae hS] with v hAv hbv hSv
    have hi := reflected_pareto_increment_error p a _ _
      hp ha ha1 hAv (mul_pos hbv hSv)
    rw [show (b v.1*S v.2)/A v.1 = (b v.1/A v.1)*S v.2 by ring,
      Real.mul_rpow (div_pos hbv hAv).le hSv.le] at hi
    conv at hi => lhs; rhs; rhs; equals L v => ring
    conv at hi => rhs; equals C*(F1 v.1*S v.2) => ring
    exact hi
  have hD : Integrable (fun v => E v-L v) (P.prod R) :=
    hdom.mono' (hE.sub hL.aestronglyMeasurable) hbound
  have hEi : Integrable E (P.prod R) := by
    have hh := hD.add hL
    change Integrable (fun v => (E v-L v)+L v) (P.prod R) at hh
    simpa only [sub_add_cancel] using hh
  refine ⟨hEi, ?_⟩
  have hi := norm_integral_le_of_norm_le hdom hbound
  rw [integral_sub hEi hL] at hi
  have hlead : (∫ v, L v ∂P.prod R) = c*(∫ ω, F0 ω ∂P)*(∫ v, (S v)^a ∂R) := by
    rw [show L = (fun v : Ω × Λ => c*(F0 v.1*(S v.2)^a)) from rfl,
      integral_const_mul, integral_prod_mul F0 (fun v => (S v)^a), mul_assoc]
  rw [hlead, integral_const_mul, integral_prod_mul] at hi
  simpa [Real.norm_eq_abs,E,F0,F1,c,C,mul_assoc] using hi

/-! Integrating the signed Pareto coefficient against independent outer and reflection masses. -/

/-- The signed product estimate also applies to a possibly zero retained reflection mass. -/
theorem reflected_pareto_product_increment_error_nonneg
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (p a : ℝ) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1)
    (A b : Ω → ℝ) (S : Λ → ℝ)
    (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 < b ω) (hS : ∀ᵐ v ∂R, 0 ≤ S v)
    (hF0 : Integrable (fun ω => A ω^(-p)*(b ω/A ω)^a) P)
    (hF1 : Integrable (fun ω => A ω^(-p)*(b ω/A ω)) P)
    (hSa : Integrable (fun v => S v^a) R) (hS1 : Integrable S R)
    (hAm : AEMeasurable A P) (hbm : AEMeasurable b P) (hSm : AEMeasurable S R) :
    Integrable (fun v => ∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p)) ∂paretoMeasure 1 a) (P.prod R) ∧
    |(∫ v : Ω × Λ, (∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p)) ∂paretoMeasure 1 a) ∂P.prod R) -
      (a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫ ω, A ω^(-p)*(b ω/A ω)^a ∂P)*(∫ v, (S v)^a ∂R)| ≤
      (a*p/(1-a))*(∫ ω, (A ω)^(-p)*(b ω/A ω) ∂P)*(∫ v, S v ∂R) := by
  have hE := reflected_pareto_increment_aestronglyMeasurable P R p a ha A b S hAm hbm hSm
  let E := fun v : Ω × Λ => ∫ w,
    ((A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p)) ∂paretoMeasure 1 a
  let F0 := fun ω => A ω^(-p)*(b ω/A ω)^a
  let F1 := fun ω => A ω^(-p)*(b ω/A ω)
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let C := a*p/(1-a)
  let L := fun v : Ω × Λ => c*(F0 v.1*(S v.2)^a)
  have hL := (hF0.mul_prod hSa).const_mul c
  have hdom : Integrable (fun v : Ω × Λ => C*(F1 v.1*S v.2)) (P.prod R) :=
    (hF1.mul_prod hS1).const_mul C
  have hbound : ∀ᵐ v : Ω × Λ ∂P.prod R, ‖E v-L v‖ ≤ C*(F1 v.1*S v.2) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hA,
      measurePreserving_fst.quasiMeasurePreserving.ae hb,
      measurePreserving_snd.quasiMeasurePreserving.ae hS] with v hAv hbv hSv
    by_cases hzero : S v.2 = 0
    · simp only [E,L,hzero,mul_zero,add_zero,sub_self,integral_zero,
        Real.zero_rpow ha.ne',zero_mul,norm_zero,le_refl]
    have hSpos : 0 < S v.2 := lt_of_le_of_ne hSv (Ne.symm hzero)
    have hi := reflected_pareto_increment_error p a _ _
      hp ha ha1 hAv (mul_pos hbv hSpos)
    rw [show (b v.1*S v.2)/A v.1 = (b v.1/A v.1)*S v.2 by ring,
      Real.mul_rpow (div_pos hbv hAv).le hSv] at hi
    conv at hi => lhs; rhs; rhs; equals L v => ring
    conv at hi => rhs; equals C*(F1 v.1*S v.2) => ring
    exact hi
  have hD : Integrable (fun v => E v-L v) (P.prod R) :=
    hdom.mono' (hE.sub hL.aestronglyMeasurable) hbound
  have hEi : Integrable E (P.prod R) := by
    have hh := hD.add hL
    change Integrable (fun v => (E v-L v)+L v) (P.prod R) at hh
    simpa only [sub_add_cancel] using hh
  refine ⟨hEi, ?_⟩
  have hi := norm_integral_le_of_norm_le hdom hbound
  rw [integral_sub hEi hL] at hi
  have hlead : (∫ v, L v ∂P.prod R) = c*(∫ ω, F0 ω ∂P)*(∫ v, (S v)^a ∂R) := by
    rw [show L = (fun v : Ω × Λ => c*(F0 v.1*(S v.2)^a)) from rfl,
      integral_const_mul, integral_prod_mul F0 (fun v => (S v)^a), mul_assoc]
  rw [hlead, integral_const_mul, integral_prod_mul] at hi
  simpa [Real.norm_eq_abs,E,F0,F1,c,C,mul_assoc] using hi

/-! The exponentiated Williams reference maximum has the literal Pareto law. -/

/-! The full and fixed-cut Williams expectations are the literal source Pareto expectations. -/

/-- Independent maximum integration is exactly Pareto integration, retaining the correlated
source mass and restart scale and requiring only the retained inverse moment. -/
theorem reflected_williams_pareto_integral
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (B₀ : Measure BrownianPath) (hB₀ : IsBrownianReal (fun t p => p t) B₀)
    (γ ν p : ℝ) (hγ : 0 < γ) (hν : 0 < ν) (hp : 0 < p)
    (A b : Ω → ℝ) (S : Λ → ℝ)
    (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 ≤ b ω) (hS : ∀ᵐ ω ∂R, 0 ≤ S ω)
    (hAm : AEMeasurable A P) (hbm : AEMeasurable b P) (hSm : AEMeasurable S R)
    (hInv : Integrable (fun ω => A ω^(-p)) P) :
    (∫ v : Ω × (ℝ × Λ),
      (A v.1+b v.1*Real.exp (γ*v.2.1)*S v.2.2)^(-p)-A v.1^(-p)
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod R)) =
    ∫ v : Ω × Λ, (∫ w,
      (A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p) ∂paretoMeasure 1 (2*ν/γ)) ∂P.prod R := by
  /- The independent reference maximum used in the transported Williams model is exactly the
Pareto variable used in the signed source estimates. -/
  have reflected_maximum_reference_pareto_law :
      (brownianMaximumReferenceLaw ν).map (fun m => Real.exp (γ*m)) =
        paretoMeasure 1 (2*ν/γ) := by
    rw [← brownianPath_globalMaximum_map B₀ hB₀ ν hν,
      AEMeasurable.map_map_of_aemeasurable
        (show AEMeasurable (fun m => Real.exp (γ*m)) (B₀.map (driftedBrownianMaximum ν)) from
          (by fun_prop : Measurable (fun m => Real.exp (γ*m))).aemeasurable)
        (aemeasurable_driftedBrownianMaximum B₀ hB₀ ν hν)]
    exact reflected_brownian_maximum_pareto_law B₀ hB₀ γ ν hγ hν
  let μ := brownianMaximumReferenceLaw ν
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  let Q := (P.prod R).prod μ
  let f := fun v : (Ω × Λ) × ℝ =>
    (A v.1.1+b v.1.1*S v.1.2*Real.exp (γ*v.2))^(-p)-(A v.1.1)^(-p)
  have he : MeasurePreserving (((MeasurableEquiv.refl Ω).prodCongr (MeasurableEquiv.prodComm : ℝ × Λ ≃ᵐ Λ × ℝ)).trans
    MeasurableEquiv.prodAssoc.symm) (P.prod (μ.prod R)) Q := (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc P R μ)).comp
      ((MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ := μ) (ν := R)))
  have hAq := (measurePreserving_fst (μ := P.prod R) (ν := μ)).quasiMeasurePreserving.ae ((measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving.ae hA)
  have hbq := (measurePreserving_fst (μ := P.prod R) (ν := μ)).quasiMeasurePreserving.ae ((measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving.ae hb)
  have hSq := (measurePreserving_fst (μ := P.prod R) (ν := μ)).quasiMeasurePreserving.ae ((measurePreserving_snd (μ := P) (ν := R)).quasiMeasurePreserving.ae hS)
  have hAmq := (hAm.comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving).comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P.prod R) (ν := μ)).quasiMeasurePreserving
  have hbmq := (hbm.comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving).comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P.prod R) (ν := μ)).quasiMeasurePreserving
  have hSmq := (hSm.comp_quasiMeasurePreserving
    (measurePreserving_snd (μ := P) (ν := R)).quasiMeasurePreserving).comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P.prod R) (ν := μ)).quasiMeasurePreserving
  have hf := reflected_inverse_increment_integrable Q p hp _ _ hAq (by
    filter_upwards [hbq,hSq] with v hv hSv
    exact mul_nonneg (mul_nonneg hv hSv) (Real.exp_pos _).le) hAmq
    ((hbmq.mul hSmq).mul
      (show AEMeasurable (fun v : (Ω × Λ) × ℝ => Real.exp (γ*v.2)) Q from
        (by fun_prop : Measurable (fun v : (Ω × Λ) × ℝ => Real.exp (γ*v.2))).aemeasurable)) (by
          simpa only [mul_one] using
            (hInv.mul_prod (integrable_const 1)).mul_prod (integrable_const 1))
  conv_lhs => equals ∫ v, f v ∂Q =>
    have hh := he.integral_comp' f
    convert hh using 1
    congr 1
    funext v
    change _ =
      (A v.1+b v.1*S v.2.2*Real.exp (γ*v.2.1))^(-p)-A v.1^(-p)
    rw [mul_right_comm (b v.1)]
  rw [integral_prod f hf]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  have hpow : Measurable (fun w => (A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p)) := by fun_prop
  have hh := integral_map
    (show AEMeasurable (fun m => Real.exp (γ*m)) μ from (by fun_prop : Measurable _).aemeasurable)
    hpow.aestronglyMeasurable
  rw [reflected_maximum_reference_pareto_law] at hh
  exact hh.symm

/-! # Exact normalizations for reflected half-charge fusion

These identities retain the literal moment, including its totalized ENNReal convention.
-/

/-- The half-charge four-point zero-mode exponent. -/
theorem fourPointSExp_gammaHalf (γ α₁ α₂ α₃ : ℝ) :
    fourPointSExp γ (-γ / 2) α₁ α₂ α₃ =
      (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ := by
  unfold fourPointSExp
  congr 1
  ring

/-- The reduced four-point function is the literal half-charge moment times its prefactor. -/
theorem fourPointT_eq_gammaHalfMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ μ α₁ α₂ α₃ : ℝ) (z : ℂ) :
    fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
      (2 * μ ^ (-(α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ) / γ *
        Real.Gamma ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ)) *
      gammaHalfMoment P M γ α₁ α₂ α₃
        ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ) z := by
  unfold fourPointT gammaHalfMoment
  rw [fourPointSExp_gammaHalf]
  simp only [neg_div]

/-- The exact prefactor cancels the inner reflected coefficient, without a finiteness premise. -/
theorem reflected_prefactor_cancel (γ μ p R C : ℝ) (hγ : 0 < γ)
    (hμ : 0 < μ) (hp : 0 < p) :
    (2 * μ ^ (-p) / γ * Real.Gamma p) *
      (1 / 2 * μ ^ p * γ * (Real.Gamma p)⁻¹ * R * C) = R * C := by
  have hpow : μ ^ (-p) * μ ^ p = 1 := by
    rw [← Real.rpow_add hμ, neg_add_cancel, Real.rpow_zero]
  have hΓ := (Real.Gamma_pos_of_pos hp).ne'
  grind

/-- The independent-maximum coefficient is exactly the inner-limit coefficient. -/
theorem reflected_inner_coefficient_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hμ : 0 < μ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
    let a := reflectionExponent γ α₁
    (a * Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p) *
      reflectionBarR P γ α₁ B Z *
      (∫⁻ ω, rho γ (M ω) (2 * Q γ - α₁ - γ / 2) α₂ α₃ ^ (-(p + a)) ∂P).toReal =
    1 / 2 * μ ^ p * γ * (Real.Gamma p)⁻¹ * reflectionR P γ μ α₁ B Z *
      structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ := by
  dsimp only
  let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
  let a := reflectionExponent γ α₁
  have hp : 0 < p := div_pos (by linarith) hγ
  have horder : sExp γ (2 * Q γ - α₁ - γ / 2) α₂ α₃ = p + a := by
    /- The reflected charge changes the zero-mode order by the reflection exponent. -/
    change ((2 * Q γ - α₁ - γ / 2) + α₂ + α₃ - 2 * Q γ) / γ =
      (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ +
        2 * (Q γ - α₁) / γ
    ring
  unfold reflectionR structureConstant
  rw [horder]
  have hpow : μ ^ p * μ ^ a * μ ^ (-(p + a)) = 1 := by
    rw [← Real.rpow_add hμ, ← Real.rpow_add hμ, add_neg_cancel, Real.rpow_zero]
  grind

end DOZZ.Proofs
