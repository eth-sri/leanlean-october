/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Assembly.KernelLimit
public import DOZZ.GMC.AdmissibleGMCBarrierParameters
public import DOZZ.GMC.AdmissibleGMCReferenceKernel
public import DOZZ.GMC.AdmissibleGMCReferenceFinite

/-! A uniform integrable majorant of the growing-barrier two-root kernels and their uniform `L¹` Cauchy property on compact charts. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The product of the reference measure restricted to a compact chart with itself. -/
noncomputable abbrev chartPairMeasure (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) :
    Measure (ℂ × ℂ) :=
  ((logRegularizationReference U dens).restrict K).prod
    ((logRegularizationReference U dens).restrict K)

/-- Symmetric truncated difference of two extended reals. -/
noncomputable abbrev ennDist (x y : ℝ≥0∞) : ℝ≥0∞ := (x - y) + (y - x)

theorem ennDist_le_add (x y : ℝ≥0∞) : ennDist x y ≤ x + y := by
  unfold ennDist
  rcases le_total x y with h | h
  · rw [tsub_eq_zero_of_le h, zero_add]; exact tsub_le_self.trans le_add_self
  · rw [tsub_eq_zero_of_le h, add_zero]; exact tsub_le_self.trans le_self_add

theorem ennDist_eq_ofReal_abs {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    ennDist x y = ENNReal.ofReal |x.toReal - y.toReal| := by
  unfold ennDist
  rcases le_total x y with h | h
  · have := ENNReal.toReal_mono hy h
    rw [tsub_eq_zero_of_le h, zero_add, abs_of_nonpos (by linarith), neg_sub,
      ← ENNReal.toReal_sub_of_le h hy, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hy tsub_le_self)]
  · have := ENNReal.toReal_mono hx h
    rw [tsub_eq_zero_of_le h, add_zero, abs_of_nonneg (by linarith),
      ← ENNReal.toReal_sub_of_le h hx, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hx tsub_le_self)]

/-- The reference measure is s-finite. -/
instance instSFiniteLogRegularizationReference (U : Set ℂ) (dens : ℂ → ℝ) :
    SFinite (logRegularizationReference U dens) := by
  unfold logRegularizationReference; infer_instance

private lemma chartPairMeasure_ae_offDiagonal (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ)
    (hK : MeasurableSet K) :
    ∀ᵐ p ∂chartPairMeasure U dens K, p ∈ K ×ˢ K ∧ p.1 ≠ p.2 := by
  have hcarry : ∀ᵐ p ∂chartPairMeasure U dens K, p ∈ K ×ˢ K := by
    rw [chartPairMeasure, Measure.prod_restrict]; exact ae_restrict_mem (hK.prod hK)
  have hdiag : ∀ᵐ p ∂chartPairMeasure U dens K, p.1 ≠ p.2 := by
    rw [ae_iff, show {p : ℂ × ℂ | ¬ p.1 ≠ p.2} = Set.diagonal ℂ by ext p; simp [Set.mem_diagonal_iff],
      chartPairMeasure, Measure.prod_apply measurableSet_diagonal]
    have hzero (x : ℂ) : ((logRegularizationReference U dens).restrict K) (Prod.mk x ⁻¹' Set.diagonal ℂ) = 0 := by
      rw [show Prod.mk x ⁻¹' Set.diagonal ℂ = {x} by ext y; simp [Set.mem_diagonal_iff, eq_comm]]
      refine le_antisymm ((Measure.restrict_le_self _).trans ?_) zero_le
      unfold logRegularizationReference
      rw [withDensity_apply _ (measurableSet_singleton x)]
      exact (setLIntegral_measure_zero _ _ (measure_singleton x)).le
    simp [hzero]
  exact hcarry.and hdiag

private lemma chartPairMeasure_univ_ne_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
    chartPairMeasure U dens K univ ≠ ⊤ := by
  have hσK := admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY K hK hKU
  rw [chartPairMeasure, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top hσK hσK

/-- The growing-barrier kernels are measurable in the two roots. -/
theorem growingPairKernel_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g a : ℝ) (k₀ : ℕ) (r s : ℝ) :
    Measurable (growingPairKernel P Y g a k₀ r s) :=
  compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel_measurable P U dens ε₀ ε₀ Y Y hY hY
    g a k₀ r s true true

/-- The growing-barrier kernels at sufficiently fine cutoffs share one majorant integrable for
the chart pair measure. -/
theorem growingPairKernel_ae_le_integrable_majorant
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (gLo gHi a η κ : ℝ) (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (hga : gHi < a)
    (ha2 : a < 2 * gLo) (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ) (hκ2 : κ < 2)
    (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ)
    (k₀ : ℕ) :
    ∃ R₀ : ℝ, ∃ Maj : ℂ × ℂ → ℝ≥0∞, Measurable Maj ∧
      ∫⁻ p, Maj p ∂chartPairMeasure U dens K ≠ ⊤ ∧
      ∀ r s : ℝ, R₀ ≤ r → R₀ ≤ s → ∀ g ∈ Icc gLo gHi,
        ∀ᵐ p ∂chartPairMeasure U dens K, growingPairKernel P Y g a k₀ r s p ≤ Maj p := by
  have hμfin := chartPairMeasure_univ_ne_top P U dens ε₀ Y hY K hK hKU
  have hcarry := chartPairMeasure_ae_offDiagonal U dens K hK.measurableSet
  have ha0 : 0 ≤ a := hgLo.le.trans (hgLoHi.trans hga.le)
  have hYY := isCompatibleAdmissibleRegularizations_self P U dens ε₀ Y hY
  obtain ⟨C, hC, hnear⟩ := compatible_two_root_wick_pair_good_barrier_power_bound_BarrierCauchyLocalEstimates
    P U dens ε₀ ε₀ Y Y hY hY hYY true true K hK hKU
  obtain ⟨Cc, _, hcov⟩ := hY.covarianceBound K hK hKU
  obtain ⟨K₁', hK₁cut, hK₁C, hK₁η, hK₁off⟩ := exists_natural_scale_after_covariance_errors
    C gHi η (2 * gLo - a) ε₀ hC (hgLo.trans_le hgLoHi) hη (by linarith) hY.cutoffPositive
  let K₁ : ℕ := max K₁' k₀
  have hK₁ge' : (K₁' : ℝ) ≤ K₁ := by exact_mod_cast le_max_left K₁' k₀
  have hthr (k : ℕ) (hk : K₁ ≤ k) :
      Real.exp (-(k : ℝ)) ≤ ε₀ ∧ k₀ ≤ k ∧ C < (k : ℝ) ∧ C ≤ η * (k : ℝ) ∧
        ∀ g ∈ Icc gLo gHi, 2 * g * C + 1 ≤ η * (2 * g - a) * (k : ℝ) := by
    have hkK : (K₁' : ℝ) ≤ k := hK₁ge'.trans (by exact_mod_cast hk)
    refine ⟨(Real.exp_le_exp.2 (by linarith)).trans hK₁cut, (le_max_right _ _).trans hk,
      hK₁C.trans_le hkK, hK₁η.trans (mul_le_mul_of_nonneg_left hkK hη.le), fun g hg => ?_⟩
    have hb : 0 < 2 * gLo - a := by linarith
    calc 2 * g * C + 1 ≤ 2 * gHi * C + 1 := by linarith [mul_le_mul_of_nonneg_right hg.2 hC]
      _ ≤ η * (2 * gLo - a) * (K₁' : ℝ) := hK₁off
      _ ≤ η * (2 * gLo - a) * (k : ℝ) := mul_le_mul_of_nonneg_left hkK (by positivity)
      _ ≤ η * (2 * g - a) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hg.1]) hη.le) (Nat.cast_nonneg k)
  let ρ₀ : ℝ := Real.exp (-((K₁ : ℝ) + 1))
  have hρ₀ : 0 < ρ₀ := Real.exp_pos _
  let B₁ : ℝ := Real.exp (gHi ^ 2 * C + 2 * gHi ^ 2)
  let B₂ : ℝ := Real.exp (gHi ^ 2 * max (Real.log (1 / ρ₀) + Cc) 0)
  have hB₁ : 0 ≤ B₁ := (Real.exp_pos _).le
  have hB₂ : 0 ≤ B₂ := (Real.exp_pos _).le
  let Maj : ℂ × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal (B₁ * ‖p.1 - p.2‖ ^ (-κ) + B₂)
  have hnormMeas : Measurable (fun p : ℂ × ℂ => ‖p.1 - p.2‖) := by fun_prop
  have hMajMeas : Measurable Maj :=
    ENNReal.measurable_ofReal.comp (((hnormMeas.pow_const (-κ)).const_mul B₁).add_const B₂)
  have hMajInt : ∫⁻ p, Maj p ∂chartPairMeasure U dens K ≠ ⊤ := by
    have hpow := admissible_logRegularization_reference_pair_kernel_lintegrable P U dens ε₀ Y hY K hK hKU κ hκ hκ2
    have hle : ∀ p, Maj p ≤ ENNReal.ofReal B₁ * ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) + ENNReal.ofReal B₂ := fun p => by
      rw [← ENNReal.ofReal_mul hB₁, ← ENNReal.ofReal_add (mul_nonneg hB₁ (Real.rpow_nonneg (norm_nonneg _) _)) hB₂]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    have hmeasPow : Measurable (fun p : ℂ × ℂ => ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ))) :=
      ENNReal.measurable_ofReal.comp (hnormMeas.pow_const (-κ))
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeasPow, lintegral_const]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpow,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin⟩
  refine ⟨(K₁ : ℝ) + 1, Maj, hMajMeas, hMajInt, fun r s hr hs g hg => hcarry.mono fun p hp => ?_⟩
  have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp.2)
  have hgpos : 0 < g := hgLo.trans_le hg.1
  have hrcut : Real.exp (-r) ≤ ε₀ := (Real.exp_le_exp.2 (by linarith)).trans (hthr K₁ le_rfl).1
  have hscut : Real.exp (-s) ≤ ε₀ := (Real.exp_le_exp.2 (by linarith)).trans (hthr K₁ le_rfl).1
  set ρ : ℝ := max ‖p.1 - p.2‖ (max (Real.exp (-r)) (Real.exp (-s))) with hρdef
  have hρpos : 0 < ρ := hpos.trans_le (le_max_left _ _)
  by_cases hnearρ : ρ ≤ ρ₀
  · have hlogρ₀ : (K₁ : ℝ) + 1 ≤ Real.log (1 / ρ) := by
      have h1 : Real.log (1 / ρ₀) = (K₁ : ℝ) + 1 := by simp [ρ₀, Real.log_exp]
      linarith [Real.log_le_log (one_div_pos.2 hρ₀) (one_div_le_one_div_of_le hρpos hnearρ)]
    set k : ℕ := ⌊Real.log (1 / ρ)⌋₊
    have hkle : (k : ℝ) ≤ Real.log (1 / ρ) := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) K₁])
    have hklt : Real.log (1 / ρ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hexpk : ρ ≤ Real.exp (-(k : ℝ)) := by
      have h1 : Real.exp (-Real.log (1 / ρ)) = ρ := by rw [Real.exp_neg, Real.exp_log (one_div_pos.2 hρpos)]; field_simp
      exact h1 ▸ Real.exp_le_exp.2 (by linarith)
    have hkK₁ : K₁ ≤ k := by
      have : K₁ < k + 1 := by exact_mod_cast (by linarith : (K₁ : ℝ) < (k : ℝ) + 1)
      omega
    obtain ⟨hkcut, hk₀k, hkC, hkη, hkoff⟩ := hthr k hkK₁
    have hεk : Real.exp (-r) ≤ Real.exp (-(k : ℝ)) := ((le_max_left _ _).trans (le_max_right _ _)).trans hexpk
    have hδk : Real.exp (-s) ≤ Real.exp (-(k : ℝ)) := ((le_max_right _ _).trans (le_max_right _ _)).trans hexpk
    have hkr : (k : ℝ) ≤ r := by linarith [Real.exp_le_exp.1 hεk]
    have h1scale : growingPairKernel P Y g a k₀ r s p ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (g * Y ω (Real.exp (-r)) p.1 -
            g ^ 2 / 2 * gaussianVariance P (fun ω => Y ω (Real.exp (-r)) p.1))) *
          ENNReal.ofReal (Real.exp (g * Y ω (Real.exp (-s)) p.2 -
            g ^ 2 / 2 * gaussianVariance P (fun ω => Y ω (Real.exp (-s)) p.2))) *
          Set.indicator {ω | Y ω (Real.exp (-(k : ℝ))) p.1 ≤ a * (k : ℝ)} (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      unfold growingPairKernel compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel
      refine lintegral_mono fun ω => ?_
      simp only [ite_self]
      have hbar : Set.indicator (admissibleGrowingBarrierSet Y a k₀ r) (fun _ => (1 : ℝ≥0∞)) (ω, p.1) ≤
          Set.indicator {ω | Y ω (Real.exp (-(k : ℝ))) p.1 ≤ a * (k : ℝ)} (fun _ => (1 : ℝ≥0∞)) ω := by
        by_cases hmem : (ω, p.1) ∈ admissibleGrowingBarrierSet Y a k₀ r
        · rw [Set.indicator_of_mem hmem,
            Set.indicator_of_mem (show ω ∈ {ω | Y ω (Real.exp (-(k : ℝ))) p.1 ≤ a * (k : ℝ)} from hmem k hk₀k hkr)]
        · rw [Set.indicator_of_notMem hmem]; exact zero_le
      calc _ ≤ admissibleLogWickWeight P Y g (Real.exp (-r)) p.1 ω *
            admissibleLogWickWeight P Y g (Real.exp (-s)) p.2 ω *
            Set.indicator {ω | Y ω (Real.exp (-(k : ℝ))) p.1 ≤ a * (k : ℝ)} (fun _ => (1 : ℝ≥0∞)) ω * 1 := by
            gcongr; exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
        _ = _ := by rw [mul_one]; rfl
    have hbound := hnear k (by rwa [min_self]) (Real.exp (-r)) (Real.exp (-s))
      (Real.exp_pos _) (by rwa [min_self]) hεk (Real.exp_pos _) (by rwa [min_self]) hδk
      κ p.1 p.2 hp.1.1 hp.1.2 ((le_max_left _ _).trans hexpk) hpos ρ hρdef (by linarith)
      η g a hη hη1 hgpos (by linarith [hg.1]) hkC hkη (hkoff g hg) hκ.le (hκexp g hg)
    simp only [ite_self] at hbound
    refine h1scale.trans (hbound.trans (ENNReal.ofReal_le_ofReal ?_))
    have hpre : g ^ 2 * C + (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)) ≤ gHi ^ 2 * C + 2 * gHi ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgpos.le hg.2 2) hC
      have hnum : (1 - η) ^ 2 * (2 * g - a) ^ 2 ≤ (2 * gHi) ^ 2 :=
        (mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith) (by linarith)) (sq_nonneg _)).trans
          (by rw [one_mul]; exact pow_le_pow_left₀ (by linarith [hg.1]) (by linarith [hg.2]) 2)
      have h2 : (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)) ≤ (2 * gHi) ^ 2 / 2 :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith))
      linarith [show (2 * gHi) ^ 2 / 2 = 2 * gHi ^ 2 by ring]
    have := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hpre) (Real.rpow_nonneg (norm_nonneg (p.1 - p.2)) (-κ))
    linarith
  · have hwick : growingPairKernel P Y g a k₀ r s p ≤
        ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
          (fun ω => Y ω (Real.exp (-r)) p.1) (fun ω => Y ω (Real.exp (-s)) p.2))) := by
      let q : Fin 2 → ℝ × ℂ := fun i => if i = 0 then (Real.exp (-r), p.1) else (Real.exp (-s), p.2)
      have hV : IsCenteredJointlyGaussian P (fun ω i => Y ω (q i).1 (q i).2) :=
        hY.gaussian 2 q fun i => by fin_cases i <;> exact ⟨Real.exp_pos _, by assumption⟩
      have ht := finite_gaussian_wick_pair_tilt P _ hV 0 1 g (fun _ => (1 : ℝ≥0∞)) measurable_const
      simp only [mul_one, lintegral_const, measure_univ] at ht
      have hsymm : gaussianCovariance P (fun ω => Y ω (Real.exp (-s)) p.2) (fun ω => Y ω (Real.exp (-r)) p.1) =
          gaussianCovariance P (fun ω => Y ω (Real.exp (-r)) p.1) (fun ω => Y ω (Real.exp (-s)) p.2) := by
        unfold gaussianCovariance; congr 1; funext ω; ring
      have heq : (∫⁻ ω, admissibleLogWickWeight P Y g (Real.exp (-r)) p.1 ω *
          admissibleLogWickWeight P Y g (Real.exp (-s)) p.2 ω ∂P) =
          ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
            (fun ω => Y ω (Real.exp (-r)) p.1) (fun ω => Y ω (Real.exp (-s)) p.2))) := by
        simpa [admissibleLogWickWeight, q, hsymm,
          show ∀ x : ℝ, g ^ 2 / 2 * (x + x) = g ^ 2 * x by intro x; ring] using ht
      rw [← heq]
      unfold growingPairKernel compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel
      refine lintegral_mono fun ω => ?_
      simp only [ite_self]
      calc _ ≤ admissibleLogWickWeight P Y g (Real.exp (-r)) p.1 ω *
            admissibleLogWickWeight P Y g (Real.exp (-s)) p.2 ω * 1 * 1 := by
            gcongr <;> exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
        _ = _ := by ring
    refine hwick.trans (ENNReal.ofReal_le_ofReal ?_)
    have hc := (abs_le.1 (hcov (Real.exp (-r)) (Real.exp (-s)) (Real.exp_pos _) hrcut
      (Real.exp_pos _) hscut p.1 hp.1.1 p.2 hp.1.2)).2
    have hlogle := Real.log_le_log (one_div_pos.2 hρpos) (one_div_le_one_div_of_le hρ₀ (not_le.1 hnearρ).le)
    have hcovle : gaussianCovariance P (fun ω => Y ω (Real.exp (-r)) p.1) (fun ω => Y ω (Real.exp (-s)) p.2) ≤
        max (Real.log (1 / ρ₀) + Cc) 0 :=
      (by rw [← hρdef] at hc; linarith : _ ≤ Real.log (1 / ρ₀) + Cc).trans (le_max_left _ _)
    have hexp_le : Real.exp (g ^ 2 * gaussianCovariance P (fun ω => Y ω (Real.exp (-r)) p.1)
        (fun ω => Y ω (Real.exp (-s)) p.2)) ≤ B₂ := Real.exp_le_exp.2 <|
      (mul_le_mul_of_nonneg_left hcovle (sq_nonneg g)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgpos.le hg.2 2) (le_max_right _ _))
    linarith [mul_nonneg hB₁ (Real.rpow_nonneg (norm_nonneg (p.1 - p.2)) (-κ))]

/-- Growing-barrier kernels are Cauchy in `L¹` of the chart pair measure, uniformly for charges
in a compact interval below the barrier slope with subcritical two-root exponent. -/
theorem growingPairKernel_L1_uniform_cauchy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (gLo gHi a η κ : ℝ) (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (hga : gHi < a)
    (ha2 : a < 2 * gLo) (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ) (hκ2 : κ < 2)
    (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ)
    (k₀ : ℕ) (hk₀cut : Real.exp (-(k₀ : ℝ)) ≤ ε₀)
    (hvar : ∀ k : ℕ, k₀ ≤ k → ∀ x ∈ K,
      1 ≤ gaussianVariance P (fun ω => Y ω (Real.exp (-(k : ℝ))) x))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r s r' s' : ℝ, R ≤ r → R ≤ s → R ≤ r' → R ≤ s' → ∀ g ∈ Icc gLo gHi,
      ∫⁻ p, ennDist (growingPairKernel P Y g a k₀ r s p)
          (growingPairKernel P Y g a k₀ r' s' p) ∂chartPairMeasure U dens K <
        ENNReal.ofReal ε := by
  classical
  set μ := chartPairMeasure U dens K
  have hμfin : μ univ ≠ ⊤ := chartPairMeasure_univ_ne_top P U dens ε₀ Y hY K hK hKU
  have hcarry := chartPairMeasure_ae_offDiagonal U dens K hK.measurableSet
  obtain ⟨R₀, Maj, hMajMeas, hMajInt, hmaj⟩ := growingPairKernel_ae_le_integrable_majorant P U dens ε₀ Y hY
    K hK hKU gLo gHi a η κ hgLo hgLoHi hga ha2 hη hη1 hκ hκ2 hκexp k₀
  let N : ℕ → Set (ℂ × ℂ) := fun n => {p | ‖p.1 - p.2‖ < 1 / ((n : ℝ) + 1)}
  have hNmeas (n : ℕ) : MeasurableSet (N n) := measurableSet_lt (by fun_prop) measurable_const
  let ν : Measure (ℂ × ℂ) := μ.withDensity (fun p => 2 * Maj p)
  have hνfin : ν (N 0) ≠ ⊤ := by
    rw [withDensity_apply _ (hNmeas 0)]
    refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
    rw [lintegral_const_mul _ hMajMeas]; exact ENNReal.mul_ne_top (by norm_num) hMajInt
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hNmeas n).nullMeasurableSet)
    (fun n m hnm p hp => lt_of_lt_of_le hp (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hnm 1)))
    ⟨0, hνfin⟩
  have hInter : ν (⋂ n, N n) = 0 := by
    refine withDensity_absolutelyContinuous μ _ (measure_mono_null (fun p hp => ?_) (ae_iff.1 hcarry))
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_and, not_not] at hp ⊢
    intro _; by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 hne))
    exact (hp n).not_ge hn.le
  rw [hInter] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by linarith : 0 < ε / 2)))).exists
  have hnear : ∫⁻ p in N n, 2 * Maj p ∂μ < ENNReal.ofReal (ε / 2) := by
    rwa [← withDensity_apply _ (hNmeas n)]
  set s₀ : ℝ := 1 / ((n : ℝ) + 1)
  set T : ℝ := (μ univ).toReal
  set η₀ : ℝ := ε / (2 * (T + 1))
  have hη₀ : 0 < η₀ := by positivity
  obtain ⟨R₁, hR₁⟩ := growingPairKernel_offDiagonal_uniform_cauchy P U dens ε₀ Y hY K hK hKU
    gLo gHi a hgLo hgLoHi hga k₀ hk₀cut hvar s₀ (by positivity) η₀ hη₀
  refine ⟨max R₀ R₁, fun r s r' s' hr hs hr' hs' g hg => ?_⟩
  rw [← lintegral_add_compl (μ := μ) _ (hNmeas n)]
  have hnearBound : ∫⁻ p in N n, ennDist (growingPairKernel P Y g a k₀ r s p)
      (growingPairKernel P Y g a k₀ r' s' p) ∂μ ≤ ∫⁻ p in N n, 2 * Maj p ∂μ := by
    refine setLIntegral_mono_ae' (hNmeas n) ?_
    filter_upwards [hmaj r s ((le_max_left _ _).trans hr) ((le_max_left _ _).trans hs) g hg,
      hmaj r' s' ((le_max_left _ _).trans hr') ((le_max_left _ _).trans hs') g hg] with p h1 h2 _
    calc _ ≤ growingPairKernel P Y g a k₀ r s p + growingPairKernel P Y g a k₀ r' s' p := ennDist_le_add _ _
      _ ≤ Maj p + Maj p := add_le_add h1 h2
      _ = 2 * Maj p := by ring
  have hfarBound : ∫⁻ p in (N n)ᶜ, ennDist (growingPairKernel P Y g a k₀ r s p)
      (growingPairKernel P Y g a k₀ r' s' p) ∂μ ≤ ENNReal.ofReal η₀ * μ univ := by
    calc _ ≤ ∫⁻ _ in (N n)ᶜ, ENNReal.ofReal η₀ ∂μ := by
          refine setLIntegral_mono_ae' (hNmeas n).compl (hcarry.mono fun p hp hpN => ?_)
          have hsep : p ∈ separatedPairs K s₀ :=
            ⟨hp.1, by simp only [N, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hpN; exact hpN⟩
          obtain ⟨htop, hclose⟩ := hR₁ r s r' s' ((le_max_right _ _).trans hr) ((le_max_right _ _).trans hs)
            ((le_max_right _ _).trans hr') ((le_max_right _ _).trans hs') g hg p hsep
          obtain ⟨htop', -⟩ := hR₁ r' s' r s ((le_max_right _ _).trans hr') ((le_max_right _ _).trans hs')
            ((le_max_right _ _).trans hr) ((le_max_right _ _).trans hs) g hg p hsep
          rw [ennDist_eq_ofReal_abs htop htop']; exact ENNReal.ofReal_le_ofReal hclose.le
      _ = ENNReal.ofReal η₀ * μ (N n)ᶜ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal η₀ * μ univ := by gcongr; exact Set.subset_univ _
  have hfarSmall : ENNReal.ofReal η₀ * μ univ < ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_toReal hμfin, ← ENNReal.ofReal_mul hη₀.le,
      ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    dsimp only [η₀, T]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  calc _ ≤ ∫⁻ p in N n, 2 * Maj p ∂μ + ENNReal.ofReal η₀ * μ univ := add_le_add hnearBound hfarBound
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hnear hfarSmall
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

end DOZZ.Assembly
