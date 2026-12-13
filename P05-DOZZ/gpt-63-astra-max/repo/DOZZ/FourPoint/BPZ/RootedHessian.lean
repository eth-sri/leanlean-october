/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WirtingerMoment
public import DOZZ.FourPoint.Fusion.FullTimeSplit

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped ComplexConjugate _root_.ENNReal _root_.NNReal

/-! # The one- and two-rooted Taylor terms as a Taylor remainder

For `0 < t ≤ 1/4`, the sum `r₁ + r₂ + r₃ + p₁ + p₂ + p₃` of the one-rooted and two-rooted
Taylor terms at `z = t` is the Taylor remainder `∫ u in 0..t, (t - u) * g2 u` of any function
`g2` that on `(0, t]` is the corresponding six-term expression (`bpz_rootedTerms_eq_integral`).

The proof substitutes `u = s t` in the Taylor remainder (`bpz_taylor_remainder_subst_complex`) and
integrates the six-term expression term by term in `s ∈ [0, 1]`. This needs the integrability of
the four weighted time integrands `s ↦ (1 - s) F (s t)`:

* The one-rooted integrands are handled by the local and exterior bounds of the fusion
  estimates (`bpzRR_oneRooted_pure_time_integrable`, `bpzRR_oneRooted_mixed_time_integrable`).
* The two-rooted integrands are dominated by the positive majorant
  `gammaHalfTwoRootedMajorant`. The Taylor fundamental estimate controls the majorant only
  below a small radius `r₀ ≤ 1/4`, which may be smaller than `t`; here the power bound
  `‖w‖ ^ (γ² / 2 - γ α₁)` is proved on the whole punctured quarter disk, from the exterior
  bound, the one-root rooting bound on the half-unit disk, and the explicit planar integral of
  the local kernel (`bpzRR_majorant_bound`). The exponent exceeds `-1`, which is all that
  integrability needs. The measurability of the two-rooted integrands in the moving root is
  proved as in the one-rooted case (`bpzRR_pair_measurable`). -/

/-! ### Conjugation and the integral -/

/-- Complex conjugation preserves integrability. -/
theorem bpzRR_integrable_star {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => star (f x)) μ :=
  hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp)

/-- The integral commutes with complex conjugation. -/
theorem bpzRR_integral_star {μ : Measure ℝ} (f : ℝ → ℂ) :
    ∫ x, star (f x) ∂μ = star (∫ x, f x ∂μ) := integral_conj

/-- Conjugating a product with two real factors pulls the factors out. -/
theorem bpzRR_star_cast_mul (c T : ℝ) (I : ℂ) :
    star (c * T * I) = T * star (c * I) := by
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-! ### Measurability in the moving root -/

/-- The Coulomb expectation of a product of two spatial integrals is measurable in the moving
insertion point. -/
theorem bpzRR_pair_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (H₁ H₂ : ℂ × ℂ → ℂ) (hH₁ : Measurable H₁) (hH₂ : Measurable H₂) :
    Measurable (fun z => ∫ ω,
      ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal : ℂ) *
        (∫ x, H₁ (z, x) ∂M ω) * (∫ x, H₂ (z, x) ∂M ω) ∂P) := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  let I := fun q : ℂ × Ω => ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ q.1 x) ∂N q.2
  have hp : Measurable (fun q : (ℂ × Ω) × ℂ => (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hIm : Measurable I := by
    apply measurable_lintegral_finite_family _
      (hN.comp measurable_snd) (hfN ·.2)
      (fun q => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ q.1.1 q.2))
    simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp
      ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp hp)
  have hHm₂ : Measurable (fun q : ℂ × Ω => ∫ x, H₂ (q.1, x) ∂N q.2) := by
    apply fusion_measurable_integral_finite_family _
      (hN.comp measurable_snd) (hfN ·.2) (fun q => H₂ (q.1.1, q.2))
    simpa only [Function.comp_def] using hH₂.comp hp
  have heq : (fun z => ∫ ω,
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal *
        (∫ x, H₁ (z, x) ∂M ω) * (∫ x, H₂ (z, x) ∂M ω) ∂P) =
      (fun z => ∫ ω, (I (z, ω) ^ s).toReal *
        (∫ x, H₁ (z, x) ∂N ω) * (∫ x, H₂ (z, x) ∂N ω) ∂P) := by
    funext z
    apply integral_congr_ae
    filter_upwards [he, gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hω hωz hω0 hω1
    rw [fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ z _ hωz hω0 hω1, hω]
  exact heq ▸ ((((Complex.measurable_ofReal.comp (hIm.pow_const s).ennreal_toReal).mul (by
    apply fusion_measurable_integral_finite_family _
      (hN.comp measurable_snd) (hfN ·.2) (fun q => H₁ (q.1.1, q.2))
    simpa only [Function.comp_def] using hH₁.comp hp)).mul
    hHm₂).stronglyMeasurable.integral_prod_right').measurable

/-- The pure two-rooted expectation (the integrand of `p₁`) is measurable in the moving root. -/
theorem bpzRR_twoRooted_square_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) :
    Measurable (fun w => ∫ ω, (ENNReal.rpow
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![w, 0, 1] α₃) (-p - 2)).toReal *
        gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω w ^ 2 ∂P) := by
  have hH :=
    (Complex.measurable_ofReal.comp (fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃)).div
      (measurable_snd.sub measurable_fst)
  simpa [gammaHalfRootKernelZ, pow_two, mul_assoc, ENNReal.rpow_eq_pow] using bpzRR_pair_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ _ _ _ hH hH

/-! ### The power bound for the two-rooted majorant on the quarter disk -/

/-- The local second-derivative kernel has Lebesgue integral on the half-unit disk bounded by the
scaling power `‖w‖ ^ (γ² / 2 - γ α₁)`, by the explicit planar (Riesz) integral. -/
theorem bpzRR_planar_ball_bound (γ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hlo : γ / 2 < α₁)
    (hα₁ : α₁ < 2 / γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, w ≠ 0 →
      ∫⁻ x in Metric.ball 0 (1 / 2),
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ w x / ‖x - w‖ ^ 2) ≤
        ENNReal.ofReal (C * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)) := by
  have hk : 0 < γ ^ 2 / 2 := by positivity
  have hβ : γ ^ 2 / 2 < γ * α₁ := by
    linarith only [(mul_lt_mul_of_pos_left hlo hγ)]
  have hβ2 : γ * α₁ < 2 := by
    linarith only [((lt_div_iff₀ hγ).mp hα₁)]
  have heq : ∀ w : ℂ, (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) w) =ᵐ[volume]
      (fun u => ‖u‖ ^ (-(γ * α₁)) * ‖u - w‖ ^ (γ ^ 2 / 2 - 2)) := by
    intro w
    filter_upwards [Measure.ae_ne volume 0] with u hu
    change ‖u - w‖ ^ (γ ^ 2 / 2 - 2) / ‖u‖ ^ (γ * α₁) = _
    rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg u)]
    ring
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, ∀ w : ℂ, w ≠ 0 →
      ∫ u : ℂ, planarMixedKernel (γ ^ 2 / 2) (γ * α₁) w u =
        Cr * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁) :=
    ⟨_, fun w hw => (integral_congr_ae (heq w)).trans
      (positive_riesz_convolution_integral _ _ hk hβ hβ2 w hw)⟩
  refine ⟨2 ^ |γ * α₂| * |Cr| + 1, by positivity, ?_⟩
  intro w hw
  have hint := (planar_mixed_integral _ _ hk hβ hβ2 w hw).1
  have hnn : ∀ x, 0 ≤ planarMixedKernel (γ ^ 2 / 2) (γ * α₁) w x := fun x => by
    unfold planarMixedKernel
    positivity
  have hc0 : (0 : ℝ) ≤ 2 ^ |γ * α₂| := by positivity
  have hN : 0 ≤ ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁) := Real.rpow_nonneg (norm_nonneg _) _
  trans ∫⁻ x, ENNReal.ofReal (2 ^ |γ * α₂| * planarMixedKernel (γ ^ 2 / 2) (γ * α₁) w x)
  · trans ∫⁻ x in Metric.ball 0 (1 / 2),
      ENNReal.ofReal (2 ^ |γ * α₂| * planarMixedKernel (γ ^ 2 / 2) (γ * α₁) w x)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (Measure.ae_ne volume 0),
        ae_restrict_of_ae (Measure.ae_ne volume w)] with x hx hx0 hxw
      exact ENNReal.ofReal_le_ofReal (fusion_localSecondKernel_bound γ α₁ α₂ α₃ w x
        (by simpa using hx) hx0 hxw)
    exact setLIntegral_le_lintegral _ _
  rw [(ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (ae_of_all _ fun x => mul_nonneg hc0 (hnn x))).symm,
    integral_const_mul, hCr w hw]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2 ^ |γ * α₂| * Cr) * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁) := by ring
    _ ≤ (2 ^ |γ * α₂| * |Cr|) * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self Cr) hc0) hN
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only) hN

/-- The positive two-rooted majorant obeys the scaling power `‖w‖ ^ (γ² / 2 - γ α₁)` on the whole
punctured quarter disk, with a constant independent of `w`. The exterior region is bounded, and
the half-unit disk is bounded by the one-root rooting bound and the planar integral. -/
theorem bpzRR_majorant_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hlo : γ / 2 < α₁) (hα₁ : α₁ < 2 / γ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 / 4 →
      gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p w ≤
        ENNReal.ofReal (C * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)) := by
  obtain ⟨Ce, hCe, hext⟩ := twoRooted_exterior_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hp
  obtain ⟨C₀, hC₀, hsp⟩ := twoRooted_annular_spatial_bound P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ p hp
  obtain ⟨C₁, hC₁, hball⟩ := bpzRR_planar_ball_bound γ α₁ α₂ α₃ hγ hlo hα₁
  refine ⟨64 * (Ce + C₀ * C₁), by positivity, ?_⟩
  intro w hw hw4
  have hn := norm_pos_iff.mpr hw
  have hexp : γ ^ 2 / 2 - γ * α₁ ≤ 0 := by
    linarith only [(mul_lt_mul_of_pos_left hlo hγ)]
  have hpow := Real.rpow_le_rpow_of_exponent_ge hn (hw4.trans (by norm_num)) hexp
  simp only [Real.rpow_zero] at hpow
  let Y := (Ce + C₀ * C₁) * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)
  have h1 : gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p w
      (Metric.ball (0 : ℂ) (1 / 2)) ≤ ENNReal.ofReal Y := by
    refine (hsp w hw4 _ measurableSet_ball (fun x hx => ?_)).trans ?_
    · exact (show ‖x‖ < 1 / 2 by simpa using hx).le
    · refine le_trans (mul_le_mul' le_rfl (hball w hw)) ?_
      exact le_of_eq_of_le (ENNReal.ofReal_mul hC₀.le).symm (ENNReal.ofReal_le_ofReal (by
        nlinarith))
  let B := ![(Metric.ball (0 : ℂ) (1 / 2))ᶜ, Metric.ball 0 (1 / 2),
    Metric.ball 0 (1 / 2), Metric.ball 0 (1 / 2)]
  have hreg : ∀ i, gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p w (B i) ≤
      ENNReal.ofReal Y := by
    intro i
    fin_cases i
    · refine (hext w hw4).trans (ENNReal.ofReal_le_ofReal ?_)
      exact le_trans (le_mul_of_one_le_right hCe.le hpow) (mul_le_mul_of_nonneg_right (by bound) (by positivity))
    · exact h1
    · exact h1
    · exact h1
  refine le_trans (twoRooted_region_cover P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p w B (by
    intro i
    fin_cases i
    · exact measurableSet_ball.compl
    · exact measurableSet_ball
    · exact measurableSet_ball
    · exact measurableSet_ball) (by
    apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_iUnion]
    by_cases hx : x ∈ Metric.ball 0 (1 / 2)
    · exact ⟨1, hx⟩
    · exact ⟨0, hx⟩)) ?_
  refine le_of_le_of_eq (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hreg i)) ?_
  trans ENNReal.ofReal (64 * Y)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64), ← mul_assoc]
    norm_num
  congr 1
  ring

/-! ### Integrability of the weighted time integrands -/

/-- The weighted time integrand of `p₂` is integrable on `[0, 1]` for a root `z` in the punctured
quarter disk. -/
theorem bpzRR_twoRooted_mixed_time_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ) (hp : 0 ≤ p)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    IntegrableOn (fun s => ((1 - s : ℝ) : ℂ) * ∫ ω, (ENNReal.rpow
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![s * z, 0, 1] α₃) (-p - 2)).toReal *
        gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (s * z) *
          gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω (s * z) ∂P) (Icc 0 1) volume := by
  /- The mixed two-rooted expectation (the integrand of `p₂`) is measurable in the moving root. -/
  have bpzRR_twoRooted_mixed_measurable :
      Measurable (fun w => ∫ ω, (ENNReal.rpow
        (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![w, 0, 1] α₃) (-p - 2)).toReal *
          gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω w * gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω w ∂P) := by
    have hK :=
      Complex.measurable_ofReal.comp (fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃)
    have h := bpzRR_pair_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (-p - 2) _ _ (hK.div (measurable_snd.sub measurable_fst)) (hK.div (continuous_star.measurable.comp (measurable_snd.sub measurable_fst)))
    assumption
  obtain ⟨C, hC, hI⟩ := bpzRR_majorant_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hlo hα₁ hp
  refine fusion_time_integrable_of_power_bound _
    (bpzRR_twoRooted_mixed_measurable) C
    (γ ^ 2 / 2 - γ * α₁) (1 / 4) (by
      linarith only [(fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁).2.2.2.1]) ?_ z hz hz4
  intro w hw hwr
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _))).mp
  simpa using (twoRooted_mixed_expectation_enorm_le P M γ α₁ α₂ α₃ p w).trans (hI w hw hwr)

/-- The weighted time integrand of `r₁` is integrable on `[0, 1]`: the local part has the power
bound `‖w‖ ^ (γ² / 2 - γ α₁)` and the exterior part is bounded. -/
theorem bpzRR_oneRooted_pure_time_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    IntegrableOn (fun s : ℝ => ((1 - s : ℝ) : ℂ) *
      fusionPureSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * z)) (Icc 0 1) volume := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := fusionPureSpatial P M γ α₁ α₂ α₃ p univ
  let L := fusionPureSpatial P M γ α₁ α₂ α₃ p B
  let E := fusionPureSpatial P M γ α₁ α₂ α₃ p Bᶜ
  obtain ⟨CL, _, hbL⟩ := fusion_localR1_expectation_bound P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ p hp
  obtain ⟨CE, _, hbE⟩ := fusion_exteriorR1_expectation_bound P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
  obtain ⟨-, hβ, -, hβe, -, -⟩ := fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁
  have hsplit : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1),
      F (t * z) = L (t * z) + E (t * z) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with t ht ht0
    simpa only [F, L, E, fusionPureSpatial, Measure.restrict_univ] using
      fusion_pureSpatial_expectation_split P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hβ hα₁ hα₂ hα₃ p hp
        _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz) (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz4)
  refine ((fusion_time_integrable_of_power_bound L (fusionPureSpatial_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p B
    Metric.isOpen_ball.measurableSet) CL (γ ^ 2 / 2 - γ * α₁) (1 / 4)
    (by linarith) hbL z hz hz4).add (fusion_time_integrable_of_power_bound E (fusionPureSpatial_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p Bᶜ
    Metric.isOpen_ball.measurableSet.compl) CE 0 (1 / 4) (by norm_num)
    (fun w hw hw4 => by
      simpa [E, B, fusionPureSpatial, Real.rpow_zero, mul_one] using (hbE w hw hw4).2)
    z hz hz4)).congr ?_
  filter_upwards [hsplit] with t ht
  show ((1 - t : ℝ) : ℂ) * L ((t : ℂ) * z) + ((1 - t : ℝ) : ℂ) * E ((t : ℂ) * z) =
    ((1 - t : ℝ) : ℂ) * F ((t : ℂ) * z)
  rw [ht, mul_add]

/-- The weighted time integrand of `r₂` is integrable on `[0, 1]`: the local part has the power
bound `‖w‖ ^ (γ² / 2 - γ α₁)` and the exterior part is bounded. -/
theorem bpzRR_oneRooted_mixed_time_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    IntegrableOn (fun s : ℝ => ((1 - s : ℝ) : ℂ) *
      fusionMixedSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * z)) (Icc 0 1) volume := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := fusionMixedSpatial P M γ α₁ α₂ α₃ p univ
  let L := fusionMixedSpatial P M γ α₁ α₂ α₃ p B
  let E := fusionMixedSpatial P M γ α₁ α₂ α₃ p Bᶜ
  obtain ⟨CL, _, hbL⟩ := fusion_localR2_expectation_bound P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ p hp
  obtain ⟨CE, _, hbE⟩ := fusion_exteriorR2_expectation_bound P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
  obtain ⟨-, hβ, -, hβe, -, -⟩ := fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁
  have hsplit : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1),
      F (t * z) = L (t * z) + E (t * z) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with t ht ht0
    simpa only [F, L, E, fusionMixedSpatial, Measure.restrict_univ] using
      fusion_mixedSpatial_expectation_split P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hβ hα₁ hα₂ hα₃ p hp
        _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz) (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz4)
  refine ((fusion_time_integrable_of_power_bound L (fusionMixedSpatial_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p B
    Metric.isOpen_ball.measurableSet) CL (γ ^ 2 / 2 - γ * α₁) (1 / 4)
    (by linarith) hbL z hz hz4).add (fusion_time_integrable_of_power_bound E (fusionMixedSpatial_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p Bᶜ
    Metric.isOpen_ball.measurableSet.compl) CE 0 (1 / 4) (by norm_num)
    (fun w hw hw4 => by
      simpa [E, B, fusionMixedSpatial, Real.rpow_zero, mul_one] using (hbE w hw hw4).2)
    z hz hz4)).congr ?_
  filter_upwards [hsplit] with t ht
  show ((1 - t : ℝ) : ℂ) * L ((t : ℂ) * z) + ((1 - t : ℝ) : ℂ) * E ((t : ℂ) * z) =
    ((1 - t : ℝ) : ℂ) * F ((t : ℂ) * z)
  rw [ht, mul_add]

/-! ### Assembling the remainder -/

/-- The term `r₁` as a weighted time integral of the unrestricted pure spatial expectation. -/
theorem bpzRR_R1_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) :
    gammaHalfRootedR1 P M γ α₁ α₂ α₃ p z =
      ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * z ^ 2 *
        ∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) *
          fusionPureSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * z) := by
  simp [gammaHalfRootedR1, fusionPureSpatial, Measure.restrict_univ, ENNReal.rpow_eq_pow]

/-- The term `r₂` as a weighted time integral of the unrestricted mixed spatial expectation. -/
theorem bpzRR_R2_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) :
    gammaHalfRootedR2 P M γ α₁ α₂ α₃ p z =
      ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z * star z *
        ∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) *
          fusionMixedSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * z) := by
  simp [gammaHalfRootedR2, fusionMixedSpatial, Measure.restrict_univ, ENNReal.rpow_eq_pow, Complex.ofReal_pow]

/-- The four weighted time integrals combine linearly, including the conjugate terms. -/
theorem bpzRR_six_term_integral (a b c d : ℝ → ℂ) (c₁ c₂ d₁ d₂ : ℝ)
    (ha : IntegrableOn (fun s => (1 - s : ℝ) * a s) (Icc 0 1))
    (hb : IntegrableOn (fun s => (1 - s : ℝ) * b s) (Icc 0 1))
    (hc : IntegrableOn (fun s => (1 - s : ℝ) * c s) (Icc 0 1))
    (hd : IntegrableOn (fun s => (1 - s : ℝ) * d s) (Icc 0 1)) :
    (∫ s in Icc 0 1, ((1 - s : ℝ) : ℂ) *
      (c₁ * a s + c₂ * b s + star (c₁ * a s) +
        d₁ * c s + d₂ * d s + star (d₁ * c s))) =
    (c₁ : ℂ) * (∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * a s) +
      (c₂ : ℂ) * (∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * b s) +
      star (c₁ * ∫ s in Icc 0 1, (1 - s : ℝ) * a s) +
      d₁ * (∫ s in Icc 0 1, (1 - s : ℝ) * c s) +
      d₂ * (∫ s in Icc 0 1, (1 - s : ℝ) * d s) +
      star (d₁ * ∫ s in Icc 0 1, (1 - s : ℝ) * c s) := by
  have hpt : ∀ s : ℝ, ((1 - s : ℝ) : ℂ) * (c₁ * a s + c₂ * b s +
      star (c₁ * a s) + d₁ * c s + d₂ * d s + star (d₁ * c s)) =
      (c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s) + (c₂ : ℂ) * (((1 - s : ℝ) : ℂ) * b s) +
        star ((c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s)) +
        d₁ * ((1 - s : ℝ) * c s) + d₂ * ((1 - s : ℝ) * d s) +
        star (d₁ * ((1 - s : ℝ) * c s)) := by
    intro s
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hpt]
  have hA : Integrable (fun s => c₁ * ((1 - s : ℝ) * a s))
      (volume.restrict (Icc 0 1)) := ha.const_mul _
  have hB : Integrable (fun s => c₂ * ((1 - s : ℝ) * b s))
      (volume.restrict (Icc 0 1)) := hb.const_mul _
  have hC : Integrable (fun s => d₁ * ((1 - s : ℝ) * c s))
      (volume.restrict (Icc 0 1)) := hc.const_mul _
  have hD : Integrable (fun s => d₂ * ((1 - s : ℝ) * d s))
      (volume.restrict (Icc 0 1)) := hd.const_mul _
  have hAs := bpzRR_integrable_star hA
  have hCs := bpzRR_integrable_star hC
  have h2 : Integrable (fun s => (c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s) +
      (c₂ : ℂ) * (((1 - s : ℝ) : ℂ) * b s)) (volume.restrict (Icc 0 1)) := hA.add hB
  have h3 : Integrable (fun s => (c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s) +
      (c₂ : ℂ) * (((1 - s : ℝ) : ℂ) * b s) +
      star ((c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s))) (volume.restrict (Icc 0 1)) := h2.add hAs
  have h4 : Integrable (fun s => (c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s) +
      (c₂ : ℂ) * (((1 - s : ℝ) : ℂ) * b s) +
      star ((c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s)) +
      d₁ * ((1 - s : ℝ) * c s)) (volume.restrict (Icc 0 1)) := h3.add hC
  have h5 : Integrable (fun s => (c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s) +
      (c₂ : ℂ) * (((1 - s : ℝ) : ℂ) * b s) +
      star ((c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s)) +
      d₁ * ((1 - s : ℝ) * c s) + d₂ * ((1 - s : ℝ) * d s))
      (volume.restrict (Icc 0 1)) := h4.add hD
  rw [integral_add h5 hCs, integral_add h4 hD, integral_add h3 hC, integral_add h2 hAs,
    integral_add hA hB, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, bpzRR_integral_star,
    bpzRR_integral_star (fun s => (d₁ : ℂ) * (((1 - s : ℝ) : ℂ) * c s)),
    integral_const_mul, integral_const_mul]

/-- The Taylor remainder at a real point `t > 0` is `t ^ 2` times the weighted time integral. -/
theorem bpzRR_remainder_eq {t : ℝ} (ht0 : 0 < t) (g2 : ℝ → ℝ) :
    ((∫ u in (0 : ℝ)..t, (t - u) * g2 u : ℝ) : ℂ) =
      ((t ^ 2 : ℝ) : ℂ) * ∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * (g2 (s * t) : ℂ) := by
  /- Complex-valued version of the substitution, for later use with complex integrands. -/
  have bpz_taylor_remainder_subst_complex :
      ∫ u in (0 : ℝ)..t, ((t - u : ℝ) : ℂ) * (fun u => g2 u) u =
        ((t ^ 2 : ℝ) : ℂ) * ∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * (fun u => g2 u) (s * t) := bpzTS_subst_smul ht0
  rw [← bpz_taylor_remainder_subst_complex, ← intervalIntegral.integral_ofReal]
  simp

/-- The one-rooted and two-rooted Taylor terms at a real point `t ∈ (0, 1/4]` add up to the
Taylor remainder `∫ u in 0..t, (t - u) * g2 u` of any function `g2` that on `(0, t]` equals the
six-term expression built from the four rooted expectations and their conjugates. -/
theorem bpz_rootedTerms_eq_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁)
    (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {p : ℝ}
    (hp : 0 ≤ p) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 4) {g2 : ℝ → ℝ}
    (hpt : ∀ u : ℝ, 0 < u → u ≤ t →
      (g2 u : ℂ) =
        ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
            fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ (u : ℂ) +
          ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            fusionMixedSpatial P M γ α₁ α₂ α₃ p Set.univ (u : ℂ) +
          star (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
            fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ (u : ℂ)) +
          ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            (∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
              (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 ∂P) +
          ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            (∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
              (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u *
                gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u ∂P) +
          star (((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            (∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
              (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 ∂P))) :
    gammaHalfOneRootedTerm P M γ α₁ α₂ α₃ p (t : ℂ) +
        gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p (t : ℂ) =
      ((∫ u in (0 : ℝ)..t, (t - u) * g2 u : ℝ) : ℂ) := by
  /- The weighted time integrand of `p₁` is integrable on `[0, 1]` for a root `z` in the punctured
quarter disk. -/
  have bpzRR_twoRooted_square_time_integrable (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
      IntegrableOn (fun s => (1 - s : ℝ) * ∫ ω, (ENNReal.rpow
        (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![s * z, 0, 1] α₃) (-p - 2)).toReal *
          gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (s * z) ^ 2 ∂P) (Icc 0 1) volume := by
    obtain ⟨C, hC, hI⟩ := bpzRR_majorant_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hlo hα₁ hp
    refine fusion_time_integrable_of_power_bound _
      (bpzRR_twoRooted_square_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p) C
      (γ ^ 2 / 2 - γ * α₁) (1 / 4) (by
        linarith only [(fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁).2.2.2.1]) ?_ z hz hz4
    intro w hw hwr
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _))).mp
    simpa using (twoRooted_square_expectation_enorm_le P M γ α₁ α₂ α₃ p w).trans (hI w hw hwr)
  have hz0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hz4 := ht
  rw [← Real.norm_of_nonneg ht0.le, ← Complex.norm_real] at hz4
  have hsix := bpzRR_six_term_integral
    (fun s => fusionPureSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ)))
    (fun s => fusionMixedSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ)))
    (fun s => ∫ ω, (ENNReal.rpow
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![s * t, 0, 1] α₃) (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (s * t) ^ 2 ∂P)
    (fun s => ∫ ω, (ENNReal.rpow
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![s * t, 0, 1] α₃) (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (s * t) *
          gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω (s * t) ∂P)
    (-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1)) (-2 * p * (γ ^ 2 / 4) ^ 2)
    (p * (p + 1) * (γ ^ 2 / 4) ^ 2) (2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2) (bpzRR_oneRooted_pure_time_integrable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo hsq hα₁
      hα₂ hα₃ p hp (t : ℂ) hz0 hz4) (bpzRR_oneRooted_mixed_time_integrable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo hsq hα₁
      hα₂ hα₃ p hp (t : ℂ) hz0 hz4) (bpzRR_twoRooted_square_time_integrable (t : ℂ) hz0 hz4) (bpzRR_twoRooted_mixed_time_integrable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hlo hsq
      hα₁ hp (t : ℂ) hz0 hz4)
  have hae : (∫ s in Icc 0 1, ((1 - s : ℝ) : ℂ) * g2 (s * t)) =
      ∫ s in Icc 0 1, ((1 - s : ℝ) : ℂ) *
        (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
            fusionPureSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ)) +
          ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            fusionMixedSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ)) +
          star (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
            fusionPureSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ))) +
          ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            (∫ ω, (ENNReal.rpow
              (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![s * t, 0, 1] α₃)
              (-p - 2)).toReal *
                gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (s * t) ^ 2 ∂P) +
          ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            (∫ ω, (ENNReal.rpow
              (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![s * t, 0, 1] α₃)
              (-p - 2)).toReal *
                gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (s * t) *
                  gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω (s * t) ∂P) +
          star (((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            (∫ ω, (ENNReal.rpow
              (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![s * t, 0, 1] α₃)
              (-p - 2)).toReal *
                gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (s * t) ^ 2 ∂P))) := by
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [Measure.ae_ne volume 0] with s hs0 hs
    have h := hpt _ (mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0)) ht0) (mul_le_of_le_one_left ht0.le hs.2)
    rw [show ((s * t : ℝ) : ℂ) = (s : ℂ) * (t : ℂ) from Complex.ofReal_mul s t] at h
    rw [h]
  simp only [bpzRR_remainder_eq ht0 g2, hae, hsix, gammaHalfOneRootedTerm,
    gammaHalfTwoRootedTerm, gammaHalfRootedR3, gammaHalfTwoRootedP3]
  simp only [bpzRR_R1_eq, bpzRR_R2_eq, gammaHalfTwoRootedP1, gammaHalfTwoRootedP2]
  have hm : ∀ c I : ℂ, c * (t : ℂ) * star (t : ℂ) * I = c * ((t ^ 2 : ℝ) : ℂ) * I := by
    intro c I
    rw [mul_assoc c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
  rw [hm, hm, (Complex.ofReal_pow t 2).symm, bpzRR_star_cast_mul, bpzRR_star_cast_mul]
  ring

end DOZZ.Proofs

section

/-! # The `(1, 1)` entry of the expected second moment field of the degenerate mass

Take the degenerate charge `χ = γ/2`, so that `a = γχ/2 = γ²/4`, write `k` for the degenerate
four-point weight `bpzSoftWeight γ (γ/2) α₁ α₂ α₃ 0 u` (off `{0, 1}` it is the kernel
`gammaHalfKernel γ α₁ α₂ α₃ u`), `I = ∫ k dM` for its mass, `v = x - u` and `N = |v|²`. At
`ε = 0` and for a measure without atom at `u` the first and second derivative masses of the
softened mass, evaluated in the direction `1`, are given by the real parts of meromorphic
integrals. Indeed `-2a N^{a-1} Re v = -a (N^a / v + N^a / v̄)` and
`4a(a-1) N^{a-2} (Re v)² + 2a N^{a-1} = a(a-1) (N^a / v² + N^a / v̄²) + 2a² N^a / N`, so that

* `DI 1 = -a (Z + Z̄)` with `Z = ∫ k/(x - u)` and `Z̄ = conj Z`;
* `D²I 1 1 = a(a-1) (A + Ā) + 2a² B` with `A = ∫ k/(x - u)²` and `B = ∫ k/|x - u|²`.

Hence, pathwise, the `(1, 1)` entry of the second moment field
`s(s+1) I^{-s-2} DI ⊗ DI - s I^{-s-1} D²I` is the six-term expression
`-s a(a-1) I^{-s-1} (A + Ā) - 2s a² I^{-s-1} B + s(s+1) a² I^{-s-2} (Z² + 2 Z Z̄ + Z̄²)`
(`bpzRH_momField2_six`). Almost surely the Coulomb mass is the integral of `k` and `k` is the
kernel off the null set `{0, 1}`; each of the six terms is integrable (dominated by
`I^{-(s+1)} ∫ (1 + |x - u|^{-2}) k`, using the Cauchy–Schwarz bound for the squares), so the
expectation splits and gives `bpz_momField2_one_one_eq`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal ComplexConjugate

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-! ### Pointwise identities for the derivative integrands -/

/-- Pointwise: the first derivative integrand at `ε = 0` in the direction `1`. -/
theorem bpzRH_softDeriv_one (a w : ℝ) {x z : ℂ} (hxz : x ≠ z) :
    ((w * bpzSoftDeriv a 0 x z 1 : ℝ) : ℂ) =
      -(a : ℂ) * (((Complex.normSq (x - z) ^ a * w : ℝ) : ℂ) / (x - z) +
        ((Complex.normSq (x - z) ^ a * w : ℝ) : ℂ) / conj (x - z)) := by
  have hv : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hN := Complex.normSq_pos.mpr hv
  rw [bpzSoftDeriv_apply]
  simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Real.rpow_sub_one hN.ne']
  generalize x - z = v at *
  have hc : conj v ≠ 0 := (map_ne_zero _).mpr hv
  have hNc : Complex.normSq v = v * conj v := (Complex.mul_conj _).symm
  have hre : v.re = (v + conj v) / 2 := Complex.re_eq_add_conj _
  push_cast
  grind

/-- Pointwise: the second derivative integrand at `ε = 0` in the direction `(1, 1)`. -/
theorem bpzRH_softDeriv2_one_one (a w : ℝ) {x z : ℂ} (hxz : x ≠ z) :
    ((w * bpzSoftDeriv2 a 0 x z 1 1 : ℝ) : ℂ) =
      ((a * (a - 1) : ℝ) : ℂ) * (((Complex.normSq (x - z) ^ a * w : ℝ) : ℂ) / (x - z) ^ 2 +
        ((Complex.normSq (x - z) ^ a * w : ℝ) : ℂ) / conj (x - z) ^ 2) +
      ((2 * a ^ 2 : ℝ) : ℂ) * (((Complex.normSq (x - z) ^ a * w : ℝ) : ℂ) /
        ((‖x - z‖ ^ 2 : ℝ) : ℂ)) := by
  have hv : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hN : 0 < Complex.normSq (x - z) := Complex.normSq_pos.mpr hv
  rw [bpzSoftDeriv2_apply]
  simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Real.rpow_sub_one hN.ne', Real.rpow_sub hN, Real.rpow_two, ← Complex.normSq_eq_norm_sq]
  generalize x - z = v at *
  have hc : conj v ≠ 0 := (map_ne_zero _).mpr hv
  have hNc : Complex.normSq v = v * conj v := (Complex.mul_conj _).symm
  have hre : v.re = (v + conj v) / 2 := Complex.re_eq_add_conj _
  push_cast
  grind

/-! ### Conjugation and linearity of the expectation -/

/-- The complex conjugate of an integrable function is integrable. -/
theorem bpzRH_integrable_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : Integrable (fun x => conj (f x)) μ :=
  hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => (RCLike.norm_conj (f x)).le)

/-- Linearity of the expectation for the six-term combination: `c₁ g₁ + c₂ g₂ + conj (c₁ g₁) +
c₄ g₄ + c₅ g₅ + conj (c₄ g₄)` for integrable `g₁, g₂, g₄, g₅`. -/
theorem bpzRH_integral_six {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g1 g2 g4 g5 : Ω → ℂ}
    (h1 : Integrable g1 P) (h2 : Integrable g2 P) (h4 : Integrable g4 P) (h5 : Integrable g5 P)
    (c1 c2 c4 c5 : ℂ) :
    ∫ ω, (c1 * g1 ω + c2 * g2 ω + star (c1 * g1 ω) + c4 * g4 ω + c5 * g5 ω +
        star (c4 * g4 ω)) ∂P =
      c1 * ∫ ω, g1 ω ∂P + c2 * ∫ ω, g2 ω ∂P + star (c1 * ∫ ω, g1 ω ∂P) +
        c4 * ∫ ω, g4 ω ∂P + c5 * ∫ ω, g5 ω ∂P + star (c4 * ∫ ω, g4 ω ∂P) := by
  have i1 := h1.const_mul c1
  have i2 := h2.const_mul c2
  have i4 := h4.const_mul c4
  have i5 := h5.const_mul c5
  have j1 : Integrable (fun ω => star (c1 * g1 ω)) P := bpzRH_integrable_conj i1
  have j4 : Integrable (fun ω => star (c4 * g4 ω)) P := bpzRH_integrable_conj i4
  have s2 : Integrable (fun ω => c1 * g1 ω + c2 * g2 ω) P := i1.add i2
  have s3 : Integrable (fun ω => c1 * g1 ω + c2 * g2 ω + star (c1 * g1 ω)) P := s2.add j1
  have s4 : Integrable (fun ω => c1 * g1 ω + c2 * g2 ω + star (c1 * g1 ω) + c4 * g4 ω) P :=
    s3.add i4
  have s5 : Integrable (fun ω => c1 * g1 ω + c2 * g2 ω + star (c1 * g1 ω) + c4 * g4 ω +
      c5 * g5 ω) P := s4.add i5
  rw [integral_add s5 j4, integral_add s4 i5, integral_add s3 i4, integral_add s2 j1,
    integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  conv_lhs => lhs; lhs; lhs; rhs; equals star (c1 * ∫ ω, g1 ω ∂P) =>
    rw [← integral_const_mul]
    exact integral_conj
  conv_lhs => arg 2; equals star (c4 * ∫ ω, g4 ω ∂P) =>
    rw [← integral_const_mul]
    exact integral_conj

/-! ### The pathwise six-term identity -/

section Pathwise

variable {a : ℝ} {w k : ℂ → ℝ} {m : Measure ℂ} {z : ℂ}

/-- `k / (x - z)` is integrable. -/
theorem bpzRH_integrable_div1 (H : BPZWMData a w k m z) :
    Integrable (fun x => k x / (x - z)) m := by
  /- For a measure without an atom at the root `z`, the meromorphic integrand
`|x − z|^{2a} w(x) / (z − x)` is integrable as soon as `w(x) |x − z|^{2a−1}` is. -/
  have h : Integrable (fun x => (Complex.normSq (x - z) ^ a * w x : ℝ) / (z - x)) m := by
    refine Integrable.mono' (bpzWM_integrable_w1 H) ?_ ?_
    · simpa using (bpz_measurable_div_root_pow a H.hw z 1).aestronglyMeasurable
    · filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
      simpa using (bpz_norm_div_root_pow a 1 (H.hw0 x) hx).le
  simp only [bpzWM_normSq_eq H] at h
  refine h.neg.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.neg_apply]
  grind

/-- `k / (x - z)^2` is integrable. -/
theorem bpzRH_integrable_div2 (H : BPZWMData a w k m z) :
    Integrable (fun x => k x / (x - z) ^ 2) m := by
  /- For a measure without an atom at the root `z`, the meromorphic integrand
`|x − z|^{2a} w(x) / (z − x)²` is integrable as soon as `w(x) |x − z|^{2a−2}` is. -/
  have h : Integrable (fun x => (Complex.normSq (x - z) ^ a * w x : ℝ) / (z - x) ^ 2) m := by
    refine Integrable.mono' (bpzWM_integrable_w2 H) ?_ ?_
    · exact (bpz_measurable_div_root_pow a H.hw z 2).aestronglyMeasurable
    · filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
      exact (bpz_norm_div_root_pow a 2 (H.hw0 x) hx).le
  simp only [bpzWM_normSq_eq H] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  show k x / (z - x) ^ 2 = k x / (x - z) ^ 2
  ring

/-- `k / conj (x - z)^2` is integrable. -/
theorem bpzRH_integrable_div2_conj (H : BPZWMData a w k m z) :
    Integrable (fun x => k x / conj (x - z) ^ 2) m :=
  (bpzRH_integrable_conj (bpzRH_integrable_div2 H)).congr (Eventually.of_forall fun x => by
    simp)

/-- The modulus of the mixed kernel `k / |x - z|²` is that of `k / (x - z)^2`. -/
theorem bpzRH_norm_mixed (x z : ℂ) (k : ℝ) :
    ‖k / ((‖x - z‖ ^ 2 : ℝ) : ℂ)‖ = ‖k / (x - z) ^ 2‖ := by
  simp

/-- `k / |x - z|²` is integrable. -/
theorem bpzRH_integrable_mixed (H : BPZWMData a w k m z) :
    Integrable (fun x => ((k x : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ)) m := by
  refine (bpzRH_integrable_div2 H).mono ?_ (Eventually.of_forall fun x =>
    (bpzRH_norm_mixed x z _).le)
  exact ((Complex.measurable_ofReal.comp (bpzWM_measurable_k H)).div
    (Complex.measurable_ofReal.comp
      ((measurable_id.sub_const z).norm.pow_const 2))).aestronglyMeasurable

/-- The first derivative mass at `ε = 0` evaluated in a direction. -/
theorem bpzRH_massDeriv_apply (H : BPZWMData a w k m z) (h : ℂ) :
    bpzSoftMassDeriv a 0 w m z h = ∫ x, w x * bpzSoftDeriv a 0 x z h ∂m := by
  unfold bpzSoftMassDeriv
  rw [ContinuousLinearMap.integral_apply (bpz_integrable_softDeriv_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w1 H)) h]
  rfl

/-- The second derivative mass at `ε = 0` evaluated in two directions. -/
theorem bpzRH_massDeriv2_apply (H : BPZWMData a w k m z) (h l : ℂ) :
    bpzSoftMassDeriv2 a 0 w m z h l = ∫ x, w x * bpzSoftDeriv2 a 0 x z h l ∂m := by
  have hI := bpz_integrable_softDeriv2_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w2 H)
  unfold bpzSoftMassDeriv2
  rw [ContinuousLinearMap.integral_apply hI h,
    ContinuousLinearMap.integral_apply (hI.apply_continuousLinearMap h) l]
  rfl

/-- `k / conj (x - z)` integrates to the conjugate of `∫ k / (x - z)`. -/
theorem bpzRH_integral_div1_conj (k : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ∫ x, k x / conj (x - z) ∂m = conj (∫ x, k x / (x - z) ∂m) := by
  simp [← integral_conj]

/-- `k / conj (x - z)^2` integrates to the conjugate of `∫ k / (x - z)^2`. -/
theorem bpzRH_integral_div2_conj (k : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ∫ x, k x / conj (x - z) ^ 2 ∂m =
      conj (∫ x, k x / (x - z) ^ 2 ∂m) := by
  simp [← integral_conj]

/-- The second derivative mass in the direction `(1, 1)` is `a(a-1) (A + conj A) + 2a² B`, with
`A = ∫ k/(x - z)²` and `B = ∫ k/|x - z|²`. -/
theorem bpzRH_deriv2_one_one_cast (H : BPZWMData a w k m z) :
    (bpzSoftMassDeriv2 a 0 w m z 1 1 : ℂ) =
      (a * (a - 1) : ℝ) * ((∫ x, k x / (x - z) ^ 2 ∂m) +
        conj (∫ x, k x / (x - z) ^ 2 ∂m)) +
      ((2 * a ^ 2 : ℝ) : ℂ) * ∫ x, ((k x : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ) ∂m := by
  rw [bpzRH_massDeriv2_apply H, ← integral_complex_ofReal, ← bpzRH_integral_div2_conj,
    ← integral_add (bpzRH_integrable_div2 H) (bpzRH_integrable_div2_conj H),
    ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · refine integral_congr_ae ?_
    filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
    rw [bpzRH_softDeriv2_one_one a _ hx, bpzWM_normSq_eq H x]
  · exact ((bpzRH_integrable_div2 H).add (bpzRH_integrable_div2_conj H)).const_mul _
  · exact (bpzRH_integrable_mixed H).const_mul _

/-- The second moment field in the direction `(1, 1)`. -/
theorem bpzRH_momField2_apply (a s : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    bpzMomField2 a s 0 w w m z 1 1 =
      s * (s + 1) * bpzSoftMassReal a 0 w m z ^ (-s - 2) *
          (bpzSoftMassDeriv a 0 w m z 1 * bpzSoftMassDeriv a 0 w m z 1) +
        -s * bpzSoftMassReal a 0 w m z ^ (-s - 1) * bpzSoftMassDeriv2 a 0 w m z 1 1 := by
  rfl

/-- **The pathwise six-term identity.** For `ε = 0` and a measure without atom at the root, the
`(1, 1)` entry of the second moment field is the six-term expression in the meromorphic
integrals `Z = ∫ k/(x - z)`, `A = ∫ k/(x - z)²`, `B = ∫ k/|x - z|²` and the mass `I = ∫ k`. -/
theorem bpzRH_momField2_six (H : BPZWMData a w k m z) (s : ℝ) :
    (bpzMomField2 a s 0 w w m z 1 1 : ℂ) =
      ((-s * a * (a - 1) : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 1) : ℝ) : ℂ) *
          ∫ x, ((k x : ℝ) : ℂ) / (x - z) ^ 2 ∂m) +
      ((-2 * s * a ^ 2 : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 1) : ℝ) : ℂ) *
          ∫ x, ((k x : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ) ∂m) +
      star (((-s * a * (a - 1) : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 1) : ℝ) : ℂ) *
          ∫ x, ((k x : ℝ) : ℂ) / (x - z) ^ 2 ∂m)) +
      ((s * (s + 1) * a ^ 2 : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 2) : ℝ) : ℂ) *
          (∫ x, ((k x : ℝ) : ℂ) / (x - z) ∂m) ^ 2) +
      ((2 * s * (s + 1) * a ^ 2 : ℝ) : ℂ) * (((∫ x, k x ∂m) ^ (-s - 2) : ℝ) *
          (∫ x, k x / (x - z) ∂m) * conj (∫ x, k x / (x - z) ∂m)) +
      star (((s * (s + 1) * a ^ 2 : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 2) : ℝ) : ℂ) *
          (∫ x, ((k x : ℝ) : ℂ) / (x - z) ∂m) ^ 2)) := by
  rw [bpzRH_momField2_apply, bpzWM_softMassReal_eq H]
  /- The first derivative mass in the direction `1` is `-a (Z + conj Z)`, `Z = ∫ k/(x - z)`. -/
  have hD :
      bpzSoftMassDeriv a 0 w m z 1 = -a *
        ((∫ x, k x / (x - z) ∂m) + conj (∫ x, k x / (x - z) ∂m)) := by
    rw [bpzRH_massDeriv_apply H, ← integral_complex_ofReal, ← bpzRH_integral_div1_conj,
      ← integral_add (bpzRH_integrable_div1 H) ((bpzRH_integrable_conj (bpzRH_integrable_div1 H)).congr (Eventually.of_forall fun x => by
        simp)),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
    rw [bpzRH_softDeriv_one a _ hx, bpzWM_normSq_eq H x]
  have hD2 := bpzRH_deriv2_one_one_cast H
  generalize (∫ x, k x / (x - z) ∂m) = Z at hD ⊢
  generalize (∫ x, k x / (x - z) ^ 2 ∂m) = A at hD2 ⊢
  generalize (∫ x, ((k x : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ) ∂m) = B at hD2 ⊢
  generalize ((∫ x, k x ∂m) ^ (-s - 1)) = I1
  generalize ((∫ x, k x ∂m) ^ (-s - 2)) = I2
  generalize bpzSoftMassDeriv a 0 w m z 1 = D at *
  generalize bpzSoftMassDeriv2 a 0 w m z 1 1 = D2 at *
  simp only [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal]
  push_cast at hD hD2 ⊢
  rw [hD, hD2]
  ring

/-- `|∫ k / |x - z|²| ≤ ∫ w |x - z|^{2a-2}`. -/
theorem bpzRH_norm_Jmixed_le (H : BPZWMData a w k m z) :
    ‖∫ x, ((k x : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ) ∂m‖ ≤
      ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m := by
  refine norm_integral_le_of_norm_le (bpzWM_integrable_w2 H) ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
  have h := bpz_norm_div_root_pow a 2 (H.hw0 x) hx
  rw [bpzWM_normSq_eq H x] at h
  rw [bpzRH_norm_mixed]
  convert h.le using 3
  ring

end Pathwise

/-! ### The kernel and the Coulomb mass -/

section Kernel

variable {γ α₁ α₂ α₃ : ℝ}

/-- Integrals against `gammaHalfKernel` are integrals against the degenerate weight, for a
measure without atoms at `0` and `1`. -/
theorem bpzRH_integral_kernel_eq {μ : Measure ℂ} (h0 : μ {0} = 0) (h1 : μ {1} = 0) (u : ℂ)
    (d : ℂ → ℂ) :
    ∫ x, gammaHalfKernel γ α₁ α₂ α₃ u x / d x ∂μ =
      ∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x / d x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton h0, bpz_ae_ne_of_measure_singleton h1]
    with x hx0 hx1
  congr 2
  symm
  rw [bpzSoftWeight_zero]
  unfold bpzBaseWeight gammaHalfKernel
  rw [Real.rpow_neg (norm_pos_iff.mpr hx0).le,
    Real.rpow_neg (norm_pos_iff.mpr (sub_ne_zero.mpr hx1)).le]
  conv_lhs => arg 1; arg 2; equals γ ^ 2 / 2 => ring
  ring

/-- The real powers of the Coulomb mass, for a measure without atoms at `u, 0, 1`. -/
theorem bpzRH_coulombMass_rpow_toReal {μ : Measure ℂ} {u : ℂ} (hu : μ {u} = 0) (h0 : μ {0} = 0)
    (h1 : μ {1} = 0) (r : ℝ) :
    (coulombMass γ μ ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ r).toReal =
      (∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂μ) ^ r := by
  rw [← ENNReal.toReal_rpow]
  have h := coulombMass_eq_lintegral_bpzSoftWeight (γ := γ) (χ := γ / 2) (α₁ := α₁)
    (α₂ := α₂) (α₃ := α₃) μ u hu h0 h1
  rw [← neg_div] at h
  rw [h, ← bpzSoftI_eq_integral, bpzSoftI_eq_toReal]
  rfl

/-- The root kernel integral `gammaHalfRootKernelZ` is `∫ k/(x - u)` for a measure without atoms
at `0` and `1`. -/
theorem bpzRH_Z_eq {Ω : Type*} {M : Ω → Measure ℂ} {ω : Ω} {u : ℂ} (h0 : M ω {0} = 0)
    (h1 : M ω {1} = 0) :
    gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u =
      ∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x / (x - u) ∂M ω :=
  bpzRH_integral_kernel_eq h0 h1 u _

end Kernel

/-- The conjugate-root kernel integral is the conjugate of the root kernel integral. -/
theorem bpzRH_bar_eq_conj {Ω : Type*} (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (ω : Ω) (z : ℂ) :
    gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω z = conj (gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω z) := by
  unfold gammaHalfRootKernelBar gammaHalfRootKernelZ
  simp [← integral_conj]

/-! ### Integrability of the six terms -/

section Integrability

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- `∫ k/(z - x) = -∫ k/(x - z)`. -/
theorem bpzRH_integral_div_neg (k : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ∫ x, k x / (z - x) ∂m = -∫ x, k x / (x - z) ∂m := by
  rw [← integral_neg]
  grind

/-- `I^{-s-2} (∫ k/(x - z))²` is integrable. -/
theorem bpzRH_integrable_T2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 2) : ℝ) *
        (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x / (x - z) ∂M ω) ^ 2) P := by
  refine (bpzWM_integrable_T2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1).congr
    (Eventually.of_forall fun ω => ?_)
  simp only
  rw [bpzRH_integral_div_neg, neg_sq]

/-- `I^{-s-2} ∫ k/(x - z) · conj (∫ k/(x - z))` is integrable. -/
theorem bpzRH_integrable_T5 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 2) : ℝ) : ℂ) *
        (∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (x - z) ∂M ω) *
        conj (∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (x - z) ∂M ω)) P := by
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  /- The root kernel integral `∫ k/(x - z) dM` is a measurable function of the chaos. -/
  have hZ := (bpz_stronglyMeasurable_integral_measure
    ((Complex.measurable_ofReal.comp hkm).div
      (measurable_id.sub_const z)).stronglyMeasurable).measurable.comp hMm
  refine (bpzRH_integrable_T2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1).norm.mono' ?_ (Eventually.of_forall fun ω => ?_)
  · exact (((Complex.measurable_ofReal.comp (((measurable_integral_measure hkm).comp hMm).pow_const _)).mul hZ).mul
      (Complex.continuous_conj.measurable.comp hZ)).aestronglyMeasurable
  · simp only [norm_mul, RCLike.norm_conj, norm_pow]
    rw [mul_assoc, sq]

/-- `I^{-s-1} ∫ k/|x - z|²` is integrable. -/
theorem bpzRH_integrable_Tmixed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) *
        ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ) ∂M ω) P := by
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  refine Integrable.mono' (bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1) ?_ ?_
  · exact ((Complex.measurable_ofReal.comp (((measurable_integral_measure hkm).comp hMm).pow_const _)).mul
      ((bpz_stronglyMeasurable_integral_measure
        
        ((Complex.measurable_ofReal.comp hkm).div (Complex.measurable_ofReal.comp
          ((measurable_id.sub_const z).norm.pow_const 2))).stronglyMeasurable).measurable.comp hMm)).aestronglyMeasurable
  · filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
      with ω ⟨H, hI⟩
    /- The pathwise bound `|I^{-s-1} ∫ k/|x - z|²| ≤ I^{-(s+1)} ∫ (1 + |x - z|^{-2}) k`. -/
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hI.le _)]
    conv_rhs => lhs; rhs; equals -s - 1 => ring
    exact mul_le_mul_of_nonneg_left ((bpzRH_norm_Jmixed_le H).trans (bpzWM_n2_le H))
      (Real.rpow_nonneg hI.le _)

/-- `I^{-s-1} ∫ k/(x - z)²` is integrable. -/
theorem bpzRH_integrable_T1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) *
        ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x / (x - z) ^ 2 ∂M ω) P := by
  refine (bpzWM_integrable_T1 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1).congr
    (Eventually.of_forall fun ω => ?_)
  simp [show ∀ x : ℂ, (z - x) ^ 2 = (x - z) ^ 2 from fun x => by ring]

end Integrability

/-! ### The expected `(1, 1)` entry -/

/-- **The `(1, 1)` entry of the expected second moment field.** For the degenerate charge
`χ = γ/2` (so `a = γ²/4`) the `(1, 1)` entry of the expectation of the second moment field
`s(s+1) I^{-s-2} DI ⊗ DI - s I^{-s-1} D²I` of the softened mass at `ε = 0` is the six-term
combination of the fusion spatial expectations `fusionPureSpatial`, `fusionMixedSpatial`
(over the whole plane), the second-order moments of the root kernels `Z = gammaHalfRootKernelZ`,
`Z̄ = gammaHalfRootKernelBar`, and their conjugates. -/
theorem bpz_momField2_one_one_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hMm : Measurable M) (α₁ α₂ α₃ : ℝ)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {p : ℝ} (hp : 0 ≤ p) {u : ℂ}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    ((∫ ω, bpzMomField2 (γ * (γ / 2) / 2) p 0 (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃)
        (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) u ∂P) 1 1 : ℂ) =
      ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
          fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ u +
        ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * fusionMixedSpatial P M γ α₁ α₂ α₃ p Set.univ u +
        star (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
          fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ u) +
        (p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) *
          (∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 ∂P) +
        ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
          (∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u *
              gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u ∂P) +
        star ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) *
          (∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 ∂P)) := by
  have hχ : 0 < γ / 2 := by positivity
  have ha1 : γ * (γ / 2) / 2 ≤ 1 := by
    have h := mul_le_mul hγ2.le hγ2.le hγ.le (by norm_num)
    linarith
  have hnoat := gmc_noAtoms_ae P X hX γ hγ hγ2 M hM hMm
  have hint := (bpz_wirt2L_momField2_zero P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0
    hu1).1
  conv_lhs => rhs; rw [ContinuousLinearMap.integral_apply hint 1,
    ContinuousLinearMap.integral_apply (hint.apply_continuousLinearMap 1) 1]
  rw [← integral_complex_ofReal]
  have e1 : ∀ ω, (∀ x, M ω {x} = 0) →
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal *
        (∫ x in Set.univ, gammaHalfKernel γ α₁ α₂ α₃ u x / (x - u) ^ 2 ∂M ω) =
      ((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 1) : ℝ) *
        ∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x / (x - u) ^ 2 ∂M ω := by
    intro ω hω
    rw [bpzRH_coulombMass_rpow_toReal (hω u) (hω 0) (hω 1), Measure.restrict_univ,
      bpzRH_integral_kernel_eq (hω 0) (hω 1) u (fun x => (x - u) ^ 2)]
  have e2 : ∀ ω, (∀ x, M ω {x} = 0) →
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal *
        (∫ x in Set.univ, (gammaHalfKernel γ α₁ α₂ α₃ u x : ℂ) / (‖x - u‖ ^ 2 : ℝ) ∂M ω) =
      (((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 1) : ℝ) : ℂ) *
        ∫ x, ((bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x : ℝ) : ℂ) / ((‖x - u‖ ^ 2 : ℝ) : ℂ) ∂M ω := by
    intro ω hω
    rw [bpzRH_coulombMass_rpow_toReal (hω u) (hω 0) (hω 1), Measure.restrict_univ,
      bpzRH_integral_kernel_eq (hω 0) (hω 1) u (fun x => ((‖x - u‖ ^ 2 : ℝ) : ℂ))]
  have e4 : ∀ ω, (∀ x, M ω {x} = 0) →
      (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
          (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 =
      ((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 2) : ℝ) *
        (∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x / (x - u) ∂M ω) ^ 2 := by
    intro ω hω
    exact bpzRH_Z_eq (hω 0) (hω 1) ▸ congrArg (fun r : ℝ => (r : ℂ) * _)
      (bpzRH_coulombMass_rpow_toReal (hω u) (hω 0) (hω 1) _)
  have e5 : ∀ ω, (∀ x, M ω {x} = 0) →
      (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
          (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u *
        gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u =
      ((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 2) : ℝ) *
        (∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x / (x - u) ∂M ω) *
        conj (∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x / (x - u) ∂M ω) := by
    intro ω hω
    rw [bpzRH_bar_eq_conj, bpzRH_Z_eq (hω 0) (hω 1)]
    exact congrArg (fun r : ℝ => (r : ℂ) * _ * _)
      (bpzRH_coulombMass_rpow_toReal (hω u) (hω 0) (hω 1) _)
  have hae : ∀ᵐ ω ∂P, (bpzMomField2 (γ * (γ / 2) / 2) p 0
        (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) u 1 1 : ℂ) =
      ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
          ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal *
            (∫ x in Set.univ, gammaHalfKernel γ α₁ α₂ α₃ u x / (x - u) ^ 2 ∂M ω)) +
        ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
          ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal *
            (∫ x in Set.univ, (gammaHalfKernel γ α₁ α₂ α₃ u x : ℂ) / (‖x - u‖ ^ 2 : ℝ) ∂M ω)) +
        star (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
          ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal *
            (∫ x in Set.univ, gammaHalfKernel γ α₁ α₂ α₃ u x / (x - u) ^ 2 ∂M ω))) +
        (p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) *
          ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2) +
        ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
          ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u *
              gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u) +
        star ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) *
          ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2)) := by
    filter_upwards [hnoat, (bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hu0 hu1)] with ω hω ⟨H, hI⟩
    rw [bpzRH_momField2_six H p, e1 ω hω, e2 ω hω, e4 ω hω, e5 ω hω,
      show γ ^ 2 / 4 = γ * (γ / 2) / 2 by ring]
  unfold fusionPureSpatial fusionMixedSpatial
  rw [integral_congr_ae hae]
  exact bpzRH_integral_six ((bpzRH_integrable_T1 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0 hu1).congr (hnoat.mono fun ω hω => (e1 ω hω).symm)) ((bpzRH_integrable_Tmixed P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0 hu1).congr (hnoat.mono fun ω hω => (e2 ω hω).symm)) ((bpzRH_integrable_T2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0 hu1).congr (hnoat.mono fun ω hω => (e4 ω hω).symm)) ((bpzRH_integrable_T5 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0 hu1).congr (hnoat.mono fun ω hω => (e5 ω hω).symm)) _ _ _ _

end DOZZ.Proofs

end
