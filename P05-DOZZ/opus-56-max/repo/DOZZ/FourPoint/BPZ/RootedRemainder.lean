module

public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Reflected.SpatialBoundary
public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.FourPoint.TwoRootedDomination
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.FourPoint.Fusion.ExteriorExpectation
public import DOZZ.FourPoint.Fusion.ExteriorMixedExpectation
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.Fusion.LocalSpatialBound
public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.FourPoint.Fusion.MixedSpatialSplit
public import DOZZ.FourPoint.Fusion.RootOnlyConvergence
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.TaylorExterior
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Hypergeom.Planar.RieszConvolution
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate

namespace DOZZ.Proofs

variable {μ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} {f : ℝ → ℂ}
  (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) (hsq : 2 < γ ^ 2) (hlo : γ / 2 < α₁) (hα₂ : α₂ < Q γ)
  (hα₁ : α₁ < 2 / γ) (hα₃ : α₃ < Q γ) {p : ℝ} (hp : 0 ≤ p) {z : ℂ} (hz : z ≠ 0)
  (hz4 : ‖z‖ ≤ 1 / 4)

/-- Complex conjugation preserves integrability. -/
theorem bpzRR_integrable_star (hf : Integrable f μ) :
    Integrable (fun x => star (f x)) μ :=
  hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (by simp)

/-- The integral commutes with complex conjugation. -/
theorem bpzRR_integral_star :
    ∫ x, star (f x) ∂μ = star (∫ x, f x ∂μ) := integral_conj

/-- Conjugating a product with two real factors pulls the factors out. -/
theorem bpzRR_star_cast_mul (c T : ℝ) (I : ℂ) :
    star (c * T * I) = T * star (c * I) := by
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

include hX hγ hγ2 hM

/-- The Coulomb expectation of a product of two spatial integrals is measurable in the moving
insertion point. -/
theorem bpzRR_pair_measurable (s : ℝ) {H₁ H₂ : ℂ × ℂ → ℂ} (hH₁ : Measurable H₁) (hH₂ : Measurable H₂) :
    Measurable (fun z : ℂ => ∫ ω,
      ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal : ℂ) *
        (∫ x, H₁ (z, x) ∂M ω) * (∫ x, H₂ (z, x) ∂M ω) ∂P) := by
  let _  := hX.1
  obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  let I := fun q : ℂ × Ω => ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ q.1 x) ∂N q.2
  have hFn : Measurable (fun z : ℂ => ∫ ω, ((I (z, ω) ^ s).toReal : ℂ) *
      (∫ x, H₁ (z, x) ∂N ω) * (∫ x, H₂ (z, x) ∂N ω) ∂P) :=
    ((((Complex.measurable_ofReal.comp ((show Measurable I by
      apply measurable_lintegral_finite_family (hN.comp measurable_snd) (fun q => hfN q.2) (f := fun q : (ℂ × Ω) × ℂ => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ q.1.1 q.2))
      simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp
        ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).pow_const s).ennreal_toReal).mul (by
      apply fusion_measurable_integral_finite_family (hN.comp measurable_snd) (fun q => hfN q.2) (f := fun q : (ℂ × Ω) × ℂ => H₁ (q.1.1, q.2))
      fun_prop)).mul
      (by
      apply fusion_measurable_integral_finite_family (hN.comp measurable_snd) (fun q => hfN q.2) (f := fun q : (ℂ × Ω) × ℂ => H₂ (q.1.1, q.2))
      fun_prop)).stronglyMeasurable.integral_prod_right').measurable
  have heq : (fun z  => ∫ ω,
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal *
        (∫ x, H₁ (z, x) ∂M ω) * (∫ x, H₂ (z, x) ∂M ω) ∂P) =
      (fun z  => ∫ ω, (I (z, ω) ^ s).toReal *
        (∫ x, H₁ (z, x) ∂N ω) * (∫ x, H₂ (z, x) ∂N ω) ∂P) := by
    funext z
    apply integral_congr_ae
    filter_upwards [he, gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hω hωz hω0 hω1
    rw [Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z hωz hω0 hω1), hω]
  measurability

include hlo hα₁ hp

/-- The positive two-rooted majorant obeys the scaling power `‖w‖ ^ (γ² / 2 - γ α₁)` on the whole
punctured quarter disk, with a constant independent of `w`. The exterior region is bounded, and
the half-unit disk is bounded by the one-root rooting bound and the planar integral. -/
theorem bpzRR_majorant_bound :
    ∃ C , 0 < C ∧ ∀ w , w ≠ 0 → ‖w‖ ≤ 1 / 4 →
      gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p w ≤
        ENNReal.ofReal (C * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)) := by
  obtain ⟨Ce, hCe, hext⟩ := twoRooted_exterior_bound hX hγ hγ2 hM α₁ α₂ α₃ hp
  obtain ⟨C₀, hC₀, hsp⟩ := twoRooted_annular_spatial_bound hX hγ hγ2 hM α₁ α₂ α₃ hp
  obtain ⟨C₁, hC₁, hball⟩ :=  show ∃ C , 0 < C ∧ ∀ w : ℂ, w ≠ 0 → ∫⁻ x in Metric.ball (0 : ℂ) (1 / 2), ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ w x / ‖x - w‖ ^ 2) ≤ ENNReal.ofReal (C * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)) by
      have hβ : γ ^ 2 / 2 < γ * α₁ := by
        nlinarith
      have hβ2 : γ * α₁ < 2 := by
        have h := (lt_div_iff₀ hγ).mp hα₁
        linarith
      obtain ⟨Cr, hCr⟩ : ∃ Cr , ∀ w : ℂ, w ≠ 0 →
          ∫ u , planarMixedKernel (γ ^ 2 / 2) (γ * α₁) w u =
            Cr * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁) :=
        ⟨_, fun w hw => (integral_congr_ae ((show ∀ w : ℂ, (fun u : ℂ => planarMixedKernel (γ ^ 2 / 2) (γ * α₁) w u) =ᵐ[volume]
           fun u => ‖u‖ ^ (-(γ * α₁)) * ‖u - w‖ ^ (γ ^ 2 / 2 - 2)  by
          intro w
          filter_upwards [Measure.ae_ne volume (0 : ℂ)] with u hu
          change ‖u - w‖ ^ (γ ^ 2 / 2 - 2) / ‖u‖ ^ (γ * α₁) = _
          grind [Real.rpow_neg]) w)).trans
          (positive_riesz_convolution_integral (by positivity) hβ hβ2 w hw)⟩
      refine ⟨2 ^ |γ * α₂| * |Cr| + 1, by positivity, ?_⟩
      intro w hw
      have hN : 0 ≤ ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁) := Real.rpow_nonneg (norm_nonneg _) _
      calc
        _ ≤ ENNReal.ofReal (2 ^ |γ * α₂| * (Cr * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁))) := (LE.le.trans (by
apply lintegral_mono_ae
filter_upwards [ae_restrict_mem measurableSet_ball,
ae_restrict_of_ae (Measure.ae_ne volume (0 : ℂ)),
ae_restrict_of_ae (Measure.ae_ne volume w)] with x hx hx0 hxw
exact ENNReal.ofReal_le_ofReal (fusion_localSecondKernel_bound (γ := γ) α₁ α₂ α₃ w (by simp_all) hx0 hxw)) (setLIntegral_le_lintegral ..)).trans_eq ((ofReal_integral_eq_lintegral_ofReal ((planar_mixed_integral (by positivity) hβ hβ2 w hw).1.const_mul _)
(ae_of_all _ fun x => mul_nonneg (by positivity) ( fun x => by
unfold planarMixedKernel
positivity  x))).symm.trans (by grind [integral_const_mul]))
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          exact Eq.trans_le (by ring) ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self Cr) (by positivity)) hN).trans (mul_le_mul_of_nonneg_right (by linarith) hN)) 
  refine ⟨64 * (Ce + C₀ * C₁), by positivity, ?_⟩
  intro w hw hw4
  have hn  := norm_pos_iff.mpr hw
  have hexp : γ ^ 2 / 2 - γ * α₁ ≤ 0 := by
    nlinarith
  have hpow : 1 ≤ ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hn (hw4.trans (by norm_num)) hexp
  let Y  := (Ce + C₀ * C₁) * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)
  have h0 : gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p w
      (Metric.ball (0 : ℂ) (1 / 2))ᶜ ≤ ENNReal.ofReal Y := by
    refine (hext w hw4).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (le_mul_of_one_le_right hCe.le hpow).trans (mul_le_mul_of_nonneg_right (by bound) (by positivity))
  have h1 : gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p w
      _ ≤ ENNReal.ofReal Y := (hsp w hw4 _ measurableSet_ball fun x hx => (show ‖x‖ < 1 / 2 by simp_all).le).trans ((mul_le_mul' le_rfl (hball w hw)).trans ((ENNReal.ofReal_mul hC₀.le).symm.trans_le (ENNReal.ofReal_le_ofReal (by
                                                                                                                                     nlinarith))))
  let B  := ![(Metric.ball (0 : ℂ) (1 / 2))ᶜ, Metric.ball 0 (1 / 2),
    Metric.ball 0 (1 / 2), Metric.ball 0 (1 / 2)]
  calc
    _ ≤ ENNReal.ofReal (64 * Y) := ((twoRooted_region_cover  hX α₁ hγ hM hγ2 α₂ α₃ p B (by
intro i
fin_cases i
· exact measurableSet_ball.compl
· exact measurableSet_ball
· exact measurableSet_ball
· exact measurableSet_ball) (by
apply Set.eq_univ_of_forall
intro x
rw [Set.mem_iUnion]
by_cases hx : x ∈ Metric.ball (0 : ℂ) (1 / 2)
· exact ⟨1, hx⟩
· exact ⟨0, hx⟩)).trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => (show ∀ i, gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p w (B i) ≤
ENNReal.ofReal Y by
intro i
fin_cases i
· assumption
· assumption
· assumption
assumption) i))).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64), ← mul_assoc]
          norm_num)
    _ = _ := by
      congr 1
      ring

include hsq hα₂ hα₃ hz hz4

/-- The weighted time integrand of `r₁` is integrable on `[0, 1]`: the local part has the power
bound `‖w‖ ^ (γ² / 2 - γ α₁)` and the exterior part is bounded. -/
theorem bpzRR_oneRooted_pure_time_integrable :
    IntegrableOn (fun s  => (1 - s : ℝ) *
      fusionPureSpatial P M γ α₁ α₂ α₃ p univ (s * z)) (Icc 0 1) volume := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := fusionPureSpatial P M γ α₁ α₂ α₃ p univ
  let L := fusionPureSpatial P M γ α₁ α₂ α₃ p B
  let E := fusionPureSpatial P M γ α₁ α₂ α₃ p Bᶜ
  obtain ⟨CL, _, hbL⟩ := fusion_localR1_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (p := p) hX hγ hγ2 hM α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ hp
  obtain ⟨CE, _, hbE⟩ := fusion_exteriorR1_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) hX hγ hγ2 hM hα₁ hα₂ hα₃ hp
  obtain ⟨-, hβ, -, hβe, -, -⟩ := fusion_taylor_parameters (γ := γ) α₁ hγ hα₁ hlo hsq
  have he : -1 < γ ^ 2 / 2 - γ * α₁ := by linarith
  have hLm := fusionPureSpatial_measurable (P := P) (X := X) (γ := γ) (M := M) (B := B) hX hγ hγ2 hM Metric.isOpen_ball.measurableSet α₁ α₂ α₃ p
  have hEm := fusionPureSpatial_measurable (P := P) (X := X) (γ := γ) (M := M) (B := Bᶜ) hX hγ hγ2 hM Metric.isOpen_ball.measurableSet.compl α₁ α₂ α₃ p
  have hL := fusion_time_integrable_of_power_bound (F := L) (r := 1 / 4) (z := z) hLm CL _ he hbL hz hz4
  have hE := fusion_time_integrable_of_power_bound (F := E) (r := 1 / 4) (z := z) hEm CE 0 (by norm_num)  fun w hw hw4 => by
      simp_all [E, B, fusionPureSpatial]  hz hz4
  have hsplit : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1),
      F (t * z) = L (t * z) + E (t * z) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht ht0
    have htz  := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz
    have htz4 : ‖t * z‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz4
    simpa only [F, L, E, fusionPureSpatial, Measure.restrict_univ] using
      fusion_pureSpatial_expectation_split (P := P) (X := X) (M := M) (p := p) γ α₁ α₂ α₃ _ hX hγ hγ2 hM hβ hα₁ hα₂ hα₃ hp htz htz4
  refine (hL.add hE).congr ?_
  filter_upwards [hsplit] with t ht
  show (1 - t : ℝ) * L _ + (1 - t : ℝ) * E _ =
    (1 - t : ℝ) * F _
  grind

/-- The weighted time integrand of `r₂` is integrable on `[0, 1]`: the local part has the power
bound `‖w‖ ^ (γ² / 2 - γ α₁)` and the exterior part is bounded. -/
theorem bpzRR_oneRooted_mixed_time_integrable :
    IntegrableOn (fun s  => (1 - s : ℝ) *
      fusionMixedSpatial P M γ α₁ α₂ α₃ p univ (s * z)) (Icc 0 1) volume := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := fusionMixedSpatial P M γ α₁ α₂ α₃ p univ
  let L := fusionMixedSpatial P M γ α₁ α₂ α₃ p B
  let E := fusionMixedSpatial P M γ α₁ α₂ α₃ p Bᶜ
  obtain ⟨CL, _, hbL⟩ := fusion_localR2_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (p := p) hX hγ hγ2 hM α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ hp
  obtain ⟨CE, _, hbE⟩ := fusion_exteriorR2_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) hX hγ hγ2 hM hα₁ hα₂ hα₃ hp
  obtain ⟨-, hβ, -, hβe, -, -⟩ := fusion_taylor_parameters (γ := γ) α₁ hγ hα₁ hlo hsq
  have he : -1 < γ ^ 2 / 2 - γ * α₁ := by linarith
  have hLm := fusionMixedSpatial_measurable (P := P) (X := X) (γ := γ) (M := M) (B := B) hX hγ hγ2 hM Metric.isOpen_ball.measurableSet α₁ α₂ α₃ p
  have hEm := fusionMixedSpatial_measurable (P := P) (X := X) (γ := γ) (M := M) (B := Bᶜ) hX hγ hγ2 hM Metric.isOpen_ball.measurableSet.compl α₁ α₂ α₃ p
  have hL := fusion_time_integrable_of_power_bound (F := L) (r := 1 / 4) (z := z) hLm CL _ he hbL hz hz4
  have hE := fusion_time_integrable_of_power_bound (F := E) (r := 1 / 4) (z := z) hEm CE 0 (by norm_num)  fun w hw hw4 => by
      simp_all [E, B, fusionMixedSpatial]  hz hz4
  have hsplit : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1),
      F (t * z) = L (t * z) + E (t * z) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht ht0
    have htz  := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz
    have htz4 : ‖t * z‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz4
    simpa only [F, L, E, fusionMixedSpatial, Measure.restrict_univ] using
      fusion_mixedSpatial_expectation_split (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) (z := t * z) hX hγ hγ2 hM hβ hα₁ hα₂ hα₃ htz htz4 hp
  refine (hL.add hE).congr ?_
  filter_upwards [hsplit] with t ht
  show (1 - t : ℝ) * L _ + (1 - t : ℝ) * E _ =
    (1 - t : ℝ) * F _
  grind

omit hz hz4

omit hX hγ hγ2 hM hlo hα₁ hp hsq hα₂ hα₃ in
/-- The four weighted time integrals combine linearly, including the conjugate terms. -/
theorem bpzRR_six_term_integral {a b : ℝ → ℂ} (c d : ℝ → ℂ) (c₁ c₂ d₁ d₂ : ℝ) (ha : IntegrableOn (fun s  => (1 - s : ℝ) * a s) (Icc 0 1)) (hb : IntegrableOn (fun s  => (1 - s : ℝ) * b s) (Icc 0 1)) (hc : IntegrableOn (fun s  => (1 - s : ℝ) * c s) (Icc 0 1)) (hd : IntegrableOn (fun s  => (1 - s : ℝ) * d s) (Icc 0 1)) :
    (∫ s in Icc 0 1, (1 - s : ℝ) *
      (c₁ * a s + c₂ * b s + star (c₁ * a s) +
        d₁ * c s + d₂ * d s + star (d₁ * c s))) =
    c₁ * (∫ s in Icc 0 1, (1 - s : ℝ) * a s) +
      c₂ * (∫ s in Icc 0 1, (1 - s : ℝ) * b s) +
      star (c₁ * ∫ s in Icc 0 1, (1 - s : ℝ) * a s) +
      d₁ * (∫ s in Icc 0 1, (1 - s : ℝ) * c s) +
      d₂ * (∫ s in Icc 0 1, (1 - s : ℝ) * d s) +
      star (d₁ * ∫ s in Icc 0 1, (1 - s : ℝ) * c s) := by
  simp_rw [show ∀ s : ℝ, ((1 - s : ℝ) : ℂ) * ((c₁ : ℂ) * a s + (c₂ : ℂ) * b s +
      star ((c₁ : ℂ) * a s) + (d₁ : ℂ) * c s + (d₂ : ℂ) * d s + star ((d₁ : ℂ) * c s)) =
      (c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s) + (c₂ : ℂ) * (((1 - s : ℝ) : ℂ) * b s) +
        star ((c₁ : ℂ) * (((1 - s : ℝ) : ℂ) * a s)) +
        (d₁ : ℂ) * (((1 - s : ℝ) : ℂ) * c s) + (d₂ : ℂ) * (((1 - s : ℝ) : ℂ) * d s) +
        star ((d₁ : ℂ) * (((1 - s : ℝ) : ℂ) * c s)) by
      intro s
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring]
  have hA : Integrable (fun s : ℝ => (c₁ : ℂ) * _)
      _ := ha.const_mul _
  have hB : Integrable (fun s : ℝ => (c₂ : ℂ) * _)
      _ := hb.const_mul _
  have hC : Integrable (fun s : ℝ => (d₁ : ℂ) * _)
      _ := hc.const_mul _
  have hD : Integrable (fun s : ℝ => (d₂ : ℂ) * _)
      _ := hd.const_mul _
  have hAs := bpzRR_integrable_star hA
  have hCs := bpzRR_integrable_star hC
  have h2 : Integrable (fun s : ℝ => _ +
      _ * (_ * b s)) _ := hA.add hB
  have h3 : Integrable (fun s : ℝ => _ +
      star (_ * (_ * a s))) _ := h2.add hAs
  have h4 : Integrable (fun s : ℝ => _ +
      _ * (_ * c s)) _ := h3.add hC
  have h5 : Integrable (fun s : ℝ => _ + _ * (_ * d s))
      _ := h4.add hD
  rw [integral_add h5 hCs, integral_add h4 hD, integral_add h3 hC, integral_add h2 hAs,
    integral_add hA hB, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, bpzRR_integral_star ,
    bpzRR_integral_star ,
    integral_const_mul, integral_const_mul]

/-- The one-rooted and two-rooted Taylor terms at a real point `t ∈ (0, 1/4]` add up to the
Taylor remainder `∫ u in 0..t, (t - u) * g2 u` of any function `g2` that on `(0, t]` equals the
six-term expression built from the four rooted expectations and their conjugates. -/
theorem bpz_rootedTerms_eq_integral {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 4) {g2 : ℝ → ℝ} (hpt : ∀ u , 0 < u → u ≤ t →
       g2 u  =
        (-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) *
            fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ u +
          (-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) *
            fusionMixedSpatial P M γ α₁ α₂ α₃ p Set.univ u +
          star ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) *
            fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ u) +
          (p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) *
             ∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
              (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 ∂P  +
          (2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) *
             ∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
              (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u *
                gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u ∂P  +
          star ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) *
             ∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
              (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 ∂P )) :
    gammaHalfOneRootedTerm P M γ α₁ α₂ α₃ p t +
        gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p t =
       ∫ u in 0..t, (t - u) * g2 u  := by
  have hz0  := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hz4 : ‖(t : ℂ)‖ ≤ 1 / 4 := by
    grind [Complex.norm_real, Real.norm_of_nonneg]
  rw [show ((∫ u in (0 : ℝ)..t, (t - u) * g2 u : ℝ) : ℂ) = ((t ^ 2 : ℝ) : ℂ) * ∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * (g2 (s * t) : ℂ) by
      rw [← show ∫ u in (0 : ℝ)..t, ((t - u : ℝ) : ℂ) * (fun u => (g2 u : ℂ)) u = ((t ^ 2 : ℝ) : ℂ) * ∫ s in Icc _ 1, ((1 - s : ℝ) : ℂ) * (fun u => (g2 u : ℂ)) _ by apply bpzTS_subst_smul <;> assumption, ← intervalIntegral.integral_ofReal]
      simp, show  ∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * (g2 (s * t) : ℂ)  =
      ∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) *
        (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
            fusionPureSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ)) +
          ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            fusionMixedSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ)) +
          star (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
            fusionPureSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ))) +
          ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
             ∫ ω, ((ENNReal.rpow
              (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![(s : ℂ) * (t : ℂ), 0, 1] α₃)
              (-p - 2)).toReal : ℂ) *
                gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω ((s : ℂ) * (t : ℂ)) ^ 2 ∂P  +
          ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
             ∫ ω, ((ENNReal.rpow
              (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![(s : ℂ) * (t : ℂ), 0, 1] α₃)
              (-p - 2)).toReal : ℂ) *
                gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω ((s : ℂ) * (t : ℂ)) *
                  gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω ((s : ℂ) * (t : ℂ)) ∂P  +
          star (((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
             ∫ ω, ((ENNReal.rpow
              (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![(s : ℂ) * (t : ℂ), 0, 1] α₃)
              (-p - 2)).toReal : ℂ) *
                gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω ((s : ℂ) * (t : ℂ)) ^ 2 ∂P )) by
      apply setIntegral_congr_ae measurableSet_Icc
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs0 hs
      have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      simp_all, bpzRR_six_term_integral (fun s => ∫ ω, (ENNReal.rpow
                             (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![(s : ℂ) * (t : ℂ), 0, 1] α₃) (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (s * t) ^ 2 ∂P) (fun s => ∫ ω, (ENNReal.rpow
                             (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![(s : ℂ) * (t : ℂ), 0, 1] α₃) (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (s * t) *
                                  gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω (s * t) ∂P) (-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1)) (-2 * p * (γ ^ 2 / 4) ^ 2) (p * (p + 1) * (γ ^ 2 / 4) ^ 2) (2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2) (bpzRR_oneRooted_pure_time_integrable hX hγ hγ2 hM α₁ α₂ α₃ hsq hlo hα₂ hα₁ hα₃ hp hz0 hz4) (bpzRR_oneRooted_mixed_time_integrable hX hγ hγ2 hM α₁ α₂ α₃ hsq hlo hα₂ hα₁ hα₃ hp hz0 hz4) (by
      obtain ⟨C, hC, hI⟩ := bpzRR_majorant_bound hX hγ hγ2 hM α₁ α₂ α₃ hlo hα₁ hp
      refine fusion_time_integrable_of_power_bound (show Measurable  fun w : ℂ => ∫ ω, ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![w, 0, 1] α₃) (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω w ^ 2 ∂P  by
          have hH : Measurable  fun q : ℂ × ℂ =>
              (gammaHalfKernel γ α₁ α₂ α₃ q.1 q.2 : ℂ) / (q.2 - q.1)  :=
            (Complex.measurable_ofReal.comp (fusion_measurable_gammaHalfKernel ..)).div
              (measurable_snd.sub measurable_fst)
          simpa only [gammaHalfRootKernelZ, pow_two, mul_assoc, ENNReal.rpow_eq_pow] using  bpzRR_pair_measurable hX hγ hγ2 hM α₁ α₂ α₃ _ hH hH ) C (γ ^ 2 / 2 - γ * α₁) (by
          have hd := fusion_taylor_parameters α₁ hγ hα₁ hlo hsq
          linarith) ?_ hz0 hz4
      intro w hw hwr
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _))).mp
      rw [ofReal_norm]
      exact (twoRooted_square_expectation_enorm_le M w P γ α₁ α₂ α₃ p).trans (hI w hw hwr)) (by
      obtain ⟨C, hC, hI⟩ := bpzRR_majorant_bound hX hγ hγ2 hM α₁ α₂ α₃ hlo hα₁ hp
      refine fusion_time_integrable_of_power_bound (by
          have hK  :=
            Complex.measurable_ofReal.comp (fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃)
          exact bpzRR_pair_measurable hX hγ hγ2 hM α₁ α₂ α₃ (-p - 2) (hK.div (measurable_snd.sub measurable_fst)) (hK.div (continuous_star.measurable.comp (measurable_snd.sub measurable_fst)))) C (γ ^ 2 / 2 - γ * α₁) (by
          have hd := fusion_taylor_parameters α₁ hγ hα₁ hlo hsq
          linarith) ?_ hz0 hz4
      intro w hw hwr
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ofReal_norm]
      exact (twoRooted_mixed_expectation_enorm_le M w P γ α₁ α₂ α₃ p).trans (hI w hw hwr))]
  simp only [gammaHalfOneRootedTerm, gammaHalfTwoRootedTerm, gammaHalfRootedR3,
    gammaHalfTwoRootedP3]
  rw [show ∀ (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ), gammaHalfRootedR1 P M γ α₁ α₂ α₃ p z = ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * z ^ 2 * ∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * fusionPureSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * z) by
      simp [gammaHalfRootedR1, fusionPureSpatial], show ∀ (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ), gammaHalfRootedR2 P M γ α₁ α₂ α₃ p z = (-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) * z * star z * ∫ s in Icc (0 : ℝ) 1, (1 - s : ℝ) * fusionMixedSpatial P M γ α₁ α₂ α₃ p univ (s * z) by
      simp [gammaHalfRootedR2, fusionMixedSpatial]]
  simp only [gammaHalfTwoRootedP1, gammaHalfTwoRootedP2]
  have hm (c I : ℂ) : c * (t : ℂ) * star (t : ℂ) * I = c * ((t ^ 2 : ℝ) : ℂ) * I := by
    rw [mul_assoc c, show (t : ℂ) * star _ = ((t ^ 2 : ℝ) : ℂ) by simp [sq]]
  rw [hm, hm, (Complex.ofReal_pow ..).symm, bpzRR_star_cast_mul, bpzRR_star_cast_mul]
  ring

end DOZZ.Proofs
