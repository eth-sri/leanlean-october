module

public import DOZZ.GMC.SharpMoments.WeightedTransfer
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.SharpMoments.ExteriorScale

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

/-- The singular weight `‖y‖^{-γα}` truncated at height `N`, as an extended real. -/
def insertionTruncWeightE (γ α : ℝ) (N : ℕ) (y : ℂ) : ℝ≥0∞ :=
  min (N : ℝ≥0∞) (ENNReal.rpow (ENNReal.ofReal ‖y‖) (-γ * α))

/-- The singular weight `‖y‖^{-γα}` truncated at height `N`. -/
def insertionTruncWeight (γ α : ℝ) (N : ℕ) (y : ℂ) : ℝ≥0 :=
  (insertionTruncWeightE γ α N y).toNNReal

variable {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) (α : ℝ) (hγ : 0 < γ) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc)
  (hγ2 : γ < 2) {M : Ω → Measure ℂ} (N : ℕ) (hM : IsGMCOf P X γ M) {R : ℝ} {y : ℂ}

theorem insertionTruncWeightE_le :
    insertionTruncWeightE γ α N y ≤ N :=
  min_le_left _ _

theorem coe_insertionTruncWeight :
     insertionTruncWeight γ α N y  = insertionTruncWeightE γ α N y :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N)
    (insertionTruncWeightE_le  γ α N))

theorem insertionTruncWeight_le (γ α : ℝ) (N : ℕ) (y : ℂ) :
    insertionTruncWeight γ α N y ≤ N := by
  grind [ENNReal.coe_le_coe, coe_insertionTruncWeight, ENNReal.coe_natCast, insertionTruncWeightE_le]

theorem measurable_insertionTruncWeightE :
    Measurable (insertionTruncWeightE γ α N) :=
  measurable_const.min ((ENNReal.continuous_rpow_const ).measurable.comp
    (ENNReal.measurable_ofReal.comp measurable_norm))

theorem measurable_insertionTruncWeight :
    Measurable (insertionTruncWeight γ α N) :=
  ENNReal.measurable_toNNReal.comp (measurable_insertionTruncWeightE γ α N)

theorem insertionTruncWeightE_le_weight :
    insertionTruncWeightE γ α N y ≤ ENNReal.rpow (ENNReal.ofReal ‖y‖) (-γ * α) :=
  min_le_right _ _

theorem insertionTruncWeightE_mono (γ α : ℝ) {y : ℂ} :
    Monotone fun N  => insertionTruncWeightE γ α N y := fun _ _ h =>
  min_le_min_right _ (Nat.cast_le.mpr h)

/-- Truncated weighted masses increase to the weighted local mass. -/
theorem insertionTrunc_mass_tendsto (μ : Measure ℂ) (z : ℂ) (ρ : ℝ) :
    Tendsto (fun N  => ∫⁻ x in Metric.ball z ρ,  insertionTruncWeight γ α N (x - z) 
        ∂μ) atTop (𝓝 (weightedGmcBallMass γ μ α z ρ)) := by
  simp only [coe_insertionTruncWeight]
  exact lintegral_tendsto_of_tendsto_of_monotone
    (fun N => ((measurable_insertionTruncWeightE ..).comp
      (measurable_id.sub_const z)).aemeasurable)
    (Eventually.of_forall fun x => insertionTruncWeightE_mono ..)
    (Eventually.of_forall fun x =>  by
      have h := ENNReal.tendsto_nat_nhds_top.min
        (tendsto_const_nhds (x := ENNReal.rpow (ENNReal.ofReal ‖( x - z  : ℂ)‖) (-γ * α)))
      rwa [min_eq_right le_top] at h )

include hX hγ hγ2 hM

/-- Every GMC version has the rho/Coulomb identity almost surely. -/
theorem gmc_rho_eq_coulombMass_ae (α₁ α₂ α₃ : ℝ) :
    ∀ᵐ ω ∂P, rho γ (M ω) α₁ α₂ α₃ =
      coulombMass γ (M ω) ![α₁, α₂] ![0, 1] α₃ := by
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω h0 h1
  have ha0 : ∀ᵐ x ∂( M ω  : Measure ℂ), x ≠ 0 := by
    rw [ae_iff]; simp_all
  have ha1 : ∀ᵐ x ∂( M ω  : Measure ℂ), x ≠ 1 := by
    rw [ae_iff]; simp_all
  apply lintegral_congr_ae
  filter_upwards [ha0, ha1] with x hx0 hx1
  simpa using  show ENNReal.ofReal _ = ENNReal.rpow .. * ENNReal.rpow .. * ENNReal.rpow .. by
      have hn : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
      have h1  := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
      simp
      rw [ENNReal.ofReal_rpow_of_pos (p := γ * α₁) (by positivity),
        ENNReal.ofReal_rpow_of_pos  (by positivity), ENNReal.ofReal_rpow_of_pos  hn, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      grind [Real.div_rpow, mul_add, Real.rpow_add] 

/-- The target rho moment is exactly the specialized global Coulomb moment. -/
theorem rho_moment_eq_coulomb_moment (α₁ α₂ α₃ : ℝ) :
     ∫⁻ ω, ENNReal.rpow (rho γ (M ω) α₁ α₂ α₃) (-sExp γ α₁ α₂ α₃) ∂P  =
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α₁, α₂] ![0, 1] α₃)
      ((2 * Q γ - ( ∑ k : Fin 2, (![α₁, α₂] : Fin 2 → ℝ) k  + α₃)) / γ) ∂P := by
  rw [show (2 * Q γ - ( ∑ k : Fin 2,  ![α₁, α₂]  k  + α₃)) / γ =
      -sExp γ α₁ α₂ α₃ by
      grind [sExp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]]
  apply lintegral_congr_ae
  filter_upwards [gmc_rho_eq_coulombMass_ae γ hX hγ hγ2 hM α₁ α₂ α₃] with ω hω
  grind

include hXc

/-- Cutoff integrals of a bounded Borel function with bounded support converge in probability
along the integer cutoffs. -/
theorem regularizedGMC_lintegral_tendstoInMeasure {f : ℂ → ℝ≥0} (hf : Measurable f) {b : ℝ≥0} (hfb : ∀ x, f x ≤ b) (hfR : ∀ x ∉ closedBall 0 R, f x = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (∫⁻ x,  f x  ∂regularizedGMC P Xc γ n ω).toReal)
      atTop  fun ω => (∫⁻ x,  f x  ∂M ω).toReal  := by
  have hfm : Measurable fun x => (f x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hf
  have hid (μ : Measure ℂ) : (∫⁻ x, (f x : ℝ≥0∞) ∂μ).toReal = ∫ x, (f x : ℝ) ∂μ := by
    have h := integral_toReal (μ := μ) hfm.aemeasurable
      (by simp)
    simp_all
  refine DOZZ.Assembly.tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _ (fun n =>
                                    (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hfm).comp
                                      (regularizedGMC_measurable γ n hX hXc))).aestronglyMeasurable) (ENNReal.measurable_toReal.comp_aemeasurable
                                                                                    (gmc_lintegral_aemeasurable hX hγ hγ2 hM hfm)).aestronglyMeasurable ?_
  refine ((regularizedGMC_integral_l1_tendsto hX hγ hγ2 hM hXc R (measurable_coe_nnreal_real.comp hf) b  fun x => by simp_all  fun x hx => by simp [hfR x hx]).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  grind

omit hγ hγ2 hM

/-- The base annulus of the exterior dyadic bound can be moved out to any radius by exact
exterior scaling. -/
theorem exteriorAnnulus_moment_le_far {R0 : ℝ} (hR0 : 2 ≤ R0) (hR : R0 ≤ R) {t : ℝ} {K0 : ℝ≥0∞} (hK0 : ∀ r' , 0 ≤ r' →
      ∫⁻ ω, regularizedGMC P Xc γ r' ω (exteriorAnnulus R0 0) ^ t ∂P ≤ K0) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, regularizedGMC P Xc γ r ω (exteriorAnnulus R 0) ^ t ∂P ≤
      ENNReal.ofReal ((R / R0) ^ (-(2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2))) * K0 := by
  set c : ℝ := R / R0 with hcdef
  have hc  := (one_le_div (by linarith)).mpr hR
  have hc0 : 0 < c := by linarith
  have hscale := cutoff_exterior_scale_moment_eq γ hX hXc hr (measurableSet_exteriorAnnulus R0 0) measurable_const t hc (fun x hx => by
have := hx.1
linarith) ⟨1, fun _ => le_rfl⟩
  simp only [(fun μ S => by simp : ∀ (μ : Measure ℂ) (S : Set ℂ),
       ∫⁻ y in S,  (fun _ : ℂ => (1 : ℝ≥0)) y  ∂μ  = μ S)] at hscale
  have hset : {y  | (c : ℂ)⁻¹ * y ∈ exteriorAnnulus R0 0} = exteriorAnnulus R 0 := by
    ext y
    have hnorm : ‖(c : ℂ)⁻¹ * y‖ = ‖y‖ / c := by
      simp [abs_of_pos hc0, inv_mul_eq_div]
    change  2 ^ 0 * R0 ≤ _ ∧ _ < 2 ^ _ * R0  ↔
       2 ^ 0 * R ≤ _ ∧ _ < 2 ^ _ * R 
    rw [hnorm, pow_zero, one_mul, one_mul, zero_add, pow_one, le_div_iff₀ hc0, div_lt_iff₀ hc0]
    have h1 : R0 * c = R := by grind
    grind
  rw [hset] at hscale
  rw [hscale]
  have hcoef : c ^ (-2 * t) * Real.exp (γ ^ 2 * Real.log c / 2 * (t ^ 2 - t)) =
      c ^ (-(2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2)) := by
    rw [show Real.exp _ = c ^ (γ ^ 2 * (t ^ 2 - t) / 2) by
      grind [Real.rpow_def_of_pos], ← Real.rpow_add hc0]
    ring_nf
  bound

end DOZZ.Proofs
