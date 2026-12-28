module

public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.GMC.Moments.RhoMoment
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.GMC.Construction.RootedAllRootFinite
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.SharpMoments.SeibergPieces

@[expose] public noncomputable section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

variable {x : ℂ} {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} {X : Ω → Distr}

/-- Any finite sum of Gaussian closure variables remains in that closure. -/
theorem isGaussianL2Limit_finset_sum {I : Type*} {L : I → Ω → ℝ} {S : Finset I} (hL : ∀ i ∈ S, IsGaussianL2Limit P X (L i)) :
    IsGaussianL2Limit P X  fun ω => ∑ i ∈ S, L i ω  := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp,  fun _ => 0 , ?_⟩
    simp
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
       by
        obtain ⟨hmL, f, hf⟩ :=  hL i (by simp) 
        obtain ⟨hmK, g, hg⟩ :=  ih fun j hj => hL j (Finset.mem_insert_of_mem hj) 
        refine ⟨hmL.add hmK,  fun n => f n + g n , ?_⟩
        have he n : (fun ω => (L i) ω + ( fun ω => ∑ j ∈ S, L j ω  : Ω → ℝ) ω - X ω (f n + g n)) =
            (fun ω => (L i) ω - X ω (f n)) +  fun ω => ( fun ω => ∑ j ∈ S, L j ω  : Ω → ℝ) ω - X ω (g n)  := by
          funext ω
          rw [map_add]
          simp
          ring
        have hb n := eLpNorm_add_le (μ := P) (p := (2 : ℝ≥0∞))
          (f := fun ω => (L i) ω - X ω (f n)) (g := fun ω => ( fun ω => ∑ j ∈ S, L j ω  : Ω → ℝ) ω - X ω (g n)) (by norm_num)
        have ht := hf.add hg
        simp at ht
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
          fun _ => zero_le
        intro n
        simp_all 

/-- Mixed inward/outward circle vertices supply the literal Gaussian closure premise of GMC tilt. -/
theorem circle_vertices_gaussianL2Limit (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (α : Fin N → ℝ) (z : Fin N → ℂ) (r : Fin N → ℝ) :
    IsGaussianL2Limit P X  fun ω => ∑ i, α i * Xc ω (z i) (r i)  := by
  apply isGaussianL2Limit_finset_sum
  intro i _
  simpa using circleAverage_sum_isGaussianL2Limit (fun _ : Fin 1 => α i) (fun _ : Fin 1 => z i) _ hX hXc

/-- A compact chart partition, symmetric under complex inversion. -/
def continuityChartWeight (x : ℂ) : ℝ≥0 :=
  Real.toNNReal (max 0 (min 1 ((2 - ‖x‖) / (1 + ‖x‖))))

theorem continuityChartWeight_continuous : Continuous continuityChartWeight := by
  unfold continuityChartWeight
  fun_prop (disch := intro x; positivity)

theorem continuityChartWeight_le_one : continuityChartWeight x ≤ 1 := by
  simp [continuityChartWeight]

theorem continuityChartWeight_zero (hx : 2 ≤ ‖x‖) :
    continuityChartWeight x = 0 := by
  rw [continuityChartWeight, max_eq_left (min_le_right .. |>.trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))]
  simp

theorem continuityChartWeight_hasCompactSupport : HasCompactSupport continuityChartWeight := by
  apply HasCompactSupport.intro (K := Metric.closedBall (0 : ℂ) 2)
    (isCompact_closedBall ..)
  intro x hx
  apply continuityChartWeight_zero
  grind [Metric.mem_closedBall, dist_zero_right]

def continuityChartWeightBCF : BoundedContinuousFunction ℂ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound ⟨continuityChartWeight, continuityChartWeight_continuous⟩ 1
    (fun x y => by
      change dist (continuityChartWeight x) (continuityChartWeight y) ≤ 1
      rw [NNReal.dist_eq]
      have hx : (continuityChartWeight x : ℝ) ≤ 1 := by exact_mod_cast continuityChartWeight_le_one (x := x)
      have hy : (continuityChartWeight y : ℝ) ≤ 1 := by exact_mod_cast continuityChartWeight_le_one (x := y)
      exact abs_le.mpr ⟨by linarith [hy,
        (continuityChartWeight x).coe_nonneg], by linarith [hx,
        (continuityChartWeight y).coe_nonneg]⟩)

theorem continuityChartWeight_sum_one (hx : x ≠ 0) :
    continuityChartWeight x + continuityChartWeight x⁻¹ = 1 := by
  have hn  := norm_pos_iff.mpr hx
  have he : (2 - ‖x⁻¹‖) / (1 + ‖x⁻¹‖) = 1 - (2 - ‖x‖) / (1 + ‖x‖) := by
    rw [norm_inv]
    grind
  apply NNReal.coe_injective
  grind [continuityChartWeight, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal]

/-- A concrete partition is needed only for the two-chart cutoff estimate
`DOZZ.equatorGFF_extendedSeiberg_cutoff_UI`. -/
def continuityChartPartition : GMCChartPartition where
  finiteWeight := continuityChartWeightBCF
  infinityWeight := continuityChartWeightBCF
  finite_hasCompactSupport := continuityChartWeight_hasCompactSupport
  infinity_hasCompactSupport := continuityChartWeight_hasCompactSupport
  sum_one := fun _ hx => continuityChartWeight_sum_one hx

variable (hX : IsEquatorGFF P X)

include hX in
/-- A GMC family specified on a compact parameter set extends to all subcritical
charges without changing any given version on that set. No charge measurability is assumed. -/
theorem extendGMCFamily_on_compact {M : ℝ → Ω → Measure ℂ} {K : Set (ℝ × (Fin N → ℝ))} (hM : ∀ q ∈ K, IsGMCOf P X q.1 (M q.1)) :
    ∃ Mfam : ℝ → Ω → Measure ℂ,
      (∀ γ ∈ Ioo 0 2, IsGMCOf P X γ (Mfam γ)) ∧
      ∀ q ∈ K, Mfam q.1 = M q.1 := by
  classical
  have hex γ : ∃ Mg ,
      γ ∈ Ioo (0 : ℝ) 2 → IsGMCOf P X γ Mg := by
    by_cases hγ : γ ∈ Ioo (0 : ℝ) 2
    · obtain ⟨_, Mg, _, hg⟩ := equatorGFF_circle_average_GMC_exists P X hX γ hγ.1 hγ.2
      grind
    simp_all
  choose Mg hg using hex
  refine ⟨fun γ => if γ ∈  Prod.fst '' K  then M γ else Mg γ, ?_, ?_⟩
  · grind
  grind

/-- The rho mass is a measurable functional of its measure argument. -/
theorem rho_measure_measurable (γ α₁ α₂ α₃ : ℝ) :
    Measurable  fun μ  => rho γ μ α₁ α₂ α₃  := by
  apply Measure.measurable_lintegral
  unfold normPlus
  fun_prop

include hX

/-- The GMC inversion law `DOZZ.equatorGFF_GMC_inversion_law` proves the exchange of the first and
third charges. -/
theorem unitVolumeStructureConstant_swap13 {M : Ω → Measure ℂ} {γ : ℝ} (α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) :
    unitVolumeStructureConstant P M γ α₁ α₂ α₃ =
      unitVolumeStructureConstant P M γ α₃ α₂ α₁ := by
  have hs : sExp γ α₃ α₂ α₁ = sExp γ α₁ α₂ α₃ := by unfold sExp; ring
  have hlaw := equatorGFF_GMC_inversion_law hX hγ hγ2 hM (fun μ => ENNReal.rpow (rho γ μ α₁ α₂ α₃) (-sExp γ α₁ α₂ α₃)) (ENNReal.continuous_rpow_const.measurable.comp (rho_measure_measurable ..))
  have hmass := gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM
  have he : (∫⁻ ω, ENNReal.rpow
      (rho γ ((M ω).map fun x : ℂ => x⁻¹) α₁ α₂ α₃) (-sExp γ α₁ α₂ α₃) ∂P) =
      ∫⁻ ω, ENNReal.rpow (rho γ (M ω) α₃ α₂ α₁) (-sExp γ α₁ α₂ α₃) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hmass 0, hmass 1] with ω h0 h1
    rw [show rho γ _ α₁ α₂ α₃ = rho γ _ α₃ α₂ α₁ by
        unfold rho
        rw [lintegral_map (by
            unfold normPlus
            fun_prop) measurable_inv]
        have ha0 : ∀ᵐ x ∂((M ω) : Measure ℂ), x ≠ 0 := by
          rw [ae_iff]; simp_all
        have ha1 : ∀ᵐ x ∂((M ω) : Measure ℂ), x ≠ 1 := by
          rw [ae_iff]; simp_all
        apply lintegral_congr_ae
        filter_upwards [ha0, ha1] with x hx0 hx1
        rw [show normPlus _ ^ (γ * (α₁ + α₂ + α₃)) / (‖x⁻¹‖ ^ (γ * α₁) * ‖x⁻¹ - 1‖ ^ (γ * α₂)) = normPlus x ^ (γ * (α₃ + α₂ + α₁)) / (‖x‖ ^ (γ * α₃) * ‖x - 1‖ ^ (γ * α₂)) by
            have hn : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
            have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
            rw [normPlus_inv_identity hx0, norm_inv, show ‖x⁻¹ - 1‖ = ‖x - 1‖ / ‖x‖ by rw [show ‖x⁻¹ - (1)‖ = ‖1 - (1) * x‖ / ‖x‖ by rw [show x⁻¹ - (1) = (1 - (1) * x) / x by field_simp, norm_div], one_mul, norm_sub_rev], Real.div_rpow hn.le h0.le,
              Real.inv_rpow h0.le, Real.div_rpow (by positivity) h0.le, show α₃ + α₂ + α₁ = α₁ + α₂ + α₃ by ring, show γ * (α₁ + α₂ + α₃) = γ * α₁ + γ * α₂ + γ * α₃ by ring, Real.rpow_add h0, Real.rpow_add h0]
            field_simp]]
  unfold unitVolumeStructureConstant
  simp_all

end DOZZ.Proofs
