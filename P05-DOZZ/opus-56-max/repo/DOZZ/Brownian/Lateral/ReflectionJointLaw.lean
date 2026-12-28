module

public import DOZZ.Brownian.Lateral.AnnularMeasureLaw
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.Brownian.Lateral.CutoffLaw
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.Assembly.CircleIntensity
public import DOZZ.GMC.Assembly.CutoffIntegral
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Moments.InversionCircleJointLaw
public import DOZZ.GMC.Moments.InversionMixedCovariance
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Brownian.Lateral.LawUniqueness
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Brownian.Lateral.LocalIntensity
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.EquatorGFFChaosTransport
public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.GMC.Moments.InversionAnnularUniqueness
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (s : ℝ) {l : ℕ} {P' : Measure Ω'}
  {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} {k : ℕ} {A : TwoSidedPath} {γ : ℝ}
  {U : Set ℂ} {x : ℂ} (hc : IsCircleAverage P X Xc) (hX : IsEquatorGFF P X) {V : Ω → Fin k → ℝ}
  {m : ℕ} (hγ : 0 < γ) {M : Ω → Measure ℂ} {V' : Ω' → Fin k → ℝ} (hγ2 : γ < 2) (hV : Measurable V)
  (hV' : Measurable V') (hM : IsGMCOf P X γ M) {f : Fin k → BoundedContinuousFunction ℂ ℝ}

/-- Inversion reverses the radial covariance coordinate. -/
theorem originRadialCovariance_inversion :
    originRadialCovariance (-s) x⁻¹ = originRadialCovariance s x := by
  simp only [originRadialCovariance, norm_inv, Real.log_inv, neg_neg]
  grind

/-- The concentric potential of the reversed circle, evaluated at the inverse point,
is the original circle potential away from zero. -/
theorem innerPot_origin_inversion (hx : x ≠ 0) :
    CirclePotential.innerPot 0 (-s) x⁻¹ = CirclePotential.innerPot 0 s x := by
  rw [← CirclePotential.integral_gffKernel_circleMeasure,
    ← CirclePotential.integral_gffKernel_circleMeasure,
    origin_circleKernelPotential_eq _ _ (inv_ne_zero hx),
    origin_circleKernelPotential_eq _ _ hx, originRadialCovariance_inversion]

/-- Inverted tests have exactly the reversed concentric source pairing. -/
theorem circleCross_origin_inversionTest (f : TestFn) (hf : tsupport f ⊆ inversionChart) :
    circleCross 0 (-s) (inversionTest f hf) = circleCross 0 s f := by
  rw [circleCross_inversionTest]
  change _ = ∫ x, _ * ∫ w, gffKernel x w ∂_
  simp_rw [CirclePotential.integral_gffKernel_circleMeasure]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne 0] with x hx
  rw [innerPot_origin_inversion s hx]

include hc hX in
/-- The actual coupled inverted concentric circle is the source circle with its
logarithmic radius reversed. This supplies the joint radial input, not just its marginal law. -/
theorem inversionCircle_origin_ae_eq {Z : Ω → ℝ} (hZ : MemLp Z 2 P) {f : ℕ → TestFn} (hf : ∀ n, tsupport (f n : ℂ → ℝ) ⊆ inversionChart) (hgap : Tendsto (fun n => circleEnergyGap 0 s (f n)) atTop (𝓝 0)) (hlim : Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f n) (hf n)) - Z ω) 2 P) atTop (𝓝 0)) :
    Z =ᵐ[P] (fun ω => Xc ω 0 (-s)) := by
  let  := hX.1
  let U := fun ω => Xc ω 0 (-s)
  let V := fun ω => Xc ω 0 s
  have hU : MemLp U 2 P := hc.2.1 _ _
  have hV : MemLp V 2 P := hc.2.1 _ _
  have hinv := tendsto_covariance_of_eLpNorm_sub
    (fun _ => hU) (fun n => equatorGFF_test_memLp X hX (inversionTest (f n) (hf n)))
    hU hZ (by simp) hlim
  have hsrc := tendsto_covariance_of_eLpNorm_sub
    (fun _ => hV) (fun n => equatorGFF_test_memLp X hX (f n))
    hV hV (by simp) (hc.2.2 0 s f hgap)
  have he n : covariance U (fun ω => X ω (inversionTest (f n) (hf n))) P =
      covariance V (fun ω => X ω (f n)) P := by
    rw [(fun x r g => circleAverage_test_covariance x hX r hc g),
      (fun x r g => circleAverage_test_covariance x hX r hc g), circleCross_origin_inversionTest]
  have hselfV : covariance V V P = |s| := by
    rw [(fun x y r s => circleAverage_covariance_integral x y hX r hc s),
      integral_integral_gffKernel_origin, origin_circle_variance_algebra]
  have hmeanZ  := integral_eq_zero_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX _) hZ
    (fun n => equatorGFF_test_integral X hX _) hlim
  obtain ⟨_, hmean⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hs := congrArg (fun μ  => ∫ v, (v 0) ^ 2 ∂μ) (inversionCircle_fdd_law hX (fun _ => Z) (fun _ => hZ) (fun _ => f) (fun _ => hf) (fun _ => hlim) hX hc (fun _ : Fin 1 => (0, s)) (fun _ => hgap))
  rw [integral_map (AEMeasurable.of_eval fun _ => hZ.aemeasurable) ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable,
    integral_map (AEMeasurable.of_eval fun _ => hV.aemeasurable) ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable] at hs
  have hD  := hZ.sub hU
  have hDcov : covariance (fun ω => Z ω - U ω) (fun ω => Z ω - U ω) P = 0 := by
    rw [covariance_fun_sub_fun_sub hZ hU hZ hU, covariance_comm Z U,
      tendsto_nhds_unique (hinv.congr' (Eventually.of_forall he)) hsrc, show covariance Z Z P = |s| by
        simpa only [covariance, hmeanZ, sub_zero, ← pow_two] using hs.trans
          (by simpa only [covariance, hmean, sub_zero, ← pow_two, V] using hselfV), show covariance U U P = |s| by
        rw [(fun x y r s => circleAverage_covariance_integral x y hX r hc s),
          integral_integral_gffKernel_origin, origin_circle_variance_algebra, abs_neg], hselfV]
    ring
  filter_upwards [((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (by
      have ht : Integrable (fun ω => (Z ω - U ω) * (Z ω - U ω)) P := hD.integrable_mul hD
      simpa only [pow_two] using ht)).mp (by
      simpa only [covariance, show (∫ ω, Z ω - U ω ∂P) = 0 by
          rw [integral_sub (hZ.integrable (by norm_num)) (hU.integrable (by norm_num)), hmeanZ, hmean, sub_zero], sub_zero, ← pow_two] using hDcov))] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

include hV hV' in
/-- Finite-reference spatial law transfer retains arbitrary auxiliary finite coordinates.
The normalization argument preserves their coupling to the whole sampled field. -/
theorem spatialIntegral_joint_vector_law_of_fdd_finite {S : Type*} [MeasurableSpace S] [Nonempty S] [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ν : FiniteMeasure S} {X : Ω → S → ℝ} {Y : Ω' → S → ℝ} {z : Fin m → S → ℝ → ℝ} (hX : Measurable (fun p : Ω × S => X p.1 p.2)) (hY : Measurable (fun p : Ω' × S => Y p.1 p.2)) (hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2)) (hintX : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => z j x (X ω x)) ν) (hintY : ∀ j, ∀ᵐ ω ∂P', Integrable (fun x => z j x (Y ω x)) ν) (hFDD : ∀ n (xs : Fin n → S), P.map (fun ω => (V ω, fun i => X ω (xs i))) =
      P'.map (fun ω => (V' ω, fun i => Y ω (xs i)))) :
    P.map (fun ω => (V ω, fun j => ∫ x, z j x (X ω x) ∂ν)) =
      P'.map (fun ω => (V' ω, fun j => ∫ x, z j x (Y ω x) ∂ν)) := by
  classical
  let z' : Fin m → S → ℝ → ℝ := fun j x t => (ν.mass : ℝ) * z j x t
  have hmeasure : (ν : _) = (ν.mass : _) • (ν.normalize : Measure S) :=
    congrArg _ ν.self_eq_mass_smul_normalize
  have hiX j : ∀ᵐ ω ∂P, Integrable (fun x => z' j x (X ω x)) (ν.normalize : Measure S) := by
    by_cases hm : ν.mass = 0
    · exact ae_of_all _ fun ω => by measurability
    · filter_upwards [hintX j] with ω hω
      rw [hmeasure] at hω
      exact ((integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) (by finiteness)).mp hω).const_mul _
  have hiY j : ∀ᵐ ω ∂P', Integrable (fun x => z' j x (Y ω x)) (ν.normalize : Measure S) := by
    by_cases hm : ν.mass = 0
    · exact ae_of_all _ fun ω => by measurability
    · filter_upwards [hintY j] with ω hω
      rw [hmeasure] at hω
      exact ((integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) (by finiteness)).mp hω).const_mul _
  have he := (chaosLawFDD_of_integrable _ hV hV' (0 : BoundedContinuousFunction ((Fin k → ℝ) × (Fin m → ℝ)) ℝ) z' hX hY (fun j => measurable_const.mul (hz j)) hiX hiY hFDD).1
  have hmass (a : S → ℝ) : (∫ x, (ν.mass : ℝ) * a x ∂(ν.normalize : Measure S)) =
      ∫ x, a x ∂(ν : Measure S) := by
    rw [hmeasure, integral_smul_nnreal_measure, integral_const_mul]
    rfl
  grind

/-- Appending a fixed random coordinate preserves convergence in measure exactly. -/
theorem tendstoInMeasure_pair_with_fixed {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {V : Ω → E} {f : ℕ → Ω → F} {g : Ω → F} (h : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω => (V ω, f n ω)) atTop  fun ω => (V ω, g ω)  := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  simp_all

/-- Passing finite chaos test laws to the limit preserves their coupling to fixed
auxiliary coordinates on each probability space. -/
theorem gmc_limit_joint_test_vector_law [IsFiniteMeasure P] [IsFiniteMeasure P'] (hV : AEMeasurable V P) (hV' : AEMeasurable V' P') (cutoffX : ℕ → Ω → Fin m → ℝ) (cutoffY : ℕ → Ω' → Fin m → ℝ) {limitX : Ω → Fin m → ℝ} {limitY : Ω' → Fin m → ℝ} (hcutoffX : ∀ n, AEMeasurable (cutoffX n) P) (hcutoffY : ∀ n, AEMeasurable (cutoffY n) P') (hlimitX : AEMeasurable limitX P) (hlimitY : AEMeasurable limitY P') (hlaw : ∀ n, P.map (fun ω => (V ω, cutoffX n ω)) =
      P'.map (fun ω => (V' ω, cutoffY n ω))) (hconvX : ∀ j, TendstoInMeasure P (fun n ω => cutoffX n ω j) atTop (fun ω => limitX ω j)) (hconvY : ∀ j, TendstoInMeasure P' (fun n ω => cutoffY n ω j) atTop (fun ω => limitY ω j)) :
    P.map (fun ω => (V ω, limitX ω)) = P'.map (fun ω => (V' ω, limitY ω)) := by
  apply map_eq_of_seq_map_eq_of_tendstoInMeasure (f := fun n ω => (V ω, cutoffX n ω)) (g := fun n ω => (V' ω, cutoffY n ω))
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · assumption
  · exact tendstoInMeasure_pair_with_fixed (tendstoInMeasure_pi_finite hconvX)
  · exact tendstoInMeasure_pair_with_fixed (tendstoInMeasure_pi_finite hconvY)

include hV hV' in
/-- Compatible cutoff laws pass to limiting chaos jointly with their auxiliary coordinates. -/
theorem admissibleLogChaos_limit_joint_vector_law_of_fdd [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {dens : ℂ → ℝ} {ε₀ ε₁ : ℝ} {Y : Ω → ℝ → ℂ → ℝ} {Z : Ω' → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hZ : IsAdmissibleLogRegularization P' U dens ε₁ Z) [IsFiniteMeasure (logRegularizationReference U dens)] {N : Ω' → Measure ℂ} (hM : IsAdmissibleGMCVersion P U dens Y γ M) (hN : IsAdmissibleGMCVersion P' U dens Z γ N) (hfdd : ∀ ε, 0 < ε → ε ≤ min ε₀ ε₁ → ∀ n (xs : Fin n → ℂ),
      P.map (fun ω => (V ω, fun i => Y ω ε (xs i))) =
      P'.map  fun ω => (V' ω, fun i => Z ω ε (xs i)) ) {f : Fin m → BoundedContinuousFunction ℂ ℝ} (hfc : ∀ j, HasCompactSupport (f j)) (hfU : ∀ j, tsupport (f j) ⊆ U) :
    P.map (fun ω => (V ω, fun j => ∫ x, f j x ∂M ω)) =
      P'.map  fun ω => (V' ω, fun j => ∫ x, f j x ∂N ω)  := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (lt_min hY.cutoffPositive hZ.cutoffPositive)))
  let t : ℕ → ℝ := fun n => (L + n : ℕ)
  have ht : Tendsto t atTop atTop := by
    simpa only [Nat.add_comm, Function.comp_def] using tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat L)
  have hb n  := (hL (L + n) (by linarith)).le
  have hmY r j : Measurable (fun ω => regularizedLogChaosTestMass P U dens Y γ r ω _) :=
    Assembly.admissibleCutoffIntegral_measurable (P := P) (U := U) (dens := dens) (ε₀ := ε₀) (Y := Y) (f := f j) r (by fun_prop) hY γ
  have hmZ r j : Measurable (fun ω => regularizedLogChaosTestMass P' U dens Z γ r ω _) :=
    Assembly.admissibleCutoffIntegral_measurable (P := P') (U := U) (dens := dens) (ε₀ := ε₁) (Y := Z) (f := f j) r (by fun_prop) hZ γ
  apply gmc_limit_joint_test_vector_law (V := V) (V' := V') (limitX := fun ω j => ∫ x, f j x ∂M ω) (limitY := fun ω j => ∫ x, f j x ∂N ω) hV.aemeasurable hV'.aemeasurable (fun n ω j => regularizedLogChaosTestMass P U dens Y γ (t n) ω (f j)) (fun n ω j => regularizedLogChaosTestMass P' U dens Z γ (t n) ω (f j))
  · fun_prop
  · fun_prop
  · apply AEMeasurable.of_eval
    intro j
    exact ((hM.2.2.2 _ (hfc j) (hfU j)).aestronglyMeasurable
      fun r => (hmY ..).aestronglyMeasurable).aemeasurable
  · apply AEMeasurable.of_eval
    intro j
    exact ((hN.2.2.2 _ (hfc j) (hfU j)).aestronglyMeasurable
      fun r => (hmZ ..).aestronglyMeasurable).aemeasurable
  · intro n
    let ε := Real.exp (-(t n))
    have hv x : (∫ ω, Y ω ε x ^ 2 ∂P) = ∫ ω, Z ω ε x ^ 2 ∂P' := by
      have hMY : Measurable (fun ω => (_, fun (_ : Fin 1) => Y ω ε x)) :=
        hV.prodMk (measurable_pi_iff.mpr (fun _ => (hY.measurableAtScale ε).comp
          (measurable_id.prodMk measurable_const)))
      have hMZ : Measurable (fun ω => (_, fun (_ : Fin 1) => Z ω ε x)) :=
        hV'.prodMk (measurable_pi_iff.mpr (fun _ => (hZ.measurableAtScale ε).comp
          (measurable_id.prodMk measurable_const)))
      have ht := congrArg (fun μ  => ∫ v, (v.2 0) ^ 2 ∂μ)
        ((hfdd (Real.exp (-t n)) (by positivity) (hb n)) 1 fun _ => x)
      grind [integral_map, hMY.aemeasurable, (show Measurable (fun v : (Fin k → ℝ) × (Fin 1 → ℝ) => (v.2 0) ^ 2) by fun_prop).aestronglyMeasurable, hMZ.aemeasurable]
    let variance : ℂ → ℝ := fun x => ∫ ω, Y ω ε x ^ 2 ∂P
    have hvariance : Measurable variance := by
      simpa only [variance, gaussianVariance, gaussianCovariance, pow_two] using (admissibleLogRegularization_variance_measurable    (Y := Y) P hY ε)
    let ν : FiniteMeasure ℂ := ⟨logRegularizationReference U dens, inferInstance⟩
    let z : Fin m → ℂ → ℝ → ℝ := fun j x t => f j x *
      Real.exp (γ * t - γ ^ 2 / 2 * variance x)
    have hz j : Measurable (fun p : ℂ × ℝ => z j p.1 p.2) := by
      fun_prop
    have hiY j  := Assembly.admissibleCutoff_integrand_integrable_ae       hY _ (hfc j) γ (hfU j) (t n) (LE.le.trans (hb n) (by simp)) _ (by fun_prop) ((f j).norm_coe_le_norm) fun x => image_eq_zero_of_notMem_tsupport
    have hiZ j : ∀ᵐ ω ∂P', Integrable (fun x => z j x (Z ω ε x)) ν := by
      simpa only [z, variance, hv, ν, FiniteMeasure.toMeasure_mk] using (Assembly.admissibleCutoff_integrand_integrable_ae       hZ _ (hfc j) γ (hfU j) _ (LE.le.trans (hb n) (by simp)) _ (by fun_prop) ((f j).norm_coe_le_norm) fun x => image_eq_zero_of_notMem_tsupport)
    simpa only [z, variance, ν, ε, FiniteMeasure.toMeasure_mk, regularizedLogChaosTestMass, hv] using (spatialIntegral_joint_vector_law_of_fdd_finite (ν := ν) (X := fun ω => Y ω ε) (Y := fun ω => Z ω ε) (V := V) (V' := V') (z := z) hV hV' (hY.measurableAtScale ε) (hZ.measurableAtScale ε) hz hiY hiZ (hfdd _ (by positivity) (hb n)))
  · intro j
    exact (hM.2.2.2 _ (hfc j) (hfU j)).comp ht
  · intro j
    exact (hN.2.2.2 _ (hfc j) (hfU j)).comp ht

/-- Reverse the logarithmic-radius parameter of a continuous radial path. -/
def originReversedRadialPath (A : TwoSidedPath) : TwoSidedPath :=
  A.comp ⟨fun s : ℝ => -s, continuous_neg⟩

/-- Reversal preserves measurability up to a null event of the entire radial path. -/
theorem originReversedRadialPath_aemeasurable {A : Ω → TwoSidedPath} (hA : AEMeasurable A P) :
    AEMeasurable (fun ω => originReversedRadialPath (A ω)) P := by
  apply aemeasurable_twoSidedPath_of_eval
  intro s
  exact (ContinuousMap.measurable_eval (-s)).comp_aemeasurable hA

/-- Inversion of the measure and reversal of its coupled radial path commute with
radial removal. This identity retains their coupling sample by sample. -/
theorem originRadialRemovedGMC_inversion_commutes (M : Measure ℂ) :
    (M.map  fun x  => x⁻¹ ).withDensity (lateralRadialWeight γ (originReversedRadialPath A)) =
      (M.withDensity (lateralRadialWeight γ A)).map  fun x  => x⁻¹  := by
  have harg : Measurable  fun x : ℂ => ((γ, originReversedRadialPath A), x)  :=
    measurable_const.prodMk measurable_id
  have hw : Measurable (lateralRadialWeight γ (originReversedRadialPath A)) :=
    measurable_lateralRadialWeight.comp harg
  apply Measure.ext
  intro S hS
  rw [withDensity_apply _ hS, Measure.map_apply measurable_inv hS,
    withDensity_apply _ (hS.preimage measurable_inv), setLIntegral_map hS hw measurable_inv]
  simp [lateralRadialWeight, originReversedRadialPath]

/-- The actual polar projection `DOZZ.lateralProjectedGMC` turns simultaneous
source inversion and radial reversal into reflection of the whole cylinder
measure. -/
theorem lateralProjectedGMC_reversed_inversion (M : Measure ℂ) :
    lateralProjectedGMC γ (originReversedRadialPath A) (M.map  fun x  => x⁻¹ ) =
      (lateralProjectedGMC γ A M).map  fun s  => -s  := by
  change ((M.map _).withDensity
    (lateralRadialWeight γ (originReversedRadialPath A))).map _ = _
  rw [originRadialRemovedGMC_inversion_commutes, logRadiusProjection_inversion]
  rfl

include hc hX hγ hγ2 hM

/-- Annular inversion of the actual GMC retains its joint law with the reversed
concentric source coordinates. -/
theorem gmc_inversion_annular_joint_test_vector_law (hUopen : IsOpen U) {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hU : ∀ x ∈ U, 2 * m ≤ ‖x‖ ∧ ‖x‖ ≤ R) (s : Fin l → ℝ) (hfc : ∀ j, HasCompactSupport (f j : ℂ → ℝ)) (hfU : ∀ j, tsupport (f j : ℂ → ℝ) ⊆ U) :
    P.map (fun ω => (fun i => Xc ω 0 (-s i), fun j => ∫ x, f j x ∂(M ω).map
      (fun z : ℂ => z⁻¹))) =
      P.map (fun ω => (fun i => Xc ω 0 (s i), fun j => ∫ x, f j x ∂M ω)) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨g, hg, Z, N, hgap, hmem, hlim, hZ, hN, hNae⟩ :=
    isGMCOf_inversion_annular_version hX hc γ hm hR hγ hγ2 hM hUopen hU
  obtain ⟨A, hA, _hAfin, hAae⟩ :=
    isGMCOf_restrict_admissible_version hX hc hγ hγ2 hM hUopen
  let : IsFiniteMeasure gmcReferenceMeasure := ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩
  let : IsFiniteMeasure (logRegularizationReference U (fun x => normPlus x ^ (-4 : ℝ))) := by
    rw [show logRegularizationReference U (fun x => normPlus x ^ (-4 : ℝ)) =
      gmcReferenceMeasure.restrict U by
        rw [logRegularizationReference_restrict_of_subset (fun x => normPlus x ^ (-4 : ℝ)) hUopen.measurableSet (subset_univ _)]
        simp only [logRegularizationReference, Measure.restrict_univ, gmcReferenceMeasure]]; infer_instance
  let V := fun ω i => Xc ω 0 (-s i)
  let V' := fun ω i => Xc ω 0 (s i)
  have hfdd ε (_hε : 0 < ε) (_hεb : ε ≤ min (min (m / 2) 1) 1) n (xs : Fin n → ℂ) :
      P.map (fun ω => (V ω, fun i => Z ω (xs i) (Real.log (1 / ε)))) =
      P.map (fun ω => (V' ω, fun i => Xc ω (xs i) (Real.log (1 / ε)))) :=
    by
      let Q  := Fin.append (fun i => (0, s i)) (fun i => (xs i, Real.log (1 / ε)))
      let L : (Fin (l + n) → ℝ) → (Fin l → ℝ) × (Fin n → ℝ) := fun v =>
        (fun i => v (Fin.castAdd n i), fun j => v (Fin.natAdd l j))
      have hL : Measurable L := by fun_prop
      have hp := congrArg (fun μ => μ.map L) (inversionCircle_fdd_law hX (fun i ω => Z ω (Q i).1 (Q i).2) (fun i => hmem _ _) (fun i => g (Q i)) (fun i => hg (Q i)) (fun i => hlim (Q i)) hX hc Q (fun i => hgap (Q i)))
      rw [AEMeasurable.map_map_of_aemeasurable hL.aemeasurable (AEMeasurable.of_eval fun i => (hmem _ _).aemeasurable),
        AEMeasurable.map_map_of_aemeasurable hL.aemeasurable (AEMeasurable.of_eval fun i => (hc.2.1 _ _).aemeasurable)] at hp
      simp only [Function.comp_def, L, Q, Fin.append_left, Fin.append_right] at hp
      exact Eq.trans (by
              apply Measure.map_congr
              filter_upwards [(ae_all_iff.mpr fun i => inversionCircle_origin_ae_eq (s i) hc hX (hmem 0 (s i)) (hg (0, s i)) (hgap (0, s i)) (hlim (0, s i)))] with ω hω
              grind) hp
  have heq μ j  :=
    integral_restrict_eq_integral_of_zero_on_compl μ hUopen.measurableSet (boundedContinuousFunction_eq_zero_off_tsupport_subset (hfU j))
  exact (Measure.map_congr (by
      filter_upwards [hNae] with ω hω
      grind)).symm.trans ((admissibleLogChaos_limit_joint_vector_law_of_fdd (measurable_pi_iff.mpr fun i =>
                                                         (hc.1 (-s i)).comp (measurable_id.prodMk measurable_const)) (measurable_pi_iff.mpr fun i =>
                                                          (hc.1 (s i)).comp (measurable_id.prodMk measurable_const)) hZ (isCircleAverage_admissible hX hc hUopen) hN hA hfdd hfc hfU).trans (Measure.map_congr (by
      filter_upwards [hAae] with ω hω
      grind)))

/-- Full bounded test-vector inversion law jointly with the reversed radial coordinates.
Compact annular cutoffs exhaust the plane outside its zero atom. -/
theorem gmc_inversion_joint_test_vector_law {s : Fin l → ℝ} :
    P.map (fun ω => (fun i => Xc ω 0 (-s i), fun j => ∫ x, f j x ∂(M ω).map
       fun z  => z⁻¹ )) =
      P.map  fun ω => (fun i => Xc ω 0 (s i), fun j => ∫ x, f j x ∂M ω)  := by
  let  := hX.1
  let N ω := (M ω).map fun z  => z⁻¹
  have hMm := equatorGFF_GMC_aemeasurable     hX hγ hγ2 hM
  have hNm  := (Measure.measurable_map _ measurable_inv).comp_aemeasurable hMm
  have hNfin ω : IsFiniteMeasure (N ω) := by let := hM.1 ω; infer_instance
  let q n j := f j * gmcInversionCutoff n
  have hqm n j := finiteMeasure_bcf_integral_aemeasurable   hMm (q n j) hM.1
  have hqn n j := finiteMeasure_bcf_integral_aemeasurable  (M := N) hNm (q n j) hNfin
  have hzero := gmc_atomless_at_zero_of_isGMCOf (P := P) (X := X) (γ := γ) (M := M) hγ hX hγ2 hM
  have hNzero : ∀ᵐ ω ∂P, N ω {0} = 0 := by
    filter_upwards [hzero] with ω hω
    rw [Measure.map_apply measurable_inv (measurableSet_singleton 0)]
    simp_all
  apply gmc_limit_joint_test_vector_law (limitX := fun ω j => ∫ x, f j x ∂N ω) (limitY := fun ω j => ∫ x, f j x ∂M ω) (AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable) (AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable) (fun n ω j => ∫ x, q n j x ∂N ω) fun n ω j => ∫ x, q n j x ∂M ω
  · fun_prop
  · fun_prop
  · exact AEMeasurable.of_eval fun j => finiteMeasure_bcf_integral_aemeasurable (P := P) (M := N) hNm (f j) hNfin
  · exact AEMeasurable.of_eval fun j => finiteMeasure_bcf_integral_aemeasurable (P := P) (M := M) hMm (f j) hM.1
  · intro n
    apply gmc_inversion_annular_joint_test_vector_law (P := P) (X := X) (Xc := Xc) (γ := γ) (M := M) (U := ({x  | 1 / (2 * (n + 2)) < ‖x‖ ∧ ‖x‖ < n + 3})) (m := 1 / (4 * ((n : ℝ) + 2))) (R := (n : ℝ) + 3) hc hX hγ hγ2 hM (isOpen_lt continuous_const continuous_norm |>.inter
        (isOpen_lt continuous_norm continuous_const)) (by positivity) (by positivity)
    · intro x hx
      constructor
      · have he : 2 * (1 / (4 * ((n : ℝ) + 2))) = 1 / (2 * ((n : ℝ) + 2)) := by
          grind
        grind
      grind
    · exact fun j => (gmcInversionCutoff_test_annular n (f j)).1
    · exact fun j => (gmcInversionCutoff_test_annular n (f j)).2
  · intro j
    apply tendstoInMeasure_of_tendsto_ae fun n => (hqn ..).aestronglyMeasurable
    filter_upwards [hNzero] with ω hω
    let := hNfin ω
    apply inversion_cutoff_integral_tendsto <;> assumption
  · intro j
    apply tendstoInMeasure_of_tendsto_ae fun n => (hqm ..).aestronglyMeasurable
    filter_upwards [hzero] with ω hω
    let := hM.1 ω
    apply inversion_cutoff_integral_tendsto <;> assumption

omit hc hX hγ hγ2 hM

abbrev RadialReflectionOpen := {U : Set ℂ // IsOpen U}

abbrev RadialReflectionOutput := TwoSidedPath × FiniteMeasure ℂ

def radialReflectionOutputCode (q : RadialReflectionOutput) :
    (ℚ → ℝ) × (RadialReflectionOpen → ℝ≥0∞) :=
  (radialRationalCode q.1, fun U => (q.2 : Measure ℂ) U.1)

/-- Finite radial evaluations and open masses determine the joint law of an ENTIRE
continuous radial path and finite random measure. Null-event measurability suffices. -/
theorem finite_random_radial_measure_law_of_open_fdd [IsProbabilityMeasure P] {A B : Ω → TwoSidedPath} (hA : AEMeasurable A P) (hB : AEMeasurable B P) {N : Ω → Measure ℂ} (hM : AEMeasurable M P) (hN : AEMeasurable N P) (hMf : ∀ ω, IsFiniteMeasure (M ω)) (hNf : ∀ ω, IsFiniteMeasure (N ω)) (hfdd : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (s : ι → ℚ)
      (U : κ → Set ℂ), (∀ j, IsOpen (U j)) →
      P.map (fun ω => (fun i => A ω (s i), fun j => M ω (U j))) =
      P.map  fun ω => (fun i => B ω (s i), fun j => N ω (U j)) ) :
    P.map (β := TwoSidedPath × FiniteMeasure ℂ) (fun ω => (A ω, ⟨M ω, hMf ω⟩)) =
      P.map (β := TwoSidedPath × FiniteMeasure ℂ)  fun ω => (B ω, ⟨N ω, hNf ω⟩)  := by
  classical
  let outM : Ω → RadialReflectionOutput := fun ω => (A ω, ⟨M ω, hMf ω⟩)
  let outN : Ω → RadialReflectionOutput := fun ω => (B ω, ⟨N ω, hNf ω⟩)
  let mStd : MeasurableSpace RadialReflectionOutput := inferInstance
  let mTarget : MeasurableSpace ((ℚ → ℝ) × (RadialReflectionOpen → ℝ≥0∞)) := inferInstance
  let mOutput := mTarget.comap radialReflectionOutputCode
  let : MeasurableSpace RadialReflectionOutput := mOutput
  have hto : @Measurable RadialReflectionOutput RadialReflectionOutput mStd mOutput id := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_id]
    exact ((measurable_radialRationalCode.comp measurable_fst).prodMk
             (measurable_pi_iff.mpr fun U => (Measure.measurable_coe U.2.measurableSet).comp
               (measurable_subtype_coe.comp measurable_snd))).comap_le
  have hom : AEMeasurable outM P := @Measurable.comp_aemeasurable Ω
    RadialReflectionOutput RadialReflectionOutput _ mOutput P mStd outM id hto (hA.prodMk
                                             (@AEMeasurable.subtype_mk Ω _ _ _ M P hM _ hMf))
  have hon : AEMeasurable outN P := @Measurable.comp_aemeasurable Ω
    RadialReflectionOutput RadialReflectionOutput _ mOutput P mStd outN id hto (hB.prodMk
                                             (@AEMeasurable.subtype_mk Ω _ _ _ N P hN _ hNf))
  let Crect := Set.image2 (· ×ˢ ·) (measurableCylinders (fun _ : ℚ => ℝ)) (measurableCylinders (fun _ : RadialReflectionOpen => ℝ≥0∞))
  have hrectgen : MeasurableSpace.generateFrom Crect = mTarget :=
    generateFrom_eq_prod generateFrom_measurableCylinders generateFrom_measurableCylinders (by
      refine ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, ?_⟩
      ext x; simp) (by
      refine ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, ?_⟩
      ext x; simp)
  let Cout := Set.preimage radialReflectionOutputCode '' Crect
  have hgen : mOutput = MeasurableSpace.generateFrom Cout := by
    dsimp only [mOutput, Cout]
    grind [MeasurableSpace.comap_generateFrom]
  have hcode : Measurable radialReflectionOutputCode := Measurable.of_comap_le le_rfl
  have hforget : @Measurable RadialReflectionOutput RadialReflectionOutput mOutput mStd id :=
    (show Measurable _ by
      have h := measurable_radialPathFromRationalCode.comp (measurable_fst.comp hcode)
      change Measurable (fun q : RadialReflectionOutput =>
        radialPathFromRationalCode (radialRationalCode q.1)) at h
      simpa only [radialPathFromRationalCode_code] using h).prodMk (show Measurable (fun q : RadialReflectionOutput => (q.2 : Measure ℂ)) by
      let : ∀ q : RadialReflectionOutput, IsFiniteMeasure _ := fun q => q.2.2
      apply Measurable.measure_of_isPiSystem (by rfl) isPiSystem_isOpen
      · intro S hS
        change IsOpen S at hS
        exact (measurable_pi_iff.mp (measurable_snd.comp hcode)) ⟨S, hS⟩
      · exact (measurable_pi_iff.mp (measurable_snd.comp hcode)) ⟨univ, isOpen_univ⟩).subtype_mk
  have hLaw : P.map outM = P.map outN := by
    apply MeasureTheory.ext_of_generate_finite Cout hgen (by
        intro S hS T hT hST
        rcases hS with ⟨S', hS', rfl⟩
        rcases hT with ⟨T', hT', rfl⟩
        refine ⟨S' ∩ T', isPiSystem_measurableCylinders.prod isPiSystem_measurableCylinders S' hS' T' hT' ?_, ?_⟩
        · rcases hST with ⟨q, hq⟩
          exact ⟨radialReflectionOutputCode q, hq⟩
        rfl)
    · intro S hS
      rcases hS with ⟨R, hR, rfl⟩
      rcases hR with ⟨Ar, hAr, Am, hAm, rfl⟩
      rcases (mem_measurableCylinders Ar).mp hAr with ⟨sr, Br, hBr, rfl⟩
      rcases (mem_measurableCylinders Am).mp hAm with ⟨sm, Bm, hBm, rfl⟩
      let vm ω := (fun i : sr => A ω (i.1 : ℝ), fun j : sm => M ω j.1.1)
      let vn ω := (fun i : sr => B ω (i.1 : ℝ), fun j : sm => N ω j.1.1)
      have hm : AEMeasurable vm P :=
        (AEMeasurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp_aemeasurable hA).prodMk
          (AEMeasurable.of_eval fun j =>
            (Measure.measurable_coe j.1.2.measurableSet).comp_aemeasurable hM)
      have hn : AEMeasurable vn P :=
        (AEMeasurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp_aemeasurable hB).prodMk
          (AEMeasurable.of_eval fun j =>
            (Measure.measurable_coe j.1.2.measurableSet).comp_aemeasurable hN)
      have hp : P (vm ⁻¹' (Br ×ˢ Bm)) = P (vn ⁻¹' (Br ×ˢ Bm)) := by
        have h := congrArg (fun μ => μ (Br ×ˢ Bm)) (hfdd sr sm (fun i => i.1) _ fun j => j.1.2)
        rw [Measure.map_apply_of_aemeasurable hm (hBr.prod hBm),
          Measure.map_apply_of_aemeasurable hn (hBr.prod hBm)] at h
        exact h
      have hs : MeasurableSet (radialReflectionOutputCode ⁻¹'
          (cylinder sr Br ×ˢ cylinder sm Bm)) := by
        apply hcode
        rw [← hrectgen]
        apply MeasurableSpace.measurableSet_generateFrom
        apply Set.mem_image2_of_mem <;> assumption
      rw [Measure.map_apply_of_aemeasurable hom hs, Measure.map_apply_of_aemeasurable hon hs]
      assumption
    simp
  have h := congrArg (fun μ => @Measure.map RadialReflectionOutput RadialReflectionOutput
    mOutput mStd id μ) hLaw
  rw [@AEMeasurable.map_map_of_aemeasurable Ω RadialReflectionOutput
RadialReflectionOutput _ mOutput mStd P id outM (@Measurable.aemeasurable RadialReflectionOutput RadialReflectionOutput
                                       mOutput mStd id _ hforget) hom, @AEMeasurable.map_map_of_aemeasurable Ω RadialReflectionOutput
  RadialReflectionOutput _ mOutput mStd P id outN (@Measurable.aemeasurable RadialReflectionOutput RadialReflectionOutput
                                         mOutput mStd id _ hforget) hon] at h
  assumption

include hc hX hγ hγ2 hM

/-- Reflection preserves the law of the ENTIRE actual polar projection
`DOZZ.lateralProjectedGMC`. Its proof uses simultaneous radial/GMC inversion,
retaining their source coupling. -/
theorem lateralProjectedGMC_reflection_law (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) :
    P.map (fun ω => (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map
       fun s  => -s ) =
    P.map  fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)  := by
  let T (q : TwoSidedPath × FiniteMeasure ℂ) := lateralProjectedGMC γ q.1 (q.2 : Measure ℂ)
  have hT : Measurable T := by
    change Measurable ((fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
      lateralProjectedGMC p.1.1 p.1.2 (p.2 : _)) ∘
      fun q : TwoSidedPath × _ => ((γ, q.1), q.2))
    apply measurable_lateralProjectedGMC_finite.comp <;> fun_prop
  have hMm := equatorGFF_GMC_aemeasurable hX hγ hγ2 hM
  have hA := originRadialPath_aemeasurable hc hcont
  have h := (AEMeasurable.map_map_of_aemeasurable hT.aemeasurable ((originReversedRadialPath_aemeasurable hA).prodMk (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ _ P ((Measure.measurable_map _ measurable_inv).comp_aemeasurable hMm) _ fun ω =>
                                                                                                                      (FiniteMeasure.map ⟨M ω, hM.1 ω⟩ fun x  => x⁻¹).2))).symm.trans
    ((congrArg (fun μ => μ.map T) (show P.map (β := TwoSidedPath × FiniteMeasure ℂ) _ = P.map (β := TwoSidedPath × FiniteMeasure ℂ) _ by
      let  := hX.1
      have hMm := equatorGFF_GMC_aemeasurable hX hγ hγ2 hM
      have hA := originRadialPath_aemeasurable hc hcont
      apply finite_random_radial_measure_law_of_open_fdd (originReversedRadialPath_aemeasurable hA) hA ((Measure.measurable_map _ measurable_inv).comp_aemeasurable hMm) hMm (fun ω =>
                                 (FiniteMeasure.map ⟨M ω, hM.1 ω⟩ _).2) hM.1
      intro ι κ _ _ s U hU
      calc
        _ = _ := Eq.trans (by
              apply Measure.map_congr
              filter_upwards [originRadialPath_eval_ae hcont] with ω hω
              apply Prod.ext
              · funext i
                apply hω <;> assumption
              rfl) (show P.map (fun ω => (fun i => Xc ω 0 (-((fun i => (s i)) : ι → ℝ) i), fun j => (M ω).map (fun z : ℂ => z⁻¹) (U j))) = P.map _ by
          classical
          let  := hX.1
          let eι  := (Fintype.equivFin ι).symm
          let eκ  := (Fintype.equivFin κ).symm
          let N ω := (M ω).map fun z  => z⁻¹
          have hMm := equatorGFF_GMC_aemeasurable hX hγ hγ2 hM
          have hNm : AEMeasurable N P := (Measure.measurable_map _ measurable_inv).comp_aemeasurable hMm
          have hNfin ω : IsFiniteMeasure (N ω) := by let := hM.1 ω; infer_instance
          let V ω i := Xc ω 0 (-((fun i => (s i)) : ι → ℝ) (eι i))
          let V' ω i := Xc ω 0 (((fun i => (s i)) : ι → ℝ) (eι i))
          have hV : AEMeasurable V P := AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable
          have hV' : AEMeasurable V' P := AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable
          let q n j := gmcOpenApprox _ (hU (eκ j)) n
          let A ω (j : Fin _) := (N ω (U (eκ j))).toReal
          let B ω (j : Fin _) := (M ω (U (eκ j))).toReal
          have hA : AEMeasurable A P := AEMeasurable.of_eval fun j =>
            ((Measure.measurable_coe (hU _).measurableSet).comp_aemeasurable hNm).ennreal_toReal
          have hB : AEMeasurable B P := AEMeasurable.of_eval fun j =>
            ((Measure.measurable_coe (hU _).measurableSet).comp_aemeasurable hMm).ennreal_toReal
          have hqn n j := finiteMeasure_bcf_integral_aemeasurable hNm (q n j) hNfin
          have hqm n j := finiteMeasure_bcf_integral_aemeasurable hMm (q n j) hM.1
          have hlaw : P.map (fun ω => (V ω, A ω)) = P.map (fun ω => (V' ω, B ω)) := by
            apply gmc_limit_joint_test_vector_law hV hV' (fun n ω j => ∫ x, q n j x ∂N ω) fun n ω j => ∫ x, q n j x ∂M ω
            · fun_prop
            · fun_prop
            · assumption
            · assumption
            · intro n
              apply gmc_inversion_joint_test_vector_law <;> assumption
            · intro j
              apply tendstoInMeasure_of_tendsto_ae fun n => (hqn n j).aestronglyMeasurable
              grind [ae_of_all, gmcOpenApprox_integral_tendsto]
            · intro j
              apply tendstoInMeasure_of_tendsto_ae fun n => (hqm n j).aestronglyMeasurable
              exact ae_of_all _ fun ω => by
                let := hM.1 ω
                apply gmcOpenApprox_integral_tendsto <;> assumption
          let post := fun v : (Fin _ → ℝ) × (Fin _ → ℝ) =>
            (fun i : ι => v.1 (eι.symm i), fun j : κ => ENNReal.ofReal (v.2 (eκ.symm j)))
          have hp : Measurable post := by fun_prop
          have heA : post ∘ (fun ω => (V ω, A ω)) =
              fun ω => (fun i => Xc ω 0 (-((fun i => (s i)) : ι → ℝ) i), fun j => N ω (U j)) := by
            funext ω
            apply Prod.ext
            · grind
            simp [post, A]
          have heB : post ∘ (fun ω => (V' ω, B ω)) =
              fun ω => (fun i => Xc ω 0 (((fun i => (s i)) : ι → ℝ) i), fun j => M ω (U j)) := by
            funext ω
            apply Prod.ext
            · grind
            · funext j
              simp only [post, B, Function.comp_apply, Equiv.apply_symm_apply]
              let := hM.1 ω
              simp
          exact Eq.trans (by rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable (hV.prodMk hA), heA]) ((congrArg (Measure.map post) hlaw).trans (by rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable (hV'.prodMk hB), heB])))
        _ = _ := by
          apply Measure.map_congr
          filter_upwards [originRadialPath_eval_ae hcont] with ω hω
          grind)).trans
      (AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (hA.prodMk (@AEMeasurable.subtype_mk Ω _ _ _ M P hMm _ hM.1))))
  change P.map (fun ω => lateralProjectedGMC γ (originReversedRadialPath _)
    ((M ω).map fun x : ℂ => _)) =
    P.map (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) at h
  grind [lateralProjectedGMC_reversed_inversion]

omit hc

/-- The actual equator GMC has its complete two-sided radial/lateral
decomposition, including whole-measure stationarity and reflection. -/
theorem equatorGFF_lateral_GMC_decomposition :
    ∃ A : Ω → TwoSidedPath,
      (∃ Xc , IsCircleAverage P X Xc ∧
        ∀ s , ∀ᵐ ω ∂P, A ω s = Xc ω 0 s) ∧
      AEMeasurable A P ∧ (∀ᵐ ω ∂P, A ω 0 = 0) ∧
        ProbabilityTheory.IsBrownianReal (fun t ω => A ω t) P ∧
        ProbabilityTheory.IsBrownianReal (fun t ω => A ω (-t)) P ∧
        IndepFun (fun ω => fun t : ℝ≥0 => A ω t)
          (fun ω => fun t : ℝ≥0 => A ω (-t)) P ∧
        AEMeasurable (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P ∧
        IndepFun (fun ω => A ω) (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P ∧
        IsLateralGMCOf P γ  fun ω =>
          lateralProjectedGMC γ (A ω) (M ω)  := by
  obtain ⟨Xc, hc, hm, hcont, hSource, hfin⟩ :=
    equatorGFF_exists_sourceLateralProjection hX γ hγ hγ2 hM
  have hA := originRadialPath_aemeasurable hc hcont
  have hB := originRadialPath_isBrownian hX hc hcont
  have hZ := lateralProjectedGMC_aemeasurable (γ := γ) hA (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM) hM.1
  refine ⟨originRadialPath Xc, ⟨Xc, hc, ?_⟩, hA, originRadialPath_zero_ae hc hcont,
    hB.1, hB.2, originRadialPath_halves_indep hX hc hcont, hZ, lateralProjectedGMC_indep hX hc γ hm hcont hγ hγ2 hM, ⟨hγ, hγ2, hX.1, hZ, hfin,  lateralProjectedGMC_translation_law P X Xc hX hc hm hcont
                                                                                                                                                       γ hγ hγ2 M hM , lateralProjectedGMC_reflection_law hc hX hγ hγ2 hM hcont, fun a b _hab => lateralProjectedGMC_interval_intensity hγ hγ2 hX hc hm hcont hM .., ⟨X, M, hSource⟩⟩⟩
  · intro s
    exact (originRadialPath_eval_ae hcont).mono fun ω hω => hω s

end DOZZ.Proofs
