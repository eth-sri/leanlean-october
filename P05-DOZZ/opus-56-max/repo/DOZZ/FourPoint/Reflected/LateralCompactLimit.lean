module

public import DOZZ.Brownian.Lateral.UniformWeightLimit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Statements.Complex.ComplexPolydisc
import Mathlib.Tactic
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Assembly.CutoffIntegral
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.Correlations.Tails.ProbabilityPullback
public import DOZZ.Correlations.Symmetry.CorrelatedScalarLimit
import DOZZ.ShiftEquations.Mobius.RepinGMC
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
public import DOZZ.Statements.GMC.GmcRootedMeasure
import DOZZ.GMC.SharpMoments.ReverseJensen
public import DOZZ.Brownian.Lateral.CutoffLaw
public import DOZZ.GMC.FieldChaosNegativePower
public import DOZZ.GMC.FieldChaosConvexPower
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.GMC.FiniteGaussianProduct

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace S]
  [IsProbabilityMeasure P] {Φ : ℝ → Ω → S → ℝ} {N : Ω → Measure ℂ} {K : Set ℂ} {ν : Measure S}
  (hK : IsCompact K) (γ : ℝ) (h : S → ℝ≥0) {Z : Ω → ℝ} (c : ℝ) {q : ℝ} (hq : 0 < q)

include hK in
/-- The actual compact admissible chaos convergence supplies exactly the finite-field mass
convergence required by the limiting negative-power Kahane comparison
`DOZZ.kahane_limit_field_negative_power`. -/
theorem reflected_admissible_field_test_limit {U : Set ℂ} {dens : ℂ → ℝ} {ε₀ : ℝ} {Y : Ω → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hN : IsAdmissibleGMCVersion P U dens Y γ N) (hKU : K ⊆ U) {f : BoundedContinuousFunction ℂ ℝ} (hf : ∀ x, 0 ≤ f x) (hfK : tsupport f ⊆ K) {R₀ : ℝ} (hR₀ : Real.exp (-R₀) ≤ ε₀) :
    IsFiniteMeasure ((logRegularizationReference U dens).restrict K) ∧
    TendstoInMeasure P
      (fun r ω => (fieldChaosMass P
        (fun ω x => Y ω (Real.exp (-max r R₀)) x)
        ((logRegularizationReference U dens).restrict K)
        (fun x => (f x).toNNReal) γ ω).toReal) atTop
      (fun ω => ∫ x, f x ∂N ω) := by
  refine ⟨⟨by simpa using lt_top_iff_ne_top.mpr (admissible_logRegularization_reference_measure_ne_top hY hK hKU)⟩, ?_⟩
  have hf0 : ∀ x ∉ K, _ := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hfK h)
  have hr r : Real.exp (-max r R₀) ≤ ε₀ :=
    (Real.exp_le_exp.mpr (by simp)).trans hR₀
  have hi r := Assembly.admissibleCutoff_integrand_integrable_ae hY K hK γ hKU _ (hr r) _ f.continuous.measurable (f.norm_coe_le_norm) hf0
  have he r : (fun ω => regularizedLogChaosTestMass P U dens Y γ (max r R₀) ω f) =ᵐ[P]
      (fun ω => (fieldChaosMass P (fun ω => Y ω (Real.exp (-max r R₀)))
        ((logRegularizationReference U dens).restrict K)
        (fun x => (f x).toNNReal) γ ω).toReal) := by
    filter_upwards [hi r] with ω hω
    have hnon : ∀ᵐ x ∂(logRegularizationReference U dens).restrict K,
        0 ≤ _ * Real.exp (γ * Y ω (Real.exp (-max r R₀)) x - γ ^ 2 / 2 *
          ∫ ω', Y ω' (Real.exp (-max r R₀)) x ^ 2 ∂P) :=
      ae_of_all _ fun x => mul_nonneg (hf x) (by positivity)
    have hm := ofReal_integral_eq_lintegral_ofReal hω.integrableOn hnon
    have hid : fieldChaosMass P (fun ω => Y ω (Real.exp (-max r R₀)))
        ((logRegularizationReference U dens).restrict K) (fun x => (f x).toNNReal) γ ω =
      ∫⁻ x, ENNReal.ofReal (f x * Real.exp (γ * Y ω (Real.exp (-max r R₀)) x - γ ^ 2 / 2 *
        ∫ ω', Y ω' (Real.exp (-max r R₀)) x ^ 2 ∂P))
          ∂(logRegularizationReference U dens).restrict K := by
      apply lintegral_congr
      intro x
      exact (ENNReal.ofReal_mul (hf x)).symm
    rw [hid, ← hm, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon)]
    exact (integral_restrict_eq_integral_of_zero_on_compl _ hK.measurableSet fun x hx => by grind).symm
  exact TendstoInMeasure.congr he (by simp)
    ((hN.2.2.2 f (hK.of_isClosed_subset (isClosed_tsupport _) hfK) (hfK.trans hKU)).comp (tendsto_atTop_mono (fun r => le_max_left ..) tendsto_id))

/-- A common independent Gaussian has the exact Wick factor for any limiting mass observable,
without assuming that its negative moment is finite. -/
theorem reflected_common_scalar_moment (hZ : AEMeasurable Z P) {p : ℝ} :
     ∫⁻ u , ENNReal.ofReal
      (Real.exp (γ*c*u.2-γ^2/2*c^2) * Z u.1) ^ p ∂P.prod (gaussianReal 0 1)  =
      ENNReal.ofReal (Real.exp (γ^2*c^2/2*(p^2-p))) *
        ∫⁻ ω, ENNReal.ofReal (Z ω) ^ p ∂P := by
  let Q  := gaussianReal 0 1
  let G (z : ℝ) := Real.exp (γ*c*z-γ^2/2*c^2)
  have hGp (z : ℝ) : G z ^ p =
      Real.exp (-(p*(γ^2/2*c^2))) * Real.exp ( p*γ*c *z) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
    ring_nf
  have hF  :=
    hZ.ennreal_ofReal.pow_const p
  have hGm : AEMeasurable (fun z => ENNReal.ofReal (G z) ^ p) Q := by
    fun_prop
  have he (u : Ω × ℝ) : ENNReal.ofReal (G u.2 * Z u.1) ^ p =
      ENNReal.ofReal (Z u.1) ^ p * ENNReal.ofReal (G u.2) ^ p := by
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, mul_comm]
  change  ∫⁻ u , ENNReal.ofReal (G u.2 * _) ^ p ∂P.prod Q  = _
  simp_rw [he]
  rw [lintegral_prod_mul hF hGm, show  ∫⁻ z, ENNReal.ofReal _ ^ p ∂Q  =
      ENNReal.ofReal _ by
      rw [show (fun z => ENNReal.ofReal _ ^ p) = fun z => ENNReal.ofReal _ by
        funext z
        exact ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ofReal_integral_eq_lintegral_ofReal (by
          simp_rw [hGp]
          exact (integrable_exp_mul_gaussianReal _).const_mul _)
        (ae_of_all _ fun z => Real.rpow_nonneg (by positivity) p), show  ∫ z, G z ^ p ∂Q  = Real.exp (γ^2*c^2/2*(p^2-p)) by
          simp_rw [hGp]
          rw [integral_const_mul, show  ∫ z , Real.exp _ ∂Q  = Real.exp ((p*γ*c)^2/2) by
              change mgf id Q _ = _
              rw [mgf_id_gaussianReal]
              simp, ← Real.exp_add]
          ring_nf], mul_comm]

/-- The literal common-Gaussian field mass converges to the multiplied actual limiting mass. -/
theorem reflected_common_scalar_field_limit (hΦ : ∀ r, IsCenteredGaussianField P (Φ r)) (hconv : TendstoInMeasure P (fun r ω => (fieldChaosMass P (Φ r) ν h γ ω).toReal) atTop Z) :
    TendstoInMeasure (P.prod (gaussianReal 0 1))
      (fun r u => (fieldChaosMass (P.prod (gaussianReal 0 1))
        (fun u x => Φ r u.1 x + c*u.2) ν h γ u).toReal) atTop
      (fun u : Ω × ℝ => Real.exp (γ*c*u.2-γ^2/2*c^2) * Z u.1) := by
  have hG : Measurable  fun u : Ω × ℝ => Real.exp (γ*c*u.2-γ^2/2*c^2)  := by fun_prop
  apply TendstoInMeasure.congr _ (Filter.EventuallyEq.refl _ _) (DOZZ.Proofs.tendstoInMeasure_const_mul hG (tendstoInMeasure_measurePreserving measurePreserving_fst hconv))
  intro r
  apply ae_of_all
  rintro ⟨ω, z⟩
  dsimp only
  rw [fieldChaosMass_independent_common_scalar_factor γ ν (hΦ r) h c ω z,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

include hq

/-- The exact comparison factor survives cutoff removal using the limiting Kahane comparison
`DOZZ.kahane_limit_field_negative_power`. No convergence of negative moments or uniform
integrability is assumed. -/
theorem reflected_kahane_decoupling_limit (hΦ : ∀ r, IsCenteredGaussianField P (Φ r)) {A : Set S} (hA : MeasurableSet A) [IsFiniteMeasure ν] (hh : Measurable h) (hhb : ∃ b , ∀ x, h x ≤ b) (hcross : ∀ r, ∀ᵐ xy ∂ν.prod ν, ¬(xy.1 ∈ A ↔ xy.2 ∈ A) →
      |gaussianCovariance P (fun ω => Φ r ω xy.1) (fun ω => Φ r ω xy.2)| ≤ c ^ 2) {ZX : Ω → ℝ} {ZY : Ω × Ω → ℝ} (hXconv : TendstoInMeasure P
      (fun r ω => (fieldChaosMass P (Φ r) ν h γ ω).toReal) atTop ZX) (hYconv : TendstoInMeasure (P.prod P)
      (fun r ω => (fieldChaosMass (P.prod P) (reflected_decoupled_field (Φ r) A)
        ν h γ ω).toReal) atTop ZY) :
    let m := ENNReal.ofReal (Real.exp (γ ^ 2 * c ^ 2 / 2 * (q ^ 2 + q)))
    (∫⁻ ω, ENNReal.ofReal (ZX ω) ^ (-q) ∂P) ≤
      m * (∫⁻ ω, ENNReal.ofReal (ZY ω) ^ (-q) ∂P.prod P) ∧
    (∫⁻ ω, ENNReal.ofReal (ZY ω) ^ (-q) ∂P.prod P) ≤
      m * (∫⁻ ω, ENNReal.ofReal (ZX ω) ^ (-q) ∂P) := by
  let Ψ r := reflected_decoupled_field (Φ r) A
  have hΨ r : IsCenteredGaussianField (P.prod P) (reflected_decoupled_field (Φ r) A) := by
      have hΦ := (hΦ r)
      constructor
      · exact ((hΦ.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator (measurable_snd hA)).add ((hΦ.1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).indicator (measurable_snd hA.compl))
      · intro n x
        have h := isCenteredJointlyGaussian_prod_add   (centeredJointlyGaussian_coordinate_mul  (hΦ.2 n x) fun i => A.indicator (fun _ => (1 : ℝ)) (x i)) (centeredJointlyGaussian_coordinate_mul  (hΦ.2 n x) fun i => Aᶜ.indicator (fun _ => (1 : ℝ)) (x i))
        grind [reflected_decoupled_field, gluedField_indicator_eq_mul]
  have hsand r x y
      (hb : ¬(x ∈ A ↔ y ∈ A) →
        |gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y)| ≤ c ^ 2) :
      gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y) ≤
        gaussianCovariance (P.prod P) (fun ω => Ψ r ω x) (fun ω => Ψ r ω y) + c^2 ∧
      gaussianCovariance (P.prod P) (fun ω => Ψ r ω x) (fun ω => Ψ r ω y) ≤
        gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y) + c^2 := by
    rw [reflected_decoupled_field_covariance  (hΦ r) A ..]
    by_cases he : x ∈ A ↔ y ∈ A
    · rw [ite_eq_left he]
      grind [sq_nonneg]
    grind
  have hu r x y
      (hb : ¬(x ∈ A ↔ y ∈ A) →
        |gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y)| ≤ c ^ 2) :
      gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y) ≤
        gaussianCovariance ((P.prod P).prod (gaussianReal 0 1))
          (fun u => Ψ r u.1 x + c*u.2) (fun u => Ψ r u.1 y + c*u.2) := by
    rw [gaussianCovariance_field_independent_common_scalar_add (Φ := Ψ r) (hΨ r) c]
    simp_all
  have hl r x y
      (hb : ¬(x ∈ A ↔ y ∈ A) →
        |gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y)| ≤ c ^ 2) :
      gaussianCovariance (P.prod P) (fun ω => Ψ r ω x) (fun ω => Ψ r ω y) ≤
        gaussianCovariance (P.prod (gaussianReal 0 1))
          (fun u => Φ r u.1 x + c*u.2) (fun u => Φ r u.1 y + c*u.2) := by
    rw [gaussianCovariance_field_independent_common_scalar_add  (hΦ r) c]
    simp_all
  have hup := kahane_limit_field_negative_power ν h hh γ hhb hq hΦ (fun r => independent_common_scalar_add_isCenteredGaussianField (hΨ r) c) (fun r => (hcross r).mono fun xy => hu r xy.1 xy.2) (fun r => ae_of_all _ fun x => by simpa only [gaussianCovariance, pow_two] using hu r x x fun he => False.elim (he Iff.rfl)) hXconv (reflected_common_scalar_field_limit    γ h c hΨ hYconv)
  have hlo := kahane_limit_field_negative_power (Φ := Ψ) (q := q) (ZX := ZY) ν h hh γ hhb hq hΨ (fun r => independent_common_scalar_add_isCenteredGaussianField (P := P) (hΦ r) c) (fun r => (hcross r).mono fun xy => hl r xy.1 xy.2) (fun r => ae_of_all _ fun x => by simp_all [gaussianCovariance, pow_two]) hYconv (reflected_common_scalar_field_limit (P := P) (Φ := Φ) (ν := ν) (Z := ZX) γ h c hΦ hXconv)
  simp at hup hlo
  rw [reflected_common_scalar_moment  γ c (hYconv.aemeasurable fun r =>
             (centeredGaussianField_fieldChaosMass_measurable _ (hΨ r) h hh ..).ennreal_toReal.aemeasurable)] at hup
  rw [reflected_common_scalar_moment   γ c (hXconv.aemeasurable fun r =>
                                (centeredGaussianField_fieldChaosMass_measurable  _ (hΦ r) h hh ..).ennreal_toReal.aemeasurable)] at hlo
  grind

include hK

omit [IsProbabilityMeasure P] in
/-- The actual limiting lateral chaos obeys the two-sided independent-region comparison.
Both cutoff convergence hypotheses are proved from its admissible-version carrier. -/
theorem reflected_lateral_compact_chaos_comparison {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) {ρ : ℝ} (hρ : 0 < ρ) (hN : IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity
      (originLateralCircleRegularization Xc ρ) γ N) (hKU : K ⊆ originLateralChart ρ) {A : Set ℂ} (hA : MeasurableSet A) {R r η : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / 2) (hr : 0 < r) (hη : 0 < η) (hinner : ∀ x ∈ K, x ∈ A → ‖x‖ ≤ R*r) (houter : ∀ x ∈ K, x ∉ A → r ≤ ‖x‖) {f₀ f₁ : BoundedContinuousFunction ℂ ℝ} (hf₀ : ∀ x, 0 ≤ f₀ x) (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₀K : tsupport (f₀ : ℂ → ℝ) ⊆ K) (hf₁K : tsupport (f₁ : ℂ → ℝ) ⊆ K) (hf₀A : tsupport (f₀ : ℂ → ℝ) ⊆ A) (hf₁A : tsupport (f₁ : ℂ → ℝ) ⊆ Aᶜ) :
    let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
    (∫⁻ ω, ENNReal.ofReal (∫ x, (f₀+f₁) x ∂N ω) ^ (-q) ∂P) ≤
      m * (∫⁻ ω : Ω × Ω, ENNReal.ofReal
        ((∫ x, f₀ x ∂N ω.1) + ∫ x, f₁ x ∂N ω.2) ^ (-q) ∂P.prod P) ∧
    (∫⁻ ω : Ω × Ω, ENNReal.ofReal
        ((∫ x, f₀ x ∂N ω.1) + ∫ x, f₁ x ∂N ω.2) ^ (-q) ∂P.prod P) ≤
      m * (∫⁻ ω, ENNReal.ofReal (∫ x, (f₀+f₁) x ∂N ω) ^ (-q) ∂P) := by
  let _  := hX.1
  let Y := originLateralCircleRegularization Xc ρ
  have hY := originLateralCircleRegularization_admissible hX ρ hc hm hρ
  obtain ⟨d, hd, hb⟩ := reflected_lateral_cutoff_cross_bound hX hc hm hρ hK hKU hR (mul_pos (by linarith) hr : 0 < (1-R)*r) hη
  let δ := min d (min ρ 1)
  let R₀ := -Real.log δ
  have hR₀ : Real.exp (-R₀) = δ := by rw [neg_neg, Real.exp_log (lt_min hd (lt_min hρ (by norm_num)))]
  have hR₀ρ : Real.exp (-R₀) ≤ min ρ 1 := hR₀ ▸ min_le_right _ _
  have hcut a : Real.exp (-max a R₀) ≤ min d ρ := by
    apply (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))).trans
    grind
  let Φ := fun a ω => Y ω (Real.exp (-max a R₀))
  have hΦ a : IsCenteredGaussianField P (Φ a) := by
    constructor
    · exact originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ _
    · intro n xs
      exact originLateralCircleRegularization_gaussian hX ρ hc hm hρ n fun i => (Real.exp (-max a R₀), xs i)
  let f := f₀+f₁
  obtain ⟨hν, hXc⟩ := reflected_admissible_field_test_limit hK γ hY hN hKU (f := f) (fun x => add_nonneg (hf₀ x) (hf₁ x)) ((tsupport_add f₀ f₁).trans (union_subset hf₀K hf₁K)) hR₀ρ
  let ν := (logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity).restrict K
  let _ := hν
  have ho a x y (hxK : x ∈ K) (hyK : y ∈ K)
      (hx : x ∉ A) (hy : y ∈ A) :
      |gaussianCovariance P (fun ω => Φ a ω x) (fun ω => Φ a ω y)| ≤ 2*R+η := by
    have hxo := houter x hxK hx
    have hyi := hinner y hyK hy
    exact hb _ _ (Real.exp_pos _) (hcut a) (Real.exp_pos _) (hcut a) x hxK y hyK (by
        have hh := norm_sub_norm_le x y
        linarith) (hyi.trans (mul_le_mul_of_nonneg_left hxo hR0))
  have hcross a : ∀ᵐ xy ∂ν.prod ν, ¬(xy.1 ∈ A ↔ xy.2 ∈ A) →
      |gaussianCovariance P (fun ω => Φ a ω xy.1) (fun ω => Φ a ω xy.2)| ≤
        (Real.sqrt (2*R+η))^2 := by
    have hk : ∀ᵐ x ∂ν, _ := ae_restrict_mem hK.measurableSet
    filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hk), ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hk)] with xy hxK hyK hne
    rw [Real.sq_sqrt (by linarith)]
    by_cases hx : xy.1 ∈ A
    · rw [show gaussianCovariance P _ _ =
          gaussianCovariance P (fun ω => Φ a ω xy.2) (fun ω => Φ a ω xy.1) by
          unfold gaussianCovariance
          simp only [mul_comm]]
      exact ho a xy.2 xy.1 hyK hxK (fun hy => hne ⟨fun _ => hy, fun _ => hx⟩) hx
    · exact ho a xy.1 xy.2 hxK hyK hx (by
          by_contra hh
          exact hne ⟨fun h => False.elim (hx h), fun h => False.elim (hh h)⟩)
  have hc' := reflected_kahane_decoupling_limit γ _ _ hq hΦ hA f.continuous.measurable.real_toNNReal ⟨‖f‖.toNNReal, fun x => Real.toNNReal_mono ((le_abs_self _).trans (f.norm_coe_le_norm x))⟩ hcross hXc (show TendstoInMeasure (P.prod P) (fun r ω => (fieldChaosMass (P.prod P) (reflected_decoupled_field (fun ω x => Y ω (Real.exp (-max r R₀)) x) A) ((logRegularizationReference ((originLateralChart ρ) : Set ℂ) ((originLateralPlaneDensity) : ℂ → ℝ)).restrict K) (fun x => (f₀ x + f₁ x).toNNReal) γ ω).toReal) atTop (fun ω : Ω × Ω => (∫ x, f₀ x ∂N ω.1) + ∫ x, f₁ x ∂N ω.2) by
      obtain ⟨hν, hc₀⟩ := reflected_admissible_field_test_limit hK γ hY hN hKU hf₀ hf₀K hR₀ρ
      let _ := hν
      have h0 (x : ℂ) (hx : x ∉ A)  :=
        image_eq_zero_of_notMem_tsupport fun h => hx (hf₀A h)
      have h1 (x : ℂ) (hx : x ∈ A)  :=
        image_eq_zero_of_notMem_tsupport fun h => hf₁A h hx
      have he (r : ℝ) (ω : Ω × Ω) :
          fieldChaosMass (P.prod P) (reflected_decoupled_field (Φ r) A) ν
            (fun x => (f₀ x + f₁ x).toNNReal) γ ω =
          fieldChaosMass P (Φ r) ν (fun x => (f₀ x).toNNReal) γ ω.1 +
            fieldChaosMass P (Φ r) ν (fun x => (f₁ x).toNNReal) γ ω.2 := by
        rw [reflected_decoupled_field_mass (hΦ r) A hA]
        congr 1
        · unfold fieldChaosMass
          rw [← lintegral_indicator hA]
          apply lintegral_congr
          intro x
          dsimp only
          by_cases hx : x ∈ A
          · simp [hx, h1 x hx]
          simp [hx, h0 x hx]
        · unfold fieldChaosMass
          rw [← lintegral_indicator hA.compl]
          apply lintegral_congr
          intro x
          dsimp only
          by_cases hx : x ∈ A
          · simp [hx, h1 x hx]
          simp [hx, h0 x hx]
      have ht := tendstoInMeasure_sub _ _ (tendstoInMeasure_measurePreserving measurePreserving_fst hc₀) (DOZZ.Proofs.tendstoInMeasure_const_mul (E := fun _ : Ω × Ω => (-1 : ℝ)) measurable_const (tendstoInMeasure_measurePreserving measurePreserving_snd (reflected_admissible_field_test_limit hK γ hY hN hKU hf₁ hf₁K hR₀ρ).2))
      simp at ht
      apply TendstoInMeasure.congr _ (Filter.EventuallyEq.refl _ _) ht
      intro r
      have hfinite (f : BoundedContinuousFunction ℂ ℝ)  :=
        centeredGaussianField_fieldChaosMass_ne_top_ae (hΦ r) ⟨ν, inferInstance⟩ _ f.continuous.measurable.real_toNNReal ⟨‖f‖.toNNReal, fun x => Real.toNNReal_mono (by
            exact (le_abs_self (f x)).trans (f.norm_coe_le_norm x))⟩ γ
      have hfin₀ : ∀ᵐ ω  ∂P.prod P,
          fieldChaosMass P _ ν _ γ ω.1 ≠ ⊤ :=
        measurePreserving_fst.quasiMeasurePreserving.ae (hfinite f₀)
      have hfin₁ : ∀ᵐ ω  ∂P.prod P,
          fieldChaosMass P _ ν _ γ ω.2 ≠ ⊤ :=
        measurePreserving_snd.quasiMeasurePreserving.ae (hfinite f₁)
      filter_upwards [hfin₀, hfin₁] with ω hω hω'
      rw [he, ENNReal.toReal_add hω hω'])
  grind

end DOZZ.Proofs
