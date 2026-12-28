module

import DOZZ.Correlations.SeparatedTail.MixedMoment
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.Correlations.Tails.TranslatedPolar
import DOZZ.GMC.SharpMoments.SeibergUniform
public import DOZZ.GMC.Moments.WeightedDyadic
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Correlations.Tails.ParameterIntegralLimit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.Correlations.Tails.OriginPolarMass
public import DOZZ.Complex.Charge
public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.Correlations.SeparatedTail.SingularMoment
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Correlations.Continuity.MomentLimit
public import DOZZ.Correlations.Residue.ChartMass
public import DOZZ.GMC.Construction.CircleAverageJointVersion

@[expose] public noncomputable section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} {N : ℕ} [MeasurableSpace Ω] (γ : ℝ) {P : Measure Ω} {X : Ω → Distr}
  (β : Fin (N + 1) → ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X) {M : Ω → Measure ℂ}
  (hM : IsGMCOf P X γ M) (α : Fin N → ℝ) (r : ℝ) {Xc : Ω → ℂ → ℝ → ℝ} (z : Fin N → ℂ) (hr : 0 ≤ r)
  (hXc : IsCircleAverage P X Xc) {x : ℂ} {O : Set ℂ} (ho : MeasurableSet O)

/-- A power of the doubled cutoff radius has the exact exponential rate. -/
theorem scaled_exp_radius_power (k : ℝ) :
    (2 * Real.exp (-r)) ^ k = 2 ^ k * Real.exp (-k * r) := by
  rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
  congr 1
  ring_nf

include hγ hγ2 hX hM

/-- The complete excluded Coulomb mass has a uniform exponentially decaying small moment
on every bounded charge box with a strict upper charge gap. -/
theorem complement_exponential_moment {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsep : ∀ k j, j ≠ k → 2 * δ ≤ ‖z j - z k‖) (A : ℝ) {a gap m : ℝ} (hgap : 0 < gap) (ha : a + gap < Q γ) (hm : 0 < m) (hm1 : m ≤ 1) (hms : m < min (4 / γ ^ 2) (2 / γ * (Q γ - (a + gap)))) :
    ∃ K , K < ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ α αinf, (∀ i, |α i| ≤ A) → |αinf| ≤ A →
        (∀ i, α i ≤ a) → αinf ≤ a →
         ∫⁻ ω, (∫⁻ x in (retainedRegion z n)ᶜ,
          coulombWeight γ α z αinf x ∂M ω) ^ m ∂P  ≤
          ENNReal.ofReal (Real.exp (-(γ * gap * m) * n)) * K := by
  obtain ⟨C, hC, hb⟩ := (show ∃ K , K < ⊤ ∧ ∀ (α : Fin N → ℝ) (αinf : ℝ), (∀ i, |α i| ≤ A) → |αinf| ≤ A → (∀ i, α i ≤ a) → αinf ≤ a → ∀ r : ℝ, 2 * Real.exp (-r) ≤ δ → 1 ≤ Real.exp r / 2 → (∀ i, 2 * ‖z i‖ ≤ Real.exp r / 2) → (∫⁻ ω, (∫⁻ x in (retainedRegion z r)ᶜ, coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) ≤ ENNReal.ofReal ((2 * Real.exp (-r)) ^ (γ * gap * m)) * K by
      classical
      have hroot k : ∃ C , C < ⊤ ∧ ∀ (α : Fin N → ℝ) (αinf : ℝ), (∀ i, |α i| ≤ A) → |αinf| ≤ A → α k ≤ a → ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → (∫⁻ ω, (∫⁻ x in Metric.ball (z k) ρ, coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) ≤ ENNReal.ofReal (ρ ^ (γ * gap * m)) * C := by
          obtain ⟨C, hC, hdec⟩ := weighted_small_ball_moment_decay γ hX hγ hγ2 hM hgap ha (z k) δ hδ hm hms
          let L := (2 + 2 * ∑ j, ‖z j‖) / δ
          have hL : 1 ≤ L := by
            apply (le_div_iff₀ hδ).mpr
            grind [Finset.sum_nonneg]
          let B := ENNReal.ofReal (L ^ ((N + 1) * (γ * A)))
          refine ⟨B ^ m * C, ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg hm.le ENNReal.ofReal_ne_top) hC, ?_⟩
          intro α αinf hα hi hk ρ hρ hρδ
          have he : ∑ j, |γ * α j| + |γ * αinf| ≤ (N + 1) * (γ * A) := by
            have hs : ∑ j, |γ * α j| ≤ N * (γ * A) := by
              calc
                _ ≤ ∑ j : Fin N, γ * A := Finset.sum_le_sum fun j _ => by
                 rw [abs_mul, abs_of_pos hγ]
                 simp_all
                _ = _ := by simp
            have hinf : |γ * αinf| ≤ γ * A := by
              rw [abs_mul, abs_of_pos hγ]
              gcongr
            linarith
          have hb  :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL he)
          have hatom := gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z k)
          have hw := gmc_weighted_mass_aemeasurable hX hγ hγ2 hM (α k) (z k) ρ
          calc
            _ ≤ ∫⁻ ω, (B * weightedGmcBallMass γ (M ω) (α k) (z k) ρ) ^ m ∂P := by
              apply lintegral_mono_ae
              filter_upwards [hatom] with ω hω
              apply ENNReal.rpow_le_rpow _ hm.le
              exact (show (∫⁻ x in Metric.ball _ ρ, coulombWeight γ α z αinf x ∂((M ω) : Measure ℂ)) ≤ ENNReal.ofReal _ * weightedGmcBallMass γ _ _ _ ρ by
                  have hsep := (hsep k)
                  have hw : Measurable  fun x : ℂ => ENNReal.ofReal ‖x - z k‖ ^ (-γ * α k)  :=
                    (ENNReal.measurable_ofReal.comp (by fun_prop)).pow_const _
                  unfold weightedGmcBallMass
                  simp only [ENNReal.rpow_eq_pow]
                  rw [← lintegral_const_mul _ hw]
                  apply lintegral_mono_ae
                  filter_upwards [ ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hω) , ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxk hx
                  exact coulombWeight_le_root α γ z hδ αinf _ hδ1 hsep (Metric.ball_subset_ball hρδ hx) hxk).trans
                (mul_le_mul_left hb _)
            _ ≤ _ := Eq.trans_le (by
                  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hm.le]
                  exact lintegral_const_mul'' _ (hw.pow_const m)) ((mul_le_mul_right (hdec (α k) hk ρ hρ (le_min hρδ (hρδ.trans hδ1))) _).trans_eq (by ring))
      choose C hC hroot using hroot
      obtain ⟨D, hD, hext⟩ := (show ∃ C , C < ⊤ ∧ ∀ (α : Fin N → ℝ) (αinf : ℝ), (∀ i, |α i| ≤ A) → αinf ≤ a → ∀ R : ℝ, 1 ≤ R → (∀ i, 2 * ‖z i‖ ≤ R) → (∫⁻ ω, (∫⁻ x in {x  | R < ‖x‖}, coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) ≤ ENNReal.ofReal ((1 / R) ^ (γ * gap * m)) * C by
          obtain ⟨C, hC, hdec⟩ := weighted_small_ball_moment_decay γ hX hγ hγ2 hM hgap ha 0 1 (by norm_num) hm hms
          let B := ENNReal.ofReal ((2 : ℝ) ^ (N * (γ * A)))
          refine ⟨B ^ m * C, ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg hm.le ENNReal.ofReal_ne_top) hC, ?_⟩
          intro α αinf hα hi R hR hz
          let W ω := ∫⁻ x in {x  | R < ‖x‖},
            ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂M ω
          have hg : Measurable  fun x : ℂ => ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf)  :=
            ENNReal.continuous_rpow_const.measurable.comp
              (ENNReal.measurable_ofReal.comp measurable_norm)
          have hE : MeasurableSet {x : ℂ | R < ‖x‖} :=
            measurableSet_lt measurable_const measurable_norm
          have hpt ω :
               ∫⁻ x in {x  | R < ‖x‖}, coulombWeight γ α z αinf x ∂M ω  ≤ B * W ω := by
            rw [← lintegral_const_mul _ hg]
            apply setLIntegral_mono' hE
            intro x hx
            exact (coulombWeight_le_exterior α γ z αinf _ hR hz hx).trans (mul_le_mul_left (by
                apply ENNReal.ofReal_le_ofReal
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                calc
                  _ ≤ ∑ j : Fin N, γ * A := Finset.sum_le_sum fun j _ => by
                   rw [abs_mul, abs_of_pos hγ]
                   simp_all
                  _ = _ := by simp) _)
          calc
            _ ≤ _ := (lintegral_mono fun ω => ENNReal.rpow_le_rpow (hpt ω) hm.le).trans_eq (by
                  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hm.le]
                  exact lintegral_const_mul'' _ ((gmc_setLIntegral_aemeasurable hX hγ hγ2 hM hg hE).pow_const m))
            _ ≤ B ^ m * (ENNReal.ofReal _ * C) := (mul_le_mul_right (gmc_exterior_moment_le_weighted hX hγ hγ2 hM αinf (by positivity) hm.le) _).trans (by bound)
            _ = _ := by ring)
      refine ⟨ ∑ i, C i  + D, ENNReal.add_lt_top.mpr
        ⟨ENNReal.sum_lt_top.mpr fun i _ => hC i, hD⟩, ?_⟩
      intro α αinf hα hinf hαup hinfup r hsmall hlarge hz
      have hi := hext α αinf hα hinfup _ hlarge hz
      rw [show 1 / (Real.exp r / 2) = 2 * Real.exp _ by
          rw [Real.exp_neg]
          field_simp] at hi
      exact ((show (∫⁻ ω, (∫⁻ x in (retainedRegion z r)ᶜ, coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) ≤ (∑ i, ∫⁻ ω, (∫⁻ x in Metric.ball (z i) (2 * Real.exp (-r)), coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) + ∫⁻ ω, (∫⁻ x in {x  | Real.exp r / 2 < ‖x‖}, coulombWeight γ α z αinf x ∂M ω) ^ m ∂P by
          classical
          let F i ω := ∫⁻ x in Metric.ball (z i) (2 * Real.exp (-r)),
            coulombWeight γ α z αinf x ∂M ω
          let E ω := ∫⁻ x in {x  | Real.exp r / 2 < ‖x‖},
            coulombWeight γ α z αinf x ∂M ω
          have hF i : AEMeasurable (fun ω => F i ω ^ m) P :=
            (gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (measurable_coulombWeight α γ z αinf) Metric.isOpen_ball.measurableSet).pow_const m
          calc
            _ ≤ ∫⁻ ω, (∑ i, F i ω ^ m) + E ω ^ m ∂P := by
              apply lintegral_mono
              intro ω
              apply (ENNReal.rpow_le_rpow
                (show (∫⁻ x in (retainedRegion z r)ᶜ, coulombWeight γ α z αinf x ∂((M ω) : Measure ℂ)) ≤ (∑ i, ∫⁻ x in Metric.ball _ _, coulombWeight γ α z αinf x ∂((M ω) : Measure ℂ)) + ∫⁻ x in {x  | Real.exp r / 2 < ‖x‖}, coulombWeight γ α z αinf x ∂((M ω) : Measure ℂ) by
                  let ν := ((M ω) : Measure ℂ).withDensity (coulombWeight γ α z αinf)
                  have he O hO :
                      ν O = _ :=
                    withDensity_apply _ hO
                  rw [← he _ (retainedRegion_isOpen z r).measurableSet.compl]
                  exact ((measure_mono (show (retainedRegion z r)ᶜ ⊆ (⋃ i, Metric.ball (z i) (2 * Real.exp (-r))) ∪ {x  | Real.exp r / 2 < ‖x‖} by
                      intro x hx
                      by_cases hout : ‖x‖ < Real.exp r
                      · have hi : ∃ i, ‖x - z i‖ ≤ Real.exp (-r) := by
                          by_contra h
                          push Not at h
                          exact hx ⟨hout, h⟩
                        obtain ⟨i, hi⟩ := hi
                        grind [Set.mem_iUnion.mpr, Metric.mem_ball, dist_eq_norm, Real.exp_pos]
                      grind)).trans (measure_union_le _ _)).trans ((add_le_add (measure_iUnion_fintype_le ν _) le_rfl).trans_eq (by
                     rw [he _ (isOpen_lt continuous_const continuous_norm).measurableSet]
                     congr 1
                     apply Finset.sum_congr rfl
                     intro i _
                     exact he _ Metric.isOpen_ball.measurableSet))) hm.le).trans
              apply (ENNReal.rpow_add_le_add_rpow _ _ hm.le hm1).trans
              apply add_le_add _ le_rfl
              simpa using (ennreal_rpow_tsum_le_tsum_rpow (fun i => F i ω) hm hm1)
            _ = _ := by
              rw [lintegral_add_right' _ ((gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (measurable_coulombWeight α γ z αinf) (isOpen_lt continuous_const continuous_norm).measurableSet).pow_const m), lintegral_finsetSum' Finset.univ fun i _ => hF i]).trans (add_le_add (Finset.sum_le_sum fun i _ =>
    hroot i α αinf hα hinf (hαup i) _ (by positivity) hsmall) hi)).trans_eq (by rw [← Finset.mul_sum, mul_add]))
  refine ⟨ENNReal.ofReal ((2 : ℝ) ^ (γ * gap * m)) * C,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, ?_⟩
  filter_upwards [retained_cutoff_geometry_eventually z δ 1 hδ] with n hn
  intro α αinf hα hinf hαup hinfup
  have he := hb α αinf hα hinf hαup hinfup n hn.1 hn.2.1 hn.2.2.1
  grind [scaled_exp_radius_power, ENNReal.ofReal_mul, Real.rpow_nonneg, mul_comm, mul_left_comm]

include hXc ho in
/-- Inward and outward vertices at different radii tilt the same retained mass by the sum of their
exact averaged Green kernels. This applies the general GMC tilt `DOZZ.equatorGFF_GMC_tilt` with
proved premises. -/
theorem mixed_vertex_tilt_retained_mass {r : Fin N → ℝ} (p : ℝ) :
     ∫⁻ ω, ENNReal.ofReal (Real.exp ( ∑ i, α i * Xc ω (z i) (r i)  -
      gaussianVariance P (fun ω' => ∑ i, α i * Xc ω' (z i) (r i)) / 2)) * M ω O ^ p ∂P  =
    ∫⁻ ω,  (M ω).withDensity (fun x => ENNReal.ofReal (Real.exp
      (γ * ∑ i, α i * ∫ v, gffKernel x v ∂circleMeasure (z i) (r i)))) O  ^ p ∂P := by
  obtain ⟨c, hc, hcov⟩ := mixed_circle_covariance_uniform hX hXc α z r
  let H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun _ μ => μ O ^ p
  have hH : Measurable  fun q : _ × _ => H q.1 q.2  :=
    ((Measure.measurable_coe ho).comp measurable_snd).pow_const p
  have ht := equatorGFF_GMC_tilt hX hXc hM (circle_vertices_gaussianL2Limit hX hXc ..) hγ hγ2 hcov hH
  grind

omit hγ hγ2 hX hM

/-- Sum of the complex charges as a continuous linear functional. -/
def chargeSumCLM (N : ℕ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ i : Fin N, ContinuousLinearMap.proj i

/-- The continuous linear charge sum has the expected coordinate formula. -/
theorem chargeSumCLM_apply (α : Fin N → ℂ) :
    chargeSumCLM N α = ∑ i, α i := by
  simp [chargeSumCLM]

/-- The final coordinate is the outward vertex at the origin. -/
def mixedVertexCenters {N : ℕ} (z : Fin N → ℂ) : Fin (N + 1) → ℂ := Fin.snoc z 0

/-- Finite vertices shrink inward while the last circle expands outward. -/
def mixedVertexTimes (N : ℕ) (r : ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (fun _ => r) (-r)

/-- The complex continuation of the negative zero-mode exponent. -/
def complexMomentPower {N : ℕ} (γ : ℝ) (β : Fin N → ℂ) : ℂ :=
  - (((-2 * Q γ / γ : ℝ) : ℂ) + (γ : ℂ)⁻¹ * ∑ i, β i)

/-- Joint Wick normalization uses the full covariance matrix of the actual vertex coordinates. -/
def jointVertexPolynomial
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (z : Fin N → ℂ) (r : Fin N → ℝ) (β : Fin N → ℂ) : ℂ :=
  -(∑ i, ∑ j, β i * β j *
    (gaussianCovariance P (fun ω => Xc ω (z i) (r i))
      (fun ω => Xc ω (z j) (r j)) : ℂ)) / 2

/-- The pin factor cancels the constant equator contribution to the tilted retained mass.
Joint rather than coordinatewise Wick normalization removes the deterministic pair factor;
the finite-position Coulomb prefactor can then be multiplied after taking the limit. -/
def normalizedVertexPolynomial
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ : ℝ) (z : Fin N → ℂ) (r : ℝ)
    (β : Fin (N + 1) → ℂ) : ℂ :=
  jointVertexPolynomial P Xc (mixedVertexCenters z) (mixedVertexTimes N r) β -
    complexMomentPower γ β * (γ : ℂ) *
      ∑ i, β i.castSucc * (equatorCircleMean (z i) r : ℂ)

/-- The normalized cutoff observable retains a charge-independent unweighted mass. -/
def normalizedVertexMoment
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (O : Set ℂ)
    (γ : ℝ) (z : Fin N → ℂ) (r : ℝ) (β : Fin (N + 1) → ℂ) : ℂ :=
  ∫ ω, Complex.exp (normalizedVertexPolynomial P Xc γ z r β +
    ∑ i, β i * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i) : ℂ)) *
    ((M ω O).toReal : ℂ) ^ complexMomentPower γ β ∂P

include hγ hγ2 hX hM hXc in
/-- The exact joint Wick and equator-normalized cutoff family is integrable and holomorphic
throughout the finite-radius bulk moment half-space. -/
theorem normalized_vertex_moment_holomorphic (ho : IsOpen O) (hb : Bornology.IsBounded O) (hn : O.Nonempty) :
    (∀ β , (complexMomentPower γ β).re < 4 / γ ^ 2 →
      Integrable (fun ω => Complex.exp (normalizedVertexPolynomial P Xc γ z r β +
        ∑ i, β i * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i))) *
        (M ω O).toReal ^ complexMomentPower γ β) P) ∧
    DifferentiableOn ℂ (normalizedVertexMoment P Xc M O γ z r)
      {β | (complexMomentPower γ β).re < 4 / γ ^ 2} := by
  let := hX.1
  let A (ω : Ω) := (M ω O).toReal
  have hinv (q : ℝ) (hq : 0 < q) : Integrable (fun ω => A ω ^ (-q)) P := by
    apply open_mass_real_power_integrable    (M := M) (O := O) hX hγ hγ2 hM ho hb hn
    linarith [show (0 : ℝ) < 4 / γ ^ 2 by positivity]
  have hmoment p (_ : 0 ≤ p) hp  :=
    open_mass_real_power_integrable (P := P) (X := X) (γ := γ) (M := M) (O := O) (p := p) hX hγ hγ2 hM ho hb hn hp
  have hd := differentiableOn_gaussian_charge_moment  (U := univ) (A := A) (ENNReal.measurable_toReal.comp_aemeasurable (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM O ho.measurableSet)) (by
      filter_upwards [open_mass_pos_finite_ae (P := P) (X := X) (γ := γ) (M := M) (O := O) hX hγ hγ2 hM ho hb hn] with ω hω
      exact ENNReal.toReal_pos hω.1 hω.2) (-2 * Q γ / γ : ℝ) hinv ((γ : ℂ)⁻¹ • chargeSumCLM (N + 1)) hmoment isOpen_univ (by
      have hparam : IsGaussianProcess (fun i : Fin (N + 1) => fun ω => Xc ω ((mixedVertexCenters z) i) ((mixedVertexTimes N r) i)) P := by
        exact (circleAverage_isGaussianProcess P X Xc hX hXc).1.comp_right fun i => ((mixedVertexCenters z) i, (mixedVertexTimes N r) i)
      apply hasGaussianLaw_pi_of_linearCombinations fun i ω => Xc ω ((mixedVertexCenters z) i) ((mixedVertexTimes N r) i)
      · exact hparam.aemeasurable
      · intro a
        exact (hparam.smul a).hasGaussianLaw_fun_sum (I := Finset.univ)) (by positivity) (normalizedVertexPolynomial P Xc γ z r) (by
      unfold normalizedVertexPolynomial jointVertexPolynomial complexMomentPower
      fun_prop)
  constructor
  · intro β hβ
    simpa only [complexMomentPower, smul_apply, smul_eq_mul, chargeSumCLM_apply] using hd.1 β ⟨mem_univ β, by
        simp_all [complexMomentPower, chargeSumCLM_apply]⟩
  · change DifferentiableOn ℂ (fun β => _) _
    simpa only [normalizedVertexMoment, complexMomentPower, smul_apply, smul_eq_mul, chargeSumCLM_apply, mem_univ, true_and, Complex.neg_re] using hd.2

/-- The Coulomb weight including the infinity charge is the exponential of its logarithmic
potential away from the finite roots. -/
theorem coulomb_weight_exp_log_infinity {αinf : ℝ} (hx : ∀ i, x ≠ z i) :
    coulombWeight γ α z αinf x = ENNReal.ofReal
      (Real.exp ( ∑ i, γ * α i * Real.log (normPlus x / ‖x - z i‖)  +
        γ * αinf * Real.log (normPlus x))) := by
  have hn : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left ..)
  rw [show coulombWeight .. = coulombWeight γ α z 0 x *
      ENNReal.ofReal (normPlus x) ^ (γ * αinf) by
      unfold coulombWeight
      simp, show coulombWeight .. = ENNReal.ofReal (Real.exp (∑ i, γ * α i * Real.log (normPlus x / ‖x - z i‖))) by
      have hn : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left ..)
      have hd i : 0 < ‖x - _‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))
      unfold coulombWeight
      simp
      simp_rw [ENNReal.ofReal_rpow_of_pos (div_pos hn (hd _)),
        Real.rpow_def_of_pos (div_pos hn (hd _))]
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.exp_nonneg _, ← Real.exp_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      ring,
    ENNReal.ofReal_rpow_of_pos hn, Real.rpow_def_of_pos hn,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  ring_nf

include hr

/-- On the retained region, mixed circle averaging produces precisely the finite Coulomb
weight with the final charge at infinity, times the finite equator pin factor. -/
theorem mixed_retained_vertex_density (hx : x ∈ retainedRegion z r) :
    ENNReal.ofReal (Real.exp (γ * ∑ i, β i *
      ∫ v, gffKernel x v ∂circleMeasure (mixedVertexCenters z i)
        (mixedVertexTimes N r i))) =
      ENNReal.ofReal (Real.exp (γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r)) *
        coulombWeight γ (fun i => β i.castSucc) z (β (Fin.last N)) x := by
  have hne i : x ≠ z i := by
    intro he
    have hh := hx.2 i
    simp only [he, sub_self, norm_zero] at hh
    exact (not_lt_of_ge (by positivity)) hh
  rw [coulomb_weight_exp_log_infinity γ _ z hne,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  rw [Fin.sum_univ_castSucc]
  simp only [mixedVertexCenters, mixedVertexTimes, Fin.snoc_castSucc,
    Fin.snoc_last]
  rw [show  ∫ v, gffKernel .. ∂circleMeasure ..  = Real.log _ by
      rw [CirclePotential.integral_gffKernel_circleMeasure]
      unfold CirclePotential.innerPot
      simp only [sub_zero, neg_neg, max_eq_right hx.1.le, Real.log_exp]
      rw [show CirclePotential.regAvg .. = r by
          unfold CirclePotential.regAvg
          rw [←  fun x r => CirclePotential.integral_circleMeasure_eq_circleAverage x r continuous_log_normPlus.measurable ]
          exact outward_equator_mean hr]
      ring]
  simp_rw [retained_vertex_potential _ r (hx.2 _).le, mul_add]
  rw [Finset.sum_add_distrib]
  simp only [mul_add, Finset.mul_sum]
  ring_nf

include ho

/-- The mixed tilted measure on a retained region is exactly the singular Coulomb mass,
including the charge at infinity and its deterministic equator factor. -/
theorem mixed_tilted_retained_measure_eq (μ : Measure ℂ) (hO : O ⊆ retainedRegion z r) :
    μ.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * ∑ i, β i *
      ∫ v, gffKernel x v ∂circleMeasure (mixedVertexCenters z i)
        (mixedVertexTimes N r i)))) O =
      ENNReal.ofReal (Real.exp (γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r)) *
        ∫⁻ x in O, coulombWeight γ (fun i => β i.castSucc) z (β (Fin.last N)) x ∂μ := by
  rw [withDensity_apply _ ho,
    ← lintegral_const_mul _ (measurable_coulombWeight ..)]
  apply setLIntegral_congr_fun ho
  intro x hx
  apply mixed_retained_vertex_density <;> grind

omit ho hr

/-- The complex affine mass power restricts to the literal real zero-mode power. -/
theorem complexMomentPower_ofReal (β : Fin N → ℝ) :
    complexMomentPower γ (fun i =>  β i ) =
      ((2 * Q γ - ∑ i, β i) / γ : ℝ) := by
  unfold complexMomentPower
  push_cast
  ring

/-- On real charges the joint Wick polynomial is minus half the actual joint variance. -/
theorem jointVertexPolynomial_ofReal {r : Fin N → ℝ} (hm : ∀ i, MemLp (fun ω => Xc ω (z i) (r i)) 2 P) (β : Fin N → ℝ) :
    jointVertexPolynomial P Xc z r (fun i => (β i)) =
      (-gaussianVariance P (fun ω => ∑ i, β i * Xc ω (z i) (r i)) / 2 : ℝ) := by
  simp [vertex_variance_expansion hm β, jointVertexPolynomial]

/-- The background charge varies continuously away from zero. -/
theorem continuousAt_Q (hγ : γ ≠ 0) : ContinuousAt Q γ := by
  unfold Q
  fun_prop

/-- All strict admissibility inequalities persist on a joint parameter neighborhood. -/
theorem extendedSeibergN_mem_nhds {q : ℝ × (Fin N → ℝ)} (hq : 0 < q.1) (hq2 : q.1 < 2) (ha : ExtendedSeibergN q.1 q.2) :
    {p  | 0 < p.1 ∧ p.1 < 2 ∧ ExtendedSeibergN p.1 p.2} ∈ 𝓝 q := by
  have hQ := (continuousAt_Q _ hq.ne').comp continuousAt_fst
  have hs := (show ContinuousAt (fun p  => nPointSExp p.1 p.2) q by
      exact ((show ContinuousAt .. by fun_prop).sub (by fun_prop)).div continuousAt_fst hq.ne').neg
  have hb : ContinuousAt (fun p : _ => 4 / p.1 ^ 2) q :=
    continuousAt_const.div (continuousAt_fst.pow 2) (by positivity)
  have hc i : ContinuousAt (fun p  => p.2 i) q := (continuous_apply i).continuousAt.comp continuousAt_snd
  have hi : ∀ i, ContinuousAt
      (fun p  => 2 / p.1 * (Q p.1 - p.2 i)) q :=
    fun i => (continuousAt_const.div continuousAt_fst hq.ne').mul (by fun_prop)
  have hroot : ∀ᶠ p in 𝓝 q, ∀ i, p.2 i < Q p.1 := by
    rw [Filter.eventually_all]
    exact fun i => (hc i).eventually_lt hQ (ha.1 i)
  have hinsert : ∀ᶠ p in 𝓝 q, ∀ i, -nPointSExp p.1 p.2 <
      2 / p.1 * (Q p.1 - p.2 i) := by
    rw [Filter.eventually_all]
    exact fun i => hs.eventually_lt (hi i) (ha.2.2 i)
  filter_upwards [continuousAt_const.eventually_lt continuousAt_fst hq,
    continuousAt_fst.eventually_lt continuousAt_const hq2,
    hroot, hs.eventually_lt hb ha.2.1, hinsert] with p hp hp2 hr hbulk hins
  tauto

include hX

/-- Joint continuity of the normalized unit-volume moments on the literal domain of
`DOZZ.unitVolumeNPoint_jointly_continuous_parameters`. -/
theorem unitVolumeNPoint_jointly_continuous_parameters (hN : 3 ≤ N) (M : ℝ → Ω → Measure ℂ) (hz : ∀ i j, i ≠ j → z i ≠ z j) (K : Set (ℝ × (Fin N → ℝ))) (hK : IsCompact K) (hKdom : ∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ ExtendedSeibergN q.1 q.2) (hM : ∀ q ∈ K, IsGMCOf P X q.1 (M q.1)) :
    ContinuousOn (fun q => unitVolumeNPointCorrelation P (M q.1) q.1 q.2 z) K := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨Mfam, hMf, hMeq⟩ := extendGMCFamily_on_compact hX hM
  obtain ⟨Xc, hXc⟩ := exists_equatorGFF_circle_average_witness hX
  let J :  ℝ × (Fin (3 + n) → ℝ)  → ContinuityCoulombParameter (3 + n) :=
    fun q => (q.1, (z, q.2, 0))
  have hJ : Continuous J := by fun_prop
  have hp q : continuityCoulombPower (J q) = -nPointSExp q.1 q.2 := by
    grind [continuityCoulombPower, nPointSExp]
  have hm' : ContinuousOn (fun q => (∫⁻ ω,
       coulombMass q.1 (M q.1 ω) q.2 z 0  ^ (-nPointSExp q.1 q.2) ∂P).toReal) K := by
    apply ((continuity_coulomb_moment_on_compact hX hXc (hK.image hJ) hMf (by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hγ, hγ2, hα, hbulk, hroot⟩ := hKdom q hq
    refine ⟨hγ, hγ2, by
        intro i j hij
        grind, hα, ?_, ?_, ?_, ?_⟩
    · change 0 < Q q.1
      unfold Q
      positivity
    · grind
    · grind
    · simpa only [hp] using  by
          have he : 2 /  q.1  * (Q  q.1  - 0) = 4 /  q.1  ^ 2 + 1 := by
            unfold Q
            grind
          linarith )).comp hJ.continuousOn (mapsTo_image ..)).congr
    intro q hq
    grind
  exact ((continuousOn_const.div continuous_fst.continuousOn fun q hq => (hKdom q hq).1.ne').mul ((show Continuous  fun α  => nPointCoulombPrefactor α z  by
      classical
      apply continuous_finsetProd
      intro i _
      apply continuous_finsetProd
      intro j _
      by_cases hij : i < j
      · simp only [ite_eq_left hij]
        apply (Real.continuous_const_rpow (norm_ne_zero_iff.mpr
          (sub_ne_zero.mpr (hz i j (ne_of_lt hij))))).comp
        fun_prop
      · simp only [ite_eq_right hij]
        fun_prop).comp continuous_snd).continuousOn).mul hm'

end DOZZ.Proofs
