module

public import DOZZ.Correlations.Continuity.UnitVolume
public import DOZZ.Complex.Identity
public import DOZZ.Complex.Weierstrass
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.TorusIntegral
public import DOZZ.Complex.Basic
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.Correlations.Tails.WilliamsSourceInputLaw
public import DOZZ.Correlations.Tails.TranslatedPolar
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Correlations.Residue.TailMoments
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import Mathlib.Topology.Order.LeftRightNhds
public import DOZZ.Correlations.Analytic.NormalizedExponential
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.GMC.Construction.CircleAverageJointVersion
public import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Correlations.SumTail.Reduction
import DOZZ.Statements.FourPoint.GammaHalfMoment

public section

open Filter Topology Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} {X : Ω → Distr} {γ : ℝ}
  (hX : IsEquatorGFF P X) (hγ : 0 < γ) {M : Ω → Measure ℂ} (hγ2 : γ < 2) {α : Fin N → ℝ}
  (hM : IsGMCOf P X γ M) {p : ℝ} {z : Fin N → ℂ} (hz : Function.Injective z) {αinf : ℝ}
  (hpbulk : p < 4 / γ ^ 2) (hproot : ∀ i, p < 2 / γ * (Q γ - α i))
  (hpinf : p < 2 / γ * (Q γ - αinf))

/-- Uniform summable increments on an open set produce the canonical holomorphic limit even
when finitely many initial cutoff functions are not holomorphic. -/
theorem holomorphic_limit_of_eventual_geometric {U : Set (Fin N → ℂ)} (hU : IsOpen U) {F : ℕ → (Fin N → ℂ) → ℂ} {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) (hF : ∀ᶠ n  in atTop, DifferentiableOn ℂ (F n) U ∧
      ∀ x ∈ U, ‖F (n + 1) x - F n x‖ ≤ K * Real.exp (-κ * n)) :
    DifferentiableOn ℂ (fun x => limUnder atTop (fun n => F n x)) U ∧
      TendstoUniformlyOn F (fun x => limUnder atTop (fun n => F n x)) atTop U := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hF
  let G n := F (n + n₀)
  let r := Real.exp (-κ)
  have hr  := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)
  have hstep : ∀ x ∈ U, ∀ n : ℕ, dist (G n x) (G (n + 1) x) ≤ K * r ^ n := by
    intro x hx n
    have he : (n + n₀ : ℕ) ≥ (n : ℝ) := by simp
    calc
      _ ≤ K * Real.exp (-κ * n) := (Eq.trans_le (by
grind [dist_comm, dist_eq_norm]) ((hn₀ (n + n₀) (by linarith)).2 x hx)).trans (mul_le_mul_of_nonneg_left
(Real.exp_le_exp.mpr (by nlinarith)) hK)
      _ = K * r ^ n := by
        rw [show -κ * n = n * (-κ) by ring, Real.exp_nat_mul]
  let f x := limUnder atTop fun n => F n x
  have hdist : ∀ x _, ∀ n, dist _ (f x) ≤ K * r ^ n / (1 - r) :=
    fun x hx => dist_le_of_le_geometric_of_tendsto _ _ hr (hstep x hx) ((fun x hx => (tendsto_add_atTop_iff_nat n₀).mpr ((fun x hx => tendsto_nhds_limUnder ((show ∀ x ∈ U, ∃ L, Tendsto (fun n => F n x) atTop (𝓝 L) by
                                                                                                                            intro x hx
                                                                                                                            obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
                                                                                                                              (cauchySeq_of_le_geometric _ _ hr (hstep x hx))
                                                                                                                            exact ⟨L, (tendsto_add_atTop_iff_nat n₀).mp hL⟩) x hx)) x hx)) x hx)
  have hUG : TendstoUniformlyOn G f atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(show Tendsto (fun n  => K * r ^ n / (1 - r)) atTop _ by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul K).div_const _).eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_comm]
    grind
  exact ⟨(show DifferentiableOn ℂ f U ∧ TendstoLocallyUniformlyOn (fun n => fderiv ℂ (G n)) (fderiv ℂ f) atTop U by
      have hlocal : ∀ a ∈ U, ∃ R : Fin N → ℝ, (∀ i, 0 < R i) ∧
          DifferentiableOn ℂ f (complexPolydisc a fun i => R i / 2) ∧
          TendstoUniformlyOn (fun n => fderiv ℂ (G n)) (fderiv ℂ f) atTop
            (complexPolydisc a fun i => R i / 2) := by
        intro a ha
        obtain ⟨R, hR, hclosed, _⟩ := exists_closed_polydisc_subset_open a U hU ha
        exact ⟨R, hR, by
            have hF := (fun n => (hn₀ (n + n₀) (by linarith)).left)
            have hf := ((hUG.tendstoLocallyUniformlyOn.continuousOn (Eventually.of_forall fun n => ((fun n => (hn₀ (n + n₀) (by linarith)).left) n).continuousOn).frequently).mono hclosed)
            have hlim := ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closed_pi a R)).mp (hUG.tendstoLocallyUniformlyOn.mono hclosed))
            have hd  :=
              hasFDerivAt_of_polydiscCauchy_eq f a R hR hf (by
                intro z hz
                have hcontour := (show TendstoUniformlyOn (fun n => polydiscCauchy (G n) a R) (polydiscCauchy f a R) atTop (complexPolydisc a fun i => R i / 2) by
                    apply tendstoUniformlyOn_of_norm_bound   (C := ((2 * Real.pi) ^ N * ∏ i, |R i|) * (∏ i, (R i / 2)⁻¹)) (mul_nonneg (by positivity)
                                                                      (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (half_pos (hR i)).le)) hlim
                    intro n δ hδ hb z hz
                    rw [← show polydiscCauchy (fun w => (G n) w - f w) a R z = polydiscCauchy (G n) a R z - polydiscCauchy f a R z by
                        have hz := (half_complexPolydisc_subset a R hR hz)
                        unfold polydiscCauchy
                        rw [show (fun w => ((G n) w - f w) * productCauchyKernel z w) =
                            (fun w => (G n) w * productCauchyKernel z w) - (fun w => f w * productCauchyKernel z w) by
                            ext w
                            exact sub_mul _ _ _]
                        exact torusIntegral_sub (torusIntegrable_productCauchyKernel (f := G n) (z := z) a R hR ((fun n => (hF n).continuousOn.mono hclosed) n) hz)
                          (torusIntegrable_productCauchyKernel (f := f) (z := z) a R hR hf hz)]
                    have h : ‖polydiscCauchy ((fun w => G n w - f w) : (Fin N → ℂ) → ℂ) a R z‖ ≤ ((2 * Real.pi) ^ N * ∏ i, |R i|) * (δ * ∏ i, (R i / 2)⁻¹) := by
                        apply norm_torusIntegral_le_of_norm_le_const
                        intro θ
                        rw [norm_mul]
                        exact mul_le_mul ((fun θ => hb (torusMap a R θ) (torusMap_mem_closed_pi a R θ fun i => LT.lt.le (hR i))) θ)
                          (by
                            rw [productCauchyKernel, norm_prod]
                            grind [Finset.prod_le_prod₀, inverse_coordinate_bound_on_torus])
                          (norm_nonneg _) hδ
                    linarith).tendsto_at hz
                rw [show (fun n => polydiscCauchy (G n) a R z) =
                    (fun n => (2 * Real.pi * Complex.I) ^ N * G n z) by
                    funext n
                    exact torusIntegral_productCauchyKernel    a R hU (hF n) hR hclosed (half_complexPolydisc_subset a R hR hz)] at hcontour
                exact tendsto_nhds_unique hcontour ((hlim.tendsto_at
                                       (complexPolydisc_subset_closed_pi a R (half_complexPolydisc_subset a R hR hz))).const_mul
                                         ((2 * Real.pi * Complex.I) ^ N)))
            exact ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, (((uniformContinuous_const_smul (((2 * Real.pi * Complex.I) ^ N)⁻¹)).comp_tendstoUniformlyOn (by
                apply tendstoUniformlyOn_of_norm_bound   (C := (MeasureTheory.MeasureSpace.volume (angleCube N)).toReal * ((∏ i, |R i|) *
                                                             productCauchyDerivBound fun i => (R i / 2)⁻¹)) (mul_nonneg ENNReal.toReal_nonneg
                                                     (mul_nonneg (by positivity)
                                                       (Finset.sum_nonneg fun i _ =>
                                                    mul_nonneg (Finset.prod_nonneg fun j _ => (fun i => inv_nonneg.mpr (half_pos (hR i)).le) j) (sq_nonneg _)))) hlim
                intro n δ hδ hb z hz
                rw [← show polydiscCauchyDeriv (fun w => (G n) w - f w) a R z = polydiscCauchyDeriv (G n) a R z - polydiscCauchyDeriv f a R z by
                    have hz := (half_complexPolydisc_subset a R hR hz)
                    unfold polydiscCauchyDeriv
                    rw [show (fun θ => torusJacobian R θ • (((G n) (torusMap a R θ) - f (torusMap a R θ)) •
                        productCauchyKernelDeriv z (torusMap a R θ))) =
                        (fun θ => torusJacobian R θ • ((G n) (torusMap a R θ) • productCauchyKernelDeriv z (torusMap a R θ))) -
                        (fun θ => torusJacobian R θ • (f (torusMap a R θ) • productCauchyKernelDeriv z (torusMap a R θ))) by
                        funext θ
                        ext x
                        change torusJacobian R θ * (((G n) (torusMap a R θ) - f (torusMap a R θ)) *
                          productCauchyKernelDeriv z (torusMap a R θ) x) =
                          torusJacobian R θ * ((G n) (torusMap a R θ) * productCauchyKernelDeriv z (torusMap a R θ) x) -
                          torusJacobian R θ * (f (torusMap a R θ) * productCauchyKernelDeriv z (torusMap a R θ) x)
                        ring]
                    exact MeasureTheory.integral_sub
                      ((continuous_polydiscCauchyDeriv_integrand (f := G n) (z := z) a R hz hR ((fun n => (hF n).continuousOn.mono hclosed) n)).continuousOn.integrableOn_compact
                        isCompact_Icc)
                      ((continuous_polydiscCauchyDeriv_integrand (f := f) (z := z) a R hz hR hf).continuousOn.integrableOn_compact
                        isCompact_Icc)]
                have h : ‖polydiscCauchyDeriv ((fun w => G n w - f w) : (Fin N → ℂ) → ℂ) a R z‖ ≤ (MeasureTheory.MeasureSpace.volume (angleCube N)).toReal * ((∏ i, |R i|) * (δ * productCauchyDerivBound fun i => (R i / 2)⁻¹)) := by
                    rw [mul_comm (MeasureTheory.MeasureSpace.volume (angleCube N)).toReal, ← show (MeasureTheory.MeasureSpace.volume.restrict (angleCube N)).real Set.univ = (MeasureTheory.MeasureSpace.volume (angleCube N)).toReal by simp [MeasureTheory.Measure.real]]
                    apply MeasureTheory.norm_integral_le_of_norm_le_const
                    exact Eventually.of_forall fun θ => by
                      rw [norm_smul, norm_smul, norm_torusJacobian]
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      exact mul_le_mul ((fun θ => hb (torusMap a R θ) (torusMap_mem_closed_pi a R θ fun i => LT.lt.le (hR i))) θ)
                        (norm_productCauchyKernelDeriv_le (z := z) (w := torusMap a R θ) (b := fun i => (R i / 2)⁻¹) (fun i => inv_nonneg.mpr (half_pos (hR i)).le) (inverse_coordinate_bound_on_torus a R hR z hz θ))
                        (norm_nonneg _) hδ
                linarith)).congr_right fun z hz => (hd z hz).fderiv.symm).congr
                                                                               (Eventually.of_forall fun n z hz => ((show ∀ n z, z ∈ complexPolydisc a (fun i => R i / 2) →
                                                                                 HasFDerivAt (G n) (((2 * Real.pi * Complex.I) ^ N)⁻¹ • polydiscCauchyDeriv (G n) a R z) z by
                                                                                 intro n
                                                                                 apply hasFDerivAt_of_polydiscCauchy_eq (G n) a R hR ((hF n).continuousOn.mono hclosed)
                                                                                 intro z hz
                                                                                 exact torusIntegral_productCauchyKernel    a R hU (hF n) hR hclosed (half_complexPolydisc_subset a R hR hz)) n z hz).fderiv.symm)⟩⟩
      constructor
      · intro a ha
        obtain ⟨R, hR, hd, _⟩ := hlocal a ha
        exact (hd.differentiableAt ((isOpen_complexPolydisc a).mem_nhds
          (mem_complexPolydisc_center a fun i => half_pos (hR i)))).differentiableWithinAt
      · rw [Metric.tendstoLocallyUniformlyOn_iff]
        intro ε hε a ha
        obtain ⟨R, hR, _, hder⟩ := hlocal a ha
        exact ⟨complexPolydisc a fun i => R i / 2,
          mem_nhdsWithin_of_mem_nhds ((isOpen_complexPolydisc a).mem_nhds
            (mem_complexPolydisc_center a fun i => half_pos (hR i))), Metric.tendstoUniformlyOn_iff.mp hder ε hε⟩).1, by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUG ε hε)
      filter_upwards [eventually_ge_atTop (k + n₀)] with n hn x hx
      have hnk  := (Nat.le_sub_iff_add_le (by linarith)).mpr hn
      grind⟩

/-- Increasing retained masses converge in every fixed real moment for which the appropriate
endpoint envelope is finite: the full mass for positive powers and the first retained mass for
negative powers. -/
theorem retained_mass_moment_limit {f : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) P) (horder : ∀ᵐ ω ∂P, ∀ n, f 0 ω ≤ f n ω ∧ f n ω ≤ g ω) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) (hpos : 0 ≤ p → (∫⁻ ω, g ω ^ p ∂P) < ⊤) (hneg : p < 0 → (∫⁻ ω, f 0 ω ^ p ∂P) < ⊤) :
    Tendsto (fun n => ∫⁻ ω, f n ω ^ p ∂P) atTop (𝓝 (∫⁻ ω, g ω ^ p ∂P)) := by
  let bound (ω : Ω) := if 0 ≤ p then g ω ^ p else f 0 ω ^ p
  apply tendsto_lintegral_of_dominated_convergence' 
     bound
  · fun_prop
  · intro n
    filter_upwards [horder] with ω hω
    dsimp [bound]
    split_ifs with hp
    · apply ENNReal.rpow_le_rpow <;> grind
    · apply ennreal_rpow_antitone_of_nonpos <;> grind
  · grind
  · filter_upwards [hlim] with ω hω
    exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hω

include hX hγ hγ2 hM hz hpbulk hproot hpinf

/-- Every strictly admissible fixed moment of the retained Coulomb cutoff converges to the
literal full Coulomb moment. Positive and negative powers use their respective proved envelopes. -/
theorem retained_coulomb_moment_tendsto :
    Tendsto (fun n : ℕ => ∫⁻ ω,
      (∫⁻ x in retainedRegion z n, coulombWeight γ α z αinf x ∂M ω) ^ p ∂P)
      atTop (𝓝 (∫⁻ ω, coulombMass γ (M ω) α z αinf ^ p ∂P)) := by
  let  := hX.1
  obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
  obtain ⟨n0, hn0⟩ := ((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ( 1 + 2 * ∑ j, ‖z j‖  + 2)).exists
  let f n ω := ∫⁻ x in retainedRegion z (n + n0 : ℕ),
    coulombWeight γ α z αinf x ∂M ω
  let g ω := coulombMass γ (M ω) α z αinf
  have hf n  :=
    gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (measurable_coulombWeight α γ z αinf) (retainedRegion_isOpen z (n + n0 : ℕ)).measurableSet
  have hpos (hp : 0 ≤ p) :  ∫⁻ ω, g ω ^ p ∂P  < ⊤ := by
    rcases eq_or_lt_of_le hp with hp0 | hp0
    · bound
    · apply coulombMass_moment_lt_top_of_pos <;> assumption
  have hneg (hp : p < 0) :  ∫⁻ ω, f 0 ω ^ p ∂P  < ⊤ := by
    simpa only [f, zero_add] using
      retained_coulomb_mass_nonpos_moment_finite γ α αinf hR hzR (exterior_ball_subset_retainedRegion hR hzR (Nat.cast_nonneg _) hn0) hX hγ hγ2 hM hp.le
  exact (tendsto_add_atTop_iff_nat n0).mp (retained_mass_moment_limit hf (by
                                    filter_upwards [] with ω n
                                    constructor
                                    · apply lintegral_mono_set
                                      apply retainedRegion_mono <;> grind
                                    · exact setLIntegral_le_lintegral _ _) (by
                                    filter_upwards [ ae_all_iff.mpr
                                       fun i => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z i) ] with ω hω
                                    exact (retained_weighted_mass_tendsto z hω).comp (tendsto_add_atTop_nat n0)) hpos hneg)

/-- The literal full Coulomb moment is finite throughout the strict moment range, for either
sign of the exponent. -/
theorem coulomb_moment_finite :
     ∫⁻ ω, coulombMass γ (M ω) α z αinf ^ p ∂P  < ⊤ := by
  by_cases hp : 0 < p
  · apply coulombMass_moment_lt_top_of_pos <;> assumption
  · obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
    simpa only [Measure.restrict_univ, ← coulombMass_eq_lintegral_coulombWeight] using  retained_coulomb_mass_nonpos_moment_finite γ α αinf hR hzR (Set.subset_univ _) hX hγ hγ2 hM (le_of_not_gt hp)

omit hpbulk hproot hpinf

omit hX hγ2 hM hz in
/-- Around each strictly admissible real charge vector one can choose a common upper charge,
a small positive annular moment, and a higher positive endpoint moment with strict slack.
The lower endpoint leaves room for the derivative power. -/
theorem real_charge_moment_budget {I : Type*} [Fintype I] {α : I → ℝ} (ha : ∀ i, α i < Q γ) (hp : p < 4 / γ ^ 2) (hpi : ∀ i, p < 2 / γ * (Q γ - α i)) :
    ∃ A a gap m g lo hi q b ,
      (∀ i, |α i| < A) ∧ (∀ i, α i < a) ∧ 0 < gap ∧ a + gap < Q γ ∧
      0 < m ∧ m ≤ 1 ∧ m < min (4 / γ ^ 2) (2 / γ * (Q γ - (a + gap))) ∧
      0 < g ∧ lo ≤ 0 ∧ lo < p - 1 ∧ 0 ≤ hi ∧ p < hi ∧ 1 < q ∧ |p| < b ∧
      hi * q + g ≤ 4 / γ ^ 2 ∧ hi * q + g ≤ 2 / γ * (Q γ - a) := by
  classical
  have hi0 i : 0 < 2 / γ * (_ - _) :=
    mul_pos (by positivity) (sub_pos.mpr (ha i))
  have eb : ∀ᶠ t in 𝓝[>] (max p 0), t ∈ Ioo _ _ :=
    Ioo_mem_nhdsGT (max_lt hp (by positivity))
  have ei  :=
    eventually_all.mpr fun i => Ioo_mem_nhdsGT (max_lt (hpi i) (hi0 i))
  obtain ⟨t, ht, hti⟩ := (eb.and ei).exists
  have ht0  := (le_max_right p 0).trans_lt ht.1
  let u := Q γ - γ * t / 2
  have hau i : α i < u := by
    have hi := mul_lt_mul_of_pos_right (hti i).2 hγ
    have he : (2 / γ * (Q γ - α i)) * γ = 2 * (Q γ - α i) := by field_simp
    grind
  have ea : ∀ᶠ a in 𝓝[<] u, ∀ i, α i < a :=
    eventually_all.mpr (fun i => by
      filter_upwards [Ioo_mem_nhdsLT (hau i)] with a ha
      grind)
  obtain ⟨a, hαa, ha0⟩ := (ea.and (Ioo_mem_nhdsLT (by linarith : u - 1 < u))).exists
  have hau'  := ha0.2
  have haQ : a < Q γ := by dsimp only [u] at hau'; nlinarith
  let gap := (Q γ - a) / 2
  have hgap : 0 < gap := by positivity
  have hgapQ : a + gap < Q γ := by grind
  let T := min (4 / γ ^ 2) (2 / γ * (Q γ - (a + gap)))
  have hT : 0 < T := lt_min (by positivity) (by positivity)
  let hi := (max p 0 + t) / 2
  have hhi : 0 < hi := by positivity
  have hhit : hi < t := by grind
  let q := 1 + (t - hi) / (2 * hi)
  have hq : 1 < q := by dsimp only [q]; simp_all
  have hhiq : hi * q = (hi + t) / 2 := by grind
  let g := (t - hi * q) / 2
  have hgt : hi * q + g < t := by grind
  let A := 1 + ∑ i, |α i|
  have hA i : |α i| < A := by
    have he := Finset.single_le_sum 
      (fun j _ => abs_nonneg (α j)) (Finset.mem_univ i)
    linarith
  exact ⟨A, a, gap, min 1 T / 2, g, min (-1) (p - 2), hi, q, |p| + 1, hA, hαa, hgap, hgapQ, by positivity, by grind,
    by grind, by grind, by simp, by simp, hhi.le, by grind, hq, by linarith, hgt.le.trans ht.2.le, hgt.le.trans (show t < 2 / γ * (Q γ - a) by
      apply (mul_lt_mul_iff_of_pos_right hγ).mp
      have he : (2 / γ * (Q γ - a)) * γ = 2 * (Q γ - a) := by field_simp
      grind).le⟩

/-- Every strictly admissible real mixed-frame charge vector has a complex neighborhood on
which the actual normalized cutoff family is eventually holomorphic and has uniform summable
increments. All moment and geometric margins are constructed from the literal inequalities. -/
theorem real_center_cutoff_estimates {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc) {α : Fin (N + 1) → ℝ} (ha : ∀ i, α i < Q γ) (hp : (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2) (hpi : ∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)) :
    ∃ S , (∀ i, 0 < S i) ∧ ∃ K κ , 0 ≤ K ∧ 0 < κ ∧
      ∀ᶠ n : ℕ in atTop,
        DifferentiableOn ℂ
          (normalizedVertexMoment P Xc M (retainedRegion z n) γ z n)
          (complexPolydisc (fun i => (α i)) S) ∧
        ∀ β ∈ complexPolydisc (fun i => (α i)) S,
          ‖normalizedVertexMoment P Xc M (retainedRegion z (n + 1 : ℕ))
              γ z (n + 1 : ℕ) β -
            normalizedVertexMoment P Xc M (retainedRegion z n)
              γ z n β‖ ≤ K * Real.exp (-κ * n) := by
  classical
  obtain ⟨A, a, gap, m, g, lo, hi, q, b, hA, haa, hgap, hgapQ, hm, hm1, hms,
    hg, hlo, hlop, hhi, hphi, hq, hb, hbulk, hroot⟩ :=
      real_charge_moment_budget hγ ha hp hpi
  obtain ⟨δ, hδ, hδ8, hsep⟩ := (show ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖ by
      have esep : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖ := by
        apply eventually_all.mpr
        intro j
        apply eventually_all.mpr
        intro k
        by_cases h : j = k
        · apply Filter.Eventually.of_forall <;> grind
        · filter_upwards [Ioo_mem_nhdsGT (half_pos (norm_pos_iff.mpr
                         (sub_ne_zero.mpr fun he => h (hz he))))] with δ hδ
          intro _
          linarith [hδ.2]
      have eδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo 0 (1 / 8) :=
        Ioo_mem_nhdsGT (by norm_num)
      obtain ⟨δ, hδ, hs⟩ := (eδ.and esep).exists
      exact ⟨δ, hδ.1, hδ.2.le, hs⟩)
  let R := 1 + 2 * (∑ i, ‖z i‖)
  obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
  obtain ⟨radius, hradius, hbox⟩ := (show ∃ R : Fin _ → ℝ, (∀ i, 0 < R i) ∧ ∀ β ∈ complexPolydisc (fun i => (α i : ℂ)) R, (∀ i, |(β i).re| ≤ A) ∧ (∀ i, (β i).re ≤ a) ∧ lo ≤ (complexMomentPower γ β).re - 1 ∧ (complexMomentPower γ β).re ≤ hi ∧ ‖complexMomentPower γ β‖ ≤ b by
      have hre (i : Fin (N + 1)) : Continuous  fun β : _ → ℂ => (β i).re  :=
        Complex.continuous_re.comp (continuous_apply i)
      have hp : Continuous (complexMomentPower (N := (N + 1)) γ) := by
          unfold complexMomentPower
          fun_prop
      obtain ⟨R, hR, _, hsub⟩ := exists_closed_polydisc_subset_open _ {β |
                                            (∀ i, |(β i).re| < A) ∧ (∀ i, (β i).re < a) ∧
                                              lo < (complexMomentPower γ β).re - 1 ∧
                                              (complexMomentPower ..).re < hi ∧ ‖complexMomentPower ..‖ < b} (by
          rw [isOpen_iff_mem_nhds]
          intro β hβ
          exact (eventually_all.mpr fun i => (hre i).abs.continuousAt.eventually_lt_const (hβ.1 i)).and ((eventually_all.mpr fun i => (hre i).continuousAt.eventually_lt_const (hβ.2.1 i)).and ((continuousAt_const.eventually_lt
                                   (show ContinuousAt _ β from
                                     by fun_prop) hβ.2.2.1).and (((Complex.continuous_re.comp hp).continuousAt.eventually_lt_const hβ.2.2.2.1).and (hp.norm.continuousAt.eventually_lt_const hβ.2.2.2.2))))) (by
          change _ ∧ (∀ i, (α i : ℂ).re < a) ∧ _
          simp only [Complex.ofReal_re, complexMomentPower_ofReal, Complex.norm_real,
            Real.norm_eq_abs]
          grind)
      refine ⟨R, hR, fun β hβ => ?_⟩
      grind)
  obtain ⟨K, κ, d, hK, hκ, hd, hdec⟩ := normalized_cutoff_exponential_polydisc hγ hX hγ2 hz hM A hc hδ hδ8 hR (by positivity) hsep le_rfl hzR hg hlo hhi hm hq hgap hgapQ hm1 hms hbulk hroot hradius hbox
  obtain ⟨S, hS, hsub, hthin⟩ := (show ∃ S , (∀ i, 0 < S i) ∧ complexPolydisc (fun i => (α i)) S ⊆ complexPolydisc (fun i => (α i)) radius ∧ ∀ β ∈ complexPolydisc (fun i => (α i)) S, (∑ i, (β i).im ^ 2) ≤ d by
      obtain ⟨S, hS, _, hsub⟩ := exists_closed_polydisc_subset_open _ (complexPolydisc (fun i => (α i)) radius ∩ {β |  ∑ i, (β i).im ^ 2  < d}) ((isOpen_complexPolydisc  _).inter
                                                   (isOpen_lt (by fun_prop) continuous_const)) ⟨mem_complexPolydisc_center _ hradius, by simpa using hd⟩
      grind)
  refine ⟨S, hS, K, κ, hK, hκ, ?_⟩
  filter_upwards [hdec, retained_cutoff_geometry_eventually z δ R hδ] with n hn hgeo
  constructor
  · apply (normalized_vertex_moment_holomorphic γ hγ hγ2 hX hM n z hc (retainedRegion_isOpen z _) (retainedRegion_isBounded z _) ((Metric.nonempty_ball.mpr (by positivity)).mono (exterior_ball_subset_retainedRegion hR hzR (Nat.cast_nonneg _) hgeo.2.2.2))).2.mono
    intro β hβ
    change _ < _
    have he := (hbox β (hsub hβ)).2.2.2.1
    nlinarith
  grind

omit hz

omit hX hγ hγ2 hM in
/-- The canonical extended three-point domain supplies the mixed-frame charge inequalities. -/
theorem structure_extended_moment_domain {α : Fin 3 → ℝ} (hα : ExtendedSeiberg3 γ (α 0) (α 1) (α 2)) :
    (∀ i, α i < Q γ) ∧ (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2 ∧
      ∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i) := by
  obtain ⟨h0, h1, h2, hp⟩ := hα
  have he : (2 * Q γ - ∑ i, α i) / γ = -sExp γ (α 0) (α 1) (α 2) := by
    grind [sExp, Fin.sum_univ_three]
  have hp' := lt_min_iff.mp hp
  refine ⟨?_, by linarith, ?_⟩
  · intro i
    fin_cases i
    · assumption
    · assumption
    assumption
  · intro i
    rw [he]
    fin_cases i
    · grind
    · grind
    grind

/-- Proof of the canonical-frame statement
`DOZZ.unitVolumeStructureConstant_holomorphic_near_extended_domain`. -/
theorem unitVolumeStructureConstant_holomorphic_near_extended_domain :
    ∃ V , IsOpen V ∧
      (∀ α , ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V) ∧
      ∃ f , DifferentiableOn ℂ f V ∧
        ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
          f (complexifyNCharges α) =
            (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ) := by
  obtain ⟨Xc, hc⟩ := exists_equatorGFF_circle_average_witness hX
  obtain ⟨V, hV, hmem, f, hf, hreal⟩ := (show ∃ V : Set _, IsOpen V ∧ (∀ α : Fin _ → ℝ, (∀ i, α i < Q γ) → (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2 → (∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)) → (fun i => (α i : ℂ)) ∈ V) ∧ ∃ f : (Fin ((Nat.succ 1) + 1) → ℂ) → ℂ, DifferentiableOn ℂ f V ∧ ∀ α : Fin ((Nat.succ 1) + 1) → ℝ, (∀ i, α i < Q γ) → (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2 → (∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)) → f (fun i => (α i : ℂ)) = ((∫⁻ ω, coulombMass γ (M ω) (fun i => α i.castSucc) _ (α (Fin.last (Nat.succ 1))) ^ ((2 * Q γ - ∑ i, α i) / γ) ∂P).toReal : ℂ) by
      have hz : Function.Injective (![0, 1] : Fin 2 → ℂ) := (by simp)
      classical
      let F (n : ℕ) := normalizedVertexMoment P Xc M
        (retainedRegion (![0, 1] : Fin 2 → ℂ) (n : ℝ)) γ (![0, 1] : Fin 2 → ℂ) (n : ℝ)
      let f β := limUnder atTop  fun n => F n β 
      let D : Set (Fin ((Nat.succ 1) + 1) → ℝ) := {α | (∀ i, α i < Q γ) ∧
        (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2 ∧
          ∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)}
      have hlocal (α : D) : ∃ S : Fin _ → ℝ, (∀ i, 0 < S i) ∧
          DifferentiableOn ℂ f (complexPolydisc (fun i => (α.val i : ℂ)) S) ∧
            TendstoUniformlyOn F f atTop (complexPolydisc (fun i => (α.val i : ℂ)) S) := by
        obtain ⟨S, hS, K, κ, hK, hκ, hest⟩ := real_center_cutoff_estimates hX hγ hγ2 hM hz hc α.property.1 α.property.2.1 α.property.2.2
        have he := holomorphic_limit_of_eventual_geometric (isOpen_complexPolydisc _) hK hκ hest
        grind
      choose S hS hd hlim using hlocal
      let V := ⋃ α : D, complexPolydisc (fun i => (α.val i : ℂ)) (S α)
      have hmem (α : Fin _ → ℝ) (ha : ∀ i, α i < Q γ)
          (hp : (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2)
          (hpi : ∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)) :
          (fun i => (α i : ℂ)) ∈ V :=
        mem_iUnion.mpr ⟨⟨α, ha, hp, hpi⟩, mem_complexPolydisc_center _ (hS _)⟩
      refine ⟨V, isOpen_iUnion fun α => isOpen_complexPolydisc _, hmem, f, ?_, ?_⟩
      · intro β hβ
        obtain ⟨α, hα⟩ := mem_iUnion.mp hβ
        exact ((hd α).differentiableAt ((isOpen_complexPolydisc _).mem_nhds hα)).differentiableWithinAt
      · intro α ha hp hpi
        let αD : D := ⟨α, ha, hp, hpi⟩
        exact tendsto_nhds_unique ((hlim αD).tendsto_at (mem_complexPolydisc_center _ (hS αD))) (by
            let p := (2 * Q γ - ∑ i, α i) / γ
            apply ((Complex.continuous_ofReal.tendsto _).comp
          ((ENNReal.continuousAt_toReal (coulomb_moment_finite hX hγ hγ2 hM hz hp (fun i => hpi i.castSucc) (hpi _)).ne).tendsto.comp (retained_coulomb_moment_tendsto hX hγ hγ2 hM hz hp (fun i => hpi i.castSucc) (hpi _)))).congr'
            obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds (![0, 1] : Fin 2 → ℂ)
            filter_upwards [retained_cutoff_geometry_eventually (![0, 1] : Fin 2 → ℂ) 1
              (1 + 2 * ∑ j, ‖(![0, 1] : Fin 2 → ℂ) j‖) (by norm_num)] with n hn
            exact (normalized_vertex_moment_ofReal M hX hγ hγ2 hM hc α (Nat.cast_nonneg _) (retainedRegion_isOpen (![0, 1] : Fin 2 → ℂ) _) (retainedRegion_isBounded (![0, 1] : Fin 2 → ℂ) _) ((Metric.nonempty_ball.mpr (by positivity)).mono (exterior_ball_subset_retainedRegion hR hzR (Nat.cast_nonneg _) hn.2.2.2)) Set.Subset.rfl).symm))
  refine ⟨V, hV, ?_,  fun β => (2 / γ : ℂ) * f β , ?_, ?_⟩
  · intro α hα
    obtain ⟨ha, hp, hpi⟩ := structure_extended_moment_domain hα
    exact hmem α ha hp hpi
  · fun_prop
  · intro α hα
    obtain ⟨ha, hp, hpi⟩ := structure_extended_moment_domain hα
    have hcharges : (fun i  => α i.castSucc) = ![α 0, α 1] := by
      ext i
      fin_cases i <;> rfl
    have hsum :  ∑ i : Fin 3, α i  =  ∑ i : Fin 2,  ![α 0, α 1]  i  + α 2 := by
      simp [Fin.sum_univ_three]
    have hm := rho_moment_eq_coulomb_moment γ hX hγ hγ2 hM (α 0) (α 1) (α 2)
    change _ * f (fun i => (α i : ℂ)) = _
    rw [hreal α ha hp hpi]
    unfold unitVolumeStructureConstant
    simp_all

end DOZZ.Proofs
