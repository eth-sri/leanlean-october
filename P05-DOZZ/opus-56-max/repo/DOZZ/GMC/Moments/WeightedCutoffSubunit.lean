module

public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import Mathlib.Data.Finset.Max
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import DOZZ.GMC.Moments.WeightedDyadic
import Mathlib.MeasureTheory.Measure.GiryMonad
public import DOZZ.GMC.Construction.GMCRootedIdentity
import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.GMC.Moments.CutoffBallScale
public import DOZZ.GMC.Annulus.CutoffScale
public import DOZZ.GMC.SharpMoments.PaleyZygmund

public section

open MeasureTheory ProbabilityTheory Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω₁ : Type*} {μ : Measure ℂ} {Ω Ω₂ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
  {γ : ℝ} {P : Measure Ω} [MeasurableSpace Ω₂] {q : ℝ≥0∞} (z : ℂ) {P₁ : Measure Ω₁} (r : ℝ)
  {P₂ : Measure Ω₂} (p : ℝ) {R : ℝ} (hγ : 0 < γ) (n : ℕ)

include hγ in
/-- Every finite-mass `IsGMCOf` version is almost surely atomless at the origin. The first moment
of a shrinking centered ball is its area scale times the fixed reference-ball first moment. -/
theorem gmc_atomless_at_zero_of_isGMCOf {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) :
    ∀ᵐ ω ∂P, M ω {0} = 0 := by
  let B  := gmcMassMoment P M (Metric.ball 0 (1 / 2)) 1
  let A  := ∫⁻ ω, M ω {0} ∂P
  have hBtop : B < ⊤ := lt_of_le_of_lt (gmc_mass_subunit_moment_bound γ hX hM _ (by norm_num) (by norm_num)) (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, gmcReferenceMeasure_univ_ne_top.lt_top⟩)
  have hpoint_le c (hc : 0 < c) :
      A ≤ gmcMassMoment P M (Metric.ball 0 (c / 2)) 1 := by
    apply lintegral_mono
    intro ω
    have hmass : M ω {0} ≤ M ω (Metric.ball 0 (c / 2)) := measure_mono (by simp_all)
    simp_all
  have hscale c (hc : 0 < c) (hc1 : c ≤ 1) :
      gmcMassMoment P M (Metric.ball 0 (c / 2)) 1 = ENNReal.ofReal (c ^ 2) * B := by
    rw [show c / 2 = c * (1 / 2) by ring]
    simpa [B] using  gmc_affine_openBall_moment_scale    γ hc (1 : ℝ) hc1 hX hγ hγ2 hM (by norm_num) (by norm_num) (by norm_num; linarith) 
  have hAleB : A ≤ B := by
    bound
  have hAeq : A = 0 := by
    by_contra hAne
    have ha : 0 < A.toReal := ENNReal.toReal_pos hAne (ne_of_lt (lt_of_le_of_lt hAleB hBtop))
    have hb : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    have hab : A.toReal ≤ B.toReal := ENNReal.toReal_mono (ne_of_lt hBtop) hAleB
    let c : ℝ := A.toReal / (2 * (B.toReal + 1))
    have hc : 0 < c := by
      positivity
    have hsmall := hpoint_le c hc
    rw [hscale c hc (by bound)] at hsmall
    have hprodtop : ENNReal.ofReal (c ^ 2) * B < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBtop
    have hreal : A.toReal ≤ c ^ 2 * B.toReal := by
      have hmono := ENNReal.toReal_mono (ne_of_lt hprodtop) hsmall
      grind [ENNReal.toReal_mul, ENNReal.toReal_ofReal, sq_nonneg]
    have hratio : B.toReal / (B.toReal + 1) ≤ 1 := by
      bound
    have hcb : c * B.toReal ≤ A.toReal / 2 := by
      rw [show c = A.toReal / (2 * (B.toReal + 1)) by rfl]
      exact Eq.trans_le (by field_simp) (mul_le_of_le_one_right (by positivity) hratio)
    have hcSqBase : c ^ 2 ≤ c := by nlinarith
    have hcSq  :=
      mul_le_mul_of_nonneg_right hcSqBase hb
    linarith
  exact (lintegral_eq_zero_iff' (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
                                   (measurableSet_singleton 0))).mp (by assumption)

/-- Every nonnegative power of a finite sum is bounded by the sum of the corresponding
powers times a finite cardinality factor. No probabilistic independence enters this estimate. -/
theorem ennreal_finset_sum_rpow_le_card_rpow_sum (S : Finset ι) (hne : S.Nonempty) (f : ι → ℝ≥0∞) (hp : 0 ≤ p) :
    (∑ i ∈ S, f i) ^ p ≤ S.card ^ p * ∑ i ∈ S,  f i  ^ p := by
  classical
  obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image f hne
  have hsum : _ ≤ S.card * f i₀ := (Finset.sum_le_sum fun i => hmax i).trans_eq (by simp)
  have h := ENNReal.rpow_le_rpow hsum hp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp] at h
  exact h.trans (mul_le_mul' le_rfl (Finset.single_le_sum (f := fun i =>  f i  ^ p) (fun _ _ => zero_le) hi₀))

/-- Independent centered jointly Gaussian families on two factors add to a centered jointly
Gaussian family on the product. -/
theorem isCenteredJointlyGaussian_prod_add [Fintype ι] {Z₁ : Ω₁ → ι → ℝ} {Z₂ : Ω₂ → ι → ℝ} (h₁ : IsCenteredJointlyGaussian P₁ Z₁) (h₂ : IsCenteredJointlyGaussian P₂ Z₂) :
    IsCenteredJointlyGaussian (P₁.prod P₂)  fun q i => Z₁ q.1 i + Z₂ q.2 i  := by
  have := h₁.1
  have := h₂.1
  refine ⟨inferInstance, fun i =>  ((h₁.2.1 i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add
                               ((h₂.2.1 i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd) , fun a => ?_⟩
  · obtain ⟨hm₁, v₁, hv₁⟩ := h₁.2.2 a
    obtain ⟨hm₂, v₂, hv₂⟩ := h₂.2.2 a
    let U (ω : Ω₁) := ∑ i, a i * Z₁ ω i
    let V (ω : Ω₂) := ∑ i, a i * Z₂ ω i
    rw [show (fun q : Ω₁ × Ω₂ => ∑ i, a i * (Z₁ q.1 i + Z₂ q.2 i)) =
        fun q => U q.1 + V q.2 by
        simp [U, V, mul_add, Finset.sum_add_distrib]]
    refine ⟨(hm₁.comp_fst P₂).add (hm₂.comp_snd P₁), ⟨v₁ + v₂, ?_⟩⟩
    have h := gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod₀ hm₁.aemeasurable hm₂.aemeasurable) ((⟨hm₁.aemeasurable, hv₁⟩ : HasLaw U _ P₁).comp
                                                                (measurePreserving_fst  ).hasLaw) ((⟨hm₂.aemeasurable, hv₂⟩ : HasLaw V _ P₂).comp
                                                                   (measurePreserving_snd  ).hasLaw)
    rw [zero_add] at h
    assumption

/-- The mixed second moment of independent sums of square-integrable variables on a product is
the sum of the factor mixed second moments, as soon as the first-factor variables are centered. -/
theorem gaussianCovariance_prod_add [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {U₁ V₁ : Ω₁ → ℝ} {U₂ V₂ : Ω₂ → ℝ} (hU₁ : MemLp U₁ 2 P₁) (hV₁ : MemLp V₁ 2 P₁) (hU₂ : MemLp U₂ 2 P₂) (hV₂ : MemLp V₂ 2 P₂) (hU₁0 : ∫ ω, U₁ ω ∂P₁ = 0) (hV₁0 : ∫ ω, V₁ ω ∂P₁ = 0) :
    gaussianCovariance (P₁.prod P₂) (fun q => U₁ q.1 + U₂ q.2) (fun q => V₁ q.1 + V₂ q.2) =
      gaussianCovariance P₁ U₁ V₁ + gaussianCovariance P₂ U₂ V₂ := by
  unfold gaussianCovariance
  have i11 : Integrable (fun q : Ω₁ × Ω₂ => _ * V₁ q.1) _ :=
    ((hU₁.integrable_mul hV₁).comp_fst P₂)
  have i22 : Integrable (fun q : Ω₁ × Ω₂ => _ * V₂ q.2) _ :=
    ((hU₂.integrable_mul hV₂).comp_snd P₁)
  have i12 : Integrable (fun q : Ω₁ × Ω₂ => _ * V₂ q.2) _ :=
    (hU₁.integrable one_le_two).mul_prod (hV₂.integrable one_le_two)
  have i21 : Integrable (fun q : Ω₁ × Ω₂ => U₂ q.2 * V₁ q.1) (P₁.prod P₂) := by
    refine ((hV₁.integrable one_le_two).mul_prod (hU₂.integrable one_le_two)).congr (Filter.Eventually.of_forall fun q => ?_)
    ring
  rw [show (fun q : Ω₁ × Ω₂ => (U₁ q.1 + U₂ q.2) * (V₁ q.1 + V₂ q.2)) =
      fun q => (U₁ q.1 * V₁ q.1 + U₂ q.2 * V₂ q.2) + (U₁ q.1 * V₂ q.2 + U₂ q.2 * V₁ q.1) by grind,
    integral_add (f := fun q : Ω₁ × Ω₂ => U₁ q.1 * V₁ q.1 + U₂ q.2 * V₂ q.2)
      (g := fun q : Ω₁ × Ω₂ => U₁ q.1 * V₂ q.2 + U₂ q.2 * V₁ q.1) (i11.add i22) (i12.add i21),
    integral_add 
       i11 i22,
    integral_add 
       i12 i21,
    integral_fun_fst fun ω => U₁ ω * V₁ ω,
    integral_fun_snd fun ω => U₂ ω * V₂ ω, integral_prod_mul ..]
  have h21 : (∫ q , U₂ q.2 * V₁ q.1 ∂P₁.prod P₂) = 0 := by
    have h := integral_prod_mul (μ := P₁) (ν := P₂) V₁ U₂
    rw [hV₁0, zero_mul] at h
    rw [← h]
    congr 1
    grind
  simp_all

/-- Localizing a negative-power insertion to a smaller disk leaves only a bounded weight on
the remainder. -/
theorem weightedGmcBallMass_le_inner_add_total {α : ℝ} (ρ : ℝ) (hγα : 0 < γ * α) (hρ : 0 < ρ) :
    weightedGmcBallMass γ μ α z r ≤ weightedGmcBallMass γ μ α z ρ +
      ENNReal.ofReal (ρ ^ (-γ * α)) * μ (Metric.ball z r) := by
  let B  := Metric.ball z r
  let D  := Metric.ball z ρ
  let density (x : ℂ) := ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α)
  let inner  := D.indicator density
  let outer  := B.indicator fun _ => ENNReal.ofReal (ρ ^ (-γ * α))
  have hpoint x : B.indicator density x ≤ inner x + outer x := by
    by_cases hx : x ∈ B
    · by_cases hxρ : x ∈ D
      · simp [inner, hx, hxρ]
      · have hdist : ρ ≤ ‖x - z‖ := by
          simp_all [D, dist_eq_norm]
        have hpow  :=
          Real.rpow_le_rpow_of_nonpos hρ hdist (show -γ * α < 0 by linarith).le
        have hweight : density x ≤ ENNReal.ofReal (ρ ^ (-γ * α)) := by
          change ENNReal.rpow .. ≤ _
          rw [ennreal_ofReal_rpow_of_pos (by linarith)]
          gcongr
        simpa [inner, outer, hx, hxρ] using hweight
    simp_all
  exact (Eq.trans_le (by rw [weightedGmcBallMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet]) (lintegral_mono hpoint)).trans_eq ((lintegral_add_left ((show Measurable density by
 dsimp [density]
 fun_prop).indicator Metric.isOpen_ball.measurableSet) _).trans (by
     have hinnerInt : ∫⁻ x, inner x ∂μ = weightedGmcBallMass γ μ α z ρ := by
       rw [weightedGmcBallMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
     have houterInt : ∫⁻ x, outer x ∂μ =
         ENNReal.ofReal (ρ ^ (-γ * α)) * μ (Metric.ball z r) := by
       rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]
     grind))

/-- The `r`th power of a natural power commutes with taking the natural power of the `r`th
power. -/
theorem weightedDyadicSum_pow_rpow_comm :
    (q ^ n) ^ r = (q ^ r) ^ n := by
  calc
    _ = (q ^ (n : ℝ)) ^ r := by simp
    _ = _ := ((ENNReal.rpow_mul _ _ _).symm.trans (by ring_nf)).trans ((ENNReal.rpow_mul _ _ _).trans (ENNReal.rpow_natCast _ _))

/-- A series of nonnegative terms whose `p`th moments, for `p > 0`, are dominated by a finite
geometric sequence has a finite `p`th moment. -/
theorem weightedDyadicSum_lintegral_tsum_rpow_lt_top {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) P) (hp : 0 < p) {K : ℝ≥0∞} (hK : K ≠ ⊤) (hq : q < 1) (hbound : ∀ n, ∫⁻ ω, f n ω ^ p ∂P ≤ K * q ^ n) :
    ∫⁻ ω, (∑' n, f n ω) ^ p ∂P < ⊤ := by
  rcases le_or_gt p 1 with hp1 | hp1
  · calc
      _ ≤ _ := (lintegral_mono fun ω => ennreal_rpow_tsum_le_tsum_rpow _ hp hp1).trans ((lintegral_tsum fun n =>
                                                                                           ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hf n)).trans_le (ENNReal.tsum_le_tsum hbound))
      _ < ⊤ := Eq.trans_lt (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]) (ENNReal.mul_lt_top hK.lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hq)))
  · have hp0  := zero_lt_one.trans hp1
    have hinv  := one_div_pos.2 hp0
    have hroot n  :=
      (ENNReal.rpow_le_rpow (hbound n) hinv.le).trans_eq ((ENNReal.mul_rpow_of_nonneg _ _ hinv.le).trans (by rw [weightedDyadicSum_pow_rpow_comm]))
    calc
      _ ≤ _ := (DOZZ.Proofs.lintegral_tsum_rpow_le_root_moments_power _ _ hp1.le hf).trans ((ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum hroot) hp0.le).trans_eq (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]))
      _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp0.le (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hinv.le hK).ne.lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt (ENNReal.rpow_lt_one hq hinv)))).ne

/-- Real-variable identity: the dyadic coefficient times the sharp bound at the dyadic radius is a
constant times the `n`th power of `(1/2) ^ (ξ - γ α p)`. -/
theorem weightedDyadicSum_real_term (α ξ C : ℝ) (hR : 0 < R) :
    (R / 2 ^ (n + 1)) ^ (-γ * α * p) * (C * (R / 2 ^ n) ^ ξ) =
       C * (R / 2) ^ (-γ * α * p) * R ^ ξ  * ((1 / 2) ^ (ξ - γ * α * p)) ^ n := by
  have hhalf : (1 / 2) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    simp
  have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have hmerge : ((1 / 2 : ℝ) ^ n) ^ (-γ * α * p) * ((1 / 2 : ℝ) ^ n) ^ ξ =
      ((1 / 2 : ℝ) ^ (ξ - γ * α * p)) ^ n := by
    rw [← Real.rpow_add hpos, Real.rpow_pow_comm (by norm_num)]
    ring_nf
  rw [show R / (2 : ℝ) ^ (n + 1) =  R / 2  * (1 / 2) ^ n by grind, show R / (2 : ℝ) ^ n = R * (1 / 2) ^ n by grind, Real.mul_rpow (by positivity) hpos.le, Real.mul_rpow hR.le hpos.le]
  grind

include hγ

/-- For nonpositive insertion charge, the smoothed weight on a ball is bounded by its outer
scale value. -/
theorem cutoffWeightedGmcBallMass_le_outer_scale {α δ : ℝ} (hα : α ≤ 0) (hδ : 0 < δ) (hδR : δ ≤ R) :
     ∫⁻ x in Metric.ball z R,
      ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) ∂μ  ≤
      ENNReal.ofReal ((2 * R) ^ (-γ * α)) * μ (Metric.ball z R) := by
  let B  := Metric.ball z R
  let f  := B.indicator
    fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α))
  let g  := B.indicator fun _ => ENNReal.ofReal ((2 * R) ^ (-γ * α))
  have hk : 0 ≤ -γ * α := by nlinarith
  have hpoint x : f x ≤ g x := by
    by_cases hx : x ∈ B
    · have hdist : ‖x - z‖ < R := by
        simpa [B, dist_eq_norm] using hx
      have htop : ‖x - z‖ + δ ≤ 2 * R := by linarith
      have hpow  :=
        Real.rpow_le_rpow (by positivity) htop hk
      simpa [f, g, hx] using ENNReal.ofReal_le_ofReal hpow
    simp [f, hx]
  exact Eq.trans_le (by rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]) ((lintegral_mono hpoint).trans_eq (by
rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]))

end DOZZ.Proofs
