module

public import DOZZ.Correlations.Tails.OffCenterWickCopy
public import DOZZ.GMC.Moments.InversionKernelLaw
import DOZZ.Correlations.Tails.GaussianPinCopy
public import DOZZ.Correlations.Tails.OffCenterCircleLaw
public import DOZZ.Correlations.Tails.RandomScalarLimit
public import DOZZ.Correlations.Symmetry.CorrelatedScalarLimit
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Correlations.Tails.UnpinnedCutoffIdentity
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Correlations.Tails.ExponentialParameterTest
public import DOZZ.Correlations.Tails.ParameterMassMeasurability
public import DOZZ.Correlations.Tails.TranslatedField
public import DOZZ.Correlations.Symmetry.SymmetricExtended
import DOZZ.Correlations.Tails.ActualPinTestLimit
public import DOZZ.Correlations.Tails.ProbabilityPullback
import DOZZ.ShiftEquations.Mobius.RepinGMC
public import DOZZ.Correlations.Tails.GMCRandomExponentialTest
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Correlations.Tails.TransferredCompactTest
public import DOZZ.Correlations.Tails.UnpinnedDensity
public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GFFStructure.OffCenterDecomposition
public import DOZZ.GMC.Assembly.CircleIntensity
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace S] {X : Ω → Distr}
  [Nonempty S] {Xc : Ω → ℂ → ℝ → ℝ} {f : BoundedContinuousFunction ℂ ℝ} (γ : ℝ) (z : ℂ)
  (ν : FiniteMeasure S) {M N : Ω → Measure ℂ} {β : ℝ} {g : BoundedContinuousFunction ℂ ℝ}
  (hgc : HasCompactSupport (g : ℂ → ℝ))

/-- Wick normalization gives integrable sections over any finite spatial reference. -/
theorem ae_integrable_wick_finite [IsProbabilityMeasure P] {W : Ω → S → ℝ} {v : S → ℝ≥0} {w : S → ℝ} (hW : Measurable (fun p : Ω × S => W p.1 p.2)) (hv : Measurable v) (hw : Measurable w) (hLaw : ∀ x, HasLaw (fun ω => W ω x) (gaussianReal 0 (v x)) P) (hw0 : ∀ x, 0 ≤ w x) (hwi : Integrable w ν) :
    ∀ᵐ ω ∂P, Integrable (fun x => w x * Real.exp (γ*W ω x-γ^2/2*v x)) ν := by
  have hmeasure : (ν : _) = (ν.mass : _) • (ν.normalize : Measure S) :=
    congrArg _ ν.self_eq_mass_smul_normalize
  by_cases hm : ν.mass = 0
  · simp_all
  · filter_upwards [ ae_integrable_weighted_wick_sections ν.normalize γ hW hv hw hLaw hw0 (by
               rw [hmeasure] at hwi
               exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) ENNReal.coe_ne_top).mp hwi) ] with ω hω
    rw [hmeasure]
    exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) ENNReal.coe_ne_top).mpr hω

/-- The entire finite vector of copied Wick integrals has the original field's law. -/
theorem offCenter_wick_copy_finite_law (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable  fun q : Ω ×  ℂ × ℝ  => Xc q.1 q.2.1 q.2.2 ) (hz : 2 ≤ ‖z‖) {p : S → localCircle} (hp : Measurable p) {m : ℕ} (w : Fin m → S → ℝ) (hw : ∀ j, Measurable (w j)) (hw0 : ∀ j x, 0 ≤ w j x) (hwi : ∀ j, Integrable (w j) ν) :
    P.map (fun ω j => ∫ x, w j x * Real.exp
      (γ * Xc ω (z + (p x).val.1) (p x).val.2 - γ ^ 2 / 2 *
        ((p x).val.2 + 2 * Real.log ‖z + (p x).val.1‖).toNNReal) ∂ν) =
    (P.prod P).map  fun q j => ∫ x, w j x * Real.exp
      (γ * copiedCircle Xc z q (p x) - γ ^ 2 / 2 *
        ((p x).val.2 + 2 * Real.log ‖z + (p x).val.1‖).toNNReal) ∂ν  := by
  let  := hX.1
  let U : Ω → S → ℝ := fun ω x => Xc ω (z + (p x).val.1) (p x).val.2
  let V : Ω × Ω → S → ℝ := fun q x => copiedCircle Xc z q (p x)
  let v (x : S) := ((p x).val.2 + 2 * Real.log ‖z + (p x).val.1‖).toNNReal
  have hpv : Measurable (fun x => (p x).val) := measurable_subtype_coe.comp hp
  have hU : Measurable (fun q : Ω × S => U q.1 q.2) :=
    hm.comp (measurable_fst.prodMk
      ((measurable_const.add (hpv.fst.comp measurable_snd)).prodMk
        (hpv.snd.comp measurable_snd)))
  have hV : Measurable (fun q : (Ω × Ω) × S => V q.1 q.2) := by
    unfold V copiedCircle
    have ha : Measurable (fun q : (Ω × Ω) × S =>
        localPinCoefficient z (p q.2).val.1) := by
      unfold localPinCoefficient
      fun_prop
    fun_prop
  have hv : Measurable v := by
    fun_prop
  let φ : Fin m → S → ℝ → ℝ := fun j x t => w j x * Real.exp (γ*t-γ^2/2*v x)
  have hφ j : Measurable (fun q : S × ℝ => φ j q.1 q.2) := by
    fun_prop
  exact spatialIntegral_vector_law_of_fdd_finite (ν := ν) (X := U) (Y := V) (z := φ) _ hU hV hφ (fun j => ae_integrable_wick_finite (W := U) (v := v) γ ν hU hv (hw j) (fun x => offCenter_circle_hasLaw (P := P) (X := X) (Xc := Xc) (z := z) hX hc hz _) (hw0 j) (hwi j)) (fun j => ae_integrable_wick_finite (W := V) (v := v) γ ν hV hv (hw j) (fun x => (by
      have he' := congrArg (fun μ => μ.map fun f  => f ()) (copied_circle_fdd_law (P := P) (X := X) (Xc := Xc) (z := z) (p := (fun _ => ((p x) : localCircle))) (ι := Unit) hX hc hz hm)
      rw [Measure.map_map (measurable_pi_apply _) (by fun_prop),
        Measure.map_map (measurable_pi_apply _) (by fun_prop [copiedCircle])] at he'
      exact ⟨by fun_prop,
        he'.symm.trans (offCenter_circle_hasLaw (P := P) (X := X) (Xc := Xc) (z := z) hX hc hz _).map_eq⟩)) (hw0 j) (hwi j)) fun r xs => copied_circle_fdd_law (P := P) (X := X) (Xc := Xc) (z := z) hX hc hz hm

/-- Pin copying preserves the law of every nonnegative compact local Wick integral. -/
theorem copied_cutoff_volume_law (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hz : 2 ≤ ‖z‖) {r ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ + Real.exp (-r) ≤ 1) (hf0 : ∀ x, 0 ≤ f x) (hfs : ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ) :
    P.map (fun ω => ∫ x, f x * Real.exp (γ * Xc ω (z+x) r -
      γ^2/2 * (r+2*Real.log ‖z+x‖)) ∂volume) =
    (P.prod P).map  fun q => ∫ x, f x * Real.exp
      (γ * (Xc q.2 z 0+(Xc q.1 (z+x) r-Xc q.1 z 0)+
        localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0)) -
          γ^2/2 * (r+2*Real.log ‖z+x‖)) ∂volume  := by
  classical
  let K := Metric.closedBall (0 : ℂ) ρ
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  let ν : FiniteMeasure ℂ := ⟨volume.restrict K, ⟨by
    simpa using (isCompact_closedBall (0 : ℂ) ρ).measure_lt_top⟩⟩
  have hr0 : 0 ≤ r := by
    have := Real.exp_le_one_iff.mp (by linarith)
    linarith
  let p : ℂ → localCircle := fun x =>
    if hx : x ∈ K then ⟨(x,r), by
      grind [Metric.mem_closedBall, dist_zero_right]⟩
    else ⟨(0,r), by simp_all⟩
  have hp : Measurable p := by
    apply Measurable.subtype_mk
    change Measurable fun x => (p x).val
    rw [show (fun x => (p x).val) = (fun x : ℂ => if x ∈ K then (x,r) else (0,r)) by grind]
    exact Measurable.ite hK (measurable_id.prodMk measurable_const) measurable_const
  have hpx x (hx : x ∈ K) : (p x).val = (x,r) := by grind
  have hlaw := offCenter_wick_copy_finite_law γ z ν hX hc hm hz hp (fun _ : Fin 1 => (f : ℂ → ℝ)) (fun _ => f.continuous.measurable) (fun _ => hf0) fun _ => (f.integrable (μ := (ν : Measure ℂ)) : Integrable _ _)
  have hsrc : Measurable (fun ω (_ : Fin 1) => ∫ x, f x * Real.exp
      (γ * Xc ω (z+(p x).val.1) (p x).val.2 - γ^2/2 *
        ((p x).val.2+2*Real.log ‖z+(p x).val.1‖).toNNReal) ∂(ν : Measure ℂ)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (show Measurable _ by fun_prop).stronglyMeasurable.integral_prod_right.measurable
  have htar : Measurable (fun q (_ : Fin 1) => ∫ x, f x * Real.exp
      (γ * copiedCircle Xc z q (p x) - γ^2/2 *
        ((p x).val.2+2*Real.log ‖z+(p x).val.1‖).toNNReal) ∂(ν : Measure ℂ)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (show Measurable _ by
        unfold copiedCircle localPinCoefficient
        fun_prop).stronglyMeasurable.integral_prod_right.measurable
  have h := congrArg (fun μ  => μ.map fun v => v 0) hlaw
  rw [Measure.map_map (measurable_pi_apply 0) hsrc,
    Measure.map_map (measurable_pi_apply 0) htar] at h
  have hv x (hx : x ∈ K) : 0 ≤ r+2*Real.log ‖z+x‖ := by
    grind [Real.exp_pos, norm_sub_norm_le, sub_add_cancel_left, norm_neg, Real.log_nonneg]
  have hzero x (hx : x ∉ K) : f x = 0 := by
    by_contra hn
    exact hx (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hfs x hn)
  have hsrcEq ω : (∫ x, f x * Real.exp
      (γ*Xc ω (z+(p x).val.1) (p x).val.2 - γ^2/2 *
        ((p x).val.2+2*Real.log ‖z+(p x).val.1‖).toNNReal) ∂ν) =
      ∫ x, f x * Real.exp (γ*Xc ω (z+x) r-γ^2/2*(r+2*Real.log ‖z+x‖)) ∂volume := by
    rw [← integral_restrict_eq_integral_of_zero_on_compl volume hK fun x hx => by rw [hzero x hx, zero_mul]]
    apply setIntegral_congr_fun hK
    intro x hx
    simp_all
  have htarEq q : (∫ x, f x * Real.exp
      (γ*copiedCircle Xc z q (p x)-γ^2/2 *
        ((p x).val.2+2*Real.log ‖z+(p x).val.1‖).toNNReal) ∂(ν : Measure ℂ)) =
      ∫ x, f x * Real.exp
        (γ*(Xc q.2 z 0+(Xc q.1 (z+x) r-Xc q.1 z 0)+
          localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0)) -
            γ^2/2*(r+2*Real.log ‖z+x‖)) ∂volume := by
    change (∫ x in K, _) = _
    rw [← integral_restrict_eq_integral_of_zero_on_compl volume hK fun x hx => by rw [hzero x hx, zero_mul]]
    apply setIntegral_congr_fun hK
    intro x hx
    unfold copiedCircle
    dsimp only
    simp only [hpx x hx, Real.coe_toNNReal _ (hv x hx)]
  simpa only [Function.comp_def, hsrcEq, htarEq] using h

/-- The deterministic test correction cancels the pin-dependent Wick correction. -/
theorem copied_wick_weight_factor {g v L : ℝ} (r : ℝ) {N Nbar U c : ℝ} :
     g * Real.exp (γ^2 * (L-v))  * Real.exp
      (γ*(Nbar+U+c*(Nbar-N))-γ^2/2*(r+2*L)) =
      Real.exp (γ*Nbar-γ^2*v) * (g * Real.exp (γ*c*(Nbar-N))) *
        Real.exp (γ*U-γ^2/2*r) := by
  rw [mul_assoc, ← Real.exp_add, mul_comm (Real.exp (γ*Nbar-γ^2*v)), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf

include hgc in
/-- The copied Gaussian pin and the correlated spatial multiplier survive the actual GMC
limit. This is equality in law of compact chaos tests on the given source and product spaces. -/
theorem copied_compact_chaos_law (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) (hz : 2 ≤ ‖z‖) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) (hN : IsGMCOf P (translatedField X Xc z) γ N) (hg0 : ∀ x, 0 ≤ g x) (hgs : tsupport (g : ℂ → ℝ) ⊆ Metric.ball 0 1) :
    ∃ G : BoundedContinuousFunction ℂ ℝ, HasCompactSupport (G : ℂ → ℝ) ∧
      (∀ y, G y = g (y-z) * Real.exp ((γ^2+4)*Real.log (normPlus y))) ∧
      P.map (fun ω => Real.exp (-γ^2*Real.log ‖z‖) * ∫ y, G y ∂M ω) =
        (P.prod P).map (fun q => Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖) *
          ∫ x, g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0)) ∂N q.1) := by
  let  := hX.1
  obtain ⟨G, hGc, hG⟩ := transferred_compact_test z γ g hgc
  refine ⟨G, hGc, hG, ?_⟩
  obtain ⟨ρ, hρ, hgρ⟩ := compact_test_unit_margin hgc hgs
  let ρ' := max ρ 0
  have hρ' : ρ' < 1 := max_lt hρ (by norm_num)
  have hgρ' x hx : _ ≤ ρ' := (hgρ x hx).trans (le_max_left _ _)
  have heps : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop _ :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (heps.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1-ρ' by linarith)))
  let t : ℕ → ℕ := fun n => L+n
  have ht : Tendsto t atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat L
  have hmargin n : ρ' + Real.exp (-(t n : ℝ)) ≤ 1 := by
    have h := hL _ (Nat.le_add_right L n)
    linarith
  let Uc := fun ω x r => Xc ω (z+x) r-Xc ω z 0
  let S := fun q : Ω × Ω => Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)
  let A : ℕ → Ω → ℝ := fun n ω =>
    Real.exp (-γ^2*Real.log ‖z‖) * ∫ y, G y ∂regularizedGMC P Xc γ (t n) ω
  let B : ℕ → Ω × Ω → ℝ := fun n q => S q *
    ∫ x, g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))
      ∂regularizedGMC P Uc γ (t n) q.1
  let Alim := fun ω => Real.exp (-γ^2*Real.log ‖z‖) * ∫ y, G y ∂M ω
  have hS : Measurable S :=
    (((hc.1 0).comp (measurable_snd.prodMk measurable_const)).const_mul γ).sub_const _ |>.exp
  have hA n : Measurable (A n) :=
    (DOZZ.Assembly.regularizedGMC_integral_measurable hX hc γ _ G.continuous.measurable).const_mul _
  have hYc := translated_field_circleAverage hX hc z
  have hB (n : ℕ) : Measurable (B n) := by
    have hV : Measurable (fun x : ℂ => ∫ ω, Uc ω x (t n) ^ 2 ∂P) :=
      (((hYc.1 _).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
    have hpin (i : Ω × Ω → Ω) (hi : Measurable i) : Measurable (fun q => Xc (i q) z 0) :=
      (hc.1 0).comp (hi.prodMk measurable_const)
    have heq q : B n q = S q * ∫ x,
        (g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))) *
          Real.exp (γ*Uc q.1 x (t n)-γ^2/2*(∫ ω, Uc ω x (t n)^2 ∂P)) *
            normPlus x ^ (-4 : ℝ) ∂volume := by
      dsimp [B]
      rw [regularized_integral_volume (translated_field_isEquatorGFF hX hc z) hYc]
    change Measurable fun q => B n q
    simp_rw [heq]
    exact hS.mul (show Measurable _ by
        exact (((g.continuous.measurable.comp measurable_snd).mul
          (((((show Measurable (localPinCoefficient z) by
            unfold localPinCoefficient
            fun_prop).comp measurable_snd).const_mul γ).mul (((hpin Prod.snd measurable_snd).comp measurable_fst).sub ((hpin Prod.fst measurable_fst).comp measurable_fst))).exp)).mul
            ((((hYc.1 _).comp (measurable_fst.fst.prodMk measurable_snd)).const_mul γ).sub ((hV.comp measurable_snd).const_mul _)).exp).mul (by
            unfold normPlus
            fun_prop)).stronglyMeasurable.integral_prod_right.measurable
  have hAc : TendstoInMeasure P A atTop Alim :=
    DOZZ.Proofs.tendstoInMeasure_const_mul measurable_const ((DOZZ.Assembly.isGMCOf_tendstoInMeasure hX hc γ hM G).comp
        (tendsto_natCast_atTop_atTop.comp ht))
  have hBc  :=
    DOZZ.Proofs.tendstoInMeasure_const_mul hS ((show TendstoInMeasure (P.prod P) (fun (n : ℕ) q => ∫ x, g x * Real.exp (γ * localPinCoefficient z x * (Xc q.2 z 0-Xc q.1 z 0)) ∂regularizedGMC P ((fun ω x r => Xc ω (z + x) r - Xc ω z 0) : Ω → ℂ → ℝ → ℝ) γ n q.1) atTop (fun q => ∫ x, g x * Real.exp (γ * localPinCoefficient z x * (Xc q.2 z 0-Xc q.1 z 0)) ∂N q.1) by
      let cγ  := γ • boundedPinCoefficient z
      have hfun t x : g x * Real.exp (cγ x*t) =
          g x * Real.exp (γ * localPinCoefficient z x * t) := by
        by_cases hx : g x = 0
        · grind
        · have hs  :=
            (hgs.trans Metric.ball_subset_closedBall) (subset_tsupport _ (Function.mem_support.mpr hx))
          change _ * Real.exp ( γ * boundedPinCoefficient z x *t) = _
          rw [bounded_pin_coefficient_eq x hz (by simp_all)]
      have h : TendstoInMeasure (P.prod P) (fun (n : ℕ) q => ∫ x, g x * Real.exp (cγ x * (Xc q.2 z 0-Xc q.1 z 0)) ∂regularizedGMC P ((fun ω x r => Xc ω (z + x) r - Xc ω z 0) : Ω → ℂ → ℝ → ℝ) γ n q.1) atTop (fun q => ∫ x, g x * Real.exp (cγ x * (Xc q.2 z 0-Xc q.1 z 0)) ∂N q.1) := by
          have hY := (translated_field_isEquatorGFF hX hc z)
          have hYc := (translated_field_circleAverage hX hc z)
          let  := hX.1
          have hfst : MeasurePreserving _ (P.prod P) P := measurePreserving_fst
          have hpin : Measurable (fun ω => Xc ω z 0) :=
            (hc.1 0).comp (measurable_id.prodMk measurable_const)
          obtain ⟨hG, hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
          have hg := hG.hasGaussianLaw_eval (z, (0 : ℝ))
          have hNlaw : HasLaw (fun ω => Xc ω z 0)
              (gaussianReal 0 (2 * Real.log ‖z‖).toNNReal) P := by
            refine ⟨hg.aemeasurable, ?_⟩
            rw [hg.map_eq_gaussianReal, hm, ← covariance_self hg.aemeasurable,
              offCenter_origin_variance X Xc hX hc z hz]
          have h1 := hNlaw.comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
          have h2 := hNlaw.comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
          have h := gmc_correlated_exponential_test_limit (isEquatorGFF_measurePreserving hfst hY) (isCircleAverage_measurePreserving hfst hY hYc) hγ hγ2 (isGMCOf_measurePreserving hfst hY hN) g cγ hgc ((hpin.comp measurable_snd).sub (hpin.comp measurable_fst)) (pin_difference_exp_abs_moment _ _ _
          h2.hasGaussianLaw h1.hasGaussianLaw (by simpa using h2.integral_eq) (by simpa using h1.integral_eq))
          simp only [regularizedGMC_measurePreserving hfst hYc] at h
          assumption
      grind).comp ht)
  have hmaps n : P.map (fun ω => Real.exp (-γ^2*Real.log ‖z‖) * ∫ y, G y ∂regularizedGMC P Xc γ ((↑(t n)) : ℝ) ω) = (P.prod P).map (fun q => Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖) * ∫ x, g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0)) ∂regularizedGMC P (fun ω x t => Xc ω (z+x) t-Xc ω z 0) γ ((↑(t n)) : ℝ) q.1) := by
      let w := exponentialParameterTest g (boundedPinCoefficient z)
        (γ^2*(2*Real.log ‖z‖))
      have hw (x : ℂ) : w x = g x * Real.exp (γ^2*(Real.log (normPlus (z+x))-Real.log ‖z‖)) := by
        by_cases hx : g x = 0
        · change _ * Real.exp _ = _
          grind
        · have hn : ‖x‖ ≤ 1 := by linarith [hgρ' x hx, Real.exp_pos (-((↑(t n)) : ℝ))]
          have hh := norm_sub_norm_le z (z+x)
          simp only [sub_add_cancel_left, norm_neg] at hh
          have hnorm : 1 ≤ ‖z+x‖ := by linarith
          change g x * Real.exp _ = _
          rw [bounded_pin_coefficient_eq x hz hn,
            show normPlus _ = ‖z+x‖ by unfold normPlus; grind]
          congr 2
          unfold localPinCoefficient
          have hl : Real.log _ ≠ 0 := ne_of_gt (by
            have hv := offCenter_pin_variance_pos z hz
            linarith)
          field_simp
      have hw0 (x : ℂ) : 0 ≤ w x := by
        rw [hw]
        bound
      have hws (x : ℂ) (hx : w x ≠ 0) : ‖x‖ ≤ ρ' := by
        grind
      have hlaw := copied_cutoff_volume_law γ z hX hc hm hz (le_max_right ρ 0) (hmargin n) hw0 hws
      have hlocal (x : ℂ) (hx : g x ≠ 0) : ‖x‖ + Real.exp (-((↑(t n)) : ℝ)) ≤ 1 := by grind
      have hnorm (x : ℂ) (hx : g x ≠ 0) : normPlus (z+x) = ‖z+x‖ := by
        have hn : ‖x‖ ≤ 1 := by linarith [hgρ' x hx, Real.exp_pos (-((↑(t n)) : ℝ))]
        have hh := norm_sub_norm_le z (z+x)
        simp only [sub_add_cancel_left, norm_neg] at hh
        unfold normPlus
        grind
      have hsrc (ω : Ω) : Real.exp (-γ^2*Real.log ‖z‖) * ∫ y, G y ∂regularizedGMC P Xc γ ((↑(t n)) : ℝ) ω =
          ∫ x, w x * Real.exp (γ*Xc ω (z+x) ((↑(t n)) : ℝ)-γ^2/2*(((↑(t n)) : ℝ)+2*Real.log ‖z+x‖)) ∂volume := by
        rw [regularized_integral_volume hX hc γ ((↑(t n)) : ℝ) ω G, ← integral_const_mul, ← integral_add_left_eq_self  _ z]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [hG (z+x), add_sub_cancel_left, hw]
          by_cases hx : g x = 0
          · simp only [hx, zero_mul, mul_zero]
          · obtain ⟨hO, _⟩ := local_circle_second_moments hX hc hz ⟨(x,((↑(t n)) : ℝ)), hlocal x hx⟩
            change  ∫ ω', Xc ω' (z+x) ((↑(t n)) : ℝ) ^ 2 ∂P  = ((↑(t n)) : ℝ)+2*Real.log ‖z+x‖ at hO
            rw [hO, Real.rpow_def_of_pos (by unfold normPlus; positivity), hnorm x hx]
            simp_rw [mul_assoc]
            rw [mul_left_comm _ _]
            simp_rw [← Real.exp_add]
            congr 1
            ring_nf
      have htar (q : Ω × Ω) : Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖) *
           ∫ x, g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))
            ∂regularizedGMC P (fun ω x t => Xc ω (z+x) t-Xc ω z 0) γ ((↑(t n)) : ℝ) q.1  =
          ∫ x, w x * Real.exp
            (γ*(Xc q.2 z 0+(Xc q.1 (z+x) ((↑(t n)) : ℝ)-Xc q.1 z 0)+
              localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))-γ^2/2*(((↑(t n)) : ℝ)+2*Real.log ‖z+x‖))
                ∂volume := by
        rw [regularized_integral_volume (translated_field_isEquatorGFF hX hc z) (translated_field_circleAverage hX hc z) γ ((↑(t n)) : ℝ) q.1, ← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [hw]
          by_cases hx : g x = 0
          · simp only [hx, zero_mul, mul_zero]
          · obtain ⟨_, hU⟩ := local_circle_second_moments hX hc hz ⟨(x,((↑(t n)) : ℝ)), hlocal x hx⟩
            rw [hU, hnorm x hx, show normPlus x = 1 by
              exact max_eq_left (by linarith [hgρ' x hx, Real.exp_pos (-((↑(t n)) : ℝ))])]
            simp
            simpa only [mul_assoc] using (copied_wick_weight_factor γ ((↑(t n)) : ℝ)).symm
      simp_all
  exact map_eq_of_seq_map_eq_of_tendstoInMeasure (fun n => (hA n).aemeasurable) (fun n => (hB n).aemeasurable) (hAc.aemeasurable fun n => (hA n).aemeasurable) (hBc.aemeasurable fun n => (hB n).aemeasurable) hmaps hAc hBc

/-- Regularize the inverse radial power while keeping the support of the compact test. -/
def singularCompactTest (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport (f : ℂ → ℝ)) (β : ℝ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ := by
  let F : ℂ → ℝ := fun x => f x * (max ‖x‖ (1 / ((n : ℝ)+1))) ^ (-β)
  have hcont : Continuous F := f.continuous.mul
    ((continuous_norm.max continuous_const).rpow_const (fun x => Or.inl (ne_of_gt
      (lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ)+1)) (le_max_right _ _)))))
  have hs : HasCompactSupport F := hfc.mul_right
  let hb := hcont.bounded_above_of_compact_support hs
  exact BoundedContinuousFunction.ofNormedAddCommGroup F hcont hb.choose hb.choose_spec

variable (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hγ : 0 < γ) (hγ2 : γ < 2)
  (hz : 2 ≤ ‖z‖) (hM : IsGMCOf P X γ M) (hN : IsGMCOf P (translatedField X Xc z) γ N) (hβ : 0 ≤ β)

include hβ

theorem singular_compact_weighted_lintegral_tendsto (hfc : HasCompactSupport f) (hf : ∀ x, 0 ≤ f x) {w : ℂ → ℝ≥0∞} (hw : Measurable w) (hwf : ∀ x, w x ≠ ∞) {μ : Measure ℂ} :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (singularCompactTest f hfc β n (x-z)) * w x ∂μ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f (x-z)) *
         ENNReal.ofReal ‖x-z‖  ^ (-β) * w x ∂μ)) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
    (fun n => ((ENNReal.measurable_ofReal.comp
      (by fun_prop)).mul hw).aemeasurable)
    (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · intro n m hnm
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      ((show Monotone (fun n => singularCompactTest f hfc β n (x-z)) by
        intro n m hnm
        change f _ *  max ..  ^ (-β) ≤
          f _ *  max ..  ^ (-β)
        apply mul_le_mul_of_nonneg_left _ (hf _)
        apply Real.rpow_le_rpow_of_nonpos
          (lt_of_lt_of_le (by positivity : 0 < 1 / ((m : ℝ)+1)) (le_max_right ..)) _ (neg_nonpos.mpr hβ)
        gcongr) hnm)) le_rfl
  · exact ENNReal.Tendsto.mul_const
      (show Tendsto (fun n => ENNReal.ofReal (singularCompactTest f hfc β n (x-z))) atTop (𝓝 (ENNReal.ofReal (f (x-z)) * (ENNReal.ofReal ‖(x-z)‖) ^ (-β))) by
        have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) := by
          simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hpow : Tendsto (fun n : ℕ =>
            _ ^ (-β)) atTop
            _ :=
          ENNReal.continuous_rpow_const.tendsto _ |>.comp (by
            simpa only [max_eq_left (norm_nonneg (x-z)), Function.comp_def] using
              ENNReal.continuous_ofReal.tendsto _ |>.comp ((tendsto_const_nhds (x := ‖(x-z)‖)).max hδ))
        convert (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal _) hpow
     (Or.inr ENNReal.ofReal_ne_top)) using 1
        funext n
        change ENNReal.ofReal (_ * _) = _
        rw [ENNReal.ofReal_mul (hf _), ENNReal.ofReal_rpow_of_pos
          (by positivity)]) (Or.inr (hwf x))

include hgc hX hc hγ hγ2 hz hM hN

/-- The singular copied law holds as an equality of extended-real laws, without an
assumption that either singular mass is finite. The compact test localizes the insertion. -/
theorem copied_compact_singular_law (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hg0 : ∀ x, 0 ≤ g x) (hgs : tsupport g ⊆ Metric.ball 0 1) :
    P.map (fun ω => ENNReal.ofReal (Real.exp (-γ^2*Real.log ‖z‖)) *
      ∫⁻ y, ENNReal.ofReal (g (y-z)) *  ENNReal.ofReal ‖y-z‖ ^(-β) *
        ENNReal.ofReal (Real.exp ((γ^2+4)*Real.log (normPlus y))) ∂M ω) =
    (P.prod P).map  fun q => ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
      ∫⁻ x, ENNReal.ofReal (g x) *  ENNReal.ofReal ‖x‖ ^(-β) * ENNReal.ofReal
        (Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))) ∂N q.1  := by
  let  := hX.1
  let  := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
  let gn := singularCompactTest g hgc β
  have hgn0 n x : 0 ≤ gn n x :=
    mul_nonneg (hg0 x) (by positivity)
  have hgnc n : HasCompactSupport (gn n : _) :=
    hgc.mul_right
  have hgns n : tsupport (gn n : _) ⊆ _ :=
    (tsupport_mul_subset_left).trans hgs
  let w (y : ℂ) := ENNReal.ofReal (Real.exp ((γ^2+4)*Real.log (normPlus y)))
  have hw : Measurable w := by unfold w normPlus; fun_prop
  let θ (q : Ω × Ω) := Xc q.2 z 0-Xc q.1 z 0
  let v (p : ℝ × ℂ) := ENNReal.ofReal (Real.exp (γ*localPinCoefficient z p.2*p.1))
  have hv : Measurable v := by unfold v localPinCoefficient; fun_prop
  let C := ENNReal.ofReal (Real.exp (-γ^2*Real.log ‖z‖))
  let S (q : Ω × Ω) := ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))
  let A (n : ℕ) (ω : Ω) := C * ∫⁻ y, ENNReal.ofReal (gn n (y-z)) * w y ∂M ω
  let B (n : ℕ) (q : Ω × Ω) := S q * ∫⁻ x, ENNReal.ofReal (gn n x) * v (θ q,x) ∂N q.1
  let Alim ω := C * ∫⁻ y,
ENNReal.ofReal (g (y-z)) * (ENNReal.ofReal ‖y-z‖)^(-β) * w y ∂M ω
  let Blim := fun q : Ω × Ω => S q * ∫⁻ x,
    ENNReal.ofReal (g x) * (ENNReal.ofReal ‖x‖)^(-β) * v (θ q,x) ∂N q.1
  have hAm n : AEMeasurable (A n) P := ((Measure.measurable_lintegral (by fun_prop)).comp_aemeasurable
                                   (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM)).const_mul C
  have hY := translated_field_isEquatorGFF (P := P) (X := X) (Xc := Xc) hX hc z
  have hfst := measurePreserving_fst (μ := P) (ν := P)
  have hBm n : AEMeasurable (B n) _ := (ENNReal.measurable_ofReal.comp
                                      ((((hc.1 0).comp (measurable_snd.prodMk measurable_const)).const_mul γ).sub_const _ |>.exp)).aemeasurable.mul (gmc_parameter_lintegral_aemeasurable (γ := γ) (θ := θ) (isEquatorGFF_measurePreserving (P := P) (T := Prod.fst) hfst hY) hγ hγ2 (isGMCOf_measurePreserving (P := P) (T := Prod.fst) (γ := γ) hfst hY hN) (((hc.1 0).comp (measurable_snd.prodMk measurable_const)).sub
                                                                                              ((hc.1 0).comp (measurable_fst.prodMk measurable_const))).aemeasurable ((ENNReal.measurable_ofReal.comp ((gn n).continuous.measurable.comp measurable_snd)).mul hv))
  have hAc : TendstoInMeasure P A atTop Alim := by
    apply tendstoInMeasure_of_tendsto_ae fun n => (hAm n).aestronglyMeasurable
    exact ae_of_all _ fun ω => ENNReal.Tendsto.const_mul
      (singular_compact_weighted_lintegral_tendsto (f := g) (β := β) (w := w) z hβ hgc hg0 hw fun _ => ENNReal.ofReal_ne_top) (Or.inr ENNReal.ofReal_ne_top)
  have hBc : TendstoInMeasure (P.prod P) B atTop Blim := by
    apply tendstoInMeasure_of_tendsto_ae fun n => (hBm n).aestronglyMeasurable
    apply ae_of_all
    intro q
    simpa only [sub_zero] using ENNReal.Tendsto.const_mul (a := S q)
      (singular_compact_weighted_lintegral_tendsto (f := g) (β := β) (w := fun x => v _) 0 hβ hgc hg0 (by fun_prop) fun _ => ENNReal.ofReal_ne_top)
      (Or.inr ENNReal.ofReal_ne_top)
  have hlaw n : P.map (A n) = (P.prod P).map (B n) := by
    obtain ⟨G, _, hG, hl⟩ := (show ∃ G , HasCompactSupport (G : ℂ → ℝ) ∧ (∀ y, G y = ((gn n) : BoundedContinuousFunction ℂ ℝ) (y-z) * Real.exp ((γ^2+4)*Real.log (normPlus y))) ∧ P.map (fun ω => ENNReal.ofReal (Real.exp (-γ^2*Real.log ‖z‖)) * ∫⁻ y, ENNReal.ofReal (G y) ∂M ω) = (P.prod P).map (fun q => ENNReal.ofReal (Real.exp (γ*Xc q.2 ..-γ^2*Real.log ‖z‖)) * ∫⁻ x, ENNReal.ofReal (((gn n) : BoundedContinuousFunction ℂ ℝ) x) * ENNReal.ofReal (Real.exp (γ*localPinCoefficient z x*(Xc q.2 ..-Xc q.1 ..))) ∂N q.1) by
        have hg0 := (hgn0 n)
        have hgs := (hgns n)
        let  := hX.1
        obtain ⟨G, hGc, hG, hlaw⟩ := copied_compact_chaos_law (P := P) (X := X) (Xc := Xc) (M := M) (N := N) (g := ((gn n) : BoundedContinuousFunction ℂ ℝ)) γ z (hgnc n) hX hc hm hz hγ hγ2 hM hN hg0 hgs
        refine ⟨G, hGc, hG, ?_⟩
        have hG0 y : 0 ≤ G y := by
          rw [hG]
          bound
        have hGi ω : Integrable (G) (M ω) := by
          let  := hM.1 ω
          exact G.integrable (μ := M ω)
        let θ (q : Ω × Ω) := Xc q.2 z 0-Xc q.1 z 0
        let F (p : ℝ × ℂ) := ((gn n) : BoundedContinuousFunction ℂ ℝ) p.2 * Real.exp (γ*localPinCoefficient z p.2*p.1)
        have hF0 t x : 0 ≤ F (t,x) := mul_nonneg (hg0 x) (Real.exp_nonneg _)
        have hFeq t x : F (t,x) =
            exponentialParameterTest ((gn n) : BoundedContinuousFunction ℂ ℝ) (γ • boundedPinCoefficient z) t x := by
          by_cases hx : ((gn n) : BoundedContinuousFunction ℂ ℝ) x = 0
          · change (_ : BoundedContinuousFunction ℂ ℝ) x * _ = _ * _
            grind
          · have hs := hgs (subset_tsupport _ (Function.mem_support.mpr hx))
            have hb := bounded_pin_coefficient_eq (z := z) x hz ((show ‖x‖ < 1 from by simp_all).le)
            change (_ : BoundedContinuousFunction ℂ ℝ) x * _ = _ * Real.exp ((γ * boundedPinCoefficient z x)*t)
            grind
        have hFi q : Integrable (fun x => F (θ q,x)) (N q.1) := by
          let  := hN.1 q.1
          simpa only [hFeq] using
            (exponentialParameterTest _ _ _).integrable (μ := N q.1)
        have hY := translated_field_isEquatorGFF (P := P) (X := X) (Xc := Xc) hX hc z
        have hfst := measurePreserving_fst (μ := P) (ν := P)
        have hS : Measurable (fun q : Ω × Ω =>
            Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) :=
          (((hc.1 0).comp (measurable_snd.prodMk measurable_const)).const_mul γ).sub_const _ |>.exp
        have hB := hS.aemeasurable.mul (gmc_parameter_integral_aemeasurable (γ := γ) (θ := θ) (F := F) (isEquatorGFF_measurePreserving (P := P) (T := Prod.fst) hfst hY) hγ hγ2 (isGMCOf_measurePreserving (P := P) (T := Prod.fst) (γ := γ) hfst hY hN) (by fun_prop) ((((gn n) : BoundedContinuousFunction ℂ ℝ).continuous.measurable.comp measurable_snd).mul
                                                       (((((show Measurable (localPinCoefficient z) by
            unfold localPinCoefficient
            fun_prop).comp measurable_snd).const_mul γ).mul measurable_fst).exp)) hF0 hFi)
        change AEMeasurable (fun q : Ω × Ω =>
          _ *
            ∫ x, (_ : BoundedContinuousFunction ℂ ℝ) x * Real.exp (γ*localPinCoefficient ..*(_-_)) ∂N q.1)
          _ at hB
        have hl := congrArg (fun μ : Measure ℝ => μ.map ENNReal.ofReal) hlaw
        rw [AEMeasurable.map_map_of_aemeasurable ENNReal.measurable_ofReal.aemeasurable ((gmc_parameter_integral_aemeasurable (P := P) (X := X) (γ := γ) (M := M) (θ := fun _ => ()) (F := (fun p : Unit × ℂ => G p.2)) hX hγ hγ2 hM aemeasurable_const (G.continuous.measurable.comp measurable_snd) (fun _ => hG0) hGi).const_mul _),
          AEMeasurable.map_map_of_aemeasurable ENNReal.measurable_ofReal.aemeasurable hB] at hl
        convert hl using 1
        · congr 1
          funext ω
          rw [Function.comp_apply, ENNReal.ofReal_mul (Real.exp_nonneg _),
            ofReal_integral_eq_lintegral_ofReal (hGi ω) (ae_of_all _ hG0)]
        · congr 1
          funext q
          rw [Function.comp_apply, ENNReal.ofReal_mul (Real.exp_nonneg _),
            ofReal_integral_eq_lintegral_ofReal (hFi q) (ae_of_all _ (hF0 _))]
          congr 1
          apply lintegral_congr
          intro x
          exact (ENNReal.ofReal_mul (hg0 x)).symm)
    aesop
  exact map_eq_of_seq_map_eq_of_tendstoInMeasure (f := A) (g := B) (fLimit := Alim) (gLimit := Blim) hAm hBm (hAc.aemeasurable hAm) (hBc.aemeasurable hBm) hlaw hAc hBc

omit hgc

theorem localized_copied_singular_law (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) {K : Set ℂ} {Family : ℂ → Set (ℂ → ℝ)} {radius supBound derivBound lowerBound : ℝ} (hFamily : UniformPositiveC1Family K Family radius supBound derivBound lowerBound) (hzk : z ∈ K) {F : ℂ → ℝ} (hF : F ∈ Family z) {χ : BoundedContinuousFunction ℂ ℝ} (hχc : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχs : tsupport χ ⊆ Metric.ball 0 (min radius 1)) :
    P.map (fun ω => ∫⁻ y, ENNReal.ofReal (χ (y-z)*F y) *
       ENNReal.ofReal ‖y-z‖ ^(-β) ∂M ω) =
    (P.prod P).map  fun q => ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
      ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x) *
         ENNReal.ofReal ‖x‖ ^(-β) ∂N q.1  := by
  let  := hX.1
  obtain ⟨g,hgc,hgeq,hg0,hgs⟩ := (show ∃ g : BoundedContinuousFunction ℂ ℝ, HasCompactSupport (g : ℂ → ℝ) ∧ (∀ x, g x = χ x * F (z+x) * Real.exp (-(γ^2+4)*Real.log (normPlus (z+x)))) ∧ (∀ x, 0 ≤ g x) ∧ tsupport (g : ℂ → ℝ) ⊆ Metric.ball 0 1 by
      let V (x : ℂ) := Real.exp (-(γ^2+4)*Real.log (normPlus (z+x)))
      let G (x : ℂ) := χ x * (F (z+x)*V x)
      have hFc : ContinuousOn (fun x => F (z+x)) (Metric.ball 0 (2*radius)) := (hFamily.2.2.2.2 z hzk F hF).2.2.2.1.continuousOn.comp (by fun_prop) (by
                                                                           intro x hx
                                                                           simp_all)
      have hGc : Continuous G :=
        (χ.continuous.continuousOn.mul (hFc.mul (((continuous_const.max (by fun_prop)).log
                                                   fun _ => ne_of_gt (by positivity)).const_mul
                                                     _).rexp.continuousOn)).continuous_of_tsupport_subset
          Metric.isOpen_ball (by
          intro x hx
          have h := hχs (tsupport_mul_subset_left hx)
          have hr := hFamily.1
          grind [Metric.mem_ball])
      let hb := hGc.bounded_above_of_compact_support hχc.mul_right
      refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup G hGc hb.choose hb.choose_spec, hχc.mul_right, ?_, ?_, tsupport_mul_subset_left.trans (hχs.trans (Metric.ball_subset_ball (by simp)))⟩
      · intro x
        change χ x * (F _*V x) = _
        ring
      · intro x
        change 0 ≤ χ x * (F _*V x)
        exact mul_nonneg (hχ0 x) (mul_nonneg
          ((hFamily.2.2.2.2 z hzk F hF).2.1 _).1 (Real.exp_nonneg _)))
  let C := ENNReal.ofReal (Real.exp (-γ^2*Real.log ‖z‖))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  let A ω := ∫⁻ y, ENNReal.ofReal (χ (y-z)*F y) *
ENNReal.ofReal ‖y-z‖ ^(-β) ∂M ω
  let B := fun q : Ω × Ω => ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
    ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x) *
       ENNReal.ofReal ‖x‖ ^(-β) ∂N q.1
  have hFm := (hFamily.2.2.2.2 z hzk F hF).1
  have hsrc y : g (y-z)*Real.exp ((γ^2+4)*Real.log (normPlus y)) = χ (y-z)*F y := by
    grind [add_sub_cancel, Real.exp_add, Real.exp_zero]
  have htgt x n nb :
      g x*Real.exp (γ*localPinCoefficient z x*(nb-n)) =
      Real.exp (-γ^2*Real.log ‖z‖)*(χ x*copiedMultiplier z γ n nb F x) := by
    by_cases hx : χ x = 0
    · grind
    · rw [hgeq, show normPlus _ = ‖z+x‖ by
          have hx' := hχs (subset_tsupport _ (hx))
          have hxnorm : ‖x‖ ≤ 1 := (show ‖x‖ < min radius 1 from by
            simp_all).le.trans (by simp)
          have hh := norm_sub_norm_le z (z+x)
          simp only [sub_add_cancel_left,norm_neg] at hh
          unfold normPlus
          grind]
      unfold copiedMultiplier
      simp only [mul_assoc]
      rw [← Real.exp_add, mul_comm (Real.exp (-γ^2*Real.log ‖z‖)), mul_assoc]
      simp only [mul_assoc, ← Real.exp_add]
      ring_nf
  have hAm : AEMeasurable A P := (Measure.measurable_lintegral (by fun_prop)).comp_aemeasurable
                             (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM)
  have hpin : Measurable  fun ω => Xc ω z 0  :=
    (hc.1 0).comp (measurable_id.prodMk measurable_const)
  let θ (q : Ω × Ω) := (Xc q.1 z 0,Xc q.2 z 0)
  have hθ : Measurable θ := (hpin.comp measurable_fst).prodMk (hpin.comp measurable_snd)
  have hY := translated_field_isEquatorGFF hX hc z
  have hfst := measurePreserving_fst (μ := P) (ν := P)
  have hY' := isEquatorGFF_measurePreserving hfst hY
  have hN' := isGMCOf_measurePreserving hfst hY hN
  have hk : Measurable  fun p : (ℝ × ℝ) × ℂ =>
      ENNReal.ofReal (χ p.2*copiedMultiplier z γ p.1.1 p.1.2 F p.2)*
         ENNReal.ofReal ‖p.2‖ ^(-β)  := by
    unfold copiedMultiplier localPinCoefficient
    fun_prop
  have hBm : AEMeasurable B _ :=
    ((((hpin.comp measurable_snd).const_mul γ).sub_const _).exp.ennreal_ofReal).aemeasurable.mul
      (gmc_parameter_lintegral_aemeasurable hY' hγ hγ2 hN' hθ.aemeasurable hk)
  have hl := copied_compact_singular_law γ z hgc hX hc hγ hγ2 hz hM hN hβ hm hg0 hgs
  have hleft ω :
      C *  ∫⁻ y, ENNReal.ofReal (g (y-z)) *  ENNReal.ofReal ‖y-z‖ ^(-β) *
        ENNReal.ofReal (Real.exp ((γ^2+4)*Real.log (normPlus y))) ∂M ω  = C*A ω := by
    grind [mul_right_comm, ENNReal.ofReal_mul]
  have hright q :
      ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
         ∫⁻ x, ENNReal.ofReal (g x) *  ENNReal.ofReal ‖x‖ ^(-β) * ENNReal.ofReal
          (Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))) ∂N q.1  = C*B q := by
    rw [show  ∫⁻ x, ENNReal.ofReal _ *  ENNReal.ofReal _ ^(-β) * ENNReal.ofReal
        _ ∂N q.1  =
        C * ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x) *
           ENNReal.ofReal ‖x‖ ^(-β) ∂N q.1 by
        rw [← lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
        apply lintegral_congr
        intro x
        rw [mul_right_comm, ← ENNReal.ofReal_mul (hg0 _), htgt,
          ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]]
    ring
  change P.map (fun ω => C * _) = (P.prod P).map _ at hl
  simp only [hleft,hright] at hl
  have hcancel := congrArg (fun μ : Measure ℝ≥0∞ => μ.map fun t => C⁻¹*t) hl
  have hInv : Measurable  fun t : _ => C⁻¹*t  := measurable_const.mul measurable_id
  rw [AEMeasurable.map_map_of_aemeasurable hInv.aemeasurable (hAm.const_mul C),
    AEMeasurable.map_map_of_aemeasurable hInv.aemeasurable (hBm.const_mul C)] at hcancel
  change P.map (fun ω => _*_) =
    (P.prod P).map  fun q => _*_  at hcancel
  simpa only [ENNReal.inv_mul_cancel_left hC0 ENNReal.ofReal_ne_top] using hcancel

end DOZZ.Proofs
