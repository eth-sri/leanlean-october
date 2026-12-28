module

import DOZZ.Correlations.SeparatedTail.MixedMoment
public import DOZZ.Correlations.Residue.TailMoments
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.Correlations.Tails.ParameterIntegralLimit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Correlations.Tails.ExponentialParameterTest
public import DOZZ.Correlations.SeparatedTail.SingularMoment
public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.Brownian.Reflection.WitnessIndependence
public import DOZZ.FourPoint.Reflected.Normalization
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Correlations.SeparatedTail.JointTail
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Brownian.IsSourceLateralProjection

public section

open MeasureTheory Filter Topology Set ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} (T : ℝ) [MeasurableSpace Ω] {p γ : ℝ} {P : Measure Ω} {X : Ω → Distr}
  {M : Ω → Measure ℂ} {A : Ω → ℝ} {ε : ℝ} {B : Ω → ℝ} {q β θ : ℝ} (hγ2 : γ < 2)
  (hB : AEMeasurable B P) {C : ℝ} (hγ : 0 < γ) (hX : IsEquatorGFF P X) {H : ℝ} (x : ℝ)
  (hA0 : ∀ ω, 0 ≤ A ω) (hM : IsGMCOf P X γ M) {d : ℝ} (r : ℝ) (hB0 : ∀ ω, 0 ≤ B ω) {α : ℝ}
  (hT : 0 ≤ T) (hpT : p ≤ T) (hd : 0 ≤ d) (hdθ : d ≤ θ) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hq : 0 ≤ q)
  (hH : 0 ≤ H) (hx : 4 ≤ x) (hqr : q ≤ r)

include hq hqr

/-- A bounded higher moment controls all the positive powers below it. -/
theorem residue_rpow_le_one_add (hx : 0 ≤ x) :
    x ^ q ≤ 1 + x ^ r := by
  rcases le_total x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hq).trans (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 hqr).trans
      (le_add_of_nonneg_left zero_le_one)

omit hqr in
/-- An adjustable comparison makes the multiplier of the critical moment arbitrarily close
 to one. It does not require independence between the critical mass and its competitor. -/
theorem residue_add_rpow_le {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    (a + b) ^ q ≤ (1 + δ) ^ q * a ^ q + (1 + 1 / δ) ^ q * b ^ q := by
  rcases le_total b (δ * a) with hh | hh
  · exact ((Real.rpow_le_rpow (by positivity) (by nlinarith only [hh]) hq).trans_eq (Real.mul_rpow (by positivity) ha)).trans (le_add_of_nonneg_right (by positivity))
  · have hba : a ≤ b / δ := (le_div_iff₀ hδ).mpr (by grind)
    exact ((Real.rpow_le_rpow (by positivity) (by calc _ ≤ b / δ + b := by linarith only [hba]
_ = _ := by ring) hq).trans_eq (Real.mul_rpow (by positivity) hb)).trans (le_add_of_nonneg_left (by positivity))

/-- A uniform higher moment gives integrability and a uniform bound for the varying powers. -/
theorem residue_integral_lower_power_le [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hpos : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hr : Integrable (fun ω => Y ω ^ r) P) :
    Integrable (fun ω => Y ω ^ q) P ∧
       ∫ ω, Y ω ^ q ∂P  ≤ 1 + ∫ ω, Y ω ^ r ∂P := by
  have hb : Integrable (fun ω => 1 + Y ω ^ r) P := (integrable_const _).add hr
  have hi  :=
    hb.mono' (hY.pow_const q).aestronglyMeasurable (by
      filter_upwards [hpos] with ω hω
      grind [Real.norm_eq_abs, Real.rpow_nonneg, residue_rpow_le_one_add])
  exact ⟨hi, (integral_mono_ae hi hb (hpos.mono fun ω => residue_rpow_le_one_add _ r hq hqr)).trans_eq (by simp [integral_add (integrable_const _) hr])⟩

omit hq hqr

/-- A nonnegative competitor with uniformly bounded moments cannot change the critical
residue. The adjustable deterministic comparison replaces an independence assumption. -/
theorem residue_addition_preserves_limit {A : ℝ → Ω → ℝ} (R : ℝ → Ω → ℝ) {q : ℝ → ℝ} {d₀ L : ℝ} (hd₀ : 0 < d₀) (hA : ∀ d, 0 < d → d < d₀ → AEMeasurable (A d) P) (hR : ∀ d, 0 < d → d < d₀ → AEMeasurable (R d) P) (hAnn : ∀ d, 0 < d → d < d₀ → ∀ᵐ ω ∂P, 0 ≤ A d ω) (hRnn : ∀ d, 0 < d → d < d₀ → ∀ᵐ ω ∂P, 0 ≤ R d ω) (hq : ∀ d, 0 < d → d < d₀ → 0 ≤ q d ∧ q d ≤ β) (hiA : ∀ d, 0 < d → d < d₀ → Integrable (fun ω => A d ω ^ q d) P) (hiR : ∀ d, 0 < d → d < d₀ → Integrable (fun ω => R d ω ^ q d) P) (hC : ∀ d, 0 < d → d < d₀ → (∫ ω, R d ω ^ q d ∂P) ≤ C) (hlim : Tendsto (fun d => d * ∫ ω, A d ω ^ q d ∂P) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun d => d * ∫ ω, (A d ω + R d ω) ^ q d ∂P) (𝓝[>] 0) (𝓝 L) := by
  have hnear : ∀ᶠ d  in 𝓝[>] 0, 0 < d ∧ d < d₀ := by
    filter_upwards [self_mem_nhdsWithin,
      (Filter.eventually_of_mem (Iio_mem_nhds hd₀) fun _ h => h).filter_mono nhdsWithin_le_nhds]
      with d hd hd'
    grind
  have hbounds d (hd : 0 < d) (hd' : d < d₀) δ (hδ : 0 < δ) :
      d * (∫ ω, A d ω ^ q d ∂P) ≤ d * ∫ ω, (A d ω + R d ω) ^ q d ∂P ∧
      d * (∫ ω, (A d ω + R d ω) ^ q d ∂P) ≤
        (1 + δ) ^ β * (d * ∫ ω, A d ω ^ q d ∂P) + (1 + 1 / δ) ^ β * (d * C) := by
    let U ω := (1 + δ) ^ β * A d ω ^ q d + (1 + 1 / δ) ^ β * R d ω ^ q d
    have hUi : Integrable U P :=
      ((hiA d hd hd').const_mul _).add (by fun_prop)
    have hdom : ∀ᵐ ω ∂P, (A d ω + R d ω) ^ q d ≤ U ω := by
      filter_upwards [hAnn d hd hd', hRnn d hd hd'] with ω ha hr
      apply (residue_add_rpow_le (hq d hd hd').1 ha hr hδ).trans
      apply add_le_add
      · grind [mul_le_mul_of_nonneg_right, Real.rpow_le_rpow_of_exponent_le, Real.rpow_nonneg]
      · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith only [(one_div_pos.mpr hδ)]) (hq d hd hd').2)
          (by positivity)
    have hsumi : Integrable (fun ω => (A d ω + R d ω) ^ q d) P := by
      apply hUi.mono' (((hA d hd hd').add (by fun_prop)).pow_const _).aestronglyMeasurable
      filter_upwards [hAnn d hd hd', hRnn d hd hd', hdom] with ω ha hr hh
      grind [Pi.add_apply, Real.norm_eq_abs, Real.rpow_nonneg]
    constructor
    · apply mul_le_mul_of_nonneg_left _ hd.le
      apply integral_mono_ae (by fun_prop) hsumi
      filter_upwards [hAnn d hd hd', hRnn d hd hd'] with ω ha hr
      apply Real.rpow_le_rpow <;> grind
    · have hu := integral_mono_ae hsumi hUi hdom
      rw [show (∫ ω, U ω ∂P) =
          (1 + δ) ^ β * (∫ ω, A .. ^ q d ∂P) +
            (1 + 1 / δ) ^ β * (∫ ω, R .. ^ q d ∂P) by
          rw [integral_add (by fun_prop) (by fun_prop),
            integral_const_mul, integral_const_mul]] at hu
      have hc := mul_le_mul_of_nonneg_left (hC d hd hd') (by positivity : 0 ≤ (1 + 1 / δ) ^ β)
      nlinarith
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hnear, hlim.eventually (Ioi_mem_nhds ha)] with d hd hh
    grind
  · intro b hb
    obtain ⟨δ, hδb, hδ⟩ := (((show Tendsto (fun δ  => (1 + δ) ^ β * L) (𝓝[>] 0) _ by
        have hh : ContinuousAt (fun δ : ℝ => (1 + δ) ^ β * L) 0 :=
          ((continuousAt_const.add continuousAt_id).rpow_const (by simp)).mul continuousAt_const
        simpa using hh.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hb)).and self_mem_nhdsWithin).exists
    filter_upwards [hnear, ((show Tendsto (fun d  =>
                          (1 + δ) ^ β * (d * ∫ ω, A .. ^ q d ∂P) + (1 + 1 / δ) ^ β * (d * C))
                          _ _ by
                          simpa using ((hlim.const_mul _).add
                              (((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const C).const_mul _))).eventually (Iio_mem_nhds hδb))] with d hd hh
    grind

include hγ

theorem sumtail_one_error_continuousOn {K : Set ℝ} (hK : ∀ α ∈ K, γ/2 < α ∧ α < Q γ) :
    ContinuousOn (oneInsertionErrorCeiling γ) K := by
  have hp : Continuous (reflectionExponent γ) := by unfold reflectionExponent; fun_prop
  have hm : Continuous (oneInsertionMomentCeiling γ) := by
    unfold oneInsertionMomentCeiling
    fun_prop
  apply (hm.sub hp).continuousOn.div (by fun_prop)
  intro α hα
  obtain ⟨hpa,hpb⟩ := residue_critical_order_bounds hγ (hK α hα).1 (hK α hα).2
  have hmp : 0 < oneInsertionMomentCeiling γ α := by
    unfold oneInsertionMomentCeiling
    positivity
  positivity

theorem sumtail_one_error_lt_one (hα : γ/2 < α) (hαQ : α < Q γ) : oneInsertionErrorCeiling γ α < 1 := by
  obtain ⟨hp,hpb⟩ := residue_critical_order_bounds hγ hα hαQ
  have hm : 0 < oneInsertionMomentCeiling γ α := by
    unfold oneInsertionMomentCeiling
    positivity
  unfold oneInsertionErrorCeiling
  bound

omit hγ

/-- The ceiling is bounded by each one-point error, both shift errors and both joint errors. -/
theorem sumtail_ceiling_bounds (α2 α3 : ℝ) :
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α2+oneInsertionErrorCeiling γ α2 ∧
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α3+oneInsertionErrorCeiling γ α3 ∧
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α2+1/2 ∧
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α3+1/2 ∧
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α2+reflectionExponent γ α3/2 ∧
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α3+reflectionExponent γ α2/2 := by
  grind [reflectionExponent, twoInsertionPointLoss, twoInsertionTailCeiling, min_le_right]

include hγ hγ2 hX hM in
theorem sumtail_localMass_ae_finite (F : ℂ → ℝ) (z : ℂ) (S : ℝ) (hα : γ/2 < α ∧ α < Q γ) (hF : ∀ x, |F x| ≤ S) : ∀ᵐ ω ∂P, localSingularMass M F z γ α ω ≠ ⊤ := by
  obtain ⟨hp,hpT⟩ := residue_critical_order_bounds hγ hα.1 hα.2
  filter_upwards [ separatedTail_weighted_mass_ae_finite hX hγ hγ2 hM hα.2 (by positivity) (lt_min (by linarith) (by linarith) : reflectionExponent γ α/2 < min _ _) z ] with ω hω
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω)
    (separatedTail_localSingularMass_le ω M F z γ α ENNReal.ofReal_ne_top fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hF x)))

theorem sumtail_extended_event_eq_real {W : Ω → ℝ≥0∞} (hf : ∀ᵐ ω ∂P, W ω ≠ ⊤) (hx : 0 ≤ x) :
    P.real {ω | ENNReal.ofReal x < W ω} = P.real {ω | x < (W ω).toReal} := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hf] with ω hω
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal hx hω)

/-- Compact localization keeps the variable ceiling, losing only the prescribed slack. -/
theorem sumtail_uniform_variable_rate {A S : Type*} [TopologicalSpace A] {K : Set A} (hK : IsCompact K) {e : A → ℝ} (p : A → ℝ) (he : ContinuousOn e K) (hepos : ∀ a ∈ K, 0 < e a) (err : A → S → ℝ → ℝ) (hfixed : ∀ L , IsCompact L → L ⊆ K →
      ∀ η , 0 < η → (∀ a ∈ L, η < e a) →
        ∃ C , 0 ≤ C ∧ ∀ a ∈ L, ∀ s , ∀ x , 1 ≤ x →
          err a s x ≤ C*x^(-p a-η)) (hd : 0 < d) :
    ∃ C , 0 ≤ C ∧ ∀ a ∈ K, ∀ s , ∀ x , 1 ≤ x →
      err a s x ≤ C*x^(-p a-e a+d) := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hec : Continuous (fun a : K => e a) := continuousOn_iff_continuous_domRestrict.mp he
  let δ (i : K) := min (d/4) (e i/4)
  let η (i : K) := e i-2*δ i
  have hη (i : K) : 0 < η i := by
    grind
  let V (i : K) : Set K := {a | |e a-e i| ≤ δ i}
  let L (i : K) : Set A := Subtype.val '' V i
  have hLc (i : K) : IsCompact (L i) := (isClosed_le (hec.sub continuous_const).abs continuous_const).isCompact.image continuous_subtype_val
  have hLs (i : K) : L i ⊆ K := by grind
  have hηe (i : K) (a : A) (ha : a ∈ L i) : η i < e a := by
    obtain ⟨b,hb,rfl⟩ := ha
    change _ ≤ _ at hb
    grind
  have hlocal (i : K) := hfixed _ (hLc i) (hLs i) _ (hη i) (hηe i)
  choose C hC hCb using hlocal
  let U (i : K) : Set K := {a | |e a-e i| < δ i}
  have hU (i : K) : IsOpen (U i) := isOpen_lt (hec.sub continuous_const).abs continuous_const
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U hU (fun a _ => mem_iUnion.mpr ⟨a,by grind⟩)
  refine ⟨∑ i ∈ I, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
  intro a ha s x hx
  let aa : K := ⟨a,ha⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hI (mem_univ aa))
  obtain ⟨hiI,hui⟩ := mem_iUnion.mp hi
  change _ < _ at hui
  exact (hCb i a ⟨aa,hui.le,rfl⟩ s x hx).trans (mul_le_mul
    (Finset.single_le_sum (fun j _ => hC j) hiI) (Real.rpow_le_rpow_of_exponent_le hx (by grind))
    (by positivity) (Finset.sum_nonneg fun j _ => hC j))

include hT in
/-- A half-scale change costs one uniform power of two, also for negative decay orders. -/
theorem sumtail_rpow_half_bound {t : ℝ} (hr : r ≤ T) (hx : 0 < x) (ht : x/2 ≤ t) (htx : t ≤ x) :
    t^(-r) ≤ 2^T*x^(-r) := by
  by_cases h : 0 ≤ r
  · exact (Real.rpow_le_rpow_of_nonpos (by positivity) ht (by linarith)).trans (Eq.trans_le (by
       grind [Real.div_rpow, Real.rpow_neg]) (mul_le_mul_of_nonneg_right
(Real.rpow_le_rpow_of_exponent_le (by norm_num) hr) (by positivity)))
  · exact (Real.rpow_le_rpow (by linarith) htx (by linarith)).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) hT))

include hx

/-- The square-root shift stays inside the positive half-scale chart. -/
theorem sumtail_sqrt_shift_bounds :
    1 ≤ Real.sqrt x ∧ x/2 ≤ x-Real.sqrt x ∧ x-Real.sqrt x ≤ x := by
  have hsq := Real.sq_sqrt (by positivity)
  have hs := Real.sqrt_nonneg x
  have hs2 : Real.sqrt x ≤ x/2 := by nlinarith only [hx, hsq]
  exact ⟨by nlinarith only [hx,hsq,hs], by linarith, by linarith⟩

include hpT hd hdθ hC hH in
/-- A shifted one-point approximation retains the exact variable ceiling with slack. -/
theorem sumtail_shifted_one_error {Ptail : ℝ → ℝ} {e c : ℝ} (hp : 0 < p) (he : e ≤ 1) (hc : |c| ≤ H) (hβe : β ≤ p+e) (hβs : β ≤ p+1/2) (herr : |Ptail (x-Real.sqrt x)-c*(x-Real.sqrt x)^(-p)| ≤
      C*(x-Real.sqrt x)^(-p-e+d)) :
    |Ptail (x-Real.sqrt x)-c*x^(-p)| ≤
      (C+H*T)*2^(T+1)*x^(-β+θ) := by
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨_,ht,htx⟩ := sumtail_sqrt_shift_bounds x hx
  have hh := sumtail_rpow_half_bound (T+1) x (p+e-d) (by linarith) (by linarith) (by positivity) ht htx
  have hr1 := Real.rpow_le_rpow_of_exponent_le hx1 (show -p-e+d ≤ -β+θ by linarith)
  have hr2 := Real.rpow_le_rpow_of_exponent_le hx1 (show -p-1/2 ≤ -β+θ by linarith)
  have hT  := hp.le.trans hpT
  calc
    _ ≤ |Ptail (x-Real.sqrt x)-c*(x-Real.sqrt x)^(-p)|+
        |c*((x-Real.sqrt x)^(-p)-x^(-p))| := by
      grind
    _ ≤ C*(2^(T+1)*x^(-p-e+d))+H*(T*2^(T+1)*x^(-p-1/2)) := by
      rw [abs_mul]
      exact add_le_add (herr.trans (mul_le_mul_of_nonneg_left (by grind) hC))
        (mul_le_mul hc (by
          obtain ⟨_,ht,htx⟩ := sumtail_sqrt_shift_bounds x hx
          have hb := dual_negative_power_lipschitz x hp (by positivity) ht (by linarith)
          rw [show |x-Real.sqrt x-x| = Real.sqrt x by simp] at hb
          have hh := sumtail_rpow_half_bound (T+1) x (p+1) (by linarith) (by linarith) (by positivity) le_rfl (by linarith)
          have hh' : (x/2)^(-p-1) ≤ 2^(T+1)*x^(-p-1) := by
            grind
          exact hb.trans ((mul_le_mul_of_nonneg_right (mul_le_mul hpT hh' (Real.rpow_nonneg (by positivity) _)
             (by linarith)) (Real.sqrt_nonneg x)).trans_eq (by
             rw [Real.sqrt_eq_rpow]
             calc
               _ = T*2^(T+1)*(x^(-p-1)*x^(1/2 : ℝ)) := by ring
               _ = _ := by rw [← Real.rpow_add (by positivity)]; ring_nf))) (abs_nonneg _) hH)
    _ ≤ C*(2^(T+1)*x^(-β+θ))+H*(T*2^(T+1)*x^(-β+θ)) := by
      gcongr
    _ = _ := by ring

include hT hpT hε in
/-- One large and one square-root threshold gives the sharp joint remainder order. -/
theorem sumtail_joint_half_sqrt_power (hεθ : 3*ε/2 ≤ θ) (hβ : β ≤ p+q/2) :
    (x/2)^(-p+ε)* Real.sqrt x ^(-q+ε) ≤ 2^T*x^(-β+θ) := by
  have hx0 : 0 < x := by positivity
  have hp := sumtail_rpow_half_bound T x (p-ε) hT (by linarith) hx0 le_rfl (by linarith)
  rw [show -(p-ε) = -p+ε by ring] at hp
  calc
    _ ≤ 2^T*x^(-p-q/2+3*ε/2) := (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq (by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, mul_assoc, ← Real.rpow_add hx0]
          ring_nf)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)

omit hx

include hB hA0 hB0

theorem two_mass_tail_sandwich [IsFiniteMeasure P] (h : ℝ) :
    P.real {ω | x < A ω} + P.real {ω | x < B ω} -
      P.real {ω | x < A ω ∧ x < B ω} ≤ P.real {ω | x < A ω+B ω} ∧
    P.real {ω | x < A ω+B ω} ≤
      P.real {ω | x-h < A ω} + P.real {ω | x-h < B ω} +
        P.real {ω | h < A ω ∧ h < B ω} := by
  constructor
  · have hi : {ω | x < A ω} ∪ {ω | x < B ω} ⊆ {ω | x < A ω+B ω} := by
      intro ω hω
      grind
    have hm := measureReal_mono hi (μ := P)
    have hu := measureReal_union_add_inter₀ (μ := P)
      (s := {ω | x < A ω}) (nullMeasurableSet_lt aemeasurable_const hB)
    change P.real (_ ∪ {ω | x < _}) +
      P.real {ω | x < _ ∧ x < _} = _ at hu
    linarith only [hm,hu]
  · have hi : {ω | x < A ω+B ω} ⊆
         {ω | x-h < A ω} ∪ {ω | x-h < B ω}  ∪ {ω | h < A ω ∧ h < B ω} := by
      intro ω hω
      by_cases ha : x-h < A ω
      · exact Or.inl (Or.inl ha)
      by_cases hb : x-h < B ω
      · exact Or.inl (Or.inr hb)
      · apply Or.inr <;> grind
    have hm := measureReal_mono hi (μ := P)
    grind [measureReal_union_le]

include hd hdθ hC hH hε in
/-- The source's lower inclusion-exclusion and upper half-threshold bounds retain all six
ceiling constraints. The constant is independent of the particular exponents below `T`. -/
theorem sumtail_real_sum_error [IsProbabilityMeasure P] {p2 p3 e2 e3 D c2 c3 : ℝ} (hp2 : 0 < p2) (hp3 : 0 < p3) (hp2T : p2 ≤ T) (hp3T : p3 ≤ T) (he2 : e2 ≤ 1) (he3 : e3 ≤ 1) (hεθ : 2*ε ≤ θ) (hD : 0 ≤ D) (hc2 : |c2| ≤ H) (hc3 : |c3| ≤ H) (hβe2 : β ≤ p2+e2) (hβe3 : β ≤ p3+e3) (hβs2 : β ≤ p2+1/2) (hβs3 : β ≤ p3+1/2) (hβj2 : β ≤ p2+p3/2) (hβj3 : β ≤ p3+p2/2) (hone2 : ∀ x , 1 ≤ x → |P.real {ω | x < A ω}-c2*x^(-p2)| ≤ C*x^(-p2-e2+d)) (hone3 : ∀ x , 1 ≤ x → |P.real {ω | x < B ω}-c3*x^(-p3)| ≤ C*x^(-p3-e3+d)) (hjoint : ∀ u v , 1 ≤ u → 1 ≤ v →
      P.real {ω | u < A ω ∧ v < B ω} ≤ D*u^(-p2+ε)*v^(-p3+ε)) :
    ∀ x , 1 ≤ x → |P.real {ω | x < A ω+B ω}-(c2*x^(-p2)+c3*x^(-p3))| ≤
      ((1+2*H)*4^(T+1)+(2*C+D+2*((C+H*T)*2^(T+1))+2*D*2^T))*x^(-β+θ) := by
  have hT  := hp2.le.trans hp2T
  intro x hx
  have hx0 : 0 < x := by positivity
  have hpow : 0 ≤ x^(-β+θ) := Real.rpow_nonneg hx0.le _
  by_cases hx4 : 4 ≤ x
  · have hxt : 1 ≤ x-Real.sqrt x := by
      grind [sumtail_sqrt_shift_bounds]
    have hxhalf : 1 ≤ x/2 := by linarith
    have hxsqrt := (sumtail_sqrt_shift_bounds x hx4).1
    have he2x : |P.real _-c2*x^(-p2)| ≤ C*x^(-β+θ) :=
      (hone2 x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hC)
    have he3x : |P.real _-c3*x^(-p3)| ≤ C*x^(-β+θ) :=
      (hone3 x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hC)
    have hjx : P.real {ω | x < A ω ∧ x < B ω} ≤ D*x^(-β+θ) := by
      have hb := hjoint x x hx hx
      exact LE.le.trans (by linarith) (mul_le_mul_of_nonneg_left
     (show x^(-p2+ε)*x^(-p3+ε) ≤ x^(-β+θ) by
          rw [← Real.rpow_add (by positivity)]
          apply Real.rpow_le_rpow_of_exponent_le <;> grind) hD)
    have hj1 : P.real {ω | x/2 < A ω ∧ Real.sqrt x < B ω} ≤ D*2^T*x^(_+θ) := (LE.le.trans (by simp_all [mul_assoc]) (mul_le_mul_of_nonneg_left
                                                                  (sumtail_joint_half_sqrt_power (p := p2) (q := p3) (ε := ε) (β := β) (θ := θ) T x hT hp2T hε hx4 (by linarith) hβj2) hD)).trans_eq (by ring)
    have hj2 : P.real _ ≤ D*2^T*x^(_+θ) := (LE.le.trans (by
                                                                  convert  hjoint (Real.sqrt x) (x/2) hxsqrt hxhalf  using 1
                                                                  ring) (mul_le_mul_of_nonneg_left
                                                                  (sumtail_joint_half_sqrt_power (p := p3) (q := p2) (ε := ε) (β := β) (θ := θ) T x hT hp3T hε hx4 (by linarith) hβj3) hD)).trans_eq (by ring)
    have herr : |P.real {ω | x < A ω+B ω}-(c2*x^(-p2)+c3*x^(-p3))| ≤
        (2*C+D+2*((C+H*T)*2^(T+1))+2*D*2^T)*x^(-β+θ) := by
      apply abs_le.mpr
      constructor <;> nlinarith only [(two_mass_tail_sandwich (P := P) (A := A) (B := B) hB x hA0 hB0 (Real.sqrt x)).1, show P.real {ω | x < A ω+B ω} ≤ P.real {ω | x- Real.sqrt x  < A ω} + P.real {ω | x- Real.sqrt x  < B ω} + (P.real {ω | x/2 < A ω ∧  Real.sqrt x  < B ω} + P.real {ω |  Real.sqrt x  < A ω ∧ x/2 < B ω}) by
          let E₁ := {ω | x- Real.sqrt x  < A ω}
          let E₂ := {ω | x- Real.sqrt x  < B ω}
          let J₁ := {ω | x/2 < A ω ∧  Real.sqrt x  < B ω}
          let J₂ := {ω |  Real.sqrt x  < A ω ∧ x/2 < B ω}
          have hi : {ω | x < A ω+B ω} ⊆  E₁ ∪ E₂  ∪ (J₁ ∪ J₂) := by
            intro ω hω
            by_cases ha : x- Real.sqrt x  < A ω
            · exact Or.inl (Or.inl ha)
            by_cases hb : x- Real.sqrt x  < B ω
            · exact Or.inl (Or.inr hb)
            by_cases hx : x/2 < A ω
            · exact Or.inr (Or.inl ⟨hx,by dsimp at *; linarith⟩)
            · exact Or.inr (Or.inr ⟨by dsimp at *; linarith,by dsimp at *; linarith⟩)
          have hm := measureReal_mono hi (μ := P)
          have h1 := measureReal_union_le (μ := P) (E₁ ∪ E₂) (J₁ ∪ J₂)
          grind [measureReal_union_le] ,(abs_le.mp he2x).1,(abs_le.mp he3x).1,(abs_le.mp (sumtail_shifted_one_error (Ptail := fun t => P.real {ω | t < A ω}) (p := p2) (e := e2) (d := d) (θ := θ) (β := β) (C := C) (H := H) (c := c2) T x hp2T hd hdθ hC hH hx4 hp2 he2 hc2 hβe2 hβs2 (hone2 _ hxt))).2,(abs_le.mp (sumtail_shifted_one_error (Ptail := fun t => P.real {ω | t < B ω}) (p := p3) (e := e3) (d := d) (θ := θ) (β := β) (C := C) (H := H) (c := c3) T x hp3T hd hdθ hC hH hx4 hp3 he3 hc3 hβe3 hβs3 (hone3 _ hxt))).2,hjx,hj1,hj2,
        mul_nonneg (by positivity) hpow, mul_nonneg hC hpow, mul_nonneg hD hpow,
        mul_nonneg (show 0 ≤ (C+H*T)*2^(T+1) by positivity) hpow,
        mul_nonneg (show 0 ≤ D*2^T by positivity) hpow]
    exact herr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hpow)
  · calc
      _ ≤ 1+(H+H) := (abs_sub _ _).trans (add_le_add
(by simp [abs_of_nonneg measureReal_nonneg])
((abs_add_le _ _).trans (add_le_add (by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
        exact (mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg hx0.le _)).trans
          (by simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith only [hp2])) hH)) (by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
        exact (mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg hx0.le _)).trans
          (by simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith only [hp3])) hH)))))
      _ ≤ _ := LE.le.trans (by nlinarith only [ show 1 ≤ 4^(T+1)*x^(-β+θ) by
                                   have h4 : 0 < (4:ℝ)^(T+1) := Real.rpow_pos_of_pos (by norm_num) _
                                   have hr : _^(-(T+1)) ≤ x^(-β+θ) := (Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_not_ge hx4) (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
                                   exact Eq.trans_le (by rw [← Real.rpow_add (by norm_num)]; simp) (mul_le_mul_of_nonneg_left hr h4.le) ,hH]) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hpow)

omit hB hA0 hB0

include hγ hγ2 hX hM

/-- The sole hypothesis is the literal uniform one-insertion conclusion (the statement
`DOZZ.oneInsertion_tail_uniform`). The joint-tail inequality
`DOZZ.separatedSingularMass_joint_tail`, all localization and power estimates, and the common
reflection witness are supplied here. -/
theorem sumtail_twoInsertion_tail_sum_uniform_of_oneInsertion_tail {K2 K3 : Set ℂ} (hK2 : IsCompact K2) (hK3 : IsCompact K3) (hpos2 : ∀ z ∈ K2, 2 ≤ ‖z‖) (hpos3 : ∀ z ∈ K3, 2 ≤ ‖z‖) (hsep : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖) {A2 A3 : Set ℝ} (hA2 : IsCompact A2) (hA3 : IsCompact A3) (hα2 : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ) (hα3 : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ) {F2s F3s : ℂ → Set (ℂ → ℝ)} {radius supBound derivBound lowerBound : ℝ} (hF2 : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound) (hF3 : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound) (hone : ∀
    Kz (_hKz : IsCompact Kz) (_hz : ∀ z ∈ Kz, 2 ≤ ‖z‖)
    Kα (_hKα : IsCompact Kα)
    (_hα : ∀ α ∈ Kα, γ / 2 < α ∧ α < Q γ)
    Family radius supBound derivBound lowerBound
    (_hFamily : UniformPositiveC1Family Kz Family radius supBound derivBound lowerBound),
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α ∈ Kα, IsReflectionData P γ α (B α) Z) ∧
        ∀ η , 0 < η → (∀ α ∈ Kα, η < oneInsertionErrorCeiling γ α) →
          ∃ C , 0 ≤ C ∧
            ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ F ∈ Family z, ∀ x , 1 ≤ x →
              |(P {ω | ENNReal.ofReal x < localSingularMass M F z γ α ω}).toReal -
                oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z) *
                  Real.rpow x (-reflectionExponent γ α)| ≤
                C * Real.rpow x (-reflectionExponent γ α - η)) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α,  α ∈ A2 ∨ α ∈ A3  → IsReflectionData P γ α (B α) Z) ∧
        ∀ θ , 0 < θ → ∃ C , 0 ≤ C ∧
          ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
            ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ x , 1 ≤ x →
              |(P {ω | ENNReal.ofReal x <
                  localSingularMass M F2 z2 γ α2 ω + localSingularMass M F3 z3 γ α3 ω}).toReal -
                (oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z) *
                    Real.rpow x (-reflectionExponent γ α2) +
                  oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z) *
                    Real.rpow x (-reflectionExponent γ α3))| ≤
                C * Real.rpow x (-(twoInsertionTailCeiling γ α2 α3 - θ)) := by
  classical
  let _  := hX.1
  let Kz := K2 ∪ K3
  let Kα := A2 ∪ A3
  have hαK α (ha : α ∈ Kα) : γ/2 < α ∧ α < Q γ := by
    grind
  let Family (z : ℂ)  := {F | (z ∈ K2 ∧ F ∈ F2s z) ∨ (z ∈ K3 ∧ F ∈ F3s z)}
  have hzK (z : ℂ) (hz : z ∈ Kz) : 2 ≤ ‖z‖ := by
    grind
  obtain ⟨B,Z,hsource,hBall⟩ := exists_source_reflection_witness    γ hγ hγ2 hX hM
  have hBK α ha := hBall α (hαK α ha).2
  refine ⟨B,Z,hsource,fun α => hBK α,?_⟩
  intro θ hθ
  let d := θ/4
  have hd : 0 < d := by positivity
  obtain ⟨C,hC,hCb⟩ := (show ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ F ∈ Family z, ∀ x : ℝ, 1 ≤ x → |(P {ω | ENNReal.ofReal x < localSingularMass M F z γ α ω}).toReal - oneInsertionTailCoefficient γ α z (F z) _*x^(-reflectionExponent γ α)| ≤ C*x^(-reflectionExponent γ α-oneInsertionErrorCeiling γ α+d) by
      let err (α : ℝ) (s : ({q : ℂ × (ℂ → ℝ) // q.1 ∈ Kz ∧ q.2 ∈ Family q.1})) (x : ℝ) :=
        |(P {ω | ENNReal.ofReal x < localSingularMass M s.1.2 s.1.1 γ α ω}).toReal -
          oneInsertionTailCoefficient γ α s.1.1 (s.1.2 s.1.1) (reflectionBarR P γ α (B α) Z)*x^(-reflectionExponent γ α)|
      obtain ⟨C,hC,hCb⟩ := sumtail_uniform_variable_rate    (hA2.union hA3) _ (sumtail_one_error_continuousOn   hγ hαK) (fun α ha => residue_oneInsertionErrorCeiling_pos   hγ (hαK α ha).1 (hαK α ha).2) err (by
          intro L hL hLK η hη hηL
          obtain ⟨B',Z',_hsource,hB',happrox⟩ := hone Kz (hK2.union hK3) hzK L hL
            (fun α hαL => hαK α (hLK hαL)) Family radius supBound derivBound lowerBound (by
              refine ⟨hF2.1,hF2.2.1,hF2.2.2.1,hF2.2.2.2.1,?_⟩
              intro z _ F hF
              rcases hF with hF | hF
              · exact hF2.2.2.2.2 z hF.1 F hF.2
              · exact hF3.2.2.2.2 z hF.1 F hF.2)
          obtain ⟨C,hC,hCb⟩ := happrox η hη hηL
          refine ⟨C,hC,?_⟩
          intro α hαL s x hx
          have hb := hCb s.1.1 s.2.1 α hαL s.1.2 s.2.2 x hx
          rw [reflectionBarR_eq_of_isReflectionData       (hBK α (hLK hαL)) (hB' α hαL)] at hb
          assumption) hd
      refine ⟨C,hC,?_⟩
      intro z hzK α hαK F hF x hx
      exact hCb α hαK ⟨(z,F),hzK,hF⟩ x hx)
  let H := 1+C
  obtain ⟨m,hm,hmK⟩ := (hA2.union hA3).exists_forall_le' (show Continuous _ by unfold reflectionExponent; fun_prop).continuousOn
    fun α ha => (residue_critical_order_bounds  (α := α) hγ (hαK α ha).1 (hαK α ha).2).1
  let ε := min (θ/4) (m/2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεK α (ha : α ∈ Kα) : ε < reflectionExponent γ α := by
    grind
  obtain ⟨D,hD,hDb⟩ := separatedSingularMass_joint_tail                hγ hγ2 hX hM hK2 hK3 hsep hA2 hA3 hα2 hα3 hF2 hF3 hε (fun α ha => hεK α (Or.inl ha)) fun α ha => hεK α (Or.inr ha)
  let T : ℝ := 4/γ^2
  have hT : 0 ≤ T := by positivity
  refine ⟨(1+2*H)*4^(T+1)+(2*C+D+2*((C+H*T)*2^(T+1))+2*D*2^T),by positivity,?_⟩
  intro z2 hz2 z3 hz3 α2 hα2mem α3 hα3mem F2 hF2mem F3 hF3mem x hx
  let W2 := localSingularMass M F2 z2 γ α2
  let W3 := localSingularMass M F3 z3 γ α3
  let c2 := oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z)
  let c3 := oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z)
  have hf3 := hF3.2.2.2.2 z3 hz3 F3 hF3mem
  have hfin2 : ∀ᵐ ω ∂P, W2 ω ≠ ⊤ := sumtail_localMass_ae_finite      hγ2 hγ hX hM F2 z2 supBound (hα2 α2 hα2mem) fun x => ((hF2.2.2.2.2 z2 hz2 F2 hF2mem).2.1 x).2
  have hfin3 : ∀ᵐ ω ∂P, W3 ω ≠ ⊤ := sumtail_localMass_ae_finite      hγ2 hγ hX hM F3 z3 supBound (hα3 α3 hα3mem) (fun x => (hf3.2.1 x).2)
  have hone2 t (ht : 1 ≤ t) :
      |P.real {ω | t < (W2 ω).toReal}-c2*t^(-reflectionExponent γ α2)| ≤
        C*t^(-reflectionExponent γ α2-oneInsertionErrorCeiling γ α2+d) := by
    have hb := hCb z2 (Or.inl hz2) α2 (Or.inl hα2mem) F2 (Or.inl ⟨hz2,hF2mem⟩) t ht
    change |P.real {ω | _ < W2 ω}-c2*_| ≤ _ at hb
    rw [sumtail_extended_event_eq_real (P := P) (W := W2) t hfin2 (by linarith only [ht])] at hb
    assumption
  have hone3 t (ht : 1 ≤ t) :
      |P.real {ω | t < (W3 ω).toReal}-c3*t^(-reflectionExponent γ α3)| ≤
        C*t^(-reflectionExponent γ α3-oneInsertionErrorCeiling γ α3+d) := by
    have hb := hCb z3 (Or.inr hz3) α3 (Or.inr hα3mem) F3 (Or.inr ⟨hz3,hF3mem⟩) t ht
    change |P.real {ω | _ < W3 ω}-c3*_| ≤ _ at hb
    rw [sumtail_extended_event_eq_real (P := P) (W := W3) t hfin3 (by linarith only [ht])] at hb
    exact hb
  have hcoeff (c p e : ℝ) (W : Ω → ℝ≥0∞)
      (hb : |P.real {ω | 1 < (W ω).toReal}-c*1^(-p)| ≤ C*1^(-p-e+d)) : |c| ≤ H := by
    simp only [Real.one_rpow,mul_one] at hb
    have hh := abs_le.mp hb
    dsimp [H]
    apply abs_le.mpr
    constructor <;> linarith only [hh.1,hh.2,(measureReal_nonneg : 0 ≤ P.real {ω | 1 < (W ω).toReal}),(measureReal_le_one : P.real {ω | 1 < (W ω).toReal} ≤ 1)]
  have hjoint u v (hu : 1 ≤ u) (hv : 1 ≤ v) :
      P.real {ω | u < (W2 ω).toReal ∧ v < (W3 ω).toReal} ≤
        D*u^(-reflectionExponent γ α2+ε)*v^(-reflectionExponent γ α3+ε) := by
    have hb := hDb z2 hz2 z3 hz3 α2 hα2mem α3 hα3mem F2 hF2mem F3 hF3mem u v hu hv
    change P.real {ω | _ < W2 ω ∧ _ < W3 ω} ≤ _ at hb
    rw [show P.real _ = P.real {ω | u < (W2 ω).toReal ∧ v < (W3 ω).toReal} by
        apply congrArg ENNReal.toReal
        apply measure_congr
        filter_upwards [hfin2,hfin3] with ω h2 h3
        exact propext (and_congr (ENNReal.ofReal_lt_iff_lt_toReal (by linarith only [hu]) h2)
          (ENNReal.ofReal_lt_iff_lt_toReal (by linarith only [hv]) h3))] at hb
    grind [Real.rpow_eq_pow]
  obtain ⟨hp2,hp2T⟩ := residue_critical_order_bounds   hγ (hα2 α2 hα2mem).1 (hα2 α2 hα2mem).2
  obtain ⟨hp3,hp3T⟩ := residue_critical_order_bounds   hγ (hα3 α3 hα3mem).1 (hα3 α3 hα3mem).2
  obtain ⟨hb2,hb3,hs2,hs3,hj2,hj3⟩ := sumtail_ceiling_bounds  α2 α3
  have hb := sumtail_real_sum_error   (B := fun ω => (W3 ω).toReal) (d := d) (ε := ε) (β := twoInsertionTailCeiling γ α2 α3) (θ := θ) (C := C) (H := H) (D := D) (c2 := c2) (c3 := c3) T (ENNReal.measurable_toReal.comp_aemeasurable (localSingularMass_aemeasurable      z3 hX hγ hγ2 hM hf3.1 α3)) (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hd.le (by grind) hε.le hC (by positivity) hp2 hp3 hp2T.le hp3T.le (sumtail_one_error_lt_one (γ := γ) (α := α2) hγ (hα2 α2 hα2mem).1 (hα2 α2 hα2mem).2).le (sumtail_one_error_lt_one (γ := γ) (α := α3) hγ (hα3 α3 hα3mem).1 (hα3 α3 hα3mem).2).le (by grind) hD (hcoeff c2 _ _ W2 (hone2 1 le_rfl)) (hcoeff c3 _ _ W3 (hone3 1 le_rfl)) hb2 hb3 hs2 hs3 hj2 hj3 hone2 hone3 hjoint x hx
  rw [← show P.real {ω | ENNReal.ofReal x < W2 ω+W3 ω} = P.real {ω | x < (W2 ω).toReal+(W3 ω).toReal} by
      rw [sumtail_extended_event_eq_real (P := P) x (by simp_all) (by linarith only [hx])]
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [hfin2,hfin3] with ω h2 h3
      rw [ENNReal.toReal_add h2 h3]] at hb
  simpa only [W2,W3,c2,c3,Measure.real,Real.rpow_eq_pow,show -(twoInsertionTailCeiling γ α2 α3-θ) = -twoInsertionTailCeiling γ α2 α3+θ by ring] using hb

end DOZZ.Proofs
