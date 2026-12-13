module
public import LaterPairs.PairPhysicalExcess
public import MathCollab.Density.Stronger.Fourth.FourthMoment
public import MathCollab.Density.Stronger.DyadicMoment
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Sampling critical zeta at arbitrary differences

Use both signs here, since we now sample around zero as well as throughout
the dyadic slab. After clipping the critical-line norm, the remainder has
small mass on *any* unit-separated set, independently of its cardinality.
-/
@[expose] public section
noncomputable section
set_option maxHeartbeats 2500000
open MathCollab.Density MathCollab.Density.Stronger
open Filter MeasureTheory
open scoped ContDiff ComplexConjugate
namespace Montgomery.RationalMoment.RightDetector
open Set TaoTrudgianYang2025

private lemma excess_symm {x : ℝ} (hx : 0 ≤ x) (v : ℝ) :
    (∫ t in Icc (-x) x, criticalExcess v t) = 2 * ∫ t in Icc 0 x, criticalExcess v t := by
  have he (t : ℝ) : criticalExcess v (-t) = criticalExcess v t := by
    have h : ((1/2:ℝ):ℂ)+((-t:ℝ):ℂ)*Complex.I = conj (((1/2:ℝ):ℂ)+(t:ℂ)*Complex.I) := by simp [map_ofNat]
    rw [criticalExcess,zetaMomentCriticalNorm,h,riemannZeta_conj,Complex.norm_conj]; rfl
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (criticalExcess v)
  simp only [he,neg_zero] at h
  have hi := (criticalExcess_continuous v).intervalIntegrable (μ := volume)
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hx), ← intervalIntegral.integral_of_le hx,
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 x),← h,two_mul]

def Mass (q d η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    (∫ t in Icc 0 (3*T),criticalExcess (T^q) t) ≤ C*T^η*T^(q+d)

theorem fourth_mass {η : ℝ} (q : ℝ) (hη : 0 < η) : Mass q (1-4*q) η := by
  obtain ⟨B,H,hB,hf⟩ := Fourth.zeta_fourth_dyadic η hη
  have hc := continuous_zetaMomentCriticalNorm.pow 4
  obtain ⟨C,hC,h⟩ := integral_zero_le_of_dyadic (fun t => zetaMomentCriticalNorm t^4) hc
    (fun t => by positivity) (show 1 ≤ 1+η by linarith) (le_max_left 1 H) hB
    (fun x hx => hf x ((le_max_right _ _).trans hx) (by linarith [le_max_left (1:ℝ) H]))
  refine ⟨C*3^(1+η),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 H)] with T ht
  have hp : 0 < T := by linarith [le_max_left (1:ℝ) H]
  have hv := Real.rpow_pos_of_pos hp q
  apply le_of_mul_le_mul_right _ (show 0 < (T^q)^3 by positivity)
  rw [← MeasureTheory.integral_mul_const]
  have hb := h (3*T) (by linarith)
  rw [intervalIntegral.integral_of_le (by positivity),← integral_Icc_eq_integral_Ioc] at hb
  refine (setIntegral_mono_on (((criticalExcess_continuous _).mul continuous_const).continuousOn.integrableOn_compact
    isCompact_Icc) (hc.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc ?_).trans
      (hb.trans_eq ?_)
  · intro t _
    let Z := zetaMomentCriticalNorm t
    change criticalExcess (T^q) t * (T^q)^3 ≤ Z^4
    by_cases hz : Z ≤ T^q
    · rw [criticalExcess,max_eq_right (sub_nonpos.mpr hz),zero_mul]; positivity
    have hZ := hv.trans (lt_of_not_ge hz)
    calc
      _ ≤ Z*Z^3 := mul_le_mul (max_le (by unfold Z; linarith) hZ.le)
        (by gcongr; linarith) (by positivity) hZ.le
      _ = _ := by ring
  · rw [Real.mul_rpow (by norm_num) hp.le,← Real.rpow_mul_natCast hp.le,← mul_assoc,
      mul_assoc (_*3^_),mul_assoc (_*3^_),← Real.rpow_add hp,← Real.rpow_add hp]
    push_cast; congr 2; ring

theorem pair_mass {k l q d η : ℝ} (pair : ExponentPair k l) (hk : 0 < k)
    (hη : 0 < η) (hq : 1/8+2*η ≤ q) (hd : 1-6*q ≤ d)
    (hd' : 1+l/k-(4+(2+4*l)/k)*q ≤ d) :
    Mass q d η := by
  obtain ⟨C,hC,htail⟩ := pair.critical_physical_excess_general hk hη hη
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [htail,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop ((3:ℝ)^(1/8+η))] with T ht hT h3
  have hp : 0 < T := by linarith
  let v := T^q
  have h3v : (3*T)^(1/8+η) ≤ v := by
    rw [Real.mul_rpow (by norm_num) hp.le]
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have h1 : T*v^(-5:ℝ) ≤ T^(q+d) := by
    unfold v
    rw [← Real.rpow_mul hp.le]
    convert Real.rpow_le_rpow_of_exponent_le hT (show 1+q*(-5) ≤ q+d by linarith) using 1
    rw [Real.rpow_add hp,Real.rpow_one]
  have h2 : T^(1+l/k)*v^(-3-(2+4*l)/k) ≤ T^(q+d) := by
    unfold v
    rw [← Real.rpow_mul hp.le,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  refine (ht v (by unfold v; positivity) h3v).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ C*T^η)]

/-- A simultaneous envelope for the critical mean, with power losses absorbed. -/
theorem sample_critical {q d η : ℝ} (hη : 0 < η) (hq : 0 ≤ q) (tail : Mass q d η) :
    ∀ᶠ T : ℝ in atTop, ∃ f : ℝ → ℝ,
      (∀ u, |u| ≤ 2*T → weightedCriticalMean 128 u ≤ T^(q+η)+f u) ∧
      (∀ u, f u ≤ T^(17/100:ℝ)) ∧
      (∀ U : Finset ℝ, oneSeparated U → (∑ u ∈ U, f u) ≤ T^(q+d+2*η)) := by
  obtain ⟨C,hC,htail⟩ := tail
  filter_upwards [htail,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (13*Real.pi),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (2*separationMass*C),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/600)).eventually_ge_atTop
      (Real.pi*(2:ℝ)^(1/6+1/600:ℝ)),
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually
      (zetaMomentCriticalNorm_eventually_lt_slab_power (by norm_num : (0:ℝ)<1/600))]
      with T ht hT hc h4 hπ hz
  have hp : 0 < T := by linarith
  let v := T^q
  let J := Icc (-(3*T)) (3*T)
  have hv : 1 ≤ v := Real.one_le_rpow hT (by linarith)
  have hv0 : 0 < v := by linarith
  have hi : IntegrableOn (criticalExcess v) J :=
    (criticalExcess_continuous v).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨fun u => ∫ t in J, momentDecay 128 (t-u)*criticalExcess v t, ?_, ?_, ?_⟩
  · intro u hu
    have hgap (t) (ht : t ∉ J) : T ≤ |t-u| := by
      rcases not_and_or.mp ht with ht|ht
      · linarith [(abs_le.mp hu).1,neg_le_abs (t-u)]
      · linarith [(abs_le.mp hu).2,le_abs_self (t-u)]
    refine (weightedCriticalMean_le_threshold_excess hT (by linarith [le_self_pow₀ hT (by decide : (4:ℕ) ≠ 0)]) hgap hv0.le).trans ?_
    rw [add_right_comm,Real.rpow_add hp]
    apply add_le_add_left
    have hh := Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num : (-122:ℝ) ≤ 0)
    change Real.pi*v+_ ≤ v*T^η
    nlinarith only [mul_le_mul_of_nonneg_right hh Real.pi_pos.le,
      mul_le_mul_of_nonneg_right hv Real.pi_pos.le,mul_le_mul_of_nonneg_left hc hv0.le]
  · intro u
    let L := (2*T)^(1/6+1/600:ℝ)
    have hL : 0 ≤ L := by unfold L; positivity
    have hw := (integrable_momentDecay (by norm_num : 2 ≤ 128)).comp_sub_right u
    calc
      _ ≤ ∫ t in J, momentDecay 128 (t-u)*L := by
        apply setIntegral_mono_on (integrable_momentDecay_mul hi 128 u) (hw.mul_const _).integrableOn
          measurableSet_Icc
        intro t ht
        apply mul_le_mul_of_nonneg_left _ (momentDecay_pos _ _).le
        have hh : zetaMomentCriticalNorm t < L := hz t (abs_le.mpr
          ⟨by change -(2*(2*T)) ≤ t; linarith [ht.1],by change t ≤ 2*(2*T); linarith [ht.2]⟩)
        exact max_le (by linarith) hL
      _ ≤ ∫ t : ℝ, momentDecay 128 (t-u)*L :=
        setIntegral_le_integral (hw.mul_const _) (Eventually.of_forall fun t =>
          mul_nonneg (momentDecay_pos _ _).le hL)
      _ ≤ Real.pi*L := by
        rw [integral_mul_const,integral_sub_right_eq_self]
        exact mul_le_mul_of_nonneg_right (momentDecay_mass_bounds (by norm_num)).2 hL
      _ ≤ T^(17/100:ℝ) := by
        rw [show (17:ℝ)/100 = 1/600+(1/6+1/600) by norm_num,Real.rpow_add hp]
        unfold L
        rw [Real.mul_rpow (by norm_num) hp.le,← mul_assoc]
        gcongr
  · intro U hU
    refine (separated_momentDecay_integral_le hi (criticalExcess_nonneg v)
      (by norm_num : 2 ≤ 128) hU).trans ?_
    have hs := separationMass_nonneg
    unfold J
    rw [excess_symm (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num)) hs).trans ?_
    convert mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ T^η*T^(q+d)) using 1
    · ring
    · rw [← Real.rpow_add hp,← Real.rpow_add hp]; congr 1; ring

end Montgomery.RationalMoment.RightDetector
