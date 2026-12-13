module
public import MathCollab.Density.Stronger.WeightedTwelfth

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment.RightDetector
open MathCollab.Density.Stronger MathCollab.Density

/-- The literal positive excess of the actual critical-line zeta norm. -/
def criticalExcess (v t : ℝ) : ℝ := max (zetaMomentCriticalNorm t-v) 0

theorem criticalExcess_nonneg (v t : ℝ) : 0 ≤ criticalExcess v t := le_max_right _ _

theorem criticalExcess_continuous (v : ℝ) : Continuous (criticalExcess v) :=
  (continuous_zetaMomentCriticalNorm.sub continuous_const).max continuous_const

theorem critical_norm_le_threshold_add_excess (v t : ℝ) :
    zetaMomentCriticalNorm t ≤ v+criticalExcess v t := by
  have h := le_max_left (zetaMomentCriticalNorm t-v) 0
  dsimp only [criticalExcess]
  linarith

theorem integrable_translated_critical_mean (u : ℝ) :
    Integrable (fun t : ℝ => momentDecay 128 (t-u)*zetaMomentCriticalNorm t) := by
  have hh := (integrable_weightedCriticalMean 128 (by norm_num) u).comp_sub_right u
  simpa [momentDecay,zetaMomentCriticalNorm,div_eq_mul_inv,mul_comm] using hh

theorem weightedCriticalMean_eq_translated (u : ℝ) :
    weightedCriticalMean 128 u =
      ∫ t : ℝ, momentDecay 128 (t-u)*zetaMomentCriticalNorm t := by
  unfold weightedCriticalMean
  have hh := integral_sub_right_eq_self (μ := volume)
    (f := fun t : ℝ => ‖riemannZeta ((1/2 : ℂ)+((u+t : ℝ):ℂ)*Complex.I)‖/(1+|t|)^128) u
  simpa [momentDecay,zetaMomentCriticalNorm,div_eq_mul_inv,mul_comm] using hh.symm

/-- Actual first-moment far tail, independent of any zeta moment theorem. -/
theorem weightedCriticalMean_tail_pointwise {T u t a b : ℝ}
    (hT : 1 ≤ T) (hu : |u| ≤ 2*T^4) (hd : ∀ t ∉ Icc a b, T ≤ |t-u|) (ht : t ∉ Icc a b) :
    momentDecay 128 (t-u)*zetaMomentCriticalNorm t ≤
      12*T^(-122 : ℝ)*momentDecay 2 (t-u) := by
  have hgap := hd _ ht
  have htnorm := abs_add_le (t-u) u
  rw [sub_add_cancel] at htnorm
  have hTp : 0 < T := by linarith
  have hz : zetaMomentCriticalNorm t ≤ 12*(1+|t-u|)^4 := by
    have hh := zetaMomentCriticalNorm_le_linear t
    have h1 : T^4 ≤ (1+|t-u|)^4 := by gcongr;linarith
    linarith [le_self_pow₀ (by linarith [abs_nonneg (t-u)] : 1 ≤ 1+|t-u|) (by decide : (4:ℕ) ≠ 0)]
  have hpow : T^122 ≤ (1+|t-u|)^122 := pow_le_pow_left₀ hTp.le (by linarith) _
  calc
    _ = zetaMomentCriticalNorm t/(1+|t-u|)^128 := by unfold momentDecay; ring
    _ ≤ (12*(1+|t-u|)^4)/(1+|t-u|)^128 :=
      div_le_div_of_nonneg_right hz (by positivity)
    _ = 12/((1+|t-u|)^122*(1+|t-u|)^2) := by field_simp
    _ ≤ 12/(T^122*(1+|t-u|)^2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by
      rw [Real.rpow_neg hTp.le,show (122:ℝ)=((122:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      unfold momentDecay
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

theorem weightedCriticalMean_physical_tail {T u a b : ℝ} (hT : 1 ≤ T)
    (hu : |u| ≤ 2*T^4) (hd : ∀ t ∉ Icc a b, T ≤ |t-u|) :
    (∫ t in (Icc a b)ᶜ, momentDecay 128 (t-u)*zetaMomentCriticalNorm t) ≤
      12*T^(-122 : ℝ)*Real.pi := by
  have hi := integrable_translated_critical_mean u
  have hw : Integrable (fun t : ℝ => momentDecay 2 (t-u)) :=
    (integrable_momentDecay (by norm_num : 2 ≤ 2)).comp_sub_right u
  let C : ℝ := 12*T^(-122 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∫ t in (Icc a b)ᶜ, C*momentDecay 2 (t-u) := by
      apply setIntegral_mono_on hi.integrableOn (hw.const_mul C).integrableOn measurableSet_Icc.compl
      intro t ht
      exact weightedCriticalMean_tail_pointwise hT hu hd ht
    _ ≤ ∫ t : ℝ, C*momentDecay 2 (t-u) :=
      setIntegral_le_integral (hw.const_mul C) (Eventually.of_forall (fun t =>
        mul_nonneg hC (momentDecay_pos 2 (t-u)).le))
    _ = C*∫ t : ℝ, momentDecay 2 t := by
      rw [integral_const_mul,integral_sub_right_eq_self]
    _ ≤ C*Real.pi := mul_le_mul_of_nonneg_left (momentDecay_mass_bounds (by norm_num : 2 ≤ 2)).2 hC

/-- A literal truncation of each actual weighted zeta mean. -/
theorem weightedCriticalMean_le_threshold_excess {T u v a b : ℝ}
    (hT : 1 ≤ T) (hu : |u| ≤ 2*T^4) (hd : ∀ t ∉ Icc a b, T ≤ |t-u|) (hv : 0 ≤ v) :
    weightedCriticalMean 128 u ≤ Real.pi*v+
      (∫ t in Icc a b,momentDecay 128 (t-u)*criticalExcess v t)+
        12*T^(-122 : ℝ)*Real.pi := by
  have hw : Integrable (fun t : ℝ => momentDecay 128 (t-u)) :=
    (integrable_momentDecay (by norm_num : 2 ≤ 128)).comp_sub_right u
  have he : IntegrableOn (criticalExcess v) (Icc a b) :=
    (criticalExcess_continuous v).continuousOn.integrableOn_compact isCompact_Icc
  have hew : IntegrableOn (fun t => momentDecay 128 (t-u)*criticalExcess v t) (Icc a b) :=
    integrable_momentDecay_mul he 128 u
  have hi := integrable_translated_critical_mean u
  have hb : (∫ t in Icc a b,momentDecay 128 (t-u)*zetaMomentCriticalNorm t) ≤
      Real.pi*v+(∫ t in Icc a b,momentDecay 128 (t-u)*criticalExcess v t) := by
    calc
      _ ≤ ∫ t in Icc a b,momentDecay 128 (t-u)*v+
          momentDecay 128 (t-u)*criticalExcess v t := by
        apply setIntegral_mono_on hi.integrableOn ((hw.mul_const v).integrableOn.add hew) measurableSet_Icc
        intro t _
        have hh := mul_le_mul_of_nonneg_left (critical_norm_le_threshold_add_excess v t)
          (momentDecay_pos 128 (t-u)).le
        simpa only [Pi.add_apply,mul_add] using hh
      _ = (∫ t in Icc a b,momentDecay 128 (t-u))*v+
          (∫ t in Icc a b,momentDecay 128 (t-u)*criticalExcess v t) := by
        rw [integral_add (hw.mul_const v).integrableOn hew,integral_mul_const]
      _ ≤ Real.pi*v+_ := by
        have hm : (∫ t in Icc a b,momentDecay 128 (t-u)) ≤ Real.pi := by
          apply (setIntegral_le_integral hw (Eventually.of_forall (fun t => (momentDecay_pos _ _).le))).trans
          rw [integral_sub_right_eq_self]
          exact (momentDecay_mass_bounds (by norm_num : 2 ≤ 128)).2
        exact add_le_add (mul_le_mul_of_nonneg_right hm hv) le_rfl
  rw [weightedCriticalMean_eq_translated,
    ← integral_add_compl measurableSet_Icc hi]
  exact (add_le_add hb (weightedCriticalMean_physical_tail hT hu hd)).trans_eq (by ring)

end Montgomery.RationalMoment.RightDetector
