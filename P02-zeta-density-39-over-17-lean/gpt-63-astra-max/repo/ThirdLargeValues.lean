module
public import ThirdAbsorption
public import GeneralAdditiveEnergy
public import GeneralCubicLargeValues
public import ExtendedHB.Detector.Lower

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

theorem third_lower_large_values {σ a p : ℝ} (hw : ThirdWindow σ a p) :
    RightDetector.LowerPoly σ a p := by
  intro δ hδ
  obtain ⟨A,hA,hc⟩ := finite_cubic_large_value_general MathCollab.Density.comparisonCutoff
    (K:=4) (by norm_num) hδ
  obtain ⟨B,hB,he⟩ := discrete_energy_adjacent_unrestricted hδ
  refine ⟨1+A*(6+4*B),by positivity,?_⟩
  intro T x hT hn2 hlo hhi b hb W hloc hsep hlarge
  have ht : 1 ≤ T := by linarith
  have htp : 0 < T := by linarith
  let N := T^x
  have hn : 0 < N := by unfold N; positivity
  let l := thirdAmplifierExponent σ p x
  let L := T^l
  obtain ⟨hb0,hb1,hb5,hb9,hb3,hb4,hb6,hb7,hb8⟩ := hw.budgets x hlo hhi
  have hxl : x ≤ l := le_max_left _ _
  have hll : 5/6 ≤ l := (le_max_left _ _).trans (le_max_right _ _)
  have hbl : 2+(4-6*σ)*x-3*p/2 ≤ l := (le_max_right _ _).trans (le_max_right _ _)
  have hnl : N ≤ L := Real.rpow_le_rpow_of_exponent_le ht hxl
  have hlt : L ≤ T := Real.rpow_le_self_of_one_le ht hb0
  have hnt : N ≤ T := hnl.trans hlt
  have hlp : 0 < L := hn.trans_le hnl
  let V := T^(x*σ-2*δ)
  have hv : 0 < V := by unfold V; positivity
  have hp : 0 < T^p := by positivity
  by_cases hr : (W.card:ℝ) ≤ T^p
  · refine hr.trans ((Real.rpow_le_rpow_of_exponent_le ht (by linarith : p ≤ p+18*δ)).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  have hrs : T^p ≤ (W.card:ℝ) := (lt_of_not_ge hr).le
  have henergy := he T T N (by linarith) hn hnt b W V hb hv hlarge hloc hsep
  have hcubic := hc T T N L hT (by unfold N;linarith) hnl
    (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hlt b hb W V hv.le hloc hlarge hsep
  norm_num [adjacentCenteredBudget] at hcubic
  rw [mul_add,mul_add] at hcubic
  have hcubic' : (W.card:ℝ)^3*(V)^6 ≤ A*T^δ*((N*L)^3+
        (N^4*T^2/L)*(W.card:ℝ)*Real.sqrt (W.card:ℝ)+
        N^4*T*Real.sqrt (W.card:ℝ)*Real.sqrt (discreteAdditiveEnergy W:ℝ)+
        N^4*L*(W.card:ℝ)^2+N^4*T*(W.card:ℝ)^((7:ℝ)/4)+
        N^4*L*T^((1:ℝ)/8)*(W.card:ℝ)^((71:ℝ)/40)) := by
      convert hcubic using 1 <;> ring_nf
  calc
    _ ≤ A*(6+4*B)*(T^δ)^2*T^(16*δ)*T^p := by
      refine third_scalar_absorption hn hlp htp hv hp hrs
        (Real.one_le_rpow ht (by positivity)) (Real.one_le_rpow ht hδ.le) hA.le hB.le
        (Nat.cast_nonneg (discreteAdditiveEnergy W)) henergy hcubic' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals
        simp only [N,L,V,← Real.rpow_mul_natCast htp.le,← Real.rpow_ofNat T 2,
          ← Real.rpow_ofNat T 3,← Real.rpow_mul htp.le,← Real.rpow_add htp,
          ← Real.rpow_sub htp,← Real.rpow_add_one htp.ne',Nat.cast_ofNat]
        apply Real.rpow_le_rpow_of_exponent_le ht
        linarith only [hδ,hb1,hbl,hb3,hb4,hb5,hb6,hb7,hb8,hb9]
    _ = A*(6+4*B)*T^(p+18*δ) := by
      rw [← Real.rpow_mul_natCast htp.le,mul_assoc,mul_assoc,← Real.rpow_add htp,← Real.rpow_add htp]
      push_cast; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Montgomery.RationalMoment
