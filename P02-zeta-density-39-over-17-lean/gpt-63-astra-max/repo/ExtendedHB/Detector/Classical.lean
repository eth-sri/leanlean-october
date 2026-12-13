module
public import LaterPairs.PhysicalSharpActualDensity
public import LaterPairs.Native.ClassicalSecondDerivativePair
public import MathCollab.Density.LargeValues

@[expose] public section
noncomputable section
open Montgomery.RationalMoment.RightDetector TaoTrudgianYang2025 Filter
namespace MathCollab.Density.Stronger

/-- The classical `3/(2σ)` curve uses the same detector, with the
second derivative pair and the two-term large-values estimate. -/
theorem stronger_density_bound_native {σ ε : ℝ} (hs : 3/4 < σ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(3*(1-σ)/(2*σ)+ε) := by
  by_cases hu : σ < 1
  swap
  · refine ⟨1,one_pos,?_⟩
    intro T ht
    have h : zetaZeroFinset σ (-T) T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro ρ hρ
      have hh := mem_zetaZeroFinset.mp hρ
      linarith [hh.1.2.2,hh.2.1]
    simp [zetaDensityCount,zetaSlabCount,h]; positivity
  let a := 1/(2*σ)
  have ha : 0 < a := one_div_pos.mpr (by linarith)
  have ha' : a*(2*σ) = 1 := one_div_mul_cancel (by linarith)
  have := mul_lt_mul_of_pos_left hs ha
  have := mul_lt_mul_of_pos_left hu ha
  have hw : PhysicalDetectorWindow σ a := ⟨hs,hu,ha,by linarith,by linarith⟩
  rw [show 3*(1-σ)/(2*σ) = 3*a*(1-σ) by unfold a; ring]
  refine Physical.density_of_pair_window exponentPair_half_half (by norm_num) hw (m := 9)
    (by norm_num) ?_ (by linarith) (by linarith) he
  intro η hη _ hη' hg
  obtain ⟨C,hC,h⟩ := large_values (show 0 < η/4 by positivity) hη
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht N hlo hhi b hb W hW hw hg'
  have hT : 1 < T := by linarith
  have hp : 0 < T := by linarith
  have hn : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hlo
  let x := Real.logb T N
  have hid : (N:ℝ) = T^x := (Real.rpow_logb hp (by linarith) hn).symm
  have hroot := (Real.rpow_le_rpow_of_exponent_le hT.le (show 1/3 ≤ a by linarith)).trans hlo
  have hnt := hhi.trans (Real.rpow_le_self_of_one_le hT.le (by linarith))
  rw [hid, Real.rpow_le_rpow_left_iff hT] at hlo hhi
  have hv : (N:ℝ)^(3/4+η/4) ≤ (N:ℝ)^σ*T^(-2*η) := by
    rw [hid,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hT.le
    linarith [mul_le_mul_of_nonneg_right hlo (show 0 ≤ 4*σ-3 by linarith),
      mul_le_mul_of_nonneg_right (show x ≤ 1 by linarith) hη.le]
  refine (h T _ N b W ht (by exact_mod_cast hn) (by positivity) hroot hnt hv
    (fun n _ => hb n) ⟨T,hW⟩ hw hg').trans ?_
  have := mul_le_mul_of_nonneg_right hlo (show 0 ≤ 4*σ-3 by linarith)
  have := mul_le_mul_of_nonneg_right hhi (sub_pos.mpr hu).le
  have := mul_pos (show 0 < σ by linarith) hη
  rw [hid,Real.sqrt_eq_rpow,mul_add,show 2*C = C+C by ring,add_mul]
  apply add_le_add <;> simp only [mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul hp.le,
    ← Real.rpow_add hp,← Real.rpow_sub hp,Nat.cast_ofNat] <;> gcongr _ * T ^ ?_ <;> linarith
end MathCollab.Density.Stronger
