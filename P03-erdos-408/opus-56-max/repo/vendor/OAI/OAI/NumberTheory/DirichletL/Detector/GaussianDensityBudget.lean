module

public import OAI.NumberTheory.DirichletL.Detector.GaussianTuple

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

variable (V : SchwartzMap ℝ ℂ) (hV : HasCompactSupport (V:ℝ→ℂ)) (J : ℕ)

section
variable (R : ℝ)

def gaussianJointMoment  :=
  ∫t : ℝ,(1+‖t‖)^J*‖gaussianJointDensity V hV R t‖

lemma gaussianJointMoment_nonneg : 0≤gaussianJointMoment V hV J R := by
  apply integral_nonneg
  intro t
  positivity

end

lemma gaussianJointMoment_power_bound (A : ℝ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→gaussianJointMoment V hV J R≤C*R^(-A) := by
  obtain ⟨L,hL,hbox⟩ := hV.isBounded.exists_pos_norm_le
  exact gaussianLogWindow_fourier_moment V hV L hL.le (by
      intro s hs
      simpa  using hbox s (subset_tsupport V hs)) A J

theorem gaussianJointMoment_summed (s : ℝ) (hs : 0<s) :
    ∃C,0<C ∧ ∀Z,0<Z→
      Summable (fun j =>(2 ^j)^s*gaussianJointMoment V hV J (2 ^j/Z)) ∧
      ∑'j : ℕ,(2 ^j)^s*gaussianJointMoment V hV J (2 ^j/Z) ≤C*Z^s := by
  obtain ⟨N,hN⟩ := exists_nat_gt s
  obtain ⟨B,hB,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→gaussianJointMoment V hV J R≤C/(1+R)^N by
      obtain ⟨B,hB,hzero⟩ := gaussianJointMoment_power_bound V hV J 0
      obtain ⟨C,hC,hdecay⟩ := gaussianJointMoment_power_bound V hV J _
      refine ⟨(B+C)*2^N,by positivity,?_⟩
      intro R hR
      have hden : 0<(1+R)^N := by positivity
      by_cases hr1 : R≤1
      · have hh := hzero R hR
        simp only [neg_zero,Real.rpow_zero,mul_one] at hh
        apply hh.trans
        apply (le_div_iff₀ hden).mpr
        have hp : (1+R)^N≤(2:ℝ)^N := pow_le_pow_left₀ (by linarith) (by linarith) _
        nlinarith
      · have hh := hdecay R hR
        rw [Real.rpow_neg hR.le,Real.rpow_natCast] at hh
        apply hh.trans
        apply (le_div_iff₀ hden).mpr
        have hm := mul_le_mul_of_nonneg_left (show (1+R)^N≤(2*R)^N from pow_le_pow_left₀ (by linarith) (by linarith) _) (show 0≤C*(R^N)⁻¹ by positivity)
        rw [mul_pow] at hm
        have hn : R^N≠0 := by positivity
        have he : C*(R^N)⁻¹ *((2:ℝ)^N*R^N)=C*(2:ℝ)^N := by field_simp
        rw [he] at hm
        exact hm.trans (by nlinarith [mul_nonneg hB.le (pow_nonneg (by norm_num : (0:ℝ)≤2) N)])
  obtain ⟨C,hC,hkernel⟩ := CompletedDyadic.kernel_sum_bound s (N:ℝ) hs hN
  refine ⟨B*C,by positivity,?_⟩
  intro Z hZ
  obtain ⟨hks,hkt⟩ := hkernel Z⁻¹ (inv_pos.mpr hZ)
  have hb (j : ℕ) : ((2:ℝ)^j)^s*gaussianJointMoment V hV J ((2:ℝ)^j/Z)≤
      B*CompletedDyadic.kernelTerm Z⁻¹ s (N:ℝ) j := by
    simpa only [CompletedDyadic.kernelTerm,Real.rpow_natCast,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left (hbound ((2:ℝ)^j/Z) (div_pos (by positivity) hZ))
          (Real.rpow_nonneg (by positivity : (0:ℝ)≤2^j) s)
  have hnon (j : ℕ) : 0≤(2^j)^s*gaussianJointMoment V hV J (2^j/Z) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) s) (gaussianJointMoment_nonneg V hV J _)
  have hsum := Summable.of_nonneg_of_le hnon hb (hks.mul_left B)
  refine ⟨hsum,?_⟩
  calc
    _ ≤ _ := hsum.tsum_le_tsum hb (hks.mul_left B)
    _ = _ := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hkt hB.le
    _ = _ := by rw [Real.inv_rpow hZ.le,Real.rpow_neg hZ.le,inv_inv]; ring
