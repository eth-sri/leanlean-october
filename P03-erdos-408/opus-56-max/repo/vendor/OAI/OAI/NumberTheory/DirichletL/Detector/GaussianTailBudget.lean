module

public import OAI.NumberTheory.DirichletL.Detector.GaussianDensityBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

variable (V : SchwartzMap ℝ ℂ) (hV : HasCompactSupport (V:ℝ→ℂ)) (J : ℕ)

section
variable (k R : ℝ)

def gaussianWeightedMoment  := R^k*gaussianJointMoment V hV J R

lemma gaussianWeightedMoment_nonneg (hR : 0≤R) : 0≤gaussianWeightedMoment V hV J k R := by
  unfold gaussianWeightedMoment
  exact mul_nonneg (Real.rpow_nonneg hR _) (gaussianJointMoment_nonneg V hV J R)

end

lemma gaussianWeightedMoment_power_bound (k A : ℝ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→gaussianWeightedMoment V hV J k R≤C*R^(-A) := by
  obtain ⟨C,hC,hb⟩ := gaussianJointMoment_power_bound V hV J (A+k)
  refine ⟨C,hC,?_⟩
  intro R hR
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb R hR) (Real.rpow_nonneg hR.le k)
    _ = _ := by
      rw [←mul_assoc,mul_comm (R^k) C,mul_assoc,←Real.rpow_add hR]
      congr 2
      ring

theorem gaussianWeightedMoment_summed (k s : ℝ) (hs : 0<s) :
    ∃C,0<C ∧ ∀Z,0<Z→
      Summable (fun j =>(2 ^j)^s*gaussianWeightedMoment V hV J k (2 ^j/Z)) ∧
      ∑'j : ℕ,(2 ^j)^s*gaussianWeightedMoment V hV J k (2 ^j/Z) ≤C*Z^s := by
  obtain ⟨N,hN⟩ := exists_nat_gt s
  obtain ⟨B,hB,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→gaussianWeightedMoment V hV J k R≤C/(1+R)^N by
      obtain ⟨B,hB,hzero⟩ := gaussianWeightedMoment_power_bound V hV J k 0
      obtain ⟨C,hC,hdecay⟩ := gaussianWeightedMoment_power_bound V hV J k _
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
  have hb (j : ℕ) : ((2:ℝ)^j)^s*gaussianWeightedMoment V hV J k ((2:ℝ)^j/Z)≤
      B*CompletedDyadic.kernelTerm Z⁻¹ s (N:ℝ) j := by
    simpa only [CompletedDyadic.kernelTerm,Real.rpow_natCast,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left (hbound ((2:ℝ)^j/Z) (div_pos (by positivity) hZ))
          (Real.rpow_nonneg (by positivity : (0:ℝ)≤2^j) s)
  have hnon (j : ℕ) : 0≤((2:ℝ)^j)^s*gaussianWeightedMoment V hV J k (2^j/Z) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) s) (gaussianWeightedMoment_nonneg V hV J k _ (by positivity))
  have hsum := Summable.of_nonneg_of_le hnon hb (hks.mul_left B)
  refine ⟨hsum,?_⟩
  calc
    _ ≤ _ := hsum.tsum_le_tsum hb (hks.mul_left B)
    _ = _ := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hkt hB.le
    _ = _ := by rw [Real.inv_rpow hZ.le,Real.rpow_neg hZ.le,inv_inv]; ring

def gaussianRemoteMoment (s Z A : ℝ) (j)  :=
  if 2 ^j/Z≤A⁻¹ ∨ A≤ 2 ^j/Z then
    (2 ^j)^s*gaussianJointMoment V hV J (2 ^j/Z)
  else 0

theorem gaussianRemoteMoment_summed (N) (s) (hs : 0<s) :
    ∃C,0<C ∧ ∀Z A,0<Z→1≤A→
      Summable (gaussianRemoteMoment V hV J s Z A) ∧
      ∑'j : ℕ,gaussianRemoteMoment V hV J s Z A j ≤C*Z^s/A^N := by
  obtain ⟨Cm,hCm,hm⟩ := gaussianWeightedMoment_summed V hV J (-(N:ℝ)) s hs
  obtain ⟨Cp,hCp,hp⟩ := gaussianWeightedMoment_summed V hV J _ s hs
  refine ⟨Cm+Cp,by positivity,?_⟩
  intro Z A hZ hA
  have hAp := lt_of_lt_of_le zero_lt_one hA
  have hAN := pow_pos hAp N
  obtain ⟨hsm,htm⟩ := hm Z hZ
  obtain ⟨hsp,htp⟩ := hp Z hZ
  let U : ℕ→ℝ := fun j=>
    ((2^j)^s*gaussianWeightedMoment V hV J (-N) (2^j/Z)+
      (2^j)^s*gaussianWeightedMoment V hV J N ((2:ℝ)^j/Z))/A^N
  have hU : Summable U := (hsm.add hsp).div_const _
  have hnon (j : ℕ) : 0≤gaussianRemoteMoment V hV J s Z A j := by
    unfold gaussianRemoteMoment
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (gaussianJointMoment_nonneg V hV J _)
    · rfl
  have hb (j : ℕ) : gaussianRemoteMoment V hV J s Z A j≤U j := by
    let R := 2^j/Z
    have hR : 0<R := by positivity
    unfold gaussianRemoteMoment
    split_ifs with hj
    · apply (le_div_iff₀ hAN).mpr
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (show A^N≤R^(-(N:ℝ))+R^(N:ℝ) by
              rcases hj with hlo|hhi
              · have hh := pow_le_pow_left₀ (by positivity) (show R*A≤1 from (le_div_iff₀ hAp).mp (by grind)) N
                rw [mul_pow,one_pow] at hh
                exact (show A^N≤R^(-(N:ℝ)) by
                    rw [Real.rpow_neg hR.le,Real.rpow_natCast]
                    rw [←one_div]
                    exact (le_div_iff₀ (pow_pos hR N)).mpr (by linarith)).trans (le_add_of_nonneg_right (Real.rpow_nonneg hR.le _))
              · exact (show A^N≤R^(N:ℝ) by
                    rw [Real.rpow_natCast]
                    gcongr).trans (le_add_of_nonneg_left (Real.rpow_nonneg hR.le _))) (mul_nonneg (Real.rpow_nonneg (by positivity) _) (show 0≤gaussianJointMoment V hV J R from gaussianJointMoment_nonneg V hV J R))
        _ = _ := by unfold gaussianWeightedMoment;ring
    · apply div_nonneg _ hAN.le
      exact add_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (gaussianWeightedMoment_nonneg V hV J _ _ hR.le))
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (gaussianWeightedMoment_nonneg V hV J _ _ hR.le))
  have hsum := Summable.of_nonneg_of_le hnon hb hU
  refine ⟨hsum,?_⟩
  calc
    _ ≤ _ := hsum.tsum_le_tsum hb hU
    _ = _ := by
      rw [tsum_div_const,hsm.tsum_add hsp]
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add htm htp) hAN.le
    _ = _ := by ring
