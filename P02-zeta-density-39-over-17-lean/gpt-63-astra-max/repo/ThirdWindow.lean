module
public import Mathlib

/-! The same nine trace/energy budgets work on the whole interval
`[12/17,3/4]`. Only the active lower bound on `a` changes. -/
@[expose] public section
noncomputable section
namespace Montgomery.RationalMoment

structure ThirdWindow (σ a p : ℝ) : Prop where
  sigma_low : 12/17 ≤ σ
  sigma_high : σ ≤ 3/4
  a_low : 2/3 ≤ a
  a_high : a < 1
  p_identity : p = 3*a*(1-σ)
  first : 2 ≤ a*(8*σ-3)
  second : 4 ≤ a*(9*σ-1)
  third : 85 ≤ a*(153*σ+7)

def thirdAmplifierExponent (σ p x : ℝ) : ℝ :=
  max x (max (5/6:ℝ) (2+(4-6*σ)*x-3*p/2))

set_option maxHeartbeats 2000000 in
theorem ThirdWindow.budgets {σ a p : ℝ} (w : ThirdWindow σ a p)
    (x : ℝ) (hx : a ≤ x) (hx' : p < 1+x*(1-2*σ)) :
    let l := thirdAmplifierExponent σ p x
    l ≤ 1 ∧ l ≤ p+(2*σ-1)*x ∧ l ≤ p+(6*σ-4)*x ∧
    l ≤ (49/40)*p+(6*σ-4)*x-1/8 ∧
    2 ≤ 4*p+(16*σ-12)*x ∧ 2 ≤ 2*p+(14*σ-9)*x ∧
    3 ≤ (5/2)*p+(14*σ-8)*x ∧ 9/4 ≤ (29/12)*p+(14*σ-9)*x ∧
    1 ≤ (5/4)*p+(6*σ-4)*x := by
  obtain ⟨hs,hu,ha,ha',hp,h₁,h₂,h₃⟩ := w
  have hal := mul_le_mul_of_nonneg_left hs (show 0 ≤ a by linarith)
  have hau := mul_le_mul_of_nonneg_left hu (show 0 ≤ a by linarith)
  have hxl := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hx)
  have hxu := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx)
  have hx1 : x ≤ 1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ 1-σ by linarith),
      mul_pos (sub_pos.mpr h) (show 0 < 2*σ-1 by linarith)]
  have hpa : 2*(1-σ) ≤ p := by
    linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ 1-σ by linarith)]
  have hpc : 12*(1-σ) ≤ p*(9*σ-1) := by
    rw [hp]; linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1-σ by linarith)]
  have hd : 0 < 9*σ-1 := by linarith
  have hc1 : 5-6*σ ≤ (4-4*σ)*p := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_right hpc (show 0 ≤ 4-4*σ by linarith),
      sq_nonneg (σ-49/68)]
  have hc2 : 5-6*σ+(2*σ-1)/8 ≤ (5-6*σ+49/40*(2*σ-1))*p := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_right hpc (show 0 ≤ 5-6*σ+49/40*(2*σ-1) by linarith),
      sq_nonneg (σ-137525/188700)]
  have hu' := mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1-σ by linarith)
  have ht := mul_le_mul_of_nonneg_right hx'.le (show 0 ≤ 5-6*σ by linarith)
  have ht' := mul_le_mul_of_nonneg_right hx'.le (show 0 ≤ 12-16*σ by linarith)
  have hz : 0 < 2*σ-1 := by linarith
  simp only [thirdAmplifierExponent,max_le_iff]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals first | linarith only [hx1,hpa,hu',hal,hau,hxl,hxu,hp,h₁,h₂,h₃,hx,hx'] |
    apply le_of_mul_le_mul_right _ hz; linarith only [hc1,hc2,ht,ht']
end Montgomery.RationalMoment
