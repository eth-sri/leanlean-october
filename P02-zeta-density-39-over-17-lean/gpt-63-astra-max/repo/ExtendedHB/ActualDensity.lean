module
public import ExtendedHB.Detector.Moments
public import ExtendedHB.ActualDensity.Short
public import ExtendedHB.ActualDensity.Long
public import LaterPairs.Native.RobertSargosExponentPair

/-!
# The last density curve without a zero-free region

Use the same detector partition on the entire open strip. The long blocks
are impossible by cancellation along mollifier fibres. For short blocks
use the critical Gram kernel with clipping at the physical tail threshold.
-/
@[expose] public section
noncomputable section
open Filter MathCollab.Density TaoTrudgianYang2025
namespace Montgomery.RationalMoment.RightDetector

theorem far_density {σ ε : ℝ} (hl : 17/19 ≤ σ) (hu : σ < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(3*(1-σ)/(10*σ-7)+ε) := by
  let a := 1/(10*σ-7)
  have hd : 0 < 10*σ-7 := by linarith
  have ha : 0 < a := by unfold a; positivity
  have hid : a*(10*σ-7) = 1 := one_div_mul_cancel hd.ne'
  have := mul_le_mul_of_nonneg_left hl ha.le
  have h := mul_lt_mul_of_pos_left hu ha
  let η := min (ε/1000) (a*(1-σ)/10000)
  have := sub_pos.mpr hu
  have he : 0 < η := by unfold η; positivity
  have hη : 10000*η ≤ a*(1-σ) := by linarith [show η ≤ a*(1-σ)/10000 from min_le_right _ _]
  have hs : η ≤ 1/100000 := by linarith [mul_le_mul_of_nonneg_left hl ha.le]
  have he' : η ≤ ε/1000 := min_le_left _ _
  rw [show 3*(1-σ)/(10*σ-7) = 3*a*(1-σ) by unfold a; ring]
  refine fourth_density (by linarith) hu ha (by linarith) he (by linarith) (y := 3*a/2)
    (by positivity) (by linarith) (m := 210) (by norm_num) he' (by linarith) (by linarith)
    (no_long hl hu ha hid he hs hη exponentPair_robertSargos) ⟨1,one_pos,?_⟩
  simpa only [one_mul] using far_polynomials hl hu ha hid he hs (by
    convert exponentPair_robertSargos.bProcess using 1 <;> norm_num)
end Montgomery.RationalMoment.RightDetector
