module

public import MathCollab.Density.DetectorTruncation
public import MathCollab.Density.WeylInput

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace MathCollab.Density.Stronger

/-- The literal exponentially smoothed series after removal of its n=1 term.
Terms with 2 ≤ n ≤ X vanish by the proved Möbius identity. -/
def detectorTail (ρ : ℂ) (X Y : ℝ) : ℂ :=
  ∑' n : ℕ, detectorTerm ρ X Y (n+2)

theorem detectorTail_decomposition {ρ : ℂ} {X Y : ℝ}
    (hX : 1 ≤ X) (hY : 0 < Y) (hρ : 0 ≤ ρ.re) :
    (Real.exp (-1/Y) : ℂ) + detectorTail ρ X Y = smoothedDetector ρ X (1/Y) := by
  have hs := summable_zeta_detector_series X hY hρ
  have he := hs.sum_add_tsum_nat_add 2
  have hz : detectorTerm ρ X Y 0 = 0 := by simp [detectorTerm, mollifierCoefficient]
  have ho : detectorTerm ρ X Y 1 = (Real.exp (-1/Y) : ℂ) := by
    simp [detectorTerm, mollifierCoefficient_one hX]
  have hfull : (∑' n : ℕ, detectorTerm ρ X Y n) = smoothedDetector ρ X (1/Y) := by
    apply tsum_congr
    intro n
    exact (smoothedDetector_term_eq ρ X Y n).symm
  change (∑ n ∈ Finset.range 2, detectorTerm ρ X Y n) + detectorTail ρ X Y =
    (∑' n : ℕ, detectorTerm ρ X Y n) at he
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hz, ho, hfull] using he

end MathCollab.Density.Stronger
