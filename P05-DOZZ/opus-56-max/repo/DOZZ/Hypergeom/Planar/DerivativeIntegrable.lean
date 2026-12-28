module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Hypergeom.Planar.TwoPointRpow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section

open MeasureTheory
open scoped Topology

namespace DOZZ.Proofs

/-- Away from its two singular points, the norm of the Wirtinger kernel is the corresponding
positive two-point power. -/
theorem norm_planarWirtingerKernel_eq (k β : ℝ) {z u : ℂ} (hu : u ≠ 0) (huz : u ≠ z) :
    ‖DOZZ.planarWirtingerKernel k β z u‖ =
      ‖u - z‖ ^ (k - 2) / ‖u‖ ^ β := by
  rw [DOZZ.planarWirtingerKernel, norm_div, Complex.norm_real, norm_mul,
    Complex.norm_pow]
  have hdiff  := norm_pos_iff.mpr (sub_ne_zero.mpr huz)
  rw [Real.norm_of_nonneg (by positivity), Complex.norm_real,
    Real.norm_of_nonneg (by positivity),
    show ‖z - u‖ = ‖u - z‖ by rw [← norm_neg, neg_sub],
    ← Real.rpow_natCast ..]
  grind [Real.rpow_sub]

/-- Exact integrability criterion for the Wirtinger derivative kernel. -/
theorem integrable_planarWirtingerKernel_iff {k : ℝ} (β : ℝ) (hk : 0 < k) (z : ℂ) (hz : z ≠ 0) :
    Integrable (DOZZ.planarWirtingerKernel k β z) volume ↔ k < β ∧ β < 2 := by
  rw [← integrable_norm_iff (show Measurable (DOZZ.planarWirtingerKernel k β z) by
      change Measurable fun u : ℂ =>
       _ / _
      fun_prop).aestronglyMeasurable]
  have heq : (fun u  => ‖DOZZ.planarWirtingerKernel k β z u‖) =ᵐ[volume]
       fun u => ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)  := by
    filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume z] with u hu0 huz
    exact (norm_planarWirtingerKernel_eq k β hu0 huz).trans (by
            grind [Real.rpow_neg])
  rw [integrable_congr heq, integrableOn_two_point_rpow_iff _ _ hz]
  grind

end DOZZ.Proofs
