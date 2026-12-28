module

public import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Hypergeom.Planar.RadialCriteria
public import Mathlib.MeasureTheory.Group.Measure

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {z : ℂ} {a p b ρ : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hb : 0 ≤ b)

include hp

/-- A numerator bounded by a deterministic multiple of the full mass leaves one inverse
moment. -/
theorem square_inverse_mass_bound {A I : ℝ≥0∞} {k : ℝ} (hk : 0 ≤ k) (hA : A ≤ ENNReal.ofReal k * I) :
    A ^ 2 * I ^ (-p - 2) ≤ ENNReal.ofReal (k ^ 2) * I ^ (-p) := by
  by_cases hI0 : I = 0
  · simp_all
  by_cases hItop : I = ⊤
  · have hneg2 : -p - 2 < 0 := by linarith
    simp_all
  exact (mul_le_mul' (pow_le_pow_left' hA 2) le_rfl).trans_eq (by rw [mul_pow, mul_assoc, show I ^ 2 * I ^ (-p - 2) = I ^ (-p) by
                                                                      rw [← ENNReal.rpow_two, ← ENNReal.rpow_add 2 _ hI0 hItop]
                                                                      simp, ← ENNReal.ofReal_pow hk])

/-- Jensen absorbs one inverse order without any hidden finiteness or nonvanishing assumption. -/
theorem jensen_inverse_square_bound {A L J I : ℝ≥0∞} (hA : A ^ 2 ≤ J * L) (hL : L ≤ I) :
    A ^ 2 * I ^ (-p - 2) ≤ J * I ^ (-p - 1) := by
  by_cases hI0 : I = 0
  · simp_all
  by_cases hItop : I = ⊤
  · have hneg2 : -p - 2 < 0 := by linarith
    simp_all
  exact (mul_le_mul' hA le_rfl).trans ((mul_le_mul' (mul_le_mul' le_rfl hL) le_rfl).trans_eq (by rw [mul_assoc, show I * I ^ (-p - 2) = I ^ (-p - 1) by
                                                                                                     nth_rw 1 [← ENNReal.rpow_one I]
                                                                                                     rw [← ENNReal.rpow_add 1 _ hI0 hItop]
                                                                                                     ring_nf]))

omit hp

include ha hb

/-- An extended positive mass can allocate its negative order among two lower masses. -/
theorem negative_order_allocation {I A B : ℝ≥0∞} (hA : A ≤ I) (hB : B ≤ I) :
    I ^ (-(a + b)) ≤ A ^ (-a) * B ^ (-b) := by
  have hanti (J : ℝ≥0∞) (c : ℝ) (hc : 0 ≤ c) (hJ : J ≤ I) :
      I ^ (-c) ≤ J ^ (-c) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    gcongr
  rw [show I ^ (-(a + b)) = I ^ (-a) * I ^ (-b) by
      rw [ENNReal.rpow_neg, ENNReal.rpow_add_of_nonneg a b ha hb,
        ENNReal.mul_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
      · by_cases hI : I = 0
        · simp_all
        simp_all
      · by_cases hI : I = 0
        · simp_all
        simp_all]
  bound

/-- Pulling deterministic lower kernel bounds through a joint inverse-moment estimate. -/
theorem retained_moment_allocation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {I A B : Ω → ℝ≥0∞} (hAfinite : ∀ ω, A ω ≠ ⊤) (hBfinite : ∀ ω, B ω ≠ ⊤) {wA wB : ℝ} (hwA : 0 < wA) (hwB : 0 < wB) (hA : ∀ ω, ENNReal.ofReal wA * A ω ≤ I ω) (hB : ∀ ω, ENNReal.ofReal wB * B ω ≤ I ω) :
     ∫⁻ ω, I ω ^ (-(a + b)) ∂P  ≤ ENNReal.ofReal (wA ^ (-a) * wB ^ (-b)) *
      ∫⁻ ω, A ω ^ (-a) * B ω ^ (-b) ∂P := by
  have hpoint ω : I ω ^ (-(a + b)) ≤
      ENNReal.ofReal (wA ^ (-a) * wB ^ (-b)) * (A ω ^ (-a) * B ω ^ (-b)) := by
    have hh := negative_order_allocation ha hb (hA ω) (hB ω)
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hAfinite ω),
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hBfinite ω),
      ENNReal.ofReal_rpow_of_pos hwA, ENNReal.ofReal_rpow_of_pos hwB] at hh
    convert hh using 1
    rw [ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  exact (lintegral_mono hpoint).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

omit ha hb

/-- A weighted integral over an annulus dominates any retained disk on which the kernel
has a positive lower bound. No finiteness of the weighted mass is required. -/
theorem freezing_retained_lower_bound {γ α ε R w : ℝ} {M : Measure ℂ} {u : ℂ} (hsub : Metric.ball u ρ ⊆ {x | ε < ‖x - z‖ ∧ ‖x - z‖ < R}) (hw : ∀ x ∈ Metric.ball u ρ, w ≤ ‖x - z‖ ^ (-(γ * α))) :
    ENNReal.ofReal w * M (Metric.ball u ρ) ≤ freezingAnnulusMassLocal γ α M z ε R := by
  calc
    _ =
        ∫⁻ x in Metric.ball u ρ, ENNReal.ofReal w ∂M := by simp
    _ ≤ _ := LE.le.trans (by
          apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
          bound) (lintegral_mono_set hsub)

/-- Distances to the center on a retained disk vary by less than its radius. -/
theorem retained_disk_radial_bounds {s : ℝ} (hs : 0 ≤ s) {x : ℂ} (hx : x ∈ Metric.ball (z + s) ρ) :
    s - ρ < ‖x - z‖ ∧ ‖x - z‖ < s + ρ := by
  have hx' : ‖x - (z + s)‖ < ρ := by
    grind [Metric.mem_ball, dist_eq_norm]
  have hu : ‖ z + s  - z‖ = s := by simp_all
  have hupper := norm_add_le (x - (z + s)) ( z + s  - z)
  have hlower := norm_add_le ( z + s  - x) (x - z)
  rw [show x - (z + s) + ( z + s  - z) = x - z by abel, hu] at hupper
  rw [show  z + s  - x + (x - z) =  z + s  - z by abel, hu, norm_sub_rev ..] at hlower
  grind

end DOZZ.Proofs
