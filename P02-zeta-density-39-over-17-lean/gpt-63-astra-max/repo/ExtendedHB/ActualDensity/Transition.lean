module
public import ExtendedHB.ActualDensity.Packing
public import DensityEnergyGM.FiveTermEnergyUniform

/-!
# The short transition above 17/19

Here there can be slightly more peaks than the target number of zeros.
For a set larger than the target, and a polynomial length near the lower
endpoint, the five-term energy bound saves at least .05 from the trivial
exponent. This compensates for both the excess peaks and the Weyl loss.
-/
@[expose] public section
noncomputable section
set_option maxHeartbeats 2500000
open MathCollab.Density
open Filter MeasureTheory
open scoped ContDiff ComplexConjugate
namespace Montgomery.RationalMoment.RightDetector
open GuthMaynard.Improvement

private lemma five {σ η T x r : ℝ} (ht : 1 < T) (hs : 17/19 ≤ σ)
    (he : η ≤ 1/100000) (hx : 505/1000 ≤ x) (hx' : x ≤ 55/100) (hr : 154/1000 ≤ r) :
    fiveTermEnergyExpression T (T^x) ((T^x)^σ*T^(-2*η)) (T^r) ≤
      5*T^(3*r-5/100-2*η) := by
  have hp : 0 < T := by linarith
  have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ x by linarith)
  rw [show (5:ℝ) = 1+1+1+1+1 by norm_num]
  simp only [fiveTermEnergyExpression,add_mul,one_mul,← Real.rpow_natCast T 2,
    ← Real.rpow_mul hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,Nat.cast_ofNat]
  repeat' apply add_le_add
  all_goals apply Real.rpow_le_rpow_of_exponent_le ht.le; linarith

lemma transition {σ η : ℝ} (hs : 17/19 ≤ σ) (hη : 0 < η) (he : η ≤ 1/100000) :
    ∀ᶠ T : ℝ in atTop, ∀ (b : ℕ → ℂ) (W : Finset ℝ) (x r : ℝ),
      505/1000 ≤ x → x ≤ 55/100 → 154/1000 ≤ r → (W.card:ℝ) = T^r →
      (∀ n, ‖b n‖ ≤ 1) → oneSeparated W → (∀ t ∈ W, t ∈ Set.Icc T (T+T)) →
      (∀ t ∈ W, (T^x)^σ*T^(-2*η) ≤ ‖boundedPolynomial (T^x) b t‖) →
      (discreteAdditiveEnergy W:ℝ) ≤ T^(3*r-5/100) := by
  obtain ⟨C,hC,h⟩ := discrete_energy_five_term_native η hη
  filter_upwards [eventually_ge_atTop (2:ℝ), (tendsto_rpow_atTop hη).eventually_ge_atTop (5*C)]
    with T hT hc
  have hp : 0 < T := by linarith
  have ht : 1 < T := by linarith
  intro b W x r hx hx' hr hR hb hw hloc hl
  have hn : T ≤ (T^x)^2 := by
    rw [← Real.rpow_mul_natCast hp.le]
    exact le_trans (Real.rpow_one T).symm.le (Real.rpow_le_rpow_of_exponent_le ht.le
      (by norm_num; linarith))
  have hh := h T T (T^x) b W _ hT (by positivity) hn (Real.rpow_le_self_of_one_le ht.le
    (by linarith)) (fun n _ => hb n) (by positivity) hl
    (by simpa only [oneSeparated,GuthMaynard.NativeMoment.IsSeparated,Real.dist_eq] using hw) hloc
  rw [hR] at hh
  refine (hh.trans (mul_le_mul_of_nonneg_left (five ht hs he hx hx' hr) (by positivity))).trans ?_
  convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ T^η*T^(3*r-5/100-2*η)) using 1
  · ring
  · rw [← Real.rpow_add hp,← Real.rpow_add hp]; congr 1; ring

end Montgomery.RationalMoment.RightDetector
