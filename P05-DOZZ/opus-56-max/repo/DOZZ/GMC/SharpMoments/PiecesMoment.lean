module

public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.GMC.SharpMoments.SeibergMomentBound
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.Statements.Complex.ComplexPolydisc
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import DOZZ.GMC.SharpMoments.SeibergPieces

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ)
  {t : ℝ} (ω : Ω)

/-- Cutoff chaos has no atom at the origin. -/
theorem regularizedGMC_singleton_eq_zero (x : ℂ) : regularizedGMC P Xc γ r ω {x} = 0 := by
  rw [regularizedGMC]
  simp

/-- The integral of a weight with root, bulk and exterior bounds against the cutoff chaos. -/
theorem cutoff_weight_integral_le_pieces {α : Fin N → ℝ} {z : Fin N → ℂ} {αinf : ℝ} {G : ℂ → ℝ≥0∞} (hG : Measurable G) {ρs R0 CR CB CE : ℝ} (hρs1 : ρs ≤ 1) (hroot : ∀ k x, x ∈ Metric.ball (z k) ρs → x ≠ 0 →
      G x ≤ ENNReal.ofReal CR * ENNReal.ofReal ((‖x - z k‖ + Real.exp (-r)) ^ (-γ * α k))) (hbulk : ∀ x, ‖x‖ ≤ R0 → (∀ k, ρs ≤ ‖x - z k‖) → x ≠ 0 → G x ≤ ENNReal.ofReal CB) (hext : ∀ x, R0 ≤ ‖x‖ →
      G x ≤ ENNReal.ofReal CE * ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0)) :
    ∫⁻ x, G x ∂regularizedGMC P Xc γ r ω ≤
      ∑ k, ENNReal.ofReal CR *
          cutoffWeightedGmcBallMass P Xc γ (α k) (z k) 1 (Real.exp (-r)) ω +
        ENNReal.ofReal CB * regularizedGMC P Xc γ r ω (Metric.closedBall 0 R0) +
        ENNReal.ofReal CE * ∫⁻ x in {x  | R0 ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0)
          ∂regularizedGMC P Xc γ r ω := by
  set μ : Measure ℂ := regularizedGMC P Xc γ .. with hμ
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simp
    apply regularizedGMC_singleton_eq_zero <;> assumption
  set K : Set ℂ := {y  | ‖y‖ ≤ R0 ∧ ∀ k, ρs ≤ ‖y - z k‖} with hK
  set E : Set ℂ := {y  | R0 ≤ ‖y‖} with hE
  have hKm  := measurableSet_coulombBulk (δ := ρs) (Rr := R0) z
  have hEm : MeasurableSet E := measurableSet_le measurable_const measurable_norm
  have hBm k : MeasurableSet (Metric.ball (z k) ρs) := Metric.isOpen_ball.measurableSet
  have hS : Measurable fun x => ∑ k, _ :=
    Finset.measurable_fun_sum _ fun k _ => hG.indicator (hBm k)
  have hSK : Measurable fun x => _ + K.indicator G x :=
    hS.add (hG.indicator hKm)
  have hpow : Measurable fun x : ℂ => ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0) :=
    ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
  calc ∫⁻ x, G x ∂μ ≤ ∑ k, ∫⁻ x in Metric.ball (z k) ρs, G x ∂μ + ∫⁻ x in K, G x ∂μ + ∫⁻ x in E, G x ∂μ := (lintegral_mono (show ∀ (x : ℂ), G x ≤ ∑ k, (Metric.ball (z k) ρs).indicator G x + {y  | ‖y‖ ≤ R0 ∧ ∀ k, ρs ≤ ‖y - z k‖}.indicator G x + {y  | R0 ≤ ‖y‖}.indicator G x by
      intro x
      by_cases hE : R0 ≤ ‖x‖
      · simp_all
      by_cases hroot : ∃ k, ‖x - z k‖ < ρs
      · obtain ⟨k, hk⟩ := hroot
        refine le_trans ?_ (le_add_right (le_add_right le_rfl))
        exact (Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_eq_norm]) G).symm.trans_le (Finset.single_le_sum (f := fun j => (Metric.ball _ ρs).indicator G x)
                (fun _ _ => zero_le) (Finset.mem_univ k))
      · push Not at hroot hE
        have hK : x ∈ {y  | _ ≤ R0 ∧ ∀ k, ρs ≤ ‖y - z k‖} := ⟨hE.le, hroot⟩
        simp_all)).trans_eq (by
          rw [lintegral_add_left hSK, lintegral_add_left hS,
            lintegral_finsetSum _ fun k _ => hG.indicator (hBm k), lintegral_indicator hKm,
            lintegral_indicator hEm]
          simp_all)
    _ ≤ _ := by
        gcongr with k hk
        · -- root pieces
          rw [cutoffWeightedGmcBallMass, show Real.log _ = r by simp]
          exact (LE.le.trans (by
refine setLIntegral_mono_ae' (hBm k) ?_
filter_upwards [hne] with x hx0 hx
grind) (lintegral_mono_set (Metric.ball_subset_ball hρs1))).trans_eq (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                  (((measurable_id.sub_const _).norm.add_const _).pow_const _)))
        · -- the bulk piece
          calc _ ≤ ENNReal.ofReal CB * μ K := LE.le.trans_eq (by
                  refine setLIntegral_mono_ae' hKm ?_
                  filter_upwards [hne] with x hx0 hx
                  grind) (setLIntegral_const _ _)
            _ ≤ _ := by
                gcongr
                intro x hx
                simp_all
        · -- the exterior piece
          rw [← lintegral_const_mul _ hpow]
          apply setLIntegral_mono' <;> assumption

/-- Positive moments of a quantity dominated by root, bulk and exterior pieces. -/
theorem lintegral_rpow_le_of_le_pieces {Y : Ω → ℝ≥0∞} {Xr : Fin N → Ω → ℝ≥0∞} {B V : Ω → ℝ≥0∞} {a : Fin N → ℝ≥0∞} {b e : ℝ≥0∞} (hXr : ∀ k, AEMeasurable (Xr k) P) (hB : AEMeasurable B P) (hV : AEMeasurable V P) (hY : ∀ᵐ ω ∂P, Y ω ≤ ∑ k, a k * Xr k ω + b * B ω + e * V ω) (ht : 0 < t) :
    ∫⁻ ω, Y ω ^ t ∂P ≤
      2 ^ t * (2 ^ t * (N ^ t * ∑ k, a k ^ t * ∫⁻ ω, Xr k ω ^ t ∂P +
        b ^ t * ∫⁻ ω, B ω ^ t ∂P) + e ^ t * ∫⁻ ω, V ω ^ t ∂P) := by
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ≥0∞) = N := by
    simp
  have hpt : ∀ᵐ ω ∂P, Y ω ^ t ≤
      2 ^ t * (2 ^ t * ((N : ℝ≥0∞) ^ t * ∑ k, a k ^ t * Xr k ω ^ t + b ^ t * B ω ^ t) +
        e ^ t * V ω ^ t) := by
    filter_upwards [hY] with ω hω
    calc _ ≤ 2 ^ t * (2 ^ t * ((∑ k, a k * Xr k ω) ^ t + (b * B ω) ^ t) + (e * V ω) ^ t) := (ENNReal.rpow_le_rpow hω ht.le).trans ((ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ ht.le).trans (by
gcongr
exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ ht.le))
      _ ≤ 2 ^ t * (2 ^ t * ((N : ℝ≥0∞) ^ t * ∑ k, (a k * Xr k ω) ^ t + (b * B ω) ^ t) +
            (e * V ω) ^ t) := by
          gcongr
          grind [ennreal_finset_sum_rpow_le_card_rpow_sum_of_pos]
      _ = _ := by simp [ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  have hXk : ∀ k ∈ (Finset.univ : _),
      AEMeasurable (fun ω => a k ^ t * _) P := fun k _ =>
    aemeasurable_const.mul ((hXr k).pow_const t)
  have hS  :=
    Finset.aemeasurable_fun_sum _ hXk
  have hA : AEMeasurable (fun ω => (N : _) ^ t * ∑ k, _ * Xr .. ^ t) P :=
    aemeasurable_const.mul hS
  have hAB : AEMeasurable (fun ω => _ +
      b ^ t * _) P := hA.add (aemeasurable_const.mul (hB.pow_const t))
  have hLAB : AEMeasurable (fun ω => 2 ^ t * (_ +
      _ * B ω ^ t)) P := aemeasurable_const.mul hAB
  have hall : AEMeasurable (fun ω => _ + e ^ t * _) P :=
    hLAB.add (aemeasurable_const.mul (hV.pow_const t))
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul'' _ hall, lintegral_add_left' hLAB, lintegral_const_mul'' _ hAB,
    lintegral_add_left' hA, lintegral_const_mul'' _ hS, lintegral_finsetSum' _ hXk,
    lintegral_const_mul'' _ (hB.pow_const t), lintegral_const_mul'' _ (hV.pow_const t)]
  have hk k : _ = a k ^ t * _ := lintegral_const_mul'' _ ((hXr k).pow_const t)
  grind

/-- A power with exponent in `[0, tm]` is at most the `tm`th power of the larger of the base and
one. -/
theorem ennreal_rpow_le_max_one_rpow {x : ℝ≥0∞} {tm : ℝ} (ht : 0 ≤ t) (htm : t ≤ tm) :
    x ^ t ≤ max 1 x ^ tm :=
  (ENNReal.rpow_le_rpow (by simp) ht).trans
    (ENNReal.rpow_le_rpow_of_exponent_le (by simp) htm)

end DOZZ.Proofs
