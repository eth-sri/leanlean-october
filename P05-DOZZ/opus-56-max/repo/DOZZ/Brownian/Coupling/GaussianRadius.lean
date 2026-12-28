module

public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.ConditionedEntranceProbability
public import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.GMC.FiniteGaussianTilt
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Classical

namespace DOZZ.Proofs

variable (a : ℝ) (ha : 0 ≤ a) (F : ℝ → ℝ≥0∞) {y : ℝ} {t : ℝ≥0} (ht : 0 < t) (hy : 0 < y)

/-- Independent scalar Gaussians have the product of their scalar Lebesgue densities. -/
theorem pi_gaussianReal_withDensity {n : ℕ} {m : Fin n → ℝ} (ht : t ≠ 0) :
    Measure.pi (fun i => gaussianReal (m i) t) =
      (volume : Measure (Fin n → ℝ)).withDensity  fun z => ∏ i, gaussianPDF (m i) t (z i)  := by
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  let f : Fin n → ℝ → ℝ≥0∞ := fun i => (S i).indicator (gaussianPDF (m i) t)
  have hf i : Measurable (f i) := (measurable_gaussianPDF ..).indicator (hS i)
  have hpoint z :
      (univ.pi S).indicator (fun z => ∏ i, gaussianPDF (m i) t (z i)) z = ∏ i, f i (z i) := by
    by_cases hz : ∀ i, z i ∈ S i
    · simp [f, hz]
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      have hz' : z ∉ _ := fun h => hi (Set.mem_univ_pi.mp h i)
      have hzero : ∏ j, f j (z j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])
      simp [hz', hzero]
  simp_rw [hpoint]
  rw [volume_pi, lintegral_pi_prod_fin n ℝ volume f hf]
  apply Finset.prod_congr rfl
  grind [gaussianReal_of_var_ne_zero, withDensity_apply, lintegral_indicator]

/-- Normalizing constant of the three-dimensional Gaussian heat density. -/
def radialGaussianConstant (t : ℝ) : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹ ^ 3

/-- Product Gaussian density with a longitudinal mean, written using the Euclidean radius. -/
theorem three_gaussianPDF_product (ht : t ≠ 0) (z : Fin 3 → ℝ) :
     ∏ i, gaussianPDF (if i = 0 then a * t else 0) t (z i)  =
      ENNReal.ofReal (radialGaussianConstant t) *
        ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 z‖ ^ 2 / (2 * t) -
          a ^ 2 * t / 2)) * ENNReal.ofReal (Real.exp (a * z 0)) := by
  have hnorm : ‖WithLp.toLp 2 z‖ ^ 2 =  z 0  ^ 2 + ( z 1  ^ 2 +  z 2  ^ 2) := by
    simpa [Fin.sum_univ_succ] using  EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 z) 
  have htr : (t : ℝ) ≠ 0 := by positivity
  simp only [Fin.prod_univ_three, Fin.reduceEq, ite_true, ite_false, gaussianPDF, gaussianPDFReal, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity)), ← ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity))]
  congr 1
  simp only [radialGaussianConstant]
  calc
    _ = (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ ^ 3 *
        Real.exp (-(z 0 - a * (t : ℝ)) ^ 2 / (2 * (t : ℝ)) +
          (- z 1  ^ 2 / (2 * (t : ℝ)) + - z 2  ^ 2 / (2 * (t : ℝ)))) := by
      grind [Real.exp_add]
    _ = _ := by rw [show -(z 0 - a * t) ^ 2 / (2 * t) +
      (- z 1  ^ 2 / (2 * t) + - z 2  ^ 2 / (2 * t)) =
      -‖WithLp.toLp 2 z‖ ^ 2 / (2 * t) - a ^ 2 * t / 2 + a * z 0 by grind, Real.exp_add]; ring

/-- The radial angular factor changes the cubic Gaussian constant into `2/(t sqrt(2πt))`. -/
theorem radialGaussianConstant_angular {t : ℝ} (ht : 0 < t) :
     4 * Real.pi  * radialGaussianConstant t = 2 / (t * Real.sqrt (2 * Real.pi * t)) := by
  grind [radialGaussianConstant]

include hy

/-- Entrance weight extracted from the Gaussian radial integral at positive drift. -/
theorem entranceDensity_eq_radialGaussian {t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    conditionedPositiveEntranceDensity a t y =
        4 * Real.pi  * radialGaussianConstant t  *
        Real.exp (-y ^ 2 / (2 * t) - a ^ 2 * t / 2) * (y * Real.sinh (a * y) / a) := by
  rw [show  4 * Real.pi  * radialGaussianConstant t = Real.sqrt _ * t ^ (-(3 / 2 : ℝ)) by
      rw [radialGaussianConstant_angular ht, show Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) by
          apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
          field_simp
          rw [Real.sq_sqrt (by positivity)], Real.rpow_neg ht.le, show t ^ (3 / 2 : ℝ) = t * Real.sqrt t by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow], Real.sqrt_mul (by positivity)]
      field_simp, conditionedPositiveEntranceDensity]
  grind

/-- The same angular normalizer identifies the Maxwell endpoint. -/
theorem entranceDensity_zero_eq_radialGaussian {t : ℝ} (ht : 0 < t) :
    conditionedPositiveEntranceDensity 0 t y =
        4 * Real.pi  * radialGaussianConstant t  * Real.exp (-y ^ 2 / (2 * t)) * y ^ 2 := by
  rw [conditionedPositiveEntranceDensity_zero_eq_heat ht hy, radialGaussianConstant_angular ht]
  simp only [brownianHeatDensity, ht, ite_true]
  ring

omit hy

/-- The entrance density has no mass at nonpositive radii. -/
theorem entranceDensity_eq_zero_of_nonpositive (t : ℝ) (hy : y ≤ 0) :
    conditionedPositiveEntranceDensity a t y = 0 := by
  grind [conditionedPositiveEntranceDensity]

/-- The restricted radial integral equals the full literal entrance-density integral. -/
theorem lintegral_entranceDensity_Ioi (t : ℝ) :
     ∫⁻ y in Ioi 0, F y * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y)  =
      ∫⁻ y, F y * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) := by
  apply setLIntegral_eq_of_support_subset
  intro y hy
  by_contra hpos
  exact hy (by simp [entranceDensity_eq_zero_of_nonpositive a t (le_of_not_gt hpos)])

include ha ht

/-- Gaussian norm pushforward equals the actual entrance-density measure. -/
theorem three_gaussian_norm_map_eq_entrance :
    (Measure.pi  fun i : Fin 3 => gaussianReal (if i = 0 then a * t else 0) t ).map
      (fun z => ‖WithLp.toLp 2 z‖) = conditionedPositiveEntranceMeasure a t := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (by fun_prop),
    show  ∫⁻ z, F _ ∂Measure.pi _  = ∫⁻ y in Ioi (0 : ℝ), F y * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) by
      rcases ha.eq_or_lt with rfl | hapos
      · simpa using  by
            have hpdf : Measurable  fun z : Fin 3 → ℝ => ∏ i, gaussianPDF 0 t (z i)  := by
              fun_prop
            have hnorm : Measurable  fun z : Fin 3 → ℝ => F ‖WithLp.toLp 2 z‖  :=
              hF.comp (by fun_prop)
            let G y := F y * ENNReal.ofReal (Real.exp (-y ^ 2 / (2 * t)))
            have hproduct (z : Fin 3 → ℝ) :  ∏ i, gaussianPDF 0 t (z i)  =
                ENNReal.ofReal (radialGaussianConstant t) * ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 z‖ ^ 2 / (2 * t))) := by
              simpa using three_gaussianPDF_product (t := t) 0 ht.ne' z
            rw [pi_gaussianReal_withDensity (t := t) ht.ne',
              lintegral_withDensity_eq_lintegral_mul volume hpdf hnorm]
            simp_rw [Pi.mul_apply, hproduct]
            calc
              _ = ENNReal.ofReal (radialGaussianConstant t) * ∫⁻ z : Fin 3 → ℝ, G ‖WithLp.toLp 2 z‖ := by
                grind [lintegral_const_mul', ENNReal.ofReal_ne_top]
              _ = ENNReal.ofReal (radialGaussianConstant t) * (ENNReal.ofReal (4 * Real.pi) *
                  ∫⁻ y in Ioi (0 : ℝ), G y * ENNReal.ofReal (y ^ 2)) := by
                rw [lintegral_three_radial_zero (F := G) (by fun_prop)]
              _ = _ := by
                rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
                apply setLIntegral_congr_fun measurableSet_Ioi
                intro y hy
                dsimp only [G]
                conv_rhs => rw [entranceDensity_zero_eq_radialGaussian (t := (t : ℝ)) hy ht]
                conv_rhs => rw [ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity)),
                  ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity)),
                  ENNReal.ofReal_mul (by positivity)]
                ring 
      · have htr : 0 < (t : ℝ) := ht
        have hpdf : Measurable  fun z : Fin 3 → ℝ =>
            ∏ i, gaussianPDF (if i = 0 then a * (t : ℝ) else 0) t (z i)  := by
          fun_prop
        have hnorm : Measurable  fun z : Fin 3 → ℝ => F ‖WithLp.toLp 2 z‖  :=
          hF.comp (by fun_prop)
        let G y := F y * ENNReal.ofReal (Real.exp (-y ^ 2 / (2 * t) - a ^ 2 * t / 2))
        rw [pi_gaussianReal_withDensity (t := t) ht.ne',
          lintegral_withDensity_eq_lintegral_mul volume hpdf hnorm]
        simp_rw [Pi.mul_apply, three_gaussianPDF_product (t := t) a ht.ne']
        calc
          _ = ENNReal.ofReal (radialGaussianConstant t) *
              ∫⁻ z : Fin 3 → ℝ, G ‖WithLp.toLp 2 z‖ * ENNReal.ofReal (Real.exp (a * z 0)) := by
            grind [lintegral_const_mul', ENNReal.ofReal_ne_top]
          _ = ENNReal.ofReal _ * (ENNReal.ofReal _ *
              ∫⁻ y in Ioi _, G y * ENNReal.ofReal _) := by
            rw [lintegral_three_radial_exp (F := G) (c := a) (by fun_prop) hapos.ne']
          _ = _ := by
            rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            apply setLIntegral_congr_fun measurableSet_Ioi
            intro y hy
            dsimp only [G]
            conv_rhs => rw [entranceDensity_eq_radialGaussian _ hy hapos htr]
            conv_rhs => rw [ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity)),
              ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity)),
              ENNReal.ofReal_mul (by positivity)]
            ring, lintegral_entranceDensity_Ioi, conditionedPositiveEntranceMeasure, lintegral_withDensity_eq_lintegral_mul volume
    (measurable_conditionedPositiveEntranceDensity_arg  t).ennreal_ofReal hF]
  apply lintegral_congr
  intro y
  exact mul_comm ..

/-- The reflected path's entrance tests retain the literal signed state. -/
theorem negativeRogersPitmanWienerMeasure_lintegral_eval (hF : Measurable F) :
     ∫⁻ p, F (p t) ∂negativeRogersPitmanWienerMeasure a  =
      ∫⁻ y, F (-y) * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) := by
  rw [← lintegral_map hF (ContinuousMap.measurable_eval t),
    show (negativeRogersPitmanWienerMeasure a).map _ = (conditionedPositiveEntranceMeasure ..).map Neg.neg by
      rw [← show (rogersPitmanWienerMeasure a).map _ = conditionedPositiveEntranceMeasure .. by rw [rogersPitmanWienerMeasure_eval_map, three_gaussian_norm_map_eq_entrance a ha ht],
        rogersPitmanWienerMeasure, negativeRogersPitmanWienerMeasure,
        rogersPitmanEntranceMeasure, negativeRogersPitmanEntranceMeasure, Measure.map_map (ContinuousMap.measurable_eval t) (measurable_negativeRogersPitmanPath a),
        Measure.map_map (ContinuousMap.measurable_eval t) (measurable_rogersPitmanPath a),
        Measure.map_map measurable_neg ((ContinuousMap.measurable_eval t).comp (measurable_rogersPitmanPath a))]
      rfl,
    lintegral_map hF measurable_neg, conditionedPositiveEntranceMeasure,
    lintegral_withDensity_eq_lintegral_mul volume
      (measurable_conditionedPositiveEntranceDensity_arg  t).ennreal_ofReal
      (by fun_prop)]
  apply lintegral_congr
  intro y
  exact mul_comm ..

/-- The raw independent Gaussian coordinates already realize the entrance law. -/
theorem rogersPitmanVectorAt_norm_hasLaw :
    HasLaw (fun V  => ‖rogersPitmanVectorAt a V t‖)
      (conditionedPositiveEntranceMeasure a t) wienerTripleMeasure := by
  have hmap : HasLaw _
      _
      _ :=
    ⟨by fun_prop,
      three_gaussian_norm_map_eq_entrance a ha ht⟩
  exact hmap.comp (wienerTriple_drifted_eval_hasLaw ..)

end DOZZ.Proofs
