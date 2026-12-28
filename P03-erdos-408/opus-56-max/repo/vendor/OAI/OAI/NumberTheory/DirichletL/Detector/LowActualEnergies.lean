module

public import OAI.NumberTheory.DirichletL.Detector.LowColumnBounds
public import OAI.NumberTheory.DirichletL.Detector.LowCauchy

@[expose] public noncomputable section

namespace OAI

open CompletedGauss

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve RayFourExpansion CenteredMomentGaussEnergy

local notation "O" => ActualEisensteinCubic.O

section
variable (a b : ℝ) (ha : 0<a) (hb : 0<b) (Q : ℝ) (hQ : 0<Q)

def lowNumeratorRows  :=
  (elementWindow_finite_support (lowOuterCutoff a b) (lowOuterCutoff_compact a b ha hb) Q hQ).toFinset

lemma lowNumeratorRows_mem (m) :
    m∈lowNumeratorRows a b ha hb Q hQ ↔ lowOuterCutoff a b (elementNorm m/Q)≠0 := by
  simp only [lowNumeratorRows,Set.Finite.mem_toFinset,Function.mem_support]

end

def lowGaussMajorant (a b : ℝ) (ha : 0<a) (hb : 0<b) : SchwartzMap ℝ ℂ :=
  (lowOuterCutoff_compact (a/2) (2*b) (by positivity) (by positivity)).toSchwartzMap
    (lowOuterCutoff_smooth (a/2) (2*b))

variable (a b : ℝ) (ha : 0<a) (hb : 0<b)

lemma lowGaussMajorant_nonneg (x) :
    0≤(lowGaussMajorant a b ha hb x).re := by
  change 0≤(lowOuterCutoff (a/2) (2*b) x).re
  simp only [lowOuterCutoff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

variable (C : CalibrationData)

theorem lowRayAmplitude_actual_energy (W1) (hW1 : HasCompactSupport W1)
    (Y) (hY : 0<Y) (σ) (v Q) (hQ : 0<Q) :
    ∑m∈lowNumeratorRows a b ha hb Q hQ,‖lowRayAmplitude C W1 Y σ m v‖^2 ≤
      (gaussEnergy (lowGaussColumns W1 hW1 Y hY) (fun s=>primaryGenerator s.val)
        (fun s=>(supported_span_primaryGenerator_iff s.val).mpr s.property)
        (lowGaussColumn C W1 Y σ v) (lowGaussMajorant a b ha hb) Q).re := by
  simp_rw [lowRayAmplitude_source_columns C W1 hW1 Y hY σ v]
  exact CenteredMomentReflectedChild.finite_reflected_energy_le_gaussEnergy _ _ _ _ _ Q hQ _
    (fun _=>lowGaussMajorant_nonneg a b ha hb _)
    (fun m hm=>by rw [show lowGaussMajorant a b ha hb (‖ConcreteTraceCRT.eisEmbedding m‖^2/Q)=1 by
        have hh := lowOuterCutoff_support a b ha hb ((lowNumeratorRows_mem a b ha hb Q hQ m).mp hm)
        rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
        exact lowOuterCutoff_one _ _ (by positivity) (by positivity) _ hh.1 hh.2];norm_num)

theorem lowSeparatedIntegrand_actual_energies (W0 W1) (hW1 : HasCompactSupport W1)
    (X Y) (hX : 0<X) (hY : 0<Y) (B) (v) :
    ‖lowSeparatedIntegrand C W0 W1 (lowOuterCutoff a b) X Y B v‖≤
      ‖mellin W0 (v *Complex.I)‖*
        ∑σ : RayRing,Real.sqrt ((gaussEnergy (lowGaussColumns W1 hW1 Y hY)
          (fun s=>primaryGenerator s.val) (fun s=>(supported_span_primaryGenerator_iff s.val).mpr s.property)
          (lowGaussColumn C W1 Y σ v) (lowGaussMajorant a b ha hb) (lowPhysicalScale C X Y)).re)*
          Real.sqrt (∑m∈lowNumeratorRows a b ha hb (lowPhysicalScale C X Y) (lowPhysicalScale_pos C X Y hX hY),‖B σ m‖^2) := by
  apply (show ‖lowSeparatedIntegrand C W0 W1 (lowOuterCutoff a b) X Y B v‖≤ ‖mellin W0 ((v:ℂ)*Complex.I)‖* ∑σ : RayRing,Real.sqrt (∑m∈lowNumeratorRows a b ha hb (lowPhysicalScale C X Y) (lowPhysicalScale_pos C X Y hX hY), ‖lowRayAmplitude C W1 Y σ m v‖^2)* Real.sqrt (∑m∈lowNumeratorRows a b ha hb (lowPhysicalScale C X Y) (lowPhysicalScale_pos C X Y hX hY),‖B σ m‖^2) by
      let R := lowNumeratorRows a b ha hb (lowPhysicalScale C X Y) (lowPhysicalScale_pos C X Y hX hY)
      have hR (m : O) (hm : m∉R) : lowNumeratorWeight C (lowOuterCutoff a b) X Y m v=0 := by
        simp [lowNumeratorWeight,by simpa only [R,lowNumeratorRows_mem,not_not] using hm]
      rw [show lowSeparatedIntegrand C W0 W1 (lowOuterCutoff a b) X Y B v= mellin W0 (v*Complex.I)* ∑σ : RayRing,∑m∈R,lowNumeratorWeight C (lowOuterCutoff a b) X Y m v*lowRayAmplitude C W1 Y σ m v*B σ m by
          unfold lowSeparatedIntegrand
          change mellin W0 (v*Complex.I)*
            ∑'m : O,lowNumeratorWeight C (lowOuterCutoff a b) X Y m v*∑σ : RayRing,lowRayAmplitude C W1 Y σ m v*B σ m =_
          rw [tsum_eq_sum (s:=R) (fun m hm=>by grind)]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          ring,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ _ := norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum (fun σ _=>CenteredMomentCauchy.bounded_row_cauchy R
          (fun m=>lowNumeratorWeight C (lowOuterCutoff a b) X Y m v) (fun m=>lowRayAmplitude C W1 Y σ m v) (B σ)
          (fun m _=>by
              by_cases hm : m=0
              · simp [lowNumeratorWeight,hm,elementNorm, lowOuterCutoff_small a b ha 0 (by positivity)]
              rw [lowNumeratorWeight,norm_mul,norm_mul,show -(v*Complex.I)=(-v:ℝ)*Complex.I by simp,
                low_mellin_phase_norm _ (-v) (div_pos (by
                    unfold elementNorm
                    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hm))) (lowPhysicalScale_pos C X Y hX hY)),mul_one]
              exact (mul_le_of_le_one_left (norm_nonneg _) ((lowOuterCutoff_norm a b) _)).trans (C.residueMonoid_norm_le_one m)))).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.sum_le_sum
  intro σ hσ
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (lowRayAmplitude_actual_energy a b ha hb C W1 hW1 Y hY σ v
    _ _)) (Real.sqrt_nonneg _)
