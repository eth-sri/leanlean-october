module

public import OAI.NumberTheory.DirichletL.Detector.CentralCubeNorm
public import OAI.NumberTheory.DirichletL.Detector.CentralExponent

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeInverseAmplification ProbePhysical

lemma dyadic_weighted_rows_card (α r C U B) (hC : 0≤C) (hU : 0<U)
    (R) (hcard : R.card ≤B)
    (hR : ∀u∈R,U≤rowNorm u ∧ rowNorm u≤2*U)
    (F : FreeRow→ℝ) (hF : ∀u∈R,F u≤C*rowNorm u^α)
    (z) (hz : z.re=r) :
    ∑u∈R,‖frequencyWeight z ⟨u.val,u.property.1⟩‖*F u ≤
      B*C*ProbeSelectedPrimeSums.annularPower 1 2 (α-r)*U^(α-r) := by
  have hA := ProbeSelectedPrimeSums.annularPower_nonneg 1 2 (α-r) (by norm_num)
  calc
    _ ≤ ∑u∈R,C*ProbeSelectedPrimeSums.annularPower 1 2 (α-r)*U^(α-r) := by
      apply Finset.sum_le_sum
      intro u hu
      have hN : 0<rowNorm u := by grind
      rw [frequencyWeight_ideal_norm,hz]
      calc
        _ ≤ rowNorm u^(-r)*(C*rowNorm u^α) :=
          mul_le_mul_of_nonneg_left (hF u hu) (Real.rpow_nonneg hN.le _)
        _ = C*rowNorm u^(α-r) := by
          rw [show α-r= -r +α by ring,Real.rpow_add hN]; ring
        _ ≤ _ := by
          have hb := ProbeSelectedPrimeSums.annular_rpow 1 2 U (rowNorm u) (α-r)
            (by norm_num) (by norm_num) hU (by grind) (hR u hu).2
          nlinarith
    _ = _ := by simp
    _ ≤ B*(C*ProbeSelectedPrimeSums.annularPower 1 2 (α-r)*U^(α-r)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

variable (a v d R q : ℝ)

def mixedSourceExponent  :=
  ProbeCentralExponent.sourceExponent a v R q+(d-v)*R

lemma mixed_source_slack (μ Rmax)
    (hR : 0≤R) (hRmax : R≤Rmax) (hμ : 0≤μ) (hd : d-v≤μ) :
    mixedSourceExponent a v d R q≤ProbeCentralExponent.sourceExponent a v R q+μ*Rmax := by
  unfold mixedSourceExponent
  linarith [mul_le_mul_of_nonneg_right hd hR, mul_le_mul_of_nonneg_left hRmax hμ]
