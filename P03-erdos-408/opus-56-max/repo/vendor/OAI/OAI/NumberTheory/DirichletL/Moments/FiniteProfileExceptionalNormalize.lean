module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalUnit

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFiniteProfileExceptional

open HeckeFamily CenteredMomentHeckeTwist

section
variable (S : Finset (ℕ×ℕ)) (W : 𝓢(ℝ,ℂ))

def sourceControl  :=
  S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W

def normalizedProfile  :=
  (sourceControl S W)⁻¹ • W

end

theorem sourceControl_nonneg (S) (W) : 0≤sourceControl S W := apply_nonneg _ _

theorem sourceControl_zero (S) (hS : (0,0)∈S)
    (W) (hW : sourceControl S W=0) : W=0 := by
  ext x
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  exact (SchwartzMap.norm_le_seminorm ℝ W x).trans
    ((Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ ℝ ℂ) hS).trans_eq hW)

theorem normalizedProfile_control (S) (W) :
    sourceControl S (normalizedProfile S W)≤1 := by
  change S.sup (schwartzSeminormFamily ℝ ℝ ℂ) ((sourceControl S W)⁻¹ • W)≤1
  rw [map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr (sourceControl_nonneg S W))]
  change (sourceControl S W)⁻¹*sourceControl S W≤1
  by_cases h : sourceControl S W=0
  · simp [h]
  grind

theorem normalizedProfile_support (S) (W) :
    Function.support (normalizedProfile S W)⊆Function.support W := by
  intro x hx hw
  apply hx
  simp [normalizedProfile,smul_apply,hw]

theorem twistedIdealSum_profile_smul (χ) (W : 𝓢(ℝ,ℂ))
    (c t X : ℝ) : twistedIdealSum χ (c • W : 𝓢(ℝ,ℂ)) t X = c *twistedIdealSum χ W t X := by
  unfold twistedIdealSum
  rw [←tsum_mul_left]
  apply tsum_congr
  intro I
  change _ * (c * W _) = c * (_ * W _)
  ring

theorem twistedIdealSum_normalized (S) (hS : (0,0)∈S)
    (χ) (W : 𝓢(ℝ,ℂ)) (t X) :
    twistedIdealSum χ W t X = (sourceControl S W:ℂ)*
      twistedIdealSum χ (normalizedProfile S W) t X := by
  rw [←twistedIdealSum_profile_smul, show sourceControl S W • normalizedProfile S W=W by
      by_cases h : sourceControl S W=0
      · rw [sourceControl_zero S hS W h]
        simp [sourceControl,normalizedProfile]
      · simp [normalizedProfile,smul_smul,h]]
