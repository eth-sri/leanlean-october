module

public import OAI.NumberTheory.DirichletL.Moments.SecondRadicalBudget
public import OAI.NumberTheory.DirichletL.Moments.SectorLocalization

public section

namespace OAI.SevenEighths.CenteredMomentSecondRetainedWidth

open HeckeFamily CenteredMomentSecondRadicalBudget CenteredMomentSectorLocalization

local notation "O" => ActualEisensteinCubic.O

theorem retained_geometry (R) (G V z)
    (hne : retainedWeight R (normValue (G*V *z))≠0) :
    0<R ∧ G≠0 ∧ V≠0 ∧ z≠0 ∧ 1≤normValue z ∧
      normValue z≤4*R/(normValue G*normValue V) ∧
      1≤4*R/(normValue G*normValue V) := by
  obtain ⟨hGV,hz⟩:=show G*V ≠ 0 ∧ z ≠ 0 by
      have hp := (retainedWeight_enclosure R _ hne).1
      constructor <;> intro hz <;> simp [hz,normValue] at hp
  have hg:=left_ne_zero_of_mul hGV
  have hv:=right_ne_zero_of_mul hGV
  have hrow:=show normValue z ≤ 4*R/normValue (G*V) by
      have hb := (retainedWeight_enclosure R _ hne).2
      rw [normValue_mul] at hb
      apply (le_div_iff₀ (normValue_pos (G*V) hGV)).mpr
      nlinarith
  rw [normValue_mul] at hrow
  have hn:=normValue_ge_one z hz
  have hr:=retainedWeight_enclosure R _ hne
  grind

variable (η τ : Character) (G V z : O) (U : Ideal O) (hU : U≠0) (hN : τ.modulus.absNorm≤η.modulus.absNorm*fixedFactor*U.absNorm* (Ideal.span {V}).absNorm) (R Z : ℝ) (hZ : 1<Z) (hne : retainedWeight R (normValue ((G*V)*z))≠0)
include V z hU hN hZ hne

theorem retained_log_budget :
    Real.logb Z (max 1 (4*R/(normValue G*normValue V)))+
      Real.logb Z τ.modulus.absNorm ≤
      Real.logb Z R+Real.logb Z η.modulus.absNorm -Real.logb Z (normValue G)+
        Real.logb Z U.absNorm +Real.logb Z (4* fixedFactor) := by
  obtain ⟨hR,hG,hV,_,_,_,hmax⟩:=retained_geometry R G V z hne
  have hg:=normValue_pos G hG
  have hv:=normValue_pos V hV
  have hc:=by
      have hη : (η.modulus.absNorm:ℝ)≠0 := Nat.cast_ne_zero.mpr
        (Ideal.absNorm_eq_zero_iff.not.mpr η.modulus_ne_bot)
      have hK : (fixedFactor:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt fixedFactor_pos)
      have ha : (U.absNorm:ℝ)≠0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hU)
      have hh := Real.logb_le_logb_of_le hZ (show (0:ℝ)<τ.modulus.absNorm by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr τ.modulus_ne_bot)) (show (τ.modulus.absNorm:ℝ)≤
          η.modulus.absNorm*fixedFactor*U.absNorm*(Ideal.span {V}).absNorm by exact_mod_cast hN)
      rwa [Real.logb_mul (mul_ne_zero (mul_ne_zero hη hK) ha) (Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hV))),
        Real.logb_mul (mul_ne_zero hη hK) ha,Real.logb_mul hη hK] at hh
  change Real.logb Z τ.modulus.absNorm≤Real.logb Z η.modulus.absNorm+
    Real.logb Z fixedFactor+Real.logb Z U.absNorm+Real.logb Z (normValue V) at hc
  rw [max_eq_right hmax,Real.logb_div (mul_ne_zero (by norm_num) hR.ne')
    (mul_ne_zero hg.ne' hv.ne'),Real.logb_mul (by norm_num) hR.ne',
    Real.logb_mul hg.ne' hv.ne',Real.logb_mul (by norm_num) (by exact_mod_cast fixedFactor_pos.ne')]
  linarith

theorem retained_row_log_budget :
    Real.logb Z (normValue z)+Real.logb Z τ.modulus.absNorm ≤
      Real.logb Z R+Real.logb Z η.modulus.absNorm -Real.logb Z (normValue G)+
        Real.logb Z U.absNorm +Real.logb Z (4* fixedFactor) := by
  obtain ⟨_,_,_,hz,_,hn,_⟩:=retained_geometry R G V z hne
  linarith [Real.logb_le_logb_of_le hZ (normValue_pos z hz) (hn.trans (le_max_right 1 _)), retained_log_budget η τ G V z U hU hN R Z hZ hne]
