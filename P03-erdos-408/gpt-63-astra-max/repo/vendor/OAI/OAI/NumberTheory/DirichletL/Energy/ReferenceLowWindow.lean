module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceDeletionBudget
public import OAI.NumberTheory.DirichletL.Energy.ReferenceDivisors
public import OAI.NumberTheory.DirichletL.Energy.Reindex

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionCapacity
open scoped Classical
open HeckeFamily CenteredMomentEnergyReferenceDeletionBudget CenteredMomentEnergyReferenceState
open CenteredMomentEnergyBands

lemma deleted_short_length (Z M:ℝ)(hZ:1<Z)(hM:0≤M)
    (D:HeckeIdeals)(hD:∀I∈D,Prime I):
    length Z (comparisonFirst Z M/𝒩 (∏I∈D,I))≤M/4:=by
  have hn:=product_norm_ge_one D hD
  have hY:1≤comparisonFirst Z M:=Real.one_le_rpow hZ.le <| by linarith
  have hdiv :=
    div_le_self (zero_le_one.trans hY) hn
  have he:=Real.logb_le_logb_of_le hZ
    (lt_of_lt_of_le zero_lt_one <| le_max_left 1 _) <| max_le hY hdiv
  simpa only [length,comparisonFirst,Real.logb_rpow (zero_lt_one.trans hZ) hZ.ne'] using he

end OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionCapacity

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceLowBranchGeometry
open scoped Classical
open CenteredMomentEnergyBands

lemma length_eq_max_log (Z X:ℝ)(hZ:1<Z)(hX:0<X):
    length Z X=max 0 (Real.logb Z X):=by
  by_cases h:1≤X
  · rw [length,max_eq_right h,max_eq_right <| Real.logb_nonneg hZ h]
  · have hx :=le_of_not_ge h
    have hl:Real.logb Z X≤0:=by
      simpa using Real.logb_le_logb_of_le hZ hX hx
    rw [length,max_eq_left hx,Real.logb_one,max_eq_left hl]

lemma slot_budgets (M total ell kappa:ℝ)(_hM:0≤M)(hell:0≤ell)(hk:3/4≤kappa)
    (hlarge:5*M/6≤total+ell)(hcap:total+ell+(6*kappa-1)*ell≤M):
    ell≤M/21 ∧ (6*kappa-1)*ell≤M/6:=by
  have hkell:7/2*ell≤(6*kappa-1)*ell:=mul_le_mul_of_nonneg_right (by linarith) hell
  constructor <;> nlinarith

theorem reflected_low (M short along ell z kappa xi reflected:ℝ)
    (hM:0≤M)(_hs:0≤short)(hsM:short≤M/4)(_hell:0≤ell)(_hz:0≤z)(hze:z≤ell)
    (hk:3/4≤kappa)(he:ell≤M/21)(hbudget:(6*kappa-1)*ell≤M/6)(hxi:0≤xi)
    (hhigh:5*M/6<short+max 0 along+z)
    (href:reflected≤max 0 (M-along+xi)):
    0<along ∧ reflected+short+z≤16*M/21+xi ∧
      reflected+short+6*kappa*z≤13*M/14+xi:=by
  have haz:0<along:=by
    by_contra hn
    rw [max_eq_left <| le_of_not_gt hn] at hhigh
    linarith
  rw [max_eq_right haz.le] at hhigh
  have hzbudget :=
    mul_le_mul_of_nonneg_left hze (by linarith) |>.trans hbudget
  refine ⟨haz,?_⟩
  by_cases hr:0≤M-along+xi
  · grind
  grind

lemma reflected_low_admissible (M xi short reflected z kappa:ℝ)
    (hxi:xi≤M/14)(ht:reflected+short+z≤16*M/21+xi)
    (hc:reflected+short+6*kappa*z≤13*M/14+xi):
    reflected+short+z≤5*M/6 ∧ reflected+short+6*kappa*z≤M:=by
  constructor <;> linarith

end OAI.SevenEighths.CenteredMomentEnergyReferenceLowBranchGeometry

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceLowWindow
open scoped Classical
open CenteredMomentEnergyBands

lemma reflection_window_length (Z R x:ℝ)(hZ:1<Z)(hR:0≤R)
    (hx:x∈Set.Icc 0 (R*Real.log Z)):
    length Z (Real.exp x)≤R ∧ Real.exp x≤Z^R:=by
  have hexp:Real.exp x≤Z^R:=by
    rw [Real.rpow_def_of_pos <| zero_lt_one.trans hZ]
    apply Real.exp_le_exp.mpr
    simpa [mul_comm] using hx.2
  refine ⟨?_,hexp⟩
  have hl:=Real.logb_le_logb_of_le hZ
    (lt_of_lt_of_le zero_lt_one <| le_max_left 1 <| Real.exp x) <| max_le (Real.one_le_rpow hZ.le hR) hexp
  simpa only [length,Real.logb_rpow (zero_lt_one.trans hZ) <| ne_of_gt hZ] using hl

end OAI.SevenEighths.CenteredMomentEnergyReferenceLowWindow
