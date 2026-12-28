module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceDeletionClipped

public section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceLowBranchGeometry

open CenteredMomentEnergyBands

lemma length_eq_max_log (Z X)(hZ:1<Z)(hX:0<X):
    length Z X=max 0 (Real.logb Z X) :=by
  by_cases h:1≤X
  · rw [length,max_eq_right h,max_eq_right (Real.logb_nonneg hZ h)]
  · have hx := le_of_not_ge h
    rw [length,max_eq_left hx,Real.logb_one,max_eq_left (by simpa using Real.logb_le_logb_of_le hZ hX hx)]

lemma slot_budgets (M total ell kappa:ℝ)(_hM:0≤M)(hell:0≤ell)(hk:3/4≤kappa)
    (hlarge:5*M/6≤total+ell)(hcap:total+ell+(6*kappa-1)*ell≤M):
    ell≤M/21 ∧ (6*kappa-1)*ell≤M/6:=by
  have hkell:7/2*ell≤(6*kappa-1)*ell:=by nlinarith
  grind

theorem reflected_low (M short along ell z kappa xi reflected:ℝ)
    (hM:0≤M)(_hs:0≤short)(hsM:short≤M/4)(_hell:0≤ell)(_hz:0≤z)(hze:z≤ell)
    (hk:3/4≤kappa)(he:ell≤M/21)(hbudget:(6*kappa-1)*ell≤M/6)(hxi:0≤xi)
    (hhigh:5*M/6<short+max 0 along+z)
    (href:reflected≤max 0 (M-along+xi)):
    0<along ∧ reflected+short+z≤16*M/21+xi ∧
      reflected+short+6*kappa*z≤13*M/14+xi:=by
  rw [max_eq_right (show 0<along by grind).le] at hhigh
  have hzbudget:(6*kappa-1)*z≤M/6:=
    by nlinarith
  grind
