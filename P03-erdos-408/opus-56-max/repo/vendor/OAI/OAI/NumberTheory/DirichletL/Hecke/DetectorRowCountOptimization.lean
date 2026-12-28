module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowCountCrossing
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowCount

public section

namespace OAI.SevenEighths.HeckeDetectorRowCount

theorem count_bound_of_source_branches (B C U δ x Δ t r m ε ν γ : ℝ)
    (hC : 0≤C) (hU : 1≤U) (hδ : 0≤δ) (hδ' : δ≤5/6)
    (hx : 0≤x) (hx' : x≤1/2) (hΔ : 0≤Δ) (hΔ' : Δ≤1/8)
    (ht : 1≤t) (ht' : t≤3/2) (hν : 0≤ν) (hγ : 0≤γ)
    (hleft : t-r-γ≤m) (hright : r≤t+γ)
    (hI0 : B≤C*U^(max 1 ((1+5*r)/6)-δ*r+ε))
    (hP0 : B≤C*U^(1-2*δ*m+ε))
    (hI : 23/37≤r → r<1 → ν<(1-r)/2 → B≤C*U^(inverseExponent δ x r+ε))
    (hP : r≤crossing x t → m<1/2 → ν<(1-2*m)/(9/2+12*Δ) →
      B≤C*U^(1-2*δ*m-2*(δ*x)*(1-2*m)/(9/2+12*Δ)+ε)) :
    B≤C*U^(max (shortExponent δ x t) (longExponent δ t)+Δ/4+ε+6*ν+5*γ) := by
  let target := max (shortExponent δ x t) (longExponent δ t)+Δ/4+ε+6*ν+5*γ
  have hshort : shortExponent δ x t≤max (shortExponent δ x t) (longExponent δ t) := le_max_left _ _
  have hlong : longExponent δ t≤max (shortExponent δ x t) (longExponent δ t) := le_max_right _ _
  have hbase := show 1-δ≤shortExponent δ x t by
      unfold shortExponent
      exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (mul_nonneg hδ (mul_nonneg (by linarith) (by linarith))) (lt_of_lt_of_le (by norm_num) (denominator_lower hx')).le) (by linarith))
  have hcross := crossing_bounds hx hx' ht ht'
  have hchoose := show (r≤crossing x t → plainExponent δ x t r≤shortExponent δ x t) ∧ (crossing x t≤r → inverseExponent δ x r≤shortExponent δ x t) by
      have hd : denominator x≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (denominator_lower hx'))
      constructor
      · intro hr
        rw [← show plainExponent δ x t (crossing x t)=shortExponent δ x t by
            unfold plainExponent crossing shortExponent primeWeight
            field_simp
            unfold denominator
            ring]
        unfold plainExponent
        nlinarith [mul_le_mul_of_nonneg_left hr (show 0≤2-8*x/9 by linarith)]
      · intro hr
        rw [← show inverseExponent δ x (crossing x t)=shortExponent δ x t by
            unfold inverseExponent crossing shortExponent primeWeight
            field_simp
            unfold denominator
            ring]
        unfold inverseExponent
        nlinarith [mul_le_mul_of_nonneg_left hr (show 0≤1-x by linarith)]
  have promote (p : ℝ) (hp : B≤C*U^p) (hpt : p≤target) : B≤C*U^target :=
    hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU hpt) hC)
  by_cases hr1 : 1≤r
  · rw [show max 1 ((1+5*r)/6)=(1+5*r)/6 by grind] at hI0
    apply promote _ hI0
    dsimp [target]
    have hcγ : (5/6-δ)*γ≤γ := by nlinarith
    nlinarith [show 1-5/6+(5/6-δ)*r≤longExponent δ t+(5/6-δ)*γ by
        have hh := mul_le_mul_of_nonneg_left hright (show 0≤5/6-δ by linarith)
        unfold longExponent
        nlinarith]
  rw [show max 1 ((1+5*r)/6)=1 by grind] at hI0
  by_cases hrc : crossing x t≤r
  · by_cases hcap : (1-r)/2≤ν
    · apply promote _ hI0
      have hz := show 1-δ*r≤1-δ+2*δ*ν by nlinarith
      have hv : 2*δ*ν≤6*ν := by nlinarith
      grind
    grind
  have hrc' : r≤crossing x t := by grind
  by_cases hm : 1/2≤m
  · apply promote _ hP0
    have hm' := mul_le_mul_of_nonneg_left hm hδ
    grind
  have hm' := lt_of_not_ge hm
  by_cases hcap : (1-2*m)/(9/2+12*Δ)≤ν
  · apply promote _ hP0
    have hz := show 1-2*δ*m≤1-δ+6*δ*ν by nlinarith [(div_le_iff₀ (by positivity)).mp (show (1-2*m)/(6*(3/4+2*Δ))≤ν by grind), mul_le_mul_of_nonneg_right (show 3/4+2*Δ≤1 by linarith) hν]
    have hv : 6*δ*ν≤6*ν := by nlinarith
    grind
  · apply promote _ (hP hrc' hm' (lt_of_not_ge hcap))
    have hp := plain_capacity_comparison hδ (by linarith) hx hx' hΔ hΔ'
      (by grind) hm'.le hγ hleft
    grind
