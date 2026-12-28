module

public import OAI.NumberTheory.DirichletL.Moments.SourceLowerSupport
public import OAI.NumberTheory.DirichletL.Moments.SecondActiveDyadic

public section

namespace OAI.SevenEighths.CenteredMomentSourceDyadicShell

open CenteredMomentSectorLocalization

local notation "O" => ActualEisensteinCubic.O

variable (C I : Ideal O) (hC : C≠0)
include hC

lemma residual_window_bounds (L U:ℝ) (n)
    (hL:L≤(Ideal.absNorm (C*I):ℝ)) (hU:(Ideal.absNorm (C*I):ℝ)≤U)
    (hw:dyadicWeight n (Ideal.absNorm I)≠0) :
    L/ Ideal.absNorm C ≤dyadicScale n ∧
      dyadicScale n≤4*U/ Ideal.absNorm C := by
  have hc:(0:ℝ)<Ideal.absNorm C:=by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC)
  have hs:=dyadicWeight_support n hw
  simp only [map_mul,Nat.cast_mul] at hL hU
  constructor
  · apply (div_le_iff₀ hc).mpr
    exact hL.trans (by nlinarith [hs.2])
  · apply (le_div_iff₀ hc).mpr
    nlinarith [hs.1]

lemma raw_window_lower (a H:ℝ) (ha:0<a) (n)
    (hL:a*H≤(Ideal.absNorm (C*I):ℝ))
    (hw:dyadicWeight n (Ideal.absNorm I)≠0) :
    H/(Ideal.absNorm C:ℝ)≤dyadicScale n/a := by
  simp only [map_mul,Nat.cast_mul] at hL
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC)) ha).mpr
  nlinarith [(dyadicWeight_support n hw).2.le]
