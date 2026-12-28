module

public import OAI.NumberTheory.DirichletL.Detector.LowRay
public import OAI.NumberTheory.DirichletL.Detector.GaussianPartition

@[expose] public noncomputable section

namespace OAI

open scoped ContDiff

namespace SevenEighths.ProbePhysical

section
variable (a b : ℝ)

def lowOuterCutoff (x)  :=
  Real.smoothTransition (2*x/a-1) *(Real.smoothTransition (2-x/b):ℂ)

section
variable (ha : 0<a)
include ha

lemma lowOuterCutoff_small (x) (hx : x≤a/2) :
    lowOuterCutoff a b x=0 := by
  simp only [lowOuterCutoff,Real.smoothTransition.zero_of_nonpos (show 2*x/a-1≤0 by
      have hh : 2*x/a≤1 := (div_le_iff₀ ha).mpr (by linarith)
      linarith),Complex.ofReal_zero,zero_mul]

lemma lowOuterCutoff_one (hb : 0<b) (x) (hlo : a≤x) (hhi : x≤b) :
    lowOuterCutoff a b x=1 := by
  simp only [lowOuterCutoff,Real.smoothTransition.one_of_one_le (show 1≤2*x/a-1 by
      have hh : 2≤2*x/a := (le_div_iff₀ ha).mpr (by linarith)
      linarith),
    Real.smoothTransition.one_of_one_le (show 1≤2-x/b by
        have hh : x/b≤1 := (div_le_iff₀ hb).mpr (by simpa using hhi)
        linarith),Complex.ofReal_one,mul_one]

end

lemma lowOuterCutoff_smooth : ContDiff ℝ ∞ (lowOuterCutoff a b) := by
  unfold lowOuterCutoff
  exact (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))).mul
    (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop)))

section
variable (ha : 0<a) (hb : 0<b)
include ha hb

lemma lowOuterCutoff_support :
    Function.support (lowOuterCutoff a b)⊆Set.Icc (a/2) (2*b) := by
  intro x hx
  constructor
  · by_contra hh
    exact hx (lowOuterCutoff_small a b ha x (le_of_lt (lt_of_not_ge hh)))
  · by_contra hh
    exact hx (by
        simp only [lowOuterCutoff,Real.smoothTransition.zero_of_nonpos (show 2-x/b≤0 by
            have hh : 2≤x/b := (le_div_iff₀ hb).mpr (le_of_lt (lt_of_not_ge hh))
            linarith),Complex.ofReal_zero,mul_zero])

lemma lowOuterCutoff_compact :
    HasCompactSupport (lowOuterCutoff a b) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (lowOuterCutoff_support a b ha hb)

end

end

lemma physical_ratio_factor (B q X Y m : ℝ) (hq : 0<q) (hY : 0<Y) :
    m/(B*X*Y)= q/Y *(m/(B*q*X)) := by
  field_simp

lemma physical_window_cutoff_one (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1)
    (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (B q X Y m) (hq : 0<q) (hY : 0<Y)
    (h0 : W0 (m/(B*q*X))≠0) (h1 : W1 (q/Y)≠0) :
    lowOuterCutoff (a0*a1) (max 1 (b0*b1)) (m/(B*X*Y))=1 := by
  have h0b := hW0 h0
  have h1b := hW1 h1
  apply lowOuterCutoff_one _ _ (mul_pos ha0 ha1) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  · rw [physical_ratio_factor B q X Y m hq hY]
    linarith [mul_le_mul h0b.1 h1b.1 ha1.le (le_trans ha0.le h0b.1)]
  · rw [physical_ratio_factor B q X Y m hq hY]
    have hh := mul_le_mul h0b.2 h1b.2 (le_trans ha1.le h1b.1) (le_trans ha0.le (h0b.1.trans h0b.2))
    grind

theorem physicalRowWeight_insert_cutoff (C) (W0 W1)
    (a0 b0 a1 b1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y) (hY : 0<Y) (r) :
    physicalRowWeight C W0 W1 X Y r=
      lowOuterCutoff (a0*a1) (max 1 (b0*b1)) (elementNorm r.2/(elementNorm C.generator*X*Y))*
        physicalRowWeight C W0 W1 X Y r := by
  by_cases hz : physicalRowWeight C W0 W1 X Y r=0
  · grind
  have h0 : W0 _≠0 :=
    fun h=>hz (physicalRowWeight_inner_zero C W0 W1 X Y r h)
  have h1 : W1 _≠0 :=
    fun h=>hz (physicalRowWeight_outer_zero C W0 W1 X Y r h)
  have hq : (0:ℝ)<Ideal.absNorm r.1.val := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr r.1.property.1)
  grind [physical_window_cutoff_one]
