module

public import OAI.NumberTheory.DirichletL.Moments.ComparisonReflection
public import OAI.NumberTheory.DirichletL.Moments.SectorLocalization

public section

namespace OAI.SevenEighths.CenteredMomentComparisonReflection

open HeckeFamily

local notation "NI" => UnrestrictedIdealReindex.NonzeroIdeal

lemma ideal_norm_rpow_summable (B : ℕ) (hB : 2≤B) :
    Summable (fun I : NI=>(I.val.absNorm:ℝ)^(-(B:ℝ))) := by
  apply ((CubicEisenstein.fullIdealWeight_summable_norm (B:ℂ)
        (by simpa using by exact_mod_cast by omega)).comp_injective
          (Subtype.val_injective : Function.Injective (fun I : NI=>I.val))).congr
  intro I
  rw [Function.comp_apply,CubicEisenstein.fullIdealWeight,ite_eq_right I.property]
  change ‖((I.val.absNorm:ℝ):ℂ)^(-(B:ℂ))‖=_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (show 0<(I.val.absNorm:ℝ) from HeckeDyadic.norm_pos I)]
  simp

lemma plain_term_rapid_bound (η) (F : ℝ→ℂ) (B : ℕ) (D Y)
    (hY : 0<Y) (hF : ∀x : ℝ,0<x → x^B*‖F x‖≤D) (I : NI) :
    ‖idealCoeff η I.val*F ((I.val.absNorm:ℝ)/Y)‖≤
      D*Y^B *(I.val.absNorm:ℝ)^(-(B:ℝ)) := by
  have hi : 0<(I.val.absNorm:ℝ) := HeckeDyadic.norm_pos I
  have hx : 0<(I.val.absNorm:ℝ)/Y := div_pos hi hY
  have hb : ‖F ((I.val.absNorm:ℝ)/Y)‖≤D/((I.val.absNorm:ℝ)/Y)^B :=
    (le_div_iff₀ (pow_pos hx B)).mpr (by grind)
  calc
    _≤_:=by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one η _)
    _≤D/((I.val.absNorm:ℝ)/Y)^B:=hb
    _=_:=by
      rw [Real.rpow_neg hi.le,Real.rpow_natCast,div_pow]
      field_simp

theorem plain_rapid_bound (B) (hB : 2≤B) :
    ∃C,0<C ∧ ∀ η F D Y,0≤D → 0<Y →
      (∀x,0<x → x^B*‖F x‖≤D) →
      ‖HeckeDyadic.polynomial η false F Y 0 0‖≤C*D*(Y^B/Real.sqrt Y) := by
  let C := 1+∑' I : NI,(I.val.absNorm:ℝ)^(-(B:ℝ))
  refine ⟨C,by positivity,?_⟩
  intro η F D Y hD hY hF
  have ht := show Summable (fun I : NI=>idealCoeff η I.val*F ((I.val.absNorm:ℝ)/Y)) by
      apply Summable.of_norm
      apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
        (plain_term_rapid_bound η F B D Y hY hF)
        ((ideal_norm_rpow_summable B hB).mul_left (D*Y^B))
  have hh := ht.norm.tsum_le_tsum (plain_term_rapid_bound η F B D Y hY hF)
    ((ideal_norm_rpow_summable B hB).mul_left (D*Y^B))
  rw [tsum_mul_left] at hh
  rw [polynomial_plain η F Y hY,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg Y)]
  calc
    _≤_:=mul_le_mul_of_nonneg_left (show ‖∑' I : NI,idealCoeff η I.val*F _‖≤D*Y^B*C by
        exact (norm_tsum_le_tsum_norm ht.norm).trans (hh.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))) (by positivity)
    _=C*D*(Y^B/Real.sqrt Y):=by ring

lemma discarded_rapid_control (F : ℝ→ℂ) (A B) (D R)
    (hD : 0≤D) (hR : 0<R) (hF : ∀x : ℝ,0<x → x^(B+A)*‖F x‖≤D) :
    ∀x : ℝ,0<x → x^B*‖(CenteredMomentSectorLocalization.discardedWeight R x:ℂ)*F x‖≤D/R^A := by
  intro x hx
  by_cases hz : CenteredMomentSectorLocalization.discardedWeight R x=0
  · simp only [hz,Complex.ofReal_zero,zero_mul,norm_zero,mul_zero]
    positivity
  have hRx := (CenteredMomentSectorLocalization.discardedWeight_support R x hz).le
  have hw := CenteredMomentSectorLocalization.discardedWeight_bounds R x
  apply (mul_le_mul_of_nonneg_left (show ‖ CenteredMomentSectorLocalization.discardedWeight R x *F x‖≤‖F x‖ by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hw.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hw.2) (pow_nonneg hx.le B)).trans
  apply (le_div_iff₀ (pow_pos hR A)).mpr
  calc
    _≤_ :=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRx A) (by positivity)
    _=x^(B+A)*‖F x‖ :=by ring
    _≤D :=hF x hx
