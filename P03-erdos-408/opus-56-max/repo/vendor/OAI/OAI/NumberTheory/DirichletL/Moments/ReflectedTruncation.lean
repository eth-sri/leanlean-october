module

public import OAI.NumberTheory.DirichletL.Moments.ReflectedSeries

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentReflectedTruncation

open HeckeFamily CenteredMomentSectorLocalization CenteredMomentReflectedAnnuli CenteredMomentComparisonReflection CenteredMomentReflectionDeletion CenteredMomentReflectedSeries

local notation "NI" => UnrestrictedIdealReindex.NonzeroIdeal

theorem normalized_subseries (η) (F) (hF : DecayTwo F)
    (Y) (hY : 0<Y) (A : Set ℤ) :
    Summable (fun n : ℤ=>if n∈A then (Real.sqrt (dyadicScale n):ℂ)*
      HeckeDyadic.polynomial η false (annularProfile F (dyadicScale n)) (dyadicScale n*Y) 0 0 else 0) ∧
    HeckeDyadic.polynomial η false
      (fun x=>(∑'n : ℤ,if n∈A then dyadicWeight n x else 0:ℝ)*F x) Y 0 0=
      ∑'n : ℤ,if n∈A then (Real.sqrt (dyadicScale n):ℂ)*
        HeckeDyadic.polynomial η false (annularProfile F (dyadicScale n)) (dyadicScale n*Y) 0 0 else 0 := by
  have hs := (show Summable (fun p : NI×ℤ=>‖dyadicIdealTerm η F Y p.1 p.2‖) by
      apply (summable_prod_of_nonneg (fun _=>norm_nonneg _)).mpr
      simp_rw [dyadicIdealTerm_norm]
      constructor
      · intro I
        exact (dyadicWeight_summable _).mul_right _
      · simp_rw [tsum_mul_right]
        have he (I : NI) : ∑'n : ℤ,dyadicWeight n (I.val.absNorm/Y) =1 :=
          dyadicWeight_partition _ (div_pos (HeckeDyadic.norm_pos I) hY)
        simp_rw [he,one_mul]
        exact (plain_summable η F hF Y hY).norm).of_norm
  have hi : Summable (fun p : NI×ℤ=>if p.2∈A then dyadicIdealTerm η F Y p.1 p.2 else 0) :=
    hs.indicator {p : NI×ℤ | p.2∈A}
  have he (n : ℤ) : (if n∈A then (Real.sqrt (dyadicScale n):ℂ)*
      HeckeDyadic.polynomial η false (annularProfile F (dyadicScale n)) (dyadicScale n*Y) 0 0 else 0)=
      (Real.sqrt Y:ℂ)⁻¹*∑'I : NI,if n∈A then dyadicIdealTerm η F Y I n else 0 := by
    split_ifs with hn
    · rw [←normalized_annular_term η F (dyadicScale n) Y (dyadicScale_pos n) hY,
        polynomial_plain _ _ _ hY]
      congr 1
      apply tsum_congr
      intro I
      simp only [dyadicIdealTerm,dyadicWeight]
      ring
    · simp
  simp_rw [he]
  refine ⟨hi.prod_symm.prod.mul_left _,?_⟩
  rw [tsum_mul_left,polynomial_plain η _ Y hY]
  congr 1
  rw [hi.tsum_comm]
  apply tsum_congr
  intro I
  have ht (n : ℤ) : (if n∈A then dyadicIdealTerm η F Y I n else 0)=
      (if n∈A then dyadicWeight n (I.val.absNorm/Y) else 0)*
        (idealCoeff η I.val*F (I.val.absNorm/Y)) := by
    split_ifs <;> simp only [dyadicIdealTerm,Complex.ofReal_zero,zero_mul] ; ring
  simp_rw [ht]
  rw [tsum_mul_right,←Complex.ofReal_tsum]
  ring

section
variable (R Y : ℝ) (hY : 0<Y)

def retainedAnnuli  :=
  (finite_retained_above R Y⁻¹ (inv_pos.mpr hY)).toFinset

lemma retainedAnnuli_mem (n) :
    n∈retainedAnnuli R Y hY ↔ Retained R n ∧ ∃q,Y⁻¹≤q ∧ dyadicWeight n q≠0 := (finite_retained_above R Y⁻¹ (inv_pos.mpr hY)).mem_toFinset

end

lemma original_norm_lower (I : NI) (Y) (hY : 0<Y) :
    Y⁻¹≤(I.val.absNorm:ℝ)/Y := by
  simpa  using div_le_div_of_nonneg_right (show (1:ℝ)≤I.val.absNorm by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr I.property)) hY.le

theorem retained_finite_series (η) (F) (hF : DecayTwo F)
    (R Y) (hY : 0<Y) :
    HeckeDyadic.polynomial η false (fun x=> retainedWeight R x *F x) Y 0 0=
      ∑n∈retainedAnnuli R Y hY, Real.sqrt (dyadicScale n) *
        HeckeDyadic.polynomial η false (annularProfile F (dyadicScale n)) (dyadicScale n*Y) 0 0 := by
  have hh := (normalized_subseries η F hF Y hY {n | Retained R n}).2
  change HeckeDyadic.polynomial η false (fun x=> retainedWeight R x *F x) Y 0 0=_ at hh
  rw [hh,tsum_eq_sum (s:=retainedAnnuli R Y hY)]
  · apply Finset.sum_congr rfl
    grind [retainedAnnuli_mem]
  · intro n hn
    split_ifs with hr
    · rw [←normalized_annular_term η F (dyadicScale n) Y (dyadicScale_pos n) hY,
        polynomial_plain _ _ _ hY]
      have hz (I : NI) : dyadicWeight n (I.val.absNorm/Y)=0 := by
        grind [retainedAnnuli_mem, original_norm_lower]
      have he (I : NI) : idealCoeff η I.val*
          (annulus (I.val.absNorm/Y /dyadicScale n) *F (I.val.absNorm/Y))=0 := by
        change idealCoeff η I.val*(dyadicWeight n (I.val.absNorm/Y) *F _)=0
        rw [hz,Complex.ofReal_zero,zero_mul,mul_zero]
      simp_rw [he,tsum_zero,mul_zero]
    · rfl
