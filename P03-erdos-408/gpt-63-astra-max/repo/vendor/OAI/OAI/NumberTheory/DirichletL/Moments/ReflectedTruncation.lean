module

public import OAI.NumberTheory.DirichletL.Moments.ReflectionDeletion

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentReflectedAnnuli
open scoped Classical ContDiff
open Set EisensteinSchwartzPoisson CenteredMomentSectorLocalization
open CenteredMomentComparisonReflection LocalLogFourier

def logWindow (v : ℝ) : ℂ := (annulus <| Real.exp v : ℂ)

theorem logWindow_support : Function.support logWindow ⊆ Icc (-Real.log 4) 0 := by
  intro v hv
  have hn : annulus (Real.exp v) ≠ 0 := by simpa [logWindow] using hv
  have hl : Real.exp (-Real.log 4) = (1/4 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<4)]
    norm_num
  constructor
  · exact Real.exp_lt_exp.mp (hl ▸ (lt_of_not_ge fun h => hn <| annulus_zero_low _ h)) |>.le
  · exact Real.exp_lt_one_iff.mp (lt_of_not_ge fun h => hn <| annulus_zero_high _ h) |>.le

def annularProfile (F : ℝ→ℂ) (s x : ℝ) : ℂ := (annulus x:ℂ)*F (s*x)

theorem normalized_annular_term (η : HeckeFamily.Character) (F : ℝ→ℂ)
    (s Y : ℝ) (hs : 0<s) (hY : 0<Y) :
    HeckeDyadic.polynomial η false (fun x=>(annulus <| x/s:ℂ)*F x) Y 0 0=
      (Real.sqrt s:ℂ)*HeckeDyadic.polynomial η false (annularProfile F s) (s*Y) 0 0 := by
  rw [polynomial_plain _ _ _ hY,polynomial_plain _ _ _ <| mul_pos hs hY]
  have he (x : ℝ) : (annulus <| x/Y/s:ℂ)*F (x/Y)=
      annularProfile F s (x/(s*Y)) := by
    unfold annularProfile
    congr 2 <;> field_simp
  simp_rw [he]
  rw [Real.sqrt_mul hs.le,Complex.ofReal_mul]
  have hs' : (Real.sqrt s:ℂ)≠0 := by exact_mod_cast (ne_of_gt <| Real.sqrt_pos.2 hs)
  field_simp

section
variable (B : ℕ) (n : ℤ)

def annularMass : ℝ :=
  Real.sqrt (dyadicScale n)/(1+dyadicScale n)^B

theorem annularMass_nonneg : 0≤annularMass B n := by
  have hp := dyadicScale_pos n
  unfold annularMass
  positivity

end

lemma sqrt_nat_pow (x : ℝ) (hx : 0≤x) (j : ℕ) :
    Real.sqrt (x^j)=Real.sqrt x^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,Real.sqrt_mul <| pow_nonneg hx j,ih,pow_succ]

theorem annularMass_lower_bound (B j : ℕ) :
    annularMass B (-(j:ℤ))≤Real.sqrt (1/2:ℝ)^j := by
  have hx := dyadicScale_pos <| -(j:ℤ)
  exact le_of_le_of_eq (div_le_self (Real.sqrt_nonneg _) <| one_le_pow₀ <| by linarith) <| by rw [show dyadicScale (-(j:ℤ))=(1/2:ℝ)^j by
      simp [dyadicScale,zpow_neg,inv_pow],sqrt_nat_pow _ <| by norm_num]

theorem annularMass_upper_bound (B A j : ℕ) (hAB : A+1≤B) :
    annularMass B (j:ℤ)≤((2:ℝ)^A)⁻¹^j := by
  have hx : 1≤dyadicScale (j:ℤ) := by
    simp only [dyadicScale,zpow_natCast]
    exact one_le_pow₀ <| by norm_num
  have hp : 0<dyadicScale (j:ℤ) := dyadicScale_pos _
  have hb : annularMass B (j:ℤ)≤dyadicScale (j:ℤ)/dyadicScale (j:ℤ)^(A+1) := by
    unfold annularMass
    exact div_le_div₀ hp.le (Real.sqrt_le_self_iff.mpr <| Or.inr hx)
      (by positivity) <| pow_le_pow_left₀ hp.le (by linarith) _ |>.trans
          <| pow_le_pow_right₀ (by linarith) hAB
  exact le_of_le_of_eq hb <| by
      rw [pow_succ,mul_comm <| dyadicScale (j:ℤ)^A,div_mul_cancel_left₀ <| ne_of_gt hp]
      simp only [dyadicScale,zpow_natCast,←pow_mul,inv_pow]
      rw [Nat.mul_comm]

lemma nonnegative_geometric_tail (f : ℕ→ℝ) (q : ℝ) (hq0 : 0≤q) (hq1 : q<1)
    (hf : ∀j,0≤f j) (hb : ∀j,f j≤q^j) (L : ℕ) :
    Summable (fun j=>f <| j+L) ∧ (∑'j:ℕ,f (j+L))≤q^L/(1-q) := by
  have hg : Summable fun j:ℕ=>q^(j+L) := by
    simpa only [pow_add] using summable_geometric_of_lt_one hq0 hq1 |>.mul_right <| q^L
  have hs := Summable.of_nonneg_of_le (fun j=>hf <| j+L) (fun j=>hb <| j+L) hg
  refine ⟨hs,hs.tsum_le_tsum (fun j=>hb <| j+L) hg |>.trans_eq ?_⟩
  simp_rw [pow_add]
  rw [tsum_mul_right,tsum_geometric_of_lt_one hq0 hq1]
  ring

theorem annularMass_lower_tail (B L : ℕ) :
    Summable (fun j:ℕ=>annularMass B <| -((j+L:ℕ):ℤ)) ∧
      (∑'j:ℕ,annularMass B (-((j+L:ℕ):ℤ)))≤
        Real.sqrt (1/2:ℝ)^L/(1-Real.sqrt (1/2:ℝ)) := by
  apply nonnegative_geometric_tail (fun j=>annularMass B <| -(j:ℤ))
    (Real.sqrt (1/2:ℝ)) (Real.sqrt_nonneg _)
    (by simpa using (Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)))
    (fun j=>annularMass_nonneg _ _) (annularMass_lower_bound B) L

theorem annularMass_upper_tail (B A L : ℕ) (hA : 1≤A) (hAB : A+1≤B) :
    Summable (fun j:ℕ=>annularMass B ((j+L:ℕ):ℤ)) ∧
      (∑'j:ℕ,annularMass B ((j+L:ℕ):ℤ))≤
        (((2:ℝ)^A)⁻¹)^L/(1-((2:ℝ)^A)⁻¹) := by
  have hp : 1<(2:ℝ)^A := lt_of_lt_of_le (by norm_num) <| pow_le_pow_right₀ (by norm_num) hA
  apply nonnegative_geometric_tail (fun j=>annularMass B (j:ℤ))
    ((2:ℝ)^A)⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ hp)
    (fun j=>annularMass_nonneg _ _) (annularMass_upper_bound B A · hAB) L

theorem annularMass_summable (B : ℕ) (hB : 2≤B) : Summable <| annularMass B := by
  apply Summable.of_nat_of_neg
  · exact annularMass_upper_tail B 1 0 (by omega) hB |>.1
  · exact annularMass_lower_tail B 0 |>.1

end OAI.SevenEighths.CenteredMomentReflectedAnnuli

namespace OAI.SevenEighths.CenteredMomentReflectedSeries
open scoped Classical
open HeckeFamily CenteredMomentSectorLocalization CenteredMomentReflectionDeletion
local notation "NI" => UnrestrictedIdealReindex.NonzeroIdeal

variable (η : Character) (F : ℝ→ℂ)

section
variable (Y : ℝ) (I : NI) (n : ℤ)

def dyadicIdealTerm : ℂ :=
  idealCoeff η I.val*(dyadicWeight n <| (I.val.absNorm:ℝ)/Y:ℂ)*F ((I.val.absNorm:ℝ)/Y)

lemma dyadicIdealTerm_norm :
    ‖dyadicIdealTerm η F Y I n‖=
      dyadicWeight n ((I.val.absNorm:ℝ)/Y)*‖idealCoeff η I.val*F ((I.val.absNorm:ℝ)/Y)‖ := by
  unfold dyadicIdealTerm
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (dyadicWeight_bounds _ _).1,norm_mul]
  ring

end

lemma dyadic_ideal_absolute (hF : DecayTwo F)
    (Y : ℝ) (hY : 0<Y) :
    Summable fun p : NI×ℤ=>‖dyadicIdealTerm η F Y p.1 p.2‖ := by
  apply summable_prod_of_nonneg (fun _=>norm_nonneg _) |>.mpr
  simp_rw [dyadicIdealTerm_norm]
  constructor
  · intro I
    exact dyadicWeight_summable _ |>.mul_right _
  · simp_rw [tsum_mul_right]
    have he (I : NI) : (∑'n : ℤ,dyadicWeight n ((I.val.absNorm:ℝ)/Y))=1 :=
      dyadicWeight_partition _ <| div_pos (HeckeDyadic.norm_pos I) hY
    simp_rw [he,one_mul]
    exact plain_summable η F hF Y hY |>.norm

end OAI.SevenEighths.CenteredMomentReflectedSeries

namespace OAI.SevenEighths.CenteredMomentReflectedTruncation
open scoped Classical
open HeckeFamily CenteredMomentSectorLocalization CenteredMomentReflectedAnnuli
open CenteredMomentComparisonReflection CenteredMomentReflectionDeletion
open CenteredMomentReflectedSeries
local notation "NI" => UnrestrictedIdealReindex.NonzeroIdeal

theorem normalized_subseries (η : Character) (F : ℝ→ℂ) (hF : DecayTwo F)
    (Y : ℝ) (hY : 0<Y) (A : Set ℤ) :
    Summable (fun n : ℤ=>if n∈A then (Real.sqrt <| dyadicScale n:ℂ)*
      HeckeDyadic.polynomial η false (annularProfile F <| dyadicScale n) (dyadicScale n*Y) 0 0 else 0) ∧
    HeckeDyadic.polynomial η false
      (fun x=>(∑'n : ℤ,if n∈A then dyadicWeight n x else 0:ℝ)*F x) Y 0 0=
      ∑'n : ℤ,if n∈A then (Real.sqrt <| dyadicScale n:ℂ)*
        HeckeDyadic.polynomial η false (annularProfile F <| dyadicScale n) (dyadicScale n*Y) 0 0 else 0 := by
  have hs := dyadic_ideal_absolute η F hF Y hY |>.of_norm
  have hi : Summable fun p : NI×ℤ=>if p.2∈A then dyadicIdealTerm η F Y p.1 p.2 else 0 :=
    hs.indicator {p : NI×ℤ | p.2∈A}
  have he (n : ℤ) : (if n∈A then (Real.sqrt <| dyadicScale n:ℂ)*
      HeckeDyadic.polynomial η false (annularProfile F <| dyadicScale n) (dyadicScale n*Y) 0 0 else 0)=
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
      ((if n∈A then dyadicWeight n <| (I.val.absNorm:ℝ)/Y else 0:ℝ):ℂ)*
        (idealCoeff η I.val*F ((I.val.absNorm:ℝ)/Y)) := by
    split_ifs <;> simp only [dyadicIdealTerm,Complex.ofReal_zero,zero_mul] ; ring
  simp_rw [ht]
  rw [tsum_mul_right,←Complex.ofReal_tsum]
  ring

section
variable (R Y : ℝ) (hY : 0<Y)

def retainedAnnuli : Finset ℤ :=
  finite_retained_above R (Y⁻¹) (inv_pos.mpr hY) |>.toFinset

lemma retainedAnnuli_mem (n : ℤ) :
    n∈retainedAnnuli R Y hY ↔ Retained R n ∧ ∃q : ℝ,Y⁻¹≤q ∧ dyadicWeight n q≠0 := finite_retained_above R (Y⁻¹) (inv_pos.mpr hY) |>.mem_toFinset

end

lemma original_norm_lower (I : NI) (Y : ℝ) (hY : 0<Y) :
    Y⁻¹≤(I.val.absNorm:ℝ)/Y := by
  have hn : (1:ℝ)≤I.val.absNorm := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr I.property)
  simpa using div_le_div_of_nonneg_right hn hY.le

theorem retained_finite_series (η : Character) (F : ℝ→ℂ) (hF : DecayTwo F)
    (R Y : ℝ) (hY : 0<Y) :
    HeckeDyadic.polynomial η false (fun x=>(retainedWeight R x:ℂ)*F x) Y 0 0=
      ∑n∈retainedAnnuli R Y hY,(Real.sqrt <| dyadicScale n:ℂ)*
        HeckeDyadic.polynomial η false (annularProfile F <| dyadicScale n) (dyadicScale n*Y) 0 0 := by
  have hh := normalized_subseries η F hF Y hY {n | Retained R n} |>.2
  change HeckeDyadic.polynomial η false (fun x=>(retainedWeight R x:ℂ)*F x) Y 0 0=_ at hh
  rw [hh,tsum_eq_sum (s:=retainedAnnuli R Y hY)]
  · apply Finset.sum_congr rfl
    intro n hn
    simp only [Set.mem_ofPred_eq,ite_eq_left (retainedAnnuli_mem R Y hY n |>.mp hn).1]
  · intro n hn
    split_ifs with hr
    · rw [←normalized_annular_term η F (dyadicScale n) Y (dyadicScale_pos n) hY,
        polynomial_plain _ _ _ hY]
      have hz (I : NI) : dyadicWeight n ((I.val.absNorm:ℝ)/Y)=0 := by
        by_contra hne
        exact hn <| retainedAnnuli_mem R Y hY n |>.mpr ⟨hr,_,original_norm_lower I Y hY,hne⟩
      have he (I : NI) : idealCoeff η I.val*
          ((annulus <| (I.val.absNorm:ℝ)/Y/dyadicScale n:ℂ)*F ((I.val.absNorm:ℝ)/Y))=0 := by
        change idealCoeff η I.val*((dyadicWeight n <| (I.val.absNorm:ℝ)/Y:ℂ)*F _)=0
        rw [hz,Complex.ofReal_zero,zero_mul,mul_zero]
      simp_rw [he,tsum_zero,mul_zero]
    · rfl

end OAI.SevenEighths.CenteredMomentReflectedTruncation
