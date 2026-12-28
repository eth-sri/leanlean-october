module

public import OAI.NumberTheory.DirichletL.Moments.ComparisonReflection
public import OAI.NumberTheory.DirichletL.Moments.SectorLocalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentReflectedAnnuli

open Set CenteredMomentSectorLocalization CenteredMomentComparisonReflection

def logWindow (v)  := (annulus (Real.exp v) : ℂ)

theorem logWindow_support : Function.support logWindow ⊆ Icc (-Real.log 4) 0 := by
  intro v hv
  have hn : annulus (Real.exp v) ≠ 0 := by simpa [logWindow] using hv
  constructor
  · exact (Real.exp_lt_exp.mp (show Real.exp (-Real.log 4) = (1/4 : ℝ) by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<4)]
      norm_num ▸ lt_of_not_ge (fun h => hn (annulus_zero_low _ h)))).le
  · exact (Real.exp_lt_one_iff.mp (lt_of_not_ge (fun h => hn (annulus_zero_high _ h)))).le

def annularProfile (F : ℝ→ℂ) (s x)  := annulus x *F (s*x)

theorem normalized_annular_term (η) (F)
    (s Y) (hs : 0<s) (hY : 0<Y) :
    HeckeDyadic.polynomial η false (fun x=> annulus (x/s) *F x) Y 0 0=
      Real.sqrt s *HeckeDyadic.polynomial η false (annularProfile F s) (s*Y) 0 0 := by
  rw [polynomial_plain _ _ _ hY,polynomial_plain _ _ _ (mul_pos hs hY)]
  have he (x : ℝ) : (annulus (x/Y /s):ℂ)*F (x/Y)=
      annularProfile F s (x/(s*Y)) := by
    unfold annularProfile
    grind
  simp_rw [he]
  rw [Real.sqrt_mul hs.le,Complex.ofReal_mul]
  have hs' : (Real.sqrt s:ℂ)≠0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.2 hs)
  field_simp

section
variable (B : ℕ) (n : ℤ)

def annularMass  :=
  Real.sqrt (dyadicScale n)/(1+dyadicScale n)^B

theorem annularMass_nonneg : 0≤annularMass B n := by
  have hp := dyadicScale_pos n
  unfold annularMass
  positivity

end

lemma sqrt_nat_pow (x) (hx : 0≤x) (j) :
    Real.sqrt (x^j)= Real.sqrt x ^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hx j),ih,pow_succ]

lemma nonnegative_geometric_tail (f : ℕ→ℝ) (q) (hq0 : 0≤q) (hq1 : q<1)
    (hf : ∀j,0≤f j) (hb : ∀j,f j≤q^j) (L) :
    Summable (fun j=>f (j+L)) ∧ ∑'j:ℕ,f (j+L) ≤q^L/(1-q) := by
  have hg : Summable (fun j:ℕ=>q^(j+L)) := by
    simpa only [pow_add] using (summable_geometric_of_lt_one hq0 hq1).mul_right (q^L)
  have hs := Summable.of_nonneg_of_le (fun j=>hf _) (fun j=>hb _) hg
  refine ⟨hs,(hs.tsum_le_tsum (fun j=>hb _) hg).trans_eq ?_⟩
  simp_rw [pow_add]
  rw [tsum_mul_right,tsum_geometric_of_lt_one hq0 hq1]
  ring

theorem annularMass_summable (B) (hB : 2≤B) : Summable (annularMass B) := by
  apply Summable.of_nat_of_neg
  · simpa  using (show Summable (fun j:ℕ=>annularMass B ((j+0:ℕ):ℤ)) ∧ ∑'j:ℕ,annularMass B ((j+0:ℕ):ℤ) ≤ ((2:ℝ)^1)⁻¹ ^0/(1-((2:ℝ)^1)⁻¹) by
      have hp : 1<(2:ℝ)^1 := by
        calc
          1<(2:ℝ)^1 := by norm_num
          _≤(2:ℝ)^1 := pow_le_pow_right₀ (by norm_num) (by omega)
      apply nonnegative_geometric_tail (fun j=>annularMass B (j:ℤ))
        ((2:ℝ)^1)⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ hp)
        (fun j=>annularMass_nonneg _ _) (fun j=>by
            have hp : 0<dyadicScale j := dyadicScale_pos _
            calc
              _≤_ := by
                  unfold annularMass
                  exact div_le_div₀ hp.le (Real.sqrt_le_self_iff.mpr (Or.inr (by
                      simp only [dyadicScale,zpow_natCast]
                      exact one_le_pow₀ (by norm_num))))
                    (by positivity) ((pow_le_pow_left₀ hp.le (by linarith) _).trans
                          (pow_le_pow_right₀ (by linarith) hB))
              _=_ := by
                rw [pow_succ,mul_comm (dyadicScale j^1),div_mul_cancel_left₀ (ne_of_gt hp)]
                simp only [dyadicScale,zpow_natCast,←pow_mul,inv_pow]
                ring) 0).1
  · simpa  using (show Summable (fun j:ℕ=>annularMass B (-((j+0:ℕ):ℤ))) ∧ ∑'j:ℕ,annularMass B (-((j+0:ℕ):ℤ)) ≤ Real.sqrt (1/2:ℝ) ^0/(1-Real.sqrt (1/2:ℝ)) by
      apply nonnegative_geometric_tail (fun j=>annularMass B (-j))
        (Real.sqrt (1/2)) (Real.sqrt_nonneg _)
        (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1))
        (fun j=>annularMass_nonneg _ _) (by
            intro j
            have hx := dyadicScale_pos (-(j:ℤ))
            have hd : 1≤(1+dyadicScale (-(j:ℤ)))^B := one_le_pow₀ (by linarith)
            calc
              annularMass B (-(j:ℤ))≤Real.sqrt (dyadicScale (-(j:ℤ))) :=
                div_le_self (Real.sqrt_nonneg _) hd
              _=_ := by rw [show dyadicScale (-(j:ℤ))=(1/2)^j by simp [dyadicScale,zpow_neg,inv_pow],sqrt_nat_pow _ (by norm_num)]) 0).1
