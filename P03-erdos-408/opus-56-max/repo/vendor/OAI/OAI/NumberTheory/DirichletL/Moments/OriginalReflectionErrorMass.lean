module

public import OAI.NumberTheory.DirichletL.Moments.OriginalReflectionEnergy
public import OAI.NumberTheory.DirichletL.Moments.AbsoluteEnergy
public import OAI.NumberTheory.DirichletL.Moments.Counting
public import OAI.NumberTheory.DirichletL.Hecke.PrimeRay
public import OAI.NumberTheory.DirichletL.Moments.ComparisonReflection

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentOriginalReflectionErrorMass

open HeckeFamily HeckeDyadic HeckePrimeAnnular CenteredMomentCounting CenteredMomentComparisonReflection

lemma annularWeight_zero_norm (W) (D freq) (hD : 0<D)
    (I) (hI : I≠0) :
    ‖annularWeight W D 0 freq I‖=‖W (I.absNorm /D)‖ := by
  rw [annularWeight,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)) hD)]
  simp

lemma polynomial_all_ideals (χ) (W) (D freq) :
    polynomial χ false W D 0 freq=
      D ^(-(1/2:ℂ))*∑'I:Ideal O,idealCoeff χ I*annularWeight W D 0 freq I := by
  unfold polynomial
  congr 1
  simpa only [summand,coefficient,Bool.false_eq_true,ite_false,HeckeDyadic.norm,
    annularWeight,mul_assoc] using by
        apply tsum_subtype_eq_of_support_subset (s:={I:Ideal O|I≠0})
          (f:=fun I=>idealCoeff χ I*annularWeight W D 0 freq I)
        intro I hI hz
        subst I
        exact hI (by grind)

lemma normalized_linear_bound (D c) (hD : 0<D) (v)
    (hv : ‖v‖≤c*D) : ‖(D:ℂ)^(-(1/2:ℂ))*v‖≤c*Real.sqrt D := by
  rw [inverse_half_power D hD.le,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg D)]
  have hs:Real.sqrt D≠0:=by positivity
  calc
    _ ≤ _:=mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (Real.sqrt_nonneg D))
    _ = c*(D/Real.sqrt D):=by ring
    _ = _:=by simp

theorem plain_polynomial_bound (χ) (W) (b B D freq)
    (hB : 0≤B) (hD : 0<D) (hW : ∀x,‖W x‖≤B)
    (hs : Function.support W⊆Set.Iic b) :
    ‖polynomial χ false W D 0 freq‖≤ 128*max 1 b*B *Real.sqrt D := by
  rw [polynomial_all_ideals]
  apply normalized_linear_bound D _ hD
  have hh:=norm_tsum_ideal_ball (fun I=>idealCoeff χ I*annularWeight W D 0 freq I)
    (max 1 b*D) B (by positivity) hB (by
      change idealCoeff χ 0*_ = 0
      grind)
    (by
        intro I
        by_cases hI:I=0
        · subst I
          simpa only [idealCoeff_zero,zero_mul,norm_zero] using hB
        rw [norm_mul,annularWeight_zero_norm W D freq hD I hI]
        exact (mul_le_mul (idealCoeff_norm_le_one χ I) (hW _) (norm_nonneg _) zero_le_one).trans_eq (one_mul B))
    (fun I hne => ((div_le_iff₀ hD).mp (hs (by
          intro hz
          exact hne (by simp only [annularWeight,hz,zero_mul,mul_zero])))).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 b) hD.le))
  linarith

variable {α : Type*} (F : Finset α) (bshort Bshort : ℝ) (b B : α→ℝ)

def errorConstant  :=
  (1+(128*max 1 bshort*Bshort)^2)*∏j∈F,max 1 ((128*max 1 (b j)*B j)^2)

lemma errorConstant_pos :
    0<errorConstant F bshort Bshort b B := by
  apply mul_pos
  · positivity
  positivity
