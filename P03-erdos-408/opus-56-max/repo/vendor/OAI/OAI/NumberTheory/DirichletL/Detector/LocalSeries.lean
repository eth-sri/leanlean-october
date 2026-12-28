module

public import OAI.NumberTheory.DirichletL.Detector.UnramifiedScalar
public import OAI.NumberTheory.DirichletL.Detector.LocalWeights

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open CompletedGauss ConcretePrimeRowBridge ProbePrimePower

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p} : Ideal O).IsMaximal]
  (hg : goodLambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)

def principalMarkedTerm (eta a X W V) (e l k m)  :=
  if e+3*l=0 then 0 else
    weightedScalar (Ideal.absNorm (Ideal.span {p})) eta a
      (primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg) 1)
      (star (localGamma p hp.ne_zero hg 3)) (actualSextic (Ideal.span {p}) hg (-1)) X W V
      (positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (e+3*l-1) k (6*m)) e l k m

include hc in
lemma localGamma_conjugate_three_sq :
    star (localGamma p hp.ne_zero hg 3) ^2 = actualSextic (Ideal.span {p}) hg (-1) := by
  rw [← star_pow, show localGamma p hp.ne_zero hg 3 ^ 2 = actualSextic (Ideal.span {p}) hg (-1) from ProbePhase.normalizedTraceGauss_three_sq p hp.ne_zero hg hc]
  rcases (sq_eq_one_iff).mp (actualSextic_neg_one_sq (Ideal.span {p}) hg) with h | h
  · simp [h]
  · simp [h]

include hc in
lemma firstGauss_ne_zero : primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg) 1 ≠ 0 := by
  have he := primeGauss_inverse_pair p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (by
      intro h
      have hd := (actualSextic_pow_eq_one_iff _ hg hc 1).mp (by simpa using h)
      norm_num at hd)
  have hω : actualSextic (Ideal.span {p}) hg (-1) ≠ 0 :=
    (actualSextic (Ideal.span {p}) hg).apply_ne_zero_iff.mpr isUnit_one.neg
  have hQ : (Ideal.absNorm (Ideal.span {p}):ℂ) ≠ 0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  grind

omit [(Ideal.span {p}).IsMaximal] in
include hp in
lemma primeNorm_ne_zero : (Ideal.absNorm (Ideal.span {p}):ℂ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)

include hc

variable (eta a X W V : ℂ)

omit hc in
@[simp] theorem markedTerm_zero_index (k m : ℕ) :
    principalMarkedTerm p hp hg eta a X W V 0 0 k m = 0 := by
  simp only [principalMarkedTerm, mul_zero, add_zero, ite_true]

omit hc in
lemma markedTerm_higher_outer (e l k m) :
    principalMarkedTerm p hp hg eta a X W V e l (k+2) m = 0 := by
  unfold principalMarkedTerm
  split_ifs
  · rfl
  · rw [positiveScalar_kge_two p hp, weightedScalar_zero]

lemma markedTerm_odd (e r k m) (he : e ≤ 1) :
    principalMarkedTerm p hp hg eta a X W V e (2*r+1) k m = 0 := by
  unfold principalMarkedTerm
  rw [ite_eq_right (by omega), show e+3*(2*r+1)-1 = 6*r+(e+2) by omega, show positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (6*r+(e+2)) k (6*m) = 0 by
      rw [positiveScalar_actual_table p hp hg hc]
      split_ifs with hk hk1
      · rw [gaussValuationTable, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      · rw [gaussValuationTable, ite_eq_right (by omega),
          ite_eq_right (by omega), mul_zero]
      · rfl, weightedScalar_zero]

variable (r : ℕ)

lemma markedTerm_squarefree_boundary :
    principalMarkedTerm p hp hg eta a X W V 1 (2*r) 0 r =
      evenRatio (Ideal.absNorm (Ideal.span {p})) a X V ^ r * (-eta*X) := by
  unfold principalMarkedTerm
  rw [ite_eq_right (by omega), show 1+3*(2*r)-1=6*r by omega,
    unramified_squarefree_kzero p hp hg hc, ite_eq_left rfl]
  have hQ := (primeNorm_ne_zero p hp)
  have hG := (firstGauss_ne_zero p hp hg hc)
  have hC := (localGamma_conjugate_three_sq p hp hg hc)
  have ho := (actualSextic_neg_one_sq _ hg)
  unfold weightedScalar
  rw [localCubePhase_even (Star.star (OAI.SevenEighths.ProbePrimePower.localGamma p ⋯ hg 3)) ((OAI.CompletedGauss.actualSextic (Ideal.span {p}) hg) (-1)) hC ho]
  simp only [mul_zero, pow_zero, pow_one, mul_one]
  unfold evenRatio
  rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, pow_mul, pow_mul, pow_mul, pow_mul]
  field_simp
  ring

lemma markedTerm_squarefree_boundary_off (m) (hm : m ≠ r) :
    principalMarkedTerm p hp hg eta a X W V 1 (2*r) 0 m = 0 := by
  unfold principalMarkedTerm
  rw [ite_eq_right (by omega), show 1+3*(2*r)-1=6*r by omega,
    unramified_squarefree_kzero p hp hg hc, ite_eq_right hm, weightedScalar_zero]

lemma markedTerm_even_bulk (d) :
    principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 0 (r+1+d) =
      evenRatio (Ideal.absNorm (Ideal.span {p})) a X V ^ r *
        (evenRatio (Ideal.absNorm (Ideal.span {p})) a X V *
          (1-(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*V^d) := by
  unfold principalMarkedTerm
  rw [ite_eq_right (by omega), show 0+3*(2*r+2)-1=6*r+5 by omega,
    unramified_even_kzero p hp hg hc, ite_eq_left (by omega)]
  have hQ := (primeNorm_ne_zero p hp)
  have hC := (localGamma_conjugate_three_sq p hp hg hc)
  have ho := (actualSextic_neg_one_sq _ hg)
  unfold weightedScalar
  rw [show 2*r+2=2*(r+1) by ring, localCubePhase_even (Star.star (OAI.SevenEighths.ProbePrimePower.localGamma p ⋯ hg 3)) ((OAI.CompletedGauss.actualSextic (Ideal.span {p}) hg) (-1)) hC ho]
  simp only [zero_mul, pow_zero, one_mul, mul_one]
  unfold evenRatio
  simp only [mul_pow, div_pow, pow_add, pow_mul]
  field_simp
  ring

lemma markedTerm_even_bulk_off (m) (hm : m < r+1) :
    principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 0 m = 0 := by
  unfold principalMarkedTerm
  rw [ite_eq_right (by omega), show 0+3*(2*r+2)-1=6*r+5 by omega,
    unramified_even_kzero p hp hg hc, ite_eq_right (by omega), weightedScalar_zero]

lemma markedTerm_even_kone :
    principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 1 (r+1) =
      evenRatio (Ideal.absNorm (Ideal.span {p})) a X V ^ r *
        (W*evenRatio (Ideal.absNorm (Ideal.span {p})) a X V) := by
  unfold principalMarkedTerm
  rw [ite_eq_right (by omega), show 0+3*(2*r+2)-1=6*r+5 by omega,
    unramified_even_kone p hp hg hc, ite_eq_left rfl]
  have hQ := (primeNorm_ne_zero p hp)
  have hC := (localGamma_conjugate_three_sq p hp hg hc)
  have ho := (actualSextic_neg_one_sq _ hg)
  unfold weightedScalar
  rw [show 2*r+2=2*(r+1) by ring, localCubePhase_even (Star.star (OAI.SevenEighths.ProbePrimePower.localGamma p ⋯ hg 3)) ((OAI.CompletedGauss.actualSextic (Ideal.span {p}) hg) (-1)) hC ho]
  simp only [pow_zero, pow_one, one_mul, mul_one]
  unfold evenRatio
  simp only [mul_pow, div_pow, pow_add, pow_mul]
  field_simp
  ring

lemma markedTerm_even_kone_off (m) (hm : m ≠ r+1) :
    principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 1 m = 0 := by
  unfold principalMarkedTerm
  rw [ite_eq_right (by omega), show 0+3*(2*r+2)-1=6*r+5 by omega,
    unramified_even_kone p hp hg hc, ite_eq_right hm, weightedScalar_zero]

lemma markedTerm_squarefree_bulk (d) :
    principalMarkedTerm p hp hg eta a X W V 1 (2*r) 1 (r+1+d) =
      evenRatio (Ideal.absNorm (Ideal.span {p})) a X V ^ r *
        (-eta*(Ideal.absNorm (Ideal.span {p}) -1)*X*W*V^(d+1)) := by
  unfold principalMarkedTerm
  rw [ite_eq_right (by omega), show 1+3*(2*r)-1=6*r by omega,
    unramified_squarefree_kone p hp hg hc, ite_eq_left (by omega)]
  have hQ := (primeNorm_ne_zero p hp)
  have hG := (firstGauss_ne_zero p hp hg hc)
  have hC := (localGamma_conjugate_three_sq p hp hg hc)
  have ho := (actualSextic_neg_one_sq _ hg)
  have hω : (OAI.CompletedGauss.actualSextic (Ideal.span {p}) hg) (-1) ≠ 0 := by grind
  unfold weightedScalar
  rw [localCubePhase_even (Star.star (OAI.SevenEighths.ProbePrimePower.localGamma p ⋯ hg 3)) ((OAI.CompletedGauss.actualSextic (Ideal.span {p}) hg) (-1)) hC ho]
  simp only [one_mul, pow_one]
  unfold evenRatio
  simp only [mul_pow, div_pow, pow_add, pow_mul]
  field_simp
  ring

lemma markedTerm_squarefree_bulk_off (m) (hm : m < r+1) :
    principalMarkedTerm p hp hg eta a X W V 1 (2*r) 1 m = 0 := by
  unfold principalMarkedTerm
  rw [ite_eq_right (by omega), show 1+3*(2*r)-1=6*r by omega,
    unramified_squarefree_kone p hp hg hc, ite_eq_right (by omega), weightedScalar_zero]
