module

public import OAI.NumberTheory.DirichletL.Detector.GaussianCompletion
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section

namespace OAI

open scoped ContDiff

namespace SevenEighths.ProbePhysical

open DyadicTransfer

section
variable (y : ℝ)

def gaussianCutoff  := (Real.smoothTransition (2-y):ℂ)

def gaussianAnnulus  := annularCutoff gaussianCutoff y

lemma gaussianCutoff_small (hy : y≤1) : gaussianCutoff y=1 := by
  simp only [gaussianCutoff,Real.smoothTransition.one_of_one_le (by linarith : 1≤2-y),Complex.ofReal_one]

lemma gaussianCutoff_large (hy : 2≤y) : gaussianCutoff y=0 := by
  simp only [gaussianCutoff,Real.smoothTransition.zero_of_nonpos (by linarith : 2-y≤0),Complex.ofReal_zero]

lemma gaussianAnnulus_small (hy : y≤1/2) : gaussianAnnulus y=0 :=
  show annularCutoff gaussianCutoff y = 0 by
      have hsmall := gaussianCutoff_small
      have hy1 : y ≤ 1 := by linarith
      simp [annularCutoff, hsmall y hy1, hsmall _ (show 2 * y ≤ 1 by linarith)]

lemma gaussianAnnulus_large (hy : 2≤y) : gaussianAnnulus y=0 :=
  annularCutoff_eq_zero_of_two_le gaussianCutoff gaussianCutoff_large hy

end

lemma gaussianAnnulus_contDiff : ContDiff ℝ ∞ gaussianAnnulus := by
  exact (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))).sub
    (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop)))

lemma gaussianAnnulus_norm (y) : ‖gaussianAnnulus y‖=(gaussianAnnulus y).re := by
  rw [show gaussianAnnulus y= (gaussianAnnulus y).re by simp [gaussianAnnulus,annularCutoff,gaussianCutoff],Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
      by_cases hy : y≤1/2
      · rw [gaussianAnnulus_small y hy]; simp
      · exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith)))]
  rfl

lemma gaussianAnnulus_partition (x) (hx : 1≤x) :
    HasSum (fun j =>gaussianAnnulus (x/ 2 ^j)) 1 := by
  obtain ⟨K,hlo,hhi⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
  convert show HasSum (fun j=>gaussianAnnulus (x/2^j)) (∑j∈ {K,K+1},gaussianAnnulus (x/2^j)) from hasSum_sum_of_ne_finset_zero (by
      intro j hj
      have hp : (0:ℝ)<2^j := by positivity
      have hj' : j≠K ∧ j≠K+1 := by simpa using hj
      by_cases hlt : j<K
      · apply gaussianAnnulus_large
        apply (le_div_iff₀ hp).mpr
        have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j+1≤K by omega)
        rw [pow_succ] at h
        linarith
      · apply gaussianAnnulus_small
        apply (div_le_iff₀ hp).mpr
        have he : 2^(K+2)=2* (2:ℝ)^(K+1) := by ring
        linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show K+2≤j by omega)]) using 1
  rw [Finset.sum_pair (by omega : K≠K+1)]
  unfold gaussianAnnulus annularCutoff
  rw [show 2*(x/2^(K+1))=x/2^K by ring,gaussianCutoff_small _ ((div_le_one (by positivity)).mpr hhi.le),
    gaussianCutoff_large _ (show 2≤2*(x/2^K) by linarith [(one_le_div (by positivity)).mpr hlo])]
  ring
