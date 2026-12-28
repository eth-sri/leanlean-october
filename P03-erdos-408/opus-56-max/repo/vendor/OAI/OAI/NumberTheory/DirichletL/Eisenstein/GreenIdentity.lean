module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.GreenIntegrals

@[expose] public noncomputable section

namespace OAI

open Filter Finset ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT NumberField Set

open scoped Classical

namespace CanonicalQuadraticSieve

theorem symmetric_truncation_scales (X₀ X T : ℝ) (hX₀ : 0 < X₀)
    (hlo : X₀/2 ≤ X) (hhi : X ≤ 2*X₀) (hT : 4 ≤ T) :
    0 < X ∧ 0 < X₀/T ∧ X₀/T ≤ X ∧ X ≤ T*X₀ ∧ 0 ≤ T^4 := by
  have hT0 : 0 < T := by linarith
  refine ⟨by linarith,div_pos hX₀ hT0,?_,?_,by positivity⟩
  · apply (div_le_iff₀ hT0).mpr
    nlinarith
  · nlinarith

theorem symmetric_truncation_scalar_bound (m) (X₀ X T : ℝ) (hX₀ : 0 < X₀)
    (hlo : X₀/2 ≤ X) (hhi : X ≤ 2*X₀) (hT : 4 ≤ T) :
    (X₀/T /X)^(m+3) + 1/(1+ T*X₀ /X)^(m+3) +
      X/(X₀/T) /(min 1 (X/(T*X₀)) ^2*(1+X*T^4/(T*X₀))^(m+3)) ≤
      (2 : ℝ)^(m+10)/T^m := by
  have hT0 : 0 < T := by linarith
  have hX : 0 < X := by linarith
  have hpow : (2/T)^(m+3) ≤ 2^(m+3)/T^m := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hT0 m)
      (pow_le_pow_right₀ (by linarith) (by omega))
  calc
    _ ≤ _ := add_le_add (add_le_add ((pow_le_pow_left₀ (by positivity) (by
        apply (div_le_iff₀ hX).mpr
        calc
          _ ≤ 2*X /T := div_le_div_of_nonneg_right (by linarith) hT0.le
          _ = 2/T *X := by ring) _).trans hpow) (by simpa  using (pow_le_pow_left₀ (by positivity) (show 1/(1+ T*X₀ /X) ≤ 2/T by
              have hz : T/2 ≤ T*X₀ /X := (le_div_iff₀ hX).mpr (by nlinarith)
              calc
                _ ≤ 1/(T/2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
                _ = 2/T := by field_simp) (m+3)).trans hpow)) (show X/(X₀/T) /(min 1 (X/(T*X₀)) ^2*(1+X*T^4/(T*X₀))^(m+3)) ≤ 8/T^m by
              calc
                _ ≤ _ :=
                  div_le_div₀ (by positivity) (show X/(X₀/T) ≤ 2*T by
                      apply (div_le_iff₀ (div_pos hX₀ hT0)).mpr
                      have he : 2*T*(X₀/T) = 2*X₀ := by field_simp
                      grind) (by positivity) (show (1/(2*T))^2*T^(m+3) ≤ min 1 (X/(T*X₀)) ^2*(1+X*T^4/(T*X₀))^(m+3) by
                      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by
                          apply le_min
                          · apply (div_le_iff₀ (by positivity)).mpr
                            linarith
                          · apply (le_div_iff₀ (mul_pos hT0 hX₀)).mpr
                            have he : 1/(2*T)*(T*X₀)=X₀/2 := by field_simp
                            grind) 2)
                        (pow_le_pow_left₀ hT0.le (by
                            have ht2 : 2 ≤ T^2 := by nlinarith
                            have ht4 : 2*T^2 ≤ T^4 := by nlinarith
                            linarith [(le_div_iff₀ (mul_pos hT0 hX₀)).mpr (show T*(T*X₀) ≤ X*T^4 by nlinarith)]) (m+3)) (by positivity) (by positivity))
                _ = _ := by rw [pow_add]; field_simp; ring)
    _ = (2*(2 : ℝ)^(m+3)+8)/T^m := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by
        have hm : 1 ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
        rw [pow_add,pow_add]
        norm_num
        nlinarith) (by positivity)

end CanonicalQuadraticSieve

namespace SecondPassArithmetic

section

open ConcreteTraceCRT (eisEmbedding)

def normLogBin (u)  := ⌊Real.log u⌋₊

section
variable (j : ℕ)

def normLogScale  := Real.exp j

lemma normLogScale_pos : 0 < normLogScale j := Real.exp_pos _

lemma normLogScale_ge_one : 1 ≤ normLogScale j :=
  Real.one_le_exp (by positivity)

end

lemma normLogBin_scale_bounds (u) (hu : 1 ≤ u) :
    normLogScale (normLogBin u) ≤ u ∧
      u ≤ normLogScale (normLogBin u) * Real.exp 1 := by
  have hu0 : 0 < u := by linarith
  constructor
  · have h := Real.exp_le_exp.mpr (Nat.floor_le (Real.log_nonneg hu))
    simpa only [Real.exp_log hu0, normLogScale, normLogBin] using h
  · have h := Real.exp_le_exp.mpr (Nat.lt_floor_add_one (Real.log u)).le
    simpa only [Real.exp_log hu0, Real.exp_add, normLogScale, normLogBin] using h

lemma normLogBin_mono {u v } (hu : 0 < u) (huv : u ≤ v) :
    normLogBin u ≤ normLogBin v := Nat.floor_mono (Real.log_le_log hu huv)

lemma element_norm_ge_one (a : O) (ha : a ≠ 0) : 1 ≤ ‖eisEmbedding a‖^2 := by
  rw [eisEmbedding_norm_sq_eq_absNorm_span]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
    rwa [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot])
