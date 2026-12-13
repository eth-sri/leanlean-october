module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.GreenIntegrals

@[expose] public noncomputable section

namespace OAI
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CanonicalQuadraticSieve

variable (m : ℕ) (X₀ X T : ℝ) (hX₀ : 0 < X₀) (hlo : X₀/2 ≤ X) (hhi : X ≤ 2*X₀) (hT : 4 ≤ T)
include hX₀ hlo hhi hT

theorem symmetric_truncation_scales :
    0 < X ∧ 0 < X₀/T ∧ X₀/T ≤ X ∧ X ≤ T*X₀ ∧ 0 ≤ T^4 := by
  have hT0 : 0 < T := by linarith
  refine ⟨by linarith,div_pos hX₀ hT0,?_,?_,by positivity⟩
  · apply div_le_iff₀ hT0 |>.mpr
    nlinarith
  · nlinarith

theorem symmetric_truncation_scalar_bound :
    ((X₀/T)/X)^(m+3) + 1/(1+(T*X₀)/X)^(m+3) +
      (X/(X₀/T))/((min 1 <| X/(T*X₀))^2*(1+X*T^4/(T*X₀))^(m+3)) ≤
      (2 : ℝ)^(m+10)/T^m := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hX : 0 < X := by linarith
  have hratio : (X₀/T)/X ≤ 2/T := by
    apply (div_le_iff₀ hX).mpr
    calc
      _ ≤ (2*X)/T := div_le_div_of_nonneg_right (by linarith) hT0.le
      _ = _ := by ring
  have hinv : 1/(1+(T*X₀)/X) ≤ 2/T := by
    have hz : T/2 ≤ (T*X₀)/X := (le_div_iff₀ hX).mpr <| by nlinarith
    calc
      _ ≤ 1/(T/2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) <| by linarith
      _ = _ := by field_simp
  have hpow : (2/T)^(m+3) ≤ (2 : ℝ)^(m+3)/T^m := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hT0 m)
      <| pow_le_pow_right₀ hT1 (by omega : m ≤ m+3)
  have h₁ :=
    (pow_le_pow_left₀ (by positivity) hratio _).trans hpow
  have h₂ : 1/(1+(T*X₀)/X)^(m+3) ≤ (2 : ℝ)^(m+3)/T^m := by
    simpa only [div_pow,one_pow] using (pow_le_pow_left₀ (by positivity) hinv (m+3)).trans hpow
  have hnum : X/(X₀/T) ≤ 2*T := by
    apply (div_le_iff₀ (div_pos hX₀ hT0)).mpr
    rw [show 2*T*(X₀/T) = 2*X₀ by field_simp]
    exact hhi
  have hmin : 1/(2*T) ≤ min 1 (X/(T*X₀)) := by
    apply le_min
    · bound
    · apply (le_div_iff₀ (mul_pos hT0 hX₀)).mpr
      rwa [show 1/(2*T)*(T*X₀)=X₀/2 by field_simp]
  have hfreq : T ≤ 1+X*T^4/(T*X₀) := by
    have ht2 : 2 ≤ T^2 := by nlinarith
    have ht4 : 2*T^2 ≤ T^4 := by nlinarith [sq_nonneg (T^2-2)]
    have hprod : T*(T*X₀) ≤ X*T^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sq_nonneg <| T^2)]
    have hh := (le_div_iff₀ (mul_pos hT0 hX₀)).mpr hprod
    linarith
  have hden := mul_le_mul (pow_le_pow_left₀ (by positivity) hmin 2)
      (pow_le_pow_left₀ hT0.le hfreq <| m+3) (by positivity) <| by positivity
  have h₃ : (X/(X₀/T))/((min 1 <| X/(T*X₀))^2*(1+X*T^4/(T*X₀))^(m+3)) ≤ 8/T^m := le_of_le_of_eq (div_le_div₀ (by positivity) hnum (by positivity) hden) <| by rw [pow_add]; field_simp; ring
  calc
    _ ≤ (2*(2 : ℝ)^(m+3)+8)/T^m :=
      le_of_le_of_eq (add_le_add (add_le_add h₁ h₂) h₃) <| by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by
      have hm : 1 ≤ (2 : ℝ)^m := one_le_pow₀ <| by norm_num
      rw [pow_add,pow_add]
      norm_num
      nlinarith) <| by positivity

end CanonicalQuadraticSieve

namespace SecondPassArithmetic

section
open FirstPassCubeLabels (primeProductNorm)

def normLogBin (u : ℝ) : ℕ := ⌊Real.log u⌋₊

section
variable (j : ℕ)

def normLogScale : ℝ := Real.exp (j : ℝ)
lemma normLogScale_pos : 0 < normLogScale j := Real.exp_pos _

lemma normLogScale_ge_one : 1 ≤ normLogScale j :=
  Real.one_le_exp <| by positivity

end

lemma normLogBin_scale_bounds (u : ℝ) (hu : 1 ≤ u) :
    normLogScale (normLogBin u) ≤ u ∧
      u ≤ normLogScale (normLogBin u) * Real.exp 1 := by
  have hu0 : 0 < u := by linarith
  constructor
  · simpa only [Real.exp_log hu0, normLogScale, normLogBin] using (Real.exp_le_exp.mpr <| Nat.floor_le <| Real.log_nonneg hu)
  · simpa only [Real.exp_log hu0, Real.exp_add, normLogScale, normLogBin] using (Real.exp_le_exp.mpr (Nat.lt_floor_add_one <| Real.log u).le)

lemma normLogBin_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    normLogBin u ≤ normLogBin v := Nat.floor_mono <| Real.log_le_log hu huv

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]

lemma element_norm_ge_one (a : O) (ha : a ≠ 0) : 1 ≤ ‖eisEmbedding a‖^2 := by
  rw [eisEmbedding_norm_sq_eq_absNorm_span]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| show Ideal.absNorm ⟮a⟯ ≠ 0 by
    simp [*]

end

end SecondPassArithmetic

end OAI
