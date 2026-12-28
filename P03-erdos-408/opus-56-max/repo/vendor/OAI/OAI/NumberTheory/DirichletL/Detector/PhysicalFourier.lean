module

public import OAI.NumberTheory.DirichletL.Detector.LiftedFourier
public import OAI.NumberTheory.DirichletL.Detector.Physical

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ConcreteTraceCRT CubicEisenstein GaussianShiftedPartition ProbePrimePower

local notation "O" => ActualEisensteinCubic.O

variable (a : O)

def rawFourier (ha : a≠0) (F : O ⧸ Ideal.span {a} → ℂ) (H)  :=
  ∑' m : O ⧸ Ideal.span {a}, F m * quotientTrace a ha (Ideal.Quotient.mk _ H * m)

section
variable (s : O) (ha : a≠0)

theorem rawFourier_exactQuotient (hs : s≠0)
    (F) (H) :
    conductorFourier a s ha hs F H =
      Ideal.absNorm (Ideal.span {s}) *
        if h : s∣H then rawFourier a ha F (exactQuotient H s h) else 0 := by
  by_cases h : s∣H
  · rw [dite_eq_left h]
    conv_lhs => rw [exactQuotient_spec H s h]
    exact conductorFourier_lift a s ha hs F _
  · rw [dite_eq_right h, mul_zero]
    by_contra hn
    exact h (conductorFourier_support a s ha hs F H hn)

def congruenceCoefficient
    (F) (χ : O ⧸ Ideal.span {s} → ℂ) (H)  :=
  ∑' d : O ⧸ Ideal.span {s}, χ d *
    if h : s ∣ H-a*representative s d then
      rawFourier a ha F (exactQuotient (H-a*representative s d) s h) else 0

section
variable (hs : s≠0) (F : (O ⧸ Ideal.span {a}) → ℂ) (χ : (O ⧸ Ideal.span {s}) → ℂ) (H : O)

def fullFourier  :=
  ∑' m : O ⧸ Ideal.span {a*s}, F (conductorReduction a s m) *
    rawFourier s hs χ (-representative (a*s) m) *
    quotientTrace (a*s) (mul_ne_zero ha hs) (Ideal.Quotient.mk _ H*m)

theorem fullFourier_eq_congruence :
    fullFourier a s ha hs F χ H =
      Ideal.absNorm (Ideal.span {s}) * congruenceCoefficient a s ha F χ H := by
  let : Finite (O ⧸ Ideal.span {a*s}) := finite_quotient_span (mul_ne_zero ha hs)
  let : Finite (O ⧸ Ideal.span {s}) := finite_quotient_span hs
  let : Fintype (O ⧸ Ideal.span {a*s}) := Fintype.ofFinite _
  let : Fintype (O ⧸ Ideal.span {s}) := Fintype.ofFinite _
  unfold fullFourier rawFourier
  simp_rw [tsum_fintype, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold congruenceCoefficient
  rw [tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  calc
    _ = χ d * conductorFourier a s ha hs F (H-a*representative s d) := by
      rw [conductorFourier, tsum_fintype, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have ht := show quotientTrace (a*s) (mul_ne_zero ha hs) (Ideal.Quotient.mk _ (H* representative (a*s) m)) * quotientTrace s hs (Ideal.Quotient.mk _ (- representative (a*s) m * representative s d)) = quotientTrace (a*s) (mul_ne_zero ha hs) (Ideal.Quotient.mk _ ((H-a* representative s d)* representative (a*s) m)) by
          have he := quotientTrace_split_frequency s a hs ha H (representative s d) (representative (a*s) m)
          simp only [quotientTrace_mk] at he ⊢
          simpa only [mul_comm s a] using he.symm
      simp only [map_mul, representative_spec] at ht
      rw [← ht]
      ring
    _ = _ := by rw [rawFourier_exactQuotient]; ring

end

end

theorem rawFourier_norm_le (ha : a≠0) (F)
    (hF : ∀ m, ‖F m‖≤1) (H) :
    ‖rawFourier a ha F H‖ ≤ Ideal.absNorm (Ideal.span {a}) := by
  let := finite_quotient_span ha
  let : Fintype (O ⧸ Ideal.span {a}) := Fintype.ofFinite _
  rw [rawFourier, tsum_fintype]
  calc
    _ ≤ _ :=
      norm_sum_le _ _
    _ ≤ ∑ _m : O ⧸ Ideal.span {a}, 1 := by
      apply Finset.sum_le_sum
      intro m hm
      rw [norm_mul, AddChar.norm_apply, mul_one]
      exact hF m
    _ = _ := by simp [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

theorem congruenceCoefficient_norm_le (s) (ha : a≠0) (hs : s≠0)
    (F) (χ)
    (hF : ∀ m, ‖F m‖≤1) (hχ : ∀ d, ‖χ d‖≤1) (H) :
    ‖congruenceCoefficient a s ha F χ H‖ ≤
      Ideal.absNorm (Ideal.span {s}) * Ideal.absNorm (Ideal.span {a}) := by
  let := finite_quotient_span hs
  let : Fintype (O ⧸ Ideal.span {s}) := Fintype.ofFinite _
  unfold congruenceCoefficient
  rw [tsum_fintype]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs
      · rw [norm_mul]
        exact (mul_le_mul (hχ d) (rawFourier_norm_le a ha F hF _)
          (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      simp
    _ = _ := by simp [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
