module

public import OAI.NumberTheory.DirichletL.Detector.LiftedFourier
public import OAI.NumberTheory.DirichletL.Detector.Physical

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein GaussianShiftedPartition
open ProbePrimePower

def rawFourier (a : Eis) (ha : a≠0) (F : Eis ⧸ ⟮a⟯ → ℂ) (H : Eis) : ℂ :=
  ∑' m : Eis ⧸ ⟮a⟯, F m * quotientTrace a ha (Ideal.Quotient.mk _ H * m)

section
variable (a s : Eis) (ha : a≠0)

section
variable (hs : s≠0) (F : Eis ⧸ ⟮a⟯ → ℂ) (χ : Eis ⧸ ⟮s⟯ → ℂ) (H : Eis)

theorem rawFourier_exactQuotient :
    conductorFourier a s ha hs F H =
      (Ideal.absNorm ⟮s⟯:ℂ) *
        (if h : s∣H then rawFourier a ha F (exactQuotient H s h) else 0) := by
  by_cases h : s∣H
  · rw [dite_eq_left h]
    conv_lhs => rw [exactQuotient_spec H s h]
    apply conductorFourier_lift
  · rw [dite_eq_right h, mul_zero]
    by_contra hn
    exact h <| conductorFourier_support a s ha hs F H hn

def congruenceCoefficient : ℂ :=
  ∑' d : Eis ⧸ ⟮s⟯, χ d *
    (if h : s ∣ H-a*representative s d then
      rawFourier a ha F (exactQuotient (H-a*representative s d) s h) else 0)

end

variable (hs : s≠0)

lemma trace_split_product (H m d : Eis) :
    quotientTrace (a*s) (mul_ne_zero ha hs) (Ideal.Quotient.mk _ <| H*m) *
      quotientTrace s hs (Ideal.Quotient.mk _ <| (-m)*d) =
    quotientTrace (a*s) (mul_ne_zero ha hs) (Ideal.Quotient.mk _ <| (H-a*d)*m) := by
  have he := quotientTrace_split_frequency s a hs ha H d m
  simp only [quotientTrace_mk] at he ⊢
  simpa only [mul_comm s a] using he.symm

variable (F : Eis ⧸ ⟮a⟯ → ℂ) (χ : Eis ⧸ ⟮s⟯ → ℂ) (H : Eis)

def fullFourier : ℂ :=
  ∑' m : Eis ⧸ ⟮a*s⟯, F (conductorReduction a s m) *
    rawFourier s hs χ (-representative (a*s) m) *
    quotientTrace (a*s) (mul_ne_zero ha hs) (Ideal.Quotient.mk _ H*m)

theorem fullFourier_eq_congruence :
    fullFourier a s ha hs F χ H =
      (Ideal.absNorm ⟮s⟯:ℂ) * congruenceCoefficient a s ha F χ H := by
  let := finite_quotient_span <| mul_ne_zero ha hs
  let := finite_quotient_span hs
  let : Fintype <| Eis ⧸ ⟮a*s⟯ := Fintype.ofFinite _
  let : Fintype <| Eis ⧸ ⟮s⟯ := Fintype.ofFinite _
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
      have ht := trace_split_product a s ha hs H (representative (a*s) m) <| representative s d
      simp only [map_mul, representative_spec] at ht
      rw [← ht]
      ring
    _ = _ := by rw [rawFourier_exactQuotient]; ring

end

theorem rawFourier_norm_le (a : Eis) (ha : a≠0) (F : Eis ⧸ ⟮a⟯ → ℂ)
    (hF : ∀ m, ‖F m‖≤1) (H : Eis) :
    ‖rawFourier a ha F H‖ ≤ 𝒩 ⟮a⟯ := by
  let := finite_quotient_span ha
  let : Fintype <| Eis ⧸ ⟮a⟯ := Fintype.ofFinite _
  rw [rawFourier, tsum_fintype]
  calc
    _ ≤ ∑ _m : Eis ⧸ ⟮a⟯, (1:ℝ) :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro m hm
      rw [norm_mul, AddChar.norm_apply, mul_one]
      exact hF m
    _ = _ := by simp [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

theorem congruenceCoefficient_norm_le (a s : Eis) (ha : a≠0) (hs : s≠0)
    (F : Eis ⧸ ⟮a⟯ → ℂ) (χ : Eis ⧸ ⟮s⟯ → ℂ)
    (hF : ∀ m, ‖F m‖≤1) (hχ : ∀ d, ‖χ d‖≤1) (H : Eis) :
    ‖congruenceCoefficient a s ha F χ H‖ ≤
      𝒩 ⟮s⟯ * 𝒩 ⟮a⟯ := by
  let := finite_quotient_span hs
  let : Fintype <| Eis ⧸ ⟮s⟯ := Fintype.ofFinite _
  unfold congruenceCoefficient
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _d : Eis ⧸ ⟮s⟯, 𝒩 ⟮a⟯ :=
      le_trans (norm_sum_le _ _) (by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs
      · rw [norm_mul]
        exact mul_le_mul (hχ d) (rawFourier_norm_le a ha F hF _)
          (norm_nonneg _) (by norm_num) |>.trans_eq <| one_mul _
      simp)
    _ = _ := by simp [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

open CanonicalRowCompletion

section
variable (C : CalibrationData)

def calibratedNumerator (A m : Eis) : ℂ :=
  C.residueMonoid m * idealRowHom m ⟮A⟯

lemma calibratedNumerator_congr (A m n : Eis)
    (h : m-n ∈ (⟮C.generator*A⟯ : EisIdeal)) :
    calibratedNumerator C A m = calibratedNumerator C A n := by
  have hd := Ideal.mem_span_singleton.mp h
  have hb : Ideal.Quotient.mk ⟮C.generator⟯ m =
      Ideal.Quotient.mk ⟮C.generator⟯ n := by
    apply Ideal.Quotient.eq.mpr
    exact Ideal.mem_span_singleton.mpr <| dvd_mul_right C.generator A |>.trans hd
  have hA :=
    Ideal.mem_span_singleton.mpr <| dvd_mul_left A C.generator |>.trans hd
  unfold calibratedNumerator CalibrationData.residueMonoid
  simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, hb, idealRowHom_congr_mod ⟮A⟯ m n hA]

def calibratedQuotient (A : Eis)
    (m : Eis ⧸ ⟮C.generator*A⟯) : ℂ :=
  calibratedNumerator C A <| representative (C.generator*A) m

lemma calibratedQuotient_mk (A m : Eis) :
    calibratedQuotient C A (Ideal.Quotient.mk _ m) = calibratedNumerator C A m := by
  apply calibratedNumerator_congr
  exact Ideal.Quotient.eq.mp <| representative_spec _ _

end

def outerQuotient (s : Eis) (d : Eis ⧸ ⟮s⟯) : ℂ :=
  idealRowHom (representative s d) ⟮s⟯

lemma rawFourier_outer (s : Eis) (hs : s≠0) (h : Eis) :
    rawFourier s hs (outerQuotient s) h = sexticGauss s hs h := rfl

variable (C : CalibrationData)

section
variable (A s : Eis) (hA : A≠0)

def actualCongruenceCoefficient (H : Eis) : ℂ :=
  congruenceCoefficient (C.generator*A) s (mul_ne_zero C.generator_ne_zero hA)
    (calibratedQuotient C A) (outerQuotient s) H

variable (hs : s≠0) (H : Eis)

def actualPhysicalFourier : ℂ :=
  ∑' m : Eis ⧸ ⟮C.generator*A*s⟯,
    calibratedNumerator C A (representative (C.generator*A*s) m) *
    sexticGauss s hs (-representative (C.generator*A*s) m) *
    quotientTrace (C.generator*A*s) (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)
      (Ideal.Quotient.mk _ H*m)

theorem actualPhysicalFourier_eq :
    actualPhysicalFourier C A s hA hs H =
      (Ideal.absNorm ⟮s⟯:ℂ) * actualCongruenceCoefficient C A s hA H := by
  unfold actualCongruenceCoefficient
  rw [← fullFourier_eq_congruence (C.generator*A) s (mul_ne_zero C.generator_ne_zero hA) hs]
  unfold actualPhysicalFourier fullFourier
  apply tsum_congr
  intro m
  rw [rawFourier_outer]
  rw [show conductorReduction (C.generator*A) s m =
      Ideal.Quotient.mk ⟮C.generator*A⟯ (representative (C.generator*A*s) m) by
    conv_lhs => rw [← representative_spec (C.generator*A*s) m]
    rfl, calibratedQuotient_mk]

end

lemma calibratedNumerator_norm_le (A m : Eis) :
    ‖calibratedNumerator C A m‖≤1 := by
  let := ConcreteTraceCRT.finite_quotient_span C.generator_ne_zero
  let : Fintype <| Eis ⧸ ⟮C.generator⟯ := Fintype.ofFinite _
  rw [calibratedNumerator, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (QuadraticInitialBound.norm_finite_character_le_one C.residue _) |>.trans <| idealRowHom_norm _ _

theorem actualCongruenceCoefficient_norm_le (A s : Eis)
    (hA : A≠0) (hs : s≠0) (H : Eis) :
    ‖actualCongruenceCoefficient C A s hA H‖ ≤
      𝒩 ⟮s⟯ *
        𝒩 ⟮C.generator*A⟯ := by
  apply congruenceCoefficient_norm_le _ _ _ hs
  · intro m
    exact calibratedNumerator_norm_le C A _
  · intro d
    exact idealRowHom_norm _ _

end OAI.SevenEighths.ProbePhysical
