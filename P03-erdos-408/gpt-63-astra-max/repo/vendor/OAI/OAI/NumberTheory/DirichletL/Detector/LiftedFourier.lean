module

public import OAI.NumberTheory.DirichletL.Detector.PrimePower
public import OAI.NumberTheory.DirichletL.Moments.Canonical

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePrimePower
open ActualEisensteinCubic CubicEisenstein

section
variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]

theorem primePowerGauss_at_pow_nonprincipal
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (hχ : χ ≠ 1) (n j : ℕ) :
    primePowerGauss p hp.ne_zero χ n (p ^ j) =
      if j = n then (Ideal.absNorm ⟮p⟯ : ℂ) ^ n * primeGauss p hp.ne_zero χ 1
      else 0 := by
  by_cases he : j = n
  · subst j
    rw [ite_eq_left rfl]
    simpa using primePowerGauss_lift p hp.ne_zero χ n 1
  rw [ite_eq_right he]
  rcases lt_or_gt_of_ne he with hjn | hnj
  · apply primePowerGauss_zero_off_support
    rw [pow_dvd_pow_iff hp.ne_zero hp.not_isUnit]
    omega
  · have heq : p ^ j = p ^ n * p ^ (j - n) := by rw [← pow_add, Nat.add_sub_of_le <| Nat.le_of_lt hnj]
    rw [heq]
    apply primePowerGauss_nonprincipal_extra_divisibility p hp.ne_zero χ hχ
    exact dvd_pow_self p <| by omega

theorem primePowerGauss_at_pow_principal
    (hψ : quotientTrace p hp.ne_zero ≠ 1) (n j : ℕ) :
    primePowerGauss p hp.ne_zero 1 n (p ^ j) =
      (if n + 1 ≤ j then (Ideal.absNorm ⟮p⟯ : ℂ) ^ (n + 1) else 0) -
      (if n ≤ j then (Ideal.absNorm ⟮p⟯ : ℂ) ^ n else 0) := by
  let : Field <| Eis ⧸ ⟮p⟯ := Ideal.Quotient.field _
  let := ConcreteTraceCRT.finite_quotient_span hp.ne_zero
  have hcard : (Nat.card (Eis ⧸ ⟮p⟯)ˣ : ℂ) =
      (Ideal.absNorm ⟮p⟯ : ℂ) - 1 := by
    rw [Nat.card_units, Nat.cast_sub (Nat.card_pos : 0 < Nat.card (Eis ⧸ ⟮p⟯)),
      Nat.cast_one]
    rfl
  rcases lt_trichotomy j n with hjn | he | hnj
  · rw [ite_eq_right <| by omega, ite_eq_right <| by omega, sub_self]
    apply primePowerGauss_zero_off_support
    rw [pow_dvd_pow_iff hp.ne_zero hp.not_isUnit]
    omega
  · subst j
    simpa only [mul_one, ite_eq_right <| by simpa only [isUnit_iff_dvd_one] using hp.not_isUnit, ite_eq_right <| Nat.not_succ_le_self n,
      ite_eq_left <| le_refl n, zero_sub, mul_neg_one] using
      primePowerGauss_principal p hp.ne_zero hψ n 1
  · have hle : n ≤ j := by omega
    have heq : p ^ j = p ^ n * p ^ (j - n) := by rw [← pow_add, Nat.add_sub_of_le hle]
    rw [heq, primePowerGauss_principal, ite_eq_left <| dvd_pow_self p <| by omega, ite_eq_left (by omega : n + 1 ≤ j),
      ite_eq_left hle, hcard, pow_succ]
    ring
    exact hψ

end
open CompletedGauss ConcretePrimeRowBridge

theorem actualSextic_pow_eq_one_iff (P : EisIdeal) [P.IsMaximal]
    (hg : goodLambda ∉ P) (hc : ringChar (Eis ⧸ P) ≠ 2) (n : ℕ) :
    actualSextic P hg ^ n = 1 ↔ 6 ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one, CenteredMomentCanonical.actualSextic_order_six P hg hc]

theorem actualSextic_primePowerGauss_at_pow (p : Eis) (hp : Prime p)
    [(⟮p⟯ : EisIdeal).IsMaximal]
    (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
    (r n j : ℕ) :
    primePowerGauss p hp.ne_zero (actualSextic ⟮p⟯ hg ^ r) n (p ^ j) =
      if 6 ∣ r then
        (if n + 1 ≤ j then (Ideal.absNorm ⟮p⟯ : ℂ) ^ (n + 1) else 0) -
        (if n ≤ j then (Ideal.absNorm ⟮p⟯ : ℂ) ^ n else 0)
      else if j = n then (Ideal.absNorm ⟮p⟯ : ℂ) ^ n *
        primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg ^ r) 1 else 0 := by
  by_cases hr : 6 ∣ r
  · rw [ite_eq_left hr, actualSextic_pow_eq_one_iff _ hg hc r |>.mpr hr]
    apply primePowerGauss_at_pow_principal p hp
    have hprim : quotientTrace p hp.ne_zero |>.IsPrimitive :=
      GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive p hp.ne_zero
    simpa using hprim (a := 1) one_ne_zero
  · rw [ite_eq_right hr]
    exact primePowerGauss_at_pow_nonprincipal p hp _
      (fun h => hr <| actualSextic_pow_eq_one_iff _ hg hc r |>.mp h) n j

open scoped Classical
open GaussianShiftedPartition

section
variable (a b : Eis) (h : b ∣ a)

def exactQuotient : Eis := Classical.choose h

lemma exactQuotient_spec : a = b * exactQuotient a b h :=
  Classical.choose_spec h

end

lemma exactQuotient_eq (a b c : Eis) (h : b ∣ a) (hb : b ≠ 0) (he : a = b*c) :
    exactQuotient a b h = c := by
  apply mul_left_cancel₀ hb
  exact exactQuotient_spec a b h |>.symm.trans he

section
variable (p : Eis)

section
variable (hp : p ≠ 0) (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ)

def positiveScalar (n k j : ℕ) : ℂ :=
  if k = 0 then primePowerGauss p hp (χ^(n+1)) n <| p^j
  else ∑' d : Eis ⧸ ⟮p^k⟯,
    if h : p^k ∣ p^j-p^(n+1)*representative (p^k) d then
      (χ^k) (Ideal.Quotient.mk ⟮p⟯ <| representative (p^k) d) *
        primePowerGauss p hp (χ^(n+1)) n
          (exactQuotient (p^j-p^(n+1)*representative (p^k) d) (p^k) h)
    else 0

@[simp] theorem positiveScalar_kzero (n j : ℕ) :
    positiveScalar p hp χ n 0 j = primePowerGauss p hp (χ^(n+1)) n (p^j) := rfl

end

theorem positiveScalar_kone_jzero (hp : Prime p)
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (n : ℕ) :
    positiveScalar p hp.ne_zero χ n 1 0 = 0 := by
  simp only [positiveScalar, Nat.one_ne_zero, ite_false]
  rw [pow_one]
  simp only [pow_zero, pow_one]
  refine tsum_congr (g := fun _ => (0:ℂ)) ?_ |>.trans tsum_zero
  intro d
  rw [dite_eq_right]
  intro hd
  have hd2 : p ∣ p^(n+1)*representative p d :=
    dvd_pow_self p (by omega : n+1 ≠ 0) |>.mul_right _
  exact hp.not_isUnit <| isUnit_iff_dvd_one.mpr <| by
    have := dvd_add hd hd2
    simpa only [sub_add_cancel] using this

section
variable (hp : p ≠ 0)

theorem positiveScalar_kone_convolution
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (n j : ℕ) :
    positiveScalar p hp χ n 1 (j+1) = scalarKOne p hp χ (χ^(n+1)) n (p^j) := by
  simp only [positiveScalar, Nat.one_ne_zero, ite_false, scalarKOne]
  rw [pow_one]
  simp only [pow_one]
  apply tsum_congr
  intro d
  have he : p^(j+1)-p^(n+1)*representative p d = p*(p^j-p^n*representative p d) := by
    simp only [pow_succ]
    ring
  have hd : p ∣ p^(j+1)-p^(n+1)*representative p d := ⟨_,he⟩
  rw [dite_eq_left hd, exactQuotient_eq _ _ _ hd hp he, representative_spec]

theorem positiveScalar_kone [(⟮p⟯ : EisIdeal).IsMaximal]
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (n j : ℕ) :
    positiveScalar p hp χ n 1 (j+1) =
      χ⁻¹ (-1) * primeGauss p hp χ 1 * primePowerGauss p hp (χ^n) n (p^j) := by
  rw [positiveScalar_kone_convolution, scalarKOne_eq]
  rw [show χ^(n+1)*χ⁻¹ = χ^n by rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one]]

end

variable (hp : Prime p) (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ)

section
variable (n k : ℕ) (h : Eis)

theorem primePowerGauss_lift_add :
    primePowerGauss p hp.ne_zero χ (n+k) (p^k*h) =
      (Ideal.absNorm ⟮p⟯:ℂ)^k * primePowerGauss p hp.ne_zero χ n h := by
  by_cases hd : p^n ∣ h
  · obtain ⟨a, rfl⟩ := hd
    rw [show p^k*(p^n*a) = p^(n+k)*a by rw [pow_add]; ring, primePowerGauss_lift, primePowerGauss_lift, pow_add]
    ring
  · rw [primePowerGauss_zero_off_support _ _ _ _ _ <| by
        rw [pow_add, mul_comm (p^n) <| p^k, mul_dvd_mul_iff_left <| pow_ne_zero _ hp.ne_zero]
        exact hd,
      primePowerGauss_zero_off_support _ _ _ _ _ hd, mul_zero]

theorem gauss_exactQuotient_lift :
    (if hd : p^k ∣ h then primePowerGauss p hp.ne_zero χ n (exactQuotient h (p^k) hd) else 0) =
      ((Ideal.absNorm ⟮p⟯:ℂ)^k)⁻¹ * primePowerGauss p hp.ne_zero χ (n+k) h := by
  have hq : (Ideal.absNorm ⟮p⟯:ℂ) ≠ 0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  by_cases hd : p^k ∣ h
  · rw [dite_eq_left hd]
    conv_rhs => rw [exactQuotient_spec h (p^k) hd]
    rw [primePowerGauss_lift_add p hp, ← mul_assoc, inv_mul_cancel₀ <| pow_ne_zero _ hq, one_mul]
  · rw [dite_eq_right hd]
    have hnd : ¬p^(n+k) ∣ h := fun he => hd <| (show p^k ∣ p^(n+k) from ⟨p^n, by ring⟩).trans he
    rw [primePowerGauss_zero_off_support _ _ _ _ _ hnd, mul_zero]

end

theorem positiveScalar_full_lift (n k j : ℕ) (hk : k ≠ 0) :
    positiveScalar p hp.ne_zero χ n k j =
      ((Ideal.absNorm ⟮p⟯:ℂ)^k)⁻¹ *
        ∑' d : Eis ⧸ ⟮p^k⟯,
          (χ^k) (Ideal.Quotient.mk _ <| representative (p^k) d) *
            primePowerGauss p hp.ne_zero (χ^(n+1)) (n+k)
              (p^j-p^(n+1)*representative (p^k) d) := by
  rw [positiveScalar, ite_eq_right hk, ← tsum_mul_left]
  apply tsum_congr
  intro d
  have he := gauss_exactQuotient_lift p hp (χ^(n+1)) n k
    <| p^j-p^(n+1)*representative (p^k) d
  by_cases hd : p^k ∣ p^j-p^(n+1)*representative (p^k) d
  · rw [dite_eq_left hd] at he ⊢
    rw [he]
    ring
  grind

end

lemma quotientTrace_split_frequency (a b : Eis) (ha : a ≠ 0) (hb : b ≠ 0)
    (H d v : Eis) :
    quotientTrace (a*b) (mul_ne_zero ha hb) (Ideal.Quotient.mk _ <| (H-b*d)*v) =
      quotientTrace (a*b) (mul_ne_zero ha hb) (Ideal.Quotient.mk _ <| H*v) *
        quotientTrace a ha (Ideal.Quotient.mk _ <| (-v)*d) := by
  have hs := quotientTrace_conductor_scale a b ((-v)*d) ha hb 1
  simp only [mul_one, map_one] at hs
  rw [show (H-b*d)*v = H*v+b*((-v)*d) by ring, map_add, AddChar.map_add_eq_mul, hs]

def quotientFourier (p c : Eis) (hc : c ≠ 0)
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (H : Eis) : ℂ :=
  ∑' d : Eis ⧸ ⟮c⟯, χ (Ideal.Quotient.mk _ <| representative c d) *
    quotientTrace c hc (Ideal.Quotient.mk _ <| H*representative c d)

lemma quotientFourier_congr (p a b : Eis) (ha : a ≠ 0) (hb : b ≠ 0)
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (H : Eis) (he : a=b) :
    quotientFourier p a ha χ H = quotientFourier p b hb χ H := by
  subst b
  rfl

lemma primePowerGauss_eq_quotientFourier (p : Eis) (hp : p ≠ 0)
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (n : ℕ) (H : Eis) :
    primePowerGauss p hp χ n H =
      quotientFourier p (p*p^n) (mul_ne_zero hp <| pow_ne_zero _ hp) χ H := by
  unfold primePowerGauss conductorFourier quotientFourier
  apply tsum_congr
  intro d
  have hr : conductorReduction p (p^n) d =
      Ideal.Quotient.mk ⟮p⟯ (representative (p*p^n) d) := by
    conv_lhs => rw [← representative_spec (p*p^n) d]
    rfl
  rw [hr, show Ideal.Quotient.mk ⟮p*p^n⟯ (H*representative (p*p^n) d) =
      Ideal.Quotient.mk _ H*d by rw [map_mul, representative_spec]]

end OAI.SevenEighths.ProbePrimePower
