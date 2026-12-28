module

public import OAI.NumberTheory.DirichletL.Detector.Sextic

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePrimePower

open GaussianShiftedPartition

local notation "O" => ActualEisensteinCubic.O

section
variable (a b : O) (h : b ∣ a)

def exactQuotient  := Classical.choose h

lemma exactQuotient_spec : a = b * exactQuotient a b h :=
  Classical.choose_spec h

end

lemma exactQuotient_eq (a b c) (h : b ∣ a) (hb : b ≠ 0) (he : a = b*c) :
    exactQuotient a b h = c := by
  apply mul_left_cancel₀ hb
  exact (exactQuotient_spec a b h).symm.trans he

variable (p : O)

section
variable (hp : p ≠ 0) (χ : MulChar (O ⧸ Ideal.span {p}) ℂ) (n : ℕ)

def positiveScalar (k j)  :=
  if k = 0 then primePowerGauss p hp (χ^(n+1)) n (p^j)
  else ∑' d : O ⧸ Ideal.span {p^k},
    if h : p^k ∣ p^j-p^(n+1)*representative (p^k) d then
      (χ^k) (Ideal.Quotient.mk (Ideal.span {p}) (representative (p^k) d)) *
        primePowerGauss p hp (χ^(n+1)) n
          (exactQuotient (p^j-p^(n+1)*representative (p^k) d) (p^k) h)
    else 0

@[simp] theorem positiveScalar_kzero (j : ℕ) :
    positiveScalar p hp χ n 0 j = primePowerGauss p hp (χ^(n+1)) n (p^j) := by
  simp only [positiveScalar, ite_true]

end

theorem positiveScalar_kone_jzero (hp : Prime p)
    (χ) (n) :
    positiveScalar p hp.ne_zero χ n 1 0 = 0 := by
  simp only [positiveScalar, Nat.one_ne_zero, ite_false]
  rw [pow_one]
  refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
  intro d
  rw [dite_eq_right]
  intro hd
  exact hp.not_isUnit (isUnit_iff_dvd_one.mpr (by
      have := dvd_add hd (show p ∣ p^(n+1)*representative p d from (dvd_pow_self p (by omega)).mul_right _)
      grind))

variable (hp : p ≠ 0)

theorem positiveScalar_kone_convolution
    (χ) (n j) :
    positiveScalar p hp χ n 1 (j+1) = scalarKOne p hp χ (χ^(n+1)) n (p^j) := by
  simp only [positiveScalar, Nat.one_ne_zero, ite_false, scalarKOne]
  rw [pow_one]
  simp only [pow_one]
  apply tsum_congr
  intro d
  have he : p^(j+1)-p^(n+1)*representative p d = p*(p^j-p^n*representative p d) := by
    ring
  have hd : p ∣ p^(j+1)-p^(n+1)*representative p d := ⟨_,he⟩
  rw [dite_eq_left hd, exactQuotient_eq _ _ _ hd hp he, representative_spec]

theorem positiveScalar_kone
    [(Ideal.span {p} : Ideal O).IsMaximal]
    (χ) (n j) :
    positiveScalar p hp χ n 1 (j+1) =
      χ⁻¹ (-1) * primeGauss p hp χ 1 * primePowerGauss p hp (χ^n) n (p^j) := by
  rw [positiveScalar_kone_convolution, scalarKOne_eq]
  have he : χ^(n+1)*χ⁻¹ = χ^n := by rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one]
  grind
