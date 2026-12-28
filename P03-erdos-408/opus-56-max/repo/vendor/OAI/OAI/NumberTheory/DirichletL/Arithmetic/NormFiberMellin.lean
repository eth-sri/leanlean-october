module

public import OAI.NumberTheory.DirichletL.Mellin.LocalNonvanishing

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding

namespace ShortDraftHeckeBridge

noncomputable def chiMinusThree : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

noncomputable def baseChangeWeight (I : Ideal O)  :=
  UniqueFactorizationMonoid.moebius I * χ (Ideal.absNorm I)

theorem baseChangeWeight_prime
    (P) (hP : Prime P) :
    baseChangeWeight χ P = -χ (Ideal.absNorm P) := by
  rw [baseChangeWeight, hP.irreducible.moebius_eq]
  norm_num

noncomputable def invCharAF : ArithmeticFunction ℂ :=
  (toArithmeticFunction (χ ·)).pmul ArithmeticFunction.moebius

theorem invCharAF_apply
    {n } (hn : n ≠ 0) :
    invCharAF χ n = χ n * ArithmeticFunction.moebius n := by
  change ((toArithmeticFunction (χ ·)).pmul
    ArithmeticFunction.moebius) n = _
  rw [ArithmeticFunction.pmul_apply]
  simp [toArithmeticFunction, hn]

private theorem invCharAF_mult :
    (invCharAF χ).IsMultiplicative := (χ.isMultiplicative_toArithmeticFunction).pmul
    ArithmeticFunction.isMultiplicative_moebius.intCast

end

section
variable {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)

noncomputable def pairAF  :=
  invCharAF χ * invCharAF ψ

theorem pairAF_mult :
    (pairAF χ ψ).IsMultiplicative :=
  (invCharAF_mult χ).mul (invCharAF_mult ψ)

theorem normFiber_eq_pair_of_prime_powers
    (weight)
    (hb : (toArithmeticFunction (normFiberCoeff weight)).IsMultiplicative)
    (hlocal : ∀ p k, p.Prime →
      (toArithmeticFunction (normFiberCoeff weight)) (p ^ k) =
        pairAF χ ψ (p ^ k))
    (n) (hn : n ≠ 0) :
    normFiberCoeff weight n = pairInverseCoeff χ ψ n := by
  calc
    _ = _ := by
      simp [toArithmeticFunction, hn]
    _ = _ := congrFun (congrArg DFunLike.coe ((ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
              _ hb _ (pairAF_mult χ ψ)).2 hlocal)) n
    _ = _ := by
        rw [pairAF, ← ArithmeticFunction.coe_mul]
        apply congrFun
        exact LSeries.convolution_congr
          (fun {k} hk => invCharAF_apply χ hk)
          (fun {k} hk => invCharAF_apply ψ hk)

section
variable {p : ℕ} (hp : p.Prime)
include hp

theorem pairAF_prime :
    pairAF χ ψ p = -(χ p + ψ p) := by
  rw [pairAF, ArithmeticFunction.mul_apply]
  conv_lhs => rw [Nat.sum_divisorsAntidiagonal
    (fun a b => invCharAF χ a * invCharAF ψ b)]
  rw [hp.divisors, Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton]
  simp [Nat.div_one, Nat.div_self hp.pos, show invCharAF χ 1 = 1 from (invCharAF_mult χ).map_one, (invCharAF_mult ψ).map_one, show invCharAF χ p = -χ p by
      rw [invCharAF_apply χ hp.ne_zero, ArithmeticFunction.moebius_apply_prime hp]
      simp, show invCharAF ψ p = -ψ p by
      rw [invCharAF_apply ψ hp.ne_zero, ArithmeticFunction.moebius_apply_prime hp]
      simp]

theorem pairAF_prime_sq :
    pairAF χ ψ (p ^ 2) = χ p * ψ p := by
  have h1χ : invCharAF χ 1 = 1 := (invCharAF_mult χ).map_one
  have hpχ : invCharAF χ p = -χ p := by
    rw [invCharAF_apply χ hp.ne_zero, ArithmeticFunction.moebius_apply_prime hp]
    simp
  have hpψ : invCharAF ψ p = -ψ p := by
    rw [invCharAF_apply ψ hp.ne_zero, ArithmeticFunction.moebius_apply_prime hp]
    simp
  have hp2χ : invCharAF χ (p ^ 2) = 0 := by
    rw [invCharAF_apply χ (pow_ne_zero 2 hp.ne_zero),
      ArithmeticFunction.moebius_apply_prime_pow hp (by decide)]
    simp
  have hp2ψ : invCharAF ψ (p ^ 2) = 0 := by
    rw [invCharAF_apply ψ (pow_ne_zero 2 hp.ne_zero),
      ArithmeticFunction.moebius_apply_prime_pow hp (by decide)]
    simp
  rw [pairAF, ArithmeticFunction.mul_apply]
  conv_lhs => rw [Nat.sum_divisorsAntidiagonal
    (fun a b => invCharAF χ a * invCharAF ψ b)]
  rw [show (p ^ 2).divisors = {1, p, p ^ 2} by
      ext x
      rw [Nat.mem_divisors_prime_pow hp 2]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨j, hj, rfl⟩
        interval_cases j <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, by simp⟩
        · exact ⟨1, by decide, by simp⟩
        grind]
  have hpge : 2 ≤ p := hp.two_le
  have h1p2 : 1 ≠ p ^ 2 := by nlinarith
  have hpp2 : p ≠ p ^ 2 := by nlinarith
  rw [Finset.sum_insert (by grind), Finset.sum_insert (by grind), Finset.sum_singleton]
  have hdivp : p ^ 2 / p = p := by simp [pow_two, hp.pos]
  grind

end

end

theorem chiMinusThree_two : chiMinusThree (2 : ℕ) = -1 := by
  change (quadraticChar (ZMod 3) 2 : ℂ) = -1
  rw [quadraticChar_eq_pow_of_char_ne_two (show ringChar (ZMod 3) ≠ 2 by
      rw [ZMod.ringChar_zmod_n]
      decide) (by decide)]
  simp [show (2 : ZMod 3) ≠ 1 by decide]

theorem chiMinusThree_ne_one : chiMinusThree ≠ 1 := by
  intro h
  have hh := congrArg (fun ξ => ξ (2 : ℕ)) h
  rw [chiMinusThree_two] at hh
  rw [MulChar.one_apply (by decide)] at hh
  norm_num at hh
