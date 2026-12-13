module

public import OAI.NumberTheory.DirichletL.Arithmetic.NormFiberMellin

@[expose] public noncomputable section

namespace OAI
open scoped Topology
open Finset
open scoped Classical LSeries.notation ArithmeticFunction.Moebius

namespace ShortDraftHeckeBridge

noncomputable def baseChangeChar {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ <| q * 3 :=
  χ.changeLevel (Nat.dvd_mul_right q 3) *
    chiMinusThree.changeLevel (Nat.dvd_mul_left 3 q)

theorem baseChangeChar_ne_one_of_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ = 1) :
    baseChangeChar χ ≠ 1 := by
  intro h
  apply not_both_principal χ
  constructor
  · simp [hχ]
  · exact h

end ShortDraftHeckeBridge

namespace ShortDraftHeckeBridge

theorem ideals_isRelPrime_of_norms_coprime (I J : Ideal O)
    (h : Ideal.absNorm I |>.Coprime <| Ideal.absNorm J) :
    IsRelPrime I J := by
  have hcast : IsCoprime ((Ideal.absNorm I : ℕ) : O)
      ((Ideal.absNorm J : ℕ) : O) := by
    simpa only [map_natCast] using
      Nat.Coprime.isCoprime h |>.map <| Int.castRingHom O
  obtain ⟨a, b, hab⟩ := hcast
  apply IsCoprime.isRelPrime
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨a * (Ideal.absNorm I : O),
    I.mul_mem_left a <| Ideal.absNorm_mem I,
    b * (Ideal.absNorm J : O),
    J.mul_mem_left b <| Ideal.absNorm_mem J, hab⟩

section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

theorem baseChangeWeight_mul_of_coprime_norms (I J : Ideal O)
    (h : Ideal.absNorm I |>.Coprime <| Ideal.absNorm J) :
    baseChangeWeight χ (I * J) =
      baseChangeWeight χ I * baseChangeWeight χ J := by
  simp only [baseChangeWeight, map_mul, ideals_isRelPrime_of_norms_coprime I J h |>.moebius_mul, Int.cast_mul, Nat.cast_mul]
  ring

theorem baseChangeChar_apply_of_coprime (n : ℕ)
    (h : n.Coprime <| q * 3) :
    baseChangeChar χ n = χ n * chiMinusThree n := by
  have hc : IsCoprime (n : ℤ) (q * 3 : ℕ) := by
    simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_mul] using h
  rw [baseChangeChar, MulChar.mul_apply]
  have hχ : χ.changeLevel (Nat.dvd_mul_right q 3) n = χ n := by
    simpa using (DirichletCharacter.changeLevel_eq_cast_of_dvd' χ
      (Nat.dvd_mul_right q 3) hc)
  rw [hχ, show chiMinusThree.changeLevel (Nat.dvd_mul_left 3 q) n =
      chiMinusThree n by
    simpa using (DirichletCharacter.changeLevel_eq_cast_of_dvd' chiMinusThree
      (Nat.dvd_mul_left 3 q) hc)]

end

theorem chiMinusThree_three : chiMinusThree (3 : ℕ) = 0 := DirichletCharacter.apply_eq_zero_iff chiMinusThree 3 |>.mpr
    <| by simp [Int.isCoprime_iff_nat_coprime]

theorem baseChangeChar_three {q : ℕ} (χ : DirichletCharacter ℂ q) :
    baseChangeChar χ (3 : ℕ) = 0 := by
  simpa using DirichletCharacter.apply_eq_zero_iff (baseChangeChar χ) 3 |>.mpr
    <| by
      intro hc
      have hn : Nat.Coprime 3 <| q * 3 := by
        simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_mul] using hc
      have hself := hn.of_dvd_right <| Nat.dvd_mul_left 3 q
      norm_num at hself

private abbrev K := CyclotomicField 3 ℚ

private instance : IsCyclotomicExtension {3} ℚ K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

private instance : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K

private theorem orderOf_mod3_eq_one {p : ℕ} (h : p % 3 = 1) :
    orderOf (p : ZMod 3) = 1 := by
  simp [ZMod.natCast_eq_natCast_iff' p 1 3 |>.2 <| by simpa using h]

private theorem orderOf_mod3_eq_two {p : ℕ} (h : p % 3 = 2) :
    orderOf (p : ZMod 3) = 2 := by
  rw [ZMod.natCast_eq_natCast_iff' p 2 3 |>.2 <| by simpa using h]
  rcases Nat.dvd_prime (by decide : Nat.Prime 2) |>.1 <| orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 3) ^ 2 = 1) with h1 | h2
  · have h21 := orderOf_eq_one_iff.mp h1
    grind
  · exact h2

private theorem degree_two : Module.finrank ℚ K = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank 3 K]
  decide

private theorem gal_card_two : Nat.card Gal(K/ℚ) = 2 := by
  rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K]
  exact degree_two

section
variable {p : ℕ} (hp : p.Prime)
include hp

private theorem not_dvd_three (hneq : p ≠ 3) : ¬ p ∣ 3 := by
  intro hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3) |>.1 hd) with h1 | h3
  · exact hp.ne_one h1
  · exact hneq h3

theorem split_count_of_mod_one (hmod : p % 3 = 1) :
    (⟮(p : ℤ)⟯.primesOver O).ncard = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hnd := not_dvd_three hp <| by
    intro heq
    subst p
    norm_num at hmod
  have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    ⟮(p : ℤ)⟯ O Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hnd,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hnd,
    orderOf_mod3_eq_one hmod, gal_card_two] at hmain
  omega

theorem inert_count_of_mod_two (hmod : p % 3 = 2) :
    (⟮(p : ℤ)⟯.primesOver O).ncard = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hnd := not_dvd_three hp <| by
    intro heq
    subst p
    norm_num at hmod
  have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    ⟮(p : ℤ)⟯ O Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hnd,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hnd,
    orderOf_mod3_eq_two hmod, gal_card_two] at hmain
  omega

end

theorem ramified_count :
    (⟮(3 : ℤ)⟯.primesOver O).ncard = 1 := by
  exact IsCyclotomicExtension.Rat.ncard_primesOver_of_prime 3 K

section
variable {p : ℕ} (hp : p.Prime)
include hp

theorem absNorm_split (hmod : p % 3 = 1)
    (P : Ideal O) [P.IsPrime] [P.LiesOver ⟮(p : ℤ)⟯] :
    Ideal.absNorm P = p := by
  let : Fact p.Prime := ⟨hp⟩
  have hnd := not_dvd_three hp <| by
    intro heq
    subst p
    norm_num at hmod
  rw [← Ideal.pow_inertiaDeg p P, show P.inertiaDeg ℤ = 1 by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg ⟮(p : ℤ)⟯ P Gal(K/ℚ),
      IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hnd,
      orderOf_mod3_eq_one hmod], pow_one]

theorem absNorm_inert (hmod : p % 3 = 2)
    (P : Ideal O) [P.IsPrime] [P.LiesOver ⟮(p : ℤ)⟯] :
    Ideal.absNorm P = p ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hnd := not_dvd_three hp <| by
    intro heq
    subst p
    norm_num at hmod
  rw [← Ideal.pow_inertiaDeg p P, show P.inertiaDeg ℤ = 2 by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg ⟮(p : ℤ)⟯ P Gal(K/ℚ),
      IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hnd,
      orderOf_mod3_eq_two hmod]]

end

theorem absNorm_ramified
    (P : Ideal O) [P.IsPrime] [P.LiesOver ⟮(3 : ℤ)⟯] :
    Ideal.absNorm P = 3 := by
  let : Fact <| Nat.Prime 3 := ⟨by decide⟩
  have hf : P.inertiaDeg ℤ = 1 := by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg ⟮(3 : ℤ)⟯ P Gal(K/ℚ)]
    exact by
      simpa using IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_prime 3 K
  rw [← Ideal.pow_inertiaDeg 3 P, hf, pow_one]

section
variable {p : ℕ} (hp : p.Prime)
include hp

theorem norm_prime_implies_over (I : Ideal O)
    (hI : Ideal.absNorm I = p) :
    I ∈ ⟮(p : ℤ)⟯.primesOver O := by
  have hprime :=
    Ideal.isPrime_of_irreducible_absNorm <| by
      rw [hI]
      exact Nat.irreducible_iff_nat_prime p |>.2 hp
  exact ⟨hprime, by
    rw [Ideal.liesOver_iff]
    rw [Ideal.under_def, algebraMap_int_eq]
    simpa [hI] using Ideal.span_singleton_absNorm (I := I) <| hI ▸ hp⟩

theorem norm_p_fiber_split (hmod : p % 3 = 1) :
    {I : Ideal O | Ideal.absNorm I = p} =
      ⟮(p : ℤ)⟯.primesOver O := by
  ext I
  constructor
  · exact norm_prime_implies_over hp I
  · intro hI
    let := hI.1
    let := hI.2
    exact absNorm_split hp hmod I

theorem norm_p_fiber_inert (hmod : p % 3 = 2) :
    {I : Ideal O | Ideal.absNorm I = p} = ∅ := by
  ext I
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hI
  have hOver := norm_prime_implies_over hp I hI
  let := hOver.1
  let := hOver.2
  have hNorm := absNorm_inert hp hmod I
  have hpge := hp.two_le
  nlinarith

end

theorem norm_three_fiber :
    {I : Ideal O | Ideal.absNorm I = 3} =
      ⟮(3 : ℤ)⟯.primesOver O := by
  ext I
  constructor
  · exact norm_prime_implies_over (by decide) I
  · intro hI
    let := hI.1
    let := hI.2
    exact absNorm_ramified I

section
variable {p : ℕ} (hp : p.Prime)
include hp

theorem norm_p_sq_fiber_inert (hmod : p % 3 = 2) :
    {I : Ideal O | Ideal.absNorm I = p ^ 2} =
      ⟮(p : ℤ)⟯.primesOver O := by
  ext I
  constructor
  · intro hI
    obtain ⟨P, hPmax, hPunder, hPdiv⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I <| by
        rw [hI]
        exact dvd_pow_self p <| by decide
    have := hPmax.isPrime
    have : P.LiesOver ⟮(p : ℤ)⟯ := ⟨hPunder.symm⟩
    obtain ⟨J, hIJ⟩ := hPdiv
    have hJN : Ideal.absNorm J = 1 := by
      have heq := congrArg Ideal.absNorm hIJ
      simp only [map_mul] at heq
      rw [hI, absNorm_inert hp hmod P] at heq
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      nlinarith
    have hJtop := Ideal.absNorm_eq_one_iff.mp hJN
    subst J
    simp only [Ideal.mul_top] at hIJ
    subst I
    exact ⟨inferInstance, inferInstance⟩
  · intro hI
    let := hI.1
    let := hI.2
    exact absNorm_inert hp hmod I

theorem norm_p_sq_split_factors (hmod : p % 3 = 1)
    (I : Ideal O) (hI : Ideal.absNorm I = p ^ 2) :
    ∃ P Q : Ideal O,
      P ∈ ⟮(p : ℤ)⟯.primesOver O ∧
      Q ∈ ⟮(p : ℤ)⟯.primesOver O ∧
      I = P * Q := by
  obtain ⟨P, hPmax, hPunder, hPdiv⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I <| by
      rw [hI]
      exact dvd_pow_self p <| by decide
  have := hPmax.isPrime
  have : P.LiesOver ⟮(p : ℤ)⟯ := ⟨hPunder.symm⟩
  obtain ⟨Q, hIQ⟩ := hPdiv
  have hQN : Ideal.absNorm Q = p := by
    have heq := congrArg Ideal.absNorm hIQ
    simp only [map_mul] at heq
    rw [hI, absNorm_split hp hmod P] at heq
    have hppos := hp.pos
    nlinarith
  exact ⟨P, Q, ⟨inferInstance, inferInstance⟩,
    norm_prime_implies_over hp Q hQN, hIQ⟩

end

theorem norm_nine_fiber_ramified :
    {I : Ideal O | Ideal.absNorm I = 9} =
      {I : Ideal O | ∃ P : Ideal O,
        P ∈ ⟮(3 : ℤ)⟯.primesOver O ∧ I = P ^ 2} := by
  ext I
  constructor
  · intro hI
    obtain ⟨P, hPmax, hPunder, hPdiv⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (by decide : Nat.Prime 3) I <| by
        rw [hI]
        decide
    have := hPmax.isPrime
    have : P.LiesOver ⟮(3 : ℤ)⟯ := ⟨hPunder.symm⟩
    obtain ⟨Q, hIQ⟩ := hPdiv
    have hQN : Ideal.absNorm Q = 3 := by
      have heq := congrArg Ideal.absNorm hIQ
      simp only [map_mul] at heq
      rw [hI, absNorm_ramified P] at heq
      omega
    have hQover := norm_prime_implies_over (by decide : Nat.Prime 3) Q hQN
    have hPover : P ∈ ⟮(3 : ℤ)⟯.primesOver O :=
      ⟨inferInstance, inferInstance⟩
    have hfinite : (⟮(3 : ℤ)⟯.primesOver O).Finite := by
      rw [← norm_three_fiber]
      exact Ideal.finite_setOfPred_absNorm_eq 3
    have hPQ := ((Set.ncard_le_one_iff hfinite).mp <| by rw [ramified_count]) hPover hQover
    refine ⟨P, hPover, ?_⟩
    rw [hIQ, ← hPQ, pow_two]
  · rintro ⟨P, hP, rfl⟩
    have := hP.1
    have := hP.2
    change Ideal.absNorm (P ^ 2) = 9
    rw [map_pow, absNorm_ramified P]
    norm_num

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

section
variable {p : ℕ} (hp : p.Prime)
include hp

theorem local_inert_p (hmod : p % 3 = 2) :
    normFiberCoeff (baseChangeWeight χ) p = 0 := by
  have hf := norm_p_fiber_inert hp hmod
  unfold normFiberCoeff
  simp [hf]

theorem local_split_p (hmod : p % 3 = 1) :
    normFiberCoeff (baseChangeWeight χ) p = -(2 : ℂ) * χ p := by
  classical
  let hf := Ideal.finite_setOfPred_absNorm_eq (S := O) p
  have hcard : hf.toFinset.card = 2 := by
    rw [← Set.ncard_eq_toFinset_card {I : Ideal O | Ideal.absNorm I = p} hf, norm_p_fiber_split hp hmod]
    exact split_count_of_mod_one hp hmod
  have hsum : normFiberCoeff (baseChangeWeight χ) p =
      ∑ I ∈ hf.toFinset, -χ p := by
    unfold normFiberCoeff
    apply Finset.sum_congr rfl
    intro I hI
    have hnorm : Ideal.absNorm I = p := hf.mem_toFinset.mp hI
    have hprime : Prime I :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp
        <| Ideal.irreducible_of_irreducible_absNorm <| by
          rw [hnorm]
          assumption
    rw [baseChangeWeight_prime χ I hprime, hnorm]
  rw [hsum]
  simp [hcard]

end

theorem local_ramified_three :
    normFiberCoeff (baseChangeWeight χ) 3 = -χ 3 := by
  classical
  let hf := Ideal.finite_setOfPred_absNorm_eq (S := O) 3
  have hcard : hf.toFinset.card = 1 := by
    rw [← Set.ncard_eq_toFinset_card {I : Ideal O | Ideal.absNorm I = 3} hf, norm_three_fiber]
    exact ramified_count
  have hsum : normFiberCoeff (baseChangeWeight χ) 3 =
      ∑ I ∈ hf.toFinset, -χ 3 := by
    unfold normFiberCoeff
    apply Finset.sum_congr rfl
    intro I hI
    have hnorm : Ideal.absNorm I = 3 := hf.mem_toFinset.mp hI
    simpa only [hnorm, Nat.cast_ofNat] using baseChangeWeight_prime χ I <| UniqueFactorizationMonoid.irreducible_iff_prime.mp
        <| Ideal.irreducible_of_irreducible_absNorm <| by
          rw [hnorm]
          exact Nat.irreducible_iff_nat_prime 3 |>.2 <| by decide
  rw [hsum]
  simp [hcard]

theorem local_inert_p_sq {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) :
    normFiberCoeff (baseChangeWeight χ) (p ^ 2) = -χ (p ^ 2) := by
  classical
  let hf := Ideal.finite_setOfPred_absNorm_eq (S := O) <| p ^ 2
  have hcard : hf.toFinset.card = 1 := by
    rw [← Set.ncard_eq_toFinset_card {I : Ideal O | Ideal.absNorm I = p ^ 2} hf,
      norm_p_sq_fiber_inert hp hmod]
    exact inert_count_of_mod_two hp hmod
  have hsum : normFiberCoeff (baseChangeWeight χ) (p ^ 2) =
      ∑ I ∈ hf.toFinset, -χ (p ^ 2) := by
    unfold normFiberCoeff
    apply Finset.sum_congr rfl
    intro I hI
    have hover : I ∈ ⟮(p : ℤ)⟯.primesOver O := by
      rw [← norm_p_sq_fiber_inert hp hmod]
      exact hf.mem_toFinset.mp hI
    have hnorm : Ideal.absNorm I = p ^ 2 := hf.mem_toFinset.mp hI
    let : I.IsPrime := hover.1
    simpa only [hnorm, Nat.cast_pow] using baseChangeWeight_prime χ I <| Ideal.prime_of_isPrime (by
      intro hbot
      have : Ideal.absNorm I = 0 := by rw [hbot]; simp
      rw [hnorm] at this
      exact pow_ne_zero 2 hp.ne_zero this) inferInstance
  rw [hsum]
  simp [hcard]

theorem local_ramified_nine :
    normFiberCoeff (baseChangeWeight χ) 9 = 0 := by
  classical
  let hf := Ideal.finite_setOfPred_absNorm_eq (S := O) 9
  unfold normFiberCoeff
  apply Finset.sum_eq_zero
  intro I hI
  have hfactor : I ∈ {I : Ideal O | ∃ P : Ideal O,
      P ∈ ⟮(3 : ℤ)⟯.primesOver O ∧ I = P ^ 2} := by
    rw [← norm_nine_fiber_ramified]
    exact hf.mem_toFinset.mp hI
  obtain ⟨P, hP, rfl⟩ := hfactor
  have := hP.1
  have := hP.2
  have hPN := absNorm_ramified P
  have hnotunit : ¬ IsUnit P := by
    intro hunit
    rw [Ideal.isUnit_iff.mp hunit, Ideal.absNorm_top] at hPN
    norm_num at hPN
  rw [baseChangeWeight, UniqueFactorizationMonoid.moebius_of_not_squarefree <| by
    intro hsq
    apply hnotunit
    exact hsq P <| by rw [pow_two]]
  simp

private theorem baseChangeWeight_prime_sq_zero (P : Ideal O) (hP : Prime P) :
    baseChangeWeight χ (P ^ 2) = 0 := by
  have hnot : ¬ Squarefree (P ^ 2) := by
    intro hsq
    exact hP.irreducible.not_isUnit <| hsq P <| by rw [pow_two]
  rw [baseChangeWeight, UniqueFactorizationMonoid.moebius_of_not_squarefree hnot]
  simp

theorem local_split_p_sq {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    normFiberCoeff (baseChangeWeight χ) (p ^ 2) = χ (p ^ 2) := by
  classical
  let s := ⟮(p : ℤ)⟯.primesOver O
  obtain ⟨P, Q, hPQ, hset⟩ := Set.ncard_eq_two.mp <| split_count_of_mod_one hp hmod
  have hPover : P ∈ s := by
    change P ∈ ⟮(p : ℤ)⟯.primesOver O
    rw [hset]
    simp
  have hQover : Q ∈ s := by
    change Q ∈ ⟮(p : ℤ)⟯.primesOver O
    rw [hset]
    simp
  let := hPover.1
  let := hPover.2
  let := hQover.1
  let := hQover.2
  have hPN := absNorm_split hp hmod P
  have hQN := absNorm_split hp hmod Q
  have hPne : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hPN
    exact hp.ne_zero hPN.symm
  have hQne : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hQN
    exact hp.ne_zero hQN.symm
  have hPprime := Ideal.prime_of_isPrime hPne inferInstance
  have hQprime := Ideal.prime_of_isPrime hQne inferInstance
  have := (inferInstance : P.IsPrime).isMaximal hPne
  have := (inferInstance : Q.IsPrime).isMaximal hQne
  have hmu : UniqueFactorizationMonoid.moebius (P * Q) = 1 := by
    rw [Ideal.isCoprime_of_isMaximal hPQ |>.isRelPrime.moebius_mul, hPprime.irreducible.moebius_eq,
      hQprime.irreducible.moebius_eq]
    norm_num
  let hf := Ideal.finite_setOfPred_absNorm_eq (S := O) <| p ^ 2
  have hmem : P * Q ∈ hf.toFinset := by
    rw [hf.mem_toFinset]
    change Ideal.absNorm (P * Q) = p ^ 2
    rw [map_mul, hPN, hQN, pow_two]
  calc
    _ =
        ∑ I ∈ hf.toFinset, baseChangeWeight χ I := rfl
    _ = baseChangeWeight χ (P * Q) := by
      apply Finset.sum_eq_single <| P * Q
      · intro I hImem hneq
        obtain ⟨A, B, hA, hB, rfl⟩ := norm_p_sq_split_factors hp hmod I <| hf.mem_toFinset.mp hImem
        rw [hset] at hA hB
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
        rcases hA with hAP | hAQ <;> rcases hB with hBP | hBQ
        · rw [hAP, hBP]
          simpa only [pow_two] using baseChangeWeight_prime_sq_zero χ P hPprime
        · grind
        · exact False.elim <| hneq <| by rw [hAQ, hBP, mul_comm]
        · rw [hAQ, hBQ]
          simpa only [pow_two] using baseChangeWeight_prime_sq_zero χ Q hQprime
      · grind
    _ = _ := by
      rw [baseChangeWeight, hmu]
      simp [show Ideal.absNorm (P * Q) = p ^ 2 by
        rw [map_mul, hPN, hQN, pow_two], Nat.cast_pow]

end ShortDraftHeckeBridge

namespace ShortDraftHeckeBridge

theorem chiMinusThree_mod_one (n : ℕ) (h : n % 3 = 1) :
    chiMinusThree n = 1 := by
  have hc := calc
      (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := by simp
      _ = 1 := by rw [h]; simp
  rw [hc]
  simp

theorem chiMinusThree_mod_two (n : ℕ) (h : n % 3 = 2) :
    chiMinusThree n = -1 := by
  have hc := calc
      (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := by simp
      _ = 2 := by rw [h]; simp
  rw [hc]
  change chiMinusThree (2 : ℕ) = -1
  exact chiMinusThree_two

private theorem invCharAF_prime_pow_ge_two {q : ℕ}
    (χ : DirichletCharacter ℂ q) {p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) :
    invCharAF χ (p ^ j) = 0 := by
  rw [invCharAF_apply χ <| pow_ne_zero j hp.ne_zero,
    ArithmeticFunction.moebius_apply_prime_pow hp <| by omega]
  simp [show j ≠ 1 by omega]

theorem pairAF_prime_pow_ge_three {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    pairAF χ ψ (p ^ k) = 0 := by
  rw [pairAF, ArithmeticFunction.mul_apply]
  conv_lhs => rw [Nat.sum_divisorsAntidiagonal
    fun a b => invCharAF χ a * invCharAF ψ b]
  rw [Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_eq_zero
  intro i hi
  have hik : i ≤ k := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  have hdiv : p ^ k / p ^ i = p ^ (k - i) := by
    trans p ^ (k - i) * p ^ i / p ^ i
    · rw [← pow_add, Nat.sub_add_cancel hik]
    · simp [hp.ne_zero]
  rw [hdiv]
  by_cases hii : 2 ≤ i
  · rw [invCharAF_prime_pow_ge_two χ hp hii, zero_mul]
  · have hki : 2 ≤ k - i := by omega
    rw [invCharAF_prime_pow_ge_two ψ hp hki, mul_zero]

private instance : IsCyclotomicExtension {3} ℚ ActualEisensteinSieve.K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

private theorem base_ring_rank_two : Module.finrank ℤ O = 2 := by
  rw [NumberField.RingOfIntegers.rank ActualEisensteinSieve.K,
    IsCyclotomicExtension.Rat.finrank 3 ActualEisensteinSieve.K]
  decide

section
variable {q p k : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (hk : 3 ≤ k)
include hp hk

theorem baseChangeWeight_zero_of_norm_prime_pow_ge_three
    (I : Ideal O) (hI : Ideal.absNorm I = p ^ k) :
    baseChangeWeight χ I = 0 := by
  by_cases hμ : UniqueFactorizationMonoid.moebius I = 0
  · simp [baseChangeWeight, hμ]
  have hsq : Squarefree I := by
    by_contra hnsq
    exact hμ <| UniqueFactorizationMonoid.moebius_of_not_squarefree hnsq
  have hmem : ((p ^ k : ℕ) : O) ∈ I := by
    simpa only [hI] using Ideal.absNorm_mem I
  have hpowdiv : I ∣ ⟮(p : O)⟯ ^ k := by
    rw [Ideal.span_singleton_pow]
    exact Ideal.dvd_iff_le.mpr <| Ideal.span_singleton_le_iff_mem I |>.mpr <| by simpa using hmem
  have hnormdiv := map_dvd Ideal.absNorm <| hsq.dvd_pow_iff_dvd (by omega : k ≠ 0) |>.mp hpowdiv
  rw [hI, Ideal.absNorm_span_natCast, base_ring_rank_two] at hnormdiv
  have hk2 := Nat.pow_dvd_pow_iff_le_right hp.one_lt |>.mp hnormdiv
  omega

theorem normFiberCoeff_baseChangeWeight_prime_pow_ge_three :
    normFiberCoeff (baseChangeWeight χ) (p ^ k) = 0 := by
  classical
  unfold normFiberCoeff
  apply Finset.sum_eq_zero
  intro I hI
  have hnorm : Ideal.absNorm I = p ^ k := by simpa using hI
  apply baseChangeWeight_zero_of_norm_prime_pow_ge_three <;> assumption

theorem normFiberCoeff_eq_pairAF_prime_pow_ge_three :
    normFiberCoeff (baseChangeWeight χ) (p ^ k) =
      pairAF χ (baseChangeChar χ) (p ^ k) := by
  rw [normFiberCoeff_baseChangeWeight_prime_pow_ge_three χ hp hk,
    pairAF_prime_pow_ge_three χ (baseChangeChar χ) hp hk]

end

variable {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (hd : p ∣ q)
include hp hd

theorem char_prime_zero_of_dvd_level :
    χ p = 0 := by
  simpa using DirichletCharacter.apply_eq_zero_iff χ (p : ℤ) |>.mpr <| by
    intro hc
    have hn : p.Coprime q := by
      simpa [Int.isCoprime_iff_nat_coprime] using hc
    exact hp.coprime_iff_not_dvd.mp hn hd

theorem baseChangeChar_prime_zero_of_dvd_q :
    baseChangeChar χ p = 0 := by
  have hd' := dvd_mul_of_dvd_left hd 3
  apply char_prime_zero_of_dvd_level <;> assumption

end ShortDraftHeckeBridge

namespace NormSplitArithmetic

theorem eq_parts_of_coprime_square_bounds {a b m n : ℕ}
    (hcop : m.Coprime n) (ha2 : a ∣ m ^ 2) (hb2 : b ∣ n ^ 2)
    (hprod : a * b = m * n) : a = m ∧ b = n := by
  have hmn2 : m.Coprime <| n ^ 2 :=
    Nat.coprime_pow_right_iff (by decide) m n |>.mpr hcop
  have han := Nat.coprime_pow_left_iff (by decide) m n |>.mpr hcop |>.coprime_dvd_left ha2
  have hmb := hmn2.coprime_dvd_right hb2
  have ha_m := han.dvd_of_dvd_mul_right ⟨b, hprod.symm⟩
  have hm_a := hmb.dvd_of_dvd_mul_right ⟨n, hprod⟩
  have hb_n : b ∣ n := by
    have hbn : b.Coprime m := (hmn2.symm).coprime_dvd_left hb2
    have hb_mn : b ∣ n * m := ⟨a, by
      grind⟩
    exact hbn.dvd_of_dvd_mul_right hb_mn
  have hn_b := han.symm.dvd_of_dvd_mul_left ⟨m, by rw [hprod, mul_comm]⟩
  exact ⟨Nat.dvd_antisymm ha_m hm_a, Nat.dvd_antisymm hb_n hn_b⟩

end NormSplitArithmetic

namespace NormFiberCRT

abbrev O := ActualEisensteinSieve.O
abbrev K := ActualEisensteinSieve.K

private instance : IsCyclotomicExtension {3} ℚ K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

private theorem ring_rank_two : Module.finrank ℤ O = 2 := by
  rw [NumberField.RingOfIntegers.rank K,
    IsCyclotomicExtension.Rat.finrank 3 K]
  decide

variable (I : Ideal O) (m n : ℕ) (hcop : m.Coprime n) (hI : Ideal.absNorm I = m * n)
include hcop hI

theorem ideal_eq_factors :
    I = (I ⊔ ⟮(m : O)⟯) * (I ⊔ ⟮(n : O)⟯) := by
  let A := ⟮(m : O)⟯
  let B := ⟮(n : O)⟯
  have hcast : IsCoprime (m : O) (n : O) := by
    simpa only [map_natCast] using
      Nat.Coprime.isCoprime hcop |>.map <| Int.castRingHom O
  have hAB := Ideal.isCoprime_iff_sup_eq.mp
      <| Ideal.isCoprime_span_singleton_iff (m : O) (n : O) |>.mpr hcast
  have hmnmem : ((m * n : ℕ) : O) ∈ I := by
    simpa only [hI] using Ideal.absNorm_mem I
  have hABle : A * B ≤ I := by
    change ⟮(m : O)⟯ * ⟮(n : O)⟯ ≤ I
    rw [Ideal.span_singleton_mul_span_singleton]
    exact Ideal.span_singleton_le_iff_mem I |>.mpr <| by simpa using hmnmem
  have hJcop : (I ⊔ A) ⊔ (I ⊔ B) = ⊤ := by
    calc
      _ = I ⊔ (A ⊔ B) := by ac_rfl
      _ = ⊤ := by rw [hAB, sup_top_eq]
  apply le_antisymm
  · rw [Ideal.mul_eq_inf_of_coprime hJcop]
    exact le_inf le_sup_left le_sup_left
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left)
      <| sup_le Ideal.mul_le_right hABle

theorem ideal_factor_norms :
    Ideal.absNorm (I ⊔ ⟮(m : O)⟯) = m ∧
      Ideal.absNorm (I ⊔ ⟮(n : O)⟯) = n := by
  have hAm : Ideal.absNorm ⟮(m : O)⟯ = m ^ 2 := by
    rw [Ideal.absNorm_span_natCast, ring_rank_two]
  have hBn : Ideal.absNorm ⟮(n : O)⟯ = n ^ 2 := by
    rw [Ideal.absNorm_span_natCast, ring_rank_two]
  have hmdiv : Ideal.absNorm (I ⊔ ⟮(m : O)⟯) ∣ m ^ 2 := by
    rw [← hAm]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hndiv : Ideal.absNorm (I ⊔ ⟮(n : O)⟯) ∣ n ^ 2 := by
    rw [← hBn]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hprod := congrArg Ideal.absNorm <| ideal_eq_factors I m n hcop hI
  rw [map_mul, hI] at hprod
  exact NormSplitArithmetic.eq_parts_of_coprime_square_bounds hcop hmdiv hndiv hprod.symm

end NormFiberCRT

namespace NormFiberMult

abbrev O := ActualEisensteinSieve.O

section
variable (I J : Ideal O) (m n : ℕ) (hcop : m.Coprime n) (hI : Ideal.absNorm I = m)
  (hJ : Ideal.absNorm J = n)
include hcop hI hJ

private theorem ideal_sup_span_norm_left :
    I * J ⊔ ⟮(m : O)⟯ = I := by
  let A := ⟮(m : O)⟯
  have hmI : A ≤ I := by
    apply Ideal.span_singleton_le_iff_mem _ |>.mpr
    simpa only [hI] using Ideal.absNorm_mem I
  have hnspan :=
    Ideal.span_singleton_le_iff_mem _ |>.mpr <| by
      simpa only [hJ] using Ideal.absNorm_mem J
  have hcast : IsCoprime (m : O) (n : O) := by
    simpa only [map_natCast] using
      Nat.Coprime.isCoprime hcop |>.map <| Int.castRingHom O
  have hAB := Ideal.isCoprime_iff_sup_eq.mp
      <| Ideal.isCoprime_span_singleton_iff (m : O) (n : O) |>.mpr hcast
  have hJA : J ⊔ A = ⊤ := by
    apply top_unique
    exact le_of_eq_of_le hAB.symm <| sup_le le_sup_right <| hnspan.trans le_sup_left
  apply le_antisymm
  · exact sup_le Ideal.mul_le_left hmI
  · calc
      I = I * (J ⊔ A) := by rw [hJA]; simp
      _ ≤ I * J ⊔ A := le_of_eq_of_le (by rw [Ideal.mul_sup]) <| sup_le le_sup_left
        <| Ideal.mul_le_right.trans le_sup_right

private theorem ideal_sup_span_norm_right :
    I * J ⊔ ⟮(n : O)⟯ = J := by
  simpa only [mul_comm] using
    ideal_sup_span_norm_left J I n m hcop.symm hJ hI

end

theorem weighted_norm_fiber_mul (weight : Ideal O → ℂ)
    (hweight : ∀ I J : Ideal O,
      (Ideal.absNorm I).Coprime (Ideal.absNorm J) →
      weight (I * J) = weight I * weight J)
    (m n : ℕ) (hcop : m.Coprime n) :
    (∑ K ∈ Ideal.finite_setOfPred_absNorm_eq (S := O) (m * n) |>.toFinset,
       weight K) =
    (∑ I ∈ Ideal.finite_setOfPred_absNorm_eq (S := O) m |>.toFinset,
       weight I) *
    (∑ J ∈ Ideal.finite_setOfPred_absNorm_eq (S := O) n |>.toFinset,
       weight J) := by
  let F (k : ℕ) :=
    Ideal.finite_setOfPred_absNorm_eq (S := O) k |>.toFinset
  have hmem (k : ℕ) (I : Ideal O) : I ∈ F k ↔ Ideal.absNorm I = k := by
    simp [F]
  change (∑ K ∈ F <| m * n, weight K) =
    (∑ I ∈ F m, weight I) * (∑ J ∈ F n, weight J)
  calc
    _ =
        ∑ p ∈ F m |>.product <| F n, weight (p.1 * p.2) := by
      refine Finset.sum_bij'
        (fun K _ => (K ⊔ ⟮(m : O)⟯,
                     K ⊔ ⟮(n : O)⟯))
        (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_ ?_
      · intro K hK
        obtain ⟨hm, hn⟩ := NormFiberCRT.ideal_factor_norms K m n hcop <| hmem _ _ |>.mp hK
        simp [*]
      · intro p hp
        have hm := hmem _ _ |>.mp (Finset.mem_product.mp hp).1
        exact hmem _ _ |>.mpr <| by rw [map_mul, hm, hmem _ _ |>.mp (Finset.mem_product.mp hp).2]
      · intro K hK
        exact NormFiberCRT.ideal_eq_factors K m n hcop (hmem _ _ |>.mp hK) |>.symm
      · intro p hp
        have hm := hmem _ _ |>.mp (Finset.mem_product.mp hp).1
        have hn := hmem _ _ |>.mp (Finset.mem_product.mp hp).2
        apply Prod.ext
        · apply ideal_sup_span_norm_left <;> assumption
        · apply ideal_sup_span_norm_right <;> assumption
      · intro K hK
        exact congrArg weight
          <| NormFiberCRT.ideal_eq_factors K m n hcop <| hmem _ _ |>.mp hK
    _ = ∑ p ∈ F m |>.product <| F n, weight p.1 * weight p.2 := by
      apply Finset.sum_congr rfl
      intro p hp
      have hm := hmem _ _ |>.mp (Finset.mem_product.mp hp).1
      exact hweight p.1 p.2 <| by simpa [hm, hmem _ _ |>.mp (Finset.mem_product.mp hp).2] using hcop
    _ = _ := by
      trans ∑ I ∈ F m, ∑ J ∈ F n, weight I * weight J
      · exact Finset.sum_product' (F m) (F n) fun I J => weight I * weight J
      · simp only [← Finset.mul_sum, ← Finset.sum_mul]

end NormFiberMult

namespace ShortDraftHeckeBridge

section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

theorem baseChange_normFiber_mul (m n : ℕ) (hcop : m.Coprime n) :
    normFiberCoeff (baseChangeWeight χ) (m * n) =
      normFiberCoeff (baseChangeWeight χ) m *
        normFiberCoeff (baseChangeWeight χ) n := NormFiberMult.weighted_norm_fiber_mul (baseChangeWeight χ)
    (baseChangeWeight_mul_of_coprime_norms χ) m n hcop

theorem normFiberCoeff_baseChangeWeight_one :
    normFiberCoeff (baseChangeWeight χ) 1 = 1 := by
  have hsingle :
      (Ideal.finite_setOfPred_absNorm_eq (S := O) 1).toFinset = {⊤} := by
    ext I
    simp [Ideal.absNorm_eq_one_iff]
  unfold normFiberCoeff
  rw [hsingle]
  simp [baseChangeWeight, ← Ideal.one_eq_top]

theorem baseChange_normFiber_isMultiplicative :
    toArithmeticFunction (normFiberCoeff <| baseChangeWeight χ) |>.IsMultiplicative := by
  constructor
  · simp [toArithmeticFunction, normFiberCoeff_baseChangeWeight_one]
  · intro m n hcop
    by_cases hm : m = 0
    · simp [hm, toArithmeticFunction]
    by_cases hn : n = 0
    · simp [hn, toArithmeticFunction]
    simpa [toArithmeticFunction, hm, hn, mul_ne_zero hm hn] using
      baseChange_normFiber_mul χ m n hcop

end

section
variable {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime)
include hp

theorem baseChangeChar_prime_apply :
    baseChangeChar χ p = χ p * chiMinusThree p := by
  by_cases hq : p ∣ q
  · rw [baseChangeChar_prime_zero_of_dvd_q χ hp hq,
      char_prime_zero_of_dvd_level χ hp hq, zero_mul]
  by_cases h3 : p = 3
  · subst p
    rw [baseChangeChar_three, chiMinusThree_three, mul_zero]
  have hn3 : ¬p ∣ 3 := by
    intro hd
    rcases Nat.dvd_prime (by decide : Nat.Prime 3) |>.1 hd with h1 | h3'
    · exact hp.ne_one h1
    · exact h3 h3'
  exact baseChangeChar_apply_of_coprime χ p
    (hp.coprime_iff_not_dvd.mpr (by
      intro hd
      rcases hp.dvd_mul.mp hd with hq' | h3'
      · exact hq hq'
      · exact hn3 h3'))

theorem normFiberCoeff_eq_pairAF_prime :
    normFiberCoeff (baseChangeWeight χ) p =
      pairAF χ (baseChangeChar χ) p := by
  have hlt : p % 3 < 3 := Nat.mod_lt p <| by decide
  have hcase : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hcase with h0 | h1 | h2
  · have heq : p = 3 := by
      rcases Nat.dvd_prime hp |>.1 <| Nat.dvd_of_mod_eq_zero h0 with h1' | h3
      · norm_num at h1'
      · exact h3.symm
    subst p
    rw [local_ramified_three χ,
      pairAF_prime χ (baseChangeChar χ) <| by decide,
      baseChangeChar_three χ]
    ring_nf
  · rw [local_split_p χ hp h1, pairAF_prime χ (baseChangeChar χ) hp,
      baseChangeChar_prime_apply χ hp, chiMinusThree_mod_one p h1]
    ring
  · rw [local_inert_p χ hp h2, pairAF_prime χ (baseChangeChar χ) hp,
      baseChangeChar_prime_apply χ hp, chiMinusThree_mod_two p h2]
    ring

theorem normFiberCoeff_eq_pairAF_prime_sq :
    normFiberCoeff (baseChangeWeight χ) (p ^ 2) =
      pairAF χ (baseChangeChar χ) (p ^ 2) := by
  have hlt : p % 3 < 3 := Nat.mod_lt p <| by decide
  have hcase : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hcase with h0 | h1 | h2
  · have heq : p = 3 := by
      rcases Nat.dvd_prime hp |>.1 <| Nat.dvd_of_mod_eq_zero h0 with h1' | h3
      · norm_num at h1'
      · exact h3.symm
    subst p
    have h3 : pairAF χ (baseChangeChar χ) 9 =
        χ (3 : ℕ) * baseChangeChar χ (3 : ℕ) := by
      simpa only [show (3 : ℕ) ^ 2 = 9 by norm_num] using
        (pairAF_prime_sq χ (baseChangeChar χ) (by decide : Nat.Prime 3))
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num, local_ramified_nine χ,
      h3, baseChangeChar_three χ]
    ring
  · rw [local_split_p_sq χ hp h1, pairAF_prime_sq χ (baseChangeChar χ) hp,
      baseChangeChar_prime_apply χ hp, chiMinusThree_mod_one p h1]
    simp only [map_pow]
    ring
  · rw [local_inert_p_sq χ hp h2, pairAF_prime_sq χ (baseChangeChar χ) hp,
      baseChangeChar_prime_apply χ hp, chiMinusThree_mod_two p h2]
    simp only [map_pow]
    ring

end

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

theorem normFiberCoeff_eq_pairInverseCoeff_of_local (hprime : ∀ p : ℕ, p.Prime →
      normFiberCoeff (baseChangeWeight χ) p = pairAF χ (baseChangeChar χ) p)
    (hprimeSq : ∀ p : ℕ, p.Prime →
      normFiberCoeff (baseChangeWeight χ) (p ^ 2) =
        pairAF χ (baseChangeChar χ) (p ^ 2))
    (n : ℕ) (hn : n ≠ 0) :
    normFiberCoeff (baseChangeWeight χ) n =
      pairInverseCoeff χ (baseChangeChar χ) n := by
  apply normFiber_eq_pair_of_prime_powers χ (baseChangeChar χ)
    (baseChangeWeight χ) (baseChange_normFiber_isMultiplicative χ) ?_ n hn
  intro p k hp
  by_cases hk0 : k = 0
  · simpa [hk0] using
      baseChange_normFiber_isMultiplicative χ |>.map_one.trans
        (pairAF_mult χ (baseChangeChar χ) |>.map_one).symm
  by_cases hk1 : k = 1
  · simpa [hk1, toArithmeticFunction, hp.ne_zero] using hprime p hp
  by_cases hk2 : k = 2
  · simpa [hk2, toArithmeticFunction, hp.ne_zero] using hprimeSq p hp
  have hk3 : 3 ≤ k := by omega
  change (if p ^ k = 0 then (0 : ℂ) else
    normFiberCoeff (baseChangeWeight χ) <| p ^ k) = _
  rw [ite_eq_right <| pow_ne_zero k hp.ne_zero]
  exact normFiberCoeff_eq_pairAF_prime_pow_ge_three χ hp hk3

theorem normFiberCoeff_baseChange_eq_pairInverseCoeff (n : ℕ) (hn : n ≠ 0) :
    normFiberCoeff (baseChangeWeight χ) n =
      pairInverseCoeff χ (baseChangeChar χ) n := normFiberCoeff_eq_pairInverseCoeff_of_local χ
    (fun p hp => normFiberCoeff_eq_pairAF_prime χ hp)
    (fun p hp => normFiberCoeff_eq_pairAF_prime_sq χ hp) n hn

end ShortDraftHeckeBridge

namespace FiniteSFactor

abbrev O := NumberField.RingOfIntegers <| CyclotomicField 3 ℚ

noncomputable def fiber (n : ℕ) : Finset <| Ideal O :=
  Ideal.finite_setOfPred_absNorm_eq (S := O) n |>.toFinset

theorem mem_fiber {n : ℕ} {I : Ideal O} : I ∈ fiber n ↔ Ideal.absNorm I = n := by
  simp [fiber]

end FiniteSFactor

namespace DyadicTransfer

variable (φ : ℝ → ℂ)

noncomputable def annularCutoff (y : ℝ) : ℂ :=
  φ y - φ (2 * y)

theorem annularCutoff_eq_zero_of_le_half (hsmall : ∀ y : ℝ, y ≤ 1 → φ y = 1)
    {y : ℝ} (hy : y ≤ 1 / 2) : annularCutoff φ y = 0 := by
  have hy1 : y ≤ 1 := by linarith
  have h2y : 2 * y ≤ 1 := by linarith
  simp [annularCutoff, hsmall y hy1, hsmall (2 * y) h2y]

theorem annularCutoff_eq_zero_of_two_le (hlarge : ∀ y : ℝ, 2 ≤ y → φ y = 0)
    {y : ℝ} (hy : 2 ≤ y) : annularCutoff φ y = 0 := by
  have h2y : 2 ≤ 2 * y := by linarith
  simp [annularCutoff, hlarge y hy, hlarge (2 * y) h2y]

theorem partial_partition (x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range <| K + 1,
      annularCutoff φ (x / (2 : ℝ) ^ k)) =
      φ (x / (2 : ℝ) ^ K) - φ (2 * x) := by
  induction K with
  | zero =>
      simp [annularCutoff]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      unfold annularCutoff
      ring

end DyadicTransfer

end OAI
