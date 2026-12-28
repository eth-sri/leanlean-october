module

public import OAI.NumberTheory.DirichletL.Arithmetic.NormFiberMellin

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding

namespace ShortDraftHeckeBridge

section
variable {q : ℕ}

noncomputable def baseChangeChar (χ : DirichletCharacter ℂ q)  :=
  χ.changeLevel (Nat.dvd_mul_right q 3) *
    chiMinusThree.changeLevel (Nat.dvd_mul_left 3 q)

theorem baseChangeChar_ne_one_of_one [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ = 1) :
    baseChangeChar χ ≠ 1 := by
  intro h
  apply show ¬ (χ.changeLevel (Nat.dvd_mul_right q 3) = 1 ∧ χ.changeLevel (Nat.dvd_mul_right q 3) * chiMinusThree.changeLevel (Nat.dvd_mul_left 3 q) = 1) by
      rintro ⟨hχ, hprod⟩
      rw [hχ, one_mul] at hprod
      exact chiMinusThree_ne_one ((DirichletCharacter.changeLevel_eq_one_iff (Nat.dvd_mul_left 3 q)).mp hprod)
  constructor
  · grind
  · exact h

theorem baseChangeWeight_mul_of_coprime_norms
    (χ : DirichletCharacter ℂ q) (I J : Ideal O)
    (h : (Ideal.absNorm I).Coprime (Ideal.absNorm J)) :
    baseChangeWeight χ (I * J) =
      baseChangeWeight χ I * baseChangeWeight χ J := by
  simp only [baseChangeWeight, map_mul, (show IsRelPrime I J by
      obtain ⟨a, b, hab⟩ := by
          simpa  using
            (Nat.Coprime.isCoprime h).map (Int.castRingHom O)
      apply IsCoprime.isRelPrime
      apply Ideal.isCoprime_iff_exists.mpr
      refine ⟨a * Ideal.absNorm I,
        I.mul_mem_left a (Ideal.absNorm_mem I),
        b * Ideal.absNorm J,
        J.mul_mem_left b (Ideal.absNorm_mem J), hab⟩).moebius_mul, Int.cast_mul, Nat.cast_mul]
  ring

end

theorem chiMinusThree_three : chiMinusThree (3 : ℕ) = 0 := by
  simpa using (DirichletCharacter.apply_eq_zero_iff chiMinusThree 3).mpr
    (by simp [Int.isCoprime_iff_nat_coprime])

theorem baseChangeChar_three {q : ℕ} (χ : DirichletCharacter ℂ q) :
    baseChangeChar χ (3 : ℕ) = 0 := by
  simpa using (DirichletCharacter.apply_eq_zero_iff (baseChangeChar χ) 3).mpr
    (by
      intro hc
      have hself : Nat.Coprime 3 3 := (show Nat.Coprime 3 (q * 3) by simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_mul] using hc).of_dvd_right (Nat.dvd_mul_left 3 q)
      norm_num at hself)

private abbrev K := CyclotomicField 3 ℚ

private instance : IsCyclotomicExtension {3} ℚ K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

private instance : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K

section
variable {p : ℕ}

private theorem orderOf_mod3_eq_one (h : p % 3 = 1) :
    orderOf (p : ZMod 3) = 1 := by
  simp [(ZMod.natCast_eq_natCast_iff' p 1 3).2 (by simpa using h)]

private theorem orderOf_mod3_eq_two (h : p % 3 = 2) :
    orderOf (p : ZMod 3) = 2 := by
  rw [(ZMod.natCast_eq_natCast_iff' p 2 3).2 (by simpa using h)]
  rcases (Nat.dvd_prime (by decide)).1 (orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 3) ^ 2 = 1)) with h1 | h2
  · have h21 : (2 : ZMod 3) = 1 := orderOf_eq_one_iff.mp h1
    grind
  · exact h2

end

private theorem gal_card_two : Nat.card Gal(K/ℚ) = 2 := by
  rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K]
  rw [IsCyclotomicExtension.Rat.finrank 3 K]
  decide

section
variable {p : ℕ} (hp : p.Prime)
include hp

private theorem not_dvd_three (hneq : p ≠ 3) : ¬ p ∣ 3 := by
  intro hd
  rcases (Nat.dvd_prime (by decide)).1 hd with h1 | h3
  · exact hp.ne_one h1
  grind

theorem split_count_of_mod_one (hmod : p % 3 = 1) :
    ((Ideal.span {(p : ℤ)}).primesOver O).ncard = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hnd := not_dvd_three hp (by omega)
  have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) O Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hnd,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hnd,
    orderOf_mod3_eq_one hmod, gal_card_two] at hmain
  omega

theorem inert_count_of_mod_two (hmod : p % 3 = 2) :
    ((Ideal.span {(p : ℤ)}).primesOver O).ncard = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hnd := not_dvd_three hp (by omega)
  have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) O Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hnd,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hnd,
    orderOf_mod3_eq_two hmod, gal_card_two] at hmain
  omega

end

theorem ramified_count :
    ((Ideal.span {(3 : ℤ)}).primesOver O).ncard = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact IsCyclotomicExtension.Rat.ncard_primesOver_of_prime 3 K

section
variable {p : ℕ} (hp : p.Prime)
include hp

theorem absNorm_split (hmod : p % 3 = 1)
    (P : Ideal O) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.absNorm P = p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← Ideal.pow_inertiaDeg p P, show P.inertiaDeg ℤ = 1 by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) P Gal(K/ℚ),
        IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K (not_dvd_three hp (by omega)),
        orderOf_mod3_eq_one hmod], pow_one]

theorem absNorm_inert (hmod : p % 3 = 2)
    (P : Ideal O) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.absNorm P = p ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← Ideal.pow_inertiaDeg p P, show P.inertiaDeg ℤ = 2 by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) P Gal(K/ℚ),
        IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K (not_dvd_three hp (by omega)),
        orderOf_mod3_eq_two hmod]]

end

theorem absNorm_ramified
    (P : Ideal O) [P.IsPrime] [P.LiesOver (Ideal.span {(3 : ℤ)})] :
    Ideal.absNorm P = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← Ideal.pow_inertiaDeg 3 P, show P.inertiaDeg ℤ = 1 by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {3}) P Gal(K/ℚ)]
      simpa using IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_prime 3 K, pow_one]

section
variable {p : ℕ} (hp : p.Prime)
include hp

theorem norm_prime_implies_over (I)
    (hI : Ideal.absNorm I = p) :
    I ∈ (Ideal.span {(p : ℤ)}).primesOver O := ⟨Ideal.isPrime_of_irreducible_absNorm (by
        rw [hI]
        exact (Nat.irreducible_iff_nat_prime p).2 hp), by
      rw [Ideal.liesOver_iff, Ideal.under_def, algebraMap_int_eq]
      simpa [hI] using Ideal.span_singleton_absNorm (I := I) (hI ▸ hp)⟩

theorem norm_p_fiber_inert (hmod : p % 3 = 2) :
    {I : Ideal O | Ideal.absNorm I = p} = ∅ := by
  ext I
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hI
  have hOver := norm_prime_implies_over hp I hI
  let : I.IsPrime := hOver.1
  let : I.LiesOver (Ideal.span {(p : ℤ)}) := hOver.2
  have hNorm := absNorm_inert hp hmod I
  have hpge := hp.two_le
  nlinarith

end

theorem norm_three_fiber :
    {I : Ideal O | Ideal.absNorm I = 3} =
      (Ideal.span {(3 : ℤ)}).primesOver O := by
  ext I
  constructor
  · exact norm_prime_implies_over (by decide) I
  · intro hI
    let : I.IsPrime := hI.1
    let : I.LiesOver (Ideal.span {(3 : ℤ)}) := hI.2
    exact absNorm_ramified I

theorem norm_p_sq_fiber_inert {p } (hp : p.Prime) (hmod : p % 3 = 2) :
    {I : Ideal O | Ideal.absNorm I = p ^ 2} =
      (Ideal.span {(p : ℤ)}).primesOver O := by
  ext I
  constructor
  · intro hI
    obtain ⟨P, hPmax, hPunder, hPdiv⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I (by
          rw [hI]
          simp)
    have  := hPmax.isPrime
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hPunder.symm⟩
    obtain ⟨J, hIJ⟩ := hPdiv
    have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp (by
        have heq := congrArg Ideal.absNorm hIJ
        simp only [map_mul] at heq
        rw [hI, show Ideal.absNorm P = p ^ 2 from absNorm_inert hp hmod P] at heq
        nlinarith [pow_pos hp.pos 2])
    subst J
    simp only [Ideal.mul_top] at hIJ
    subst I
    exact ⟨inferInstance, inferInstance⟩
  · intro hI
    let : I.IsPrime := hI.1
    let : I.LiesOver (Ideal.span {(p : ℤ)}) := hI.2
    exact absNorm_inert hp hmod I

theorem norm_nine_fiber_ramified :
    {I : Ideal O | Ideal.absNorm I = 9} =
      {I : Ideal O | ∃ P,
        P ∈ (Ideal.span {(3 : ℤ)}).primesOver O ∧ I = P ^ 2} := by
  ext I
  constructor
  · intro hI
    obtain ⟨P, hPmax, hPunder, hPdiv⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (by decide : Nat.Prime 3) I (by grind)
    have  := hPmax.isPrime
    have : P.LiesOver (Ideal.span {(3 : ℤ)}) := ⟨hPunder.symm⟩
    have hPN : Ideal.absNorm P = 3 := absNorm_ramified P
    obtain ⟨Q, hIQ⟩ := hPdiv
    have hPover : P ∈ (Ideal.span {(3 : ℤ)}).primesOver O :=
      ⟨inferInstance, inferInstance⟩
    refine ⟨P, hPover, ?_⟩
    rw [hIQ, ← ((Set.ncard_le_one_iff (by
            rw [← norm_three_fiber]
            exact Ideal.finite_setOfPred_absNorm_eq 3)).mp (by rw [ramified_count])) hPover (norm_prime_implies_over (by decide : Nat.Prime 3) Q (by grind)), pow_two]
  · rintro ⟨P, hP, rfl⟩
    have  := hP.1
    have : P.LiesOver (Ideal.span {(3 : ℤ)}) := hP.2
    grind [absNorm_ramified]

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

private theorem baseChangeWeight_prime_sq_zero
    (P) (hP : Prime P) :
    baseChangeWeight χ (P ^ 2) = 0 := by
  rw [baseChangeWeight, UniqueFactorizationMonoid.moebius_of_not_squarefree (by
      intro hsq
      have hunit : IsUnit P := hsq P (by rw [pow_two])
      exact hP.irreducible.not_isUnit hunit)]
  simp

theorem local_split_p_sq
    {p } (hp : p.Prime) (hmod : p % 3 = 1) :
    normFiberCoeff (baseChangeWeight χ) (p ^ 2) = χ (p ^ 2) := by
  classical
  let s : Set (Ideal O) := (Ideal.span {(p : ℤ)}).primesOver O
  obtain ⟨P, Q, hPQ, hset⟩ := Set.ncard_eq_two.mp (split_count_of_mod_one hp hmod)
  have hPover : P ∈ s := by
    grind
  have hQover : Q ∈ s := by
    grind
  let : P.IsPrime := hPover.1
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hPover.2
  let : Q.IsPrime := hQover.1
  let : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQover.2
  have hPN : Ideal.absNorm P = p := absNorm_split hp hmod P
  have hQN : Ideal.absNorm Q = p := absNorm_split hp hmod Q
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
  have : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal hPne
  have : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hQne
  let hf := Ideal.finite_setOfPred_absNorm_eq (S := O) (p ^ 2)
  have hmem : P * Q ∈ hf.toFinset := by
    rw [hf.mem_toFinset]
    grind
  calc
    _ =
        _ := by rfl
    _ = _ := by
      apply Finset.sum_eq_single (P * Q)
      · intro I hImem hneq
        obtain ⟨A, B, hA, hB, rfl⟩ := show ∃ P Q : Ideal O, P ∈ (Ideal.span {(p : ℤ)}).primesOver O ∧ Q ∈ (Ideal.span {(p : ℤ)}).primesOver O ∧ I = P * Q by
            have hI := (hf.mem_toFinset.mp hImem)
            obtain ⟨P, hPmax, hPunder, hPdiv⟩ :=
              Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I (by
                  rw [hI]
                  simp)
            have  := hPmax.isPrime
            have : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hPunder.symm⟩
            obtain ⟨Q, hIQ⟩ := hPdiv
            exact ⟨P, Q, ⟨inferInstance, inferInstance⟩,
              norm_prime_implies_over hp Q (show Ideal.absNorm Q = p by
                  have heq := congrArg Ideal.absNorm hIQ
                  simp only [map_mul] at heq
                  rw [hI, show Ideal.absNorm P = p from absNorm_split hp hmod P] at heq
                  have hppos := hp.pos
                  nlinarith), hIQ⟩
        rw [hset] at hA hB
        rcases hA with hAP | hAQ <;> rcases hB with hBP | hBQ
        · rw [hAP, hBP]
          simpa only [pow_two] using baseChangeWeight_prime_sq_zero χ P hPprime
        · grind
        · exact False.elim (hneq (by rw [hAQ, hBP, mul_comm]))
        · rw [hAQ, hBQ]
          simpa only [pow_two] using baseChangeWeight_prime_sq_zero χ Q hQprime
      grind
    _ = _ := by
      rw [baseChangeWeight, show UniqueFactorizationMonoid.moebius (P * Q) = 1 by
          rw [((Ideal.isCoprime_of_isMaximal hPQ).isRelPrime).moebius_mul, hPprime.irreducible.moebius_eq,
            hQprime.irreducible.moebius_eq]
          norm_num]
      simp [show Ideal.absNorm (P * Q) = p ^ 2 by grind, Nat.cast_pow]
