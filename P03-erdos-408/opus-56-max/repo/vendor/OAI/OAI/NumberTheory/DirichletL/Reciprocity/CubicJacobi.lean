module

public import OAI.NumberTheory.DirichletL.Arithmetic.IdealMobius

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField Set

open scoped Classical

namespace CubicJacobiGlobal

abbrev O := ActualEisensteinCubic.O

abbrev K := ActualEisensteinCubic.K

open CompletedGauss

section
variable (P : Ideal O)

def primeValue (x : O) : O :=
  if h : P.IsMaximal ∧ lambda ∉ P then
    letI : P.IsMaximal := h.1
    cubicChar P h.2 (Ideal.Quotient.mk P x)
  else 0

@[simp] theorem primeValue_eq [P.IsMaximal]
    (hgood : lambda ∉ P) (x : O) :
    primeValue P x = cubicChar P hgood (Ideal.Quotient.mk P x) := by
  simp only [primeValue, dite_eq_left (show P.IsMaximal ∧ lambda ∉ P from
    ⟨inferInstance, hgood⟩)]

end

def idealSymbol (I) (x)  :=
  if I = 0 then 0 else
    ((UniqueFactorizationMonoid.normalizedFactors I).map (fun P => primeValue P x)).prod

section
variable (x : O)

@[simp] theorem idealSymbol_zero : idealSymbol 0 x = 0 := by simp [idealSymbol]

@[simp] theorem idealSymbol_bot : idealSymbol ⊥ x = 0 := idealSymbol_zero x

@[simp] theorem idealSymbol_one : idealSymbol 1 x = 1 := by
  rw [idealSymbol, ite_eq_right one_ne_zero, UniqueFactorizationMonoid.normalizedFactors_one]
  rfl

@[simp] theorem idealSymbol_top : idealSymbol ⊤ x = 1 := by
  simpa  using idealSymbol_one x

end

theorem idealSymbol_mul (I J) (x) :
    idealSymbol (I * J) x = idealSymbol I x * idealSymbol J x := by
  classical
  by_cases hI : I = 0
  · simp [hI]
  by_cases hJ : J = 0
  · simp [hJ]
  simp only [idealSymbol, ite_eq_right hI, ite_eq_right hJ, ite_eq_right (mul_ne_zero hI hJ),
    UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add,
    Multiset.prod_add]

def symbol (x y)  := idealSymbol (Ideal.span {y}) x

@[simp] theorem symbol_one (x : O) : symbol x 1 = 1 := by simp [symbol]

theorem symbol_mul_denominator (x y z) :
    symbol x (y * z) = symbol x y * symbol x z := by
  rw [symbol, ← Ideal.span_singleton_mul_span_singleton, idealSymbol_mul]
  rfl

theorem idealSymbol_prime (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P) (x) :
    idealSymbol P x = cubicChar P hgood (Ideal.Quotient.mk P x) := by
  have hP0 : P ≠ 0 := NeZero.ne _
  rw [idealSymbol, ite_eq_right hP0,
    UniqueFactorizationMonoid.normalizedFactors_irreducible (Ideal.prime_of_isPrime hP0 inferInstance).irreducible]
  simpa using primeValue_eq P hgood x

section
variable (I : Ideal O) (hI : primaryGenerator I ≠ 0)
include hI

private theorem factor_good
    (P) (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    P.IsMaximal ∧ lambda ∉ P := ⟨(primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI hP)).1,
    (primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI hP)).2.1⟩

theorem idealSymbol_map_mul (x y) :
    idealSymbol I (x * y) = idealSymbol I x * idealSymbol I y := by
  simp only [idealSymbol, ite_eq_right (primaryGenerator_ne_zero_ideal I hI)]
  rw [← Multiset.prod_map_mul]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro P hP
  have hg := factor_good I hI P hP
  let : P.IsMaximal := hg.1
  simp only [primeValue_eq P hg.2, map_mul]

theorem idealSymbol_map_one :
    idealSymbol I 1 = 1 := by
  rw [idealSymbol, ite_eq_right (primaryGenerator_ne_zero_ideal I hI)]
  apply Multiset.prod_eq_one
  intro y hy
  obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hy
  have hg := factor_good I hI P hP
  let : P.IsMaximal := hg.1
  simp only [primeValue_eq P hg.2, map_one]

theorem idealSymbol_map_multiset_prod
    (s : Multiset O) :
    idealSymbol I s.prod = (s.map (idealSymbol I)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [idealSymbol_map_one I hI]
  | @cons a s ih => simp [idealSymbol_map_mul I hI, ih]

end

theorem symbol_prime (p : O) (hp : Prime p) (hprimary : lambda ^ 2 ∣ p - 1) (x) :
    symbol x p = primeValue (Ideal.span {p}) x := by
  let : (Ideal.span {p} : Ideal O).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hg : lambda ∉ (Ideal.span {p} : Ideal O) :=
    primary_maximal_divisor_good p hprimary _ (Ideal.subset_span (by simp))
  rw [symbol, idealSymbol_prime _ hg, primeValue_eq _ hg]

theorem idealSymbol_reciprocity (I J : Ideal O)
    (hI : primaryGenerator I ≠ 0) (hJ : primaryGenerator J ≠ 0) :
    idealSymbol I (primaryGenerator J) = idealSymbol J (primaryGenerator I) := by
  classical
  have hI0 := primaryGenerator_ne_zero_ideal I hI
  have hJ0 := primaryGenerator_ne_zero_ideal J hJ
  rw [primaryGenerator, ite_eq_right hJ0, idealSymbol_map_multiset_prod I hI,
    primaryGenerator, ite_eq_right hI0, idealSymbol_map_multiset_prod J hJ]
  simp only [Multiset.map_map, Function.comp_def, idealSymbol, ite_eq_right hI0, ite_eq_right hJ0]
  rw [Multiset.prod_map_prod_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro P hP
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro Q hQ
  have hgP := factor_good I hI P hP
  have hgQ := factor_good J hJ Q hQ
  let : P.IsMaximal := hgP.1
  let : Q.IsMaximal := hgQ.1
  have hp := (primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI hP)).2.2
  have hq := (primaryPrime_spec Q (primaryPrime_factor_ne_zero J Q hJ hQ)).2.2
  rw [primeValue_eq P hgP.2, primeValue_eq Q hgQ.2]
  exact cubic_reciprocity_primary P Q hgP.2 hgQ.2
    (primaryPrime P) (primaryPrime Q) hp.1.symm hq.1.symm hp.2 hq.2

theorem symbol_reciprocity (a b : O) (ha : a ≠ 0) (hb : b ≠ 0)
    (hap : lambda ^ 2 ∣ a - 1) (hbp : lambda ^ 2 ∣ b - 1) :
    symbol a b = symbol b a := by
  have haG := primaryGenerator_span a ha hap
  have hbG := primaryGenerator_span b hb hbp
  simpa only [symbol, haG, hbG] using idealSymbol_reciprocity (Ideal.span {b}) (Ideal.span {a})
        (by rwa [hbG]) (by rwa [haG])

theorem symbol_congr {x y d } (hxy : d ∣ x - y) :
    symbol x d = symbol y d :=
  show idealSymbol (Ideal.span {d}) x = idealSymbol (Ideal.span {d}) y by
      classical
      by_cases hI : Ideal.span {d} = 0
      · simp only [hI, idealSymbol_zero]
      simp only [idealSymbol, ite_eq_right hI]
      apply congrArg Multiset.prod
      apply Multiset.map_congr rfl
      intro P hP
      by_cases hg : P.IsMaximal ∧ lambda ∉ P
      · let : P.IsMaximal := hg.1
        rw [primeValue_eq P hg.2, primeValue_eq P hg.2,
          (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ((((Ideal.mem_normalizedFactors_iff hI).mp hP).2) (Ideal.mem_span_singleton.mpr hxy))]
      · simp only [primeValue, dite_eq_right hg]

end CubicJacobiGlobal

namespace CubicRamified

abbrev O := ActualEisensteinCubic.O

open CubicJacobiGlobal CompletedGauss

lemma lambda_def : lambda = omega - 1 := rfl

section
variable (P : Ideal O) [P.IsMaximal] (hg : lambda ∉ P) (x : O) (hx : x ∉ P)
include hx

theorem cubicValue_cube :
    cubicChar P hg (Ideal.Quotient.mk P x) ^ 3 = 1 := by
  rw [← MulChar.pow_apply' _ (by decide), cubicChar_pow_three]
  exact MulChar.one_apply (isUnit_iff_ne_zero.mpr
    (Ideal.Quotient.eq_zero_iff_mem.not.mpr hx))

theorem cubicValue_ne_zero :
    cubicChar P hg (Ideal.Quotient.mk P x) ≠ 0 := by
  grind [cubicValue_cube]

end

theorem ramified_comparison
    (P Q : Ideal O) [P.IsMaximal] [Q.IsMaximal]
    (hgP : lambda ∉ P) (hgQ : lambda ∉ Q)
    (p q u r : O) (hP : P = Ideal.span {p}) (hQ : Q = Ideal.span {q})
    (hp : lambda ^ 2 ∣ p - 1) (hq : lambda ^ 2 ∣ q - 1)
    (hqP : q ∉ P) (_hpQ : p ∉ Q)
    (hr0 : r ≠ 0) (hr : lambda ^ 2 ∣ r - 1)
    (hfactor : p - q = lambda ^ 2 * u * r) :
    cubicChar P hgP (Ideal.Quotient.mk P lambda) ^ 2 *
        cubicChar P hgP (Ideal.Quotient.mk P u) =
      cubicChar Q hgQ (Ideal.Quotient.mk Q lambda) ^ 2 *
        cubicChar Q hgQ (Ideal.Quotient.mk Q u) := by
  have hpP : p ∈ P := by rw [hP]; simp
  have hqQ : q ∈ Q := by rw [hQ]; simp
  have heq : cubicChar P hgP (Ideal.Quotient.mk P (p - q)) =
      cubicChar Q hgQ (Ideal.Quotient.mk Q (p - q)) := by
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hpP, zero_sub,
      neg_eq_neg_one_mul, map_mul, A3_cubicChar_neg_one P hgP, one_mul,
      map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hqQ, sub_zero]
    exact cubic_reciprocity_primary P Q hgP hgQ p q hP hQ hp hq
  simp only [hfactor, map_mul, map_pow] at heq
  rw [← show cubicChar P hgP (Ideal.Quotient.mk P r) = cubicChar Q hgQ (Ideal.Quotient.mk Q r) by
      simpa only [symbol, ← hP, ← hQ, idealSymbol_prime _ hgP,
        idealSymbol_prime _ hgQ] using (symbol_reciprocity r p hr0 (show p ≠ 0 by
            intro hz
            apply NeZero.ne P
            simp [hP, hz]) hr hp).trans
              ((symbol_congr
                    (by rw [hfactor]; simp)).trans (symbol_reciprocity q r (by
                  intro hz
                  apply NeZero.ne Q
                  simp [hQ, hz]) hr0 hq hr))] at heq
  exact mul_right_cancel₀ (cubicValue_ne_zero P hgP r (show r ∉ P by
      intro hrP
      have hmem := P.sub_mem hpP (show p - q ∈ P by
          rw [hfactor]
          exact P.mul_mem_left _ hrP)
      grind)) heq

def sevenPrime : O := 1 + 3 * omega

def sevenIdeal  := Ideal.span {sevenPrime}

theorem sevenPrime_norm : ShortDraftLatticeCount.qNat sevenPrime = 7 := by
  change ShortDraftLatticeCount.qNat (ActualEisensteinCoordinates.eval 1 3) = 7
  unfold ShortDraftLatticeCount.qNat
  rw [ShortDraftLatticeCount.coords_eval]
  norm_num [ShortDraftLatticeCount.q]

theorem sevenIdeal_norm : Ideal.absNorm sevenIdeal = 7 := by
  rw [sevenIdeal, ← qNat_eq_absNorm_span, sevenPrime_norm]

instance sevenIdeal_isMaximal : sevenIdeal.IsMaximal := by
  have hp : sevenIdeal.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [sevenIdeal_norm, Nat.irreducible_iff_nat_prime]
    decide)
  exact hp.isMaximal (Ideal.span_singleton_eq_bot.not.mpr (by
      intro hz
      have h := (ActualEisensteinCoordinates.unique_coordinates (show ActualEisensteinCoordinates.eval 1 3 = ActualEisensteinCoordinates.eval 0 0 from hz.trans (by simp [ActualEisensteinCoordinates.eval]))).1
      norm_num at h))

theorem sevenPrime_primary : lambda ^ 2 ∣ sevenPrime - 1 := by
  refine ⟨-1, ?_⟩
  rw [lambda_def]
  dsimp [sevenPrime]
  linear_combination omega_sq_for_norm

theorem sevenIdeal_good : lambda ∉ sevenIdeal :=
  primary_maximal_divisor_good sevenPrime sevenPrime_primary sevenIdeal
    (Ideal.subset_span (by simp []))

theorem twoIdeal_card : Nat.card (O ⧸ cubicTwoIdeal) = 4 := by
  change Ideal.absNorm cubicTwoIdeal = 4
  rw [cubicTwoIdeal, ← qNat_eq_absNorm_span, show -2 = ActualEisensteinCoordinates.eval (-2) 0 by
    simp [ActualEisensteinCoordinates.eval]]
  unfold ShortDraftLatticeCount.qNat
  rw [ShortDraftLatticeCount.coords_eval]
  norm_num [ShortDraftLatticeCount.q]

theorem sevenIdeal_card : Nat.card (O ⧸ sevenIdeal) = 7 := sevenIdeal_norm

theorem cubicValue_lambda_two :
    cubicChar cubicTwoIdeal cubicTwoIdeal_good (Ideal.Quotient.mk cubicTwoIdeal lambda) =
      omega ^ 2 := by
  rw [show Ideal.Quotient.mk cubicTwoIdeal lambda = Ideal.Quotient.mk cubicTwoIdeal (omega ^ 2) by
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      rw [cubicTwoIdeal, Ideal.mem_span_singleton]
      refine ⟨-omega, ?_⟩
      rw [lambda_def]
      linear_combination -omega_sq_for_norm, map_pow, map_pow, cubicChar_omega, twoIdeal_card]
  norm_num

theorem cubicValue_lambda_seven :
    cubicChar sevenIdeal sevenIdeal_good (Ideal.Quotient.mk sevenIdeal lambda) = 1 := by
  apply cubic_roots_reduce_injective sevenIdeal sevenIdeal_good
    (cubicValue_cube sevenIdeal sevenIdeal_good lambda sevenIdeal_good) (by simp)
  rw [cubicChar_reduce, sevenIdeal_card]
  rw [← map_pow]
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  rw [sevenIdeal, Ideal.mem_span_singleton]
  refine ⟨-1, ?_⟩
  rw [lambda_def]
  dsimp [sevenPrime]
  linear_combination omega_sq_for_norm

section
variable (A B : ℤ)

def primaryCoord : O := ActualEisensteinCoordinates.eval (1 + 3 * A) (3 * B)

theorem primaryCoord_eq :
    primaryCoord A B = 1 + 3 * A + 3 * B * omega := by
  simp only [primaryCoord, ActualEisensteinCoordinates.eval]
  push_cast
  rfl

theorem primaryCoord_primary : lambda ^ 2 ∣ primaryCoord A B - 1 := by
  rw [primaryCoord_eq]
  exact lambda_sq_dvd_three.trans ⟨A + B * omega, by ring⟩

theorem primaryCoord_ne_zero : primaryCoord A B ≠ 0 := by
  intro hz
  have h := (ActualEisensteinCoordinates.unique_coordinates (show ActualEisensteinCoordinates.eval (1 + 3 * A) (3 * B) = ActualEisensteinCoordinates.eval 0 0 by exact hz.trans (by simp [ActualEisensteinCoordinates.eval]))).1
  omega

end

theorem cubicValue_omega_primary (P : Ideal O) [P.IsMaximal]
    (hg : lambda ∉ P) (A B) (hP : P = Ideal.span {primaryCoord A B}) :
    cubicChar P hg (Ideal.Quotient.mk P omega) =
      omega ^ ((2 * A - B) % 3).toNat := by
  have hn : (Nat.card (O ⧸ P) : ℤ) =
      (1 + 3 * A)^2 - (1 + 3 * A)*(3 * B) + (3 * B)^2 := by
    change (Ideal.absNorm P : ℤ) = _
    rw [hP, ← qNat_eq_absNorm_span]
    unfold ShortDraftLatticeCount.qNat
    rw [Int.toNat_of_nonneg (ShortDraftLatticeCount.qO_nonneg _), primaryCoord, ShortDraftLatticeCount.coords_eval]
    rfl
  rw [cubicChar_omega]
  apply ((omega_primitive.isOfFinOrder (by decide)).pow_inj_mod).mpr
  rw [← omega_primitive.eq_orderOf]
  grind

lemma omega_isUnit : IsUnit omega := omega_primitive.isUnit (by decide)

lemma omega_four : omega ^ 4 = omega := by
  calc
    _ = omega ^ 3 * omega := by ring
    _ = omega := by rw [omega_primitive.pow_eq_one, one_mul]

lemma omega_five : omega ^ 5 = omega ^ 2 := by
  calc
    _ = omega ^ 3 * omega ^ 2 := by ring
    _ = _ := by rw [omega_primitive.pow_eq_one, one_mul]

lemma cubicValue_neg (P : Ideal O) [P.IsMaximal] (hg : lambda ∉ P) (x) :
    cubicChar P hg (Ideal.Quotient.mk P (-x)) =
      cubicChar P hg (Ideal.Quotient.mk P x) := by
  rw [map_neg, neg_eq_neg_one_mul, map_mul, A3_cubicChar_neg_one, one_mul]

lemma cubicValue_omega_two :
    cubicChar cubicTwoIdeal cubicTwoIdeal_good (Ideal.Quotient.mk cubicTwoIdeal omega) =
      omega := by rw [cubicChar_omega, twoIdeal_card] ; norm_num

lemma cubicValue_omega_seven :
    cubicChar sevenIdeal sevenIdeal_good (Ideal.Quotient.mk sevenIdeal omega) =
      omega ^ 2 := by rw [cubicChar_omega, sevenIdeal_card]

lemma eq_of_cube_one_of_sq_eq (z w : O) (hz : z ^ 3 = 1)
    (hw : w ^ 3 = 1) (hsq : z ^ 2 = w ^ 2) : z = w := by
  grind

lemma supplement_of_factor
    (P Q : Ideal O) [P.IsMaximal] [Q.IsMaximal]
    (hgP : lambda ∉ P) (hgQ : lambda ∉ Q)
    (p q u r : O) (hP : P = Ideal.span {p}) (hQ : Q = Ideal.span {q})
    (hp : lambda ^ 2 ∣ p - 1) (hq : lambda ^ 2 ∣ q - 1)
    (hu : IsUnit u) (hr0 : r ≠ 0) (hr : lambda ^ 2 ∣ r - 1)
    (hfactor : p - q = lambda ^ 2 * u * r)
    (j)
    (hscalar : cubicChar Q hgQ (Ideal.Quotient.mk Q lambda) ^ 2 *
        cubicChar Q hgQ (Ideal.Quotient.mk Q u) =
      (omega ^ j)^2 * cubicChar P hgP (Ideal.Quotient.mk P u)) :
    cubicChar P hgP (Ideal.Quotient.mk P lambda) = omega ^ j := by
  apply eq_of_cube_one_of_sq_eq
  · exact cubicValue_cube P hgP lambda hgP
  · rw [← pow_mul, Nat.mul_comm j, pow_mul, omega_primitive.pow_eq_one, one_pow]
  · apply mul_right_cancel₀ (cubicValue_ne_zero P hgP u (Ideal.notMem_of_isUnit P hu))
    exact (show cubicChar P hgP (Ideal.Quotient.mk P lambda) ^ 2 * cubicChar P hgP (Ideal.Quotient.mk P u) = cubicChar Q hgQ (Ideal.Quotient.mk Q lambda) ^ 2 * cubicChar Q hgQ (Ideal.Quotient.mk Q u) by
        have hne : P ≠ Q := by
          intro heq
          have hpq : p = q := primary_associated_eq p q
            (Ideal.span_singleton_eq_span_singleton.mp (hP.symm.trans (heq.trans hQ))) hp hq
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (show lambda ≠ 0 from fun hz => hgP (hz ▸ P.zero_mem))) hu.ne_zero) hr0 (show lambda ^ 2 * u * r = 0 by grind)
        exact ramified_comparison P Q hgP hgQ p q u r hP hQ hp hq
          (prime_generator_not_mem_of_ne P Q hne q hQ)
          (prime_generator_not_mem_of_ne Q P hne.symm p hP) hr0 hr hfactor).trans hscalar

lemma omega_six : omega ^ 6 = 1 := by
  calc
    _ = omega ^ 3 * omega ^ 3 := by ring
    _ = 1 := by rw [omega_primitive.pow_eq_one, one_mul]

variable (P : Ideal O) [P.IsMaximal] (hg : lambda ∉ P)

section
variable (k l : ℤ)

private theorem supplement_case02
    (hP : P = Ideal.span {primaryCoord (3*k+0) (3*l+2)}) :
    cubicChar P hg (Ideal.Quotient.mk P lambda) = omega ^ 0 := by
  refine supplement_of_factor P sevenIdeal hg sevenIdeal_good
    _ sevenPrime (- omega ^ 0)
    (primaryCoord (-k + l) (-k)) hP rfl (primaryCoord_primary _ _) sevenPrime_primary
    (omega_isUnit.pow 0).neg (primaryCoord_ne_zero _ _) (primaryCoord_primary _ _) ?_ 0 ?_
  · simp only [primaryCoord_eq, lambda_def, sevenPrime]
    push_cast
    all_goals ring_nf
    all_goals simp only [  omega_primitive.pow_eq_one, omega_sq_for_norm]
    all_goals ring
  · simp only [cubicValue_neg,  cubicValue_lambda_seven,
        pow_zero,  map_one]

private theorem supplement_case21
    (hP : P = Ideal.span {primaryCoord (3*k+2) (3*l+1)}) :
    cubicChar P hg (Ideal.Quotient.mk P lambda) = omega ^ 2 := by
  refine supplement_of_factor P cubicTwoIdeal hg cubicTwoIdeal_good
    _ _ (- omega ^ 0)
    (primaryCoord (-k + l - 1) (-k - 1)) hP rfl (primaryCoord_primary _ _) neg_two_primary
    (omega_isUnit.pow 0).neg (primaryCoord_ne_zero _ _) (primaryCoord_primary _ _) ?_ 2 ?_
  · simp only [primaryCoord_eq, lambda_def]
    push_cast
    all_goals ring_nf
    all_goals simp only [  omega_primitive.pow_eq_one, omega_sq_for_norm]
    all_goals ring
  · simp only [cubicValue_neg,  cubicValue_lambda_two,
        pow_zero,  map_one]

end

theorem cubicValue_lambda_primary (A B)
    (hP : P = Ideal.span {primaryCoord A B}) :
    cubicChar P hg (Ideal.Quotient.mk P lambda) = omega ^ (A % 3).toNat := by
  have hA : A = 3 * (A / 3) + A % 3 := by omega
  have hB : B = 3 * (B / 3) + B % 3 := by omega
  rcases show A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2 by omega with ha | ha | ha <;> rcases show B % 3 = 0 ∨ B % 3 = 1 ∨ B % 3 = 2 by omega with hb | hb | hb
  · simpa only [ha, Int.reduceToNat] using by
      have hP : P = Ideal.span {primaryCoord (3*(A/3)+0) (3*(B/3)+0)} := (by grind)
      refine supplement_of_factor P cubicTwoIdeal hg cubicTwoIdeal_good
        _ _ (- omega ^ 2)
        (primaryCoord (A/3) (B/3)) hP rfl (primaryCoord_primary _ _) neg_two_primary
        (omega_isUnit.pow 2).neg (primaryCoord_ne_zero _ _) (primaryCoord_primary _ _) ?_ 0 ?_
      · simp only [primaryCoord_eq, lambda_def]
        push_cast
        all_goals ring_nf
        all_goals simp only [omega_five, omega_four, omega_primitive.pow_eq_one, omega_sq_for_norm]
        all_goals ring
      · simp only [cubicValue_neg, map_pow, cubicValue_lambda_two,
          cubicValue_omega_two, show cubicChar P hg (Ideal.Quotient.mk P omega) = omega ^ 0 by
              rw [cubicValue_omega_primary P hg _ _ hP]
              congr 1
              omega, pow_zero, ]
        all_goals ring_nf
        all_goals simp only [  omega_six,
          ]
  · simpa only [ha, Int.reduceToNat] using by
      have hP : P = Ideal.span {primaryCoord (3*(A/3)+0) (3*(B/3)+1)} := (by grind)
      have hw : cubicChar P hg (Ideal.Quotient.mk P omega) = omega ^ 2 := by
        rw [cubicValue_omega_primary P hg _ _ hP]
        congr 1
        omega
      refine supplement_of_factor P cubicTwoIdeal hg cubicTwoIdeal_good
        _ _ (omega ^ 1)
        (primaryCoord (B/3) (-(A/3) + B/3)) hP rfl (primaryCoord_primary _ _) neg_two_primary
        (omega_isUnit.pow 1) (primaryCoord_ne_zero _ _) (primaryCoord_primary _ _) ?_ 0 ?_
      · simp only [primaryCoord_eq, lambda_def]
        push_cast
        all_goals ring_nf
        all_goals simp only [ omega_four, omega_primitive.pow_eq_one, omega_sq_for_norm]
        all_goals ring
      grind [cubicValue_lambda_two, cubicValue_omega_two, omega_five]
  · simpa only [ha, Int.reduceToNat] using supplement_case02 P hg (A/3) (B/3) (by grind)
  · simpa only [ha, Int.reduceToNat] using by
      have hP : P = Ideal.span {primaryCoord (3*(A/3)+1) (3*(B/3)+0)} := (by grind)
      refine supplement_of_factor P cubicTwoIdeal hg cubicTwoIdeal_good
        _ _ (omega ^ 2)
        (primaryCoord (-(A/3) - 1) (-(B/3))) hP rfl (primaryCoord_primary _ _) neg_two_primary
        (omega_isUnit.pow 2) (primaryCoord_ne_zero _ _) (primaryCoord_primary _ _) ?_ 1 ?_
      · simp only [primaryCoord_eq, lambda_def]
        push_cast
        all_goals ring_nf
        all_goals simp only [omega_five, omega_four, omega_primitive.pow_eq_one, omega_sq_for_norm]
        all_goals ring
      · simp only [ map_pow, cubicValue_lambda_two,
          cubicValue_omega_two, show cubicChar P hg (Ideal.Quotient.mk P omega) = omega ^ 2 by
              rw [cubicValue_omega_primary P hg _ _ hP]
              congr 1
              omega,  pow_one]
        all_goals ring_nf
  · simpa only [ha, Int.reduceToNat] using by
      have hP : P = Ideal.span {primaryCoord (3*(A/3)+1) (3*(B/3)+1)} := (by grind)
      refine supplement_of_factor P sevenIdeal hg sevenIdeal_good
        _ sevenPrime (- omega ^ 2)
        (primaryCoord (A/3) (B/3)) hP rfl (primaryCoord_primary _ _) sevenPrime_primary
        (omega_isUnit.pow 2).neg (primaryCoord_ne_zero _ _) (primaryCoord_primary _ _) ?_ 1 ?_
      · simp only [primaryCoord_eq, lambda_def, sevenPrime]
        push_cast
        all_goals ring_nf
        all_goals simp only [omega_five, omega_four, omega_primitive.pow_eq_one, omega_sq_for_norm]
        all_goals ring
      · simp only [cubicValue_neg, map_pow, cubicValue_lambda_seven,
          cubicValue_omega_seven, show cubicChar P hg (Ideal.Quotient.mk P omega) = omega ^ 1 by
              rw [cubicValue_omega_primary P hg _ _ hP]
              congr 1
              omega,  pow_one]
        all_goals ring_nf
  · simpa only [ha, Int.reduceToNat] using by
      have hP : P = Ideal.span {primaryCoord (3*(A/3)+1) (3*(B/3)+2)} := (by grind)
      refine supplement_of_factor P cubicTwoIdeal hg cubicTwoIdeal_good
        _ _ (- omega ^ 1)
        (primaryCoord (-(B/3) - 1) (A/3 - B/3)) hP rfl (primaryCoord_primary _ _) neg_two_primary
        (omega_isUnit.pow 1).neg (primaryCoord_ne_zero _ _) (primaryCoord_primary _ _) ?_ 1 ?_
      · simp only [primaryCoord_eq, lambda_def]
        push_cast
        all_goals ring_nf
        all_goals simp only [ omega_four, omega_primitive.pow_eq_one, omega_sq_for_norm]
        all_goals ring
      · simp only [cubicValue_neg,  cubicValue_lambda_two,
          cubicValue_omega_two, show cubicChar P hg (Ideal.Quotient.mk P omega) = omega ^ 0 by
              rw [cubicValue_omega_primary P hg _ _ hP]
              congr 1
              omega, pow_zero, pow_one]
        all_goals ring_nf
        all_goals simp only [   omega_five,
           omega_sq_for_norm]
  · simpa only [ha, Int.reduceToNat] using by
      have hP : P = Ideal.span {primaryCoord (3*(A/3)+2) (3*(B/3)+0)} := (by grind)
      refine supplement_of_factor P sevenIdeal hg sevenIdeal_good
        _ sevenPrime (- omega ^ 1)
        (primaryCoord (-(B/3)) (A/3 - B/3 + 1)) hP rfl (primaryCoord_primary _ _) sevenPrime_primary
        (omega_isUnit.pow 1).neg (primaryCoord_ne_zero _ _) (primaryCoord_primary _ _) ?_ 2 ?_
      · simp only [primaryCoord_eq, lambda_def, sevenPrime]
        push_cast
        all_goals ring_nf
        all_goals simp only [ omega_four, omega_primitive.pow_eq_one, omega_sq_for_norm]
        all_goals ring
      · simp only [cubicValue_neg,  cubicValue_lambda_seven,
          cubicValue_omega_seven, show cubicChar P hg (Ideal.Quotient.mk P omega) = omega ^ 1 by
              rw [cubicValue_omega_primary P hg _ _ hP]
              congr 1
              omega,  pow_one]
        all_goals ring_nf
        all_goals simp only [   omega_five,
           omega_sq_for_norm]
  · simpa only [ha, Int.reduceToNat] using supplement_case21 P hg (A/3) (B/3) (by grind)
  · simpa only [ha, Int.reduceToNat] using by
      refine supplement_of_factor P cubicTwoIdeal hg cubicTwoIdeal_good
        _ _ (omega ^ 0)
        (primaryCoord (A / 3 - B / 3) (A / 3 + 1)) (show P = Ideal.span {primaryCoord (3*(A/3)+2) (3*(B/3)+2)} by grind) rfl (primaryCoord_primary _ _) neg_two_primary
        (omega_isUnit.pow 0) (primaryCoord_ne_zero _ _) (primaryCoord_primary _ _) ?_ 2 ?_
      · simp only [primaryCoord_eq, lambda_def]
        push_cast
        all_goals ring_nf
        all_goals simp only [  omega_primitive.pow_eq_one, omega_sq_for_norm]
        all_goals ring
      · simp only [  cubicValue_lambda_two,
            pow_zero,  map_one]
