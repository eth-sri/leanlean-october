module

public import OAI.NumberTheory.DirichletL.Moments.FirstFamily
public import OAI.NumberTheory.DirichletL.Moments.AddedZero

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentRadicalFamily

open HeckeFamily HeckeRowClosure CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentFirstFamily

local notation "O" => ActualEisensteinCubic.O

theorem elementCoeff_power_pos (χ) (e) (he : 0<e) (n : O) :
    elementCoeff (χ.power e) n= elementCoeff χ n ^e := by
  by_cases hn : IsUnit (Ideal.Quotient.mk χ.modulus n)
  · exact elementCoeff_power_of_unit χ e n hn
  · rw [show elementCoeff (χ.power e) n=0 from MulChar.map_nonunit _ hn,show elementCoeff χ n=0 from MulChar.map_nonunit _ hn,zero_pow (Nat.ne_zero_of_lt he)]

theorem exists_product_presentation {ι } (S) (base)
    (χ : ι→Character) (e : ι→ℕ) (he : ∀i∈S,0<e i)
    (M : Ideal O) (hb : M≤base.modulus) (hχ : ∀i∈S,M≤(χ i).modulus) :
    ∃τ : Character,M≤τ.modulus ∧ ∀n:O,
      elementCoeff τ n=elementCoeff base n*∏i∈S, elementCoeff (χ i) n ^ e i := by
  induction S using Finset.induction_on with
  | empty => grind
  | @insert a S ha ih =>
    obtain ⟨τ,hτ,ht⟩ := ih (fun i hi=>he i (Finset.mem_insert_of_mem hi))
      (fun i hi=>hχ i (Finset.mem_insert_of_mem hi))
    refine ⟨τ.product ((χ a).power (e a)),le_inf hτ (hχ a (Finset.mem_insert_self _ _)),?_⟩
    intro n
    rw [elementCoeff_product,elementCoeff_power_pos _ _ (he a (Finset.mem_insert_self _ _)),
      ht,Finset.prod_insert ha]
    ring

theorem single_row_on_base (η) (m p n : O)
    (hmLam : λ₀∣m) (hm2 : (2:O)∣m)
    (hn : rowTwist (elementHom η) m 1 1 n≠0) :
    rowTwist (elementHom (η.power 0)) m 1 p n=idealRowHom p (Ideal.span {n}) := by
  have hs := (rowTwist_nonzero_coprime η m 1 1 n hmLam hm2 hn).1
  rw [rowTwist_extract_sixth_mask _ m 1 p n hs]
  change elementCoeff (η.power 0) n*coprimalityMask m n*idealRowHom (1^4*p) _=_
  rw [show elementCoeff (η.power 0) n=1 by rw [elementCoeff_power_of_unit η 0 n (MulChar.apply_ne_zero_iff.mp (left_ne_zero_of_mul hn)),pow_zero],one_pow,one_mul]
  simp [coprimalityMask,show IsCoprime m n by
      by_contra h
      apply hn
      rw [rowTwist_extract_sixth_mask _ m 1 1 n hs]
      simp [coprimalityMask,h]]

variable {ι : Type*}

theorem row_product_formula (S)
    (η) (m : O) (p : ι→O) (e : ι→ℕ)
    (hmLam : λ₀∣m) (hm2 : (2:O)∣m) (n) :
    rowTwist (elementHom η) m 1 1 n*
      ∏i∈S, rowTwist (elementHom (η.power 0)) m 1 (p i) n ^ e i =
      rowTwist (elementHom η) m 1 (∏i∈S, p i ^ e i) n := by
  conv_rhs => rw [rowTwist_row_factor]
  by_cases hn : rowTwist (elementHom η) m 1 1 n=0
  · grind
  have hs := (rowTwist_nonzero_coprime η m 1 1 n hmLam hm2 hn).1
  congr 1
  simp_rw [single_row_on_base η m _ n hmLam hm2 hn]
  induction S using Finset.induction_on with
  | empty => simpa using (idealRowHom_one_supported (Ideal.span {n}) hs).symm
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,idealRowHom_argument_mul,
      idealRowHom_argument_pow _ _ _ hs,ih]

theorem exists_radical_row_presentation [Fintype ι]
    (η : Character) (m : O) (hm : m≠0) (hmLam : λ₀∣m) (hm2 : (2:O)∣m)
    (p : ι→O) (hp : ∀i,Supported (Ideal.span {p i}))
    (e : ι→ℕ) (he : ∀i,0<e i) :
    ∃τ : Character,
      η.modulus*Ideal.span {m}*Ideal.span {(72:O)}* ∏i,Ideal.span {p i} ≤τ.modulus ∧
      τ.modulus.absNorm≤η.modulus.absNorm*(Ideal.span {m}).absNorm*
        (Ideal.span {(72:O)}).absNorm*∏i,(Ideal.span {p i}).absNorm ∧
      ∀n:O,elementCoeff τ n=rowTwist (elementHom η) m 1 (∏i, p i ^ e i) n := by
  obtain ⟨base,hbase,hbasec⟩ := exists_supported_row_presentation η m 1 hm
    CenteredMomentAddedZero.supported_one_element hmLam hm2
  choose χ hχ hc using fun i=>exists_supported_row_presentation (η.power 0) m (p i) hm
    (hp i) hmLam hm2
  let B := η.modulus*Ideal.span {m}*Ideal.span {(72:O)}
  let M := B*∏i,Ideal.span {p i}
  have hch (i : ι) : M≤(χ i).modulus := by
    rw [hχ i]
    apply Ideal.dvd_iff_le.mp
    exact mul_dvd_mul_left B (Finset.dvd_prod_of_mem (fun j=>Ideal.span {p j}) (Finset.mem_univ i))
  obtain ⟨τ,hM,ht⟩ := exists_product_presentation Finset.univ base χ e (fun i _=>he i) M (by
      rw [hbase,Ideal.span_singleton_one,←Ideal.one_eq_top,mul_one]
      exact Ideal.mul_le_left)
    (fun i _=>hch i)
  refine ⟨τ,hM,?_,?_⟩
  · simpa  using Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero
                (mul_ne_zero (mul_ne_zero η.modulus_ne_bot (Ideal.span_singleton_eq_bot.not.mpr hm))
                  (Ideal.span_singleton_eq_bot.not.mpr (by norm_num)))
                (Finset.prod_ne_zero_iff.mpr (fun i _=>(hp i).1)))))
            (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hM))
  · intro n
    rw [ht,hbasec]
    simp_rw [hc]
    exact row_product_formula Finset.univ η m p e hmLam hm2 n
