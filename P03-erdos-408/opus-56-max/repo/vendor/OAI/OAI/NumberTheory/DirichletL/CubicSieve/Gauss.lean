module

public import OAI.NumberTheory.DirichletL.CubicSieve.Gcd

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open CompletedGauss ConcreteTraceCRT

open scoped Classical

noncomputable section

local notation "O" => ActualEisensteinCubic.O

section
variable (I : Ideal O) (hI : Admissible I)

def cubicQuotientCharacter : MulChar (O ⧸ I) ℂ where
  toFun := CompletedGauss.cubicRow I hI.2
  map_one' := by simp [CompletedGauss.cubicRow]
  map_mul' x y := by simp only [CompletedGauss.cubicRow, map_mul, Finset.prod_mul_distrib]
  map_nonunit' x hx := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [CubicEisenstein.cubicRow_eq_idealSymbol I hI.2 hI.1]
    have hcop : ¬ IsCoprime I (Ideal.span {z}) := by
      simpa only [CubicEisenstein.isUnit_quotient_iff_sup, Ideal.isCoprime_iff_sup_eq] using hx
    have hc := idealSymbol_cube_mask I z hI.2
    grind

@[simp] lemma cubicQuotientCharacter_mk (z : O) :
    cubicQuotientCharacter I hI (Ideal.Quotient.mk I z) = cubicRow I z :=
  CubicEisenstein.cubicRow_eq_idealSymbol I hI.2 hI.1 z

lemma cubicQuotientCharacter_neg_one :
    cubicQuotientCharacter I hI (-1) = 1 := by
  have h3 := congrArg (fun χ : MulChar (O ⧸ I) ℂ => χ (-1)) (show cubicQuotientCharacter I hI ^ 3 = 1 by
      apply DFunLike.ext
      intro x
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [MulChar.pow_apply' _ (by decide), cubicQuotientCharacter_mk, cubicRow,
        idealSymbol_cube_mask I z hI.2]
      have hu : IsUnit (Ideal.Quotient.mk I z) ↔ IsCoprime I (Ideal.span {z}) := by
        rw [CubicEisenstein.isUnit_quotient_iff_sup, Ideal.isCoprime_iff_sup_eq]
      by_cases h : IsUnit (Ideal.Quotient.mk I z)
      · rw [ite_eq_left (hu.mp h), MulChar.one_apply h]
      · rw [ite_eq_right (fun hcop => h (hu.mpr hcop)), MulChar.map_nonunit _ h])
  rw [MulChar.pow_apply' _ (by decide), MulChar.one_apply isUnit_neg_one] at h3
  have h2 : cubicQuotientCharacter I hI (-1) ^ 2 = 1 := by rw [← map_pow]; norm_num
  calc
    _ = cubicQuotientCharacter I hI (-1) ^ 2 * cubicQuotientCharacter I hI (-1) := by rw [h2, one_mul]
    _ = cubicQuotientCharacter I hI (-1) ^ 3 := by ring
    _ = 1 := h3

end

def quotientCharacterTransport {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (χ : MulChar S ℂ) : MulChar R ℂ where
  toFun x := χ (e x)
  map_one' := by simp
  map_mul' x y := by simp
  map_nonunit' x hx := MulChar.map_nonunit χ (fun h => hx (by simpa using h.map e.symm.toMonoidHom))

section
variable (I : Ideal O) (hI : Admissible I)

def principalCubicCharacter :
    MulChar (O ⧸ Ideal.span {primaryGenerator I}) ℂ :=
  quotientCharacterTransport (Ideal.quotEquivOfEq (primaryGenerator_spec I hI.2).1)
    (cubicQuotientCharacter I hI)

@[simp] lemma principalCubicCharacter_mk (z : O) :
    principalCubicCharacter I hI (Ideal.Quotient.mk _ z) = cubicRow I z := by
  change cubicQuotientCharacter I hI ((Ideal.quotEquivOfEq (primaryGenerator_spec I hI.2).1) (Ideal.Quotient.mk _ z)) = _
  rw [Ideal.quotEquivOfEq_mk, cubicQuotientCharacter_mk]

lemma gaussTwo_eq_gaussSum :
    let : Finite (O ⧸ Ideal.span {primaryGenerator I}) := finite_quotient_span hI.2
    let : Fintype (O ⧸ Ideal.span {primaryGenerator I}) := Fintype.ofFinite _
    gaussTwo I hI.2 = gaussSum (principalCubicCharacter I hI)
      (eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
        (primaryGenerator I) hI.2) / ‖eisEmbedding (primaryGenerator I)‖ := by
  congr 1

end

lemma gaussSum_inverse_of_even {R } [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (heven : χ (-1) = 1) :
    gaussSum χ⁻¹ ψ = star (gaussSum χ ψ) := by
  rw [star_gaussSum_eq]
  have h := gaussSum_mulShift χ⁻¹ ψ (-1)
  rw [Units.coe_neg_one, ← ψ.inv_mulShift, show χ⁻¹ (-1) = 1 by rw [← MulChar.star_apply', heven, star_one], one_mul] at h
  exact h.symm

def cubicPairGauss (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J) : ℂ := by
  let a := primaryGenerator I
  let b := primaryGenerator J
  let : Finite (O ⧸ (Ideal.span {a}) * (Ideal.span {b})) := finite_quotient_product hI.2 hJ.2
  let : Fintype (O ⧸ (Ideal.span {a}) * (Ideal.span {b})) := Fintype.ofFinite _
  exact (∑ x : O ⧸ (Ideal.span {a}) * (Ideal.span {b}),
    (principalCubicCharacter I hI)⁻¹ (Ideal.Quotient.factor Ideal.mul_le_left x) *
      principalCubicCharacter J hJ (Ideal.Quotient.factor Ideal.mul_le_right x) *
      eisTraceProdChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates a b hI.2 hJ.2 x) /
      ((‖eisEmbedding a‖ : ℂ) * (‖eisEmbedding b‖ : ℂ))

