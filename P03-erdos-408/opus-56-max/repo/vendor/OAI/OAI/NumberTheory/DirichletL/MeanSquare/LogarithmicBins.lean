module

public import OAI.NumberTheory.DirichletL.MeanSquare.SourceTransfer

public section

namespace OAI

open ActualEisensteinCubic EisensteinEmbedding

namespace SecondPassArithmetic

section

open FirstPassCubeLabels (bit conductorExponent dilationExponent retained parity primeProduct cubeActiveSupport)

theorem local_first_conductor_bound (parityBit e₁ e₂) (n) (hn : 0<n) :
    (if conductorExponent parityBit e₁ e₂=0 then 0 else 1)+dilationExponent parityBit e₁ e₂+
      bit (retained parityBit e₁ e₂)≤bit e₁+bit e₂+2*n := by
  have h : (if conductorExponent parityBit e₁ e₂=0 then 0 else 1)+dilationExponent parityBit e₁ e₂+
      bit (retained parityBit e₁ e₂)≤bit e₁+bit e₂+2 := by
    cases parityBit <;> cases e₁ <;> cases e₂ <;> decide
  omega

variable {ι : Type*} [DecidableEq ι] (p : ι → O)

omit [DecidableEq ι] in
theorem firstActiveProduct_as_primeProduct (S) (v) (ε₁ ε₂) :
    ∏ i∈cubeActiveSupport S v ε₁ ε₂,p i =
      primeProduct p S (fun i => if conductorExponent (parity (v i)) (ε₁ i) (ε₂ i)=0 then 0 else 1) := by
  unfold cubeActiveSupport primeProduct
  rw [Finset.prod_filter]
  simp

end

lemma first_row_numeric_bound (an en jn a1 a2 cn dn hn fn ell K B F : ℝ)
    (ha : 0≤an) (he : 0≤en) (hj : 0<jn) (h1 : 0<a1) (h2 : 0<a2) (hc : 0<cn)
    (hd : 0≤dn) (_hh : 0≤hn) (hf : 0≤fn) (hell : 0<ell) (hK : 0<K) (_hB : 0<B) (hF : 0<F)
    (hcon : an*en*jn≤a1*a2*B^4) (hfreq : hn≤ell^2*an*dn/(K*a1*a2*cn^2)) (hlabel : fn≤F) :
    hn*fn^2*en≤ell^2*B^4*F^2*dn/(K*cn^2*jn) := by
  calc
    _ ≤ ell^2*an*dn/(K*a1*a2*cn^2) *F^2*en := by
      apply mul_le_mul_of_nonneg_right _ he
      exact mul_le_mul hfreq (pow_le_pow_left₀ hf hlabel 2) (sq_nonneg _) (by positivity)
    _ = ell^2*dn*F^2/(K*cn^2) *(an*en/(a1*a2)) := by
      field_simp

    _ ≤ _ := mul_le_mul_of_nonneg_left (show an*en/(a1*a2)≤B^4/jn by
        apply (div_le_div_iff₀ (mul_pos h1 h2) hj).mpr
        linarith) (by positivity)
    _ = _ := by ring
