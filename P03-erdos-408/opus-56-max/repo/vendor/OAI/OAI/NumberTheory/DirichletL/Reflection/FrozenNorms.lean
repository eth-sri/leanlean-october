module

public import OAI.NumberTheory.DirichletL.Reflection.BoundedTemplates

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein FiniteGaussPhase

open scoped Classical

noncomputable section

variable {ι : Type*} {p : ι → Eis} {N a c : Eis} {mode : Bool}

lemma frozenCofactorCharacter_product_norm [∀ i, (Ideal.span {p i}).IsMaximal]
    (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (i) (S) (hi : i ∉ S) (j) :
    ‖frozenCofactorCharacter (Ideal.span {p i}) (hg i) j (∏ k ∈ S, p k)‖ = 1 := by
  rw [map_prod,norm_prod]
  apply Finset.prod_eq_one
  intro k hk
  have hn := crossSymbol_norm hg hcop i k (fun h => hi (h ▸ hk))
  unfold frozenCofactorCharacter
  split_ifs
  · simp only [MonoidHom.comp_apply,RingHom.toMonoidHom_eq_coe,MulChar.coe_toMonoidHom,
      MulChar.pow_apply' _ (by decide : 2 ≠ 0),MulChar.inv_apply_eq_inv',norm_pow,norm_inv]
    change ‖MixedCrossSeparation.crossSymbol p hg i k‖⁻¹^2 = 1
    grind
  · simp only [MonoidHom.comp_apply,RingHom.toMonoidHom_eq_coe,MulChar.coe_toMonoidHom,
      MulChar.pow_apply' _ (by omega : 2*j+2 ≠ 0),norm_pow]
    change ‖MixedCrossSeparation.crossSymbol p hg i k‖^(2*j+2) = 1
    rw [hn,one_pow]

variable [Fintype ι]

lemma frozenCore_norm [∀ i, (Ideal.span {p i}).IsMaximal]
    (D : ControlledStratumArithmetic p N a c mode)
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (hchar : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2)
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (j) (F) (hj : ∀ i ∈ F, j i < 6) : ‖frozenCore hp hg c j F‖ = 1 := by
  rw [frozenCore,norm_prod]
  apply Finset.prod_eq_one
  intro i hi
  rw [norm_mul, show ‖frozenPrimeScalar (p i) c (hp i) (hg i) (j i)‖ = 1 by
      have hh := local_phase_norm D hp hg hchar i (j i) (hj i hi)
      rw [controlled_frozen_phase,norm_mul] at hh
      have hn : ‖frozenCofactorCharacter (Ideal.span {p i}) (hg i) (j i) (cofactor p i)‖ = 1 := frozenCofactorCharacter_product_norm hg hcop i _ (by simp) (j i)
      grind,one_mul]
  exact frozenCofactorCharacter_product_norm hg hcop i _ (by simp) _
