module

public import OAI.NumberTheory.DirichletL.Hecke.Coordinates

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeCharacterAnalytic

section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def additiveFiberEquiv
    (π : A →+ B) (hπ : Function.Surjective π) : A ≃ B × π.ker := by
  classical
  let r : B → A := fun b => (hπ b).choose
  have hr : ∀ b, π (r b) = b := by grind
  exact {
    toFun := fun a => (π a, ⟨a - r (π a), by simp [AddMonoidHom.mem_ker, hr]⟩)
    invFun := fun p => p.2 + r p.1
    left_inv := by grind
    right_inv := by
      rintro ⟨b, k⟩
      have hk : π k = 0 := k.property
      apply Prod.ext
      · grind
      · apply Subtype.ext
        grind }

theorem sum_comp_additiveHom
    [Fintype A] [Fintype B] (π : A →+ B) (hπ : Function.Surjective π) (f : B → ℂ) :
    ∑ a, f (π a) = (Nat.card π.ker : ℂ) * ∑ b, f b := by
  classical
  let : Fintype π.ker := Fintype.ofFinite _
  have hid (a : A) : f (π a) = (fun p : B × π.ker => f p.1) (additiveFiberEquiv π hπ a) := rfl
  simp_rw [hid]
  rw [(additiveFiberEquiv π hπ).bijective.sum_comp (fun p => f p.1)]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.card_eq_fintype_card]

end

def finCastEquiv (N) [NeZero N] : Fin N ≃ ZMod N where
  toFun a := a
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv a := Fin.ext (ZMod.val_natCast_of_lt a.isLt)
  right_inv z := ZMod.natCast_zmod_val z

variable (χ : HeckeFamily.Character) (hχ : χ.residue ≠ 1)
include hχ

theorem coefficients_sum_eq_zero :
    ∑ a, HeckeFamily.coefficients χ a = 0 := by
  classical
  let : Finite (HeckeFamily.O ⧸ χ.modulus) :=
    Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  let : Fintype (HeckeFamily.O ⧸ χ.modulus) := Fintype.ofFinite _
  let e := Equiv.prodCongr (finCastEquiv χ.period) (finCastEquiv χ.period)
  calc
    _ =
        _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact HeckeCoordinates.coefficients_eq_quotient_character χ a
    _ = _ :=
      e.bijective.sum_comp (fun a => χ.residue (HeckeCoordinates.coordinateQuotientHom χ a))
    _ = 0 := by rw [sum_comp_additiveHom (OAI.SevenEighths.HeckeCoordinates.coordinateQuotientHom χ) (HeckeCoordinates.coordinateQuotientHom_surjective χ), MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

theorem coefficients_zero_of_nonprincipal :
    HeckeFamily.coefficients χ (0, 0) = 0 := by
  simpa only [HeckeFamily.coefficients, HeckeFamily.elementCoeff,
    HeckeFamily.coordinateElement, Fin.val_zero, Int.natCast_zero, Int.cast_zero,
    zero_mul, zero_add, map_zero] using by
        rcases subsingleton_or_nontrivial (HeckeFamily.O ⧸ χ.modulus) with h | h
        · let := h
          exfalso
          apply hχ
          apply MulChar.ext'
          intro a
          have ha : a = 1 := Subsingleton.elim _ _
          grind
        · let := h
          exact χ.residue.map_zero

theorem continuedLattice_entire_nonprincipal : Differentiable ℂ (HeckeFamily.continuedLattice χ) := ((differentiable_id.const_cpow (Or.inl
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).mul
      Complex.differentiable_one_div_Gamma).mul (by
          intro s
          exact (HeckeTheta.pair (HeckeFamily.coefficients χ)).differentiableAt_Λ
            (Or.inr (by rw [HeckeTheta.pair_f₀, coefficients_zero_of_nonprincipal χ hχ]))
            (Or.inr (HeckeTheta.pair_g₀_eq_zero _ (coefficients_sum_eq_zero χ hχ))))
