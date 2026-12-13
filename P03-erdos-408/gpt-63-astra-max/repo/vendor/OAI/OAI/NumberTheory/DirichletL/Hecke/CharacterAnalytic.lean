module

public import OAI.NumberTheory.DirichletL.Hecke.Operations
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeCoordinates
open HeckeFamily

private instance : IsCyclotomicExtension {3} ℚ K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

private theorem hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K) 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K
private def pb : PowerBasis ℤ O := hζ.integralPowerBasis

private theorem pb_dim : pb.dim = 2 := by
  simp [pb, Nat.totient_prime Nat.prime_three]

private theorem pb_gen : pb.gen = HeckeFamily.omega := hζ.integralPowerBasis_gen

theorem coordinateElement_surjective :
    Function.Surjective fun n : ℤ × ℤ => coordinateElement n.1 n.2 := by
  intro x
  let i0 : Fin pb.dim := ⟨0, by rw [pb_dim]; decide⟩
  let i1 : Fin pb.dim := ⟨1, by rw [pb_dim]; decide⟩
  let a := pb.basis.repr x i0
  let b := pb.basis.repr x i1
  refine ⟨(a,b), ?_⟩
  have hsum := pb.basis.sum_repr x
  have huniv : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1} := by
    ext i
    have hi : i.val < 2 := by simpa only [pb_dim] using i.isLt
    have hv : i.val = 0 ∨ i.val = 1 := by omega
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hv with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  rw [huniv] at hsum
  have hne : i0 ≠ i1 := by decide
  rw [Finset.sum_insert <| by
    simpa only [Finset.mem_singleton] using hne, Finset.sum_singleton] at hsum
  simp only [pb.basis_eq_pow] at hsum
  simpa [a, b, i0, i1, pb_gen, coordinateElement, smul_eq_mul, mul_comm] using hsum

variable (χ : Character)

def intQuotientHom : ℤ →+ (O ⧸ χ.modulus) :=
  Ideal.Quotient.mk χ.modulus |>.toAddMonoidHom.comp <| Int.castAddHom O

def zmodQuotientHom : ZMod χ.period →+ (O ⧸ χ.modulus) :=
  ZMod.lift χ.period ⟨intQuotientHom χ, by
    change Ideal.Quotient.mk χ.modulus ((χ.period : ℤ) : O) = 0
    simpa only [Int.cast_natCast] using quotient_period χ⟩

@[simp] theorem zmodQuotientHom_intCast (a : ℤ) :
    zmodQuotientHom χ (a : ZMod χ.period) = Ideal.Quotient.mk χ.modulus (a : O) :=
  ZMod.lift_coe _ _ _

@[simp] theorem zmodQuotientHom_natCast (a : ℕ) :
    zmodQuotientHom χ (a : ZMod χ.period) = Ideal.Quotient.mk χ.modulus (a : O) := by
  simpa using zmodQuotientHom_intCast χ (a : ℤ)

def coordinateQuotientHom :
    (ZMod χ.period × ZMod χ.period) →+ (O ⧸ χ.modulus) where
  toFun p := zmodQuotientHom χ p.1 +
    zmodQuotientHom χ p.2 * Ideal.Quotient.mk χ.modulus HeckeFamily.omega
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring

@[simp] theorem coordinateQuotientHom_intCast (a b : ℤ) :
    coordinateQuotientHom χ (a, b) =
      Ideal.Quotient.mk χ.modulus (coordinateElement a b) := by
  simp only [coordinateQuotientHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    zmodQuotientHom_intCast, coordinateElement, map_add, map_mul]

theorem coordinateQuotientHom_surjective :
    Function.Surjective <| coordinateQuotientHom χ := by
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨a,b⟩, hab⟩ := coordinateElement_surjective z
  change coordinateElement a b = z at hab
  exact ⟨(a,b), by rw [coordinateQuotientHom_intCast, hab]⟩

theorem coefficients_eq_quotient_character (a : Fin χ.period × Fin χ.period) :
    coefficients χ a = χ.residue (coordinateQuotientHom χ (a.1, a.2)) := by
  simp [HeckeFamily.coefficients, HeckeFamily.elementCoeff, coordinateQuotientHom,
    coordinateElement]

end OAI.SevenEighths.HeckeCoordinates

namespace OAI.SevenEighths.HeckeCharacterAnalytic

section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def additiveFiberEquiv
    (π : A →+ B) (hπ : Function.Surjective π) : A ≃ B × π.ker := by
  classical
  let r : B → A := fun b => hπ b |>.choose
  have hr : ∀ b, π (r b) = b := fun b => hπ b |>.choose_spec
  exact {
    toFun := fun a => (π a, ⟨a - r (π a), by simp [AddMonoidHom.mem_ker, hr]⟩)
    invFun := fun p => p.2 + r p.1
    left_inv := by intro a; simp
    right_inv := by
      rintro ⟨b, k⟩
      have hk : π k = 0 := k.property
      apply Prod.ext
      · simp [hr, hk]
      · apply Subtype.ext
        simp [hr, hk] }

theorem sum_comp_additiveHom
    [Fintype A] [Fintype B] (π : A →+ B) (hπ : Function.Surjective π) (f : B → ℂ) :
    (∑ a, f (π a)) = (Nat.card π.ker : ℂ) * ∑ b, f b := by
  classical
  let : Fintype π.ker := Fintype.ofFinite _
  have hid (a : A) : f (π a) = (f ·.1) (additiveFiberEquiv π hπ a) := rfl
  simp_rw [hid]
  rw [additiveFiberEquiv π hπ |>.bijective.sum_comp (f ·.1)]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.card_eq_fintype_card]

end

theorem sum_residue_pullback_eq_zero {A R : Type*} [AddCommGroup A] [Fintype A]
    [CommRing R] [Fintype R] (π : A →+ R) (hπ : Function.Surjective π)
    (χ : MulChar R ℂ) (hχ : χ ≠ 1) : (∑ a, χ (π a)) = 0 := by
  rw [sum_comp_additiveHom π hπ, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

def finCastEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun a := (a : ℕ)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv a := Fin.ext <| ZMod.val_natCast_of_lt a.isLt
  right_inv z := ZMod.natCast_zmod_val z

variable (χ : HeckeFamily.Character) (hχ : χ.residue ≠ 1)
include hχ

theorem coefficients_sum_eq_zero :
    (∑ a, HeckeFamily.coefficients χ a) = 0 := by
  classical
  let :=
    Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  let : Fintype <| HeckeFamily.O ⧸ χ.modulus := Fintype.ofFinite _
  let e := Equiv.prodCongr (finCastEquiv χ.period) <| finCastEquiv χ.period
  exact Eq.trans
    (by
      apply Finset.sum_congr rfl
      intro a _
      exact HeckeCoordinates.coefficients_eq_quotient_character χ a)
    <| Eq.trans
      (e.bijective.sum_comp fun a => χ.residue <| HeckeCoordinates.coordinateQuotientHom χ a)
      <| sum_residue_pullback_eq_zero
      (HeckeCoordinates.coordinateQuotientHom χ)
      (HeckeCoordinates.coordinateQuotientHom_surjective χ) χ.residue hχ

theorem continuedLattice_differentiableAt_nonprincipal {s : ℂ} (hs₀ : s ≠ 0) :
    DifferentiableAt ℂ (HeckeFamily.continuedLattice χ) s :=
  HeckeFamily.continuedLattice_differentiableAt χ hs₀
    <| Or.inr <| coefficients_sum_eq_zero χ hχ

theorem residue_zero_of_nonprincipal :
    χ.residue 0 = 0 := by
  rcases subsingleton_or_nontrivial <| HeckeFamily.O ⧸ χ.modulus with h | h
  · let := h
    exfalso
    apply hχ
    apply MulChar.ext'
    intro a
    have ha : a = 1 := Subsingleton.elim _ _
    simp [ha]
  · exact χ.residue.map_zero

theorem coefficients_zero_of_nonprincipal :
    HeckeFamily.coefficients χ (0, 0) = 0 := by
  simpa only [HeckeFamily.coefficients, HeckeFamily.elementCoeff,
    HeckeFamily.coordinateElement, Fin.val_zero, Int.natCast_zero, Int.cast_zero,
    zero_mul, zero_add, map_zero] using residue_zero_of_nonprincipal χ hχ

theorem completed_entire_nonprincipal :
    Differentiable ℂ <| HeckeTheta.completed <| HeckeFamily.coefficients χ := fun s => HeckeTheta.pair (HeckeFamily.coefficients χ) |>.differentiableAt_Λ
    (Or.inr <| by rw [HeckeTheta.pair_f₀, coefficients_zero_of_nonprincipal χ hχ])
    <| Or.inr <| HeckeTheta.pair_g₀_eq_zero _ <| coefficients_sum_eq_zero χ hχ

theorem continuedLattice_entire_nonprincipal : Differentiable ℂ <| HeckeFamily.continuedLattice χ := differentiable_id.const_cpow (Or.inl
    <| Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) |>.mul
      Complex.differentiable_one_div_Gamma |>.mul <| completed_entire_nonprincipal χ hχ

end OAI.SevenEighths.HeckeCharacterAnalytic
