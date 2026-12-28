module

public import OAI.NumberTheory.DirichletL.ChineseRemainder.AdditiveCharacters
public import OAI.NumberTheory.DirichletL.Arithmetic.EisensteinIdeals

@[expose] public section

namespace OAI

open MulChar Filter MeasureTheory

noncomputable section

namespace ShortDraftGauss

open Complex

open scoped ComplexConjugate

variable {F : Type*} [Field F] [Fintype F]

variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive)
include hχ hψ

theorem norm_gaussSum_eq_sqrt_card :
    ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card F) := by
  let g := gaussSum χ ψ
  have hnorm : ‖g‖ ^ 2 = Fintype.card F := by
    apply Complex.ofReal_injective
    calc
      _ = _ := by norm_cast
      _ = _ := (Complex.mul_conj' g).symm
      _ = _ := show g * conj g = (Fintype.card F : ℂ) by
          have h := gaussSum_mul_gaussSum_eq_card hχ hψ
          rw [← star_gaussSum_eq] at h
          simpa only [g, Complex.star_def] using h
      _ = _ := by norm_cast
  nlinarith [norm_nonneg g, Real.sqrt_nonneg (Fintype.card F), Real.sq_sqrt (show (0 : ℝ) ≤ Fintype.card F by positivity)]

theorem norm_normalized_gaussSum :
    ‖(Real.sqrt (Fintype.card F) : ℂ)⁻¹ * gaussSum χ ψ‖ = 1 := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 (by positivity)), norm_gaussSum_eq_sqrt_card χ ψ hχ hψ]
  exact inv_mul_cancel₀ (by positivity)

end ShortDraftGauss

namespace ShortDraftSextic

open scoped Classical

variable {R : Type*} [CommRing R]

theorem sextic_power_is_unit_mask (χ : MulChar R ℂ)
    (hχ : χ ^ 6 = 1) (u) :
    χ (u ^ 6) = if IsUnit u then 1 else 0 := by
  classical
  rw [map_pow, ← MulChar.pow_apply' χ (by decide), hχ]
  by_cases hu : IsUnit u
  · simp [hu, MulChar.one_apply]
  · simp [hu]

end ShortDraftSextic

namespace ShortDraftQuadraticGauss

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem quadratic_gauss_as_square_phase (ψ : AddChar F ℂ)
    (hchar : ringChar F ≠ 2) (hψ : ψ ≠ 1) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ =
      ∑ x : F, ψ (x ^ 2) := by
  have hcount (y : F) :
      #{x : F | x ^ 2 = y}.toFinset =
        (quadraticChar F y : ℂ) + 1 := by
    exact_mod_cast quadraticChar_card_sqrts hchar y
  rw [show ∑ x : F, ψ (x ^ 2) = ∑ y : F, #{x : F | x ^ 2 = y}.toFinset * ψ y by
      rw [← Finset.sum_fiberwise (s := Finset.univ)
        (g := fun x => x ^ 2) (f := fun x => ψ _)]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_congr rfl (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [hx])]
      simp]
  simp_rw [hcount, add_mul]
  rw [Finset.sum_add_distrib]
  simp only [one_mul, AddChar.sum_eq_zero_of_ne_one hψ, add_zero]
  rfl

end ShortDraftQuadraticGauss

namespace EisensteinEPrimaryPhase

abbrev Coord := ZMod 4 × ZMod 4

def mul (x y : Coord) : Coord :=
  (x.1 * y.1 - x.2 * y.2,
   x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def odd (x : Coord)  := x.1.val % 2 = 1 ∨ x.2.val % 2 = 1

instance : DecidablePred odd := fun x =>
  inferInstanceAs (Decidable (x.1.val % 2 = 1 ∨ x.2.val % 2 = 1))

theorem odd_mul (x y) (hx : odd x) (hy : odd y) : odd (mul x y) := by
  decide +revert

end EisensteinEPrimaryPhase

namespace ActualEisensteinCoordinates

abbrev K := CyclotomicField 3 ℚ

abbrev O := NumberField.RingOfIntegers K

instance : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ

theorem hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ K

def omega : O := hζ.toInteger

def pb : PowerBasis ℤ O := hζ.integralPowerBasis

theorem pb_dim : pb.dim = 2 := by
  simp [pb, Nat.totient_prime Nat.prime_three]

theorem pb_gen : pb.gen = omega := hζ.integralPowerBasis_gen

theorem exists_coordinates (x) :
    ∃ a b : ℤ, x = a + b * omega := by
  let i0 : Fin pb.dim := ⟨0, by rw [pb_dim]; decide⟩
  let i1 : Fin pb.dim := ⟨1, by rw [pb_dim]; decide⟩
  let a : ℤ := (pb.basis.repr x) i0
  let b : ℤ := (pb.basis.repr x) i1
  refine ⟨a, b, ?_⟩
  have hsum := pb.basis.sum_repr x
  rw [show Finset.univ = {i0, i1} by grind [pb_dim]] at hsum
  have hne : i0 ≠ i1 := by decide
  rw [Finset.sum_insert (by grind), Finset.sum_singleton] at hsum
  simp only [pb.basis_eq_pow] at hsum
  grind [pb_gen]

def i0 : Fin pb.dim := ⟨0, by rw [pb_dim]; decide⟩

def i1 : Fin pb.dim := ⟨1, by rw [pb_dim]; decide⟩

section
variable (a b : ℤ)

def eval  := a + b * omega

theorem eval_basis :
    eval a b = a • pb.basis i0 + b • pb.basis i1 := by
  simp [eval, PowerBasis.basis_eq_pow, i0, i1, pb_gen, mul_comm]

end

theorem unique_coordinates {a b c d }
    (h : eval a b = eval c d) : a = c ∧ b = d := by
  have h0 := congrArg (fun x : O => (pb.basis.repr x) i0) h
  have h1 := congrArg (fun x : O => (pb.basis.repr x) i1) h
  have hne : i0 ≠ i1 := by decide
  rw [eval_basis, eval_basis] at h0 h1
  constructor
  · simpa only [map_add, map_smul, pb.basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, ite_eq_left, ite_eq_right hne.symm,
      smul_eq_mul, mul_one, mul_zero, add_zero] using h0
  · simpa only [map_add, map_smul, pb.basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, ite_eq_left, ite_eq_right hne,
      smul_eq_mul, mul_one, mul_zero, zero_add] using h1

theorem omega_sq : omega ^ 2 = -omega - 1 := by
  simpa [omega] using IsCyclotomicExtension.Rat.Three.eta_sq hζ

theorem eval_mul (a b c d) :
    eval a b * eval c d = eval (a*c-b*d) (a*d+b*c-b*d) := by
  simp only [eval]
  grind [omega_sq]

theorem eval_congr_mod_four {a b c d : ℤ}
    (ha : (a : ZMod 4) = c) (hb : (b : ZMod 4) = d) :
    ∃ z : O, eval a b - eval c d = 4 * z := by
  obtain ⟨u, hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub c a 4).mp ha.symm
  obtain ⟨v, hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub d b 4).mp hb.symm
  refine ⟨u + v * omega, ?_⟩
  dsimp [eval]
  rw [show a = c + 4*u by omega, show b = d + 4*v by omega]
  push_cast
  ring

section
variable (x : O)

theorem exists_pair :
    ∃ p : ℤ × ℤ, eval p.1 p.2 = x := by
  obtain ⟨a, b, h⟩ := exists_coordinates x
  exact ⟨(a, b), h.symm⟩

def coords  := Classical.choose (exists_pair x)

theorem eval_coords : eval (coords x).1 (coords x).2 = x :=
  Classical.choose_spec (exists_pair x)

def residue : EisensteinEPrimaryPhase.Coord :=
  ((coords x).1, (coords x).2)

end

theorem residue_eval (a b) :
    residue (eval a b) = ((a : ZMod 4), (b : ZMod 4)) := by
  have h := unique_coordinates (eval_coords (eval a b))
  exact Prod.ext (congrArg (fun n : ℤ => (n : ZMod 4)) h.1)
    (congrArg (fun n : ℤ => (n : ZMod 4)) h.2)

theorem residue_mul (x y) :
    residue (x*y) = EisensteinEPrimaryPhase.mul (residue x) (residue y) := by
  calc
    residue (x*y) = residue (eval (coords x).1 (coords x).2 *
        eval (coords y).1 (coords y).2) := by rw [eval_coords, eval_coords]
    _ = EisensteinEPrimaryPhase.mul (residue x) (residue y) := by
      rw [eval_mul, residue_eval]
      simp [residue, EisensteinEPrimaryPhase.mul]

theorem congr_mod_four_of_residue_eq {x y }
    (h : residue x = residue y) : ∃ z, x-y = 4*z := by
  rw [←eval_coords x, ←eval_coords y]
  apply eval_congr_mod_four
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

section
variable (v : EisensteinEPrimaryPhase.Coord)

def lift  :=
  eval v.1.val v.2.val

theorem residue_lift :
    residue (lift v) = v := by
  simp [lift, residue_eval]

end

theorem residue_two : residue 2 = (2, 0) := by
  rw [← show eval 2 0 = 2 by simp [eval], residue_eval]
  norm_num

section
variable (v : EisensteinEPrimaryPhase.Coord)

theorem not_odd_mul_two :
    ¬ EisensteinEPrimaryPhase.odd
      (EisensteinEPrimaryPhase.mul (2, 0) v) := by
  decide +revert

theorem not_odd_cast_zero
    (h : ¬ EisensteinEPrimaryPhase.odd v) :
    (ZMod.cast v.1 : ZMod 2) = 0 ∧
      (ZMod.cast v.2 : ZMod 2) = 0 := by
  decide +revert

end

theorem odd_residue_iff_not_two_dvd (x) :
    EisensteinEPrimaryPhase.odd (residue x) ↔ ¬ 2 ∣ x := by
  constructor
  · intro hx hdiv
    obtain ⟨y, hy⟩ := hdiv
    grind [residue_mul, residue_two, not_odd_mul_two]
  · intro hdiv
    by_contra hodd
    obtain ⟨ha, hb⟩ := not_odd_cast_zero _ hodd
    obtain ⟨a, ha2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (coords x).1 2).mp (by simpa [residue, ZMod.cast_intCast (by decide : 2 ∣ 4)] using ha)
    obtain ⟨b, hb2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (coords x).2 2).mp (by simpa [residue, ZMod.cast_intCast (by decide : 2 ∣ 4)] using hb)
    apply hdiv
    refine ⟨eval a b, ?_⟩
    rw [← eval_coords x]
    dsimp [eval]
    rw [ha2, hb2]
    push_cast
    ring
