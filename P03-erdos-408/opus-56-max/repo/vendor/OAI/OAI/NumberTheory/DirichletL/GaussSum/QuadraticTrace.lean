module

public import OAI.NumberTheory.DirichletL.Arithmetic.LatticeCount

@[expose] public noncomputable section

namespace OAI

open Filter Finset

namespace ActualEisensteinCubic

section

open ActualEisensteinCoordinates ShortDraftLatticeCount

theorem omega_sq_for_norm : omega ^ 2 = -omega - 1 := by
  simpa [omega] using
    IsCyclotomicExtension.Rat.Three.eta_sq
      (IsCyclotomicExtension.zeta_spec 3 ℚ K)

theorem conjO_eval_coordinates (a b) :
    conjO (eval a b) = eval (a - b) (-b) := by
  simp only [eval, map_add, map_mul, map_intCast, show ActualEisensteinCoordinates.omega = omega from rfl, conjO_omega]
  rw [omega_sq_for_norm]
  push_cast
  ring

variable (p : O)

theorem coordinate_norm_eq_mul_conjO :
    q (coords p) = p * conjO p := by
  let a := (coords p).1
  let b := (coords p).2
  symm
  calc
    _ = _ := by
      rw [(eval_coords p).symm, conjO_eval_coordinates]
    _ = _ := by
      rw [eval_mul]
      simp only [eval, q]
      grind

theorem algebraNorm_eq_coordinate_norm :
    Algebra.norm ℤ p = q (coords p) := by
  exact_mod_cast (norm_int_eq_mul_conjO p).trans
        (coordinate_norm_eq_mul_conjO p).symm

theorem qNat_eq_absNorm_span :
    qNat p = Ideal.absNorm (Ideal.span {p}) := by
  rw [Ideal.absNorm_span_singleton, algebraNorm_eq_coordinate_norm]
  unfold qNat
  apply Nat.cast_injective (R := ℤ)
  rw [Int.toNat_of_nonneg (qO_nonneg p),
    Int.natAbs_of_nonneg (qO_nonneg p)]

end

section

open EisensteinEmbedding ConcreteTraceCRT

section
variable (m : ℕ)

theorem rational_modulus_card (_hm : m ≠ 0) :
    Nat.card (O ⧸ Ideal.span {(m : O)}) = m ^ 2 := by
  calc
    Nat.card (O ⧸ Ideal.span {(m : O)}) =
        Ideal.absNorm (Ideal.span {(m : O)}) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = (Algebra.norm ℤ (m : O)).natAbs :=
      Ideal.absNorm_span_singleton (m : O)
    _ = _ := by rw [show Algebra.norm ℤ (m : O) = m ^ 2 by
        simpa [EisensteinEmbedding.pb_dim] using Algebra.norm_algebraMap_of_basis
              EisensteinEmbedding.pb.basis m]; simp

private theorem mk_eval_congr_mod (a b c d : ℤ)
    (ha : (a : ZMod m) = c) (hb : (b : ZMod m) = d) :
    Ideal.Quotient.mk (Ideal.span {(m : O)})
        (ActualEisensteinCoordinates.eval a b) =
      Ideal.Quotient.mk (Ideal.span {(m : O)})
        (ActualEisensteinCoordinates.eval c d) := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  obtain ⟨r, hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub c a m).mp ha.symm
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub d b m).mp hb.symm
  apply (Ideal.mem_span_singleton).mpr
  refine ⟨ActualEisensteinCoordinates.eval r s, ?_⟩
  dsimp [ActualEisensteinCoordinates.eval]
  rw [show a = c + m*r by omega, show b = d + m*s by omega]
  push_cast
  ring

noncomputable def rationalCoordMap :
    ZMod m × ZMod m → O ⧸ Ideal.span {(m : O)} :=
  fun ab => Ideal.Quotient.mk (Ideal.span {(m : O)})
    (ActualEisensteinCoordinates.eval (ZMod.cast ab.1) (ZMod.cast ab.2))

noncomputable def rationalCoordEquiv (hm : m ≠ 0) :
    ZMod m × ZMod m ≃ (O ⧸ Ideal.span {(m : O)}) := by
  letI : NeZero m := ⟨hm⟩
  letI : Finite (O ⧸ Ideal.span {(m : O)}) :=
    finite_quotient_span (by exact_mod_cast hm)
  letI : Fintype (O ⧸ Ideal.span {(m : O)}) := Fintype.ofFinite _
  refine Equiv.ofBijective (rationalCoordMap m) ?_
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · exact show Function.Surjective (rationalCoordMap m) by
      intro x
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨a, b, hab⟩ := ActualEisensteinCoordinates.exists_coordinates z
      refine ⟨((a : ZMod m), (b : ZMod m)), ?_⟩
      rw [hab]
      apply mk_eval_congr_mod
      · exact ZMod.intCast_zmod_cast _
      simp
  · have hq : Fintype.card (O ⧸ Ideal.span {(m : O)}) = m ^ 2 := by
      simpa only [Nat.card_eq_fintype_card] using rational_modulus_card m hm
    simp [hq, Fintype.card_prod, sq]

end

theorem eisEmbedding_eval (a b) :
    eisEmbedding (ActualEisensteinCoordinates.eval a b) =
      a + b * omega3 := by
  rw [ActualEisensteinCoordinates.eval, show ActualEisensteinCoordinates.omega = EisensteinEmbedding.pb.gen by
      rw [← ActualEisensteinCoordinates.pb_gen]
      rfl]
  exact EisensteinEmbedding.embedding_apply_ab omega3 omega3_sq a b

end

section

section
variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)
include hgood

theorem cubic_roots_reduce_injective {x y }
    (hx : x ^ 3 = 1) (hy : y ^ 3 = 1)
    (hxy : Ideal.Quotient.mk P x = Ideal.Quotient.mk P y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := omega_primitive.eq_pow_of_pow_eq_one hx
  obtain ⟨j, hj, rfl⟩ := omega_primitive.eq_pow_of_pow_eq_one hy
  have hij : i = j := by
    apply (omega_reduced_primitive P hgood).pow_inj hi hj
    grind
  grind

theorem cubicChar_omega :
    cubicChar P hgood (Ideal.Quotient.mk P omega) =
      omega ^ ((Nat.card (O ⧸ P) - 1) / 3) := by
  let χ := cubicChar P hgood
  apply cubic_roots_reduce_injective P hgood (by
      rw [← χ.pow_apply' (by decide), cubicChar_pow_three P hgood]
      exact MulChar.one_apply ((omega_reduced_primitive P hgood).isUnit (by decide))) (by rw [← pow_mul, Nat.mul_comm, pow_mul, omega_primitive.pow_eq_one, one_pow])
  rw [map_pow]
  exact cubicChar_reduce P hgood (Ideal.Quotient.mk P omega)

end

theorem finiteSquarefreeRow_one
    {ι } (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hgood : ∀ i, lambda ∉ P i) (S) :
    finiteSquarefreeRow P hgood S 1 = 1 := by
  classical
  unfold finiteSquarefreeRow
  simp

open EisensteinEmbedding ConcreteTraceCRT

theorem breveE_int_trace_div (q u v : ℤ) (_hq : q ≠ 0) :
    ShortDraftTrace.breveE
      ((u + v * omega3) / eisLam / q) =
      Complex.exp (2 * Real.pi * Complex.I * v / q) := by
  have htrace := ShortDraftTrace.trace_div_lam omega3 omega3_sq
    ShortDraftTrace.omega_conj u v
  have hL : ((u : ℂ) + (v : ℂ) * omega3) / eisLam +
      star (((u : ℂ) + (v : ℂ) * omega3) / eisLam) = (v : ℂ) := by
    simpa only [eisLam, Complex.star_def] using htrace
  change Complex.exp (2 * Real.pi * Complex.I *
    ((u + v * omega3) / eisLam / q +
      star ((u + v * omega3) / eisLam / q))) = _
  rw [show star ((u + v * omega3) / eisLam / q) =
      star ((u + v * omega3) / eisLam) / q by simp]
  grind
