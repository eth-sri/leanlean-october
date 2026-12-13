module

public import OAI.NumberTheory.DirichletL.Arithmetic.LatticeCount

@[expose] public noncomputable section

namespace OAI.ActualEisensteinCubic
open MulChar
open scoped Topology Classical

section
open ActualEisensteinCoordinates ShortDraftLatticeCount

theorem omega_sq_for_norm : omega ^ 2 = -omega - 1 := IsCyclotomicExtension.Rat.Three.eta_sq
      <| IsCyclotomicExtension.zeta_spec 3 ℚ K

theorem conjO_eval_coordinates (a b : ℤ) :
    conjO (eval a b) = eval (a - b) (-b) := by
  have hω : ActualEisensteinCoordinates.omega = omega := rfl
  simp only [eval, map_add, map_mul, map_intCast, hω, conjO_omega]
  rw [omega_sq_for_norm]
  push_cast
  ring

variable (p : O)

theorem coordinate_norm_eq_mul_conjO :
    ((q <| coords p : ℤ) : O) = p * conjO p := by
  let a := coords p |>.1
  let b := coords p |>.2
  symm
  calc
    _ = eval a b * eval (a - b) (-b) := by
      rw [eval_coords p |>.symm, conjO_eval_coordinates]
    _ = _ := by
      rw [eval_mul]
      simp only [eval, q]
      push_cast
      ring

theorem algebraNorm_eq_coordinate_norm :
    Algebra.norm ℤ p = q (coords p) := by
  exact_mod_cast (norm_int_eq_mul_conjO p |>.trans
    (coordinate_norm_eq_mul_conjO p).symm)

theorem qNat_eq_absNorm_span :
    qNat p = Ideal.absNorm ⟮p⟯ := by
  rw [Ideal.absNorm_span_singleton, algebraNorm_eq_coordinate_norm]
  unfold qNat
  apply Nat.cast_injective (R := ℤ)
  rw [Int.toNat_of_nonneg <| qO_nonneg p,
    Int.natAbs_of_nonneg <| qO_nonneg p]

end

section
open EisensteinEmbedding ConcreteTraceCRT

section
variable (m : ℕ)

theorem rational_modulus_card (_hm : m ≠ 0) :
    Nat.card (O ⧸ ⟮(m : O)⟯) = m ^ 2 := by
  calc
    _ =
        _ := rfl
    _ = _ :=
      Ideal.absNorm_span_singleton (m : O)
  rw [show Algebra.norm ℤ (m : O) = (m : ℤ) ^ 2 by
      have h := Algebra.norm_algebraMap_of_basis
        EisensteinEmbedding.pb.basis (m : ℤ)
      simpa [EisensteinEmbedding.pb_dim] using h]; simp

private theorem mk_eval_congr_mod (a b c d : ℤ)
    (ha : (a : ZMod m) = c) (hb : (b : ZMod m) = d) :
    Ideal.Quotient.mk ⟮(m : O)⟯
        (ActualEisensteinCoordinates.eval a b) =
      Ideal.Quotient.mk ⟮(m : O)⟯
        (ActualEisensteinCoordinates.eval c d) := by
  apply Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mpr
  obtain ⟨r, hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub c a m |>.mp ha.symm)
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub d b m |>.mp hb.symm)
  apply (Ideal.mem_span_singleton).mpr
  refine ⟨ActualEisensteinCoordinates.eval r s, ?_⟩
  dsimp [ActualEisensteinCoordinates.eval]
  rw [show a = c + m*r by omega, show b = d + m*s by omega]
  push_cast
  ring

noncomputable def rationalCoordMap :
    ZMod m × ZMod m → O ⧸ ⟮(m : O)⟯ :=
  fun ab => Ideal.Quotient.mk ⟮(m : O)⟯
    <| ActualEisensteinCoordinates.eval (ZMod.cast ab.1) <| ZMod.cast ab.2

theorem rationalCoordMap_surjective :
    Function.Surjective <| rationalCoordMap m := by
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, b, hab⟩ := ActualEisensteinCoordinates.exists_coordinates z
  refine ⟨((a : ZMod m), (b : ZMod m)), ?_⟩
  change Ideal.Quotient.mk ⟮(m : O)⟯
      (ActualEisensteinCoordinates.eval (ZMod.cast (a : ZMod m))
        <| ZMod.cast (b : ZMod m)) = _
  rw [hab]
  apply mk_eval_congr_mod
  · exact ZMod.intCast_zmod_cast _
  · exact ZMod.intCast_zmod_cast _

noncomputable def rationalCoordEquiv (hm : m ≠ 0) :
    ZMod m × ZMod m ≃ (O ⧸ ⟮(m : O)⟯) := by
  letI : NeZero m := ⟨hm⟩
  letI : Finite <| O ⧸ ⟮(m : O)⟯ :=
    finite_quotient_span <| by exact_mod_cast hm
  letI : Fintype <| O ⧸ ⟮(m : O)⟯ := Fintype.ofFinite _
  refine Equiv.ofBijective (rationalCoordMap m) ?_
  apply Fintype.bijective_iff_surjective_and_card _ |>.mpr
  constructor
  · exact rationalCoordMap_surjective m
  · have hq : Fintype.card (O ⧸ ⟮(m : O)⟯) = m ^ 2 := by
      simpa only [Nat.card_eq_fintype_card] using rational_modulus_card m hm
    simp [hq, Fintype.card_prod, sq]

end

theorem eisEmbedding_eval (a b : ℤ) :
    eisEmbedding (ActualEisensteinCoordinates.eval a b) =
      (a : ℂ) + (b : ℂ) * omega3 := by
  rw [ActualEisensteinCoordinates.eval, show ActualEisensteinCoordinates.omega =
      EisensteinEmbedding.pb.gen by
    rw [← ActualEisensteinCoordinates.pb_gen]
    rfl]
  exact EisensteinEmbedding.embedding_apply_ab omega3 omega3_sq a b

theorem rationalCoordEquiv_apply (m : ℕ) (hm : m ≠ 0)
    (a b : ZMod m) :
    rationalCoordEquiv m hm (a,b) =
      Ideal.Quotient.mk ⟮(m : O)⟯
        (ActualEisensteinCoordinates.eval (ZMod.cast a) <| ZMod.cast b) := rfl

end

section

section
variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)
include hgood

theorem cubic_roots_reduce_injective {x y : O}
    (hx : x ^ 3 = 1) (hy : y ^ 3 = 1)
    (hxy : Ideal.Quotient.mk P x = Ideal.Quotient.mk P y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := omega_primitive.eq_pow_of_pow_eq_one hx
  obtain ⟨j, hj, rfl⟩ := omega_primitive.eq_pow_of_pow_eq_one hy
  rw [show i = j by
    apply omega_reduced_primitive P hgood |>.pow_inj hi hj
    simpa only [map_pow] using hxy]

theorem cubicChar_omega :
    cubicChar P hgood (Ideal.Quotient.mk P omega) =
      omega ^ ((Nat.card (O ⧸ P) - 1) / 3) := by
  let χ := cubicChar P hgood
  have hx : (χ <| Ideal.Quotient.mk P omega) ^ 3 = 1 := by
    rw [← χ.pow_apply' <| by decide, cubicChar_pow_three P hgood]
    exact MulChar.one_apply <| (omega_reduced_primitive P hgood).isUnit <| by decide
  apply cubic_roots_reduce_injective P hgood hx <| by
    rw [← pow_mul, Nat.mul_comm, pow_mul, omega_primitive.pow_eq_one, one_pow]
  exact cubicChar_reduce P hgood <| Ideal.Quotient.mk P omega

end

theorem finiteSquarefreeRow_one
    {ι : Type*} (P : ι → Ideal O) [∀ i, P i |>.IsMaximal]
    (hgood : ∀ i, lambda ∉ P i) (S : Finset ι) :
    finiteSquarefreeRow P hgood S 1 = 1 := by
  classical
  unfold finiteSquarefreeRow
  apply Finset.prod_eq_one
  intro i hi
  simp

open EisensteinEmbedding ConcreteTraceCRT

theorem breveE_int_trace_div (q u v : ℤ) (_hq : q ≠ 0) :
    ShortDraftTrace.breveE
      (((u : ℂ) + (v : ℂ) * omega3) / eisLam / q) =
      Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) / q) := by
  have hL : ((u : ℂ) + (v : ℂ) * omega3) / eisLam +
      star (((u : ℂ) + (v : ℂ) * omega3) / eisLam) = (v : ℂ) := by
    simpa only [eisLam, Complex.star_def] using (ShortDraftTrace.trace_div_lam omega3 omega3_sq
      ShortDraftTrace.omega_conj u v)
  change Complex.exp (2 * Real.pi * Complex.I *
    (((u : ℂ) + (v : ℂ) * omega3) / eisLam / q +
      star (((u : ℂ) + (v : ℂ) * omega3) / eisLam / q))) = _
  rw [show star (((u : ℂ) + (v : ℂ) * omega3) / eisLam / q) =
      star (((u : ℂ) + (v : ℂ) * omega3) / eisLam) / q by simp,
    ← add_div, hL]
  congr 1
  ring

theorem breveE_quadratic_coordinate (a b x y : ℤ)
    (hq : a*a - a*b + b*b ≠ 0) :
    let c : ℂ := (a : ℂ) + (b : ℂ) * omega3
    let z : ℂ := (x : ℂ) + (y : ℂ) * omega3
    ShortDraftTrace.breveE (z ^ 2 / (c * eisLam)) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((-b*x*x + 2*a*x*y + (b-a)*y*y : ℤ) : ℂ) /
        ((a*a-a*b+b*b : ℤ) : ℂ)) := by
  let c := (a : ℂ) + (b : ℂ) * omega3
  let z := (x : ℂ) + (y : ℂ) * omega3
  let cb := ((a-b : ℤ) : ℂ) - (b : ℂ) * omega3
  let q := a*a-a*b+b*b
  let U := (x*x-y*y)*(a-b)+b*(2*x*y-y*y)
  let V := -b*x*x+2*a*x*y+(b-a)*y*y
  have hnorm : c * cb = (q : ℂ) := by
    dsimp [c, cb, q]
    push_cast
    linear_combination -(b : ℂ)^2 * omega3_sq
  have hnum : z ^ 2 * cb = (U : ℂ) + (V : ℂ) * omega3 := by
    dsimp [z, cb, U, V]
    push_cast
    linear_combination
      ((y : ℂ)^2 * ((a : ℂ)-(b : ℂ)-(b : ℂ)*omega3) -
        (b : ℂ) * (2*(x : ℂ)*(y : ℂ)-(y : ℂ)^2)) * omega3_sq
  have hqC : (q : ℂ) ≠ 0 := by
    dsimp [q]
    exact_mod_cast hq
  have hc : c ≠ 0 := by
    intro hc
    apply hqC
    rw [← hnorm, hc, zero_mul]
  have hdiv : z ^ 2 / (c * eisLam) =
      z ^ 2 * cb / eisLam / q := by
    rw [← hnorm]
    field_simp [hc, show cb ≠ 0 by
      intro hcb
      apply hqC
      rw [← hnorm, hcb, mul_zero], eisLam_ne_zero]
  change ShortDraftTrace.breveE (z ^ 2 / (c * eisLam)) = _
  rw [hdiv, hnum, breveE_int_trace_div q U V hq]

end

end OAI.ActualEisensteinCubic

namespace OAI
open scoped Topology
open Finset Complex
open scoped Classical

namespace ActualEisensteinCubic
open ConcreteTraceCRT ConcreteBreveE

noncomputable def quadraticGammaO (c : O) (hc : c ≠ 0) : ℂ := by
  letI : Finite <| O ⧸ ⟮c⟯ := finite_quotient_span hc
  letI : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
  let ψ := eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc
  exact (∑ x : O ⧸ ⟮c⟯, ψ (x ^ 2)) /
    (‖eisEmbedding c‖ : ℂ)

end ActualEisensteinCubic

namespace ActualEisensteinCubic
open ConcreteTraceCRT

theorem eisenstein_coord_norm_zero (a b : ℤ)
    (h : a*a-a*b+b*b = 0) : a = 0 ∧ b = 0 := by
  have ha : a^2 = 0 := by
    nlinarith [sq_nonneg (a-b), sq_nonneg b]
  have hb : b^2 = 0 := by
    nlinarith [sq_nonneg (a-b), sq_nonneg a]
  constructor <;> nlinarith

theorem quadraticTraceModChar_coordinate (a b x y : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let z : O := ActualEisensteinCoordinates.eval x y
    eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates c hc
      (Ideal.Quotient.mk ⟮c⟯ z ^ 2) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((-b*x*x + 2*a*x*y + (b-a)*y*y : ℤ) : ℂ) /
        ((a*a-a*b+b*b : ℤ) : ℂ)) := by
  have hq : a*a-a*b+b*b ≠ 0 := by
    intro h
    obtain ⟨ha,hb⟩ := eisenstein_coord_norm_zero a b h
    subst a
    subst b
    exact hc <| by simp [ActualEisensteinCoordinates.eval]
  change ShortDraftTrace.breveE
    (eisEmbedding (ActualEisensteinCoordinates.eval x y ^ 2) /
      (eisEmbedding (ActualEisensteinCoordinates.eval a b) * eisLam)) = _
  rw [map_pow, eisEmbedding_eval, eisEmbedding_eval]
  exact breveE_quadratic_coordinate a b x y hq

end ActualEisensteinCubic

namespace GaussianAbelPartition

section
variable {A B : Type*} [Fintype B] (q : A → B)

theorem tsum_by_finite_fibers (f : A → ℂ) (hf : Summable f) :
    (∑' a : A, f a) =
      ∑ b : B, ∑' a : (q ⁻¹' {b}), f a.1 := by
  simpa only [tsum_fintype] using hf.hasSum.tsum_fiberwise q |>.tsum_eq.symm

theorem tsum_periodic_weighted_partition (P : B → ℂ) (W : A → ℂ)
    (hf : Summable fun a => P (q a) * W a) :
    (∑' a : A, P (q a) * W a) =
      ∑ b : B, P b * ∑' a : (q ⁻¹' {b}), W a.1 := by
  rw [tsum_by_finite_fibers q _ hf]
  apply Finset.sum_congr rfl
  intro b hb
  exact Eq.trans (by
      grind)
    tsum_mul_left

end
open ConcreteTraceCRT ConcreteBreveE ActualEisensteinCubic

theorem actual_quadratic_gaussian_partition (c : O) (hc : c ≠ 0)
    (W : O → ℂ)
    (hsum : Summable fun z : O =>
      eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc
        (Ideal.Quotient.mk ⟮c⟯ z ^ 2) * W z) :
    letI : Finite <| O ⧸ ⟮c⟯ := finite_quotient_span hc
    letI : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
    (∑' z : O,
      eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc
        (Ideal.Quotient.mk ⟮c⟯ z ^ 2) * W z) =
      ∑ r : O ⧸ ⟮c⟯,
        eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc
          (r ^ 2) *
          ∑' z : ((Ideal.Quotient.mk ⟮c⟯) ⁻¹' {r}), W z.1 := by
  let := finite_quotient_span hc
  let : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
  exact tsum_periodic_weighted_partition
    (Ideal.Quotient.mk ⟮c⟯)
    (fun r => eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc
      <| r ^ 2) W hsum

end GaussianAbelPartition

namespace GaussianFiberEquiv
open ActualEisensteinCubic

variable (c : O)

section
variable (hc : c ≠ 0) (r : O ⧸ ⟮c⟯) (r0 : O)
  (hr : Ideal.Quotient.mk ⟮c⟯ r0 = r)

def fiberMap (w : O) : ((Ideal.Quotient.mk ⟮c⟯) ⁻¹' {r}) := by
  refine ⟨r0 + c*w, ?_⟩
  change Ideal.Quotient.mk ⟮c⟯ (r0 + c*w) = r
  rw [map_add, map_mul]
  have hc0 : Ideal.Quotient.mk ⟮c⟯ c = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr <| Ideal.subset_span <| Set.mem_singleton c
  rw [hc0, zero_mul, add_zero, hr]

include hc in
theorem fiberMap_injective :
    Function.Injective <| fiberMap c r r0 hr := by
  intro u v h
  have hval := congrArg Subtype.val h
  exact mul_left_cancel₀ hc <| add_left_cancel hval

end

theorem fiberMap_surjective (r : O ⧸ ⟮c⟯) (r0 : O)
    (hr : Ideal.Quotient.mk ⟮c⟯ r0 = r) :
    Function.Surjective <| fiberMap c r r0 hr := by
  rintro ⟨z, hz⟩
  have hz' : Ideal.Quotient.mk ⟮c⟯ z = r := by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hz
  obtain ⟨w, hw⟩ := (Ideal.mem_span_singleton).mp <| Ideal.Quotient.mk_eq_mk_iff_sub_mem z r0 |>.mp <| hz'.trans hr.symm
  refine ⟨w, ?_⟩
  apply Subtype.ext
  change r0 + c*w = z
  rw [← hw]
  ring

variable (hc : c ≠ 0) (r : O ⧸ ⟮c⟯) (r0 : O)
  (hr : Ideal.Quotient.mk ⟮c⟯ r0 = r)
include hc hr

noncomputable def fiberEquiv :
    O ≃ ((Ideal.Quotient.mk ⟮c⟯) ⁻¹' {r}) :=
  Equiv.ofBijective (fiberMap c r r0 hr)
    ⟨fiberMap_injective c hc r r0 hr, fiberMap_surjective c r r0 hr⟩

theorem fiber_tsum (W : O → ℂ) :
    (∑' z : ((Ideal.Quotient.mk ⟮c⟯) ⁻¹' {r}), W z.1) =
      ∑' w : O, W (r0 + c*w) := by
  have h := fiberEquiv c hc r r0 hr |>.tsum_eq (W ·.1)
  have happ (w : O) : (fiberEquiv c hc r r0 hr w).1 = r0 + c*w := rfl
  exact h.symm

end GaussianFiberEquiv

namespace RankTwoPoisson

private theorem gauss_int_summable {a : ℂ} (ha : 0 < a.re) :
    Summable fun n : ℤ => Complex.exp <| -((Real.pi : ℂ) * a) * (n : ℂ) ^ 2 := by
  exact summable_of_isBigO (Real.summable_abs_int_rpow <| show (1 : ℝ) < 2 by norm_num)
    <| isLittleO_exp_neg_mul_sq_cocompact (by
      simpa using mul_pos Real.pi_pos ha) (-2) |>.isBigO.comp_tendsto
      Int.tendsto_coe_cofinite

noncomputable def cg (a : ℂ) (n : ℤ) : ℂ :=
  Complex.exp <| -((Real.pi : ℂ) * a) * (n : ℂ) ^ 2

private theorem cg_summable {a : ℂ} (ha : 0 < a.re) : Summable <| cg a :=
  gauss_int_summable ha

theorem real_gauss_summable {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => Real.exp <| -Real.pi * t * (n : ℝ) ^ 2 := by
  have htc : 0 < (t : ℂ).re := by simpa using ht
  simpa [cg, Complex.norm_exp, ← Complex.ofReal_intCast, ← Complex.ofReal_pow, mul_assoc] using cg_summable htc |>.norm

noncomputable def eisQ (z : ℤ × ℤ) : ℝ :=
  (z.1 : ℝ) ^ 2 - (z.1 : ℝ) * (z.2 : ℝ) + (z.2 : ℝ) ^ 2

noncomputable def eisGauss (t : ℝ) (z : ℤ × ℤ) : ℂ :=
  Complex.exp ((-Real.pi * t * eisQ z : ℝ) : ℂ)

theorem eisQ_lower (z : ℤ × ℤ) :
    ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) / 2 ≤ eisQ z := by
  dsimp [eisQ]
  nlinarith [sq_nonneg ((z.1 : ℝ) - (z.2 : ℝ))]

theorem eis_gauss_summable {t : ℝ} (ht : 0 < t) :
    Summable <| eisGauss t := by
  have ht2 : 0 < t / 2 := by positivity
  have h1 := real_gauss_summable ht2
  have hmaj :=
    h1.mul_of_nonneg h1 (fun _ => Real.exp_pos _ |>.le) fun _ => Real.exp_pos _ |>.le
  refine hmaj.of_norm_bounded ?_
  intro z
  have hq := eisQ_lower z
  have hmul := mul_le_mul_of_nonneg_left hq (mul_pos Real.pi_pos ht).le
  have hexp : -Real.pi * t * eisQ z ≤
      -Real.pi * (t / 2) * (z.1 : ℝ) ^ 2 +
      -Real.pi * (t / 2) * (z.2 : ℝ) ^ 2 := by
    nlinarith [hmul]
  simpa [eisGauss, Complex.norm_exp, Real.exp_add] using
    (Real.exp_le_exp.mpr hexp)

end RankTwoPoisson

end OAI
