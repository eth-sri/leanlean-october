module

public import OAI.NumberTheory.DirichletL.GaussSum.QuadraticTrace

@[expose] public noncomputable section

namespace OAI

open Filter Real Finset Complex

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT ConcreteBreveE

noncomputable def quadraticGammaO (c : O) (hc : c ≠ 0) : ℂ := by
  letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let ψ := eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc
  exact (∑ x : O ⧸ Ideal.span {c}, ψ (x ^ 2)) /
    (‖eisEmbedding c‖ : ℂ)

end ActualEisensteinCubic

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

theorem quadraticTraceModChar_coordinate (a b x y)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let z : O := ActualEisensteinCoordinates.eval x y
    (eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates c hc)
      (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) =
      Complex.exp (2 * Real.pi * Complex.I *
        (-b*x*x + 2*a*x*y + (b-a)*y*y : ℤ) /
        (a*a-a*b+b*b : ℤ)) := by
  change ShortDraftTrace.breveE
    (eisEmbedding (ActualEisensteinCoordinates.eval x y ^ 2) /
      (eisEmbedding (ActualEisensteinCoordinates.eval a b) * eisLam)) = _
  rw [map_pow, eisEmbedding_eval, eisEmbedding_eval]
  have hq : a*a - a*b + b*b ≠ 0 := (by
        intro h
        obtain ⟨ha,hb⟩ := show a = 0 ∧ b = 0 by
            have ha : a^2 = 0 := by
              nlinarith
            have hb : b^2 = 0 := by
              nlinarith
            constructor <;> nlinarith
        subst a
        subst b
        exact hc (by simp [ActualEisensteinCoordinates.eval]))
  let c : ℂ := (a : ℂ) + (b : ℂ) * omega3
  let z : ℂ := (x : ℂ) + (y : ℂ) * omega3
  let cb : ℂ := a-b - (b : ℂ) * omega3
  let q : ℤ := a*a-a*b+b*b
  let U : ℤ := (x*x-y*y)*(a-b)+b*(2*x*y-y*y)
  let V : ℤ := -b*x*x+2*a*x*y+(b-a)*y*y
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
    positivity
  have hc : c ≠ 0 := by
    grind
  have hcb : cb ≠ 0 := by
    grind
  have hdiv : z ^ 2 / (c * eisLam) =
      z ^ 2 * cb / eisLam / q := by
    rw [← hnorm]
    field_simp [hc, hcb, eisLam_ne_zero]
  change ShortDraftTrace.breveE (z ^ 2 / (c * eisLam)) = _
  rw [hdiv, hnum, breveE_int_trace_div q U V (by omega)]

end ActualEisensteinCubic

namespace GaussianAbelPartition

section
variable {A B : Type*} [Fintype B] (q : A → B)

theorem tsum_by_finite_fibers (f : A → ℂ) (hf : Summable f) :
    ∑' a : A, f a =
      ∑ b : B, ∑' a : q ⁻¹' {b}, f a.1 := by
  simpa  using ((hf.hasSum.tsum_fiberwise q).tsum_eq).symm

theorem tsum_periodic_weighted_partition (P : B → ℂ) (W : A → ℂ)
    (hf : Summable (fun a => P (q a) * W a)) :
    ∑' a : A, P (q a) * W a =
      ∑ b : B, P b * ∑' a : q ⁻¹' {b}, W a.1 := by
  rw [tsum_by_finite_fibers q _ hf]
  apply Finset.sum_congr rfl
  intro b hb
  calc
    _ =
        _ := by
      grind
    _ = _ := tsum_mul_left

end

open ConcreteTraceCRT ConcreteBreveE ActualEisensteinCubic

theorem actual_quadratic_gaussian_partition (c : O) (hc : c ≠ 0)
    (W : O → ℂ)
    (hsum : Summable (fun z : O =>
      (eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc)
        (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) * W z)) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    ∑' z : O,
      (eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc)
        (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) * W z =
      ∑ r : O ⧸ Ideal.span {c},
        (eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc)
          (r ^ 2) *
          ∑' z : Ideal.Quotient.mk (Ideal.span {c}) ⁻¹' {r}, W z.1 := by
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  exact tsum_periodic_weighted_partition
    (Ideal.Quotient.mk (Ideal.span {c}))
    (fun r => (eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc)
      (r ^ 2)) W hsum

end GaussianAbelPartition

namespace GaussianFiberEquiv

open ActualEisensteinCubic

variable (c : O)

def fiberMap (r : O ⧸ Ideal.span {c})
    (r0 : O) (hr : Ideal.Quotient.mk (Ideal.span {c}) r0 = r)
    (w : O) : ((Ideal.Quotient.mk (Ideal.span {c})) ⁻¹' {r}) := by
  refine ⟨r0 + c*w, ?_⟩
  change Ideal.Quotient.mk (Ideal.span {c}) (r0 + c*w) = r
  rw [map_add, map_mul]
  have hc0 : Ideal.Quotient.mk (Ideal.span {c}) c = 0 :=
    by simp
  grind

noncomputable def fiberEquiv (hc : c ≠ 0)
    (r : O ⧸ Ideal.span {c}) (r0 : O)
    (hr : Ideal.Quotient.mk (Ideal.span {c}) r0 = r) :
    O ≃ ((Ideal.Quotient.mk (Ideal.span {c})) ⁻¹' {r}) :=
  Equiv.ofBijective (fiberMap c r r0 hr)
    ⟨by
        intro u v h
        have hval := congrArg Subtype.val h
        exact mul_left_cancel₀ hc (add_left_cancel hval), by
        rintro ⟨z, hz⟩
        have hdiff : z-r0 ∈ Ideal.span {c} :=
          (Ideal.Quotient.mk_eq_mk_iff_sub_mem z r0).mp ((show Ideal.Quotient.mk (Ideal.span {c}) z = r by grind).trans hr.symm)
        obtain ⟨w, hw⟩ := (Ideal.mem_span_singleton).mp hdiff
        refine ⟨w, ?_⟩
        apply Subtype.ext
        change r0 + c*w = z
        grind⟩

theorem fiber_tsum (hc : c ≠ 0)
    (r : O ⧸ Ideal.span {c}) (r0)
    (hr : Ideal.Quotient.mk (Ideal.span {c}) r0 = r)
    (W : O → ℂ) :
    ∑' z : Ideal.Quotient.mk (Ideal.span {c}) ⁻¹' {r}, W z.1 =
      ∑' w : O, W (r0 + c*w) := by
  have h := (fiberEquiv c hc r r0 hr).tsum_eq (fun z => W z.1)
  have happ (w : O) : ((fiberEquiv c hc r r0 hr) w).1 = r0 + c*w := rfl
  grind

end GaussianFiberEquiv

namespace RankTwoPoisson

noncomputable def cg (a) (n : ℤ)  :=
  Complex.exp (-(Real.pi * a) * n ^ 2)

theorem real_gauss_summable {t } (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * t * n ^ 2)) := by
  have h := (show Summable (cg (↑t)) from summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num))
        ((isLittleO_exp_neg_mul_sq_cocompact (by simpa using mul_pos Real.pi_pos (show 0 < (t : ℂ).re by simpa using ht)) (-2)).isBigO.comp_tendsto
          Int.tendsto_coe_cofinite)).norm
  simpa [cg, Complex.norm_exp, ← Complex.ofReal_intCast, ← Complex.ofReal_pow, mul_assoc] using h

noncomputable def eisQ (z : ℤ × ℤ)  :=
  z.1 ^ 2 - z.1 * z.2 + (z.2 : ℝ) ^ 2

noncomputable def eisGauss (t) (z)  :=
  Complex.exp (-Real.pi * t * eisQ z : ℝ)

theorem eisQ_lower (z) :
    (z.1 ^ 2 + z.2 ^ 2) / 2 ≤ eisQ z := by
  dsimp [eisQ]
  nlinarith [sq_nonneg ((z.1 : ℝ) - z.2)]

theorem eis_gauss_summable {t } (ht : 0 < t) :
    Summable (eisGauss t) := by
  have h1 := real_gauss_summable (show 0 < t / 2 by positivity)
  refine (h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).of_norm_bounded ?_
  intro z
  have hmul := mul_le_mul_of_nonneg_left (eisQ_lower z) (show 0 ≤ Real.pi * t by positivity)
  have hexp : -Real.pi * t * eisQ z ≤
      -Real.pi * (t / 2) * (z.1 : ℝ) ^ 2 +
      -Real.pi * (t / 2) * (z.2 : ℝ) ^ 2 := by
    grind
  simpa [eisGauss, Complex.norm_exp, Real.exp_add] using
    Real.exp_le_exp.mpr hexp
