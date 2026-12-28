module

public import OAI.NumberTheory.DirichletL.GaussSum.GaussianDualLimit

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Real Complex

open scoped Topology

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

variable (r : ℝ)

theorem breveE_real_trace_div (u v : ℤ) :
    ShortDraftTrace.breveE
      ((u + v * omega3) / eisLam / r) =
      Complex.exp (2 * Real.pi * Complex.I * v / r) := by
  have htrace := ShortDraftTrace.trace_div_lam omega3 omega3_sq
    ShortDraftTrace.omega_conj u v
  have hL : ((u : ℂ) + (v : ℂ) * omega3) / eisLam +
      star (((u : ℂ) + (v : ℂ) * omega3) / eisLam) = (v : ℂ) := by
    simpa only [eisLam, Complex.star_def] using htrace
  change Complex.exp (2 * Real.pi * Complex.I *
    ((u + v * omega3) / eisLam / r +
      star ((u + v * omega3) / eisLam / r))) = _
  rw [show star ((u + v * omega3) / eisLam / r) =
      star ((u + v * omega3) / eisLam) / r by simp]
  grind

theorem breveE_real_trace_of_O (z : O) :
    ShortDraftTrace.breveE (eisEmbedding z / eisLam / r) =
      Complex.exp (2 * Real.pi * Complex.I *
        (ActualEisensteinCoordinates.coords z).2 / r) := by
  rw [← ActualEisensteinCoordinates.eval_coords z, eisEmbedding_eval]
  simp only [ShortDraftLatticeCount.coords_eval]
  exact breveE_real_trace_div r _ _

end ActualEisensteinCubic

namespace SqrtBranch

variable {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r)
include ha hr

theorem cpow_half_product :
    a ^ (1 / 2 : ℂ) * (r / a) ^ (1 / 2 : ℂ) =
      r ^ (1 / 2 : ℂ) := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hdiv : (r : ℂ) / a ≠ 0 := div_ne_zero hr0 ha0
  rw [Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hdiv,
    Complex.cpow_def_of_ne_zero hr0, show Complex.log (r / a) = Real.log r - Complex.log a by
        rw [div_eq_mul_inv, Complex.log_ofReal_mul hr (inv_ne_zero ha0),
          Complex.log_inv a (by
              intro h
              have := (Complex.arg_eq_pi_iff.mp h).1
              linarith)]
        ring, ← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_log hr.le]
  ring

theorem prefactor_product :
    1 / a ^ (1 / 2 : ℂ) * (1 / (r / a) ^ (1 / 2 : ℂ)) =
      1 / r ^ (1 / 2 : ℂ) := by
  grind [cpow_half_product]

end SqrtBranch

namespace EisensteinAbelFiber

theorem shifted_gaussian_mass (x y) :
    Tendsto (fun t => t *
      ∑' z : ℤ × ℤ, RankTwoEisShift.shifted t x y z)
      (𝓝[>] 0) (𝓝 (2 / Real.sqrt 3 : ℝ)) := by
  have hpoint (t : ℝ) (ht : 0 < t) :
      (t : ℂ) * ∑' z : ℤ × ℤ, RankTwoEisShift.shifted t x y z =
        ((2 / Real.sqrt 3 : ℝ) : ℂ) *
          ∑' z : ℤ × ℤ, RankTwoLimit.dualTerm (4 / (3 * t)) x y z := by
    rw [RankTwoEisShift.shifted_eisenstein_gaussian_poisson ht x y]
    have hpre := EisensteinGaussianPrefactor.complex_eta_times_prefactor
      t 1 ht (by norm_num)
    change (t : ℂ) *
        (1 / (t : ℂ) ^ (1 / 2 : ℂ) *
          (1 / ((3 * t / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          ∑' z : ℤ × ℤ,
            RankTwoLimit.dualTerm (4 / (3 * t)) x y z) = _
    grind
  simpa using ((RankTwoLimit.dual_sum_tendsto_one_small_t x y).const_mul
        ((2 / Real.sqrt 3 : ℝ) : ℂ)).congr' (show (fun t : ℝ => (t : ℂ) * ∑' z : ℤ × ℤ, RankTwoEisShift.shifted t x y z) =ᶠ[𝓝[>] 0] fun t : ℝ => ((2 / Real.sqrt 3 : ℝ) : ℂ) * ∑' z : ℤ × ℤ, RankTwoLimit.dualTerm (4 / (3 * t)) x y z by
      filter_upwards [self_mem_nhdsWithin] with t ht
      grind).symm

theorem scaled_shifted_gaussian_mass (q) (hq : 0 < q)
    (x y) :
    Tendsto (fun η => η *
      ∑' z : ℤ × ℤ, RankTwoEisShift.shifted (η*q) x y z)
      (𝓝[>] 0)
      (𝓝 (2 / (Real.sqrt 3 * q) : ℝ)) := by
  have hlim := (shifted_gaussian_mass x y).comp (by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hid : Tendsto (fun η : ℝ => η)
            (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
          tendsto_id.mono_right nhdsWithin_le_nhds
        simpa using hid.mul_const q
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact mul_pos hη hq)
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  convert hlim.const_mul (1 / (q : ℂ)) using 1
  · funext η
    dsimp
    push_cast
    grind
  · push_cast
    ring

end EisensteinAbelFiber

namespace ActualEisensteinCubic

section

open EisensteinEmbedding ConcreteTraceCRT

def latticeCoordEquiv : O ≃ ℤ × ℤ where
  toFun := ActualEisensteinCoordinates.coords
  invFun z := ActualEisensteinCoordinates.eval z.1 z.2
  left_inv := ActualEisensteinCoordinates.eval_coords
  right_inv z := ShortDraftLatticeCount.coords_eval z.1 z.2

theorem eis_gaussian_summable {η : ℝ} (hη : 0 < η) :
    Summable (fun z : O => Complex.exp (- Real.pi * η *
      ‖eisEmbedding z‖ ^ 2)) := by
  have hbase := RankTwoPoisson.eis_gauss_summable hη
  convert (latticeCoordEquiv.summable_iff).2 hbase using 1
  funext z
  let p := ActualEisensteinCoordinates.coords z
  rw [(ActualEisensteinCoordinates.eval_coords z).symm, show (‖eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2)‖ : ℂ)^2 = p.1*p.1-p.1*p.2+p.2*p.2 by exact_mod_cast eisEmbedding_eval_norm_sq p.1 p.2]
  change _ = RankTwoPoisson.eisGauss η
    (ActualEisensteinCoordinates.coords
      (ActualEisensteinCoordinates.eval p.1 p.2))
  rw [ShortDraftLatticeCount.coords_eval]
  dsimp [RankTwoPoisson.eisGauss, RankTwoPoisson.eisQ]
  congr 1
  push_cast
  ring

end

end ActualEisensteinCubic

namespace GaussianPhasePointwise

theorem exp_imag_diff_le (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) -
      Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  rw [show Complex.exp (Complex.I * u) - Complex.exp (Complex.I * v) = (Complex.exp (Complex.I * (u - v)) - 1) * Complex.exp (Complex.I * v) by
      rw [sub_mul, one_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring_nf, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  simpa  using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := u - v)

theorem exp_imag_denominator_error (θ A η : ℝ) (hA : 0 ≤ A) :
    ‖Complex.exp (Complex.I * (θ / (1 + A * η ^ 2) : ℝ)) -
      Complex.exp (Complex.I * θ)‖ ≤
      |θ| * (A * η ^ 2) := by
  let r : ℝ := 1 + A * η ^ 2
  have hAη : 0 ≤ A * η ^ 2 := by positivity
  have hr : 1 ≤ r := by linarith
  have hrpos := lt_of_lt_of_le zero_lt_one hr
  have hbound := exp_imag_diff_le (θ / r) θ
  calc
    _ ≤
        _ := hbound
    _ = _ := by
        rw [show θ / r - θ = -θ * ((r - 1) / r) by
            field_simp
            ring, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hrpos.le)]
    _ ≤ _ := by
      have hfrac' := show (r - 1) / r ≤ r - 1 by
          apply (div_le_iff₀ hrpos).mpr
          nlinarith
      nlinarith [mul_nonneg (abs_nonneg θ) (sub_nonneg.mpr hfrac')]

end GaussianPhasePointwise

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

theorem actual_O_fiber_gaussian_mass (c r : O) (hc : c ≠ 0) :
    let a := (ActualEisensteinCoordinates.coords c).1
    let b := (ActualEisensteinCoordinates.coords c).2
    Tendsto (fun η : ℝ => η *
      ∑' w : O, Complex.exp (- Real.pi * η *
        ‖eisEmbedding (r+c*w)‖ ^ 2))
      (𝓝[>] 0)
      (𝓝 (2 / (Real.sqrt 3 *
        (a*a-a*b+b*b : ℤ)) : ℝ)) := by
  dsimp only
  let a := (ActualEisensteinCoordinates.coords c).1
  let b := (ActualEisensteinCoordinates.coords c).2
  let x := (ActualEisensteinCoordinates.coords r).1
  let y := (ActualEisensteinCoordinates.coords r).2
  have hceq : c = ActualEisensteinCoordinates.eval a b :=
    (ActualEisensteinCoordinates.eval_coords c).symm
  have hreq : r = ActualEisensteinCoordinates.eval x y :=
    (ActualEisensteinCoordinates.eval_coords r).symm
  have hmass := show Tendsto (fun η : ℝ => (η : ℂ) * ∑' z : ℤ × ℤ, Complex.exp (-(Real.pi : ℂ) * (η : ℂ) * (‖eisEmbedding (ActualEisensteinCoordinates.eval x y + ActualEisensteinCoordinates.eval a b * ActualEisensteinCoordinates.eval z.1 z.2)‖ ^ 2 : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 ((2 / (Real.sqrt 3 * ((a*a-a*b+b*b : ℤ) : ℝ)) : ℝ) : ℂ)) by
      have hc : ActualEisensteinCoordinates.eval a b ≠ 0 := (by grind)
      let u := EisensteinFiberShift.shiftX a b x y
      let v := EisensteinFiberShift.shiftY a b x y
      have h := EisensteinAbelFiber.scaled_shifted_gaussian_mass
        _ (show 0 < ((a*a-a*b+b*b : ℤ) : ℝ) by exact_mod_cast coordinate_norm_pos_of_nonzero a b hc) u v
      convert h using 1
      funext η
      congr 1
      apply tsum_congr
      intro z
      have hqZ : a*a-a*b+b*b ≠ 0 :=
        ne_of_gt (coordinate_norm_pos_of_nonzero a b hc)
      have hshift := EisensteinFiberShift.exact_shift
        a b x y z.1 z.2 (by
            dsimp [EisensteinFiberShift.q, EisensteinFiberShift.Q]
            exact_mod_cast hqZ)
      rw [show (‖eisEmbedding (ActualEisensteinCoordinates.eval x y + ActualEisensteinCoordinates.eval a b * ActualEisensteinCoordinates.eval z.1 z.2)‖ : ℂ)^2 = (a*a-a*b+b*b)*(z.1*z.1-z.1*z.2+z.2*z.2) + ((2*a-b)*x+(2*b-a)*y)*z.1 + (-(a+b)*x+(2*a-b)*y)*z.2 + (x*x-x*y+y*y) by exact_mod_cast (by
          rw [fiber_coordinates, eisEmbedding_eval_norm_sq]
          grind)]
      dsimp [RankTwoEisShift.shifted, RankTwoEisShift.Q]
      congr 1
      dsimp [EisensteinFiberShift.Q, EisensteinFiberShift.q] at hshift
      have hshiftC := congrArg (fun v : ℝ => (v : ℂ)) hshift
      push_cast at hshiftC ⊢
      linear_combination -Real.pi * η * hshiftC
  convert hmass using 1
  funext η
  congr 1
  let W : O → ℂ := fun w => Complex.exp (-Real.pi * η *
    ‖eisEmbedding (r+c*w)‖ ^ 2)
  have hsum := (latticeCoordEquiv.symm.tsum_eq W).symm
  have happly (z : ℤ × ℤ) : latticeCoordEquiv.symm z =
      ActualEisensteinCoordinates.eval z.1 z.2 := rfl
  grind

theorem original_abel_gauss_limit (c : O) (hc : c ≠ 0) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    let a := (ActualEisensteinCoordinates.coords c).1
    let b := (ActualEisensteinCoordinates.coords c).2
    let K : ℂ := (2 / (Real.sqrt 3 *
      (a*a-a*b+b*b : ℤ)) : ℝ)
    Tendsto (fun η : ℝ => η *
      ∑' z : O,
        (eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates c hc)
          (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) *
        Complex.exp (- Real.pi * η *
          ‖eisEmbedding z‖ ^ 2))
      (𝓝[>] 0)
      (𝓝 (K * ∑ r : O ⧸ Ideal.span {c},
        (eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates c hc) (r ^ 2))) := by
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let a := (ActualEisensteinCoordinates.coords c).1
  let b := (ActualEisensteinCoordinates.coords c).2
  let K : ℂ := (2 / (Real.sqrt 3 *
    (a*a-a*b+b*b : ℤ)) : ℝ)
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc
  let W (η : ℝ) (z : O) := Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
    (‖eisEmbedding z‖ ^ 2 : ℂ))
  have hfiber (r : O ⧸ Ideal.span {c}) :
      Tendsto (fun η : ℝ => (η : ℂ) *
        ∑' w : O, W η (GaussianShiftedPartition.representative c r + c*w))
        (𝓝[>] (0 : ℝ)) (𝓝 K) := by
    simpa only [K, a, b, W] using
      actual_O_fiber_gaussian_mass c
        (GaussianShiftedPartition.representative c r) hc
  have hsum : Tendsto (fun η : ℝ =>
      ∑ r : O ⧸ Ideal.span {c}, ψ (r ^ 2) *
        ((η : ℂ) * ∑' w : O, W η
          (GaussianShiftedPartition.representative c r + c*w)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ r : O ⧸ Ideal.span {c}, ψ (r ^ 2) * K)) := by
    apply tendsto_finsetSum Finset.univ
    intro r hr
    exact (hfiber r).const_mul (ψ (r ^ 2))
  have hpoint (η : ℝ) (hη : 0 < η) :
      (η : ℂ) * ∑' z : O, ψ
        (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) * W η z =
      ∑ r : O ⧸ Ideal.span {c}, ψ (r ^ 2) *
        ((η : ℂ) * ∑' w : O, W η
          (GaussianShiftedPartition.representative c r + c*w)) := by
    have hpart := GaussianShiftedPartition.actual_quadratic_shifted_partition
      c hc (W η) (show Summable (fun z : O => (eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates c hc) (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) * Complex.exp (-(Real.pi : ℂ) * (η : ℂ) * (‖eisEmbedding z‖ ^ 2 : ℂ))) by
          let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
          apply ((eis_gaussian_summable hη).norm).of_norm_bounded
          simp)
    change ∑' z : O, ψ (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) * W η z =
      ∑ r : O ⧸ Ideal.span {c}, ψ (r ^ 2) *
        ∑' w : O, W η (GaussianShiftedPartition.representative c r + c*w) at hpart
    rw [hpart, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  have heq : (fun η : ℝ => (η : ℂ) *
      ∑' z : O, ψ (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) * W η z) =ᶠ[
        𝓝[>] (0 : ℝ)]
      fun η : ℝ => ∑ r : O ⧸ Ideal.span {c}, ψ (r ^ 2) *
        ((η : ℂ) * ∑' w : O, W η
          (GaussianShiftedPartition.representative c r + c*w)) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    grind
  simpa only [K, ψ, W, Finset.mul_sum, mul_comm] using hsum.congr' heq.symm
