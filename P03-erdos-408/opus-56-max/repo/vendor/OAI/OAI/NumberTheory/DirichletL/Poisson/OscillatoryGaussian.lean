module

public import OAI.NumberTheory.DirichletL.Poisson.GaussianMoments

@[expose] public noncomputable section

namespace OAI

open AddChar Filter Real Complex ActualEisensteinCubic

open scoped Topology

namespace OscSpecial

theorem oscillatory_gaussian_poisson {η a b }
    (hη : 0 < η) (hq : 0 < q a b) :
    ∑' z : ℤ × ℤ, RankTwoComplex.binaryGaussian (A η a b) (B η a b) (D η a b) z =
      1 / R η a b ^ (1 / 2 : ℂ) *
        ∑' z : ℤ × ℤ,
          RankTwoComplex.dualGaussian (A η a b) (B η a b) (D η a b) z := by
  have hq0 := hq.ne'
  exact binary_gaussian_poisson_real_det (by
      rwa [(coefficient_re η a b hq0).1]) (by
      unfold R
      positivity)
    (oscillatory_determinant η a b hq0)
    (by
        obtain ⟨hA, hB, hD⟩ := coefficient_re η a b hq0
        nlinarith)

noncomputable def r (η a b)  := 1 + 3 * q a b * η ^ 2 / 16

variable {η a b : ℝ} (hη : 0 < η) (hq : 0 < q a b)
include hη hq

theorem r_pos :
    0 < r η a b := by
  unfold r
  positivity

theorem dualGaussian_explicit
    (z) :
    RankTwoComplex.dualGaussian (A η a b) (B η a b) (D η a b) z =
      Complex.exp (- Real.pi *
        (η * q a b / (4 * r η a b) *
          (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2) +
         Complex.I / (2 * r η a b) *
          ((a-b : ℝ) * z.1 ^ 2 +
            2 * a * z.1 * z.2 +
            b * z.2 ^ 2))) := by
  have hq0 := hq.ne'
  rw [dualGaussian_inverseForm (by
      intro h
      have hAr : (A η a b).re = η := (coefficient_re η a b hq0).1
      simp [h] at hAr
      linarith) (show 0 < R η a b by
      unfold R
      positivity).ne'
    (oscillatory_determinant η a b hq0) z,
    show inverseForm (A η a b) (B η a b) (D η a b) (R η a b) z = (η : ℂ) * (q a b : ℂ) / (4 * (r η a b : ℂ)) * ((z.1 : ℂ) ^ 2 + (z.1 : ℂ) * (z.2 : ℂ) + (z.2 : ℂ) ^ 2) + Complex.I / (2 * (r η a b : ℂ)) * (((a-b : ℝ) : ℂ) * (z.1 : ℂ) ^ 2 + 2 * (a : ℂ) * (z.1 : ℂ) * (z.2 : ℂ) + (b : ℂ) * (z.2 : ℂ) ^ 2) by
        have hq0 : q a b ≠ 0 := hq.ne'
        have hqc : (q a b : ℂ) ≠ 0 := by exact_mod_cast hq0
        have hr0 : r η a b ≠ 0 := (r_pos hη hq).ne'
        have hrc : (r η a b : ℂ) ≠ 0 := by exact_mod_cast hr0
        have hR : 0 < R η a b := by unfold R; positivity
        have hRc : (R η a b : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
        have hRexpr : (R η a b : ℂ) = 4 * r η a b / q a b := by
          simp [R, r]
          grind
        dsimp [inverseForm, A, B, D]
        rw [hRexpr]
        field_simp [hqc, hrc]
        push_cast
        ring]

end OscSpecial

namespace ActualEisensteinCubic

section

open EisensteinEmbedding ConcreteTraceCRT

private theorem coords_neg_second (z : O) :
    (ActualEisensteinCoordinates.coords (-z)).2 =
      -(ActualEisensteinCoordinates.coords z).2 := by
  let a := (ActualEisensteinCoordinates.coords z).1
  let b := (ActualEisensteinCoordinates.coords z).2
  rw [(ActualEisensteinCoordinates.eval_coords z).symm, show -ActualEisensteinCoordinates.eval a b = ActualEisensteinCoordinates.eval (-a) (-b) by
      simp only [ActualEisensteinCoordinates.eval]
      push_cast
      ring, ShortDraftLatticeCount.coords_eval,
    ShortDraftLatticeCount.coords_eval]

theorem breveE_dual_quadratic_real_scale
    (r : ℝ) (a b k l) :
    ShortDraftTrace.breveE
      (eisEmbedding (-(ActualEisensteinCoordinates.eval a b *
        ActualEisensteinCoordinates.eval (k+l) k ^2)) /
        eisLam / (4*r : ℝ)) =
      Complex.exp (-(2 * Real.pi * Complex.I *
        ((a-b)*k^2+2*a*k*l+b*l^2 : ℤ)) /
        (4*r : ℝ)) := by
  rw [breveE_real_trace_of_O, show (ActualEisensteinCoordinates.coords (-(ActualEisensteinCoordinates.eval a b * ActualEisensteinCoordinates.eval (k+l) k ^2))).2 = -((a-b)*k^2+2*a*k*l+b*l^2) by
      have hp := show (ActualEisensteinCoordinates.coords (ActualEisensteinCoordinates.eval a b * ActualEisensteinCoordinates.eval (k+l) k ^2)).2 = (a-b)*k^2+2*a*k*l+b*l^2 by
          rw [pow_two, ActualEisensteinCoordinates.eval_mul (k+l) k (k+l) k, ActualEisensteinCoordinates.eval_mul, ShortDraftLatticeCount.coords_eval]
          ring
      rw [coords_neg_second]
      omega]
  grind

end

section

open EisensteinEmbedding ConcreteTraceCRT

theorem original_abel_gamma_limit (c : O) (hc : c ≠ 0) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    Tendsto (fun η : ℝ => η *
      ∑' z : O,
        (eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates c hc)
          (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) *
        Complex.exp (- Real.pi * η *
          ‖eisEmbedding z‖ ^ 2))
      (𝓝[>] 0)
      (𝓝 ((2 / (Real.sqrt 3 * ‖eisEmbedding c‖) : ℝ) *
        quadraticGammaO c hc)) := by
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let a := (ActualEisensteinCoordinates.coords c).1
  let b := (ActualEisensteinCoordinates.coords c).2
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc
  let S : ℂ := ∑ r : O ⧸ Ideal.span {c}, ψ (r ^ 2)
  have hceq : c = ActualEisensteinCoordinates.eval a b :=
    (ActualEisensteinCoordinates.eval_coords c).symm
  convert original_abel_gauss_limit c hc using 1
  rw [show quadraticGammaO c hc = S / ‖eisEmbedding c‖ from rfl, show (a*a-a*b+b*b : ℤ) = ‖eisEmbedding c‖ ^ 2 by
      calc
        _ =
            _ :=
          (eisEmbedding_eval_norm_sq a b).symm
        _ = _ := by grind]
  push_cast
  grind

end

open EisensteinEmbedding ConcreteTraceCRT

theorem actual_oscillatory_binary_coordinate
    (a b m n) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let z : O := ActualEisensteinCoordinates.eval m n
    (eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc)
        (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding z‖ ^ 2 : ℂ)) =
      RankTwoComplex.binaryGaussian
        (OscSpecial.A η (a : ℝ) (b : ℝ))
        (OscSpecial.B η (a : ℝ) (b : ℝ))
        (OscSpecial.D η (a : ℝ) (b : ℝ)) (m,n) := by
  dsimp only
  rw [actual_oscillatory_gaussian_coordinate a b m n hc η]
  unfold RankTwoComplex.binaryGaussian OscSpecial.A OscSpecial.B
    OscSpecial.D OscSpecial.q
  congr 1
  push_cast
  ring

theorem actual_oscillatory_sum_eq_binary
    (a b) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) :
    let c : O := ActualEisensteinCoordinates.eval a b
    ∑' z : O,
      (eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc)
        (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding z‖ ^ 2 : ℂ)) =
      ∑' p : ℤ × ℤ,
        RankTwoComplex.binaryGaussian
          (OscSpecial.A η (a : ℝ) (b : ℝ))
          (OscSpecial.B η (a : ℝ) (b : ℝ))
          (OscSpecial.D η (a : ℝ) (b : ℝ)) p := by
  let W : O → ℂ := fun z =>
    (eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates
        (ActualEisensteinCoordinates.eval a b) hc)
      (Ideal.Quotient.mk (Ideal.span {ActualEisensteinCoordinates.eval a b}) z ^ 2) *
    Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
      (‖eisEmbedding z‖ ^ 2 : ℂ))
  simpa only [W, latticeCoordEquiv] using
    by
      calc
        _ = _ := (latticeCoordEquiv.symm.tsum_eq W).symm
        _ = _ := by
          apply tsum_congr
          intro p
          rw [show latticeCoordEquiv.symm p = ActualEisensteinCoordinates.eval p.1 p.2 from rfl]
          exact actual_oscillatory_binary_coordinate a b p.1 p.2 hc η

def dualFrequencyEquiv : (ℤ × ℤ) ≃ O where
  toFun p := ActualEisensteinCoordinates.eval (p.1 + p.2) p.1
  invFun y := ((ActualEisensteinCoordinates.coords y).2,
    (ActualEisensteinCoordinates.coords y).1 -
      (ActualEisensteinCoordinates.coords y).2)
  left_inv p := by
    rcases p with ⟨k,l⟩
    simp only [  ShortDraftLatticeCount.coords_eval]
    simp
  right_inv y := by
    change ActualEisensteinCoordinates.eval
      ((ActualEisensteinCoordinates.coords y).2 +
        ((ActualEisensteinCoordinates.coords y).1 -
          (ActualEisensteinCoordinates.coords y).2))
      (ActualEisensteinCoordinates.coords y).2 = y
    convert ActualEisensteinCoordinates.eval_coords y using 1 ; ring_nf

theorem dualFrequencyEquiv_norm_sq (k l) :
    ‖eisEmbedding (dualFrequencyEquiv (k,l))‖ ^ 2 =
      (k^2+k*l+l^2 : ℤ) := by
  change ‖eisEmbedding (ActualEisensteinCoordinates.eval (k+l) k)‖ ^ 2 = _
  rw [eisEmbedding_eval_norm_sq]
  ring_nf

theorem dualFrequencyEquiv_trace_phase (r : ℝ) (a b k l) :
    ShortDraftTrace.breveE
      (eisEmbedding (-(ActualEisensteinCoordinates.eval a b *
        dualFrequencyEquiv (k,l) ^2)) /
        eisLam / (4*r : ℝ)) =
      Complex.exp (-(2 * Real.pi * Complex.I *
        ((a-b)*k^2+2*a*k*l+b*l^2 : ℤ)) /
        (4*r : ℝ)) := breveE_dual_quadratic_real_scale r a b k l

end ActualEisensteinCubic

namespace GaussianMoment

section
variable (t : ℝ) (z : ℤ × ℤ)

noncomputable def realGauss  :=
  Real.exp (-Real.pi * t * RankTwoPoisson.eisQ z)

theorem realGauss_nonneg :
    0 ≤ realGauss t z := (Real.exp_pos _).le

end

theorem realGauss_summable {t } (ht : 0 < t) :
    Summable (realGauss t) := by
  convert (RankTwoPoisson.eis_gauss_summable ht).norm using 1
  funext z
  dsimp [realGauss, RankTwoPoisson.eisGauss]
  rw [Complex.norm_exp]
  simp

theorem real_gaussian_mass :
    Tendsto (fun t => t * ∑' z : ℤ × ℤ, realGauss t z)
      (𝓝[>] 0) (𝓝 (2 / Real.sqrt 3)) := by
  have hRe := (Complex.continuous_re.tendsto
    (2 / Real.sqrt 3 : ℝ)).comp (EisensteinAbelFiber.shifted_gaussian_mass 0 0)
  have hsum (t : ℝ) :
      ∑' z : ℤ × ℤ, RankTwoEisShift.shifted t 0 0 z =
        (∑' z : ℤ × ℤ, realGauss t z : ℝ) := by
    calc
      _ =
          _ := by
            apply tsum_congr
            intro z
            exact (show (realGauss t z : ℂ) = RankTwoEisShift.shifted t 0 0 z by
                dsimp [realGauss, RankTwoPoisson.eisQ,
                  RankTwoEisShift.shifted, RankTwoEisShift.Q]
                simp).symm
      _ = _ :=
        (Complex.ofReal_tsum (realGauss t)).symm
  have hfun (t : ℝ) :
      t * ∑' z : ℤ × ℤ, realGauss t z =
        (t * ∑' z : ℤ × ℤ, RankTwoEisShift.shifted t 0 0 z).re := by
    rw [hsum]
    norm_cast
  rw [← show (fun t => t * ∑' z : ℤ × ℤ, realGauss t z) = Complex.re ∘ fun t => t * ∑' z : ℤ × ℤ, RankTwoEisShift.shifted t 0 0 z by grind] at hRe
  simpa  using hRe

end GaussianMoment

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

variable (a b : ℤ)

theorem dual_gaussian_is_actual_trace_phase (k l)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η) (hη : 0 < η) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let y : O := dualFrequencyEquiv (k,l)
    let q : ℝ := OscSpecial.q a b
    let r : ℝ := OscSpecial.r η a b
    RankTwoComplex.dualGaussian
        (OscSpecial.A η a b)
        (OscSpecial.B η a b)
        (OscSpecial.D η a b) (k,l) =
      Complex.exp (- Real.pi *
        (η * q / (4 * r)) *
        ‖eisEmbedding y‖ ^ 2) *
      ShortDraftTrace.breveE
        (eisEmbedding (-(c * y^2)) / eisLam / (4*r : ℝ)) := by
  have hqZ := coordinate_norm_pos_of_nonzero a b hc
  dsimp only
  rw [OscSpecial.dualGaussian_explicit hη (by
      change 0 < (a : ℝ)^2 - a*b+b^2
      exact_mod_cast by linarith) _, dualFrequencyEquiv_trace_phase _ a b k l, show (‖eisEmbedding (dualFrequencyEquiv (k,l))‖ : ℂ)^2 = k^2+k*l+l^2 by exact_mod_cast dualFrequencyEquiv_norm_sq k l, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem actual_oscillatory_poisson (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η) (hη : 0 < η) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let q : ℝ := OscSpecial.q a b
    let r : ℝ := OscSpecial.r η a b
    ∑' z : O,
      (eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc)
        (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) *
      Complex.exp (- Real.pi * η *
        ‖eisEmbedding z‖ ^ 2) =
      1 / OscSpecial.R η a b ^ (1 / 2 : ℂ) *
        ∑' y : O,
          Complex.exp (- Real.pi *
            (η * q / (4 * r)) *
            ‖eisEmbedding y‖ ^ 2) *
          ShortDraftTrace.breveE
            (eisEmbedding (-(c * y^2)) / eisLam / (4*r : ℝ)) := by
  have hqZ := coordinate_norm_pos_of_nonzero a b hc
  dsimp only
  rw [actual_oscillatory_sum_eq_binary a b hc η,
    OscSpecial.oscillatory_gaussian_poisson hη (by
        change 0 < (a : ℝ)^2 - a*b+b^2
        exact_mod_cast by linarith)]
  congr 1
  let W : O → ℂ := fun y =>
    Complex.exp (-Real.pi *
      (η * OscSpecial.q a b /
        (4 * OscSpecial.r η a b)) *
      ‖eisEmbedding y‖ ^ 2) *
    ShortDraftTrace.breveE
      (eisEmbedding (-(ActualEisensteinCoordinates.eval a b * y^2)) /
        eisLam /
        (4 * OscSpecial.r η a b : ℝ))
  calc
    _ =
        _ := by
      grind [dual_gaussian_is_actual_trace_phase]
    _ = _ := dualFrequencyEquiv.tsum_eq W

end ActualEisensteinCubic

namespace OscSpecial

theorem prefactor_tendsto {a b } (hq : 0 < q a b) :
    Tendsto (fun η => 1 / (R η a b : ℂ) ^ (1 / 2 : ℂ))
      (𝓝[>] 0)
      (𝓝 (Real.sqrt (q a b) / 2 : ℝ)) := by
  have hr : Tendsto (fun η => r η a b) (𝓝[>] 0) (𝓝 1) := by
    simpa [r] using ((show Continuous (fun η : ℝ => r η a b) by
        unfold r
        fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (show Tendsto (fun η => Real.sqrt (q a b) / (2 * Real.sqrt (r η a b))) (𝓝[>] 0) (𝓝 (Real.sqrt (q a b) / 2)) by
      convert tendsto_const_nhds.div (tendsto_const_nhds.mul (by
          simpa only [Function.comp_def, Real.sqrt_one] using
            Real.continuous_sqrt.continuousAt.tendsto.comp hr))
        (by norm_num : (2 : ℝ) * 1 ≠ 0) using 1
      simp)).congr' (show (fun η : ℝ => 1 / (R η a b : ℂ) ^ (1 / 2 : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)] fun η : ℝ => ((Real.sqrt (q a b) / (2 * Real.sqrt (r η a b)) : ℝ) : ℂ) by
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hR : 0 ≤ R η a b := by unfold R; positivity
      rw [show (R η a b : ℂ) ^ (1 / 2 : ℂ) = (R η a b ^ (1 / 2 : ℝ) : ℝ) by simpa using (Complex.ofReal_cpow hR (1 / 2)).symm]
      rw [← Real.sqrt_eq_rpow, show Real.sqrt (R η a b) = 2 * Real.sqrt (r η a b) / Real.sqrt (q a b) by
          rw [show R η a b = 4 * r η a b / q a b by
              unfold R r
              grind, Real.sqrt_div' (4 * r η a b) hq.le, Real.sqrt_mul (by norm_num)]
          have hs4 : Real.sqrt (4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          grind]
      simp).symm

end OscSpecial

namespace GaussianMoment

private theorem moment_term_bound {t } (ht : 0 < t) (z) :
    RankTwoPoisson.eisQ z * realGauss t z ≤
      2 / (Real.pi * t) * realGauss (t / 2) z := by
  convert gaussian_moment_term_bound (RankTwoPoisson.eisQ z) (Real.pi * t)
        (OAI.RankTwoLimit.eisQ_nonneg z) (mul_pos Real.pi_pos ht) using 1 <;> dsimp [realGauss] <;> ring_nf

private theorem t_tendsto_zero :
    Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem scaled_moment_vanishes :
    Tendsto
      (fun t => t ^ 3 *
        ∑' z : ℤ × ℤ, RankTwoPoisson.eisQ z * realGauss t z)
      (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (show Tendsto (fun t => 4 / Real.pi * t * (t / 2 * ∑' z : ℤ × ℤ, realGauss (t / 2) z)) (𝓝[>] 0) (𝓝 0) by
      have h := (t_tendsto_zero.mul (by
          simpa only [Function.comp_def] using real_gaussian_mass.comp (by
              apply tendsto_nhdsWithin_iff.mpr
              constructor
              · simpa using (show ContinuousAt (fun t : ℝ => t / 2) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
              · filter_upwards [self_mem_nhdsWithin] with t ht
                grind))).const_mul (4 / Real.pi)
      grind)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (pow_nonneg ht.le _) (tsum_nonneg fun z => mul_nonneg (OAI.RankTwoLimit.eisQ_nonneg z) (realGauss_nonneg t z))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    calc
      _ ≤
          _ := mul_le_mul_of_nonneg_left (by
              simpa only [tsum_mul_left] using Summable.tsum_le_tsum (moment_term_bound ht)
                    (((realGauss_summable  (half_pos ht)).mul_left _).of_nonneg_of_le
                        (fun z => mul_nonneg (OAI.RankTwoLimit.eisQ_nonneg z) (realGauss_nonneg t z))
                        (moment_term_bound ht)) ((realGauss_summable  (half_pos ht)).mul_left _)) (show 0 ≤ t ^ 3 from pow_nonneg ht.le _)
      _ = _ := by
        grind
