module

public import OAI.NumberTheory.DirichletL.TraceConductor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public noncomputable section

namespace OAI.SevenEighths.GaussianTheta

abbrev O := ActualEisensteinCubic.O

open ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT EisensteinSchwartzPoisson

def gaussian (a : ℝ) (z : ℂ)  :=
  Complex.exp (- Real.pi * a * ‖z‖ ^ 2)

def coordinate (x y : ℝ)  := x + y * omega3

theorem omega3_re : omega3.re = -(1 / 2) := by norm_num [omega3]

section
variable (x y : ℝ)

theorem coordinate_norm_sq :
    ‖coordinate x y‖ ^ 2 = RankTwoEisShift.Q x y := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [coordinate, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, omega3_re, omega3_im, zero_mul, zero_add,
    add_zero, sub_zero]
  unfold RankTwoEisShift.Q
  grind

theorem coordinate_dual_phase (p) :
    paperE (coordinate x y * eisEmbedding (dualFrequencyEquiv p)) =
      RankTwoEisShift.dualPhase p.1 p.2 x y := by
  rw [paperE_eq_exp, dualFrequencyEquiv_coordinates]
  simp only [coordinate, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, omega3_re, omega3_im,
    zero_mul, zero_add, add_zero, sub_zero, complexPoint]
  unfold RankTwoEisShift.dualPhase
  congr 1
  push_cast
  field_simp
  ring

end

section
variable (a : ℝ)

theorem gaussian_coordinate_shift (x y) (p) :
    gaussian a (eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2) +
      coordinate x y) = RankTwoEisShift.shifted a x y p := by
  rw [show eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2) + coordinate x y = coordinate (p.1 + x) (p.2 + y) by
      rw [eisEmbedding_eval]
      simp only [coordinate, Complex.ofReal_add, Complex.ofReal_intCast]
      ring]
  unfold gaussian RankTwoEisShift.shifted
  rw [← Complex.ofReal_pow, coordinate_norm_sq]
  simp

theorem gaussian_dual_coordinate (p) :
    gaussian a (eisEmbedding (dualFrequencyEquiv p)) =
      Complex.exp (-Real.pi * a * RankTwoPoisson.eisQ (p.1, -p.2) : ℝ) := by
  unfold gaussian
  rw [← Complex.ofReal_pow, dualFrequencyEquiv_norm_sq]
  unfold RankTwoPoisson.eisQ
  simp

theorem shifted_lattice_poisson (ha : 0 < a) (w) :
    ∑' z : O, gaussian a (eisEmbedding z + w) =
      (2 / (Real.sqrt 3 * a) : ℝ) *
        ∑' h : O, paperE (w * eisEmbedding h) *
          gaussian (4 / (3 * a)) (eisEmbedding h) := by
  obtain ⟨x, y, rfl⟩ := show ∃ x y : ℝ, w = coordinate x y by
      let v := (basisEquiv omega3 omega3_im_ne_zero).symm w
      refine ⟨v.re, v.im, ?_⟩
      have h := (basisEquiv omega3 omega3_im_ne_zero).apply_symm_apply w
      simpa only [basisEquiv_apply, coordinate, mul_comm] using h.symm
  have hp := RankTwoEisShift.shifted_eisenstein_gaussian_poisson ha x y
  rw [show 1 / (a : ℂ) ^ (1 / 2 : ℂ) * (1 / ((3 * a / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((2 / (Real.sqrt 3 * a) : ℝ) : ℂ) by
      have h := EisensteinGaussianPrefactor.complex_eta_times_prefactor a 1 ha (by norm_num)
      simp only [mul_one] at h
      have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      apply mul_left_cancel₀ ha0
      rw [← mul_assoc, h]
      push_cast
      field_simp] at hp
  change ∑' p : ℤ × ℤ, RankTwoEisShift.shifted a x y p =
    (2 / (Real.sqrt 3 * a) : ℝ) * ∑' p : ℤ × ℤ,
      Complex.exp (-Real.pi * (4 / (3 * a)) * RankTwoPoisson.eisQ (p.1, -p.2) : ℝ) *
        RankTwoEisShift.dualPhase p.1 p.2 x y at hp
  calc
    _ = _ :=
      (latticeCoordEquiv.symm.tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      exact gaussian_coordinate_shift a x y
    _ = _ := by
      rw [hp]
      congr 1
      rw [← dualFrequencyEquiv.tsum_eq]
      grind [coordinate_dual_phase, gaussian_dual_coordinate]

theorem gaussian_mul (z w) :
    gaussian a (z * w) = gaussian (a * ‖z‖ ^ 2) w := by
  unfold gaussian
  rw [norm_mul]
  congr 1
  push_cast
  ring

theorem gaussian_summable (ha : 0 < a) :
    Summable (fun z : O => gaussian a (eisEmbedding z)) := eis_gaussian_summable ha

end

theorem paperE_norm (z) : ‖paperE z‖ = 1 := by
  rw [paperE_eq_exp, Complex.norm_exp]
  simp

theorem gaussian_coset_poisson (a) (ha : 0 < a) (c : O) (hc : c ≠ 0) (r : O) :
    ∑' z : O, gaussian a (eisEmbedding (r + c * z)) =
      (2 / (Real.sqrt 3 * (a * ‖eisEmbedding c‖ ^ 2)) : ℝ) *
        ∑' h : O, paperE (eisEmbedding r * eisEmbedding h / eisEmbedding c) *
          gaussian (4 / (3 * (a * ‖eisEmbedding c‖ ^ 2))) (eisEmbedding h) := by
  have hc' := eisEmbedding_ne_zero hc
  have he (z : O) : eisEmbedding (r + c * z) =
      eisEmbedding c * (eisEmbedding z + eisEmbedding r / eisEmbedding c) := by
    grind
  simp_rw [he, gaussian_mul]
  rw [shifted_lattice_poisson _ (by positivity)]
  ring

theorem finite_gaussian_phase_sum {R } [Fintype R]
    (a) (ha : 0 < a) (b P : R → ℂ) (K) :
    ∑ r : R, P r * (K * ∑' h : O,
      paperE (b r * eisEmbedding h) * gaussian a (eisEmbedding h)) =
      K * ∑' h : O, (∑ r : R, P r * paperE (b r * eisEmbedding h)) *
        gaussian a (eisEmbedding h) := by
  have hs (r : R) : Summable (fun h : O =>
      P r * (paperE (b r * eisEmbedding h) * gaussian a (eisEmbedding h))) := by
    apply Summable.mul_left
    apply Summable.of_norm
    simpa only [norm_mul, paperE_norm, one_mul] using (gaussian_summable a ha).norm
  simp_rw [mul_left_comm (P _) K, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun r _ => (hs r).mul_left K)]
  apply tsum_congr
  intro h
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

variable (c : O) [NeZero c]

local instance residueFinite : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span (NeZero.ne c)

local instance residueFintype : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _

theorem primitive_gaussian_poisson (χ : MulChar (O ⧸ Ideal.span {c}) ℂ)
    (hχ : FiniteFourier.IsPrimitiveOnIdeals χ) (a) (ha : 0 < a) :
    ∑' z : O, χ (Ideal.Quotient.mk (Ideal.span {c}) z) * gaussian a (eisEmbedding z) =
      (2 / (Real.sqrt 3 * (a * ‖eisEmbedding c‖ ^ 2)) : ℝ) *
        TraceCharacter.gaussScalar c χ *
        ∑' h : O, χ⁻¹ (Ideal.Quotient.mk (Ideal.span {c}) h) *
          gaussian (4 / (3 * (a * ‖eisEmbedding c‖ ^ 2))) (eisEmbedding h) := by
  have hp := show ∑' z : O, χ (Ideal.Quotient.mk (Ideal.span {c}) z) * gaussian a (eisEmbedding z) = ((2 / (Real.sqrt 3 * (a * ‖eisEmbedding c‖ ^ 2)) : ℝ) : ℂ) * ∑' h : O, (∑ r : O ⧸ Ideal.span {c}, χ r * TraceCharacter.traceCharacter c (NeZero.ne c) (Ideal.Quotient.mk (Ideal.span {c}) h * r)) * gaussian (4 / (3 * (a * ‖eisEmbedding c‖ ^ 2))) (eisEmbedding h) by
      rw [GaussianAbelPartition.tsum_periodic_weighted_partition
        (Ideal.Quotient.mk (Ideal.span {c})) χ (fun z => gaussian a (eisEmbedding z))
        (by
            let C : ℝ := ∑ r : OAI.SevenEighths.GaussianTheta.O ⧸ Ideal.span {c}, ‖χ r‖
            have hP (r : (OAI.SevenEighths.GaussianTheta.O ⧸ Ideal.span {c})) : ‖χ r‖ ≤ C :=
              Finset.single_le_sum (fun r _ => norm_nonneg (χ r)) (Finset.mem_univ r)
            apply Summable.of_norm
            apply Summable.of_nonneg_of_le (fun z => norm_nonneg _) _
              ((gaussian_summable a ha).norm.mul_left C)
            intro z
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hP _) (norm_nonneg _))]
      have hfiber (r : O ⧸ Ideal.span {c}) :=
        GaussianFiberEquiv.fiber_tsum c (NeZero.ne c) r
          (GaussianShiftedPartition.representative c r)
          (GaussianShiftedPartition.representative_spec c r)
          (fun z => gaussian a (eisEmbedding z))
      simp_rw [hfiber, gaussian_coset_poisson a ha c (NeZero.ne c)]
      have h := finite_gaussian_phase_sum _ (show 0 < 4 / (3 * (a * ‖eisEmbedding c‖ ^ 2)) by
          exact div_pos (by norm_num) (mul_pos (by norm_num)
            (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero (NeZero.ne c)))))))
        (fun r => eisEmbedding (GaussianShiftedPartition.representative c r) / eisEmbedding c) χ
        (2 / (Real.sqrt 3 * (a * ‖eisEmbedding c‖ ^ 2)) : ℝ)
      simp_rw [TraceCharacter.traceCharacter, eisTraceModChar_frequency]
      convert h using 1 <;>
        congr 1 <;> (try ext r) <;>
        simp only [div_mul_eq_mul_div]
  simp_rw [TraceCharacter.transform_eq c χ hχ] at hp
  rw [hp]
  simp_rw [← tsum_mul_left]
  grind

def parameter (t)  := 2 * t / (Real.sqrt 3 * ‖eisEmbedding c‖)

def theta (χ : MulChar (O ⧸ Ideal.span {c}) ℂ) (t)  :=
  ∑' z : O, χ (Ideal.Quotient.mk (Ideal.span {c}) z) *
    gaussian (parameter c t) (eisEmbedding z)

theorem parameter_pos (t) (ht : 0 < t) : 0 < parameter c t := by
  unfold parameter
  exact div_pos (mul_pos (by norm_num) ht)
    (mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (norm_pos_iff.mpr (eisEmbedding_ne_zero (NeZero.ne c))))

theorem theta_functional_equation (χ)
    (hχ : FiniteFourier.IsPrimitiveOnIdeals χ) (t) (ht : 0 < t) :
    theta c χ t = TraceCharacter.normalizedGauss c χ / t *
      theta c χ⁻¹ (1 / t) := by
  have hp := primitive_gaussian_poisson c χ hχ (parameter c t) (parameter_pos c t ht)
  rw [show 4 / (3 * (parameter c t * ‖eisEmbedding c‖ ^ 2)) = parameter c (1 / t) by
      have hn : ‖eisEmbedding c‖ ≠ 0 := norm_ne_zero_iff.mpr (eisEmbedding_ne_zero (NeZero.ne c))
      have hs : Real.sqrt 3 ≠ 0 := by positivity
      unfold parameter
      grind, show 2 / (Real.sqrt 3 * (parameter c t * ‖eisEmbedding c‖ ^ 2)) = 1 / (‖eisEmbedding c‖ * t) by
      have hn : ‖eisEmbedding c‖ ≠ 0 := norm_ne_zero_iff.mpr (eisEmbedding_ne_zero (NeZero.ne c))
      have hs : Real.sqrt 3 ≠ 0 := by positivity
      unfold parameter
      field_simp] at hp
  change theta c χ t =
    (1 / (‖eisEmbedding c‖ * t) : ℝ) * TraceCharacter.gaussScalar c χ *
      theta c χ⁻¹ (1 / t) at hp
  rw [hp]
  congr 1
  unfold TraceCharacter.normalizedGauss
  push_cast
  ring
