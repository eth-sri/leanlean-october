module

public import OAI.NumberTheory.DirichletL.GaussSum.ActiveReindexing
public import OAI.NumberTheory.DirichletL.ResidueCharacter
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public noncomputable section

namespace OAI.SevenEighths.TraceCharacter
open scoped SchwartzMap

abbrev O := ActualEisensteinCubic.O

open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson FiniteFourier

section
variable (c : O) (hc : c ≠ 0)

def traceCharacter : AddChar (O ⧸ ⟮c⟯) ℂ :=
  eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc

theorem traceCharacter_isPrimitive :
    traceCharacter c hc |>.IsPrimitive :=
  GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive c hc

end
variable (c : O) [NeZero c]

local instance residueFinite : Finite <| O ⧸ ⟮c⟯ := finite_quotient_span <| NeZero.ne c
local instance residueFintype : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _

theorem residue_card :
    Fintype.card (O ⧸ ⟮c⟯) = Ideal.absNorm ⟮c⟯ := by
  simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

section
variable (χ : MulChar (O ⧸ ⟮c⟯) ℂ)

def gaussScalar : ℂ :=
  gaussSum χ <| traceCharacter c <| NeZero.ne c

section
variable (hχ : IsPrimitiveOnIdeals χ)
include hχ

theorem transform_eq (a : O ⧸ ⟮c⟯) :
    (∑ x : O ⧸ ⟮c⟯, χ x * traceCharacter c (NeZero.ne c) (a * x)) =
      χ⁻¹ a * gaussScalar c χ :=
  transform_primitive_character χ hχ (traceCharacter c <| NeZero.ne c) a

theorem gaussScalar_norm_sq :
    ‖gaussScalar c χ‖ ^ 2 = 𝒩 ⟮c⟯ := by
  simpa only [gaussScalar, residue_card c] using
    primitive_gaussSum_norm_sq χ hχ (traceCharacter c <| NeZero.ne c)
      <| traceCharacter_isPrimitive c <| NeZero.ne c

theorem gaussScalar_norm :
    ‖gaussScalar c χ‖ = Real.sqrt 𝒩 ⟮c⟯ := by
  rw [← gaussScalar_norm_sq c χ hχ, Real.sqrt_sq <| norm_nonneg _]

theorem gaussScalar_norm_embedding :
    ‖gaussScalar c χ‖ = ‖eisEmbedding c‖ := by
  rw [gaussScalar_norm c χ hχ, ← eisEmbedding_norm_sq_eq_absNorm_span,
    Real.sqrt_sq <| norm_nonneg _]

end

def normalizedGauss : ℂ :=
  gaussScalar c χ / (‖eisEmbedding c‖ : ℂ)

theorem normalizedGauss_norm
    (hχ : IsPrimitiveOnIdeals χ) : ‖normalizedGauss c χ‖ = 1 := by
  rw [normalizedGauss, norm_div, gaussScalar_norm_embedding c χ hχ,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| norm_nonneg _,
    div_self <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero <| NeZero.ne c]

end

variable (W : 𝒮ℂ) (scale : ℝ) (hscale : 0 < scale) (χ : MulChar (O ⧸ ⟮c⟯) ℂ)
  (hχ : IsPrimitiveOnIdeals χ)
include hscale hχ

theorem primitive_radial_paper_poisson :
    (∑' z : O, χ (Ideal.Quotient.mk ⟮c⟯ z) *
      W (‖eisEmbedding z‖ ^ 2 / scale)) =
      (scale : ℂ) * gaussScalar c χ / (Ideal.absNorm ⟮c⟯ : ℂ) *
        ∑' h : O, χ⁻¹ (Ideal.Quotient.mk ⟮c⟯ h) *
          paperRadialFourier W
            (scale * ‖eisEmbedding h‖ ^ 2 / 𝒩 ⟮c⟯) := by
  have hp := actual_radial_paper_poisson_trace W scale hscale c (NeZero.ne c) χ
  change _ = (scale / ‖eisEmbedding c‖ ^ 2 : ℝ) • ∑' h : O,
    (∑ x : O ⧸ ⟮c⟯, χ x *
      traceCharacter c (NeZero.ne c) (Ideal.Quotient.mk ⟮c⟯ h * x)) *
        paperRadialFourier W
          (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) at hp
  simp_rw [transform_eq c χ hχ, eisEmbedding_norm_sq_eq_absNorm_span c] at hp
  rw [hp, ← tsum_mul_left]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro h
  ring

theorem primitive_radial_paper_poisson_normalized :
    (∑' z : O, χ (Ideal.Quotient.mk ⟮c⟯ z) *
      W (‖eisEmbedding z‖ ^ 2 / scale)) =
      (scale : ℂ) * normalizedGauss c χ / (‖eisEmbedding c‖ : ℂ) *
        ∑' h : O, χ⁻¹ (Ideal.Quotient.mk ⟮c⟯ h) *
          paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) := by
  have hp := primitive_radial_paper_poisson c W scale hscale χ hχ
  rw [← eisEmbedding_norm_sq_eq_absNorm_span c] at hp
  rw [show (Ideal.absNorm ⟮c⟯ : ℂ) = (‖eisEmbedding c‖ : ℂ) ^ 2 by
    exact_mod_cast eisEmbedding_norm_sq_eq_absNorm_span c |>.symm] at hp
  rw [hp]
  congr 1
  rw [normalizedGauss]
  ring

end OAI.SevenEighths.TraceCharacter

namespace OAI.SevenEighths.GaussianTheta
open scoped Classical

abbrev O := ActualEisensteinCubic.O

open ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT EisensteinSchwartzPoisson

def gaussian (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp <| -(Real.pi : ℂ) * (a : ℂ) * (‖z‖ : ℂ) ^ 2

def coordinate (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * omega3
theorem omega3_re : omega3.re = -(1 / 2 : ℝ) := by norm_num [omega3]

theorem coordinate_norm_sq (x y : ℝ) :
    ‖coordinate x y‖ ^ 2 = RankTwoEisShift.Q x y := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [coordinate, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, omega3_re, omega3_im, zero_mul, zero_add,
    add_zero, sub_zero]
  unfold RankTwoEisShift.Q
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem exists_coordinate (w : ℂ) : ∃ x y : ℝ, w = coordinate x y := by
  let v := basisEquiv omega3 omega3_im_ne_zero |>.symm w
  refine ⟨v.re, v.im, ?_⟩
  simpa only [basisEquiv_apply, coordinate, mul_comm] using basisEquiv omega3 omega3_im_ne_zero |>.apply_symm_apply w |>.symm

theorem coordinate_dual_phase (x y : ℝ) (p : ℤ × ℤ) :
    paperE (coordinate x y * eisEmbedding (dualFrequencyEquiv p)) =
      RankTwoEisShift.dualPhase p.1 p.2 x y := by
  rw [paperE_eq_exp, dualFrequencyEquiv_coordinates]
  simp only [coordinate, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, omega3_re, omega3_im,
    zero_mul, zero_add, add_zero, sub_zero, complexPoint]
  unfold RankTwoEisShift.dualPhase
  congr 1
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3) |>.ne'
  push_cast
  field_simp
  ring

theorem gaussian_coordinate_shift (a x y : ℝ) (p : ℤ × ℤ) :
    gaussian a (eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2) +
      coordinate x y) = RankTwoEisShift.shifted a x y p := by
  rw [show eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2) + coordinate x y =
      coordinate ((p.1 : ℝ) + x) ((p.2 : ℝ) + y) by
    rw [eisEmbedding_eval]
    simp only [coordinate, Complex.ofReal_add, Complex.ofReal_intCast]
    ring]
  unfold gaussian RankTwoEisShift.shifted
  rw [← Complex.ofReal_pow, coordinate_norm_sq]
  congr 1
  push_cast
  ring

section
variable (a : ℝ)

theorem gaussian_dual_coordinate (p : ℤ × ℤ) :
    gaussian a (eisEmbedding <| dualFrequencyEquiv p) =
      Complex.exp ((-Real.pi * a * RankTwoPoisson.eisQ (p.1, -p.2) : ℝ) : ℂ) := by
  unfold gaussian
  rw [← Complex.ofReal_pow, dualFrequencyEquiv_norm_sq]
  unfold RankTwoPoisson.eisQ
  congr 1
  push_cast
  ring

theorem shifted_prefactor (ha : 0 < a) :
    1 / (a : ℂ) ^ (1 / 2 : ℂ) *
      (1 / ((3 * a / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((2 / (Real.sqrt 3 * a) : ℝ) : ℂ) := by
  have h := EisensteinGaussianPrefactor.complex_eta_times_prefactor a 1 ha <| by norm_num
  simp only [mul_one] at h
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  apply (mul_left_cancel₀ ha0)
  rw [← mul_assoc, h]
  push_cast
  field_simp

theorem shifted_lattice_poisson (ha : 0 < a) (w : ℂ) :
    (∑' z : O, gaussian a (eisEmbedding z + w)) =
      ((2 / (Real.sqrt 3 * a) : ℝ) : ℂ) *
        ∑' h : O, paperE (w * eisEmbedding h) *
          gaussian (4 / (3 * a)) (eisEmbedding h) := by
  obtain ⟨x, y, rfl⟩ := exists_coordinate w
  have hp := RankTwoEisShift.shifted_eisenstein_gaussian_poisson ha x y
  rw [shifted_prefactor a ha] at hp
  change (∑' p : ℤ × ℤ, RankTwoEisShift.shifted a x y p) =
    ((2 / (Real.sqrt 3 * a) : ℝ) : ℂ) * ∑' p : ℤ × ℤ,
      Complex.exp ((-Real.pi * (4 / (3 * a)) * RankTwoPoisson.eisQ (p.1, -p.2) : ℝ) : ℂ) *
        RankTwoEisShift.dualPhase p.1 p.2 x y at hp
  calc
    _ = ∑' p : ℤ × ℤ, RankTwoEisShift.shifted a x y p :=
      Eq.trans (latticeCoordEquiv.symm.tsum_eq _).symm <| by
      apply tsum_congr
      exact gaussian_coordinate_shift a x y
    _ = _ := by
      rw [hp]
      congr 1
      rw [← dualFrequencyEquiv.tsum_eq]
      apply tsum_congr
      intro p
      rw [coordinate_dual_phase, gaussian_dual_coordinate]
      exact mul_comm _ _

theorem gaussian_mul (z w : ℂ) :
    gaussian a (z * w) = gaussian (a * ‖z‖ ^ 2) w := by
  unfold gaussian
  rw [norm_mul]
  congr 1
  push_cast
  ring

theorem gaussian_summable (ha : 0 < a) :
    Summable fun z : O => gaussian a <| eisEmbedding z := eis_gaussian_summable ha

end

theorem paperE_norm (z : ℂ) : ‖paperE z‖ = 1 := by
  rw [paperE_eq_exp, Complex.norm_exp]
  simp

theorem weighted_gaussian_summable {R : Type*} [Fintype R]
    (q : O → R) (P : R → ℂ) (a : ℝ) (ha : 0 < a) :
    Summable fun z : O => P (q z) * gaussian a (eisEmbedding z) := by
  let C := ∑ r : R, ‖P r‖
  have hP (r : R) : ‖P r‖ ≤ C :=
    Finset.single_le_sum (fun r _ => norm_nonneg <| P r) <| Finset.mem_univ r
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun z => norm_nonneg _) _
    <| gaussian_summable a ha |>.norm.mul_left C
  intro z
  rw [norm_mul]
  bound

theorem gaussian_coset_poisson (a : ℝ) (ha : 0 < a) (c : O) (hc : c ≠ 0) (r : O) :
    (∑' z : O, gaussian a (eisEmbedding <| r + c * z)) =
      ((2 / (Real.sqrt 3 * (a * ‖eisEmbedding c‖ ^ 2)) : ℝ) : ℂ) *
        ∑' h : O, paperE (eisEmbedding r * eisEmbedding h / eisEmbedding c) *
          gaussian (4 / (3 * (a * ‖eisEmbedding c‖ ^ 2))) (eisEmbedding h) := by
  have hc' := eisEmbedding_ne_zero hc
  have hscale :=
    mul_pos ha <| sq_pos_of_pos <| norm_pos_iff.mpr hc'
  have he (z : O) : eisEmbedding (r + c * z) =
      eisEmbedding c * (eisEmbedding z + eisEmbedding r / eisEmbedding c) := by
    rw [map_add, map_mul]
    field_simp
    ring
  simp_rw [he, gaussian_mul]
  rw [shifted_lattice_poisson _ hscale]
  congr 1
  apply tsum_congr
  intro h
  congr 2
  ring

theorem finite_gaussian_phase_sum {R : Type*} [Fintype R]
    (a : ℝ) (ha : 0 < a) (b P : R → ℂ) (K : ℂ) :
    (∑ r : R, P r * (K * ∑' h : O,
      paperE (b r * eisEmbedding h) * gaussian a (eisEmbedding h))) =
      K * ∑' h : O, (∑ r : R, P r * paperE (b r * eisEmbedding h)) *
        gaussian a (eisEmbedding h) := by
  have hs (r : R) : Summable fun h : O =>
      P r * (paperE (b r * eisEmbedding h) * gaussian a (eisEmbedding h)) := by
    apply Summable.mul_left
    apply Summable.of_norm
    simpa only [norm_mul, paperE_norm, one_mul] using gaussian_summable a ha |>.norm
  simp_rw [mul_left_comm (P _) K, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun r _ => hs r |>.mul_left K]
  apply tsum_congr
  intro h
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

variable (c : O) [NeZero c]

local instance residueFinite : Finite <| O ⧸ ⟮c⟯ := finite_quotient_span <| NeZero.ne c
local instance residueFintype : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _

theorem periodic_gaussian_poisson (P : O ⧸ ⟮c⟯ → ℂ)
    (a : ℝ) (ha : 0 < a) :
    (∑' z : O, P (Ideal.Quotient.mk ⟮c⟯ z) * gaussian a (eisEmbedding z)) =
      ((2 / (Real.sqrt 3 * (a * ‖eisEmbedding c‖ ^ 2)) : ℝ) : ℂ) *
        ∑' h : O, (∑ r : O ⧸ ⟮c⟯, P r *
          TraceCharacter.traceCharacter c (NeZero.ne c)
            (Ideal.Quotient.mk ⟮c⟯ h * r)) *
          gaussian (4 / (3 * (a * ‖eisEmbedding c‖ ^ 2))) (eisEmbedding h) := by
  rw [GaussianAbelPartition.tsum_periodic_weighted_partition
    (Ideal.Quotient.mk ⟮c⟯) P (fun z => gaussian a <| eisEmbedding z)
    <| weighted_gaussian_summable _ P a ha]
  have hfiber (r : O ⧸ ⟮c⟯) :=
    GaussianFiberEquiv.fiber_tsum c (NeZero.ne c) r
      (GaussianShiftedPartition.representative c r)
      (GaussianShiftedPartition.representative_spec c r)
      fun z => gaussian a <| eisEmbedding z
  simp_rw [hfiber, gaussian_coset_poisson a ha c <| NeZero.ne c]
  have h := finite_gaussian_phase_sum (4 / (3 * (a * ‖eisEmbedding c‖ ^ 2))) (by
    exact div_pos (by norm_num) <| mul_pos (by norm_num)
      <| mul_pos ha <| sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero <| NeZero.ne c)
    (fun r => eisEmbedding (GaussianShiftedPartition.representative c r) / eisEmbedding c) P
    ((2 / (Real.sqrt 3 * (a * ‖eisEmbedding c‖ ^ 2)) : ℝ) : ℂ)
  simp_rw [TraceCharacter.traceCharacter, eisTraceModChar_frequency]
  convert h using 1 <;>
    congr 1 <;> (try ext r) <;>
    simp only [div_mul_eq_mul_div]

theorem primitive_gaussian_poisson (χ : MulChar (O ⧸ ⟮c⟯) ℂ)
    (hχ : FiniteFourier.IsPrimitiveOnIdeals χ) (a : ℝ) (ha : 0 < a) :
    (∑' z : O, χ (Ideal.Quotient.mk ⟮c⟯ z) * gaussian a (eisEmbedding z)) =
      ((2 / (Real.sqrt 3 * (a * ‖eisEmbedding c‖ ^ 2)) : ℝ) : ℂ) *
        TraceCharacter.gaussScalar c χ *
        ∑' h : O, χ⁻¹ (Ideal.Quotient.mk ⟮c⟯ h) *
          gaussian (4 / (3 * (a * ‖eisEmbedding c‖ ^ 2))) (eisEmbedding h) := by
  have hp := periodic_gaussian_poisson c χ a ha
  simp_rw [TraceCharacter.transform_eq c χ hχ] at hp
  rw [hp]
  simp_rw [← tsum_mul_left]
  apply tsum_congr
  intro h
  ring

def parameter (t : ℝ) : ℝ := 2 * t / (Real.sqrt 3 * ‖eisEmbedding c‖)

def theta (χ : MulChar (O ⧸ ⟮c⟯) ℂ) (t : ℝ) : ℂ :=
  ∑' z : O, χ (Ideal.Quotient.mk ⟮c⟯ z) *
    gaussian (parameter c t) (eisEmbedding z)

section
variable (t : ℝ) (ht : 0 < t)
include ht

theorem parameter_pos : 0 < parameter c t := by
  exact div_pos (mul_pos (by norm_num) ht)
    <| mul_pos (Real.sqrt_pos.mpr <| by norm_num)
      <| norm_pos_iff.mpr <| eisEmbedding_ne_zero <| NeZero.ne c

theorem parameter_dual :
    4 / (3 * (parameter c t * ‖eisEmbedding c‖ ^ 2)) = parameter c (1 / t) := by
  have hn := norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero <| NeZero.ne c
  have hs := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3) |>.ne'
  unfold parameter
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt]

theorem parameter_prefactor :
    2 / (Real.sqrt 3 * (parameter c t * ‖eisEmbedding c‖ ^ 2)) =
      1 / (‖eisEmbedding c‖ * t) := by
  have hn := norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero <| NeZero.ne c
  have hs := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3) |>.ne'
  unfold parameter
  field_simp

end

variable (χ : MulChar (O ⧸ ⟮c⟯) ℂ) (hχ : FiniteFourier.IsPrimitiveOnIdeals χ)
include hχ

section
variable (t : ℝ) (ht : 0 < t)
include ht

theorem theta_functional_equation :
    theta c χ t = TraceCharacter.normalizedGauss c χ / (t : ℂ) *
      theta c χ⁻¹ (1 / t) := by
  have hp := primitive_gaussian_poisson c χ hχ (parameter c t) <| parameter_pos c t ht
  rw [parameter_dual c t ht, parameter_prefactor c t ht] at hp
  change theta c χ t =
    ((1 / (‖eisEmbedding c‖ * t) : ℝ) : ℂ) * TraceCharacter.gaussScalar c χ *
      theta c χ⁻¹ (1 / t) at hp
  rw [hp]
  congr 1
  unfold TraceCharacter.normalizedGauss
  push_cast
  ring

theorem theta_inversion :
    theta c χ (1 / t) = TraceCharacter.normalizedGauss c χ * (t : ℂ) * theta c χ⁻¹ t := by
  have h := theta_functional_equation c χ hχ (1 / t) <| one_div_pos.mpr ht
  simpa using h

end

theorem theta_root_nonzero : TraceCharacter.normalizedGauss c χ ≠ 0 := by
  have h := TraceCharacter.normalizedGauss_norm c χ hχ
  intro hz
  rw [hz, norm_zero] at h
  exact zero_ne_one h

end OAI.SevenEighths.GaussianTheta

namespace OAI.SevenEighths.ThetaRegularity
open scoped Classical Topology

abbrev O := ActualEisensteinCubic.O

open ActualEisensteinCubic ConcreteTraceCRT

theorem lattice_gap (z : O) (hz : z ≠ 0) : 1 ≤ ‖eisEmbedding z‖ ^ 2 := by
  rw [eisEmbedding_norm_sq_eq_absNorm_span]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| show Ideal.absNorm ⟮z⟯ ≠ 0 by
    simp [*]

end OAI.SevenEighths.ThetaRegularity
