module

public import OAI.NumberTheory.DirichletL.GaussSum.GaussianFiberMass

@[expose] public noncomputable section

namespace OAI
open scoped Topology
open Finset Complex
open scoped Classical

namespace GaussianMoment

theorem x_exp_neg_le (x : ℝ) (_hx : 0 ≤ x) :
    x * Real.exp (-x) ≤ 2 * Real.exp (-(x / 2)) := by
  have hlin : x / 2 ≤ Real.exp (x / 2) := by
    have h := Real.add_one_le_exp <| x / 2
    linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos <| -x).le
  calc
    x * Real.exp (-x) = 2 * (x / 2 * Real.exp (-x)) := by ring
    _ ≤ 2 * (Real.exp (x / 2) * Real.exp (-x)) := by
      gcongr
    _ = 2 * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf

theorem gaussian_moment_term_bound (q t : ℝ) (hq : 0 ≤ q) (ht : 0 < t) :
    q * Real.exp (-t * q) ≤
      2 / t * Real.exp (-(t * q / 2)) := by
  have h := x_exp_neg_le (t * q) <| mul_nonneg ht.le hq
  exact le_of_eq_of_le (by
          field_simp) <| le_of_le_of_eq (div_le_div_of_nonneg_right h ht.le) <| by ring

end GaussianMoment

namespace ActualEisensteinCubic

section
open ShortDraftLatticeCount

theorem rational_qNat (r : ℕ) (hr : r ≠ 0) :
    qNat (r : O) = r ^ 2 := Eq.trans (qNat_eq_absNorm_span _) <| Eq.trans rfl <| rational_modulus_card r hr

theorem rational_qNat_eq_one_iff (x : O) : qNat x = 1 ↔ IsUnit x := by
  rw [qNat_eq_absNorm_span, Ideal.absNorm_eq_one_iff,
    Ideal.span_singleton_eq_top]

theorem rational_prime_factor_cases (r : ℕ) (hr : r.Prime) :
    (⟮(r : O)⟯ : Ideal O).IsMaximal ∨
    ∃ a b : O, a ≠ 0 ∧ b ≠ 0 ∧ (r : O) = a * b ∧
      qNat a = r ∧ qNat b = r ∧
      (⟮a⟯ : Ideal O).IsMaximal ∧
      (⟮b⟯ : Ideal O).IsMaximal := by
  rcases irreducible_or_factor <| by
    rw [← rational_qNat_eq_one_iff, rational_qNat r hr.ne_zero]
    have htwo := hr.two_le
    nlinarith with hirr | ⟨a, b, hna, hnb, hab⟩
  · left
    exact PrincipalIdealRing.isMaximal_of_irreducible hirr
  · right
    have hqa1 : qNat a ≠ 1 := fun h => hna <| rational_qNat_eq_one_iff a |>.mp h
    have hqb1 : qNat b ≠ 1 := fun h => hnb <| rational_qNat_eq_one_iff b |>.mp h
    obtain ⟨hqa, hqb⟩ := hr.mul_eq_prime_sq_iff hqa1 hqb1 |>.mp <| by
      rw [← qNat_mul, ← hab, rational_qNat r hr.ne_zero]
    have ha0 : a ≠ 0 := by
      intro h
      have hqa0 : qNat a = 0 := by simp [h, qNat_eq_absNorm_span]
      rw [hqa] at hqa0
      exact hr.ne_zero hqa0
    have hb0 : b ≠ 0 := by
      intro h
      have hqb0 : qNat b = 0 := by simp [h, qNat_eq_absNorm_span]
      rw [hqb] at hqb0
      exact hr.ne_zero hqb0
    have hpa : Prime a := by
      apply Ideal.prime_of_irreducible_absNorm_span ha0
      rw [← qNat_eq_absNorm_span, hqa]
      exact hr.prime.irreducible
    have hpb : Prime b := by
      apply Ideal.prime_of_irreducible_absNorm_span hb0
      rw [← qNat_eq_absNorm_span, hqb]
      exact hr.prime.irreducible
    exact ⟨a, b, ha0, hb0, hab, hqa, hqb,
      PrincipalIdealRing.isMaximal_of_irreducible hpa.irreducible,
      PrincipalIdealRing.isMaximal_of_irreducible hpb.irreducible⟩

theorem maximal_ideal_eq_span_of_mem
    (Q : Ideal O) (hQ : Q.IsMaximal) (a : O)
    (ha : (⟮a⟯ : Ideal O).IsMaximal) (hamem : a ∈ Q) :
    Q = ⟮a⟯ := by
  exact ha.eq_of_le hQ.ne_top (Ideal.span_singleton_le_iff_mem _ |>.mpr hamem) |>.symm

theorem rational_prime_ideal_cover (r : ℕ) (hr : r.Prime) :
    ∃ a b : O, a ≠ 0 ∧ b ≠ 0 ∧
      r ≤ qNat a ∧ r ≤ qNat b ∧
      ∀ (Q : Ideal O), Q.IsMaximal → (r : O) ∈ Q →
        Q = ⟮a⟯ ∨ Q = ⟮b⟯ := by
  rcases rational_prime_factor_cases r hr with hmax |
      ⟨a, b, ha0, hb0, hab, hqa, hqb, hma, hmb⟩
  · have hr0 : (r : O) ≠ 0 := by exact_mod_cast hr.ne_zero
    have hq := rational_qNat r hr.ne_zero
    have hrle : r ≤ r ^ 2 := by nlinarith [hr.two_le]
    refine ⟨(r : O), (r : O), hr0, hr0, ?_, ?_, ?_⟩
    · omega
    · omega
    · intro Q hQ hrQ
      exact Or.inl <| maximal_ideal_eq_span_of_mem Q hQ (r : O) hmax hrQ
  · refine ⟨a, b, ha0, hb0, ?_, ?_, ?_⟩
    · rw [hqa]
    · rw [hqb]
    · intro Q hQ hrQ
      rw [hab] at hrQ
      rcases hQ.isPrime.mem_or_mem hrQ with haQ | hbQ
      · exact Or.inl <| maximal_ideal_eq_span_of_mem Q hQ a hma haQ
      · exact Or.inr <| maximal_ideal_eq_span_of_mem Q hQ b hmb hbQ

end

end ActualEisensteinCubic
open ActualEisensteinCubic

namespace OscSpecial

private theorem real_quadratic_lower {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (_hdet : 0 < u * v - w ^ 2)
    (x y : ℝ) :
    (u * v - w ^ 2) / (u + v) * (x ^ 2 + y ^ 2) ≤
      u * x ^ 2 - 2 * w * x * y + v * y ^ 2 := by
  have hsum := add_pos hu hv
  have hsq := add_nonneg (sq_nonneg <| u * x - w * y)
    <| sq_nonneg <| w * x - v * y
  have hnum : (u * v - w ^ 2) * (x ^ 2 + y ^ 2) ≤
      (u + v) * (u * x ^ 2 - 2 * w * x * y + v * y ^ 2) := by
    linarith
  simpa only [div_mul_eq_mul_div] using (div_le_iff₀ hsum |>.2 <| by simpa only [mul_comm] using hnum)

section
variable {a b d : ℂ} {R : ℝ}

private theorem schur_eq_real_det_div
    (ha : a ≠ 0) (hdet : a * d - b ^ 2 = (R : ℂ)) :
    RankTwoComplex.schur a b d = (R : ℂ) / a := by
  unfold RankTwoComplex.schur
  rw [← hdet]
  field_simp [ha]

private theorem determinant_real_components (hdet : a * d - b ^ 2 = (R : ℂ)) :
    a.re * d.re - a.im * d.im - b.re ^ 2 + b.im ^ 2 = R ∧
    a.re * d.im + a.im * d.re - 2 * b.re * b.im = 0 := by
  constructor
  · have h := congrArg Complex.re hdet
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re] at h
    have hb : (b ^ 2).re = b.re ^ 2 - b.im ^ 2 := by
      rw [pow_two, Complex.mul_re]
      ring
    linarith
  · have h := congrArg Complex.im hdet
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im] at h
    have hb : (b ^ 2).im = 2 * b.re * b.im := by
      rw [pow_two, Complex.mul_im]
      ring
    linarith

variable (ha : a ≠ 0) (hdet : a * d - b ^ 2 = (R : ℂ))
include ha hdet

private theorem first_real_coefficients :
    (a⁻¹).re = a.re / Complex.normSq a ∧
    (RankTwoComplex.schur a b d).re = R * a.re / Complex.normSq a ∧
    (Complex.I * b / a).re =
      (b.re * a.im - b.im * a.re) / Complex.normSq a := by
  constructor
  · exact Complex.inv_re a
  constructor
  · rw [schur_eq_real_det_div ha hdet]
    simp [Complex.div_re]
  · rw [Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im]
    ring

private theorem first_real_determinant :
    a.re / Complex.normSq a * (R * a.re / Complex.normSq a) -
      ((b.re * a.im - b.im * a.re) / Complex.normSq a) ^ 2 =
      (a.re * d.re - b.re ^ 2) / Complex.normSq a := by
  have hN := Complex.normSq_pos.mpr ha |>.ne'
  obtain ⟨hr, hi⟩ := determinant_real_components hdet
  have hid :
      R * a.re ^ 2 - (b.re * a.im - b.im * a.re) ^ 2 =
      (a.re ^ 2 + a.im ^ 2) * (a.re * d.re - b.re ^ 2) -
        a.im * a.re * (a.re * d.im + a.im * d.re - 2 * b.re * b.im) := by
    rw [← hr]
    ring
  rw [hi, mul_zero, sub_zero] at hid
  simp only [Complex.normSq_apply] at hN ⊢
  grind

end

section
variable (a b d : ℂ) (z : ℤ × ℤ)

private noncomputable def middleForm : ℂ :=
  a⁻¹ * (z.1 : ℂ) ^ 2 -
    2 * (Complex.I * b / a) * (z.1 : ℂ) * (z.2 : ℂ) +
    RankTwoComplex.schur a b d * (z.2 : ℂ) ^ 2

private theorem middleForm_real :
    (middleForm a b d z).re =
      (a⁻¹).re * (z.1 : ℝ) ^ 2 -
      2 * (Complex.I * b / a).re * (z.1 : ℝ) * (z.2 : ℝ) +
      (RankTwoComplex.schur a b d).re * (z.2 : ℝ) ^ 2 := by
  simp [middleForm, Complex.add_re, Complex.sub_re, Complex.mul_re, pow_two]

private theorem middleForm_exp :
    RankTwoComplex.firstGaussian a b d z =
      Complex.exp (-(Real.pi : ℂ) * middleForm a b d z) := by
  simp only [RankTwoComplex.firstGaussian, middleForm]
  rw [← Complex.exp_add]
  congr 1
  ring

end

private theorem firstGaussian_summable {a b d : ℂ} {R : ℝ}
    (ha : 0 < a.re) (hR : 0 < R)
    (hdet : a * d - b ^ 2 = (R : ℂ))
    (hpd : 0 < a.re * d.re - b.re ^ 2) :
    Summable <| RankTwoComplex.firstGaussian a b d := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hN := Complex.normSq_pos.mpr ha0
  let u := a.re / Complex.normSq a
  let v := R * a.re / Complex.normSq a
  let w := (b.re * a.im - b.im * a.re) / Complex.normSq a
  have hu := div_pos ha hN
  have hv := div_pos (mul_pos hR ha) hN
  have hq : 0 < u * v - w ^ 2 := by
    dsimp [u, v, w]
    rw [first_real_determinant ha0 hdet]
    exact div_pos hpd hN
  let eps := (u * v - w ^ 2) / (u + v)
  have heps := div_pos hq <| add_pos hu hv
  have hcoeff := first_real_coefficients ha0 hdet
  have hbound (z : ℤ × ℤ) :
      eps * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤
      (middleForm a b d z).re := by
    rw [middleForm_real, hcoeff.1, hcoeff.2.1, hcoeff.2.2]
    exact real_quadratic_lower hu hv hq (z.1 : ℝ) (z.2 : ℝ)
  exact RankTwoComplex.lattice_gaussian_summable_of_re_bound
    (middleForm a b d) heps hbound |>.congr fun z => middleForm_exp a b d z |>.symm

section
variable (a b d : ℂ) (z : ℤ × ℤ)

private noncomputable def originalForm : ℂ :=
  a * (z.1 : ℂ) ^ 2 + 2 * b * (z.1 : ℂ) * (z.2 : ℂ) + d * (z.2 : ℂ) ^ 2

private theorem originalForm_real :
    (originalForm a b d z).re =
      a.re * (z.1 : ℝ) ^ 2 + 2 * b.re * (z.1 : ℝ) * (z.2 : ℝ) +
      d.re * (z.2 : ℝ) ^ 2 := by
  simp [originalForm, Complex.add_re, Complex.mul_re, pow_two]

end

private theorem originalGaussian_summable {a b d : ℂ}
    (ha : 0 < a.re) (hpd : 0 < a.re * d.re - b.re ^ 2) :
    Summable <| RankTwoComplex.binaryGaussian a b d := by
  have hd : 0 < d.re := by
    by_contra h
    have hm := mul_nonpos_of_nonneg_of_nonpos ha.le <| le_of_not_gt h
    nlinarith [sq_nonneg b.re]
  let eps := (a.re * d.re - b.re ^ 2) / (a.re + d.re)
  have heps := div_pos hpd <| add_pos ha hd
  have hbound (z : ℤ × ℤ) :
      eps * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤
      (originalForm a b d z).re := by
    rw [originalForm_real]
    dsimp [eps]
    convert real_quadratic_lower (w := -b.re) ha hd (by simpa using hpd)
      (z.1 : ℝ) (z.2 : ℝ) using 1 <;> ring
  exact RankTwoComplex.lattice_gaussian_summable_of_re_bound
    (originalForm a b d) heps hbound |>.congr fun z => rfl

section
variable (a b d : ℂ)

noncomputable def inverseForm (R : ℝ) (z : ℤ × ℤ) : ℂ :=
  (d * (z.1 : ℂ) ^ 2 - 2 * b * (z.1 : ℂ) * (z.2 : ℂ) +
    a * (z.2 : ℂ) ^ 2) / (R : ℂ)

private theorem inverseForm_real {R : ℝ} (hR : R ≠ 0) (z : ℤ × ℤ) :
    (inverseForm a b d R z).re =
      (d.re * (z.1 : ℝ) ^ 2 - 2 * b.re * (z.1 : ℝ) * (z.2 : ℝ) +
        a.re * (z.2 : ℝ) ^ 2) / R := by
  simp [inverseForm, Complex.div_re, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.normSq_apply, pow_two]
  field_simp [hR]

end

section
variable {a b d : ℂ} {R : ℝ}

theorem dualGaussian_inverseForm (ha : a ≠ 0) (hR : R ≠ 0)
    (hdet : a * d - b ^ 2 = (R : ℂ)) (z : ℤ × ℤ) :
    RankTwoComplex.dualGaussian a b d z =
      Complex.exp (-(Real.pi : ℂ) * inverseForm a b d R z) := by
  unfold RankTwoComplex.dualGaussian
  rw [← Complex.exp_add]
  congr 1
  rw [schur_eq_real_det_div ha hdet]
  dsimp [inverseForm]
  have hdet0 : a * d - b ^ 2 ≠ 0 := by rw [hdet]; exact_mod_cast hR
  rw [← hdet]
  field_simp [ha, hdet0] ; ring

variable (ha : 0 < a.re) (hR : 0 < R) (hdet : a * d - b ^ 2 = (R : ℂ))
  (hpd : 0 < a.re * d.re - b.re ^ 2)
include ha hR hdet hpd

private theorem dualGaussian_summable :
    Summable <| RankTwoComplex.dualGaussian a b d := by
  have hd : 0 < d.re := by
    by_contra h
    have hm := mul_nonpos_of_nonneg_of_nonpos ha.le <| le_of_not_gt h
    nlinarith [sq_nonneg b.re]
  let eps := (d.re * a.re - b.re ^ 2) / (d.re + a.re) / R
  have heps : 0 < eps := div_pos (div_pos (by nlinarith [hpd]) <| add_pos hd ha) hR
  have hbound (z : ℤ × ℤ) :
      eps * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤
      (inverseForm a b d R z).re := by
    rw [inverseForm_real a b d hR.ne']
    have hdivide := div_le_div_of_nonneg_right (real_quadratic_lower (u := d.re) (v := a.re) (w := b.re)
      hd ha (by nlinarith [hpd]) (z.1 : ℝ) (z.2 : ℝ)) hR.le
    simpa [eps, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdivide
  exact RankTwoComplex.lattice_gaussian_summable_of_re_bound
    (inverseForm a b d R) heps hbound |>.congr
      fun z => dualGaussian_inverseForm (by intro h; simp [h] at ha) hR.ne' hdet z |>.symm

theorem binary_gaussian_poisson_real_det :
    (∑' z : ℤ × ℤ, RankTwoComplex.binaryGaussian a b d z) =
      1 / (R : ℂ) ^ (1 / 2 : ℂ) *
        ∑' z : ℤ × ℤ, RankTwoComplex.dualGaussian a b d z := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hδ : 0 < (RankTwoComplex.schur a b d).re := by
    rw [schur_eq_real_det_div ha0 hdet]
    simpa [Complex.div_re] using div_pos (mul_pos hR ha) <| Complex.normSq_pos.mpr ha0
  have hO := originalGaussian_summable ha hpd
  have hM := firstGaussian_summable ha hR hdet hpd
  exact Eq.trans (RankTwoComplex.binary_gaussian_poisson ha hδ hO hM <| dualGaussian_summable ha hR hdet hpd) <| by
      rw [schur_eq_real_det_div ha0 hdet,
        SqrtBranch.prefactor_product ha hR]

end

noncomputable def q (a b : ℝ) : ℝ := a ^ 2 - a * b + b ^ 2

section
variable (η a b : ℝ)

noncomputable def A : ℂ :=
  (η : ℂ) + 2 * Complex.I * (b : ℂ) / (q a b : ℂ)

noncomputable def B : ℂ :=
  -(η : ℂ) / 2 - 2 * Complex.I * (a : ℂ) / (q a b : ℂ)

noncomputable def D : ℂ :=
  (η : ℂ) + 2 * Complex.I * ((a-b : ℝ) : ℂ) / (q a b : ℂ)

noncomputable def R : ℝ := 4 / q a b + 3 * η ^ 2 / 4

theorem coefficient_re (_hq : q a b ≠ 0) :
    (A η a b).re = η ∧ (B η a b).re = -η / 2 ∧ (D η a b).re = η := by
  simp [A, B, D, Complex.div_re, Complex.normSq_apply]

theorem oscillatory_determinant (hq : q a b ≠ 0) :
    A η a b * D η a b - B η a b ^ 2 = (R η a b : ℂ) := by
  have hqc : (q a b : ℂ) ≠ 0 := by exact_mod_cast hq
  have hqexpr : (q a b : ℂ) = (a : ℂ) ^ 2 - (a : ℂ) * (b : ℂ) + (b : ℂ) ^ 2 := by
    simp [q]
  rw [show (R η a b : ℂ) = 4 / (q a b : ℂ) + 3 * (η : ℂ) ^ 2 / 4 by
    simp [R]]
  dsimp [A, B, D]
  field_simp [hqc]
  rw [hqexpr]
  ring_nf
  simp [Complex.I_sq]
  ring

end

theorem real_positive_definite {η a b : ℝ} (hη : 0 < η) (hq : q a b ≠ 0) :
    0 < (A η a b).re * (D η a b).re - (B η a b).re ^ 2 := by
  obtain ⟨hA, hB, hD⟩ := coefficient_re η a b hq
  nlinarith [sq_pos_of_pos hη]

end OscSpecial
open Filter

namespace OscSpecial

theorem oscillatory_gaussian_poisson {η a b : ℝ}
    (hη : 0 < η) (hq : 0 < q a b) :
    (∑' z : ℤ × ℤ, RankTwoComplex.binaryGaussian (A η a b) (B η a b) (D η a b) z) =
      1 / (R η a b : ℂ) ^ (1 / 2 : ℂ) *
        ∑' z : ℤ × ℤ,
          RankTwoComplex.dualGaussian (A η a b) (B η a b) (D η a b) z := by
  have hq0 := hq.ne'
  have ha : 0 < (A η a b).re := by
    rw [coefficient_re η a b hq0 |>.1]
    exact hη
  exact binary_gaussian_poisson_real_det ha (by
    unfold R
    positivity)
    (oscillatory_determinant η a b hq0)
    <| real_positive_definite hη hq0

noncomputable def r (η a b : ℝ) : ℝ := 1 + 3 * q a b * η ^ 2 / 16

variable {η a b : ℝ} (hη : 0 < η) (hq : 0 < q a b)
include hη hq

theorem r_pos :
    0 < r η a b := by
  unfold r
  positivity

variable (z : ℤ × ℤ)

private theorem inverseForm_explicit :
    inverseForm (A η a b) (B η a b) (D η a b) (R η a b) z =
      (η : ℂ) * (q a b : ℂ) / (4 * (r η a b : ℂ)) *
        ((z.1 : ℂ) ^ 2 + (z.1 : ℂ) * (z.2 : ℂ) + (z.2 : ℂ) ^ 2) +
      Complex.I / (2 * (r η a b : ℂ)) *
        (((a-b : ℝ) : ℂ) * (z.1 : ℂ) ^ 2 +
          2 * (a : ℂ) * (z.1 : ℂ) * (z.2 : ℂ) +
          (b : ℂ) * (z.2 : ℂ) ^ 2) := by
  have hqc : (q a b : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hrc : (r η a b : ℂ) ≠ 0 := by exact_mod_cast r_pos hη hq |>.ne'
  have hR : 0 < R η a b := by unfold R; positivity
  have hRexpr : (R η a b : ℂ) = 4 * (r η a b : ℂ) / (q a b : ℂ) := by
    simp [R, r]
    field_simp [hqc]
    ring
  dsimp [inverseForm, A, B, D]
  rw [hRexpr]
  field_simp [hqc, hrc]
  push_cast
  ring

theorem dualGaussian_explicit :
    RankTwoComplex.dualGaussian (A η a b) (B η a b) (D η a b) z =
      Complex.exp (-(Real.pi : ℂ) *
        ((η : ℂ) * (q a b : ℂ) / (4 * (r η a b : ℂ)) *
          ((z.1 : ℂ) ^ 2 + (z.1 : ℂ) * (z.2 : ℂ) + (z.2 : ℂ) ^ 2) +
         Complex.I / (2 * (r η a b : ℂ)) *
          (((a-b : ℝ) : ℂ) * (z.1 : ℂ) ^ 2 +
            2 * (a : ℂ) * (z.1 : ℂ) * (z.2 : ℂ) +
            (b : ℂ) * (z.2 : ℂ) ^ 2))) := by
  have hq0 := hq.ne'
  have hA0 : A η a b ≠ 0 := by
    intro h
    have hAr : (A η a b).re = η := coefficient_re η a b hq0 |>.1
    simp [h] at hAr
    linarith
  have hR : 0 < R η a b := by unfold R; positivity
  rw [dualGaussian_inverseForm hA0 hR.ne'
    (oscillatory_determinant η a b hq0) z,
    inverseForm_explicit hη hq z]

end OscSpecial

namespace ActualEisensteinCubic

section
open ConcreteTraceCRT

theorem dual_quadratic_trace_coeff (a b k l : ℤ) :
    (ActualEisensteinCoordinates.coords
      <| ActualEisensteinCoordinates.eval a b *
        ActualEisensteinCoordinates.eval (k+l) k^2).2 =
      (a-b)*k^2+2*a*k*l+b*l^2 := by
  rw [pow_two, ActualEisensteinCoordinates.eval_mul (k+l) k (k+l) k, ActualEisensteinCoordinates.eval_mul, ShortDraftLatticeCount.coords_eval]
  ring

private theorem coords_neg_second (z : O) :
    (ActualEisensteinCoordinates.coords <| -z).2 =
      -(ActualEisensteinCoordinates.coords z).2 := by
  let a := ActualEisensteinCoordinates.coords z |>.1
  let b := ActualEisensteinCoordinates.coords z |>.2
  rw [ActualEisensteinCoordinates.eval_coords z |>.symm]
  rw [show -ActualEisensteinCoordinates.eval a b =
      ActualEisensteinCoordinates.eval (-a) (-b) by
    simp only [ActualEisensteinCoordinates.eval]
    push_cast
    ring, ShortDraftLatticeCount.coords_eval,
    ShortDraftLatticeCount.coords_eval]

theorem breveE_dual_quadratic_real_scale
    (r : ℝ) (a b k l : ℤ) :
    ShortDraftTrace.breveE
      (eisEmbedding (-(ActualEisensteinCoordinates.eval a b *
        ActualEisensteinCoordinates.eval (k+l) k^2)) /
        eisLam / ((4*r : ℝ) : ℂ)) =
      Complex.exp (-(2 * Real.pi * Complex.I *
        (((a-b)*k^2+2*a*k*l+b*l^2 : ℤ) : ℂ)) /
        ((4*r : ℝ) : ℂ)) := by
  rw [breveE_real_trace_of_O]
  have hneg : (ActualEisensteinCoordinates.coords
      <| -(ActualEisensteinCoordinates.eval a b *
        ActualEisensteinCoordinates.eval (k+l) k^2)).2 =
      -((a-b)*k^2+2*a*k*l+b*l^2) := by
    have hp := dual_quadratic_trace_coeff a b k l
    rw [coords_neg_second]
    simpa using congrArg Neg.neg hp
  rw [hneg]
  congr 1
  push_cast
  ring_nf

end

section
open ConcreteTraceCRT

theorem original_abel_gamma_limit (c : O) (hc : c ≠ 0) :
    letI : Finite <| O ⧸ ⟮c⟯ := finite_quotient_span hc
    letI : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
    Tendsto (fun η : ℝ => (η : ℂ) *
      (∑' z : O,
        eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates c hc
          (Ideal.Quotient.mk ⟮c⟯ z ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
          (‖eisEmbedding z‖ ^ 2 : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((2 / (Real.sqrt 3 * ‖eisEmbedding c‖) : ℝ) : ℂ) *
        quadraticGammaO c hc)) := by
  let := finite_quotient_span hc
  let : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
  let a := ActualEisensteinCoordinates.coords c |>.1
  let b := ActualEisensteinCoordinates.coords c |>.2
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc
  let S := ∑ r : O ⧸ ⟮c⟯, ψ (r ^ 2)
  have hq : ((a*a-a*b+b*b : ℤ) : ℝ) = ‖eisEmbedding c‖ ^ 2 := Eq.trans (eisEmbedding_eval_norm_sq a b).symm <| by rw [← ActualEisensteinCoordinates.eval_coords c |>.symm]
  have hnC : (‖eisEmbedding c‖ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt <| norm_pos_iff.mpr <| ConcreteTraceCRT.eisEmbedding_ne_zero hc)
  have hsqrtC : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt <| Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3))
  have hgamma : quadraticGammaO c hc = S / (‖eisEmbedding c‖ : ℂ) := rfl
  convert (original_abel_gauss_limit c hc) using 1
  rw [hgamma, hq]
  push_cast
  field_simp [hnC, hsqrtC]
  rfl

end
open ConcreteTraceCRT

theorem actual_oscillatory_binary_coordinate
    (a b m n : ℤ) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let z : O := ActualEisensteinCoordinates.eval m n
    eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc
        (Ideal.Quotient.mk ⟮c⟯ z ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding z‖ ^ 2 : ℂ)) =
      RankTwoComplex.binaryGaussian
        (OscSpecial.A η (a : ℝ) (b : ℝ))
        (OscSpecial.B η (a : ℝ) (b : ℝ))
        (OscSpecial.D η (a : ℝ) (b : ℝ)) (m,n) := by
  have hqC : ((a*a-a*b+b*b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast coordinate_norm_pos_of_nonzero a b hc |>.ne'
  dsimp only
  rw [actual_oscillatory_gaussian_coordinate a b m n hc η]
  unfold RankTwoComplex.binaryGaussian OscSpecial.A OscSpecial.B
    OscSpecial.D OscSpecial.q
  congr 1
  push_cast
  field_simp [hqC]
  ring

theorem actual_oscillatory_sum_eq_binary
    (a b : ℤ) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) :
    let c : O := ActualEisensteinCoordinates.eval a b
    (∑' z : O,
      eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc
        (Ideal.Quotient.mk ⟮c⟯ z ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding z‖ ^ 2 : ℂ))) =
      ∑' p : ℤ × ℤ,
        RankTwoComplex.binaryGaussian
          (OscSpecial.A η (a : ℝ) (b : ℝ))
          (OscSpecial.B η (a : ℝ) (b : ℝ))
          (OscSpecial.D η (a : ℝ) (b : ℝ)) p := by
  let W := fun z =>
    eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates
        (ActualEisensteinCoordinates.eval a b) hc
      (Ideal.Quotient.mk ⟮ActualEisensteinCoordinates.eval a b⟯ z ^ 2) *
    Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
      (‖eisEmbedding z‖ ^ 2 : ℂ))
  have h := latticeCoordEquiv.symm.tsum_eq W |>.symm
  exact (show (∑' z : O, W z) =
      ∑' p : ℤ × ℤ,
        RankTwoComplex.binaryGaussian
          (OscSpecial.A η (a : ℝ) (b : ℝ))
          (OscSpecial.B η (a : ℝ) (b : ℝ))
          (OscSpecial.D η (a : ℝ) (b : ℝ)) p from by
      calc
        (∑' z : O, W z) = ∑' p : ℤ × ℤ, W (latticeCoordEquiv.symm p) := h
        _ = _ := by
          apply tsum_congr
          intro p
          have hp : latticeCoordEquiv.symm p =
              ActualEisensteinCoordinates.eval p.1 p.2 := rfl
          rw [hp]
          exact actual_oscillatory_binary_coordinate a b p.1 p.2 hc η)

def dualFrequencyEquiv : (ℤ × ℤ) ≃ O where
  toFun p := ActualEisensteinCoordinates.eval (p.1 + p.2) p.1
  invFun y := (ActualEisensteinCoordinates.coords y |>.2,
    (ActualEisensteinCoordinates.coords y).1 -
      (ActualEisensteinCoordinates.coords y).2)
  left_inv p := by
    rcases p with ⟨k,l⟩
    simp only [  ShortDraftLatticeCount.coords_eval]
    ext <;> ring
  right_inv y := by
    change ActualEisensteinCoordinates.eval
      ((ActualEisensteinCoordinates.coords y).2 +
        ((ActualEisensteinCoordinates.coords y).1 -
          (ActualEisensteinCoordinates.coords y).2))
      (ActualEisensteinCoordinates.coords y).2 = y
    convert ActualEisensteinCoordinates.eval_coords y using 1 ; ring_nf

theorem dualFrequencyEquiv_norm_sq (k l : ℤ) :
    ‖eisEmbedding <| dualFrequencyEquiv (k,l)‖ ^ 2 =
      ((k^2+k*l+l^2 : ℤ) : ℝ) := by
  change ‖eisEmbedding <| ActualEisensteinCoordinates.eval (k+l) k‖ ^ 2 = _
  rw [eisEmbedding_eval_norm_sq]
  ring_nf

theorem dualFrequencyEquiv_trace_phase (r : ℝ) (a b k l : ℤ) :
    ShortDraftTrace.breveE
      (eisEmbedding (-(ActualEisensteinCoordinates.eval a b *
        dualFrequencyEquiv (k,l)^2)) /
        eisLam / ((4*r : ℝ) : ℂ)) =
      Complex.exp (-(2 * Real.pi * Complex.I *
        (((a-b)*k^2+2*a*k*l+b*l^2 : ℤ) : ℂ)) /
        ((4*r : ℝ) : ℂ)) := by
  apply breveE_dual_quadratic_real_scale

end ActualEisensteinCubic

namespace GaussianMoment

section
variable (t : ℝ) (z : ℤ × ℤ)

noncomputable def realGauss : ℝ :=
  Real.exp <| -Real.pi * t * RankTwoPoisson.eisQ z

theorem realGauss_nonneg :
    0 ≤ realGauss t z := Real.exp_pos _ |>.le

end

theorem realGauss_summable {t : ℝ} (ht : 0 < t) :
    Summable <| realGauss t := by
  convert RankTwoPoisson.eis_gauss_summable ht |>.norm using 1
  funext z
  dsimp [realGauss, RankTwoPoisson.eisGauss]
  rw [Complex.norm_exp]
  simp

theorem realGauss_cast (t : ℝ) (z : ℤ × ℤ) :
    (realGauss t z : ℂ) = RankTwoEisShift.shifted t 0 0 z := by
  dsimp [realGauss, RankTwoPoisson.eisQ,
    RankTwoEisShift.shifted, RankTwoEisShift.Q]
  simp

theorem real_gaussian_mass :
    Tendsto (fun t : ℝ => t * (∑' z : ℤ × ℤ, realGauss t z))
      (𝓝[>] (0 : ℝ)) <| 𝓝 <| 2 / Real.sqrt 3 := by
  have hRe := Complex.continuous_re.tendsto
    ((2 / Real.sqrt 3 : ℝ) : ℂ) |>.comp <| EisensteinAbelFiber.shifted_gaussian_mass 0 0
  have hsum (t : ℝ) :
      (∑' z : ℤ × ℤ, RankTwoEisShift.shifted t 0 0 z) =
        (((∑' z : ℤ × ℤ, realGauss t z) : ℝ) : ℂ) := Eq.trans (by
            apply tsum_congr
            intro z
            exact realGauss_cast t z |>.symm)
      (Complex.ofReal_tsum <| realGauss t).symm
  have hfun (t : ℝ) :
      t * (∑' z : ℤ × ℤ, realGauss t z) =
        ((t : ℂ) * (∑' z : ℤ × ℤ, RankTwoEisShift.shifted t 0 0 z)).re := by
    rw [hsum]
    norm_cast
  have hEq :
      (fun t : ℝ => t * (∑' z : ℤ × ℤ, realGauss t z)) =
        Complex.re ∘
          (fun t : ℝ => (t : ℂ) *
            (∑' z : ℤ × ℤ, RankTwoEisShift.shifted t 0 0 z)) := by
    funext t
    exact hfun t
  rw [← hEq] at hRe
  exact hRe

end GaussianMoment

namespace ActualEisensteinCubic
open ConcreteTraceCRT

theorem dual_gaussian_is_actual_trace_phase
    (a b k l : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) (hη : 0 < η) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let y : O := dualFrequencyEquiv (k,l)
    let q : ℝ := OscSpecial.q (a : ℝ) (b : ℝ)
    let r : ℝ := OscSpecial.r η (a : ℝ) (b : ℝ)
    RankTwoComplex.dualGaussian
        (OscSpecial.A η (a : ℝ) (b : ℝ))
        (OscSpecial.B η (a : ℝ) (b : ℝ))
        (OscSpecial.D η (a : ℝ) (b : ℝ)) (k,l) =
      Complex.exp (-(Real.pi : ℂ) *
        ((η : ℂ) * (q : ℂ) / (4 * (r : ℂ))) *
        (‖eisEmbedding y‖ ^ 2 : ℂ)) *
      ShortDraftTrace.breveE
        (eisEmbedding (-(c * y^2)) / eisLam / ((4*r : ℝ) : ℂ)) := by
  have hq : 0 < OscSpecial.q (a : ℝ) (b : ℝ) := by
    change 0 < (a : ℝ)^2 - (a : ℝ)*(b : ℝ)+(b : ℝ)^2
    exact_mod_cast (show 0 < a^2-a*b+b^2 by simpa only [pow_two] using (coordinate_norm_pos_of_nonzero a b hc))
  dsimp only
  rw [OscSpecial.dualGaussian_explicit hη hq (k,l),
    dualFrequencyEquiv_trace_phase (OscSpecial.r η (a : ℝ) (b : ℝ)) a b k l]
  rw [show (‖eisEmbedding <| dualFrequencyEquiv (k,l)‖ : ℂ)^2 =
      ((k^2+k*l+l^2 : ℤ) : ℂ) by
    exact_mod_cast dualFrequencyEquiv_norm_sq k l, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem actual_oscillatory_poisson
    (a b : ℤ) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) (hη : 0 < η) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let q : ℝ := OscSpecial.q (a : ℝ) (b : ℝ)
    let r : ℝ := OscSpecial.r η (a : ℝ) (b : ℝ)
    (∑' z : O,
      eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc
        (Ideal.Quotient.mk ⟮c⟯ z ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding z‖ ^ 2 : ℂ))) =
      1 / (OscSpecial.R η (a : ℝ) (b : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ∑' y : O,
          Complex.exp (-(Real.pi : ℂ) *
            ((η : ℂ) * (q : ℂ) / (4 * (r : ℂ))) *
            (‖eisEmbedding y‖ ^ 2 : ℂ)) *
          ShortDraftTrace.breveE
            (eisEmbedding (-(c * y^2)) / eisLam / ((4*r : ℝ) : ℂ)) := by
  have hq : 0 < OscSpecial.q (a : ℝ) (b : ℝ) := by
    change 0 < (a : ℝ)^2 - (a : ℝ)*(b : ℝ)+(b : ℝ)^2
    exact_mod_cast (show 0 < a^2-a*b+b^2 by simpa only [pow_two] using (coordinate_norm_pos_of_nonzero a b hc))
  dsimp only
  rw [actual_oscillatory_sum_eq_binary a b hc η,
    OscSpecial.oscillatory_gaussian_poisson hη hq]
  congr 1
  let W := fun y =>
    Complex.exp (-(Real.pi : ℂ) *
      ((η : ℂ) * (OscSpecial.q (a : ℝ) (b : ℝ) : ℂ) /
        (4 * (OscSpecial.r η (a : ℝ) (b : ℝ) : ℂ))) *
      (‖eisEmbedding y‖ ^ 2 : ℂ)) *
    ShortDraftTrace.breveE
      (eisEmbedding (-(ActualEisensteinCoordinates.eval a b * y^2)) /
        eisLam /
        ((4 * OscSpecial.r η (a : ℝ) (b : ℝ) : ℝ) : ℂ))
  exact Eq.trans (by
      apply tsum_congr
      intro p
      exact dual_gaussian_is_actual_trace_phase a b p.1 p.2 hc η hη)
    <| dualFrequencyEquiv.tsum_eq W

end ActualEisensteinCubic

namespace OscSpecial

section
variable {η a b : ℝ}

private theorem R_eq_four_r_div_q (hq : q a b ≠ 0) :
    R η a b = 4 * r η a b / q a b := by
  unfold R r
  field_simp [hq]
  ring

private theorem sqrt_R_eq (_hη : 0 < η) (hq : 0 < q a b) :
    Real.sqrt (R η a b) = 2 * Real.sqrt (r η a b) / Real.sqrt (q a b) := by
  rw [R_eq_four_r_div_q hq.ne', Real.sqrt_div' (4 * r η a b) hq.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show Real.sqrt (4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]

theorem prefactor_eq_real_sqrt (hη : 0 < η) (hq : 0 < q a b) :
    1 / (R η a b : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (q a b) / (2 * Real.sqrt (r η a b)) : ℝ) : ℂ) := by
  have hR : 0 ≤ R η a b := by unfold R; positivity
  have hqS := Real.sqrt_pos.mpr hq |>.ne'
  have hrS :=
    Real.sqrt_pos.mpr (r_pos hη hq) |>.ne'
  rw [show (R η a b : ℂ) ^ (1 / 2 : ℂ) =
      ((R η a b) ^ᵣ (1 / 2) : ℝ) by
    simpa using Complex.ofReal_cpow hR (1 / 2 : ℝ) |>.symm]
  simp only [Complex.ofReal_div]
  rw [← Real.sqrt_eq_rpow, sqrt_R_eq hη hq]
  simp

end

theorem prefactor_tendsto {a b : ℝ} (hq : 0 < q a b) :
    Tendsto (fun η : ℝ => 1 / (R η a b : ℂ) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ))
      <| 𝓝 ((Real.sqrt (q a b) / 2 : ℝ) : ℂ) := by
  have hrcont : Continuous (r · a b) := by
    unfold r
    fun_prop
  have hr : Tendsto (r · a b) (𝓝[>] (0 : ℝ)) <| 𝓝 (1 : ℝ) := by
    simpa [r] using hrcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun η : ℝ => Real.sqrt (q a b) /
      (2 * Real.sqrt (r η a b))) (𝓝[>] (0 : ℝ))
      <| 𝓝 <| Real.sqrt (q a b) / 2 := by
    convert tendsto_const_nhds.div (tendsto_const_nhds.mul <| by
      simpa only [Function.comp_def, Real.sqrt_one] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hr)
      (by norm_num : (2 : ℝ) * 1 ≠ 0) using 1 ; simp
  have hc :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hd
  have heq : (fun η : ℝ => 1 / (R η a b : ℂ) ^ (1 / 2 : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun η : ℝ => ((Real.sqrt (q a b) / (2 * Real.sqrt (r η a b)) : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact prefactor_eq_real_sqrt hη hq
  exact hc.congr' heq.symm

end OscSpecial

namespace GaussianMoment

private theorem eisQ_nonneg (z : ℤ × ℤ) : 0 ≤ RankTwoPoisson.eisQ z := by
  have h := RankTwoPoisson.eisQ_lower z
  nlinarith [sq_nonneg (z.1 : ℝ), sq_nonneg (z.2 : ℝ)]

section
variable {t : ℝ} (ht : 0 < t)
include ht

private theorem moment_term_bound (z : ℤ × ℤ) :
    RankTwoPoisson.eisQ z * realGauss t z ≤
      2 / (Real.pi * t) * realGauss (t / 2) z := by
  convert (gaussian_moment_term_bound (RankTwoPoisson.eisQ z) (Real.pi * t)
    (eisQ_nonneg z) <| mul_pos Real.pi_pos ht) using 1 <;> dsimp [realGauss] <;> ring_nf

private theorem moment_summable :
    Summable fun z : ℤ × ℤ => RankTwoPoisson.eisQ z * realGauss t z := by
  exact realGauss_summable (t := t / 2) (half_pos ht) |>.mul_left _ |>.of_nonneg_of_le
    (fun z => mul_nonneg (eisQ_nonneg z) <| realGauss_nonneg t z)
    <| moment_term_bound ht

private theorem moment_tsum_bound :
    (∑' z : ℤ × ℤ, RankTwoPoisson.eisQ z * realGauss t z) ≤
      2 / (Real.pi * t) *
        (∑' z : ℤ × ℤ, realGauss (t / 2) z) := by
  have h := Summable.tsum_le_tsum (moment_term_bound ht)
    (moment_summable ht) <| realGauss_summable (t := t / 2) (half_pos ht) |>.mul_left _
  simpa only [tsum_mul_left] using h

end

private theorem moment_tsum_nonneg (t : ℝ) :
    0 ≤ (∑' z : ℤ × ℤ, RankTwoPoisson.eisQ z * realGauss t z) := tsum_nonneg fun z => mul_nonneg (eisQ_nonneg z) <| realGauss_nonneg t z

private theorem half_tendsto_within :
    Tendsto (· / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (fun t : ℝ => t / 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact half_pos ht

private theorem t_tendsto_zero :
    Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) <| 𝓝 (0 : ℝ) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem scaled_half_mass_tendsto :
    Tendsto
      (fun t : ℝ => t / 2 *
        (∑' z : ℤ × ℤ, realGauss (t / 2) z))
      (𝓝[>] (0 : ℝ)) <| 𝓝 <| 2 / Real.sqrt 3 := real_gaussian_mass.comp half_tendsto_within

theorem scaled_moment_vanishes :
    Tendsto
      (fun t : ℝ => t ^ 3 *
        (∑' z : ℤ × ℤ, RankTwoPoisson.eisQ z * realGauss t z))
      (𝓝[>] (0 : ℝ)) <| 𝓝 (0 : ℝ) := by
  have hright : Tendsto
      (fun t : ℝ => 4 / Real.pi * t *
        (t / 2 * (∑' z : ℤ × ℤ, realGauss (t / 2) z)))
      (𝓝[>] (0 : ℝ)) <| 𝓝 (0 : ℝ) := by
    simpa only [zero_mul, mul_zero, Function.comp_def, mul_assoc] using (t_tendsto_zero.mul scaled_half_mass_tendsto |>.const_mul <| 4 / Real.pi)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (pow_nonneg ht.le _) <| moment_tsum_nonneg t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have h := moment_tsum_bound ht
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht.le _
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left h ht3) <| by
        field_simp [ht.ne']
        ring

end GaussianMoment

end OAI
