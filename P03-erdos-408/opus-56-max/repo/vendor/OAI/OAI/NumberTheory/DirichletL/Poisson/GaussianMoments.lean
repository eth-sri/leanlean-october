module

public import OAI.NumberTheory.DirichletL.GaussSum.GaussianFiberMass

@[expose] public noncomputable section

namespace OAI

open Complex

namespace GaussianMoment

theorem x_exp_neg_le (x) (_hx : 0 ≤ x) :
    x * Real.exp (-x) ≤ 2 * Real.exp (-(x / 2)) := by
  have hmul := mul_le_mul_of_nonneg_right (show x / 2 ≤ Real.exp (x / 2) by
      linarith [Real.add_one_le_exp (x / 2)]) (Real.exp_pos (-x)).le
  calc
    _ = 2 * (x / 2 * Real.exp (-x)) := by ring
    _ ≤ 2 * (Real.exp (x / 2) * Real.exp (-x)) := by
      gcongr
    _ = 2 * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf

theorem gaussian_moment_term_bound (q t) (hq : 0 ≤ q) (ht : 0 < t) :
    q * Real.exp (-t * q) ≤
      2 / t * Real.exp (-(t * q / 2)) := by
  calc
    _ =
        _ := by
          field_simp
    _ ≤ _ :=
      div_le_div_of_nonneg_right (x_exp_neg_le (t * q) (mul_nonneg ht.le hq)) ht.le
    _ = _ := by ring

end GaussianMoment

namespace ActualEisensteinCubic

section

open ShortDraftLatticeCount

theorem rational_qNat (r : ℕ) (hr : r ≠ 0) :
    qNat (r : O) = r ^ 2 := by
  calc
    _ = _ :=
      qNat_eq_absNorm_span _
    _ = _ := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = _ := rational_modulus_card r hr

theorem rational_qNat_eq_one_iff (x : O) : qNat x = 1 ↔ IsUnit x := by
  rw [qNat_eq_absNorm_span, Ideal.absNorm_eq_one_iff,
    Ideal.span_singleton_eq_top]

theorem rational_prime_factor_cases (r : ℕ) (hr : r.Prime) :
    (Ideal.span {(r : O)} : Ideal O).IsMaximal ∨
    ∃ a b : O, a ≠ 0 ∧ b ≠ 0 ∧ r = a * b ∧
      qNat a = r ∧ qNat b = r ∧
      (Ideal.span {a} : Ideal O).IsMaximal ∧
      (Ideal.span {b} : Ideal O).IsMaximal := by
  rcases irreducible_or_factor (by
      rw [← rational_qNat_eq_one_iff, rational_qNat r hr.ne_zero]
      nlinarith [hr.two_le]) with hirr | ⟨a, b, hna, hnb, hab⟩
  · left
    exact PrincipalIdealRing.isMaximal_of_irreducible hirr
  · right
    obtain ⟨hqa, hqb⟩ := (hr.mul_eq_prime_sq_iff (by
        intro h
        exact hna ((rational_qNat_eq_one_iff a).mp h)) (by
        intro h
        exact hnb ((rational_qNat_eq_one_iff b).mp h))).mp (by rw [← qNat_mul, ← hab, rational_qNat r hr.ne_zero])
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
    exact ⟨a, b, ha0, hb0, hab, hqa, hqb,
      PrincipalIdealRing.isMaximal_of_irreducible (show Prime a by
          apply Ideal.prime_of_irreducible_absNorm_span ha0
          rwa [← qNat_eq_absNorm_span, hqa]).irreducible,
      PrincipalIdealRing.isMaximal_of_irreducible (show Prime b by
          apply Ideal.prime_of_irreducible_absNorm_span hb0
          rwa [← qNat_eq_absNorm_span, hqb]).irreducible⟩

theorem maximal_ideal_eq_span_of_mem
    (Q) (hQ : Q.IsMaximal) (a)
    (ha : (Ideal.span {a} : Ideal O).IsMaximal) (hamem : a ∈ Q) :
    Q = Ideal.span {a} := (ha.eq_of_le hQ.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hamem)).symm

theorem rational_prime_ideal_cover (r) (hr : r.Prime) :
    ∃ a b : O, a ≠ 0 ∧ b ≠ 0 ∧
      r ≤ qNat a ∧ r ≤ qNat b ∧
      ∀ (Q : Ideal O), Q.IsMaximal → (r : O) ∈ Q →
        Q = Ideal.span {a} ∨ Q = Ideal.span {b} := by
  rcases rational_prime_factor_cases r hr with hmax |
      ⟨a, b, ha0, hb0, hab, hqa, hqb, hma, hmb⟩
  · have hr0 : (r : O) ≠ 0 := by exact_mod_cast hr.ne_zero
    have hq : qNat (r : O) = r ^ 2 := rational_qNat r hr.ne_zero
    have hrle : r ≤ r ^ 2 := by nlinarith
    refine ⟨(r : O), (r : O), hr0, hr0, ?_, ?_, ?_⟩
    · omega
    · omega
    grind [maximal_ideal_eq_span_of_mem]
  · refine ⟨a, b, ha0, hb0, ?_, ?_, ?_⟩
    · omega
    · omega
    · intro Q hQ hrQ
      rw [hab] at hrQ
      rcases hQ.isPrime.mem_or_mem hrQ with haQ | hbQ
      · exact Or.inl (maximal_ideal_eq_span_of_mem Q hQ a hma haQ)
      · exact Or.inr (maximal_ideal_eq_span_of_mem Q hQ b hmb hbQ)

end

end ActualEisensteinCubic

namespace OscSpecial

private theorem real_quadratic_lower {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (_hdet : 0 < u * v - w ^ 2)
    (x y : ℝ) :
    (u * v - w ^ 2) / (u + v) * (x ^ 2 + y ^ 2) ≤
      u * x ^ 2 - 2 * w * x * y + v * y ^ 2 := by
  have hsq := add_nonneg (sq_nonneg (u * x - w * y))
    (sq_nonneg (w * x - v * y))
  have h : (u * v - w ^ 2) * (x ^ 2 + y ^ 2) / (u + v) ≤
      u * x ^ 2 - 2 * w * x * y + v * y ^ 2 :=
    (div_le_iff₀ (add_pos hu hv)).2 (by linarith)
  grind

private theorem schur_eq_real_det_div {a b d } {R : ℝ}
    (ha : a ≠ 0) (hdet : a * d - b ^ 2 = (R : ℂ)) :
    RankTwoComplex.schur a b d = (R : ℂ) / a := by
  unfold RankTwoComplex.schur
  grind

section
variable (a b d : ℂ)

section
variable (z : ℤ × ℤ)

private noncomputable def middleForm  :=
  a⁻¹ * z.1 ^ 2 -
    2 * (Complex.I * b / a) * z.1 * z.2 +
    RankTwoComplex.schur a b d * z.2 ^ 2

private theorem middleForm_real :
    (middleForm a b d z).re =
      (a⁻¹).re * z.1 ^ 2 -
      2 * (Complex.I * b / a).re * z.1 * z.2 +
      (RankTwoComplex.schur a b d).re * z.2 ^ 2 := by
  simp [middleForm, Complex.add_re, Complex.sub_re, Complex.mul_re, pow_two]

private noncomputable def originalForm  :=
  a * z.1 ^ 2 + 2 * b * z.1 * z.2 + d * z.2 ^ 2

private theorem originalForm_real :
    (originalForm a b d z).re =
      a.re * z.1 ^ 2 + 2 * b.re * z.1 * z.2 +
      d.re * z.2 ^ 2 := by
  simp [originalForm, Complex.add_re, Complex.mul_re, pow_two]

end

noncomputable def inverseForm (R : ℝ) (z : ℤ × ℤ)  :=
  (d * z.1 ^ 2 - 2 * b * z.1 * z.2 +
    a * z.2 ^ 2) / R

private theorem inverseForm_real {R } (hR : R ≠ 0) (z) :
    (inverseForm a b d R z).re =
      (d.re * z.1 ^ 2 - 2 * b.re * z.1 * z.2 +
        a.re * z.2 ^ 2) / R := by
  simp [inverseForm, Complex.div_re, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.normSq_apply, pow_two]
  grind

end

section
variable {a b d : ℂ} {R : ℝ}

theorem dualGaussian_inverseForm
    (ha : a ≠ 0) (hR : R ≠ 0)
    (hdet : a * d - b ^ 2 = R) (z) :
    RankTwoComplex.dualGaussian a b d z =
      Complex.exp (- Real.pi * inverseForm a b d R z) := by
  unfold RankTwoComplex.dualGaussian
  rw [← Complex.exp_add]
  congr 1
  rw [schur_eq_real_det_div ha hdet]
  dsimp [inverseForm]
  have hdet0 : a * d - b ^ 2 ≠ 0 := by rw [hdet]; exact_mod_cast hR
  grind

theorem binary_gaussian_poisson_real_det
    (ha : 0 < a.re) (hR : 0 < R)
    (hdet : a * d - b ^ 2 = R)
    (hpd : 0 < a.re * d.re - b.re ^ 2) :
    ∑' z : ℤ × ℤ, RankTwoComplex.binaryGaussian a b d z =
      1 / R ^ (1 / 2 : ℂ) *
        ∑' z : ℤ × ℤ, RankTwoComplex.dualGaussian a b d z := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  calc
    _ =
      _ :=
      by
          have hδ : 0 < (OAI.RankTwoComplex.schur a b d).re := (by
                rw [schur_eq_real_det_div ha0 hdet]
                simpa [Complex.div_re] using div_pos (mul_pos hR ha) (Complex.normSq_pos.mpr ha0))
          have hO := (by
              have hd : 0 < d.re := by
                nlinarith
              let eps : ℝ := (a.re * d.re - b.re ^ 2) / (a.re + d.re)
              have heps : 0 < eps := by positivity
              have hbound (z : ℤ × ℤ) :
                  eps * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤
                  (originalForm a b d z).re := by
                rw [originalForm_real]
                convert real_quadratic_lower (w := -b.re) ha hd (by simpa using hpd)
                  z.1 (z.2 : ℝ) using 1 <;> ring
              exact (RankTwoComplex.lattice_gaussian_summable_of_re_bound
                (originalForm a b d) heps hbound).congr (fun z => by rfl))
          have hM := by
              have ha0 : a ≠ 0 := by
                intro h
                simp [h] at ha
              have hN : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha0
              let u : ℝ := a.re / Complex.normSq a
              let v : ℝ := R * a.re / Complex.normSq a
              let w : ℝ := (b.re * a.im - b.im * a.re) / Complex.normSq a
              have hu : 0 < u := div_pos ha hN
              have hv : 0 < v := by positivity
              have hq : 0 < u * v - w ^ 2 := by
                rw [show a.re / Complex.normSq a * (R * a.re / Complex.normSq a) - ((b.re * a.im - b.im * a.re) / Complex.normSq a) ^ 2 = (a.re * d.re - b.re ^ 2) / Complex.normSq a by
                    have hN : Complex.normSq a ≠ 0 := (Complex.normSq_pos.mpr ha0).ne'
                    obtain ⟨hr, hi⟩ := show a.re * d.re - a.im * d.im - b.re ^ 2 + b.im ^ 2 = R ∧ a.re * d.im + a.im * d.re - 2 * b.re * b.im = 0 by
                        constructor
                        · have h := congrArg Complex.re hdet
                          simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re] at h
                          have hb : (b ^ 2).re = b.re ^ 2 - b.im ^ 2 := by
                            rw [pow_two, Complex.mul_re]
                            ring
                          grind
                        · have h := congrArg Complex.im hdet
                          simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im] at h
                          have hb : (b ^ 2).im = 2 * b.re * b.im := by
                            rw [pow_two, Complex.mul_im]
                            ring
                          grind
                    have hid :
                        R * a.re ^ 2 - (b.re * a.im - b.im * a.re) ^ 2 =
                        (a.re ^ 2 + a.im ^ 2) * (a.re * d.re - b.re ^ 2) -
                          a.im * a.re * (a.re * d.im + a.im * d.re - 2 * b.re * b.im) := by
                      grind
                    rw [hi, mul_zero, sub_zero] at hid
                    simp only [Complex.normSq_apply] at hN ⊢
                    grind]
                positivity
              let eps : ℝ := (u * v - w ^ 2) / (u + v)
              have hcoeff := show (a⁻¹).re = a.re / Complex.normSq a ∧ (RankTwoComplex.schur a b d).re = R * a.re / Complex.normSq a ∧ (Complex.I * b / a).re = (b.re * a.im - b.im * a.re) / Complex.normSq a by
                  constructor
                  · exact Complex.inv_re a
                  constructor
                  · rw [schur_eq_real_det_div ha0 hdet]
                    simp [Complex.div_re]
                  · rw [Complex.div_re]
                    simp [Complex.mul_re, Complex.mul_im]
                    ring
              have hbound (z : ℤ × ℤ) :
                  eps * (z.1 ^ 2 + z.2 ^ 2) ≤
                  (middleForm a b d z).re := by
                grind [middleForm_real, real_quadratic_lower]
              exact (RankTwoComplex.lattice_gaussian_summable_of_re_bound
                (middleForm a b d) (by positivity) hbound).congr (fun z => (show RankTwoComplex.firstGaussian a b d z = Complex.exp (-(Real.pi : ℂ) * middleForm a b d z) by
                    simp only [RankTwoComplex.firstGaussian, middleForm]
                    rw [← Complex.exp_add]
                    ring).symm)
          have hD := (by
              have hd : 0 < d.re := by
                nlinarith
              let eps : ℝ := (d.re * a.re - b.re ^ 2) / (d.re + a.re) / R
              have hbound (z : ℤ × ℤ) :
                  eps * (z.1 ^ 2 + (z.2 : ℝ) ^ 2) ≤
                  (inverseForm a b d R z).re := by
                rw [inverseForm_real a b d hR.ne']
                have hdivide := div_le_div_of_nonneg_right (real_quadratic_lower   (w := b.re)
                      hd ha (by nlinarith [hpd]) z.1 z.2) hR.le
                grind
              exact (RankTwoComplex.lattice_gaussian_summable_of_re_bound
                (inverseForm a b d R) (div_pos (div_pos (by nlinarith) (add_pos hd ha)) hR) hbound).congr
                  (fun z => (dualGaussian_inverseForm (by
                      intro h
                      simp [h] at ha) hR.ne' hdet z).symm))
          have hOcomm :
              ∑' n : ℤ, ∑' m : ℤ, OAI.RankTwoComplex.binaryGaussian a b d (m,n) =
                ∑' m : ℤ, ∑' n : ℤ, OAI.RankTwoComplex.binaryGaussian a b d (m,n) :=
            (show Summable (Function.uncurry (fun m n : ℤ => OAI.RankTwoComplex.binaryGaussian a b d (m,n)))
              from hO).tsum_comm
          have hMcomm :
              ∑' n : ℤ, ∑' k : ℤ, OAI.RankTwoComplex.firstGaussian a b d (k,n) =
                ∑' k : ℤ, ∑' n : ℤ, OAI.RankTwoComplex.firstGaussian a b d (k,n) :=
            (show Summable (Function.uncurry (fun k n => OAI.RankTwoComplex.firstGaussian a b d (k,n)))
              from hM).tsum_comm
          calc
            _ =
                _ := hO.tsum_prod
            _ = _ := hOcomm.symm
            _ = _ := by
              apply tsum_congr
              intro n
              let C : ℂ := Complex.exp (-Real.pi * d * n ^ 2)
              let B : ℂ := -(b * n)
              let F : ℤ → ℂ := fun m => Complex.exp
                (-Real.pi * a * m ^ 2 + 2 * Real.pi * B * m)
              let H : ℤ → ℂ := fun k => Complex.exp
                (-Real.pi / a * (k + Complex.I * B) ^ 2)
              have hpoisson : ∑' m : ℤ, F m =
                  1 / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, H k :=
                Complex.tsum_exp_neg_quadratic ha B
              calc
                _ = _ := show ∑' m : ℤ, OAI.RankTwoComplex.binaryGaussian a b d (m,n) = C * ∑' m : ℤ, F m by
                    rw [← tsum_mul_left]
                    apply tsum_congr
                    intro m
                    dsimp [OAI.RankTwoComplex.binaryGaussian]
                    rw [← Complex.exp_add]
                    congr 1
                    ring
                _ = C * (1 / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, H k) := by grind
                _ = 1 / a ^ (1 / 2 : ℂ) * (C * ∑' k : ℤ, H k) := by ring
                _ = 1 / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, OAI.RankTwoComplex.firstGaussian a b d (k,n) := by
                  congr 1
                  rw [← tsum_mul_left]
                  apply tsum_congr
                  intro k
                  have ha : a ≠ 0 := (by
                        intro h
                        simp [h] at ha)
                  rw [← Complex.exp_add, show -(Real.pi : ℂ) * d * (n : ℂ) ^ 2 + -(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * -(b * (n : ℂ))) ^ 2 = -(Real.pi : ℂ) / a * (k : ℂ) ^ 2 + (-(Real.pi : ℂ) * OAI.RankTwoComplex.schur a b d * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (Complex.I * b / a * (k : ℂ)) * (n : ℂ)) by
                      dsimp [OAI.RankTwoComplex.schur]
                      field_simp [ha]
                      ring_nf
                      simp, Complex.exp_add]
                  rfl
            _ = _ := tsum_mul_left
            _ = 1 / a ^ (1 / 2 : ℂ) *
                  ∑' k : ℤ, ∑' n : ℤ, OAI.RankTwoComplex.firstGaussian a b d (k,n) := by
              grind
            _ = 1 / a ^ (1 / 2 : ℂ) *
                  ∑' k : ℤ, 1 / OAI.RankTwoComplex.schur a b d ^ (1 / 2 : ℂ) *
                    ∑' l : ℤ, OAI.RankTwoComplex.dualGaussian a b d (k,l) := by
              congr 1
              apply tsum_congr
              intro k
              let A : ℂ := OAI.RankTwoComplex.schur a b d
              let B : ℂ := Complex.I * b / a * k
              let C : ℂ := Complex.exp (-Real.pi / a * k ^ 2)
              let F : ℤ → ℂ := fun n => Complex.exp
                (-Real.pi * A * n ^ 2 + 2 * Real.pi * B * n)
              let H : ℤ → ℂ := fun l => Complex.exp
                (-Real.pi / A * (l + Complex.I * B) ^ 2)
              have hsplit : ∑' n : ℤ, OAI.RankTwoComplex.firstGaussian a b d (k,n) = C * ∑' n : ℤ, F n := by
                rw [← tsum_mul_left]
                apply tsum_congr
                intro n
                rfl
              have hpoisson : ∑' n : ℤ, F n =
                  1 / A ^ (1 / 2 : ℂ) * ∑' l : ℤ, H l :=
                Complex.tsum_exp_neg_quadratic hδ B
              have hterm (l : ℤ) : C * H l = OAI.RankTwoComplex.dualGaussian a b d (k,l) := by
                have hb : Complex.I * B = -(b / a * k) := by
                  dsimp [B]
                  field_simp
                  ring_nf
                  simp
                dsimp [H, OAI.RankTwoComplex.dualGaussian, C, A]
                grind
              calc
                ∑' n : ℤ, OAI.RankTwoComplex.firstGaussian a b d (k,n) = C * ∑' n : ℤ, F n := hsplit
                _ = C * (1 / A ^ (1 / 2 : ℂ) * ∑' l : ℤ, H l) := by grind
                _ = 1 / A ^ (1 / 2 : ℂ) * (C * ∑' l : ℤ, H l) := by ring
                _ = 1 / OAI.RankTwoComplex.schur a b d ^ (1 / 2 : ℂ) *
                      ∑' l : ℤ, OAI.RankTwoComplex.dualGaussian a b d (k,l) := by
                  change 1 / A ^ (1 / 2 : ℂ) * (C * ∑' l : ℤ, H l) =
                    1 / A ^ (1 / 2 : ℂ) * ∑' l : ℤ, OAI.RankTwoComplex.dualGaussian a b d (k,l)
                  congr 1
                  rw [← tsum_mul_left]
                  exact tsum_congr hterm
            _ = 1 / a ^ (1 / 2 : ℂ) *
                  (1 / OAI.RankTwoComplex.schur a b d ^ (1 / 2 : ℂ)) *
                  ∑' k : ℤ, ∑' l : ℤ, OAI.RankTwoComplex.dualGaussian a b d (k,l) := by
              rw [tsum_mul_left]
              ring
            _ = 1 / a ^ (1 / 2 : ℂ) *
                  (1 / OAI.RankTwoComplex.schur a b d ^ (1 / 2 : ℂ)) *
                  ∑' z : ℤ × ℤ, OAI.RankTwoComplex.dualGaussian a b d z := by
              rw [hD.tsum_prod]
    _ = _ := by
      rw [schur_eq_real_det_div ha0 hdet,
        SqrtBranch.prefactor_product ha hR]

end

noncomputable def q (a b : ℝ)  := a ^ 2 - a * b + b ^ 2

variable (η a b : ℝ)

noncomputable def A  :=
  η + 2 * Complex.I * b / q a b

noncomputable def B  :=
  - η / 2 - 2 * Complex.I * a / q a b

noncomputable def D  :=
  η + 2 * Complex.I * (a-b : ℝ) / q a b

noncomputable def R  := 4 / q a b + 3 * η ^ 2 / 4

theorem coefficient_re (_hq : q a b ≠ 0) :
    (A η a b).re = η ∧ (B η a b).re = -η / 2 ∧ (D η a b).re = η := by
  simp [A, B, D, Complex.div_re, Complex.normSq_apply]

theorem oscillatory_determinant (hq : q a b ≠ 0) :
    A η a b * D η a b - B η a b ^ 2 = R η a b := by
  rw [show (R η a b : ℂ) = 4 / q a b + 3 * η ^ 2 / 4 by simp [R]]
  dsimp [A, B, D]
  field_simp [by exact_mod_cast hq]
  rw [show q a b = a ^ 2 - a * b + b ^ 2 by simp [q]]
  ring_nf
  simp [Complex.I_sq]
  ring
