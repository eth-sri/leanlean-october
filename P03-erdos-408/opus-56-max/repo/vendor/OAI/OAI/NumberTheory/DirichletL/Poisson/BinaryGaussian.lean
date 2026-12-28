module

public import OAI.NumberTheory.DirichletL.GaussSum.QuadraticNormalization

@[expose] public noncomputable section

namespace OAI

open Complex

namespace RankTwoComplex

theorem lattice_gaussian_summable_of_re_bound (F : ℤ × ℤ → ℂ)
    {eps } (heps : 0 < eps)
    (hbound : ∀ z,
      eps * ((z.1 : ℝ) ^ 2 + z.2 ^ 2) ≤ (F z).re) :
    Summable (fun z : ℤ × ℤ => Complex.exp (-(Real.pi : ℂ) * F z)) := by
  have h1 := RankTwoPoisson.real_gauss_summable heps
  have hmaj : Summable (fun z : ℤ × ℤ =>
      Real.exp (-Real.pi * eps * (z.1 : ℝ) ^ 2) *
      Real.exp (-Real.pi * eps * (z.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine hmaj.of_norm_bounded ?_
  intro z
  have hb := hbound z
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hm := mul_le_mul_of_nonneg_left hb hpi
  simpa only [Complex.norm_exp, Real.exp_add] using
    Real.exp_le_exp.mpr (show (-Real.pi * F z).re ≤ -Real.pi * eps * z.1 ^ 2 + -Real.pi * eps * z.2 ^ 2 by
        simp [Complex.mul_re] at *
        linarith)

variable (a b d : ℂ)

noncomputable def schur  := d - b ^ 2 / a

variable (z : ℤ × ℤ)

noncomputable def binaryGaussian  :=
  Complex.exp (- Real.pi *
    (a * z.1 ^ 2 + 2 * b * z.1 * z.2 + d * z.2 ^ 2))

noncomputable def firstGaussian  :=
  Complex.exp (- Real.pi / a * z.1 ^ 2) *
    Complex.exp (- Real.pi * schur a b d * z.2 ^ 2 +
      2 * Real.pi * (Complex.I * b / a * z.1) * z.2)

noncomputable def dualGaussian  :=
  Complex.exp (- Real.pi / a * z.1 ^ 2) *
    Complex.exp (- Real.pi / schur a b d *
      (z.2 - b / a * z.1) ^ 2)

end RankTwoComplex

namespace GaussianShiftedPartition

open ActualEisensteinCubic ConcreteTraceCRT ConcreteBreveE

variable (c : O)

section
variable (r : O ⧸ Ideal.span {c})

noncomputable def representative  :=
  Classical.choose (Ideal.Quotient.mk_surjective r)

theorem representative_spec :
    Ideal.Quotient.mk (Ideal.span {c}) (representative c r) = r :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective r)

end

theorem actual_quadratic_shifted_partition (hc : c ≠ 0)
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
          ∑' w : O, W (representative c r + c*w) := by
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  rw [GaussianAbelPartition.actual_quadratic_gaussian_partition c hc W hsum]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  exact GaussianFiberEquiv.fiber_tsum c hc r
    (representative c r) (representative_spec c r) W

end GaussianShiftedPartition

namespace RankTwoAffine

open RankTwoComplex

section
variable (a b d u v : ℂ) (z : ℤ × ℤ)

noncomputable def binaryGaussian  :=
  Complex.exp (- Real.pi *
    (a * z.1 ^ 2 + 2 * b * z.1 * z.2 + d * z.2 ^ 2) +
    2 * Real.pi * (u * z.1 + v * z.2))

noncomputable def firstGaussian  :=
  Complex.exp (- Real.pi / a * (z.1 + Complex.I * u) ^ 2) *
    Complex.exp (- Real.pi * schur a b d * z.2 ^ 2 +
      2 * Real.pi *
        (v + Complex.I * b / a * (z.1 + Complex.I * u)) * z.2)

noncomputable def dualGaussian  :=
  Complex.exp (- Real.pi / a * (z.1 + Complex.I * u) ^ 2) *
    Complex.exp (- Real.pi / schur a b d *
      (z.2 + Complex.I *
        (v + Complex.I * b / a * (z.1 + Complex.I * u))) ^ 2)

end

theorem affine_gaussian_poisson {a b d u v }
    (ha : 0 < a.re) (hδ : 0 < (schur a b d).re)
    (hO : Summable (binaryGaussian a b d u v))
    (hM : Summable (firstGaussian a b d u v))
    (hD : Summable (dualGaussian a b d u v)) :
    ∑' z : ℤ × ℤ, binaryGaussian a b d u v z =
      1 / a ^ (1 / 2 : ℂ) *
        (1 / schur a b d ^ (1 / 2 : ℂ)) *
        ∑' z : ℤ × ℤ, dualGaussian a b d u v z := by
  have hOcomm :
      ∑' n : ℤ, ∑' m : ℤ, binaryGaussian a b d u v (m,n) =
        ∑' m : ℤ, ∑' n : ℤ, binaryGaussian a b d u v (m,n) :=
    (show Summable (Function.uncurry (fun m n : ℤ => binaryGaussian a b d u v (m,n)))
      from hO).tsum_comm
  have hMcomm :
      ∑' n : ℤ, ∑' k : ℤ, firstGaussian a b d u v (k,n) =
        ∑' k : ℤ, ∑' n : ℤ, firstGaussian a b d u v (k,n) :=
    (show Summable (Function.uncurry (fun k n => firstGaussian a b d u v (k,n)))
      from hM).tsum_comm
  calc
    _ =
        _ := hO.tsum_prod
    _ = _ := hOcomm.symm
    _ = _ := by
      apply tsum_congr
      intro n
      let C : ℂ := Complex.exp (-Real.pi * d * n ^ 2 +
        2 * Real.pi * v * n)
      let B : ℂ := u - b * n
      let F : ℤ → ℂ := fun m => Complex.exp
        (-Real.pi * a * m ^ 2 + 2 * Real.pi * B * m)
      let H : ℤ → ℂ := fun k => Complex.exp
        (-Real.pi / a * (k + Complex.I * B) ^ 2)
      have hpoisson : ∑' m : ℤ, F m =
          1 / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, H k :=
        Complex.tsum_exp_neg_quadratic ha B
      calc
        _ = _ := show ∑' m : ℤ, binaryGaussian a b d u v (m,n) = C * ∑' m : ℤ, F m by
            rw [← tsum_mul_left]
            apply tsum_congr
            intro m
            dsimp [binaryGaussian]
            rw [← Complex.exp_add]
            congr 1
            ring
        _ = C * (1 / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, H k) := by grind
        _ = 1 / a ^ (1 / 2 : ℂ) * (C * ∑' k : ℤ, H k) := by ring
        _ = 1 / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, firstGaussian a b d u v (k,n) := by
          congr 1
          rw [← tsum_mul_left]
          apply tsum_congr
          intro k
          have ha : a ≠ 0 := (by
                intro h
                simp [h] at ha)
          rw [← Complex.exp_add, show -(Real.pi : ℂ) * d * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * v * (n : ℂ) + -(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * (u - b * (n : ℂ))) ^ 2 = -(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * u) ^ 2 + (-(Real.pi : ℂ) * schur a b d * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (v + Complex.I * b / a * ((k : ℂ) + Complex.I * u)) * (n : ℂ)) by
              dsimp [schur]
              field_simp [ha]
              ring_nf
              simp, Complex.exp_add]
          rfl
    _ = _ := tsum_mul_left
    _ = 1 / a ^ (1 / 2 : ℂ) *
          ∑' k : ℤ, ∑' n : ℤ, firstGaussian a b d u v (k,n) := by
      grind
    _ = 1 / a ^ (1 / 2 : ℂ) *
          ∑' k : ℤ, 1 / schur a b d ^ (1 / 2 : ℂ) *
            ∑' l : ℤ, dualGaussian a b d u v (k,l) := by
      congr 1
      apply tsum_congr
      intro k
      let A : ℂ := schur a b d
      let B : ℂ := v + Complex.I * b / a * (k + Complex.I * u)
      let C : ℂ := Complex.exp (-Real.pi / a * (k + Complex.I * u) ^ 2)
      let F : ℤ → ℂ := fun n => Complex.exp
        (-Real.pi * A * n ^ 2 + 2 * Real.pi * B * n)
      let H : ℤ → ℂ := fun l => Complex.exp
        (-Real.pi / A * (l + Complex.I * B) ^ 2)
      have hpoisson : ∑' n : ℤ, F n =
          1 / A ^ (1 / 2 : ℂ) * ∑' l : ℤ, H l :=
        Complex.tsum_exp_neg_quadratic hδ B
      calc
        _ = _ := show ∑' n : ℤ, firstGaussian a b d u v (k,n) = C * ∑' n : ℤ, F n by
            rw [← tsum_mul_left]
            apply tsum_congr
            intro n
            rfl
        _ = C * (1 / A ^ (1 / 2 : ℂ) * ∑' l : ℤ, H l) := by grind
        _ = 1 / A ^ (1 / 2 : ℂ) * (C * ∑' l : ℤ, H l) := by ring
        _ = _ := by
          change 1 / A ^ (1 / 2 : ℂ) * (C * ∑' l : ℤ, H l) =
            1 / A ^ (1 / 2 : ℂ) * ∑' l : ℤ, dualGaussian a b d u v (k,l)
          congr 1
          rw [← tsum_mul_left]
          rfl
    _ = 1 / a ^ (1 / 2 : ℂ) *
          (1 / schur a b d ^ (1 / 2 : ℂ)) *
          ∑' k : ℤ, ∑' l : ℤ, dualGaussian a b d u v (k,l) := by
      rw [tsum_mul_left]
      ring
    _ = 1 / a ^ (1 / 2 : ℂ) *
          (1 / schur a b d ^ (1 / 2 : ℂ)) *
          ∑' z : ℤ × ℤ, dualGaussian a b d u v z := by
      rw [hD.tsum_prod]

end RankTwoAffine

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

theorem eisEmbedding_eval_norm_sq (x y) :
    ‖eisEmbedding (ActualEisensteinCoordinates.eval x y)‖ ^ 2 =
      (x*x-x*y+y*y : ℤ) := by
  rw [eisEmbedding_eval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, show ((x : ℂ) + (y : ℂ) * omega3).re = (x : ℝ) - (y : ℝ) / 2 by
      simp [omega3, Complex.add_re, Complex.mul_re]
      ring, show ((x : ℂ) + (y : ℂ) * omega3).im = (y : ℝ) * Real.sqrt 3 / 2 by
      simp [omega3, Complex.add_im, Complex.mul_im]
      ring]
  grind

variable (a b : ℤ)

theorem fiber_coordinates (x y m n) :
    ActualEisensteinCoordinates.eval x y +
      ActualEisensteinCoordinates.eval a b *
        ActualEisensteinCoordinates.eval m n =
    ActualEisensteinCoordinates.eval (x + a*m-b*n)
      (y+b*m+(a-b)*n) := by
  rw [ActualEisensteinCoordinates.eval_mul]
  simp only [ActualEisensteinCoordinates.eval]
  push_cast
  ring

theorem coordinate_norm_pos_of_nonzero
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    0 < a*a-a*b+b*b := by
  have hn : 0 < ‖eisEmbedding (ActualEisensteinCoordinates.eval a b)‖ :=
    norm_pos_iff.mpr (ConcreteTraceCRT.eisEmbedding_ne_zero hc)
  have heq := eisEmbedding_eval_norm_sq a b
  exact_mod_cast show (0:ℝ) < (a*a-a*b+b*b : ℤ) by
    nlinarith

end ActualEisensteinCubic

namespace RankTwoEisShift

noncomputable def Q (x y : ℝ)  := x ^ 2 - x * y + y ^ 2

section
variable (t : ℝ)

noncomputable def shifted (x y) (z : ℤ × ℤ)  :=
  Complex.exp (-Real.pi * t * Q (z.1 + x) (z.2 + y) : ℝ)

noncomputable def A  := (t : ℂ)

noncomputable def B  := ((-t / 2 : ℝ) : ℂ)

noncomputable def D  := (t : ℂ)

section
variable (x y : ℝ)

noncomputable def U  := ((-t * (x - y / 2) : ℝ) : ℂ)

noncomputable def V  := ((-t * (y - x / 2) : ℝ) : ℂ)

noncomputable def C  :=
  Complex.exp (-Real.pi * t * Q x y : ℝ)

private theorem shifted_eq_affine (m n) :
    shifted t x y (m,n) =
      C t x y * RankTwoAffine.binaryGaussian (A t) (B t) (D t) (U t x y) (V t x y) (m,n) := by
  dsimp [shifted, C, Q, RankTwoAffine.binaryGaussian, A, B, D, U, V]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end

end

private theorem schur_eis {t } (ht : 0 < t) :
    RankTwoComplex.schur (A t) (B t) (D t) = (3 * t / 4 : ℝ) := by
  dsimp [RankTwoComplex.schur, A, B, D]
  push_cast
  grind

noncomputable def dualPhase (k l : ℤ) (x y)  :=
  Complex.exp ((2 * Real.pi * (k * x + l * y) : ℝ) * Complex.I)

section
variable {t : ℝ} (ht : 0 < t)
include ht

private theorem shifted_dual_term (x y) (k l) :
    C t x y *
      RankTwoAffine.dualGaussian (A t) (B t) (D t) (U t x y) (V t x y) (k,l) =
      RankTwoPoisson.eisGauss (4 / (3 * t)) (k,-l) * dualPhase k l x y := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  dsimp [C, Q, RankTwoAffine.dualGaussian, RankTwoPoisson.eisGauss,
    RankTwoPoisson.eisQ, dualPhase, A, B, D, U, V]
  rw [show RankTwoComplex.schur (t : ℂ) ((-t / 2 : ℝ) : ℂ) (t : ℂ) =
      ((3 * t / 4 : ℝ) : ℂ) from schur_eis ht]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [ht0]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem shifted_real_gauss_summable (y) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * t * (n + y) ^ 2)) := by
  have hmaj : Summable (fun n : ℤ =>
      Real.exp (Real.pi * t * y ^ 2) *
        Real.exp (-Real.pi * (t / 2) * (n : ℝ) ^ 2)) :=
    (RankTwoPoisson.real_gauss_summable (show 0 < t / 2 by positivity)).mul_left _
  refine hmaj.of_norm_bounded ?_
  intro n
  have hm := mul_le_mul_of_nonneg_left (show (n : ℝ) ^ 2 / 2 - y ^ 2 ≤ ((n : ℝ) + y) ^ 2 by nlinarith [sq_nonneg ((n : ℝ) + 2 * y)]) (mul_pos Real.pi_pos ht).le
  have he : -Real.pi * t * ((n : ℝ) + y) ^ 2 ≤
      Real.pi * t * y ^ 2 + -Real.pi * (t / 2) * (n : ℝ) ^ 2 := by
    grind
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_add] using
    Real.exp_le_exp.mpr he

end

section
variable (k n : ℤ) (x y : ℝ)

noncomputable def middlePhase  :=
  Complex.exp ((2 * Real.pi * k * (x - (n + y) / 2) : ℝ) * Complex.I)

private theorem middlePhase_norm :
    ‖middlePhase k n x y‖ = 1 := by
  simp [middlePhase, Complex.norm_exp, Complex.mul_re]

end

section
variable {t : ℝ} (ht : 0 < t) (x y : ℝ) (k n : ℤ)
include ht

private theorem shifted_middle_term :
    C t x y *
      RankTwoAffine.firstGaussian (A t) (B t) (D t) (U t x y) (V t x y) (k,n) =
      RankTwoPoisson.cg (t⁻¹ : ℝ) k *
        Complex.exp (-Real.pi * (3 * t / 4) * (n + y) ^ 2 : ℝ) *
        middlePhase k n x y := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  dsimp [C, Q, RankTwoAffine.firstGaussian, RankTwoPoisson.cg,
    middlePhase, A, B, D, U, V]
  rw [show RankTwoComplex.schur (t : ℂ) ((-t / 2 : ℝ) : ℂ) (t : ℂ) =
      ((3 * t / 4 : ℝ) : ℂ) from schur_eis ht]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [ht0]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem middle_norm :
    ‖C t x y *
      RankTwoAffine.firstGaussian (A t) (B t) (D t) (U t x y) (V t x y) (k,n)‖ =
      Real.exp (-Real.pi * t⁻¹ * k ^ 2) *
      Real.exp (-Real.pi * (3 * t / 4) * (n + y) ^ 2) := by
  rw [shifted_middle_term ht]
  simp [ middlePhase_norm, RankTwoPoisson.cg, Complex.norm_exp,
    ← Complex.ofReal_intCast, ← Complex.ofReal_pow, mul_assoc]

end

theorem dualPhase_norm (k l) (x y) :
    ‖dualPhase k l x y‖ = 1 := by
  simp [dualPhase, Complex.norm_exp, Complex.mul_re]

theorem shifted_eisenstein_gaussian_poisson {t } (ht : 0 < t) (x y) :
    ∑' z : ℤ × ℤ, shifted t x y z =
      1 / t ^ (1 / 2 : ℂ) *
        (1 / (3 * t / 4 : ℝ) ^ (1 / 2 : ℂ)) *
        ∑' z : ℤ × ℤ,
          RankTwoPoisson.eisGauss (4 / (3 * t)) (z.1,-z.2) *
            dualPhase z.1 z.2 x y := by
  let pref : ℂ :=
    1 / t ^ (1 / 2 : ℂ) *
      (1 / (3 * t / 4 : ℝ) ^ (1 / 2 : ℂ))
  have haff :
      ∑' z : ℤ × ℤ,
        RankTwoAffine.binaryGaussian (A t) (B t) (D t) (U t x y) (V t x y) z =
      pref * ∑' z : ℤ × ℤ,
        RankTwoAffine.dualGaussian (A t) (B t) (D t) (U t x y) (V t x y) z := by
    have h := RankTwoAffine.affine_gaussian_poisson (by positivity) (by
        rw [schur_eis ht]
        simpa using by positivity) (show Summable (RankTwoAffine.binaryGaussian (A t) (B t) (D t) (U t x y) (V t x y)) by
        have hC : C t x y ≠ 0 := Complex.exp_ne_zero _
        convert ((show Summable (shifted t x y) by
            have ht4 : 0 < t / 4 := by positivity
            have h1 := RankTwoPoisson.real_gauss_summable ht4
            have hmaj : Summable (fun z : ℤ × ℤ =>
                Real.exp (Real.pi * t * (x ^ 2 + y ^ 2) / 2) *
                  (Real.exp (-Real.pi * (t / 4) * (z.1 : ℝ) ^ 2) *
                   Real.exp (-Real.pi * (t / 4) * (z.2 : ℝ) ^ 2))) :=
              (h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left _
            refine hmaj.of_norm_bounded ?_
            intro z
            have hq : (((z.1 : ℝ) + x) ^ 2 + (z.2 + y) ^ 2) / 2 ≤
                Q (z.1 + x) (z.2 + y) := by
              dsimp [Q]
              nlinarith [sq_nonneg (z.1 + x - (z.2 + y))]
            have hm : z.1 ^ 2 / 2 - x ^ 2 ≤ (z.1 + x) ^ 2 := by
              nlinarith [sq_nonneg (z.1 + 2 * x)]
            have hn : z.2 ^ 2 / 2 - y ^ 2 ≤ (z.2 + y) ^ 2 := by
              nlinarith [sq_nonneg (z.2 + 2 * y)]
            have hmul := mul_le_mul_of_nonneg_left (show ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) / 4 - (x ^ 2 + y ^ 2) / 2 ≤ Q ((z.1 : ℝ) + x) ((z.2 : ℝ) + y) by grind) (show 0 ≤ Real.pi * t by positivity)
            have he : -Real.pi * t * Q ((z.1 : ℝ) + x) ((z.2 : ℝ) + y) ≤
                Real.pi * t * (x ^ 2 + y ^ 2) / 2 +
                  (-Real.pi * (t / 4) * (z.1 : ℝ) ^ 2 +
                   -Real.pi * (t / 4) * (z.2 : ℝ) ^ 2) := by
              nlinarith
            simpa [shifted, Complex.norm_exp, Real.exp_add, mul_assoc] using
              Real.exp_le_exp.mpr he).congr (fun z => shifted_eq_affine t x y z.1 z.2)).mul_left (C t x y)⁻¹ using 1
        grind) (by
        have h2 := shifted_real_gauss_summable (show 0 < 3 * t / 4 by positivity) y
        have hC : C t x y ≠ 0 := Complex.exp_ne_zero _
        convert (show Summable (fun z => C t x y * RankTwoAffine.firstGaussian (A t) (B t) (D t) (U t x y) (V t x y) z) by
            refine ((RankTwoPoisson.real_gauss_summable (inv_pos.mpr ht)).mul_of_nonneg h2 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).of_norm_bounded ?_
            intro z
            rw [middle_norm ht]).mul_left (C t x y)⁻¹ using 1
        grind) (by
        let e : ℤ × ℤ ≃ ℤ × ℤ :=
          Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
        have hE : Summable (fun z : ℤ × ℤ =>
            RankTwoPoisson.eisGauss (4 / (3 * t)) (z.1,-z.2)) :=
          (e.summable_iff).2 (RankTwoPoisson.eis_gauss_summable (by positivity))
        have hC : C t x y ≠ 0 := Complex.exp_ne_zero _
        convert (show Summable (fun z : ℤ × ℤ => C t x y * RankTwoAffine.dualGaussian (A t) (B t) (D t) (U t x y) (V t x y) z) by
                refine hE.norm.of_norm_bounded ?_
                intro z
                rw [shifted_dual_term ht]
                simp [ dualPhase_norm]).mul_left (C t x y)⁻¹ using 1
        grind)
    rw [schur_eis ht] at h
    exact h
  calc
    _ =
        C t x y * ∑' z : ℤ × ℤ,
          RankTwoAffine.binaryGaussian (A t) (B t) (D t) (U t x y) (V t x y) z := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro z
      exact shifted_eq_affine t x y z.1 z.2
    _ = C t x y * (pref * ∑' z : ℤ × ℤ,
          RankTwoAffine.dualGaussian (A t) (B t) (D t) (U t x y) (V t x y) z) := by
      grind
    _ = pref * ∑' z : ℤ × ℤ,
          C t x y * RankTwoAffine.dualGaussian (A t) (B t) (D t)
            (U t x y) (V t x y) z := by
      rw [tsum_mul_left]
      ring
    _ = pref * ∑' z : ℤ × ℤ,
          RankTwoPoisson.eisGauss (4 / (3 * t)) (z.1,-z.2) *
            dualPhase z.1 z.2 x y := by
      congr 1
      apply tsum_congr
      intro z
      exact shifted_dual_term ht x y z.1 z.2
