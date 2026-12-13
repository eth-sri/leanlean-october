module

public import OAI.NumberTheory.DirichletL.GaussSum.QuadraticNormalization

@[expose] public noncomputable section

namespace OAI
open scoped Topology
open Complex
open scoped Classical

namespace RankTwoComplex

theorem lattice_gaussian_summable_of_re_bound (F : ℤ × ℤ → ℂ)
    {eps : ℝ} (heps : 0 < eps)
    (hbound : ∀ z : ℤ × ℤ,
      eps * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤ (F z).re) :
    Summable fun z : ℤ × ℤ => Complex.exp <| -(Real.pi : ℂ) * F z := by
  have h1 := RankTwoPoisson.real_gauss_summable heps
  have hmaj :=
    h1.mul_of_nonneg h1 (fun _ => Real.exp_pos _ |>.le) fun _ => Real.exp_pos _ |>.le
  refine hmaj.of_norm_bounded ?_
  intro z
  have hb := hbound z
  have hm := mul_le_mul_of_nonneg_left hb Real.pi_pos.le
  have hexp : (-(Real.pi : ℂ) * F z).re ≤
      -Real.pi * eps * (z.1 : ℝ) ^ 2 +
      -Real.pi * eps * (z.2 : ℝ) ^ 2 := by
    simp [Complex.mul_re] at *
    nlinarith [hm]
  simpa only [Complex.norm_exp, Real.exp_add] using
    (Real.exp_le_exp.mpr hexp)

section
variable (a b d : ℂ)

noncomputable def schur : ℂ := d - b ^ 2 / a

section
variable (z : ℤ × ℤ)

noncomputable def binaryGaussian : ℂ :=
  Complex.exp <| -(Real.pi : ℂ) *
    (a * (z.1 : ℂ) ^ 2 + 2 * b * (z.1 : ℂ) * (z.2 : ℂ) + d * (z.2 : ℂ) ^ 2)

noncomputable def firstGaussian : ℂ :=
  Complex.exp (-(Real.pi : ℂ) / a * (z.1 : ℂ) ^ 2) *
    Complex.exp (-(Real.pi : ℂ) * schur a b d * (z.2 : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * (Complex.I * b / a * (z.1 : ℂ)) * (z.2 : ℂ))

noncomputable def dualGaussian : ℂ :=
  Complex.exp (-(Real.pi : ℂ) / a * (z.1 : ℂ) ^ 2) *
    Complex.exp (-(Real.pi : ℂ) / schur a b d *
      ((z.2 : ℂ) - b / a * (z.1 : ℂ)) ^ 2)

end

private theorem binary_split (m n : ℤ) :
    binaryGaussian a b d (m,n) =
      Complex.exp (-(Real.pi : ℂ) * d * (n : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * a * (m : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * (-(b * (n : ℂ))) * (m : ℂ)) := by
  dsimp [binaryGaussian]
  rw [← Complex.exp_add]
  congr 1
  ring

end

variable {a b d : ℂ}

section
variable (ha : a ≠ 0) (k n : ℤ)
include ha

private theorem first_exponent_identity :
    -(Real.pi : ℂ) * d * (n : ℂ) ^ 2 +
      -(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * (-(b * (n : ℂ)))) ^ 2 =
      -(Real.pi : ℂ) / a * (k : ℂ) ^ 2 +
        (-(Real.pi : ℂ) * schur a b d * (n : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * (Complex.I * b / a * (k : ℂ)) * (n : ℂ)) := by
  dsimp [schur]
  field_simp [ha]
  ring_nf
  simp

private theorem first_transform_term :
    Complex.exp (-(Real.pi : ℂ) * d * (n : ℂ) ^ 2) *
      Complex.exp (-(Real.pi : ℂ) / a *
        ((k : ℂ) + Complex.I * (-(b * (n : ℂ)))) ^ 2) =
      firstGaussian a b d (k,n) := by
  rw [← Complex.exp_add, first_exponent_identity ha k n, Complex.exp_add]
  rfl

end

private theorem first_poisson_slice (ha : 0 < a.re) (n : ℤ) :
    (∑' m : ℤ, binaryGaussian a b d (m,n)) =
      1 / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, firstGaussian a b d (k,n) := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  let C := Complex.exp <| -(Real.pi : ℂ) * d * (n : ℂ) ^ 2
  let B := -(b * (n : ℂ))
  let F : ℤ → ℂ := fun m => Complex.exp
    <| -(Real.pi : ℂ) * a * (m : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * B * (m : ℂ)
  let H : ℤ → ℂ := fun k => Complex.exp
    <| -(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * B) ^ 2
  have hsplit : (∑' m : ℤ, binaryGaussian a b d (m,n)) = C * ∑' m : ℤ, F m := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    exact binary_split a b d m n
  calc
    _ = C * (1 / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, H k) :=
      Eq.trans hsplit <| by rw [Complex.tsum_exp_neg_quadratic ha B]
    _ = 1 / a ^ (1 / 2 : ℂ) * (C * ∑' k : ℤ, H k) := by ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      exact first_transform_term ha0 k n

private theorem second_poisson_slice (hδ : 0 < (schur a b d).re) (k : ℤ) :
    (∑' n : ℤ, firstGaussian a b d (k,n)) =
      1 / schur a b d ^ (1 / 2 : ℂ) *
        ∑' l : ℤ, dualGaussian a b d (k,l) := by
  let A := schur a b d
  let B := Complex.I * b / a * (k : ℂ)
  let C := Complex.exp <| -(Real.pi : ℂ) / a * (k : ℂ) ^ 2
  let F : ℤ → ℂ := fun n => Complex.exp
    <| -(Real.pi : ℂ) * A * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * B * (n : ℂ)
  let H : ℤ → ℂ := fun l => Complex.exp
    <| -(Real.pi : ℂ) / A * ((l : ℂ) + Complex.I * B) ^ 2
  have hsplit : (∑' n : ℤ, firstGaussian a b d (k,n)) = C * ∑' n : ℤ, F n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rfl
  have hterm (l : ℤ) : C * H l = dualGaussian a b d (k,l) := by
    have hb : Complex.I * B = -(b / a * (k : ℂ)) := by
      dsimp [B]
      field_simp
      ring_nf
      simp [Complex.I_sq]
    dsimp [H, dualGaussian, C, A]
    rw [hb]
    ring_nf
  calc
    _ = C * (1 / A ^ (1 / 2 : ℂ) * ∑' l : ℤ, H l) :=
      Eq.trans hsplit <| by rw [Complex.tsum_exp_neg_quadratic hδ B]
    _ = 1 / A ^ (1 / 2 : ℂ) * (C * ∑' l : ℤ, H l) := by ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      exact tsum_congr hterm

theorem binary_gaussian_poisson (ha : 0 < a.re) (hδ : 0 < (schur a b d).re)
    (hO : Summable <| binaryGaussian a b d)
    (hM : Summable <| firstGaussian a b d)
    (hD : Summable <| dualGaussian a b d) :
    (∑' z : ℤ × ℤ, binaryGaussian a b d z) =
      1 / a ^ (1 / 2 : ℂ) *
        (1 / schur a b d ^ (1 / 2 : ℂ)) *
        ∑' z : ℤ × ℤ, dualGaussian a b d z := by
  have hOcomm :=
    (show Summable (Function.uncurry fun m n : ℤ => binaryGaussian a b d (m,n))
      from hO).tsum_comm
  calc
    _ = ∑' n : ℤ, ∑' m : ℤ, binaryGaussian a b d (m,n) := Eq.trans hO.tsum_prod hOcomm.symm
    _ = _ := by
      apply tsum_congr
      intro n
      exact first_poisson_slice ha n
    _ = 1 / a ^ (1 / 2 : ℂ) *
          (∑' k : ℤ, ∑' n : ℤ, firstGaussian a b d (k,n)) :=
      Eq.trans tsum_mul_left <| by
      rw [(show Summable (Function.uncurry fun k n : ℤ => firstGaussian a b d (k,n))
          from hM).tsum_comm]
    _ = 1 / a ^ (1 / 2 : ℂ) *
          (∑' k : ℤ, 1 / schur a b d ^ (1 / 2 : ℂ) *
            ∑' l : ℤ, dualGaussian a b d (k,l)) := by
      congr 1
      apply tsum_congr
      intro k
      exact second_poisson_slice hδ k
    _ = 1 / a ^ (1 / 2 : ℂ) *
          (1 / schur a b d ^ (1 / 2 : ℂ)) *
          (∑' k : ℤ, ∑' l : ℤ, dualGaussian a b d (k,l)) := by
      rw [tsum_mul_left]
      ring
  rw [hD.tsum_prod]

end RankTwoComplex

namespace GaussianShiftedPartition
open ActualEisensteinCubic ConcreteTraceCRT ConcreteBreveE

variable (c : O)

section
variable (r : O ⧸ ⟮c⟯)

noncomputable def representative : O :=
  Classical.choose <| Ideal.Quotient.mk_surjective r

theorem representative_spec :
    Ideal.Quotient.mk ⟮c⟯ (representative c r) = r :=
  Classical.choose_spec <| Ideal.Quotient.mk_surjective r

end

theorem actual_quadratic_shifted_partition (hc : c ≠ 0)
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
          ∑' w : O, W (representative c r + c*w) := by
  let := finite_quotient_span hc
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
variable (a b d u v : ℂ)

section
variable (z : ℤ × ℤ)

noncomputable def binaryGaussian : ℂ :=
  Complex.exp <| -(Real.pi : ℂ) *
    (a * (z.1 : ℂ) ^ 2 + 2 * b * (z.1 : ℂ) * (z.2 : ℂ) + d * (z.2 : ℂ) ^ 2) +
    2 * (Real.pi : ℂ) * (u * (z.1 : ℂ) + v * (z.2 : ℂ))

noncomputable def firstGaussian : ℂ :=
  Complex.exp (-(Real.pi : ℂ) / a * ((z.1 : ℂ) + Complex.I * u) ^ 2) *
    Complex.exp (-(Real.pi : ℂ) * schur a b d * (z.2 : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) *
        (v + Complex.I * b / a * ((z.1 : ℂ) + Complex.I * u)) * (z.2 : ℂ))

noncomputable def dualGaussian : ℂ :=
  Complex.exp (-(Real.pi : ℂ) / a * ((z.1 : ℂ) + Complex.I * u) ^ 2) *
    Complex.exp (-(Real.pi : ℂ) / schur a b d *
      ((z.2 : ℂ) + Complex.I *
        (v + Complex.I * b / a * ((z.1 : ℂ) + Complex.I * u))) ^ 2)

end

private theorem binary_split (m n : ℤ) :
    binaryGaussian a b d u v (m,n) =
      Complex.exp (-(Real.pi : ℂ) * d * (n : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * v * (n : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * a * (m : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * (u - b * (n : ℂ)) * (m : ℂ)) := by
  dsimp [binaryGaussian]
  rw [← Complex.exp_add]
  congr 1
  ring

end

variable {a b d u v : ℂ}

section
variable (ha : a ≠ 0) (k n : ℤ)
include ha

private theorem first_exponent_identity :
    -(Real.pi : ℂ) * d * (n : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * v * (n : ℂ) +
      -(Real.pi : ℂ) / a *
        ((k : ℂ) + Complex.I * (u - b * (n : ℂ))) ^ 2 =
      -(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * u) ^ 2 +
        (-(Real.pi : ℂ) * schur a b d * (n : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) *
            (v + Complex.I * b / a * ((k : ℂ) + Complex.I * u)) * (n : ℂ)) := by
  dsimp [schur]
  field_simp [ha]
  ring_nf
  simp

private theorem first_transform_term :
    Complex.exp (-(Real.pi : ℂ) * d * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * v * (n : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) / a *
        ((k : ℂ) + Complex.I * (u - b * (n : ℂ))) ^ 2) =
      firstGaussian a b d u v (k,n) := by
  rw [← Complex.exp_add, first_exponent_identity ha k n, Complex.exp_add]
  rfl

end

private theorem first_poisson_slice (ha : 0 < a.re) (n : ℤ) :
    (∑' m : ℤ, binaryGaussian a b d u v (m,n)) =
      1 / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, firstGaussian a b d u v (k,n) := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  let C := Complex.exp <| -(Real.pi : ℂ) * d * (n : ℂ) ^ 2 +
    2 * (Real.pi : ℂ) * v * (n : ℂ)
  let B := u - b * (n : ℂ)
  let F : ℤ → ℂ := fun m => Complex.exp
    <| -(Real.pi : ℂ) * a * (m : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * B * (m : ℂ)
  let H : ℤ → ℂ := fun k => Complex.exp
    <| -(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * B) ^ 2
  have hsplit : (∑' m : ℤ, binaryGaussian a b d u v (m,n)) = C * ∑' m : ℤ, F m := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    exact binary_split a b d u v m n
  calc
    _ = C * (1 / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, H k) :=
      Eq.trans hsplit <| by rw [Complex.tsum_exp_neg_quadratic ha B]
    _ = 1 / a ^ (1 / 2 : ℂ) * (C * ∑' k : ℤ, H k) := by ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      exact first_transform_term ha0 k n

private theorem second_poisson_slice (hδ : 0 < (schur a b d).re) (k : ℤ) :
    (∑' n : ℤ, firstGaussian a b d u v (k,n)) =
      1 / schur a b d ^ (1 / 2 : ℂ) *
        ∑' l : ℤ, dualGaussian a b d u v (k,l) := by
  let A := schur a b d
  let B := v + Complex.I * b / a * ((k : ℂ) + Complex.I * u)
  let C := Complex.exp <| -(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * u) ^ 2
  let F : ℤ → ℂ := fun n => Complex.exp
    <| -(Real.pi : ℂ) * A * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * B * (n : ℂ)
  let H : ℤ → ℂ := fun l => Complex.exp
    <| -(Real.pi : ℂ) / A * ((l : ℂ) + Complex.I * B) ^ 2
  have hsplit : (∑' n : ℤ, firstGaussian a b d u v (k,n)) = C * ∑' n : ℤ, F n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rfl
  calc
    _ = C * (1 / A ^ (1 / 2 : ℂ) * ∑' l : ℤ, H l) :=
      Eq.trans hsplit <| by rw [Complex.tsum_exp_neg_quadratic hδ B]
    _ = 1 / A ^ (1 / 2 : ℂ) * (C * ∑' l : ℤ, H l) := by ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      rfl

theorem affine_gaussian_poisson (ha : 0 < a.re) (hδ : 0 < (schur a b d).re)
    (hO : Summable <| binaryGaussian a b d u v)
    (hM : Summable <| firstGaussian a b d u v)
    (hD : Summable <| dualGaussian a b d u v) :
    (∑' z : ℤ × ℤ, binaryGaussian a b d u v z) =
      1 / a ^ (1 / 2 : ℂ) *
        (1 / schur a b d ^ (1 / 2 : ℂ)) *
        ∑' z : ℤ × ℤ, dualGaussian a b d u v z := by
  have hOcomm :=
    (show Summable (Function.uncurry fun m n : ℤ => binaryGaussian a b d u v (m,n))
      from hO).tsum_comm
  calc
    _ = ∑' n : ℤ, ∑' m : ℤ, binaryGaussian a b d u v (m,n) :=
      Eq.trans hO.tsum_prod hOcomm.symm
    _ = _ := by
      apply tsum_congr
      intro n
      exact first_poisson_slice ha n
    _ = 1 / a ^ (1 / 2 : ℂ) *
          (∑' k : ℤ, ∑' n : ℤ, firstGaussian a b d u v (k,n)) :=
      Eq.trans tsum_mul_left <| by
      rw [(show Summable (Function.uncurry fun k n : ℤ => firstGaussian a b d u v (k,n))
          from hM).tsum_comm]
    _ = 1 / a ^ (1 / 2 : ℂ) *
          (∑' k : ℤ, 1 / schur a b d ^ (1 / 2 : ℂ) *
            ∑' l : ℤ, dualGaussian a b d u v (k,l)) := by
      congr 1
      apply tsum_congr
      intro k
      exact second_poisson_slice hδ k
    _ = 1 / a ^ (1 / 2 : ℂ) *
          (1 / schur a b d ^ (1 / 2 : ℂ)) *
          (∑' k : ℤ, ∑' l : ℤ, dualGaussian a b d u v (k,l)) := by
      rw [tsum_mul_left]
      ring
  rw [hD.tsum_prod]

end RankTwoAffine

namespace ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT

theorem eisEmbedding_eval_norm_sq (x y : ℤ) :
    ‖eisEmbedding <| ActualEisensteinCoordinates.eval x y‖ ^ 2 =
      (x*x-x*y+y*y : ℤ) := by
  rw [eisEmbedding_eval, ← Complex.normSq_eq_norm_sq]
  have hre : ((x : ℂ) + (y : ℂ) * omega3).re =
      (x : ℝ) - (y : ℝ) / 2 := by
    simp [omega3, Complex.add_re, Complex.mul_re]
    ring
  rw [Complex.normSq_apply, hre, show ((x : ℂ) + (y : ℂ) * omega3).im =
      (y : ℝ) * Real.sqrt 3 / 2 by
    simp [omega3, Complex.add_im, Complex.mul_im]
    ring]
  grind

section
variable (a b x y m n : ℤ)

theorem fiber_coordinates :
    ActualEisensteinCoordinates.eval x y +
      ActualEisensteinCoordinates.eval a b *
        ActualEisensteinCoordinates.eval m n =
    ActualEisensteinCoordinates.eval (x + a*m-b*n)
      (y+b*m+(a-b)*n) := by
  rw [ActualEisensteinCoordinates.eval_mul]
  simp only [ActualEisensteinCoordinates.eval]
  push_cast
  ring

theorem fiber_quadratic_expansion :
    let q := a*a-a*b+b*b
    let X := x+a*m-b*n
    let Y := y+b*m+(a-b)*n
    X*X-X*Y+Y*Y =
      q*(m*m-m*n+n*n) +
      ((2*a-b)*x+(2*b-a)*y)*m +
      (-(a+b)*x+(2*a-b)*y)*n +
      (x*x-x*y+y*y) := by
  dsimp
  ring

theorem eisEmbedding_fiber_norm_sq :
    ‖eisEmbedding
      <| ActualEisensteinCoordinates.eval x y +
        ActualEisensteinCoordinates.eval a b *
          ActualEisensteinCoordinates.eval m n‖ ^ 2 =
      ((a*a-a*b+b*b)*(m*m-m*n+n*n) +
      ((2*a-b)*x+(2*b-a)*y)*m +
      (-(a+b)*x+(2*a-b)*y)*n +
      (x*x-x*y+y*y) : ℤ) := by
  rw [fiber_coordinates, eisEmbedding_eval_norm_sq]
  ring

end

theorem coordinate_norm_pos_of_nonzero (a b : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    0 < a*a-a*b+b*b := by
  have he :=
    ConcreteTraceCRT.eisEmbedding_ne_zero hc
  exact_mod_cast (show (0:ℝ) < (a*a-a*b+b*b : ℤ) by
    rw [← eisEmbedding_eval_norm_sq a b]
    positivity)

end ActualEisensteinCubic

namespace RankTwoEisShift

noncomputable def Q (x y : ℝ) : ℝ := x ^ 2 - x * y + y ^ 2

noncomputable def shifted (t x y : ℝ) (z : ℤ × ℤ) : ℂ :=
  Complex.exp ((-Real.pi * t * Q ((z.1 : ℝ) + x) ((z.2 : ℝ) + y) : ℝ) : ℂ)

section
variable (t : ℝ)

noncomputable def A : ℂ := (t : ℂ)
noncomputable def B : ℂ := ((-t / 2 : ℝ) : ℂ)
noncomputable def D : ℂ := (t : ℂ)

end

section
variable (t x y : ℝ)

noncomputable def U : ℂ := ((-t * (x - y / 2) : ℝ) : ℂ)
noncomputable def V : ℂ := ((-t * (y - x / 2) : ℝ) : ℂ)

noncomputable def C : ℂ :=
  Complex.exp ((-Real.pi * t * Q x y : ℝ) : ℂ)

private theorem shifted_eq_affine (m n : ℤ) :
    shifted t x y (m,n) =
      C t x y * RankTwoAffine.binaryGaussian (A t) (B t) (D t) (U t x y) (V t x y) (m,n) := by
  dsimp [shifted, C, Q, RankTwoAffine.binaryGaussian, A, B, D, U, V]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end

section
variable {t : ℝ} (ht : 0 < t)
include ht

private theorem schur_eis :
    RankTwoComplex.schur (A t) (B t) (D t) = ((3 * t / 4 : ℝ) : ℂ) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  dsimp [RankTwoComplex.schur, A, B, D]
  push_cast
  field_simp [ht0]
  ring

private theorem schur_eis_pos :
    0 < (RankTwoComplex.schur (A t) (B t) <| D t).re := by
  rw [schur_eis ht]
  simp [*]

end

noncomputable def dualPhase (k l : ℤ) (x y : ℝ) : ℂ :=
  Complex.exp <| ((2 * Real.pi * ((k : ℝ) * x + (l : ℝ) * y) : ℝ) : ℂ) * Complex.I

section
variable {t : ℝ} (ht : 0 < t)
include ht

private theorem shifted_dual_term (x y : ℝ) (k l : ℤ) :
    C t x y *
      RankTwoAffine.dualGaussian (A t) (B t) (D t) (U t x y) (V t x y) (k,l) =
      RankTwoPoisson.eisGauss (4 / (3 * t)) (k,-l) * dualPhase k l x y := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  dsimp [C, Q, RankTwoAffine.dualGaussian, RankTwoPoisson.eisGauss,
    RankTwoPoisson.eisQ, dualPhase, A, B, D, U, V]
  rw [show RankTwoComplex.schur (t : ℂ) ((-t / 2 : ℝ) : ℂ) (t : ℂ) =
      ((3 * t / 4 : ℝ) : ℂ) from schur_eis ht,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [ht0]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem shifted_real_gauss_summable (y : ℝ) :
    Summable fun n : ℤ => Real.exp <| -Real.pi * t * ((n : ℝ) + y) ^ 2 := by
  have ht2 : 0 < t / 2 := by positivity
  have hmaj : Summable fun n : ℤ =>
      Real.exp (Real.pi * t * y ^ 2) *
        Real.exp (-Real.pi * (t / 2) * (n : ℝ) ^ 2) :=
    RankTwoPoisson.real_gauss_summable ht2 |>.mul_left _
  refine hmaj.of_norm_bounded ?_
  intro n
  have hs : (n : ℝ) ^ 2 / 2 - y ^ 2 ≤ ((n : ℝ) + y) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) + 2 * y)]
  have he : -Real.pi * t * ((n : ℝ) + y) ^ 2 ≤
      Real.pi * t * y ^ 2 + -Real.pi * (t / 2) * (n : ℝ) ^ 2 := by
    nlinarith [(mul_le_mul_of_nonneg_left hs (mul_pos Real.pi_pos ht).le)]
  simpa [Real.norm_eq_abs, abs_of_pos <| Real.exp_pos _, Real.exp_add] using
    (Real.exp_le_exp.mpr he)

end

section
variable (k n : ℤ) (x y : ℝ)

noncomputable def middlePhase : ℂ :=
  Complex.exp <| ((2 * Real.pi * (k : ℝ) * (x - ((n : ℝ) + y) / 2) : ℝ) : ℂ) * Complex.I

private theorem middlePhase_norm :
    ‖middlePhase k n x y‖ = 1 := by
  simp [middlePhase, Complex.norm_exp, Complex.mul_re]

end

section
variable {t : ℝ} (ht : 0 < t) (x y : ℝ)
include ht

private theorem shifted_middle_term (k n : ℤ) :
    C t x y *
      RankTwoAffine.firstGaussian (A t) (B t) (D t) (U t x y) (V t x y) (k,n) =
      RankTwoPoisson.cg ((t⁻¹ : ℝ) : ℂ) k *
        Complex.exp ((-Real.pi * (3 * t / 4) * ((n : ℝ) + y) ^ 2 : ℝ) : ℂ) *
        middlePhase k n x y := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  dsimp [C, Q, RankTwoAffine.firstGaussian, RankTwoPoisson.cg,
    middlePhase, A, B, D, U, V]
  rw [show RankTwoComplex.schur (t : ℂ) ((-t / 2 : ℝ) : ℂ) (t : ℂ) =
      ((3 * t / 4 : ℝ) : ℂ) from schur_eis ht,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [ht0]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem middle_norm (k n : ℤ) :
    ‖C t x y *
      RankTwoAffine.firstGaussian (A t) (B t) (D t) (U t x y) (V t x y) (k,n)‖ =
      Real.exp (-Real.pi * t⁻¹ * (k : ℝ) ^ 2) *
      Real.exp (-Real.pi * (3 * t / 4) * ((n : ℝ) + y) ^ 2) := by
  rw [shifted_middle_term ht]
  simp [ middlePhase_norm, RankTwoPoisson.cg, Complex.norm_exp,
    ← Complex.ofReal_intCast, ← Complex.ofReal_pow, mul_assoc]

private theorem affine_middle_summable :
    Summable <| RankTwoAffine.firstGaussian (A t) (B t) (D t) (U t x y) <| V t x y := by
  have ht3 : 0 < 3 * t / 4 := by positivity
  have h1 := RankTwoPoisson.real_gauss_summable <| inv_pos.mpr ht
  have hmaj :=
    h1.mul_of_nonneg (shifted_real_gauss_summable ht3 y) (fun _ => Real.exp_pos _ |>.le) fun _ => Real.exp_pos _ |>.le
  have hCmid : Summable fun z : ℤ × ℤ =>
      C t x y * RankTwoAffine.firstGaussian (A t) (B t) (D t) (U t x y) (V t x y) z := by
    refine hmaj.of_norm_bounded ?_
    intro z
    rw [middle_norm ht]
  have hC : C t x y ≠ 0 := Complex.exp_ne_zero _
  convert (hCmid.mul_left (C t x y)⁻¹) using 1
  ext z
  simp [hC]

end

theorem dualPhase_norm (k l : ℤ) (x y : ℝ) :
    ‖dualPhase k l x y‖ = 1 := by
  simp [dualPhase, Complex.norm_exp, Complex.mul_re]

variable {t : ℝ} (ht : 0 < t) (x y : ℝ)
include ht

private theorem affine_dual_summable :
    Summable <| RankTwoAffine.dualGaussian (A t) (B t) (D t) (U t x y) <| V t x y := by
  have htd : 0 < 4 / (3 * t) := by positivity
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    Equiv.prodCongr (Equiv.refl ℤ) <| Equiv.neg ℤ
  have hE : Summable fun z : ℤ × ℤ =>
      RankTwoPoisson.eisGauss (4 / (3 * t)) (z.1,-z.2) :=
    (e.summable_iff).2 <| RankTwoPoisson.eis_gauss_summable htd
  have hCdual : Summable fun z : ℤ × ℤ =>
      C t x y * RankTwoAffine.dualGaussian (A t) (B t) (D t) (U t x y) (V t x y) z := by
    refine hE.norm.of_norm_bounded ?_
    intro z
    rw [shifted_dual_term ht]
    simp [ dualPhase_norm]
  have hC : C t x y ≠ 0 := Complex.exp_ne_zero _
  have h := hCdual.mul_left (C t x y)⁻¹
  convert h using 1
  ext z
  simp [hC]

private theorem shifted_summable :
    Summable <| shifted t x y := by
  have ht4 : 0 < t / 4 := by positivity
  have h1 := RankTwoPoisson.real_gauss_summable ht4
  have hbase :=
    h1.mul_of_nonneg h1 (fun _ => Real.exp_pos _ |>.le) fun _ => Real.exp_pos _ |>.le
  have hmaj : Summable fun z : ℤ × ℤ =>
      Real.exp (Real.pi * t * (x ^ 2 + y ^ 2) / 2) *
        (Real.exp (-Real.pi * (t / 4) * (z.1 : ℝ) ^ 2) *
         Real.exp (-Real.pi * (t / 4) * (z.2 : ℝ) ^ 2)) :=
    hbase.mul_left _
  refine hmaj.of_norm_bounded ?_
  intro z
  have hq : (((z.1 : ℝ) + x) ^ 2 + ((z.2 : ℝ) + y) ^ 2) / 2 ≤
      Q ((z.1 : ℝ) + x) ((z.2 : ℝ) + y) := by
    dsimp [Q]
    nlinarith [sq_nonneg ((z.1 : ℝ) + x - ((z.2 : ℝ) + y))]
  have hm : (z.1 : ℝ) ^ 2 / 2 - x ^ 2 ≤ ((z.1 : ℝ) + x) ^ 2 := by
    nlinarith [sq_nonneg ((z.1 : ℝ) + 2 * x)]
  have hn : (z.2 : ℝ) ^ 2 / 2 - y ^ 2 ≤ ((z.2 : ℝ) + y) ^ 2 := by
    nlinarith [sq_nonneg ((z.2 : ℝ) + 2 * y)]
  have hl : ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) / 4 -
      (x ^ 2 + y ^ 2) / 2 ≤ Q ((z.1 : ℝ) + x) ((z.2 : ℝ) + y) := by
    nlinarith [hq, hm, hn]
  have hmul := mul_le_mul_of_nonneg_left hl (mul_pos Real.pi_pos ht).le
  have he : -Real.pi * t * Q ((z.1 : ℝ) + x) ((z.2 : ℝ) + y) ≤
      Real.pi * t * (x ^ 2 + y ^ 2) / 2 +
        (-Real.pi * (t / 4) * (z.1 : ℝ) ^ 2 +
         -Real.pi * (t / 4) * (z.2 : ℝ) ^ 2) := by
    nlinarith [hmul]
  simpa [shifted, Complex.norm_exp, Real.exp_add, mul_assoc] using
    (Real.exp_le_exp.mpr he)

private theorem affine_original_summable :
    Summable <| RankTwoAffine.binaryGaussian (A t) (B t) (D t) (U t x y) <| V t x y := by
  have hS := shifted_summable ht x y
  have hC : C t x y ≠ 0 := Complex.exp_ne_zero _
  have hCA :=
    hS.congr fun z => shifted_eq_affine t x y z.1 z.2
  convert (hCA.mul_left (C t x y)⁻¹) using 1
  ext z
  simp [hC]

theorem shifted_eisenstein_gaussian_poisson :
    (∑' z : ℤ × ℤ, shifted t x y z) =
      1 / (t : ℂ) ^ (1 / 2 : ℂ) *
        (1 / ((3 * t / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        ∑' z : ℤ × ℤ,
          RankTwoPoisson.eisGauss (4 / (3 * t)) (z.1,-z.2) *
            dualPhase z.1 z.2 x y := by
  have ha : 0 < (A t).re := by simpa [A] using ht
  have hδ := schur_eis_pos ht
  have hO := affine_original_summable ht x y
  have hM := affine_middle_summable ht x y
  have hD := affine_dual_summable ht x y
  let pref :=
    1 / (t : ℂ) ^ (1 / 2 : ℂ) *
      (1 / ((3 * t / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ))
  have haff :
      (∑' z : ℤ × ℤ,
        RankTwoAffine.binaryGaussian (A t) (B t) (D t) (U t x y) (V t x y) z) =
      pref * (∑' z : ℤ × ℤ,
        RankTwoAffine.dualGaussian (A t) (B t) (D t) (U t x y) (V t x y) z) := by
    have h := RankTwoAffine.affine_gaussian_poisson ha hδ hO hM hD
    rw [schur_eis ht] at h
    exact h
  calc
    _ =
        C t x y * (∑' z : ℤ × ℤ,
          RankTwoAffine.binaryGaussian (A t) (B t) (D t) (U t x y) (V t x y) z) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro z
      apply shifted_eq_affine
    _ = C t x y * (pref * (∑' z : ℤ × ℤ,
          RankTwoAffine.dualGaussian (A t) (B t) (D t) (U t x y) (V t x y) z)) := by
      rw [haff]
    _ = pref * (∑' z : ℤ × ℤ,
          C t x y * RankTwoAffine.dualGaussian (A t) (B t) (D t)
            (U t x y) (V t x y) z) := by
      rw [tsum_mul_left]
      ring
    _ = _ := by
      congr 1
      apply tsum_congr
      intro z
      exact shifted_dual_term ht x y z.1 z.2

end RankTwoEisShift

end OAI
