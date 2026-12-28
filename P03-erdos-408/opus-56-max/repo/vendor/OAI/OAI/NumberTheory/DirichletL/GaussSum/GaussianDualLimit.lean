module

public import OAI.NumberTheory.DirichletL.Poisson.BinaryGaussian

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex

open scoped Topology Classical

namespace EisensteinFiberShift

def Q (x y : ℝ)  := x*x-x*y+y*y

variable (a b : ℝ)

def q  := Q a b

variable (x y : ℝ)

noncomputable def shiftX  := ((a-b)*x+b*y)/q a b

noncomputable def shiftY  := (-b*x+a*y)/q a b

theorem exact_shift (m n) (hq : q a b ≠ 0) :
    Q (x+a*m-b*n) (y+b*m+(a-b)*n) =
      q a b * Q (m+shiftX a b x y) (n+shiftY a b x y) := by
  dsimp [shiftX, shiftY, Q]
  field_simp [hq]
  dsimp [q, Q]
  ring

end EisensteinFiberShift

namespace ShortDraftLatticeCount

open ActualEisensteinCoordinates

variable (H : ℕ)

noncomputable def rowNormBall : Finset O := by
  classical
  let I : Finset ℤ := Finset.Icc (-((H : ℤ) + 1)) ((H : ℤ) + 1)
  exact (I.product I).image (fun v => eval v.1 v.2)

variable (u : O)

theorem mem_rowNormBall_of_qNat_le
    (h : qNat u ≤ H) : u ∈ rowNormBall H := by
  classical
  let a := (coords u).1
  let b := (coords u).2
  obtain ⟨ha2, hb2⟩ := coordinate_squares a b H
    (by positivity) (show q (coords u) ≤ H by
        change (q (coords u)).toNat ≤ H at h
        omega)
  unfold rowNormBall
  apply Finset.mem_image.mpr
  refine ⟨coords u, ?_, eval_coords u⟩
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩,
     Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩

theorem mem_rowNormBall_of_absNorm_le
    (h : Ideal.absNorm (Ideal.span {u}) ≤ H) :
    u ∈ rowNormBall H := by
  apply mem_rowNormBall_of_qNat_le
  simpa only [ActualEisensteinCubic.qNat_eq_absNorm_span] using h

end ShortDraftLatticeCount

namespace EisensteinGaussianPrefactor

theorem sqrt_product (t) (ht : 0 ≤ t) :
    Real.sqrt t * Real.sqrt (3*t/4) =
      Real.sqrt 3 * t / 2 := by
  rw [show 3*t/4 = (3/4:ℝ)*t by ring, Real.sqrt_mul (by norm_num), show Real.sqrt (3/4 : ℝ) = Real.sqrt 3 / 2 by
      rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  grind

end EisensteinGaussianPrefactor

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

theorem actual_oscillatory_gaussian_coordinate
    (a b m n) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let z : O := ActualEisensteinCoordinates.eval m n
    (eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc)
        (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) *
      Complex.exp (- Real.pi * η *
        ‖eisEmbedding z‖ ^ 2) =
      Complex.exp (- Real.pi *
        (η * (m*m-m*n+n*n : ℤ) -
          2 * Complex.I *
            ((-b*m*m+2*a*m*n+(b-a)*n*n : ℤ) /
              (a*a-a*b+b*b : ℤ)))) := by
  dsimp only
  rw [quadraticTraceModChar_coordinate a b m n hc, show (‖eisEmbedding (ActualEisensteinCoordinates.eval m n)‖ : ℂ)^2 = m*m-m*n+n*n by exact_mod_cast eisEmbedding_eval_norm_sq m n, ← Complex.exp_add]
  grind

end ActualEisensteinCubic

namespace EisensteinGaussianPrefactor

theorem complex_eta_times_prefactor (η q) (hη : 0 < η) (hq : 0 < q) :
    η *
      (1 / (η*q : ℝ) ^ (1/2 : ℂ)) *
      (1 / (3*(η*q)/4 : ℝ) ^ (1/2 : ℂ)) =
      ((2 / (Real.sqrt 3 * q) : ℝ) : ℂ) := by
  have ht : 0 ≤ η*q := by positivity
  rw [show ((η*q : ℝ) : ℂ) ^ (1/2 : ℂ) = Real.sqrt (η*q) by
      calc
        _ =
            _ := by norm_num
        _ = _ :=
          (Complex.ofReal_cpow ht (1/2)).symm
        _ = _ := by rw [← Real.sqrt_eq_rpow], show ((3*(η*q)/4 : ℝ) : ℂ) ^ (1/2 : ℂ) = Real.sqrt (3*(η*q)/4) by
      calc
        _ =
            ((3*(η*q)/4 : ℝ) : ℂ) ^ ((1/2 : ℝ) : ℂ) := by norm_num
        _ = _ :=
          (Complex.ofReal_cpow (by positivity) (1/2)).symm
        _ = (Real.sqrt (3*(η*q)/4) : ℂ) := by rw [← Real.sqrt_eq_rpow]]
  exact_mod_cast by
      have ht : 0 < η*q := mul_pos hη hq
      grind [sqrt_product]

end EisensteinGaussianPrefactor

namespace RankTwoLimit

theorem eisQ_nonneg (z) : 0 ≤ RankTwoPoisson.eisQ z := by
  nlinarith [RankTwoPoisson.eisQ_lower z]

private theorem eisGauss_norm (T) (z) :
    ‖RankTwoPoisson.eisGauss T z‖ =
      Real.exp (-Real.pi * T * RankTwoPoisson.eisQ z) := by
  simp [RankTwoPoisson.eisGauss, Complex.norm_exp]

noncomputable def dualTerm (T x y) (z : ℤ × ℤ)  :=
  RankTwoPoisson.eisGauss T (z.1,-z.2) * RankTwoEisShift.dualPhase z.1 z.2 x y

noncomputable def limitTerm (z : ℤ × ℤ) : ℂ :=
  if z = (0,0) then 1 else 0

variable (x y : ℝ)

private theorem dualTerm_tendsto (z) :
    Tendsto (fun T => dualTerm T x y z) atTop (𝓝 (limitTerm z)) := by
  by_cases hz : z = (0,0)
  · subst z
    simp [dualTerm, limitTerm, RankTwoPoisson.eisGauss,
      RankTwoPoisson.eisQ, RankTwoEisShift.dualPhase]
  · have hq := show 0 < RankTwoPoisson.eisQ (z.1, -z.2) by
      by_cases hm : (z.1, -z.2).1 = 0
      · have hn : (z.1, -z.2).2 ≠ 0 := by
          grind
        nlinarith [sq_pos_of_ne_zero (show ((z.1, -z.2).2 : ℝ) ≠ 0 by exact_mod_cast hn), RankTwoPoisson.eisQ_lower (z.1, -z.2)]
      · nlinarith [sq_pos_of_ne_zero (show ((z.1, -z.2).1 : ℝ) ≠ 0 by exact_mod_cast hm), RankTwoPoisson.eisQ_lower (z.1, -z.2)]
    have hc : Tendsto (fun T : ℝ => RankTwoPoisson.eisGauss T (z.1,-z.2))
        atTop (𝓝 0) := by
      have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp (show Tendsto (fun T : ℝ => -Real.pi * T * RankTwoPoisson.eisQ (z.1,-z.2)) atTop atBot by
          convert tendsto_id.const_mul_atTop_of_neg (show -Real.pi * RankTwoPoisson.eisQ (z.1,-z.2) < 0 by nlinarith [mul_pos Real.pi_pos hq]) using 1
          grind))
      have heq : (fun T : ℝ =>
          (Real.exp (-Real.pi * T * RankTwoPoisson.eisQ (z.1,-z.2)) : ℂ)) =
          fun T : ℝ => RankTwoPoisson.eisGauss T (z.1,-z.2) := by
        funext T
        simp [RankTwoPoisson.eisGauss, Complex.ofReal_exp]
      change Tendsto (fun T : ℝ =>
        (Real.exp (-Real.pi * T * RankTwoPoisson.eisQ (z.1,-z.2)) : ℂ))
        atTop (𝓝 0) at hh
      grind
    simpa [dualTerm, limitTerm, hz] using
      hc.mul_const (RankTwoEisShift.dualPhase z.1 z.2 x y)

theorem dual_sum_tendsto_one_small_t :
    Tendsto (fun t => ∑' z : ℤ × ℤ, dualTerm (4 / (3 * t)) x y z)
      (𝓝[>] 0) (𝓝 1) := by
  have h := (show Tendsto (fun T : ℝ => ∑' z : ℤ × ℤ, dualTerm T x y z) atTop (𝓝 (1 : ℂ)) by
      let e : ℤ × ℤ ≃ ℤ × ℤ :=
        Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
      have hE : Summable (fun z : ℤ × ℤ =>
          RankTwoPoisson.eisGauss 1 (z.1,-z.2)) :=
        (e.summable_iff).2 (RankTwoPoisson.eis_gauss_summable (by norm_num))
      simpa [limitTerm] using tendsto_tsum_of_dominated_convergence hE.norm
            (dualTerm_tendsto x y) (by
                filter_upwards [eventually_ge_atTop 1] with T hT z
                rw [dualTerm, norm_mul, RankTwoEisShift.dualPhase_norm, mul_one,
                  eisGauss_norm, eisGauss_norm]
                apply Real.exp_le_exp.mpr
                linarith [mul_le_mul_of_nonneg_right hT (mul_nonneg Real.pi_pos.le (eisQ_nonneg (z.1,-z.2)))])).comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).2
        tendsto_inv_nhdsGT_zero)
  simpa [Function.comp_def, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using h
