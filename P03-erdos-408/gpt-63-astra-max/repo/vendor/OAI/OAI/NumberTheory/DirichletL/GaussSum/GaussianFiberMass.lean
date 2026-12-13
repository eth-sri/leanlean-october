module

public import OAI.NumberTheory.DirichletL.Poisson.BinaryGaussian

@[expose] public noncomputable section

namespace OAI
open Filter
open scoped Topology
open Finset
open scoped Classical

namespace EisensteinFiberShift

def Q (x y : ℝ) : ℝ := x*x-x*y+y*y
def q (a b : ℝ) : ℝ := Q a b

section
variable (a b x y : ℝ)

noncomputable def shiftX : ℝ := ((a-b)*x+b*y)/q a b
noncomputable def shiftY : ℝ := (-b*x+a*y)/q a b

end

theorem exact_shift (a b x y m n : ℝ) (hq : q a b ≠ 0) :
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
  let I : Finset ℤ := Finset.Icc (-((H : ℤ) + 1)) <| (H : ℤ) + 1
  exact I.product I |>.image fun v => eval v.1 v.2

theorem mem_rowNormBall_of_qNat_le (u : O)
    (h : qNat u ≤ H) : u ∈ rowNormBall H := by
  classical
  have hq : q (coords u) ≤ (H : ℤ) := by
    change (q <| coords u).toNat ≤ H at h
    have hnonneg := qO_nonneg u
    omega
  let a := coords u |>.1
  let b := coords u |>.2
  obtain ⟨ha2, hb2⟩ := coordinate_squares a b (H : ℤ)
    (by positivity) hq
  unfold rowNormBall
  apply Finset.mem_image.mpr
  refine ⟨coords u, ?_, eval_coords u⟩
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by nlinarith [sq_nonneg (H : ℤ)], by nlinarith [sq_nonneg (H : ℤ)]⟩,
     Finset.mem_Icc.mpr ⟨by nlinarith [sq_nonneg (H : ℤ)], by nlinarith [sq_nonneg (H : ℤ)]⟩⟩

theorem mem_rowNormBall_of_absNorm_le (u : O)
    (h : Ideal.absNorm ⟮u⟯ ≤ H) :
    u ∈ rowNormBall H := by
  apply mem_rowNormBall_of_qNat_le
  simpa only [ActualEisensteinCubic.qNat_eq_absNorm_span] using h

end ShortDraftLatticeCount

namespace EisensteinGaussianPrefactor

theorem sqrt_product (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt t * Real.sqrt (3*t/4) =
      Real.sqrt 3 * t / 2 := by
  have h3 : Real.sqrt (3/4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3),
      show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [show 3*t/4 = (3/4:ℝ)*t by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/4), h3]
  grind

theorem eta_times_prefactor (η q : ℝ) (hη : 0 < η) (hq : 0 < q) :
    η * (1 / Real.sqrt (η*q)) *
      (1 / Real.sqrt (3*(η*q)/4)) =
      2 / (Real.sqrt 3 * q) := by
  have ht := mul_pos hη hq
  have hsqrt := sqrt_product (η*q) ht.le
  grind

end EisensteinGaussianPrefactor

namespace ActualEisensteinCubic
open ConcreteTraceCRT

theorem actual_oscillatory_gaussian_coordinate
    (a b m n : ℤ) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let z : O := ActualEisensteinCoordinates.eval m n
    eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc
        (Ideal.Quotient.mk ⟮c⟯ z ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding z‖ ^ 2 : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) *
        ((η : ℂ) * ((m*m-m*n+n*n : ℤ) : ℂ) -
          2 * Complex.I *
            (((-b*m*m+2*a*m*n+(b-a)*n*n : ℤ) : ℂ) /
              ((a*a-a*b+b*b : ℤ) : ℂ)))) := by
  dsimp only
  rw [quadraticTraceModChar_coordinate a b m n hc]
  rw [show (‖eisEmbedding
      <| ActualEisensteinCoordinates.eval m n‖ : ℂ)^2 =
      ((m*m-m*n+n*n : ℤ) : ℂ) by
    exact_mod_cast eisEmbedding_eval_norm_sq m n, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end ActualEisensteinCubic

namespace EisensteinGaussianPrefactor

theorem complex_eta_times_prefactor (η q : ℝ) (hη : 0 < η) (hq : 0 < q) :
    (η : ℂ) *
      (1 / ((η*q : ℝ) : ℂ) ^ (1/2 : ℂ)) *
      (1 / ((3*(η*q)/4 : ℝ) : ℂ) ^ (1/2 : ℂ)) =
      ((2 / (Real.sqrt 3 * q) : ℝ) : ℂ) := by
  have hs : 0 ≤ 3*(η*q)/4 := by positivity
  have hpow1 : ((η*q : ℝ) : ℂ) ^ (1/2 : ℂ) =
      (Real.sqrt <| η*q : ℂ) := Eq.trans
      (by norm_num)
      <| Eq.trans (Complex.ofReal_cpow (mul_pos hη hq).le (1/2 : ℝ)).symm <| by rw [← Real.sqrt_eq_rpow]
  have hpow2 : ((3*(η*q)/4 : ℝ) : ℂ) ^ (1/2 : ℂ) =
      (Real.sqrt <| 3*(η*q)/4 : ℂ) := Eq.trans
      (by norm_num)
      <| Eq.trans (Complex.ofReal_cpow hs (1/2 : ℝ)).symm <| by rw [← Real.sqrt_eq_rpow]
  rw [hpow1, hpow2]
  exact_mod_cast eta_times_prefactor η q hη hq

end EisensteinGaussianPrefactor

namespace RankTwoLimit

section

private theorem eisQ_nonneg (z : ℤ × ℤ) : 0 ≤ RankTwoPoisson.eisQ z := by
  have h := RankTwoPoisson.eisQ_lower z
  nlinarith [sq_nonneg (z.1 : ℝ), sq_nonneg (z.2 : ℝ)]

private theorem eisQ_pos {z : ℤ × ℤ} (hz : z ≠ (0,0)) :
    0 < RankTwoPoisson.eisQ z := by
  by_cases hm : z.1 = 0
  · have hn : z.2 ≠ 0 := fun h0 => hz <| Prod.ext hm h0
    have hnR : (z.2 : ℝ) ≠ 0 := by exact_mod_cast hn
    have h := RankTwoPoisson.eisQ_lower z
    nlinarith [sq_pos_of_ne_zero hnR]
  · have hmR : (z.1 : ℝ) ≠ 0 := by exact_mod_cast hm
    have h := RankTwoPoisson.eisQ_lower z
    nlinarith [sq_pos_of_ne_zero hmR, sq_nonneg (z.2 : ℝ)]

section
variable (T : ℝ) (x y : ℝ) (z : ℤ × ℤ)

private theorem eisGauss_norm :
    ‖RankTwoPoisson.eisGauss T z‖ =
      Real.exp (-Real.pi * T * RankTwoPoisson.eisQ z) := by
  simp [RankTwoPoisson.eisGauss, Complex.norm_exp]

noncomputable def dualTerm : ℂ :=
  RankTwoPoisson.eisGauss T (z.1,-z.2) * RankTwoEisShift.dualPhase z.1 z.2 x y

end

noncomputable def limitTerm (z : ℤ × ℤ) : ℂ :=
  if z = (0,0) then 1 else 0

private theorem dualTerm_tendsto (x y : ℝ) (z : ℤ × ℤ) :
    Tendsto (dualTerm · x y z) atTop <| 𝓝 <| limitTerm z := by
  by_cases hz : z = (0,0)
  · subst z
    simp [dualTerm, limitTerm, RankTwoPoisson.eisGauss,
      RankTwoPoisson.eisQ, RankTwoEisShift.dualPhase]
  · have hz' : (z.1,-z.2) ≠ ((0,0) : ℤ × ℤ) := by
      intro h
      apply hz
      exact Prod.ext (by simpa using congrArg Prod.fst h) <| by simpa using congrArg Prod.snd h
    have hneg : -Real.pi * RankTwoPoisson.eisQ (z.1,-z.2) < 0 := by
      nlinarith [mul_pos Real.pi_pos (eisQ_pos hz')]
    have harg : Tendsto
        (-Real.pi * · * RankTwoPoisson.eisQ (z.1,-z.2))
        atTop atBot := by
      convert tendsto_id.const_mul_atTop_of_neg hneg using 1
      ext T
      simp [mul_assoc, mul_comm]
    have hexp := Real.tendsto_exp_atBot.comp harg
    have hc : Tendsto (RankTwoPoisson.eisGauss · (z.1,-z.2))
        atTop <| 𝓝 (0 : ℂ) := by
      have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp hexp
      have heq : (fun T : ℝ =>
          ((Real.exp <| -Real.pi * T * RankTwoPoisson.eisQ (z.1,-z.2) : ℝ) : ℂ)) =
          (RankTwoPoisson.eisGauss · (z.1,-z.2)) := by
        funext T
        simp [RankTwoPoisson.eisGauss, Complex.ofReal_exp]
      change Tendsto (fun T : ℝ =>
        ((Real.exp <| -Real.pi * T * RankTwoPoisson.eisQ (z.1,-z.2) : ℝ) : ℂ))
        atTop <| 𝓝 (0 : ℂ) at hh
      rw [heq] at hh
      exact hh
    simpa [dualTerm, limitTerm, hz] using
      hc.mul_const <| RankTwoEisShift.dualPhase z.1 z.2 x y

theorem dual_sum_tendsto_one (x y : ℝ) :
    Tendsto (∑' z : ℤ × ℤ, dualTerm · x y z)
      atTop <| 𝓝 (1 : ℂ) := by
  let e :=
    Equiv.prodCongr (Equiv.refl ℤ) <| Equiv.neg ℤ
  have hE : Summable fun z : ℤ × ℤ =>
      RankTwoPoisson.eisGauss 1 (z.1,-z.2) :=
    (e.summable_iff).2 <| RankTwoPoisson.eis_gauss_summable <| by norm_num
  have h := tendsto_tsum_of_dominated_convergence hE.norm
    (dualTerm_tendsto x y) <| by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT z
      rw [dualTerm, norm_mul, RankTwoEisShift.dualPhase_norm, mul_one,
        eisGauss_norm, eisGauss_norm]
      have hq := eisQ_nonneg (z.1,-z.2)
      have hpq : 0 ≤ Real.pi * RankTwoPoisson.eisQ (z.1,-z.2) :=
        mul_nonneg Real.pi_pos.le hq
      have hm := mul_le_mul_of_nonneg_right hT hpq
      apply Real.exp_le_exp.mpr
      nlinarith [hm]
  simpa [limitTerm] using h

end

theorem dual_sum_tendsto_one_small_t (x y : ℝ) :
    Tendsto (fun t : ℝ => ∑' z : ℤ × ℤ, dualTerm (4 / (3 * t)) x y z)
      (𝓝[>] (0 : ℝ)) <| 𝓝 (1 : ℂ) := by
  have h := dual_sum_tendsto_one x y |>.comp <| tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 4 / 3) |>.2
      tendsto_inv_nhdsGT_zero
  simpa [Function.comp_def, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using h

end RankTwoLimit
open Complex

namespace ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT

theorem breveE_real_trace_div (r : ℝ) (u v : ℤ) :
    ShortDraftTrace.breveE
      (((u : ℂ) + (v : ℂ) * omega3) / eisLam / (r : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) / (r : ℂ)) := by
  have hL : ((u : ℂ) + (v : ℂ) * omega3) / eisLam +
      star (((u : ℂ) + (v : ℂ) * omega3) / eisLam) = (v : ℂ) := by
    simpa only [eisLam, Complex.star_def] using (ShortDraftTrace.trace_div_lam omega3 omega3_sq
      ShortDraftTrace.omega_conj u v)
  change Complex.exp (2 * Real.pi * Complex.I *
    (((u : ℂ) + (v : ℂ) * omega3) / eisLam / (r : ℂ) +
      star (((u : ℂ) + (v : ℂ) * omega3) / eisLam / (r : ℂ)))) = _
  rw [show star (((u : ℂ) + (v : ℂ) * omega3) / eisLam / (r : ℂ)) =
      star (((u : ℂ) + (v : ℂ) * omega3) / eisLam) / (r : ℂ) by simp,
    ← add_div, hL]
  congr 1
  ring

theorem breveE_real_trace_of_O (r : ℝ) (z : O) :
    ShortDraftTrace.breveE (eisEmbedding z / eisLam / (r : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        (ActualEisensteinCoordinates.coords z |>.2 : ℂ) / (r : ℂ)) := by
  rw [← ActualEisensteinCoordinates.eval_coords z, eisEmbedding_eval]
  simp only [ShortDraftLatticeCount.coords_eval]
  exact breveE_real_trace_div r _ _

end ActualEisensteinCubic

namespace SqrtBranch

variable {a : ℂ}

private theorem arg_ne_pi_of_re_pos (ha : 0 < a.re) : a.arg ≠ Real.pi := by
  intro h
  have := Complex.arg_eq_pi_iff.mp h |>.1
  linarith

variable {r : ℝ} (ha : 0 < a.re) (hr : 0 < r)
include ha hr

theorem cpow_half_product :
    a ^ (1 / 2 : ℂ) * ((r : ℂ) / a) ^ (1 / 2 : ℂ) =
      (r : ℂ) ^ (1 / 2 : ℂ) := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hlog : Complex.log ((r : ℂ) / a) = (Real.log r : ℂ) - Complex.log a := by
    rw [div_eq_mul_inv, Complex.log_ofReal_mul hr <| inv_ne_zero ha0,
      Complex.log_inv a <| arg_ne_pi_of_re_pos ha]
    ring
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero <| div_ne_zero hr0 ha0,
    Complex.cpow_def_of_ne_zero hr0, hlog, ← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_log hr.le]
  ring

theorem prefactor_product :
    1 / a ^ (1 / 2 : ℂ) * (1 / ((r : ℂ) / a) ^ (1 / 2 : ℂ)) =
      1 / (r : ℂ) ^ (1 / 2 : ℂ) := by
  simpa [div_eq_mul_inv, mul_inv_rev, mul_comm] using
    congrArg (fun z => z⁻¹) <| cpow_half_product ha hr

end SqrtBranch

namespace ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT

theorem actual_fiber_gaussian_eq_shifted
    (a b x y m n : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) (η : ℝ) :
    Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
      (‖eisEmbedding
        <| ActualEisensteinCoordinates.eval x y +
          ActualEisensteinCoordinates.eval a b *
            ActualEisensteinCoordinates.eval m n‖ ^ 2 : ℂ)) =
      RankTwoEisShift.shifted
        (η * ((a*a-a*b+b*b : ℤ) : ℝ))
        (EisensteinFiberShift.shiftX (a : ℝ) (b : ℝ) (x : ℝ) (y : ℝ))
        (EisensteinFiberShift.shiftY (a : ℝ) (b : ℝ) (x : ℝ) (y : ℝ))
        (m,n) := by
  have hqR : EisensteinFiberShift.q (a : ℝ) (b : ℝ) ≠ 0 := by
    dsimp [EisensteinFiberShift.q, EisensteinFiberShift.Q]
    exact_mod_cast (ne_of_gt <| coordinate_norm_pos_of_nonzero a b hc)
  have hshift := EisensteinFiberShift.exact_shift
    (a : ℝ) (b : ℝ) (x : ℝ) (y : ℝ) (m : ℝ) (n : ℝ) hqR
  have hnormC : (‖eisEmbedding
      <| ActualEisensteinCoordinates.eval x y +
        ActualEisensteinCoordinates.eval a b *
          ActualEisensteinCoordinates.eval m n‖ : ℂ)^2 =
      (((a*a-a*b+b*b)*(m*m-m*n+n*n) +
        ((2*a-b)*x+(2*b-a)*y)*m +
        (-(a+b)*x+(2*a-b)*y)*n +
        (x*x-x*y+y*y) : ℤ) : ℂ) := by
    exact_mod_cast eisEmbedding_fiber_norm_sq a b x y m n
  rw [hnormC]
  dsimp [RankTwoEisShift.shifted, RankTwoEisShift.Q]
  congr 1
  dsimp [EisensteinFiberShift.Q, EisensteinFiberShift.q] at hshift
  have hshiftC := congrArg (fun v : ℝ => (v : ℂ)) hshift
  push_cast at hshiftC ⊢
  linear_combination -(Real.pi : ℂ) * (η : ℂ) * hshiftC

end ActualEisensteinCubic

namespace EisensteinAbelFiber

theorem shifted_gaussian_mass (x y : ℝ) :
    Tendsto (fun t : ℝ => (t : ℂ) *
      (∑' z : ℤ × ℤ, RankTwoEisShift.shifted t x y z))
      (𝓝[>] (0 : ℝ)) <| 𝓝 ((2 / Real.sqrt 3 : ℝ) : ℂ) := by
  have hpoint (t : ℝ) (ht : 0 < t) :
      (t : ℂ) * (∑' z : ℤ × ℤ, RankTwoEisShift.shifted t x y z) =
        ((2 / Real.sqrt 3 : ℝ) : ℂ) *
          (∑' z : ℤ × ℤ, RankTwoLimit.dualTerm (4 / (3 * t)) x y z) := by
    rw [RankTwoEisShift.shifted_eisenstein_gaussian_poisson ht x y]
    have hpre := EisensteinGaussianPrefactor.complex_eta_times_prefactor
      t 1 ht <| by norm_num
    simp only [mul_one] at hpre
    change (t : ℂ) *
        (1 / (t : ℂ) ^ (1 / 2 : ℂ) *
          (1 / ((3 * t / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          (∑' z : ℤ × ℤ,
            RankTwoLimit.dualTerm (4 / (3 * t)) x y z)) = _
    trans (t : ℂ) * (1 / (t : ℂ) ^ (1 / 2 : ℂ)) *
          (1 / ((3 * t / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          (∑' z : ℤ × ℤ,
            RankTwoLimit.dualTerm (4 / (3 * t)) x y z)
    · ring
    · rw [hpre]
  have hlim := RankTwoLimit.dual_sum_tendsto_one_small_t x y |>.const_mul
    ((2 / Real.sqrt 3 : ℝ) : ℂ)
  have heq : (fun t : ℝ => (t : ℂ) *
      (∑' z : ℤ × ℤ, RankTwoEisShift.shifted t x y z)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => ((2 / Real.sqrt 3 : ℝ) : ℂ) *
        (∑' z : ℤ × ℤ, RankTwoLimit.dualTerm (4 / (3 * t)) x y z)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hpoint t ht
  simpa using hlim.congr' heq.symm

theorem scaled_shifted_gaussian_mass (q : ℝ) (hq : 0 < q)
    (x y : ℝ) :
    Tendsto (fun η : ℝ => (η : ℂ) *
      (∑' z : ℤ × ℤ, RankTwoEisShift.shifted (η*q) x y z))
      (𝓝[>] (0 : ℝ))
      <| 𝓝 ((2 / (Real.sqrt 3 * q) : ℝ) : ℂ) := by
  have hlim := shifted_gaussian_mass x y |>.comp (by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hid : Tendsto (fun η : ℝ => η)
          (𝓝[>] (0 : ℝ)) <| 𝓝 (0 : ℝ) :=
        tendsto_id.mono_right nhdsWithin_le_nhds
      simpa using hid.mul_const q
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact mul_pos hη hq)
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  convert (hlim.const_mul <| 1 / (q : ℂ)) using 1
  · funext η
    dsimp
    push_cast
    field_simp [hqC]
  · push_cast
    field_simp [hqC]

end EisensteinAbelFiber

namespace ActualEisensteinCubic

section
open EisensteinEmbedding ConcreteTraceCRT

theorem actual_fiber_gaussian_mass (a b x y : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    Tendsto (fun η : ℝ => (η : ℂ) *
      (∑' z : ℤ × ℤ,
        Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
          (‖eisEmbedding
            <| ActualEisensteinCoordinates.eval x y +
              ActualEisensteinCoordinates.eval a b *
                ActualEisensteinCoordinates.eval z.1 z.2‖ ^ 2 : ℂ))))
      (𝓝[>] (0 : ℝ))
      <| 𝓝 ((2 / (Real.sqrt 3 *
        ((a*a-a*b+b*b : ℤ) : ℝ)) : ℝ) : ℂ) := by
  have hq : 0 < ((a*a-a*b+b*b : ℤ) : ℝ) := by
    exact_mod_cast coordinate_norm_pos_of_nonzero a b hc
  let u := EisensteinFiberShift.shiftX (a : ℝ) (b : ℝ) (x : ℝ) (y : ℝ)
  let v := EisensteinFiberShift.shiftY (a : ℝ) (b : ℝ) (x : ℝ) (y : ℝ)
  convert (EisensteinAbelFiber.scaled_shifted_gaussian_mass
    ((a*a-a*b+b*b : ℤ) : ℝ) hq u v) using 1
  funext η
  congr 1
  apply tsum_congr
  intro z
  apply actual_fiber_gaussian_eq_shifted <;> assumption

end

section
open EisensteinEmbedding ConcreteTraceCRT

def latticeCoordEquiv : O ≃ ℤ × ℤ where
  toFun := ActualEisensteinCoordinates.coords
  invFun z := ActualEisensteinCoordinates.eval z.1 z.2
  left_inv := ActualEisensteinCoordinates.eval_coords
  right_inv z := ShortDraftLatticeCount.coords_eval z.1 z.2

theorem eis_gaussian_summable {η : ℝ} (hη : 0 < η) :
    Summable fun z : O => Complex.exp <| -(Real.pi : ℂ) * (η : ℂ) *
      (‖eisEmbedding z‖ ^ 2 : ℂ) := by
  have hbase := RankTwoPoisson.eis_gauss_summable hη
  convert ((latticeCoordEquiv.summable_iff).2 hbase) using 1
  funext z
  let p := ActualEisensteinCoordinates.coords z
  rw [ActualEisensteinCoordinates.eval_coords z |>.symm]
  have hnormC : (‖eisEmbedding
      <| ActualEisensteinCoordinates.eval p.1 p.2‖ : ℂ)^2 =
      ((p.1*p.1-p.1*p.2+p.2*p.2 : ℤ) : ℂ) := by
    exact_mod_cast eisEmbedding_eval_norm_sq p.1 p.2
  rw [hnormC]
  change _ = RankTwoPoisson.eisGauss η
    (ActualEisensteinCoordinates.coords
      <| ActualEisensteinCoordinates.eval p.1 p.2)
  rw [ShortDraftLatticeCount.coords_eval]
  dsimp [RankTwoPoisson.eisGauss, RankTwoPoisson.eisQ]
  congr 1
  push_cast
  ring

theorem actual_oscillatory_kernel_summable (c : O) (hc : c ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    Summable fun z : O =>
      eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc
          (Ideal.Quotient.mk ⟮c⟯ z ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding z‖ ^ 2 : ℂ)) := by
  let := finite_quotient_span hc
  apply eis_gaussian_summable hη |>.norm.of_norm_bounded
  intro z
  simp

end

end ActualEisensteinCubic

namespace GaussianPhasePointwise

theorem exp_imag_diff_le (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) -
      Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  have heq :
      Complex.exp (Complex.I * (u : ℂ)) -
        Complex.exp (Complex.I * (v : ℂ)) =
      (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) *
        Complex.exp (Complex.I * (v : ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [heq, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u - v))

theorem exp_imag_denominator_error (θ A η : ℝ) (hA : 0 ≤ A) :
    ‖Complex.exp (Complex.I * ((θ / (1 + A * η ^ 2) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * (θ : ℂ))‖ ≤
      |θ| * (A * η ^ 2) := by
  let r := 1 + A * η ^ 2
  have hAη : 0 ≤ A * η ^ 2 := mul_nonneg hA <| sq_nonneg _
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hrpos := lt_of_lt_of_le zero_lt_one hr
  have hdiff : |θ / r - θ| = |θ| * ((r - 1) / r) := by
    rw [show θ / r - θ = -θ * ((r - 1) / r) by
      field_simp
      ring, abs_mul, abs_neg, abs_of_nonneg <| div_nonneg (by linarith) hrpos.le]
  have hfrac : (r - 1) / r ≤ r - 1 := by
    apply div_le_iff₀ hrpos |>.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr)]
  have hbound := exp_imag_diff_le (θ / r) θ
  dsimp [r] at hbound ⊢
  calc
    _ ≤
        _ := hbound
    _ ≤ |θ| * (A * η ^ 2) :=
      le_of_eq_of_le hdiff <| by
      have hfrac' := hfrac
      dsimp [r] at hfrac'
      nlinarith [mul_nonneg (abs_nonneg θ) (sub_nonneg.mpr hfrac')]

end GaussianPhasePointwise

namespace ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT

theorem actual_O_fiber_gaussian_mass (c r : O) (hc : c ≠ 0) :
    let a := ActualEisensteinCoordinates.coords c |>.1
    let b := ActualEisensteinCoordinates.coords c |>.2
    Tendsto (fun η : ℝ => (η : ℂ) *
      (∑' w : O, Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding <| r+c*w‖ ^ 2 : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 / (Real.sqrt 3 *
        ((a*a-a*b+b*b : ℤ) : ℝ)) : ℝ) : ℂ)) := by
  dsimp only
  let a := ActualEisensteinCoordinates.coords c |>.1
  let b := ActualEisensteinCoordinates.coords c |>.2
  let x := ActualEisensteinCoordinates.coords r |>.1
  let y := ActualEisensteinCoordinates.coords r |>.2
  have hceq : c = ActualEisensteinCoordinates.eval a b :=
    ActualEisensteinCoordinates.eval_coords c |>.symm
  have hreq : r = ActualEisensteinCoordinates.eval x y :=
    ActualEisensteinCoordinates.eval_coords r |>.symm
  have hcE : ActualEisensteinCoordinates.eval a b ≠ 0 := by
    rw [← hceq]
    exact hc
  have hmass := actual_fiber_gaussian_mass a b x y hcE
  convert hmass using 1
  funext η
  congr 1
  let W : O → ℂ := fun w => Complex.exp <| -(Real.pi : ℂ) * (η : ℂ) *
    (‖eisEmbedding <| r+c*w‖ ^ 2 : ℂ)
  have hsum := latticeCoordEquiv.symm.tsum_eq W |>.symm
  have happly (z : ℤ × ℤ) : latticeCoordEquiv.symm z =
      ActualEisensteinCoordinates.eval z.1 z.2 := rfl
  simpa only [W, hceq, hreq, happly] using hsum

theorem original_abel_gauss_limit (c : O) (hc : c ≠ 0) :
    letI : Finite <| O ⧸ ⟮c⟯ := finite_quotient_span hc
    letI : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
    let a := ActualEisensteinCoordinates.coords c |>.1
    let b := ActualEisensteinCoordinates.coords c |>.2
    let K : ℂ := ((2 / (Real.sqrt 3 *
      ((a*a-a*b+b*b : ℤ) : ℝ)) : ℝ) : ℂ)
    Tendsto (fun η : ℝ => (η : ℂ) *
      (∑' z : O,
        eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates c hc
          (Ideal.Quotient.mk ⟮c⟯ z ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
          (‖eisEmbedding z‖ ^ 2 : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 <| K * ∑ r : O ⧸ ⟮c⟯,
        eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates c hc (r ^ 2)) := by
  let := finite_quotient_span hc
  let : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
  let a := ActualEisensteinCoordinates.coords c |>.1
  let b := ActualEisensteinCoordinates.coords c |>.2
  let K := ((2 / (Real.sqrt 3 *
    ((a*a-a*b+b*b : ℤ) : ℝ)) : ℝ) : ℂ)
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc
  let W (η : ℝ) (z : O) := Complex.exp <| -(Real.pi : ℂ) * (η : ℂ) *
    (‖eisEmbedding z‖ ^ 2 : ℂ)
  have hfiber (r : O ⧸ ⟮c⟯) :
      Tendsto (fun η : ℝ => (η : ℂ) *
        (∑' w : O, W η (GaussianShiftedPartition.representative c r + c*w)))
        (𝓝[>] (0 : ℝ)) <| 𝓝 K := by
    simpa only [K, a, b, W] using
      actual_O_fiber_gaussian_mass c
        (GaussianShiftedPartition.representative c r) hc
  have hsum : Tendsto (fun η : ℝ =>
      ∑ r : O ⧸ ⟮c⟯, ψ (r ^ 2) *
        ((η : ℂ) * (∑' w : O, W η
          (GaussianShiftedPartition.representative c r + c*w))))
      (𝓝[>] (0 : ℝ))
      <| 𝓝 <| ∑ r : O ⧸ ⟮c⟯, ψ (r ^ 2) * K := by
    apply tendsto_finsetSum Finset.univ
    intro r hr
    exact hfiber r |>.const_mul <| ψ <| r ^ 2
  have hpoint (η : ℝ) (hη : 0 < η) :
      (η : ℂ) * (∑' z : O, ψ
        (Ideal.Quotient.mk ⟮c⟯ z ^ 2) * W η z) =
      ∑ r : O ⧸ ⟮c⟯, ψ (r ^ 2) *
        ((η : ℂ) * (∑' w : O, W η
          (GaussianShiftedPartition.representative c r + c*w))) := by
    have hpart := GaussianShiftedPartition.actual_quadratic_shifted_partition
      c hc (W η) <| actual_oscillatory_kernel_summable c hc hη
    change (∑' z : O, ψ (Ideal.Quotient.mk ⟮c⟯ z ^ 2) * W η z) =
      ∑ r : O ⧸ ⟮c⟯, ψ (r ^ 2) *
        ∑' w : O, W η (GaussianShiftedPartition.representative c r + c*w) at hpart
    rw [hpart, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  have heq : (fun η : ℝ => (η : ℂ) *
      (∑' z : O, ψ (Ideal.Quotient.mk ⟮c⟯ z ^ 2) * W η z)) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun η : ℝ => ∑ r : O ⧸ ⟮c⟯, ψ (r ^ 2) *
        ((η : ℂ) * (∑' w : O, W η
          (GaussianShiftedPartition.representative c r + c*w)))) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact hpoint η hη
  simpa only [K, ψ, W, Finset.mul_sum, mul_comm] using (hsum.congr' heq.symm)

end ActualEisensteinCubic

end OAI
