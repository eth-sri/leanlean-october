module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.FrequencyBlocksRadius
public import HypoellipticAleksandrov.Ambient.MatrixContraction
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MaxPrinciple
public import HypoellipticAleksandrov.Parabolic.KineticClassical
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.UniquenessMeasure
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Decay
open PDE

variable {d N : ℕ}

section
open Set Filter
open scoped Topology
private def positivePower (N : ℕ) (x : ℝ) : ℝ := (max x 0) ^ N

section
variable {N : ℕ} (hN : 2 ≤ N)
include hN

private theorem positivePower_derivative (x : ℝ) :
    HasDerivAt (positivePower N) ((N : ℝ) * positivePower (N - 1) x) x := by
  have hNm : N - 1 ≠ 0 := by omega
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : positivePower N =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [positivePower, max_eq_right hy.le, show N ≠ 0 by omega]
    have hd := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
    simpa [positivePower, max_eq_right hx.le, hNm] using hd
  · have hp : HasDerivWithinAt (positivePower N) 0 (Ici 0) 0 := by
      have hd := ((hasDerivAt_id (0 : ℝ)).fun_pow N).hasDerivWithinAt (s := Ici 0)
      have hd0 : HasDerivWithinAt (fun x : ℝ => x ^ N) 0 (Ici 0) 0 := by
        simpa only [Pi.pow_apply, id_eq, zero_pow hNm, mul_zero, zero_mul] using hd
      exact hd0.congr (fun y hy => by simp [positivePower, max_eq_left hy])
        (by simp [positivePower])
    have hn : HasDerivWithinAt (positivePower N) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy => by simp [positivePower, max_eq_right hy, show N ≠ 0 by omega])
        (by simp [positivePower, show N ≠ 0 by omega])
    have hu := hp.union hn
    rw [Ici_union_Iic] at hu
    simpa [positivePower, hNm] using hasDerivWithinAt_univ.mp hu
  · have heq : positivePower N =ᶠ[𝓝 x] fun y => y ^ N := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [positivePower, max_eq_left hy.le]
    simpa [positivePower, max_eq_left hx.le] using
      ((hasDerivAt_id x).pow N).congr_of_eventuallyEq heq

private theorem positivePower_deriv :
    deriv (positivePower N) = fun x => (N : ℝ) * positivePower (N - 1) x := by
  funext x
  exact (positivePower_derivative hN x).deriv

end

private theorem positivePower_continuous (N : ℕ) : Continuous (positivePower N) := by
  unfold positivePower
  exact (continuous_id.max continuous_const).pow N

private theorem positivePower_contDiff_one {N : ℕ} (hN : 2 ≤ N) :
    ContDiff ℝ 1 (positivePower N) := by
  rw [contDiff_one_iff_deriv, positivePower_deriv hN]
  exact ⟨fun x => (positivePower_derivative hN x).differentiableAt,
    continuous_const.mul (positivePower_continuous _)⟩

private theorem positivePower_contDiff_two {N : ℕ} (hN : 3 ≤ N) :
    ContDiff ℝ 2 (positivePower N) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (positivePower_derivative (by omega) x).differentiableAt, ?_, ?_⟩
  · norm_num
  · rw [positivePower_deriv (by omega)]
    exact contDiff_const.mul (positivePower_contDiff_one (by omega))


/-- A source-admissible integer gives a strictly positive barrier constant. -/
theorem exists_retention_barrier_order (d : ℕ) (hd : 1 ≤ d)
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ N : ℕ, 3 ≤ N ∧ 2 * (N - 1 : ℕ) * lam > (d : ℝ) * Lam ∧
      0 < barrierC d N lam Lam := by
  have _hd := hd
  have _hlamLam := hlamLam
  obtain ⟨n, hn⟩ := exists_nat_gt (max 3 ((d : ℝ) * Lam / (2 * lam)))
  have hn3 := (le_max_left _ _).trans_lt hn
  have hnd := (le_max_right _ _).trans_lt hn
  have hineq : (d : ℝ) * Lam < (n : ℝ) * (2 * lam) :=
    (div_lt_iff₀ (by positivity)).mp hnd
  refine ⟨n + 1, ?_, ?_, ?_⟩
  · have : 3 < n := by exact_mod_cast hn3
    omega
  · simpa only [Nat.add_sub_cancel] using (by nlinarith :
      2 * (n : ℝ) * lam > (d : ℝ) * Lam)
  · unfold barrierC
    simp
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    nlinarith [mul_pos hpos (show 0 < 2 * (n : ℝ) * lam - (d : ℝ) * Lam by linarith)]

/-- The positive-part polynomial barrier is globally twice continuously differentiable. -/
theorem retention_barrier_contDiff (hN : 3 ≤ N) (s : ℝ) :
    ContDiff ℝ 2 (barrier (d := d) N s) := by
  have hw : ContDiff ℝ 2 (fun Y : Vec d => 1 - vecNormSq Y / s ^ 2) :=
    contDiff_const.sub (contDiff_vecNormSq.of_le (by norm_num) |>.div_const _)
  exact (positivePower_contDiff_two hN).comp hw


private def radialProfile (N : ℕ) (s r : ℝ) : ℝ := positivePower N (1 - r / s ^ 2)

section
variable {N : ℕ}

private theorem radialProfile_derivative (hN : 2 ≤ N) (s r : ℝ) :
    HasDerivAt (radialProfile N s)
      (-((N : ℝ) / s ^ 2) * positivePower (N - 1) (1 - r / s ^ 2)) r := by
  have hw := ((hasDerivAt_id r).div_const (s ^ 2)).const_sub 1
  have h := (positivePower_derivative hN (1 - r / s ^ 2)).comp r hw
  exact h.congr_deriv (by ring)

private theorem radialProfile_deriv (hN : 2 ≤ N) (s : ℝ) :
    deriv (radialProfile N s) =
      fun r => -((N : ℝ) / s ^ 2) * positivePower (N - 1) (1 - r / s ^ 2) := by
  funext r
  exact (radialProfile_derivative hN s r).deriv

private theorem radialProfile_second_deriv (hN : 3 ≤ N) (s r : ℝ) :
    deriv (deriv (radialProfile N s)) r =
      ((N : ℝ) / s ^ 2) * ((N - 1 : ℕ) / s ^ 2) *
        positivePower (N - 2) (1 - r / s ^ 2) := by
  rw [radialProfile_deriv (by omega)]
  have h := (radialProfile_derivative (N := N - 1) (by omega) s r).const_mul
    (-((N : ℝ) / s ^ 2))
  have heq : (fun r => -((N : ℝ) / s ^ 2) *
      positivePower (N - 1) (1 - r / s ^ 2)) =
      (fun r => -((N : ℝ) / s ^ 2) * radialProfile (N - 1) s r) := rfl
  rw [heq, h.deriv]
  rw [show N - 1 - 1 = N - 2 by omega]
  ring

private theorem radialProfile_contDiff (hN : 3 ≤ N) (s : ℝ) :
    ContDiff ℝ 2 (radialProfile N s) :=
  (positivePower_contDiff_two hN).comp
    (contDiff_const.sub (contDiff_id.div_const _))

end

section
variable (hN : 3 ≤ N) (s : ℝ)
include hN

/-- The global gradient formula uses the literal positive part, including the boundary. -/
theorem retention_barrier_gradient (Y : Vec d) :
    classicalGradient (barrier N s) Y =
      (-2 * N / s ^ 2 * (max (1 - vecNormSq Y / s ^ 2) 0) ^ (N - 1)) • Y := by
  have h := classicalGradient_comp_vecNormSq_sub
    (m := (0 : Vec d)) (x := Y)
    ((radialProfile_derivative (by omega : 2 ≤ N) s
      (vecNormSq (Y - 0))).differentiableAt)
  simp only [sub_zero] at h
  change classicalGradient (fun y => radialProfile N s (vecNormSq y)) Y = _
  rw [h, radialProfile_deriv (by omega)]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, positivePower]
  ring

/-- The global Hessian formula uses the literal positive part through order two. -/
theorem retention_barrier_hessian (hs : 0 < s) (Y : Vec d) :
    Hess (barrier N s) Y =
      (-2 * N / s ^ 2 * (max (1 - vecNormSq Y / s ^ 2) 0) ^ (N - 1)) • (1 : Mat d) +
      ((4 * N * (N - 1 : ℕ) / s ^ 4 *
        (max (1 - vecNormSq Y / s ^ 2) 0) ^ (N - 2)) •
          Matrix.of (fun i j => Y i * Y j) : Mat d) := by
  have hs0 := hs.ne'
  ext i j
  change sliceHessian (fun y => radialProfile N s (vecNormSq y)) Y i j = _
  have h := sliceHessian_comp_vecNormSq_sub
    (m := (0 : Vec d)) (x := Y)
    (radialProfile_contDiff hN s).contDiffAt i j
  simp only [sub_zero] at h
  rw [h, radialProfile_second_deriv hN, radialProfile_deriv (by omega)]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    positivePower, Pi.zero_apply, sub_zero, Matrix.of_apply]
  generalize max (1 - vecNormSq Y / s ^ 2) 0 = w
  split_ifs <;> field_simp [hs0] <;> ring

/-- The source retention polynomial, including its boundary jets. -/
theorem retention_polynomial_barrier (hs : 0 < s) :
    ContDiff ℝ 2 (barrier (d := d) N s) ∧
    (∀ Y : Vec d, 0 ≤ barrier N s Y ∧ barrier N s Y ≤ 1) ∧ barrier (d := d) N s 0 = 1 ∧
    (∀ Y : Vec d, Y ∈ euclideanBall 0 s →
      classicalGradient (barrier N s) Y =
        (-2 * N / s ^ 2 * (1 - vecNormSq Y / s ^ 2) ^ (N - 1)) • Y ∧
      Hess (barrier N s) Y =
        (-2 * N / s ^ 2 * (1 - vecNormSq Y / s ^ 2) ^ (N - 1)) • (1 : Mat d) +
        ((4 * N * (N - 1 : ℕ) / s ^ 4 *
          (1 - vecNormSq Y / s ^ 2) ^ (N - 2)) •
            Matrix.of (fun i j => Y i * Y j) : Mat d)) ∧
    (∀ Y : Vec d, Y ∉ euclideanBall 0 s →
      barrier N s Y = 0 ∧ classicalGradient (barrier N s) Y = 0 ∧
        Hess (barrier N s) Y = 0) := by
  have hs2 := sq_pos_of_pos hs
  have hpow1 : N - 1 ≠ 0 := by omega
  have hpow2 : N - 2 ≠ 0 := by omega
  refine ⟨retention_barrier_contDiff hN s, ?_, ?_, ?_, ?_⟩
  · intro Y
    have h0 : 0 ≤ max (1 - vecNormSq Y / s ^ 2) 0 := le_max_right _ _
    have h1 : max (1 - vecNormSq Y / s ^ 2) 0 ≤ 1 := by
      have hsq := vecNormSq_nonneg Y
      have hdiv := div_nonneg hsq hs2.le
      exact max_le (by linarith) zero_le_one
    exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩
  · simp [barrier, vecNormSq, vecDot]
  · intro Y hY
    have hY' : vecNormSq Y < s ^ 2 := by
      simpa only [euclideanBall, euclideanSqDist, mem_ofPred_eq, sub_zero] using hY
    have hw : 0 ≤ 1 - vecNormSq Y / s ^ 2 := by
      have := (div_lt_one hs2).mpr hY'
      linarith
    rw [retention_barrier_gradient hN s Y, retention_barrier_hessian hN s hs Y,
      max_eq_left hw]
    exact ⟨rfl, rfl⟩
  · intro Y hY
    have hY' : s ^ 2 ≤ vecNormSq Y := by
      simpa only [euclideanBall, euclideanSqDist, mem_ofPred_eq,
        sub_zero, not_lt] using hY
    have hw : 1 - vecNormSq Y / s ^ 2 ≤ 0 := by
      have := (one_le_div hs2).mpr hY'
      linarith
    rw [retention_barrier_gradient hN s Y, retention_barrier_hessian hN s hs Y]
    simp [barrier, max_eq_right hw, show N ≠ 0 by omega, hpow1, hpow2]
end

end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Matrix
open scoped MatrixOrder BigOperators
section
variable {d : ℕ}

private theorem trace_upper {Lam : ℝ} {A : Mat d}
    (hhi : A ≤ Lam • (1 : Mat d)) : A.trace ≤ (d : ℝ) * Lam := by
  have hgap := Matrix.le_iff.mp hhi
  have htrace := hgap.trace_nonneg
  simp at htrace
  linarith

private theorem contraction_one (A : Mat d) :
    matrixContraction A 1 = A.trace := by
  classical
  simp [matrixContraction, Matrix.trace, Matrix.diag, Matrix.one_apply]

private theorem contraction_outer (A : Mat d) (Y : Vec d) :
    matrixContraction A (Matrix.of (fun i j => Y i * Y j)) = vecDot Y (A *ᵥ Y) := by
  classical
  unfold matrixContraction vecDot Matrix.mulVec dotProduct
  simp only [Matrix.of_apply]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end

/-- The source second-order bound under its standing positive ellipticity assumptions. -/
theorem retention_barrier_second_order (hN : 3 ≤ N)
    (lam Lam s : ℝ) (hs : 0 < s) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (A : Mat d) (hA : A.IsSymm) (hlo : lam • (1 : Mat d) ≤ A)
    (hhi : A ≤ Lam • (1 : Mat d))
    (Y : Vec d) (hY : Y ∈ euclideanBall 0 s) :
    -(2 * N * d * Lam / s ^ 2) * barrier N s Y +
      (barrierC d N lam Lam / s ^ 4) *
        (1 - vecNormSq Y / s ^ 2) ^ (N - 2) * vecNormSq Y ≤
      matrixContraction A (Hess (barrier N s) Y) := by
  have _hA := hA
  have hLam := (hlam.trans_le hlamLam).le
  have hs2 := sq_pos_of_pos hs
  have hR := vecNormSq_nonneg Y
  have hY' : vecNormSq Y < s ^ 2 := by
    simpa only [euclideanBall, euclideanSqDist, Set.mem_ofPred_eq, sub_zero] using hY
  set w := 1 - vecNormSq Y / s ^ 2 with hw
  have hw0 : 0 ≤ w := by
    have := (div_lt_one hs2).mpr hY'
    dsimp [w]; linarith
  have hw1 : w ≤ 1 := by
    have := div_nonneg hR hs2.le
    dsimp [w]; linarith
  have htrace := trace_upper hhi
  have hquad := vecDot_mulVec_lower_of_loewner hlo Y
  have hgradH := (retention_polynomial_barrier hN s hs).2.2.2.1 Y hY
  rw [hgradH.2, matrixContraction_add_right, matrixContraction_smul_right,
    matrixContraction_smul_right, contraction_one, contraction_outer]
  change _ ≤ (-2 * N / s ^ 2 * w ^ (N - 1)) * A.trace +
    (4 * N * (N - 1 : ℕ) / s ^ 4 * w ^ (N - 2)) * vecDot Y (A *ᵥ Y)
  have hneg : -2 * (N : ℝ) / s ^ 2 * w ^ (N - 1) ≤ 0 := by
    have hnonneg : 0 ≤ 2 * (N : ℝ) / s ^ 2 * w ^ (N - 1) := by positivity
    convert neg_nonpos.mpr hnonneg using 1; ring
  have hpos : 0 ≤ 4 * (N : ℝ) * (N - 1 : ℕ) / s ^ 4 * w ^ (N - 2) := by
    positivity
  have ht := mul_le_mul_of_nonpos_left htrace hneg
  have hq := mul_le_mul_of_nonneg_left hquad hpos
  apply le_trans _ (add_le_add ht hq)
  have hpow1 : w ^ (N - 1) = w ^ (N - 2) * w := by
    rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
  have hpow2 : w ^ N = w ^ (N - 2) * w ^ 2 := by
    calc
      w ^ N = w ^ ((N - 2) + 2) := congrArg (fun k => w ^ k) (by omega)
      _ = w ^ (N - 2) * w ^ 2 := pow_add _ _ _
  have hrem : 0 ≤ (2 * (N : ℝ) * d * Lam / s ^ 4) *
      w ^ (N - 2) * vecNormSq Y * (1 - w) := by
    positivity
  have hid : vecNormSq Y = s ^ 2 * (1 - w) := by
    dsimp [w]
    field_simp [hs.ne']
    ring
  calc
    _ = (-2 * N / s ^ 2 * w ^ (N - 1)) * ((d : ℝ) * Lam) +
        (4 * N * (N - 1 : ℕ) / s ^ 4 * w ^ (N - 2)) * (lam * vecNormSq Y) -
        (2 * (N : ℝ) * d * Lam / s ^ 4) * w ^ (N - 2) *
          vecNormSq Y * (1 - w) := by
      unfold barrier barrierC
      rw [max_eq_left hw0, hpow1, hpow2, hid]
      field_simp [hs.ne']
      ring
    _ ≤ _ := sub_le_self _ hrem


private theorem young_of_square {X U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hX : X ^ 2 ≤ 4 * U * V) : X ≤ U + V := by
  nlinarith [sq_nonneg (U - V)]

section
variable (hN : 3 ≤ N) (lam Lam s H : ℝ) (hs : 0 < s)
include hN hs

private theorem barrier_drift_absorption (hc : 0 < barrierC d N lam Lam)
    (a Y : Vec d) (ha : vecEuclideanNorm a ≤ H)
    (hY : Y ∈ euclideanBall 0 s) :
    vecDot a (classicalGradient (barrier N s) Y) ≤
      (barrierC d N lam Lam / s ^ 4) *
        (1 - vecNormSq Y / s ^ 2) ^ (N - 2) * vecNormSq Y +
      ((N : ℝ) ^ 2 * H ^ 2 / barrierC d N lam Lam) * barrier N s Y := by
  have hs2 := sq_pos_of_pos hs
  have hR := vecNormSq_nonneg Y
  have hY' : vecNormSq Y < s ^ 2 := by
    simpa only [euclideanBall, euclideanSqDist, Set.mem_ofPred_eq, sub_zero] using hY
  set w := 1 - vecNormSq Y / s ^ 2 with hw
  have hw0 : 0 ≤ w := by
    have := (div_lt_one hs2).mpr hY'
    dsimp [w]; linarith
  have hH := (vecEuclideanNorm_nonneg a).trans ha
  have hnorm : vecNormSq a ≤ H ^ 2 := by
    have hn := vecEuclideanNorm_nonneg a
    have heq := vecEuclideanNorm_sq a
    nlinarith
  have hCS :=
    (sq_vecDot_le_vecNormSq_mul_vecNormSq a Y).trans
      (mul_le_mul_of_nonneg_right hnorm hR)
  have hgrad := (retention_polynomial_barrier hN s hs).2.2.2.1 Y hY
  have hdot : vecDot a (classicalGradient (barrier N s) Y) =
      (-2 * N / s ^ 2 * w ^ (N - 1)) * vecDot a Y := by
    rw [hgrad.1]
    unfold vecDot
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hψ : barrier N s Y = w ^ N := by
    unfold barrier
    rw [max_eq_left hw0]
  have hpow : (w ^ (N - 1)) ^ 2 = w ^ (N - 2) * w ^ N := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hsq := mul_le_mul_of_nonneg_left hCS
    (sq_nonneg (-2 * (N : ℝ) / s ^ 2 * w ^ (N - 1)))
  have hid : (-2 * (N : ℝ) / s ^ 2 * w ^ (N - 1)) ^ 2 *
      (H ^ 2 * vecNormSq Y) =
      4 * ((barrierC d N lam Lam / s ^ 4) * w ^ (N - 2) * vecNormSq Y) *
        (((N : ℝ) ^ 2 * H ^ 2 / barrierC d N lam Lam) * w ^ N) := by
    rw [mul_pow, hpow]
    field_simp [hs.ne', hc.ne']
    ring
  rw [hdot, hψ]
  apply young_of_square (by positivity) (by positivity)
  rw [mul_pow, hid.symm]
  exact hsq

/-- Young absorption gives the source global drift inequality. -/
theorem retention_barrier_drift_inequality (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hc : 0 < barrierC d N lam Lam) (A : Mat d) (hA : A.IsSymm)
    (hlo : lam • (1 : Mat d) ≤ A) (hhi : A ≤ Lam • (1 : Mat d))
    (a Y : Vec d) (ha : vecEuclideanNorm a ≤ H) :
    -barrierRate d N lam Lam s H * barrier N s Y ≤
      matrixContraction A (Hess (barrier N s) Y) -
        vecDot a (classicalGradient (barrier N s) Y) := by
  by_cases hY : Y ∈ euclideanBall 0 s
  · have hsecond := retention_barrier_second_order hN lam Lam s hs hlam hlamLam
      A hA hlo hhi Y hY
    have hyoung := barrier_drift_absorption hN lam Lam s H hs hc a Y ha hY
    unfold barrierRate
    linarith
  · obtain ⟨hψ, hgrad, hHess⟩ := (retention_polynomial_barrier hN s hs).2.2.2.2 Y hY
    rw [hψ, hgrad, hHess]
    simp [matrixContraction, vecDot]
end

end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter MeasureTheory HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped Topology MatrixOrder
/-- The explicit retention rate has the stated structural upper bound. -/
theorem retention_rate_uniform (hN : 3 ≤ N)
    (lam Lam ρ H : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hρ : 0 < ρ) (hc : 0 < barrierC d N lam Lam) :
    barrierRate d N lam Lam ρ H ≤
      (2 * N * d * Lam + (N : ℝ) ^ 2 / barrierC d N lam Lam) * (ρ⁻¹ ^ 2 + H ^ 2) := by
  have _hN := hN
  have _hρ := hρ
  have hLam := (hlam.trans_le hlamLam).le
  have hA : 0 ≤ 2 * (N : ℝ) * d * Lam := by positivity
  have hB : 0 ≤ (N : ℝ) ^ 2 / barrierC d N lam Lam := by positivity
  have h1 := mul_nonneg hA (sq_nonneg H)
  have h2 : 0 ≤ ((N : ℝ) ^ 2 / barrierC d N lam Lam) * ρ⁻¹ ^ 2 :=
    mul_nonneg hB (sq_nonneg _)
  unfold barrierRate
  simp only [div_eq_mul_inv, inv_pow] at h1 h2 ⊢
  nlinarith
end

end HypoellipticAleksandrov.KineticAleksandrov.Decay
