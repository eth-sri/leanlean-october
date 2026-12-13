/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Upsilon.FullShifts
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

section

/-!
# Zero structure of the entire Upsilon function

The first reciprocal-Gamma shift gives the zero lattice and its local orders.
-/

open Complex Filter Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

private def upsilonB (γ : ℝ) : ℂ := ((γ / 2 : ℝ) : ℂ)

private def upsilonLeftFactor (γ : ℝ) : ℂ → ℂ :=
  (fun z : ℂ => upsilonB γ ^ ((γ : ℂ) * z - 1) *
    Complex.Gamma (1 - upsilonB γ * z)) *
  (fun z => (Complex.Gamma (upsilonB γ * z))⁻¹)

private theorem upsilonB_cast (γ : ℝ) : upsilonB γ = (γ / 2) := Complex.ofReal_div γ 2

private def upsilonShiftN (γ : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ) * upsilonB γ

private theorem upsilonShiftN_re (γ : ℝ) (n : ℕ) :
    (upsilonShiftN γ n).re = n * (γ / 2) := by
  simp [upsilonShiftN, upsilonB, Complex.mul_re]

private theorem upsilonShiftN_succ (γ : ℝ) (n : ℕ) :
    upsilonShiftN γ (n + 1) = upsilonShiftN γ n + upsilonB γ := by
  simp [upsilonShiftN, Nat.cast_add]
  ring

private theorem reciprocalGamma_hasDerivAt_zero :
    HasDerivAt (fun z => (Complex.Gamma z)⁻¹) 1 0 := by
  have hGamma := Complex.tendsto_self_mul_Gamma_nhds_zero
  have hInv := hGamma.inv₀ (by norm_num)
  have hDiffSlope : Tendsto
      (fun z => z⁻¹ • ((Complex.Gamma z)⁻¹ - (Complex.Gamma 0)⁻¹))
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using (tendsto_congr' (by
      filter_upwards [(hGamma.eventually (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0)))] with z hz
      have hz0 : z ≠ 0 := by
        intro h
        subst z
        simp at hz
      field_simp [hz0, (mul_ne_zero_iff.mp hz).2])).mp hInv
  exact (hasDerivAt_iff_tendsto_slope_zero).mpr (by simpa using hDiffSlope)

private theorem differentiableAt_upsilonLeftUnitFactor
    (hγ : 0 < γ) :
    DifferentiableAt ℂ
      (fun z : ℂ => upsilonB γ ^ (γ * z - 1) *
        Complex.Gamma (1 - upsilonB γ * z)) 0 := by
  have hb : upsilonB γ ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero hγ.ne' (by norm_num)
  have hpow : DifferentiableAt ℂ
      (fun z : ℂ => upsilonB γ ^ (γ * z - 1)) 0 := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    · exact Or.inl hb
  have hGammaOne : DifferentiableAt ℂ Complex.Gamma 1 := by
    exact Complex.differentiableAt_Gamma_one
  have harg : DifferentiableAt ℂ (1 - upsilonB γ * ·) 0 := by
    fun_prop
  have hGammaComp : DifferentiableAt ℂ
      (fun z => Complex.Gamma (1 - upsilonB γ * z)) 0 := by
    have hGammaAt : DifferentiableAt ℂ Complex.Gamma
        (1 - upsilonB γ * 0) := by
      simpa using hGammaOne
    exact DifferentiableAt.fun_comp' 0
      hGammaAt harg
  fun_prop

private theorem upsilonLeftFactor_hasDerivAt_zero
    (hγ : 0 < γ) : HasDerivAt (upsilonLeftFactor γ) 1 0 := by
  have hb : upsilonB γ ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero hγ.ne' (by norm_num)
  have hA := (differentiableAt_upsilonLeftUnitFactor hγ).hasDerivAt.mul (by
    have hRecipAt : HasDerivAt (fun z => (Complex.Gamma z)⁻¹) 1
        (upsilonB γ * 0) := by
      simpa using reciprocalGamma_hasDerivAt_zero
    simpa only [Function.comp_def, one_mul] using
      HasDerivAt.comp _ hRecipAt (hasDerivAt_const_mul (upsilonB γ)))
  simpa [upsilonLeftFactor, Complex.Gamma_zero, Complex.Gamma_one,
    Complex.cpow_neg, hb] using hA

/-- The derivative at zero is the value one half-period to the right. -/
theorem IsUpsilon.deriv_zero {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) : deriv U 0 = U (γ / 2) := by
  have hFactor0 : upsilonLeftFactor γ 0 = 0 := by
    simp [upsilonLeftFactor, Complex.Gamma_zero]
  have hProd' : HasDerivAt
      (upsilonLeftFactor γ * fun z => U (z + upsilonB γ))
      (U (upsilonB γ)) 0 := by
    have hFactor0 : upsilonLeftFactor γ 0 = 0 := by
      simp [upsilonLeftFactor, Complex.Gamma_zero]
    simpa [hFactor0] using (upsilonLeftFactor_hasDerivAt_zero hγ).mul (DifferentiableAt.fun_comp' 0 (f := fun z : ℂ => z + upsilonB γ)
      (g := U) (hU.1 (0 + upsilonB γ)) (by fun_prop)).hasDerivAt
  refine Eq.trans (hProd'.congr_of_eventuallyEq ?_).deriv ?_
  · filter_upwards [(Complex.isOpen_re_lt (2 / γ)).mem_nhds (by
      dsimp
      have hbound : 0 < 2 / γ := by positivity
      simpa using hbound)] with z hz
    have hFactorEq : upsilonLeftFactor γ z * U (z + upsilonB γ) = U z := by
      change (upsilonB γ ^ (γ * z - 1) *
        Complex.Gamma (1 - upsilonB γ * z) *
        (Complex.Gamma (upsilonB γ * z))⁻¹ * U (z + upsilonB γ)) = U z
      rw [upsilonB_cast]
      simpa [mul_assoc] using IsUpsilon.shift_b_reciprocal hγ hγ2 hU z hz
    change _ = _
    exact hFactorEq.symm
  rw [upsilonB_cast]

private theorem IsUpsilon.left_product {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) :
    ∀ (N : ℕ) (z : ℂ),
      (∀ j ∈ Finset.range N, (z + upsilonShiftN γ j).re < 2 / γ) →
      U z = U (z + upsilonShiftN γ N) *
        ∏ j ∈ Finset.range N, upsilonLeftFactor γ (z + upsilonShiftN γ j) := by
  intro N
  induction N with
  | zero =>
      intro z hz
      simp [upsilonShiftN]
  | succ N ih =>
      intro z hstage
      have hfirst : upsilonLeftFactor γ z * U (z + upsilonB γ) = U z := by
        change (upsilonB γ ^ (γ * z - 1) *
          Complex.Gamma (1 - upsilonB γ * z) *
          (Complex.Gamma (upsilonB γ * z))⁻¹ * U (z + upsilonB γ)) = U z
        rw [upsilonB_cast]
        simpa [mul_assoc] using IsUpsilon.shift_b_reciprocal hγ hγ2 hU z (by simpa [upsilonShiftN] using hstage 0 (by simp))
      rw [← hfirst, ih (z + upsilonB γ) (by
        intro j hj
        have h := hstage _ (by
          apply Finset.mem_range.mpr
          exact Nat.succ_lt_succ (Finset.mem_range.mp hj))
        have harg : z + upsilonB γ + upsilonShiftN γ j =
            z + upsilonShiftN γ (j + 1) := by
          rw [upsilonShiftN_succ]
          ring
        exact harg ▸ h), show z + upsilonB γ + upsilonShiftN γ N =
        z + upsilonShiftN γ (N + 1) by
        rw [upsilonShiftN_succ]
        ring]
      conv_lhs => rhs; rhs; equals ∏ j ∈ Finset.range N,
        upsilonLeftFactor γ (z + upsilonShiftN γ (j + 1)) =>
        apply Finset.prod_congr rfl
        intro j hj
        conv_lhs => arg 2; equals z + upsilonShiftN γ (j + 1) =>
          rw [upsilonShiftN_succ]
          ring
      rw [Finset.prod_range_succ']
      simp only [upsilonShiftN, Nat.cast_zero, zero_mul, add_zero]
      ring

private theorem exists_upsilonShiftN_between_zero_and_B (hγ : 0 < γ) (z : ℂ)
    (hz : z.re ≤ 0) :
    ∃ N : ℕ, 0 < (z + upsilonShiftN γ N).re ∧
      (z + upsilonShiftN γ N).re ≤ γ / 2 := by
  have hb : 0 < γ / 2 := by positivity
  let y := -z.re / (γ / 2)
  have hy : 0 ≤ y := by
    exact div_nonneg (neg_nonneg.mpr hz) hb.le
  let N := Nat.floor y + 1
  have hNcast : (N : ℝ) = Nat.floor y + 1 := by simp [N]
  have hylt : y < N := by
    exact hNcast ▸ Nat.lt_floor_add_one y
  have hNle : N ≤ y + 1 := by
    rw [hNcast]
    have hfloor := Nat.floor_le hy
    linarith
  have hzy : z.re = -(y * (γ / 2)) := by
    dsimp [y]
    field_simp [ne_of_gt hb]
  refine ⟨N, ?_, ?_⟩
  · rw [Complex.add_re, upsilonShiftN_re]
    have hmul := mul_lt_mul_of_pos_right hylt hb
    rw [hzy]
    linarith only [hmul]
  · rw [Complex.add_re, upsilonShiftN_re]
    have hmul := mul_le_mul_of_nonneg_right hNle hb.le
    rw [hzy]
    linarith only [hmul]

private theorem upsilon_arg_eq_lattice_iff (hγ : 0 < γ) (j n : ℕ) (z : ℂ) :
    upsilonB γ * (z + upsilonShiftN γ j) = -n ↔
      z = -(j * (γ / 2) + n * (2 / γ) : ℝ) := by
  have hb : upsilonB γ ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (div_pos hγ (by norm_num)).ne'
  have hshiftCast : upsilonShiftN γ j =
      (j * (γ / 2) : ℝ) := by
    exact (Complex.ofReal_mul _ _).symm
  have hdivCast : n / upsilonB γ =
      (n / (γ / 2) : ℝ) := (Complex.ofReal_div _ _).symm
  constructor
  · intro harg
    have hsolve : z = -n / upsilonB γ - upsilonShiftN γ j := by
      trans 1 * z
      · simp
      trans (upsilonB γ)⁻¹ * (upsilonB γ * z)
      · grind
      conv_lhs => rhs; equals -n - upsilonB γ * upsilonShiftN γ j => grind
      field_simp
    rw [neg_div, hdivCast, hshiftCast, show n / (γ / 2) = n * (2 / γ) by
      ring] at hsolve
    refine Eq.trans hsolve ?_
    push_cast
    ring
  · intro h
    rw [h, hshiftCast, upsilonB_cast]
    push_cast
    field_simp [hγ.ne']
    ring

private theorem upsilonLeftFactor_eq_zero_iff (hγ : 0 < γ) {z : ℂ}
    (hz : z.re ≤ 0) :
    upsilonLeftFactor γ z = 0 ↔
      ∃ n : ℕ, upsilonB γ * z = -n := by
  have hbR : 0 < γ / 2 := by positivity
  have hb : upsilonB γ ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact hbR.ne'
  have hGamma1 : Complex.Gamma (1 - upsilonB γ * z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.sub_re, Complex.one_re]
      conv_rhs => rhs; simp [upsilonB, Complex.mul_re]
      have hmul := mul_nonpos_of_nonneg_of_nonpos hbR.le hz
      linarith)
  have hpow : upsilonB γ ^ (γ * z - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hb)
  change (upsilonB γ ^ ((γ : ℂ) * z - 1) *
      Complex.Gamma (1 - upsilonB γ * z)) *
      (Complex.Gamma (upsilonB γ * z))⁻¹ = 0 ↔ _
  grind

private theorem IsUpsilon.zero_left_iff {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) (hz : z.re ≤ 0) :
    U z = 0 ↔ ∃ m n : ℕ, z = -(m * (γ / 2) + n * (2 / γ) : ℝ) := by
  obtain ⟨N, hEnd0, hEndB⟩ := exists_upsilonShiftN_between_zero_and_B hγ z hz
  have hbpos : 0 < γ / 2 := by positivity
  have hStageLe : ∀ j ∈ Finset.range N,
      (z + upsilonShiftN γ j).re ≤ 0 := by
    intro j hj
    have hmul := mul_le_mul_of_nonneg_right
      (show (j : ℝ) + 1 ≤ N by exact_mod_cast Nat.succ_le_iff.mpr (Finset.mem_range.mp hj))
      (show 0 ≤ γ / 2 by positivity)
    rw [add_mul] at hmul
    have hstep : (z + upsilonShiftN γ j).re + γ / 2 ≤
        (z + upsilonShiftN γ N).re := by
      rw [Complex.add_re, Complex.add_re, upsilonShiftN_re, upsilonShiftN_re]
      linarith
    linarith [hstep, hEndB]
  have hEndNe : U (z + upsilonShiftN γ N) ≠ 0 := by
    rw [hU.2 _ hEnd0 (by
      apply hEndB.trans_lt
      unfold Q
      have hpos : 0 < 2 / γ := by positivity
      linarith)]
    exact Complex.exp_ne_zero _
  have hUzero : U z = 0 ↔
      (∏ j ∈ Finset.range N,
        upsilonLeftFactor γ (z + upsilonShiftN γ j)) = 0 := by
    simp [IsUpsilon.left_product hγ hγ2 hU N z (by
      intro j hj
      have hjle := hStageLe j hj
      have hpos : 0 < 2 / γ := by positivity
      linarith), mul_eq_zero, hEndNe]
  constructor
  · intro hzero
    obtain ⟨j, hj, hfactor⟩ := Finset.prod_eq_zero_iff.mp (hUzero.mp hzero)
    obtain ⟨n, harg⟩ := (upsilonLeftFactor_eq_zero_iff hγ (hStageLe j hj)).mp hfactor
    have hrep := (upsilon_arg_eq_lattice_iff hγ j n z).mp harg
    grind
  · rintro ⟨m, n, hrep⟩
    let y : ℝ := -z.re / (γ / 2)
    have hmle : m ≤ y := by
      apply (le_div_iff₀ hbpos).2
      rw [show z.re = -(m * (γ / 2) + n * (2 / γ)) by
        exact congrArg Complex.re hrep]
      have hn : 0 ≤ n * (2 / γ) := by positivity
      linarith
    have hmN : m < N := by
      have hEnd0' : 0 < z.re + N * (γ / 2) := by
        have hEnd0'' := hEnd0
        rw [Complex.add_re, upsilonShiftN_re] at hEnd0''
        exact hEnd0''
      rw [show z.re = -(y * (γ / 2)) by
        dsimp [y]
        field_simp [ne_of_gt hbpos]] at hEnd0'
      have hyltNmul : y * (γ / 2) < N * (γ / 2) := by
        linarith
      exact_mod_cast lt_of_le_of_lt hmle (lt_of_mul_lt_mul_right hyltNmul hbpos.le)
    exact hUzero.mpr (Finset.prod_eq_zero_iff.mpr ⟨m, Finset.mem_range.mpr hmN, (upsilonLeftFactor_eq_zero_iff hγ (hStageLe m (by
      apply Finset.mem_range.mpr
      exact hmN))).2 ⟨n, (upsilon_arg_eq_lattice_iff hγ m n z).2 hrep⟩⟩)

/-- The zeros are the two reflected negative reciprocal-Gamma lattices. -/
theorem IsUpsilon.eq_zero_iff {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) :
    U z = 0 ↔ ∃ m n : ℕ, z = -(m * (γ / 2) + n * (2 / γ) : ℝ) ∨
      z = (Q γ + m * (γ / 2) + n * (2 / γ) : ℝ) := by
  constructor
  · intro hz
    by_cases hleft : z.re ≤ 0
    · obtain ⟨m, n, hrep⟩ :=
        (IsUpsilon.zero_left_iff hγ hγ2 hU z hleft).mp hz
      grind
    · by_cases hmid : z.re < Q γ
      · have hexpZero : Complex.exp (upsilonLog γ z) = 0 := by
          simpa [hz] using (hU.2 z (lt_of_not_ge hleft) hmid).symm
        exact (Complex.exp_ne_zero _ hexpZero).elim
      · have hreflectRe : (Q γ - z).re ≤ 0 := by
          rw [Complex.sub_re, Complex.ofReal_re]
          linarith
        obtain ⟨m, n, hrep⟩ :=
          (IsUpsilon.zero_left_iff hγ hγ2 hU _ hreflectRe).mp (IsUpsilon.reflect hγ hγ2 hU z ▸ hz)
        have hright : z = (Q γ + m * (γ / 2) + n * (2 / γ) : ℝ) := by
          trans Q γ - (Q γ - z)
          · ring
          rw [hrep]
          push_cast
          ring
        grind
  · rintro ⟨m, n, hrep | hrep⟩
    · exact (IsUpsilon.zero_left_iff hγ hγ2 hU z (by
        simp only [hrep, Complex.neg_re, Complex.ofReal_re]
        apply neg_nonpos.mpr
        positivity)).2 ⟨m, n, hrep⟩
    · have hreflectRep : Q γ - z =
          -(m * (γ / 2) + n * (2 / γ) : ℝ) := by
        rw [hrep]
        push_cast
        ring
      refine (IsUpsilon.reflect hγ hγ2 hU z).symm.trans ((IsUpsilon.zero_left_iff hγ hγ2 hU
        _ ?_).2
        ⟨m, n, hreflectRep⟩)
      simp only [hreflectRep, Complex.neg_re, Complex.ofReal_re]
      exact neg_nonpos.mpr (by positivity)

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Complex Filter MeasureTheory Set Topology

/-!
# Joint parameter and argument continuity of the entire Upsilon family
-/

private def jointToComplex (p : (ℝ × ℂ) × ℝ) : (ℂ × ℂ) × ℂ :=
  (((p.1.1 : ℂ), p.1.2), (p.2 : ℂ))

private def jointComplexNumerator (q : (ℂ × ℂ) × ℂ) : ℂ :=
  let w := q.1.1 / 4 + q.1.1⁻¹ - q.1.2
  w ^ 2 * Complex.exp (-q.2) *
      (Complex.sinh (q.2 * q.1.1 / 4) * Complex.sinh (q.2 / q.1.1)) -
    Complex.sinh (w * (q.2 / 2)) ^ 2

private def jointCanceledNumerator (p : (ℝ × ℂ) × ℝ) : ℂ :=
  jointComplexNumerator (jointToComplex p)

private theorem jointCanceledNumerator_contDiffOn :
    ContDiffOn ℝ 3 jointCanceledNumerator {p | 0 < p.1.1} := by
  intro p hp
  have hzproj : ContDiffAt ℝ 3 (fun x : (ℝ × ℂ) × ℝ => x.1.2) p := by fun_prop
  have htproj : ContDiffAt ℝ 3 (fun x : (ℝ × ℂ) × ℝ => x.2) p := by fun_prop
  have hmap : ContDiffAt ℝ 3 jointToComplex p := by
    refine ((ContDiffAt.comp p Complex.ofRealCLM.contDiff.contDiffAt ?_).prodMk hzproj).prodMk (ContDiffAt.comp p Complex.ofRealCLM.contDiff.contDiffAt htproj)
    fun_prop
  have hq0 : (jointToComplex p).1.1 ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt hp
  have hAt : ContDiffAt ℝ 3 jointCanceledNumerator p := by
    have jointComplexNumerator_contDiffAt : ContDiffAt ℂ 3 jointComplexNumerator (jointToComplex p) := by
      unfold jointComplexNumerator
      fun_prop
    exact ContDiffAt.comp p ((jointComplexNumerator_contDiffAt).restrict_scalars ℝ) hmap
  fun_prop

private def jointThirdDerivative (q : (ℝ × ℂ) × ℝ) : ℂ :=
  iteratedFDeriv ℝ 3 jointCanceledNumerator q (fun _ : Fin 3 => ((0 : ℝ × ℂ), (1 : ℝ)))

private theorem jointCanceledNumerator_contDiffAt {q : (ℝ × ℂ) × ℝ}
    (hq : 0 < q.1.1) : ContDiffAt ℝ 3 jointCanceledNumerator q := by
  refine jointCanceledNumerator_contDiffOn.contDiffAt ((isOpen_lt continuous_const ?_).mem_nhds hq)
  fun_prop

private theorem jointThirdDerivative_eq_iteratedDeriv
    (q : (ℝ × ℂ) × ℝ) (hq : 0 < q.1.1) :
    jointThirdDerivative q =
      iteratedDeriv 3 (fun t => jointCanceledNumerator (q.1, t)) q.2 := by
  let line : ℝ → (ℝ × ℂ) × ℝ := fun t => (q.1, t)
  let v := ((0 : ℝ × ℂ), (1 : ℝ))
  have hlineD : deriv line = fun _ => v := by
    funext t
    exact ((hasDerivAt_const t q.1).prodMk (hasDerivAt_id t)).deriv
  have hline3 : iteratedDeriv 3 line q.2 = 0 := by
    rw [iteratedDeriv_succ]
    rw [show iteratedDeriv 2 line = fun _ => 0 by
      funext t
      rw [iteratedDeriv_succ]
      simp
      rw [hlineD]
      simp]
    simp
  have hcomp := iteratedDeriv_vcomp_three
    (hg := jointCanceledNumerator_contDiffAt hq)
    (hf := (by fun_prop : ContDiffAt ℝ 3 line q.2))
  rw [show iteratedDeriv 2 line q.2 = 0 by
    rw [iteratedDeriv_succ]
    simp
    rw [hlineD]
    simp,
    hline3] at hcomp
  simp only [line, hlineD] at hcomp
  conv at hcomp => rhs; lhs; lhs; rhs; equals 0 =>
    apply ContinuousMultilinearMap.map_coord_zero _ 0
    simp
  conv at hcomp => rhs; lhs; rhs; rhs; equals 0 =>
    apply ContinuousMultilinearMap.map_coord_zero _ 1
    simp
  simp at hcomp
  exact hcomp.symm

private theorem jointThirdDerivative_continuousOn :
    ContinuousOn jointThirdDerivative {p : (ℝ × ℂ) × ℝ | 0 < p.1.1} := by
  have hproj : Continuous (fun p : (ℝ × ℂ) × ℝ => p.1.1) := by fun_prop
  have heval : Continuous (fun f : ContinuousMultilinearMap ℝ
      (fun _ : Fin 3 => (ℝ × ℂ) × ℝ) ℂ =>
      f (fun _ => (0, 1))) := by
    fun_prop
  exact heval.comp_continuousOn (ContinuousOn.continuousOn_iteratedFDeriv jointCanceledNumerator_contDiffOn
    (isOpen_lt continuous_const hproj) (by norm_num))

private theorem exists_jointThirdDerivative_bound {γ₀ : ℝ} {z₀ : ℂ}
    (hγ₀ : 0 < γ₀) :
    ∃ M : ℝ, ∀ (γ : ℝ) (z : ℂ) (t : ℝ),
      γ ∈ Set.Icc (γ₀ / 2) (γ₀ + 1) → ‖z - z₀‖ ≤ 1 → t ∈ Set.Icc 0 1 →
      ‖iteratedDeriv 3 (fun s => jointCanceledNumerator ((γ, z), s)) t‖ ≤ M := by
  let K : Set ((ℝ × ℂ) × ℝ) :=
    (Set.Icc (γ₀ / 2) (γ₀ + 1) ×ˢ Metric.closedBall z₀ 1) ×ˢ Set.Icc 0 1
  have hKcompact : IsCompact K := by
    exact (isCompact_Icc.prod (isCompact_closedBall z₀ 1)).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hKcompact.exists_bound_of_continuousOn
    (jointThirdDerivative_continuousOn.mono (by
      intro p hp
      rcases hp with ⟨⟨hγ, hz⟩, ht⟩
      exact lt_of_lt_of_le (by positivity) hγ.1))
  refine ⟨M, ?_⟩
  intro γ z t hγ hz ht
  have hM' := hM ((γ, z), t) (by
    exact ⟨⟨hγ, Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hz)⟩, ht⟩)
  rw [jointThirdDerivative_eq_iteratedDeriv ((γ, z), t)
    (lt_of_lt_of_le (by positivity) hγ.1)] at hM'
  exact hM'

private def jointNumeratorAt (γ : ℝ) (z : ℂ) : ℝ → ℂ :=
  fun t => jointCanceledNumerator ((γ, z), t)

private def jointNumeratorComplexAt (γ : ℝ) (z : ℂ) : ℂ → ℂ :=
  fun t => jointComplexNumerator (((γ : ℂ), z), t)

private theorem jointNumeratorAt_eq_complex_restrict (γ : ℝ) (z : ℂ) :
    jointNumeratorAt γ z = fun t : ℝ => jointNumeratorComplexAt γ z t := by
  rfl

private theorem deriv_real_restrict (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    deriv (fun t : ℝ => F (t : ℂ)) = fun t : ℝ => deriv F (t : ℂ) := by
  funext t
  exact (hF t).hasDerivAt.comp_ofReal.deriv

private theorem jointNumeratorComplexAt_contDiff {γ : ℝ} (hγ : γ ≠ 0) (z : ℂ) :
    ContDiff ℂ 3 (jointNumeratorComplexAt γ z) := by
  have hγC := Complex.ofReal_ne_zero.mpr hγ
  change ContDiff ℂ 3 (fun t =>
    ((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) ^ 2 * Complex.exp (-t) *
        (Complex.sinh (t * (γ : ℂ) / 4) * Complex.sinh (t / (γ : ℂ))) -
      Complex.sinh (((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) * (t / 2)) ^ 2)
  fun_prop

private def jointNumeratorComplexAtDerivative (γ : ℝ) (z t : ℂ) : ℂ :=
  let w := (γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z
  w ^ 2 * Complex.exp (-t) *
      ((γ : ℂ) / 4 * Complex.cosh (t * (γ : ℂ) / 4) *
          Complex.sinh (t / (γ : ℂ)) +
        (γ : ℂ)⁻¹ * Complex.sinh (t * (γ : ℂ) / 4) *
          Complex.cosh (t / (γ : ℂ)) -
        Complex.sinh (t * (γ : ℂ) / 4) * Complex.sinh (t / (γ : ℂ))) -
    w * Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))

private theorem jointNumeratorComplexAt_deriv_eq (γ : ℝ) (z : ℂ) :
    deriv (jointNumeratorComplexAt γ z) = jointNumeratorComplexAtDerivative γ z := by
  funext t
  change deriv (fun t =>
    ((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) ^ 2 * Complex.exp (-t) *
        (Complex.sinh (t * (γ : ℂ) / 4) * Complex.sinh (t / (γ : ℂ))) -
      Complex.sinh (((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) * (t / 2)) ^ 2) t = _
  simp (disch := fun_prop) [jointNumeratorComplexAtDerivative, deriv_csinh,
    deriv_cexp]
  ring_nf

private theorem jointNumeratorComplexAt_iteratedDeriv_two_zero {γ : ℝ}
    (hγ : γ ≠ 0) (z : ℂ) :
    iteratedDeriv 2 (jointNumeratorComplexAt γ z) 0 = 0 := by
  rw [iteratedDeriv_succ]
  conv_lhs => arg 1; equals deriv (jointNumeratorComplexAt γ z) => simp
  rw [jointNumeratorComplexAt_deriv_eq]
  change deriv (fun t =>
    (γ / 4 + (γ : ℂ)⁻¹ - z) ^ 2 * Complex.exp (-t) *
        (γ / 4 * Complex.cosh (t * γ / 4) *
            Complex.sinh (t / γ) +
          (γ : ℂ)⁻¹ * Complex.sinh (t * γ / 4) *
            Complex.cosh (t / γ) -
          Complex.sinh (t * γ / 4) * Complex.sinh (t / γ)) -
      ((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) *
        Complex.sinh (((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) * (t / 2)) *
        Complex.cosh (((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) * (t / 2))) 0 = 0
  simp (disch := fun_prop) [deriv_csinh, deriv_ccosh, deriv_cexp]
  have hγC := Complex.ofReal_ne_zero.mpr hγ
  field_simp; ring

private theorem jointNumerator_taylorWithinEval_zero (γ : ℝ) (z : ℂ)
    (hγ : 0 < γ) (t : ℝ) :
    taylorWithinEval (jointNumeratorAt γ z) 2 (Set.Icc 0 1) 0 t = 0 := by
  let f := jointNumeratorAt γ z
  have hf0 : f 0 = 0 := by
    simp [f, jointNumeratorAt, jointCanceledNumerator,
      jointComplexNumerator, jointToComplex]
  have hF := (jointNumeratorComplexAt_contDiff hγ.ne' z).differentiable
      (by norm_num)
  have hfderiv0 : deriv f 0 = 0 := by
    unfold f
    rw [jointNumeratorAt_eq_complex_restrict]
    exact deriv_real_restrict _ hF ▸ (by
        simp [jointNumeratorComplexAt_deriv_eq, jointNumeratorComplexAtDerivative])
  have hfAt : ContDiffAt ℝ 3 f 0 := by
    have hcomp := ContDiffAt.comp 0 (jointCanceledNumerator_contDiffAt (q := ((γ, z), (0 : ℝ))) hγ) (by fun_prop)
    unfold Function.comp at hcomp
    exact hcomp
  have h0 : iteratedDerivWithin 0 f (Set.Icc 0 1) 0 = 0 := by
    simp [hf0]
  have h1 : iteratedDerivWithin 1 f (Set.Icc 0 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
      (hfAt.of_le (by norm_num)) (by simp)]
    simpa [iteratedDeriv_succ] using hfderiv0
  have h2 : iteratedDerivWithin 2 f (Set.Icc 0 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
      (hfAt.of_le (by norm_num)) (by simp)]
    change iteratedDeriv 2 (fun t : ℝ => jointNumeratorComplexAt γ z t) 0 = 0
    rw [iteratedDeriv_succ]
    conv_lhs => arg 1; equals deriv (fun t : ℝ => jointNumeratorComplexAt γ z (t : ℂ)) => simp
    rw [deriv_real_restrict _ hF]
    have hF' : Differentiable ℂ (deriv (jointNumeratorComplexAt γ z)) := by
      simpa [iteratedDeriv_succ] using ((jointNumeratorComplexAt_contDiff hγ.ne' z).of_le (by norm_num)).differentiable_iteratedDeriv' 1
    refine Eq.trans (hF' 0).hasDerivAt.comp_ofReal.deriv ?_
    refine Eq.trans ?_ (jointNumeratorComplexAt_iteratedDeriv_two_zero (γ := γ)
      hγ.ne' z)
    simp [iteratedDeriv_succ]
  rw [taylor_within_apply]
  simp [f, Finset.sum_range_succ, h0, h1, h2]

private theorem exists_jointNumerator_taylor_bound {γ₀ : ℝ} {z₀ : ℂ}
    (hγ₀ : 0 < γ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ) (z : ℂ) (t : ℝ),
      γ ∈ Set.Icc (γ₀ / 2) (γ₀ + 1) → ‖z - z₀‖ ≤ 1 → t ∈ Set.Icc 0 1 →
      ‖jointNumeratorAt γ z t‖ ≤ C * t ^ 3 := by
  obtain ⟨M, hM⟩ := exists_jointThirdDerivative_bound (z₀ := z₀) hγ₀
  have hMnonneg : 0 ≤ M := by
    have h := hM γ₀ z₀ 0 (by constructor <;> linarith [hγ₀]) (by norm_num) (by norm_num)
    exact (norm_nonneg _).trans h
  refine ⟨M, hMnonneg, ?_⟩
  intro γ z t hγ hz ht
  have hγpos := lt_of_lt_of_le (by positivity) hγ.1
  let f := jointNumeratorAt γ z
  have hfCont : ContDiffOn ℝ 3 f (Set.Icc 0 1) := by
    intro y hy
    have hline : ContDiffAt ℝ 3 (fun s => ((γ, z), s)) y := by fun_prop
    have hcomp := ContDiffAt.comp y (jointCanceledNumerator_contDiffAt (q := ((γ, z), y)) hγpos) hline
    change ContDiffAt ℝ 3 f y at hcomp
    exact hcomp.contDiffWithinAt
  have hderiv : ∀ y ∈ Set.Icc 0 1,
      ‖iteratedDerivWithin 3 f (Set.Icc 0 1) y‖ ≤ M := by
    intro y hy
    have hcomp := ContDiffAt.comp y (jointCanceledNumerator_contDiffAt (q := ((γ, z), y)) hγpos) (by fun_prop)
    change ContDiffAt ℝ 3 f y at hcomp
    rw [iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
      hcomp hy]
    exact hM γ z y hγ hz hy
  have hTaylor := taylor_mean_remainder_bound
    (by norm_num) hfCont ht hderiv
  rw [jointNumerator_taylorWithinEval_zero γ z hγpos t] at hTaylor
  norm_num at hTaylor
  have hnonneg : 0 ≤ M * t ^ 3 := mul_nonneg hMnonneg (pow_nonneg ht.1 _)
  linarith

private theorem jointNumeratorAt_eq_source {γ : ℝ} (hγ : 0 < γ) (z : ℂ) (t : ℝ) :
    jointNumeratorAt γ z t =
      (Q γ / 2 - z) ^ 2 * Real.exp (-t) *
          (Real.sinh (t * γ / 4) * Real.sinh (t / γ)) -
        Complex.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 := by
  simp only [jointNumeratorAt, jointCanceledNumerator, jointToComplex, jointComplexNumerator,
    show γ / 4 + (γ : ℂ)⁻¹ - z = (Q γ / 2 : ℝ) - z by
        conv_lhs => arg 1; equals (Q γ / 2 : ℝ) => exact_mod_cast (Eq.symm (by
                                                     unfold Q
                                                     field_simp [hγ.ne']
                                                     ring))]
  simp

private def jointTailLower (γ₀ : ℝ) : ℝ :=
  ((1 - Real.exp (-2 * (γ₀ / 2 / 4))) / 2) *
    ((1 - Real.exp (-2 * (1 / (γ₀ + 1)))) / 2)

private theorem jointTailLower_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    0 < jointTailLower γ₀ := by
  have ha : 0 < γ₀ / 2 / 4 := by positivity
  have hb : 0 < 1 / (γ₀ + 1) := by positivity
  have h₁ : -2 * (γ₀ / 2 / 4) < 0 := by linarith
  have h₂ : -2 * (1 / (γ₀ + 1)) < 0 := by linarith
  have he₁ := Real.exp_lt_one_iff.mpr h₁
  have he₂ := Real.exp_lt_one_iff.mpr h₂
  unfold jointTailLower
  positivity

private theorem jointTailLower_le {γ₀ γ : ℝ} (hγ₀ : 0 < γ₀)
    (hγ : γ ∈ Set.Icc (γ₀ / 2) (γ₀ + 1)) :
    jointTailLower γ₀ ≤ tailConst γ := by
  have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) hγ.1
  have ha : 0 < γ₀ / 2 / 4 := by positivity
  have hb : 0 < 1 / (γ₀ + 1) := by positivity
  have hinv : 1 / (γ₀ + 1) ≤ 1 / γ :=
    one_div_le_one_div_of_le hγpos hγ.2
  have he₁ : Real.exp (-2 * (γ / 4)) ≤ Real.exp (-2 * (γ₀ / 2 / 4)) :=
    Real.exp_le_exp.mpr (by linarith only [hγ.1])
  have he₂ : Real.exp (-2 * (1 / γ)) ≤ Real.exp (-2 * (1 / (γ₀ + 1))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hbase1 : -2 * (γ₀ / 2 / 4) < 0 := by
    have : 0 < γ₀ / 2 / 4 := by positivity
    linarith only [this]
  have hbase2 : -2 * (1 / (γ₀ + 1)) < 0 := by
    have : 0 < 1 / (γ₀ + 1) := by positivity
    linarith only [this]
  have h₁ : 0 ≤ (1 - Real.exp (-2 * (γ₀ / 2 / 4))) / 2 := by
    have he : Real.exp (-2 * (γ₀ / 2 / 4)) < 1 := Real.exp_lt_one_iff.mpr hbase1
    positivity
  have h₂ : 0 ≤ (1 - Real.exp (-2 * (1 / (γ₀ + 1)))) / 2 := by
    have he : Real.exp (-2 * (1 / (γ₀ + 1))) < 1 := Real.exp_lt_one_iff.mpr hbase2
    positivity
  have h₂' : (1 - Real.exp (-2 * (1 / (γ₀ + 1)))) / 2 ≤
      (1 - Real.exp (-2 * (1 / γ))) / 2 := by
    linarith
  have h₁actual : 0 ≤ (1 - Real.exp (-2 * (γ / 4))) / 2 :=
    le_trans h₁ (by linarith)
  unfold jointTailLower tailConst
  gcongr

private def jointStripMargin (γ₀ : ℝ) (z₀ : ℂ) : ℝ :=
  min (z₀.re / 4) ((Q γ₀ - z₀.re) / 4)

private def jointWBound (γ₀ : ℝ) (z₀ : ℂ) : ℝ :=
  (γ₀ + 1) / 4 + 2 / γ₀ + ‖z₀‖ + 1

private def jointMajorant (γ₀ : ℝ) (z₀ : ℂ) (C : ℝ) (t : ℝ) : ℝ :=
  (4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2) * Real.exp (-t) +
    (jointTailLower γ₀)⁻¹ * Real.exp (-jointStripMargin γ₀ z₀ * t)

private theorem jointIntegrand_norm_le_majorant {γ₀ : ℝ} {z₀ : ℂ}
    (hγ₀ : 0 < γ₀) (hz₀ : 0 < z₀.re) (hzQ₀ : z₀.re < Q γ₀)
    {C : ℝ} (hC : 0 ≤ C)
    (hTaylor : ∀ γ z t, γ ∈ Set.Icc (γ₀ / 2) (γ₀ + 1) →
      ‖z - z₀‖ ≤ 1 → t ∈ Set.Icc 0 1 →
      ‖jointNumeratorAt γ z t‖ ≤ C * t ^ 3)
    {γ : ℝ} {z : ℂ} (hγ : γ ∈ Set.Icc (γ₀ / 2) (γ₀ + 1))
    (hz : ‖z - z₀‖ ≤ 1)
    (hleft : jointStripMargin γ₀ z₀ < z.re)
    (hright : jointStripMargin γ₀ z₀ < Q γ - z.re)
    {t : ℝ} (ht : 0 < t) :
    ‖upsilonLogIntegrand γ z t‖ ≤ jointMajorant γ₀ z₀ C t := by
  have hγpos := lt_of_lt_of_le (by positivity) hγ.1
  have hη : 0 < jointStripMargin γ₀ z₀ := by
    exact lt_min (by positivity) (by linarith)
  have hzpos : 0 < z.re := by linarith
  have hzQ : z.re < Q γ := by linarith
  by_cases ht1 : t ≤ 1
  · have hsmall : ‖upsilonLogIntegrand γ z t‖ ≤ 4 * C := by
      have hDen := realDenom_pos hγpos ht
      have hDLower := realDenom_ge_quadratic hγpos ht
      have hDt : t ^ 3 / 4 ≤ realDenom γ t * t := by
        nlinarith
      have hDtPos := mul_pos hDen ht
      conv_lhs => rhs; equals jointNumeratorAt γ z t / (realDenom γ t * t) =>
        rw [upsilonLogIntegrand, jointNumeratorAt_eq_source hγpos]
        have hD :=
          Complex.ofReal_ne_zero.mpr (realDenom_pos hγpos ht).ne'
        have htC := Complex.ofReal_ne_zero.mpr ht.ne'
        have hS₁ :=
          Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.2 (by positivity)).ne'
        have hS₂ :=
          Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.2 (div_pos ht hγpos)).ne'
        have hRD : (realDenom γ t : ℂ) =
            Real.sinh (t * γ / 4) * Real.sinh (t / γ) := by
          simp [realDenom]
        grind
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hDen, abs_of_pos ht]
      exact le_trans (div_le_div_of_nonneg_right (hTaylor γ z t hγ hz ⟨le_of_lt ht, ht1⟩) (le_of_lt hDtPos)) ((div_le_iff₀ hDtPos).2 <| by
        nlinarith)
    have hExp : 1 ≤ Real.exp (1 - t) := by
      refine le_of_eq_of_le (b := Real.exp 0) ?_ ?_
      · simp
      exact Real.exp_le_exp.mpr (by linarith)
    have hExpEq : Real.exp (1 - t) = Real.exp 1 * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
    have hsmallBound : 4 * C ≤ (4 * C * Real.exp 1) * Real.exp (-t) := by
      nlinarith
    have hcoeff : 0 ≤ 4 * C * Real.exp 1 := by positivity
    have hsum : (4 * C * Real.exp 1) * Real.exp (-t) ≤
        jointMajorant γ₀ z₀ C t := by
      unfold jointMajorant
      have hExtra : 4 * C * Real.exp 1 ≤
          4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      have hmain := mul_le_mul_of_nonneg_right hExtra (Real.exp_nonneg (-t))
      have htail : 0 ≤ (jointTailLower γ₀)⁻¹ *
          Real.exp (-jointStripMargin γ₀ z₀ * t) := by
        exact mul_nonneg (le_of_lt (inv_pos.mpr (jointTailLower_pos hγ₀)))
          (Real.exp_nonneg _)
      exact le_trans hmain (le_add_of_nonneg_right htail)
    bound
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    have hQmax : Q γ ≤ (γ₀ + 1) / 2 + 4 / γ₀ := by
      have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) hγ.1
      have hinv₁ :=
        one_div_le_one_div_of_le (by positivity) hγ.1
      have hinv : 1 / γ ≤ 2 / γ₀ := by
        linarith
      have hinv2 : 2 / γ ≤ 4 / γ₀ := by
        grind
      have hγhalf : γ / 2 ≤ (γ₀ + 1) / 2 :=
        div_le_div_of_nonneg_right hγ.2 (by norm_num)
      unfold Q
      linarith
    have hW : ‖(Q γ / 2) - z‖ ≤ jointWBound γ₀ z₀ := by
      have hzNorm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        trans ‖z - z₀‖ + ‖z₀‖
        · refine le_of_eq_of_le ?_ (norm_add_le _ _)
          congr 1; abel
        linarith
      have hQpos : 0 < Q γ := by unfold Q; positivity
      have hQhalf : Q γ / 2 ≤ ((γ₀ + 1) / 2 + 4 / γ₀) / 2 :=
        div_le_div_of_nonneg_right hQmax (by norm_num)
      have hQhalf' : Q γ / 2 ≤ (γ₀ + 1) / 4 + 2 / γ₀ := by
        grind
      calc
        ‖(Q γ / 2) - z‖ ≤ ‖(Q γ / 2 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = Q γ / 2 + ‖z‖ := by conv_lhs => arg 1; equals Q γ / 2 =>
                                  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
                                    abs_of_nonneg (by positivity)]
                                  norm_num
        _ ≤ (γ₀ + 1) / 4 + 2 / γ₀ + ‖z₀‖ + 1 := by
          linarith
        _ = jointWBound γ₀ z₀ := rfl
    have hw2 : ‖(Q γ / 2) - z‖ ^ 2 ≤ jointWBound γ₀ z₀ ^ 2 := by
      have hmul := mul_le_mul hW hW (norm_nonneg _) (by
        unfold jointWBound
        positivity)
      simpa [pow_two] using hmul
    have hκpos := jointTailLower_pos hγ₀
    have hinv :=
      (inv_le_inv₀ (tailConst_pos hγpos) hκpos).2 (jointTailLower_le hγ₀ hγ)
    let η := jointStripMargin γ₀ z₀
    have habsη : |Q γ / 2 - z.re| < Q γ / 2 - η := by
      rw [abs_lt]
      constructor <;> linarith [hleft, hright]
    have habs : |Q γ / 2 - z.re| < Q γ / 2 - jointStripMargin γ₀ z₀ := by
      assumption
    have hδ : jointStripMargin γ₀ z₀ ≤ Q γ / 2 - |Q γ / 2 - z.re| := by
      linarith
    have hExp : Real.exp (-(Q γ / 2 - |Q γ / 2 - z.re|) * t) ≤
        Real.exp (-jointStripMargin γ₀ z₀ * t) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hδ ht.le]
    have htail := upsilonLogIntegrand_norm_le_tail hγpos z hzpos hzQ ht1'
    refine le_trans htail ?_
    unfold jointMajorant
    have hcoeff : jointWBound γ₀ z₀ ^ 2 ≤
        4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2 :=
      le_add_of_nonneg_left (by positivity)
    bound

theorem upsilonLog_continuousAt_joint {γ₀ : ℝ} {z₀ : ℂ}
    (hγ₀ : 0 < γ₀) (hz₀ : 0 < z₀.re) (hzQ₀ : z₀.re < Q γ₀) :
    ContinuousAt (Function.uncurry upsilonLog) (γ₀, z₀) := by
  let gap := Q γ₀ - z₀.re
  have hgap : 0 < gap := by linarith
  have hγ₀ne : γ₀ ≠ 0 := hγ₀.ne'
  have hQcont : ContinuousAt Q γ₀ := by
    fun_prop (disch := assumption) [Q]
  obtain ⟨δQ, hδQ, hQδ⟩ := Metric.continuousAt_iff.mp hQcont
    (gap / 8) (by positivity)
  let ρz := min (z₀.re / 4) (min (gap / 8) 1)
  have hρz : 0 < ρz := by
    exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  let ε := min (δQ / 2) (min (γ₀ / 2) ρz)
  have hε : 0 < ε := by
    exact lt_min (by positivity) (lt_min (by positivity) hρz)
  have hεδQ : ε ≤ δQ / 2 := by exact min_le_left _ _
  have hεγ : ε ≤ γ₀ / 2 := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε ≤ ρz := by
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hρz₀ : ρz ≤ z₀.re / 4 := by exact min_le_left _ _
  have hρgap : ρz ≤ gap / 8 := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρone : ρz ≤ 1 := by
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C, hC, hTaylor⟩ :=
    exists_jointNumerator_taylor_bound (z₀ := z₀) hγ₀
  let B : ℝ → ℝ := jointMajorant γ₀ z₀ C
  have hBint : Integrable B (volume.restrict (Set.Ioi 0)) := by
    have hA : 0 ≤ 4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2 := by
      positivity
    have hB :=
      le_of_lt (inv_pos.mpr (jointTailLower_pos hγ₀))
    have hmajor₁ : Integrable (fun t =>
        (4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2) * Real.exp (-t))
        (volume.restrict (Set.Ioi 0)) := by
      simpa [mul_comm] using
        (exp_neg_integrableOn_Ioi 0 (b := 1) (by norm_num)).const_mul
          (4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2)
    have hmajor₂ : Integrable (fun t =>
        (jointTailLower γ₀)⁻¹ * Real.exp (-jointStripMargin γ₀ z₀ * t))
        (volume.restrict (Set.Ioi 0)) := by
      simpa [mul_comm] using
        (exp_neg_integrableOn_Ioi 0 (by
          exact lt_min (by positivity) (by linarith))).const_mul
          ((jointTailLower γ₀)⁻¹)
    change Integrable (fun t =>
        (4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2) * Real.exp (-t) +
          (jointTailLower γ₀)⁻¹ * Real.exp (-jointStripMargin γ₀ z₀ * t))
      (volume.restrict (Set.Ioi 0))
    fun_prop
  have hNear : ∀ᶠ p : ℝ × ℂ in 𝓝 (γ₀, z₀), dist p (γ₀, z₀) < ε :=
    Metric.ball_mem_nhds _ hε
  let F : ℝ × ℂ → ℝ → ℂ := fun p => upsilonLogIntegrand p.1 p.2
  have hMeas : ∀ᶠ p : ℝ × ℂ in 𝓝 (γ₀, z₀),
      AEStronglyMeasurable (F p) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards with p
    exact (upsilonLogIntegrand_aestronglyMeasurable _ _).restrict
  have hBound : ∀ᶠ p : ℝ × ℂ in 𝓝 (γ₀, z₀),
      ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ‖F p t‖ ≤ B t := by
    filter_upwards [hNear] with p hp
    have hpdist : max (dist p.1 γ₀) (dist p.2 z₀) < ε := by
      assumption
    have hγdist : dist p.1 γ₀ < ε := (max_lt_iff.mp hpdist).1
    have hγabs : |p.1 - γ₀| < ε := by
      assumption
    have hγmem : p.1 ∈ Set.Icc (γ₀ / 2) (γ₀ + 1) := by
      constructor
      · have hlow := (abs_lt.mp hγabs).1
        linarith
      · have hupp := (abs_lt.mp hγabs).2
        have hε1 : ε ≤ 1 := le_trans hερ hρone
        linarith
    have hγQdist : dist p.1 γ₀ < δQ := by
      have hhalf : δQ / 2 < δQ := by linarith
      exact lt_of_lt_of_le hγdist (le_trans hεδQ hhalf.le)
    have hQclose : |Q p.1 - Q γ₀| < gap / 8 := by
      exact hQδ hγQdist
    have hzdist : dist p.2 z₀ < ε := (max_lt_iff.mp hpdist).2
    have hznorm : ‖p.2 - z₀‖ < ρz := by
      have hznorm' : ‖p.2 - z₀‖ < ε := by
        simpa [dist_eq_norm] using hzdist
      exact lt_of_lt_of_le hznorm' hερ
    have hzball : ‖p.2 - z₀‖ ≤ 1 := hznorm.le.trans hρone
    have hzreclose : |p.2.re - z₀.re| < ρz := by
      have hRe := Complex.abs_re_le_norm (p.2 - z₀)
      simpa using lt_of_le_of_lt hRe hznorm
    have hleft : jointStripMargin γ₀ z₀ < p.2.re := by
      have h := (abs_lt.mp hzreclose).1
      have hη : jointStripMargin γ₀ z₀ ≤ z₀.re / 4 := by
        exact min_le_left _ _
      have hr := hρz₀
      linarith
    have hright : jointStripMargin γ₀ z₀ < Q p.1 - p.2.re := by
      have hqLower : Q γ₀ - gap / 8 < Q p.1 := by
        have h := (abs_lt.mp hQclose).1
        dsimp [gap] at h ⊢
        linarith
      have hzUpper : p.2.re < z₀.re + ρz := by
        have h := (abs_lt.mp hzreclose).2
        linarith
      have hη : jointStripMargin γ₀ z₀ ≤ gap / 4 := by
        unfold jointStripMargin
        exact min_le_right _ _
      linarith [hρgap]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact jointIntegrand_norm_le_majorant hγ₀ hz₀ hzQ₀ hC hTaylor hγmem hzball
      hleft hright ht
  have hCont : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      ContinuousAt (F · t) (γ₀, z₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
    have hsin₁ : Real.sinh (t * γ₀ / 4) ≠ 0 :=
      (Real.sinh_pos_iff.2 (by positivity)).ne'
    have hsin₂ : Real.sinh (t / γ₀) ≠ 0 :=
      (Real.sinh_pos_iff.2 (div_pos htpos hγ₀)).ne'
    let w : ℝ × ℂ → ℂ := fun p => Q p.1 / 2 - p.2
    let D : ℝ × ℂ → ℂ := fun p =>
      Real.sinh (t * p.1 / 4) * Real.sinh (t / p.1)
    have hw : ContinuousAt w (γ₀, z₀) := by
      fun_prop (disch := assumption) [Q]
    have hD : ContinuousAt D (γ₀, z₀) := by
      fun_prop
    have hDne : D (γ₀, z₀) ≠ 0 := by
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsin₁)
        (Complex.ofReal_ne_zero.mpr hsin₂)
    have hA : ContinuousAt (w · ^ 2 * Real.exp (-t))
        (γ₀, z₀) := by
      fun_prop
    have hS : ContinuousAt (fun p =>
        Complex.sinh (w p * (t / 2)) ^ 2) (γ₀, z₀) := by
      fun_prop
    have hres : ContinuousAt (fun p =>
        (w p ^ 2 * Real.exp (-t) - Complex.sinh (w p * (t / 2)) ^ 2 / D p) /
          t) (γ₀, z₀) := (hA.sub (hS.div hD hDne)).div continuousAt_const htC
    simpa [F, upsilonLogIntegrand, w, D] using hres
  exact continuousAt_of_dominated hMeas hBound hBint hCont

/-!
# Joint parameter and argument continuity of the entire Upsilon family
-/

private def jointShiftN (γ : ℝ) (n : ℕ) : ℂ :=
  ((n : ℝ) * (γ / 2) : ℂ)

private def jointShiftFactor (γ : ℝ) (w : ℂ) : ℂ :=
  ((γ / 2 : ℝ) : ℂ) ^ ((γ : ℂ) * w - 1) *
    Complex.Gamma (1 - (γ / 2 : ℝ) * w) *
      (Complex.Gamma ((γ / 2 : ℝ) * w))⁻¹

private def jointShiftChain (γ : ℝ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n + 1, w => jointShiftFactor γ w *
      jointShiftChain γ n (w + (γ / 2 : ℝ))

private theorem jointShiftN_re (γ : ℝ) (n : ℕ) :
    (jointShiftN γ n).re = n * (γ / 2) := by
  simp [jointShiftN]

private theorem jointShiftN_succ (γ : ℝ) (n : ℕ) :
    jointShiftN γ (n + 1) = jointShiftN γ n + (γ / 2 : ℝ) := by
  simp [jointShiftN, Nat.cast_add]
  ring

private theorem exists_shift_into_strip {γ : ℝ} (hγ : 0 < γ)
    {x : ℝ} (hxQ : x < Q γ) :
    ∃ n : ℕ, 0 < x + n * (γ / 2) ∧ x + n * (γ / 2) < Q γ := by
  have hb : 0 < γ / 2 := by positivity
  have hbQ : γ / 2 < Q γ := by
    unfold Q
    have hpos : 0 < 2 / γ := by positivity
    linarith
  by_cases hx : 0 < x
  · exact ⟨0, by simpa, by simpa using hxQ⟩
  · have hx0 := le_of_not_gt hx
    let y := -x / (γ / 2)
    let N := Nat.floor y
    let n := N + 1
    have hfloor := Nat.floor_le (div_nonneg (neg_nonneg.mpr hx0) hb.le)
    have hnlt : y < n := by simpa [n] using Nat.lt_floor_add_one y
    have hnle : n ≤ y + 1 := by
      grind
    exact ⟨n, (by
      have hmul := mul_lt_mul_of_pos_right hnlt hb
      conv at hmul => lhs; equals -x =>
        dsimp [y]
        field_simp [ne_of_gt hb]
      nlinarith), lt_of_le_of_lt (by
      have hmul := mul_le_mul_of_nonneg_right hnle hb.le
      refine le_of_le_of_eq (b := x + (y + 1) * (γ / 2)) ?_ ?_
      · linarith
      grind) hbQ⟩

private theorem IsUpsilon.eq_shiftChain {γ : ℝ} {U : ℂ → ℂ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hU : IsUpsilon γ U)
    (w : ℂ) (n : ℕ) (hfinal :
      0 < (w + jointShiftN γ n).re ∧ (w + jointShiftN γ n).re < Q γ) :
    U w = jointShiftChain γ n w * U (w + jointShiftN γ n) := by
  induction n generalizing w with
  | zero => simp [jointShiftN, jointShiftChain]
  | succ n ih =>
      have hfinalEq : w + jointShiftN γ (n + 1) =
          (w + (γ / 2 : ℝ)) + jointShiftN γ n := by
        rw [jointShiftN_succ]
        abel
      have hstepLen : γ / 2 ≤ (n + 1) * (γ / 2) := by
        have hn : 1 ≤ (n + 1 : ℝ) := by norm_num
        simpa using mul_le_mul_of_nonneg_right hn (show 0 ≤ γ / 2 by positivity)
      have hQb : Q γ - γ / 2 = 2 / γ := by unfold Q; ring
      have hw : w.re < 2 / γ := by
        have hlast := hfinal.2
        simp [Complex.add_re, jointShiftN_re] at hlast
        refine lt_of_lt_of_le (b := Q γ - (n + 1) * (γ / 2)) ?_ ?_
        · linarith
        refine le_of_le_of_eq ?_ hQb
        linarith
      have hrec := IsUpsilon.shift_b_reciprocal hγ hγ2 hU w hw
      have hrest := ih (w + (γ / 2 : ℝ)) (hfinalEq.symm ▸ hfinal)
      rw [show w + (γ / 2 : ℝ) = w + (γ / 2) by
        push_cast
        ring] at hrest
      rw [hrest] at hrec
      simpa [jointShiftChain, jointShiftFactor, hfinalEq, mul_assoc] using hrec.symm

private theorem jointShiftFactor_continuousAt {γ₀ : ℝ} {w₀ : ℂ}
    (hγ₀ : 0 < γ₀) (hw₀ : w₀.re < 2 / γ₀) :
    ContinuousAt (fun p => jointShiftFactor p.1 p.2) (γ₀, w₀) := by
  let b : ℝ × ℂ → ℂ := fun p => (p.1 / 2 : ℝ)
  let γC : ℝ × ℂ → ℂ := fun p => p.1
  let arg₁ : ℝ × ℂ → ℂ := fun p => 1 - b p * p.2
  let arg₂ : ℝ × ℂ → ℂ := fun p => b p * p.2
  let exponent : ℝ × ℂ → ℂ := fun p => γC p * p.2 - 1
  have hb : ContinuousAt b (γ₀, w₀) := by fun_prop
  have hγC : ContinuousAt γC (γ₀, w₀) := by fun_prop
  have hw : ContinuousAt Prod.snd (γ₀, w₀) := continuousAt_snd
  have hbase : b (γ₀, w₀) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp [b]
    positivity
  have hexp : ContinuousAt exponent (γ₀, w₀) := by
    exact (hγC.mul hw).sub continuousAt_const
  have hpow : ContinuousAt (fun p => b p ^ exponent p) (γ₀, w₀) :=
    hb.cpow hexp hbase
  have hbwRe : (b (γ₀, w₀) * w₀).re = (γ₀ / 2) * w₀.re := by
    simp [b, Complex.mul_re]
  have hscale : (γ₀ / 2) * w₀.re < 1 := by
    have hmul := mul_lt_mul_of_pos_left hw₀ (by positivity : 0 < γ₀ / 2)
    convert hmul using 1
    symm
    field_simp
  have harg₁re : 0 < (arg₁ (γ₀, w₀)).re := by
    simp only [arg₁, Complex.sub_re, Complex.one_re, hbwRe]
    linarith
  have harg₁ : ContinuousAt arg₁ (γ₀, w₀) := by fun_prop
  have hGamma0 : ContinuousAt Complex.Gamma (arg₁ (γ₀, w₀)) :=
    Complex.continuousAt_Gamma _ (by
      intro m hm
      apply Complex.Gamma_ne_zero_of_re_pos harg₁re
      exact hm ▸ Complex.Gamma_neg_nat_eq_zero m)
  have hGamma : ContinuousAt (fun p => Complex.Gamma (arg₁ p)) (γ₀, w₀) :=
    hGamma0.comp harg₁
  have harg₂ : ContinuousAt arg₂ (γ₀, w₀) := by fun_prop
  have hInv : ContinuousAt (fun p => (Complex.Gamma (arg₂ p))⁻¹) (γ₀, w₀) :=
    (Complex.differentiable_one_div_Gamma (arg₂ (γ₀, w₀))).continuousAt.comp harg₂
  change ContinuousAt (fun p => b p ^ exponent p * Complex.Gamma (arg₁ p) *
    (Complex.Gamma (arg₂ p))⁻¹) _
  fun_prop

private theorem jointShiftChain_continuousAt {γ₀ : ℝ} {w₀ : ℂ}
    (hγ₀ : 0 < γ₀) (n : ℕ)
    (hstep : ∀ j : ℕ, j < n → (w₀ + jointShiftN γ₀ j).re < 2 / γ₀) :
    ContinuousAt (fun p => jointShiftChain p.1 n p.2) (γ₀, w₀) := by
  induction n generalizing w₀ with
  | zero => exact continuousAt_const
  | succ n ih =>
      have hstep' : ∀ j : ℕ, j < n →
          ((w₀ + (γ₀ / 2 : ℝ)) + jointShiftN γ₀ j).re < 2 / γ₀ := by
        intro j hj
        have h := hstep (j + 1) (by omega)
        convert h using 1
        rw [jointShiftN_succ]
        abel
      have hfactor := jointShiftFactor_continuousAt hγ₀ (by simpa [jointShiftN] using hstep 0 (by omega))
      have hmap : ContinuousAt (fun p : ℝ × ℂ =>
          (p.1, p.2 + (p.1 / 2 : ℝ))) (γ₀, w₀) := by fun_prop
      have hrest : ContinuousAt (fun p =>
          jointShiftChain p.1 n (p.2 + (p.1 / 2 : ℝ))) (γ₀, w₀) := by
        have hIH : ContinuousAt (fun q => jointShiftChain q.1 n q.2)
            (γ₀, w₀ + (γ₀ / 2 : ℝ)) := by
          fun_prop
        change ContinuousAt
          ((fun q => jointShiftChain q.1 n q.2) ∘
            (fun p => (p.1, p.2 + (p.1 / 2 : ℝ)))) (γ₀, w₀)
        exact ContinuousAt.comp
         
         
          hIH hmap
      conv_lhs => change (fun p =>
        jointShiftFactor p.1 p.2 *
          jointShiftChain p.1 n (p.2 + (p.1 / 2 : ℝ)))
      fun_prop

private def jointChartArg (reflect : Bool) (p : ℝ × ℂ) : ℂ :=
  if reflect then (Q p.1 : ℂ) - p.2 else p.2

private def jointShiftChart (reflect : Bool) (n : ℕ)
    (p : ℝ × ℂ) : ℂ :=
  jointShiftChain p.1 n (jointChartArg reflect p) *
    Complex.exp (upsilonLog p.1 (jointChartArg reflect p + jointShiftN p.1 n))

private theorem jointChartArg_continuousAt {γ₀ : ℝ} {z₀ : ℂ} (reflect : Bool)
    (hγ₀ : γ₀ ≠ 0) :
    ContinuousAt (jointChartArg reflect) (γ₀, z₀) := by
  cases reflect
  · exact continuousAt_snd
  · have hQ := ContinuousAt.comp
      
      Complex.continuous_ofReal.continuousAt (by
        have hQγ : ContinuousAt Q γ₀ := by
          fun_prop (disch := assumption) [Q]
        exact ContinuousAt.comp (f := Prod.fst) (g := Q)
          (x := (γ₀, z₀)) hQγ continuousAt_fst)
    conv_lhs => change (fun p : ℝ × ℂ => Q p.1 - p.2)
    fun_prop

private theorem jointShiftChart_continuousAt {γ₀ : ℝ} {z₀ : ℂ}
    (reflect : Bool) (n : ℕ) (hγ₀ : 0 < γ₀)
    (hfinal : 0 < (jointChartArg reflect (γ₀, z₀) + jointShiftN γ₀ n).re ∧
      (jointChartArg reflect (γ₀, z₀) + jointShiftN γ₀ n).re < Q γ₀) :
    ContinuousAt (jointShiftChart reflect n) (γ₀, z₀) := by
  let w₀ := jointChartArg reflect (γ₀, z₀)
  let v₀ := w₀ + jointShiftN γ₀ n
  have hγ₀ne : γ₀ ≠ 0 := hγ₀.ne'
  have hArg : ContinuousAt (jointChartArg reflect) (γ₀, z₀) :=
    jointChartArg_continuousAt reflect hγ₀ne
  have hN : ContinuousAt (jointShiftN ·.1 n) (γ₀, z₀) := by
    dsimp [jointShiftN]
    fun_prop
  have hW := hArg.add hN
  have hstep : ∀ j : ℕ, j < n → (w₀ + jointShiftN γ₀ j).re < 2 / γ₀ := by
    intro j hj
    have hjn : (j : ℝ) + 1 ≤ n := by
      exact_mod_cast (Nat.succ_le_of_lt hj)
    have hmon : j * (γ₀ / 2) + γ₀ / 2 ≤ n * (γ₀ / 2) := by
      nlinarith
    have hfinalRe : v₀.re = w₀.re + n * (γ₀ / 2) := by
      simp [v₀, Complex.add_re, jointShiftN_re]
    simp [Complex.add_re, jointShiftN_re]
    have hQminus : Q γ₀ - γ₀ / 2 = 2 / γ₀ := by
      unfold Q
      ring
    refine lt_of_le_of_lt (b := v₀.re - γ₀ / 2) ?_ ?_
    · linarith
    refine lt_of_lt_of_eq ?_ hQminus
    linarith
  have hChainOuter :=
    jointShiftChain_continuousAt hγ₀ n hstep
  have hChainMap := continuousAt_fst.prodMk hArg
  have hGap :=
    (ContinuousAt.comp (f := Prod.fst) (g := Q)
      (x := (γ₀, z₀)) (by fun_prop (disch := assumption) [Q]) continuousAt_fst).sub (ContinuousAt.comp
      Complex.continuous_re.continuousAt hW)
  have hLogOuter :=
    upsilonLog_continuousAt_joint hγ₀ hfinal.1 hfinal.2
  conv_lhs => change (fun p =>
    jointShiftChain p.1 n (jointChartArg reflect p) *
      Complex.exp (upsilonLog p.1 (jointChartArg reflect p + jointShiftN p.1 n)))
  fun_prop

private theorem IsUpsilon.eq_jointShiftChart {γ : ℝ} {U : ℂ → ℂ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hU : IsUpsilon γ U)
    (reflect : Bool) (n : ℕ) (z : ℂ)
    (hfinal : 0 < (jointChartArg reflect (γ, z) + jointShiftN γ n).re ∧
      (jointChartArg reflect (γ, z) + jointShiftN γ n).re < Q γ) :
    U z = jointShiftChart reflect n (γ, z) := by
  cases reflect with
  | false =>
      refine Eq.trans (IsUpsilon.eq_shiftChain hγ hγ2 hU z n (by assumption)) ?_
      rw [hU.2 (z + jointShiftN γ n) hfinal.1 hfinal.2]
      rfl
  | true =>
      let w := Q γ - z
      refine Eq.trans (_root_.DOZZ.Proofs.IsUpsilon.reflect hγ hγ2 hU z).symm ?_
      rw [IsUpsilon.eq_shiftChain hγ hγ2 hU w n (by
        assumption), hU.2 (w + jointShiftN γ n) hfinal.1 hfinal.2]
      rfl

/-- Joint continuity of `Υ_{γ/2}(z)` in `(γ, z)` (see the continuity arguments in [KRV, §10.6] and
[KRV, §11]). -/
theorem IsUpsilon.continuousOn_uncurry {U : ℝ → ℂ → ℂ}
    (hU : ∀ γ ∈ Ioo 0 2, IsUpsilon γ (U γ)) :
    ContinuousOn (Function.uncurry U) (Ioo 0 2 ×ˢ univ) := by
  intro p hp
  rcases hp with ⟨hγp, _⟩
  rcases hγp with ⟨hγlo, hγhi⟩
  let γ₀ := p.1
  let z₀ := p.2
  have hγ₀ := hγlo
  have hγ₀2 := hγhi
  have hγ₀ne := hγ₀.ne'
  let reflect := if z₀.re < Q γ₀ then false else true
  have hxQ : (jointChartArg reflect p).re < Q γ₀ := by
    by_cases h : z₀.re < Q γ₀
    · simp [reflect, h, jointChartArg, γ₀, z₀]
    · have hQpos : 0 < Q γ₀ := by
        unfold Q
        positivity
      simp only [reflect, h, jointChartArg, γ₀, z₀, ite_false, ite_true,
        Complex.sub_re, Complex.ofReal_re]
      linarith
  obtain ⟨n, hfinal0, hfinalQ⟩ := exists_shift_into_strip hγ₀ hxQ
  let W : ℝ × ℂ → ℂ := fun q => jointChartArg reflect q + jointShiftN q.1 n
  have hWcont : ContinuousAt W p := by
    exact (jointChartArg_continuousAt reflect hγ₀ne).add (by
      dsimp [jointShiftN]
      fun_prop)
  have hQcont : ContinuousAt (Q ·.1) p := by
    have hQγ : ContinuousAt Q γ₀ := by
      fun_prop (disch := assumption) [Q]
    exact ContinuousAt.comp (f := Prod.fst)
      hQγ continuousAt_fst
  have hWre :=
    ContinuousAt.comp
      Complex.continuous_re.continuousAt hWcont
  have hGapcont :=
    hQcont.sub hWre
  have hnear : ∀ᶠ q : ℝ × ℂ in 𝓝 p,
      0 < q.1 ∧ q.1 < 2 ∧ 0 < (W q).re ∧ (W q).re < Q q.1 := by
    have hlo :=
      continuousAt_fst.eventually (isOpen_Ioi.mem_nhds hγ₀)
    have hhi :=
      continuousAt_fst.eventually (isOpen_Iio.mem_nhds (show γ₀ ∈ Iio 2 from hγ₀2))
    have hWlo : ∀ᶠ q : ℝ × ℂ in 𝓝 p, 0 < (W q).re :=
      hWre.eventually (isOpen_Ioi.mem_nhds (by simpa [W, γ₀, z₀, jointShiftN_re,
        Complex.add_re] using hfinal0))
    have hWhi : ∀ᶠ q : ℝ × ℂ in 𝓝 p, 0 < Q q.1 - (W q).re :=
      hGapcont.eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr (by
        simpa [W, γ₀, z₀, jointShiftN_re, Complex.add_re] using hfinalQ)))
    filter_upwards [hlo, hhi, hWlo, hWhi] with q hqlo hqhi hqWlo hqWhi
    exact ⟨hqlo, hqhi, hqWlo, by linarith⟩
  have hchart0 := jointShiftChart_continuousAt reflect n hγ₀ (by
    simpa [γ₀, z₀, jointShiftN_re, Complex.add_re] using And.intro hfinal0 hfinalQ)
  have heq : Function.uncurry U =ᶠ[𝓝 p] jointShiftChart reflect n := by
    filter_upwards [hnear] with q hq
    exact IsUpsilon.eq_jointShiftChart hq.1 hq.2.1 (hU _ ⟨hq.1, hq.2.1⟩) reflect n _ ⟨hq.2.2.1, hq.2.2.2⟩
  exact (hchart0.congr_of_eventuallyEq heq).continuousWithinAt

end DOZZ.Proofs
