/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.ConnectionMidpointDerivatives
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Piecewise

@[expose] public noncomputable section

section

/-! Normalized holomorphic primitives on disks for the Picard construction. -/

namespace DOZZ.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Choose the primitive of a holomorphic disk field normalized to have value `y` at `c`.
This is the primitive step used to define the local Picard iterates. -/
def normalizedDiskPrimitive (c : ℂ) (r : ℝ) (f : ℂ → E) (y : E)
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) : ℂ → E :=
  Classical.choose (hf.isExactOn_ball.with_val_at c y)

theorem normalizedDiskPrimitive_apply_center (c : ℂ) (r : ℝ) (f : ℂ → E) (y : E)
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) :
    normalizedDiskPrimitive c r f y hf c = y := (Classical.choose_spec (hf.isExactOn_ball.with_val_at c y)).1

theorem hasDerivAt_normalizedDiskPrimitive {c z : ℂ} {r : ℝ} {f : ℂ → E} {y : E}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hz : z ∈ Metric.ball c r) :
    HasDerivAt (normalizedDiskPrimitive c r f y hf) (f z) z := (Classical.choose_spec (hf.isExactOn_ball.with_val_at c y)).2 z hz

theorem differentiableOn_normalizedDiskPrimitive (c : ℂ) (r : ℝ) (f : ℂ → E) (y : E)
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) :
    DifferentiableOn ℂ (normalizedDiskPrimitive c r f y hf) (Metric.ball c r) := by
  intro z hz
  exact (hasDerivAt_normalizedDiskPrimitive hf hz).differentiableAt.differentiableWithinAt

end DOZZ.Proofs

end

section

/-! Segment integral formula for the normalized disk primitive. -/

open MeasureTheory Set
open scoped Interval

namespace DOZZ.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem normalizedDiskPrimitive_sub_center_eq_segmentIntegral
    {c z : ℂ} {r : ℝ} {f : ℂ → E} {y : E}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hz : z ∈ Metric.ball c r) :
    normalizedDiskPrimitive c r f y hf z - y =
      ∫ t in (0 : ℝ)..1, (z - c) • f (AffineMap.lineMap c z t) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let g : ℝ → ℂ := AffineMap.lineMap c z
  let F : ℝ → E := fun t => normalizedDiskPrimitive c r f y hf (g t)
  let f' : ℝ → E := fun t => (z - c) • f (g t)
  have hseg :=
    (convex_ball c r).mapsTo_lineMap (Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hz))) hz
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f' t) t := by
    intro t ht
    simpa [F, f', g, Function.comp_def, AffineMap.lineMap_apply_module] using ((hasDerivAt_normalizedDiskPrimitive (y := y) hf (hseg (by simpa using ht))).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap))
  have hfg : ContinuousOn f' (uIcc (0 : ℝ) 1) := by
    exact continuousOn_const.smul (hf.continuousOn.comp AffineMap.lineMap_continuous.continuousOn fun t ht => hseg (by
      simpa using ht))
  refine Eq.trans ?_ rfl
  refine Eq.trans ?_ (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hfg.intervalIntegrable).symm
  conv_rhs => arg 1; simp [F, g]
  simp [F, g, normalizedDiskPrimitive_apply_center]

end DOZZ.Proofs

end

section

/-! Holomorphic Picard iterates for a linear system on a disk (local step). -/

namespace DOZZ.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Picard summands for `Y' = H(z)Y`, represented together with the holomorphicity proof
needed to take the next primitive. The zeroth term is the initial vector and every later term is
the normalized primitive of `H` applied to the preceding term. -/
def holomorphicPicardIterates (c : ℂ) (r : ℝ)
    (H : ℂ → E →L[ℂ] E) (hH : DifferentiableOn ℂ H (Metric.ball c r)) (y : E) :
    ℕ → {f : ℂ → E // DifferentiableOn ℂ f (Metric.ball c r)}
  | 0 => ⟨fun _ => y, differentiableOn_const (c := y)⟩
  | n + 1 => by
      let prev := holomorphicPicardIterates c r H hH y n
      let integrand : ℂ → E := fun z => H z (prev.1 z)
      have hintegrand : DifferentiableOn ℂ integrand (Metric.ball c r) :=
        hH.clm_apply prev.2
      exact ⟨normalizedDiskPrimitive c r integrand 0 hintegrand,
        differentiableOn_normalizedDiskPrimitive c r integrand 0 hintegrand⟩

end DOZZ.Proofs

end

section

/-! Factorial bounds for the local holomorphic Picard summands. -/

open MeasureTheory Set
open scoped Interval

namespace DOZZ.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The `n`th normalized Picard summand is bounded by the exponential-series majorant.
The factor `‖y‖` allows arbitrary initial vectors; for a fundamental-matrix column it is one.
-/
theorem holomorphicPicardIterates_norm_le (c : ℂ) (r M : ℝ)
    (H : ℂ → E →L[ℂ] E) (hH : DifferentiableOn ℂ H (Metric.ball c r)) (y : E)
    (hM : 0 ≤ M) (hHbound : ∀ z ∈ Metric.ball c r, ‖H z‖ ≤ M) :
    ∀ n : ℕ, ∀ z ∈ Metric.ball c r,
      ‖(holomorphicPicardIterates c r H hH y n).1 z‖ ≤
        ‖y‖ * (M * ‖z - c‖) ^ n / (n.factorial : ℝ) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  intro n
  induction n with
  | zero =>
      intro z hz
      simp [holomorphicPicardIterates]
  | succ n ih =>
      intro z hz
      have hd : ‖z - c‖ < r := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz)
      have hc : c ∈ Metric.ball c r := Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg _) hd)
      have hseg : MapsTo (AffineMap.lineMap c z) (Icc (0 : ℝ) 1) (Metric.ball c r) :=
        (convex_ball c r).mapsTo_lineMap hc hz
      let integrand : ℂ → E := fun w => H w ((holomorphicPicardIterates c r H hH y n).1 w)
      have hintegrand : DifferentiableOn ℂ integrand (Metric.ball c r) :=
        hH.clm_apply (holomorphicPicardIterates c r H hH y n).2
      let d : ℝ := ‖z - c‖
      let C : ℝ := ‖y‖ * (M * d) ^ (n + 1) / (n.factorial : ℝ)
      have hpoint : ∀ t ∈ Icc (0 : ℝ) 1,
          ‖(z - c) • integrand (AffineMap.lineMap c z t)‖ ≤ C * t ^ n := by
        intro t ht
        let w : ℂ := AffineMap.lineMap c z t
        have hw : w ∈ Metric.ball c r := hseg ht
        have hnormDelta : ‖w - c‖ = t * d := by
          rw [show w - c = t • (z - c) by
            dsimp [w]
            rw [AffineMap.lineMap_apply_module']
            abel,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hprev := ih w hw
        have hprev' := hprev
        simp [hnormDelta] at hprev'
        have hOp := (H w).le_opNorm ((holomorphicPicardIterates c r H hH y n).1 w)
        have hHnorm : ‖H w‖ ≤ M := hHbound w hw
        have hpow : (M * (t * d)) ^ n = t ^ n * (M * d) ^ n := by
          ring
        simp only [integrand, C, d, norm_smul]
        refine le_trans (mul_le_mul_of_nonneg_left
          (hOp.trans (mul_le_mul_of_nonneg_right hHnorm (norm_nonneg _))) (norm_nonneg _)) ?_
        refine le_of_le_of_eq (b := ‖z - c‖ * (M *
          (‖y‖ * (M * (t * ‖z - c‖)) ^ n / (n.factorial : ℝ)))) ?_ ?_
        · gcongr
        ring
      have hnormInt : IntervalIntegrable
          (fun t : ℝ => ‖(z - c) • integrand (AffineMap.lineMap c z t)‖) volume 0 1 :=
        (continuousOn_const.smul
          (hintegrand.continuousOn.comp AffineMap.lineMap_continuous.continuousOn hseg)).norm.intervalIntegrable_of_Icc zero_le_one
      have hmajorCont : ContinuousOn (C * · ^ n) (Icc 0 1) := by fun_prop
      have hmajorInt : IntervalIntegrable (C * · ^ n) volume 0 1 :=
        hmajorCont.intervalIntegrable_of_Icc zero_le_one
      have hmono := intervalIntegral.integral_mono_on
        (hab := (by norm_num)) (hf := hnormInt) (hg := hmajorInt) hpoint
      have hnorm := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := fun t : ℝ => (z - c) • integrand (AffineMap.lineMap c z t))
        (by norm_num : (0 : ℝ) ≤ 1)
      have hintegral :
          ‖∫ t in (0 : ℝ)..1, (z - c) • integrand (AffineMap.lineMap c z t)‖ ≤
            C / (n + 1) := by
        refine le_trans hnorm ?_
        refine le_of_le_of_eq hmono ?_
        norm_num
        rfl
      conv_lhs => rhs; equals ∫ t in (0 : ℝ)..1,
        (z - c) • integrand (AffineMap.lineMap c z t) =>
        have hprimitive := normalizedDiskPrimitive_sub_center_eq_segmentIntegral
          (y := (0 : E)) hintegrand hz
        simpa [holomorphicPicardIterates, integrand] using hprimitive
      dsimp [C, d] at hintegral ⊢
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      refine le_of_le_of_eq hintegral ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hn]
      push_cast
      ring

end DOZZ.Proofs

end

section

/-! The normally convergent local Picard series and its differential equation. -/

namespace DOZZ.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The `n`th holomorphic Picard summand on the disk. -/
def holomorphicPicardTerm (c : ℂ) (r : ℝ)
    (H : ℂ → E →L[ℂ] E) (hH : DifferentiableOn ℂ H (Metric.ball c r)) (y : E)
    (n : ℕ) : ℂ → E :=
  (holomorphicPicardIterates c r H hH y n).1

/-- The sum of the holomorphic Picard summands. -/
def holomorphicPicardSolution (c : ℂ) (r : ℝ)
    (H : ℂ → E →L[ℂ] E) (hH : DifferentiableOn ℂ H (Metric.ball c r)) (y : E) : ℂ → E :=
  fun z => ∑' n, holomorphicPicardTerm c r H hH y n z

theorem holomorphicPicardTerm_differentiableOn (c : ℂ) (r : ℝ)
    (H : ℂ → E →L[ℂ] E) (hH : DifferentiableOn ℂ H (Metric.ball c r)) (y : E)
    (n : ℕ) : DifferentiableOn ℂ (holomorphicPicardTerm c r H hH y n) (Metric.ball c r) :=
  (holomorphicPicardIterates c r H hH y n).2

theorem holomorphicPicardTerm_norm_le (c : ℂ) (r M : ℝ)
    (H : ℂ → E →L[ℂ] E) (hH : DifferentiableOn ℂ H (Metric.ball c r)) (y : E)
    (hM : 0 ≤ M) (hHbound : ∀ z ∈ Metric.ball c r, ‖H z‖ ≤ M) :
    ∀ n : ℕ, ∀ z ∈ Metric.ball c r,
      ‖holomorphicPicardTerm c r H hH y n z‖ ≤
        ‖y‖ * (M * max r 0) ^ n / (n.factorial : ℝ) := by
  intro n z hz
  have hlocal := holomorphicPicardIterates_norm_le c r M H hH y hM hHbound n z hz
  have hdist0 := (Metric.mem_ball.mp hz).le
  simp [dist_eq_norm] at hdist0
  have hdist := hdist0.trans (le_max_left r 0)
  refine le_trans hlocal ?_
  gcongr

theorem holomorphicPicardSolution_apply_center (c : ℂ) (r : ℝ)
    (H : ℂ → E →L[ℂ] E) (hH : DifferentiableOn ℂ H (Metric.ball c r)) (y : E) :
    holomorphicPicardSolution c r H hH y c = y := by
  rw [holomorphicPicardSolution, tsum_eq_single 0 (by
    intro n hn
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ n =>
        have holomorphicPicardIterates_apply_center :
            ∀ n : ℕ, (holomorphicPicardIterates c r H hH y n).1 c = if n = 0 then y else 0 := by
          intro n
          cases n with
          | zero => rfl
          | succ _ =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, holomorphicPicardIterates]
              exact normalizedDiskPrimitive_apply_center c r _ 0 _
        have hc := holomorphicPicardIterates_apply_center (n + 1)
        assumption)]
  rfl

theorem holomorphicPicardSolution_hasDerivAt (c : ℂ) (r M : ℝ)
    (H : ℂ → E →L[ℂ] E) (hH : DifferentiableOn ℂ H (Metric.ball c r)) (y : E)
    (hM : 0 ≤ M) (hHbound : ∀ z ∈ Metric.ball c r, ‖H z‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.ball c r) :
    HasDerivAt (holomorphicPicardSolution c r H hH y)
      (H z (holomorphicPicardSolution c r H hH y z)) z := by
  have holomorphicPicardSolution_differentiableOn :
      DifferentiableOn ℂ (holomorphicPicardSolution c r H hH y) (Metric.ball c r) := by
    let R := max r 0
    let u : ℕ → ℝ := fun n => ‖y‖ * (M * R) ^ n / (n.factorial : ℝ)
    have hu : Summable u := by
      dsimp [u]
      simpa [mul_div_assoc] using
        (Real.summable_pow_div_factorial (M * R)).mul_left ‖y‖
    exact Complex.differentiableOn_tsum_of_summable_norm hu
      (holomorphicPicardTerm_differentiableOn c r H hH y) Metric.isOpen_ball (by
        intro n z hz
        simpa [u, R] using holomorphicPicardTerm_norm_le c r M H hH y hM hHbound n z hz)
  let R := max r 0
  let u : ℕ → ℝ := fun n => ‖y‖ * (M * R) ^ n / (n.factorial : ℝ)
  have hu : Summable u := by
    dsimp [u]
    simpa [mul_div_assoc] using
      (Real.summable_pow_div_factorial (M * R)).mul_left ‖y‖
  have hbound : ∀ n w, w ∈ Metric.ball c r →
      ‖holomorphicPicardTerm c r H hH y n w‖ ≤ u n := by
    intro n w hw
    simpa [u, R] using holomorphicPicardTerm_norm_le c r M H hH y hM hHbound n w hw
  have hderivSum := Complex.hasSum_deriv_of_summable_norm hu (holomorphicPicardTerm_differentiableOn c r H hH y)
    Metric.isOpen_ball hbound hz
  have hderivZero : deriv (holomorphicPicardTerm c r H hH y 0) z = 0 := by
    simp [holomorphicPicardTerm, holomorphicPicardIterates]
  have hderivSucc (n : ℕ) :
      deriv (holomorphicPicardTerm c r H hH y (n + 1)) z =
        H z (holomorphicPicardTerm c r H hH y n z) := by
    have holomorphicPicardIterates_hasDerivAt_succ :
        HasDerivAt (holomorphicPicardIterates c r H hH y (n + 1)).1
          (H z ((holomorphicPicardIterates c r H hH y n).1 z)) z := by
      simp only [holomorphicPicardIterates]
      exact hasDerivAt_normalizedDiskPrimitive
        _ hz
    simpa [holomorphicPicardTerm] using (holomorphicPicardIterates_hasDerivAt_succ).deriv
  let g : ℕ → E := fun n => deriv (holomorphicPicardTerm c r H hH y n) z
  have hshift : (∑' n, g (n + 1)) = ∑' n, g n := by
    simpa [g, hderivZero] using hderivSum.summable.sum_add_tsum_nat_add 1
  have hresult := ((holomorphicPicardSolution_differentiableOn z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  convert hresult using 1
  symm
  trans ∑' n, g n
  · exact hderivSum.tsum_eq.symm
  refine Eq.trans hshift.symm ?_
  trans ∑' n, H z (holomorphicPicardTerm c r H hH y n z)
  · apply tsum_congr
    exact hderivSucc
  exact (H z).map_tsum (hu.of_norm_bounded (hbound · z hz)) |>.symm

end DOZZ.Proofs

end

section

/-! Uniqueness from an arbitrary initial point in a convex domain, for overlap gluing. -/

open Set
open scoped NNReal

namespace DOZZ.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem holomorphic_linear_system_solution_unique_of_eq_at
    {S : Set ℂ} (hS : Convex ℝ S) (M : ℝ) (H : ℂ → E →L[ℂ] E) (hM : 0 ≤ M)
    (hHbound : ∀ z ∈ S, ‖H z‖ ≤ M)
    {F G : ℂ → E}
    (hF : ∀ z ∈ S, HasDerivAt F (H z (F z)) z)
    (hG : ∀ z ∈ S, HasDerivAt G (H z (G z)) z)
    {z₀ z : ℂ} (hz₀ : z₀ ∈ S) (hz : z ∈ S)
    (heq : F z₀ = G z₀) : F z = G z := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let path : ℝ → ℂ := AffineMap.lineMap z₀ z
  let fpath : ℝ → E := fun t => F (path t)
  let gpath : ℝ → E := fun t => G (path t)
  let v : ℝ → E → E := fun t x => (z - z₀) • H (path t) x
  let K := ‖z - z₀‖₊ * M.toNNReal
  have hseg :=
    hS.mapsTo_lineMap hz₀ hz
  have hv : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzWith K (v t) := by
    intro t ht
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    conv_lhs => rhs; rw [← smul_sub]
    rw [norm_smul]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (by
      trans ‖H (path t)‖ * ‖x - y‖
      · refine le_of_eq_of_le (b := ‖H (path t) (x - y)‖) ?_ ?_
        · simp
        exact (H (path t)).le_opNorm _
      exact mul_le_mul_of_nonneg_right (hHbound _ (hseg (Ico_subset_Icc_self ht))) (norm_nonneg _)) (norm_nonneg _)) ?_
    rw [show K = ‖z - z₀‖ * M by
      simp [K, hM, mul_comm], dist_eq_norm]; ring
  have hFpath : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt fpath (v t (fpath t)) t := by
    intro t ht
    have hcomp := (hF (path t) (hseg ht)).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := z₀) (b := z))
    simpa [fpath, v, path, Function.comp_def, AffineMap.lineMap_apply_module] using hcomp
  have hGpath : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt gpath (v t (gpath t)) t := by
    intro t ht
    simpa [gpath, v, path, Function.comp_def, AffineMap.lineMap_apply_module] using ((hG (path t) (hseg ht)).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := z₀) (b := z)))
  have hEq := ODE_solution_unique_of_mem_Icc_right
    (fun t ht => (hv t ht).lipschitzOnWith)
    (continuousOn_of_forall_continuousAt fun t ht => (hFpath t ht).continuousAt) (fun t ht => (hFpath t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (continuousOn_of_forall_continuousAt fun t ht => (hGpath t ht).continuousAt) (fun t ht => (hGpath t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (by simpa [fpath, gpath, path] using heq)
  simpa [fpath, gpath, path] using hEq (by norm_num : 1 ∈ Icc (0 : ℝ) 1)


end DOZZ.Proofs

end
