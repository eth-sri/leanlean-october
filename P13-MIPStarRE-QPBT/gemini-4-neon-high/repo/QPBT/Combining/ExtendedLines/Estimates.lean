module

public import QPBT.Combining.Lines
public import QPBT.Combining.ErrorBounds
public import QPBT.Combining.Points.Placement
public import MIPStarRE.LDT.Preliminaries.SwitchSandwichPrep.InnerProduct

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum DistanceCalculus

noncomputable section

/-! ## Weighted Cauchy-Schwarz and overlap gap bounds -/

private theorem stateQForm_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (M : Op ι) : stateQForm ψ Mᴴ = stateQForm ψ M := by
  change (inner ℂ ψ (Matrix.toEuclideanLin Mᴴ ψ)).re = (inner ℂ ψ (Matrix.toEuclideanLin M ψ)).re
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    ← inner_conj_symm, Complex.conj_re]

private theorem stateQForm_apply_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) {A B : Op ι} (hB : IsProj B) (hAB : Commute A B) :
    stateQForm (applyOperatorToState B ψ) A = stateQForm ψ (A * B) := by
  rw [← stateQForm_conjTranspose_mul_mul, hB.isSelfAdjoint.isHermitian.eq,
    ← hAB.eq, mul_assoc, hB.isIdempotentElem.eq]

private theorem sum_stateQForm_effect_eq_one {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (A : Measurement α ι) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    (∑ a : α, stateQForm ψ (A.effect a)) = 1 := by
  rw [← stateQForm_finset_sum, A.sum_eq_one, stateQForm_one, hψ, one_pow]

private theorem avgOver_sum_stateQForm_mul_le_one {X α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq ι] (μ : Distribution X) (A : X → Measurement α ι) (C : X → α → Op ι)
    (ψ : EuclideanSpace ℂ ι) (hμ : μ.IsProbability) (hψ : ‖ψ‖ = 1)
    (hC : ∀ x a, IsProj (C x a)) (hAC : ∀ x a, Commute ((A x).effect a) (C x a)) :
    avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * C x a)) ≤ 1 := by
  calc _ ≤ avgOver μ (fun _ => 1) := avgOver_mono μ _ _ fun x => by
        rw [← sum_stateQForm_effect_eq_one (A x) ψ hψ]
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 : stateQForm ψ ((A x).effect a * (1 - C x a)) =
            stateQForm ψ ((A x).effect a) - stateQForm ψ ((A x).effect a * C x a) := by
          simp [stateQForm, applyOperatorToState, mul_sub]
        have h2 : 0 ≤ stateQForm ψ ((A x).effect a * (1 - C x a)) := by
          rw [← stateQForm_apply_proj ψ (hC x a).one_sub ((Commute.one_right _).sub_right (hAC x a))]
          exact stateQForm_nonneg _ ((A x).pos a)
        linarith
    _ = 1 := avgOver_const_of_isProbability μ hμ 1

private theorem abs_overlap_gap_le_sqrt {X α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (μ : Distribution X) (A : X → Measurement α ι) (B C : X → α → Op ι)
    (ψ : EuclideanSpace ℂ ι) (hμ : μ.IsProbability) (hψ : ‖ψ‖ = 1) (ζ : ℝ)
    (hBC : opFamilyDistSq μ B C ψ ≤ ζ) :
    |avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * B x a)) -
      avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * C x a))| ≤ Real.sqrt ζ := by
  classical
  have hdiff : avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * B x a)) -
      avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * C x a)) =
      avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * (B x a - C x a))) := by
    rw [← avgOver_sub]
    exact avgOver_congr μ _ _ fun x => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp [stateQForm, applyOperatorToState, mul_sub]
  rw [hdiff]
  refine (MIPStarRE.LDT.Preliminaries.avgOver_abs_le_sqrt_of_pointwise μ _ _ (fun x => ?_)
    (fun x => Finset.sum_nonneg fun a _ => sq_nonneg _) (by rw [hμ.weight_sum_eq_one])).trans
    (Real.sqrt_le_sqrt hBC)
  let u (a : α) := applyOperatorToState ((A x).effect a) ψ
  let v (a : α) := applyOperatorToState (B x a - C x a) ψ
  have hrw : (∑ a, stateQForm ψ ((A x).effect a * (B x a - C x a))) = ∑ a, (inner ℂ (u a) (v a)).re :=
    Finset.sum_congr rfl fun a _ => by
      rw [stateQForm, applyOperatorToState_mul]
      have hadj : (Matrix.toEuclideanLin ((A x).effect a)).adjoint = Matrix.toEuclideanLin ((A x).effect a) := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, measurement_effect_hermitian]
      have h := LinearMap.adjoint_inner_right (Matrix.toEuclideanLin ((A x).effect a)) ψ (v a)
      rw [hadj] at h; exact congrArg Complex.re h
  have hleft : ∑ a, ‖u a‖ ^ 2 ≤ 1 := by
    rw [← sum_stateQForm_effect_eq_one (A x) ψ hψ]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [show ‖u a‖ ^ 2 = stateQForm ψ (((A x).effect a)ᴴ * (A x).effect a) by
      rw [@norm_sq_eq_re_inner ℂ]; unfold stateQForm u applyOperatorToState
      rw [Matrix.toEuclideanLin_conjTranspose_mul_self]; exact congrArg Complex.re
        (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin ((A x).effect a)) ψ _).symm,
      measurement_effect_hermitian]
    exact quadratic_form_mono (sq_le_self ((A x).pos a) (measurement_effect_le_one (A x) a)) ψ
  calc |∑ a, stateQForm ψ ((A x).effect a * (B x a - C x a))|
      = |∑ a, (inner ℂ (u a) (v a)).re| := by rw [hrw]
    _ ≤ ∑ a, |(inner ℂ (u a) (v a)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ‖u a‖ * ‖v a‖ := Finset.sum_le_sum fun a _ => (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ Real.sqrt (∑ a, ‖u a‖ ^ 2) * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset α) (fun a => ‖u a‖) (fun a => ‖v a‖)
    _ ≤ 1 * Real.sqrt (∑ a, ‖v a‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hleft) (Real.sqrt_nonneg _)
    _ = _ := one_mul _

private theorem abs_avgOver_sum_mul_mul_le {X α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (μ : Distribution X) (A : X → Measurement α ι) (B C : X → α → Op ι) (ψ : EuclideanSpace ℂ ι)
    (hB : ∀ x a, IsProj (B x a)) (hAB : ∀ x a, Commute ((A x).effect a) (B x a)) :
    |avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * (B x a * C x a)))| ≤
      Real.sqrt (avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * B x a))) *
        Real.sqrt (avgOver μ (fun x => ∑ a, stateQForm (applyOperatorToState (C x a) ψ) ((A x).effect a))) := by
  have hcs_pt (x : X) (a : α) :
      |stateQForm ψ ((A x).effect a * (B x a * C x a))| ≤
        Real.sqrt (stateQForm ψ ((A x).effect a * B x a)) *
          Real.sqrt (stateQForm (applyOperatorToState (C x a) ψ) ((A x).effect a)) := by
    let u := applyOperatorToState (B x a) ψ
    let v := applyOperatorToState (C x a) ψ
    have hM := (A x).pos a
    set R : Op ι := CFC.sqrt ((A x).effect a)
    have hRR : R * R = (A x).effect a := CFC.sqrt_mul_sqrt_self _ hM
    have hadjR : (Matrix.toEuclideanLin R).adjoint = Matrix.toEuclideanLin R := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq]
    have hsplit (w z : EuclideanSpace ℂ ι) :
        inner ℂ w (applyOperatorToState ((A x).effect a) z) =
          inner ℂ (applyOperatorToState R w) (applyOperatorToState R z) := by
      have h := LinearMap.adjoint_inner_right (Matrix.toEuclideanLin R) w (Matrix.toEuclideanLin R z)
      rw [hadjR] at h; rw [← hRR, applyOperatorToState_mul]; exact h
    have hnorm (w : EuclideanSpace ℂ ι) : ‖applyOperatorToState R w‖ = Real.sqrt (stateQForm w ((A x).effect a)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), @norm_sq_eq_re_inner ℂ, ← hsplit]; rfl
    have hrew : stateQForm ψ ((A x).effect a * (B x a * C x a)) =
        (inner ℂ u (applyOperatorToState ((A x).effect a) v)).re := by
      unfold stateQForm; rw [← mul_assoc, (hAB x a).eq, mul_assoc, applyOperatorToState_mul, applyOperatorToState_mul]
      have hadjB : (Matrix.toEuclideanLin (B x a)).adjoint = Matrix.toEuclideanLin (B x a) := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (hB x a).isSelfAdjoint.isHermitian.eq]
      have h := LinearMap.adjoint_inner_right (Matrix.toEuclideanLin (B x a)) ψ (applyOperatorToState ((A x).effect a) v)
      rw [hadjB] at h; exact congrArg Complex.re h
    rw [hrew, ← stateQForm_apply_proj ψ (hB x a) (hAB x a)]
    calc |(inner ℂ u (applyOperatorToState ((A x).effect a) v)).re|
        ≤ ‖inner ℂ u (applyOperatorToState ((A x).effect a) v)‖ := Complex.abs_re_le_norm _
      _ = ‖inner ℂ (applyOperatorToState R u) (applyOperatorToState R v)‖ := by rw [hsplit]
      _ ≤ ‖applyOperatorToState R u‖ * ‖applyOperatorToState R v‖ := norm_inner_le_norm _ _
      _ = _ := by rw [hnorm u, hnorm v]
  let g (x : X) := ∑ a, stateQForm ψ ((A x).effect a * B x a)
  let h (x : X) := ∑ a, stateQForm (applyOperatorToState (C x a) ψ) ((A x).effect a)
  have hg0 (x : X) : 0 ≤ g x := Finset.sum_nonneg fun a _ => by
    rw [← stateQForm_apply_proj ψ (hB x a) (hAB x a)]; exact stateQForm_nonneg _ ((A x).pos a)
  have hh0 (x : X) : 0 ≤ h x := Finset.sum_nonneg fun a _ => stateQForm_nonneg _ ((A x).pos a)
  have hsum (x : X) : |∑ a, stateQForm ψ ((A x).effect a * (B x a * C x a))| ≤ Real.sqrt (g x) * Real.sqrt (h x) := by
    calc _ ≤ ∑ a, |stateQForm ψ ((A x).effect a * (B x a * C x a))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, Real.sqrt (stateQForm ψ ((A x).effect a * B x a)) *
            Real.sqrt (stateQForm (applyOperatorToState (C x a) ψ) ((A x).effect a)) :=
          Finset.sum_le_sum fun a _ => hcs_pt x a
      _ ≤ Real.sqrt (∑ a, Real.sqrt (stateQForm ψ ((A x).effect a * B x a)) ^ 2) *
            Real.sqrt (∑ a, Real.sqrt (stateQForm (applyOperatorToState (C x a) ψ) ((A x).effect a)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (g x) * Real.sqrt (h x) := by
          rw [Finset.sum_congr rfl fun a _ => Real.sq_sqrt (by
              rw [← stateQForm_apply_proj ψ (hB x a) (hAB x a)]; exact stateQForm_nonneg _ ((A x).pos a)),
            Finset.sum_congr rfl fun a _ => Real.sq_sqrt (stateQForm_nonneg _ ((A x).pos a))]
  unfold avgOver
  calc |∑ x ∈ μ.support, μ.weight x * ∑ a, stateQForm ψ ((A x).effect a * (B x a * C x a))|
      ≤ ∑ x ∈ μ.support, μ.weight x * |∑ a, stateQForm ψ ((A x).effect a * (B x a * C x a))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ => by
          rw [abs_mul, abs_of_nonneg (μ.nonnegative x)])
    _ ≤ ∑ x ∈ μ.support, Real.sqrt (μ.weight x * g x) * Real.sqrt (μ.weight x * h x) :=
        Finset.sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (hsum x) (μ.nonnegative x)).trans_eq (by
          rw [Real.sqrt_mul (μ.nonnegative x), Real.sqrt_mul (μ.nonnegative x),
            show Real.sqrt (μ.weight x) * Real.sqrt (g x) * (Real.sqrt (μ.weight x) * Real.sqrt (h x)) =
              Real.sqrt (μ.weight x) * Real.sqrt (μ.weight x) * (Real.sqrt (g x) * Real.sqrt (h x)) by ring,
            Real.mul_self_sqrt (μ.nonnegative x)])
    _ ≤ Real.sqrt (∑ x ∈ μ.support, Real.sqrt (μ.weight x * g x) ^ 2) *
          Real.sqrt (∑ x ∈ μ.support, Real.sqrt (μ.weight x * h x) ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        rw [Finset.sum_congr rfl fun x _ => Real.sq_sqrt (mul_nonneg (μ.nonnegative x) (hg0 x)),
          Finset.sum_congr rfl fun x _ => Real.sq_sqrt (mul_nonneg (μ.nonnegative x) (hh0 x))]

private theorem abs_overlap_gap_le_sqrt_one_sub {X α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (μ : Distribution X) (A : X → Measurement α ι) (B C : X → α → Op ι) (ψ : EuclideanSpace ℂ ι)
    (hμ : μ.IsProbability) (hψ : ‖ψ‖ = 1) (hB : ∀ x a, IsProj (B x a)) (hC : ∀ x a, IsProj (C x a))
    (hAB : ∀ x a, Commute ((A x).effect a) (B x a)) (hAC : ∀ x a, Commute ((A x).effect a) (C x a)) :
    |avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * (C x a * B x a))) -
      avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * C x a))| ≤
      Real.sqrt (1 - avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * B x a))) := by
  have hpt (x : X) : (∑ a, stateQForm ψ ((A x).effect a * C x a)) -
      (∑ a, stateQForm ψ ((A x).effect a * (C x a * B x a))) =
      ∑ a, stateQForm ψ ((A x).effect a * (C x a * (1 - B x a))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp [stateQForm, applyOperatorToState, mul_sub]
  rw [abs_sub_comm, ← avgOver_sub, avgOver_congr μ _ _ hpt]
  have hcs := abs_avgOver_sum_mul_mul_le μ A C (fun x a => 1 - B x a) ψ hC hAC
  have h2 : avgOver μ (fun x => ∑ a, stateQForm (applyOperatorToState (1 - B x a) ψ) ((A x).effect a)) =
      1 - avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * B x a)) := by
    have hx (x : X) : (∑ a, stateQForm (applyOperatorToState (1 - B x a) ψ) ((A x).effect a)) =
        1 - ∑ a, stateQForm ψ ((A x).effect a * B x a) := by
      rw [← sum_stateQForm_effect_eq_one (A x) ψ hψ, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [stateQForm_apply_proj ψ (hB x a).one_sub ((Commute.one_right _).sub_right (hAB x a))]
        simp [stateQForm, applyOperatorToState, mul_sub]
    rw [avgOver_congr μ _ _ hx, avgOver_sub, avgOver_const_of_isProbability μ hμ]
  have h1 : Real.sqrt (avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * C x a))) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (avgOver_sum_stateQForm_mul_le_one μ A C ψ hμ hψ hC hAC)
  rw [h2] at hcs
  exact hcs.trans ((mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq (one_mul _))

private theorem one_sub_overlap_le_of_consistencyDefect {X α ι : Type*}
    [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (μ : Distribution X) (A Q : X → Measurement α ι) (R W : X → α → Op ι)
    (ψ : EuclideanSpace ℂ ι) (hμ : μ.IsProbability) (hψ : ‖ψ‖ = 1)
    (hQ : ∀ x, Measurement.IsProjective (Q x)) (hR : ∀ x a, IsProj (R x a))
    (hAQ : ∀ x a, Commute ((A x).effect a) ((Q x).effect a))
    (hAR : ∀ x a, Commute ((A x).effect a) (R x a))
    (hAW : ∀ x a, Commute ((A x).effect a) (W x a))
    (hWR : ∀ x a, W x a * R x a = W x a)
    (hnonneg : ∀ x a, 0 ≤ stateQForm ψ ((A x).effect a * (Q x).effect a)) (η ζ : ℝ)
    (hcons : consistencyDefect μ (fun x a => (A x).effect a) (fun x a => (Q x).effect a) ψ ≤ η)
    (hdist : opFamilyDistSq μ (fun x a => (Q x).effect a) (fun x a => (W x a)ᴴ) ψ ≤ ζ) :
    1 - avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * R x a)) ≤
      2 * Real.sqrt η + 2 * Real.sqrt ζ := by
  set ovQ := avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * (Q x).effect a))
  have h1 : 1 - ovQ ≤ η := by rw [← consistencyDefect_eq_one_sub_overlap μ A Q ψ hμ hψ]; exact hcons
  have hovQ0 : 0 ≤ ovQ := avgOver_nonneg μ _ fun x => Finset.sum_nonneg fun a _ => hnonneg x a
  have hovQ1 : ovQ ≤ 1 := avgOver_sum_stateQForm_mul_le_one μ A (fun x a => (Q x).effect a) ψ hμ hψ hQ hAQ
  have h1' : 1 - ovQ ≤ Real.sqrt η := by
    have h0 : 0 ≤ 1 - ovQ := by linarith
    rw [← Real.sqrt_sq h0]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hcomm_adj {U : Op ι} {x : X} {a : α} (h : Commute ((A x).effect a) U) :
      Commute ((A x).effect a) Uᴴ := by
    have h' := congrArg Matrix.conjTranspose h.eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, measurement_effect_hermitian] at h'
    exact h'.symm
  have h2 : |ovQ - avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * W x a))| ≤ Real.sqrt ζ := by
    rw [avgOver_congr μ _ _ fun x => Finset.sum_congr rfl fun a _ => by
      rw [← stateQForm_conjTranspose ψ ((A x).effect a * W x a), Matrix.conjTranspose_mul,
        measurement_effect_hermitian, (hcomm_adj (hAW x a)).eq.symm]]
    exact abs_overlap_gap_le_sqrt μ A (fun x a => (Q x).effect a) (fun x a => (W x a)ᴴ) ψ hμ hψ ζ hdist
  have h4 : |avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * ((Q x).effect a * R x a))) -
      avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * W x a))| ≤ Real.sqrt ζ := by
    have hpt (x : X) : (∑ a, stateQForm ψ ((A x).effect a * ((Q x).effect a * R x a))) -
        (∑ a, stateQForm ψ ((A x).effect a * W x a)) =
        ∑ a, stateQForm ψ ((A x).effect a * (R x a * ((Q x).effect a - W x a)ᴴ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hcomm := (hAQ x a).sub_right (hAW x a)
      have hsub : stateQForm ψ ((A x).effect a * ((Q x).effect a * R x a)) -
          stateQForm ψ ((A x).effect a * W x a) =
          stateQForm ψ ((A x).effect a * (((Q x).effect a - W x a) * R x a)) := by
        rw [sub_mul, hWR]; simp [stateQForm, applyOperatorToState, mul_sub]
      rw [hsub, ← stateQForm_conjTranspose ψ ((A x).effect a * (((Q x).effect a - W x a) * R x a)),
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, measurement_effect_hermitian,
        (hR x a).isSelfAdjoint.isHermitian.eq, ((hAR x a).mul_right (hcomm_adj hcomm)).eq.symm]
    rw [← avgOver_sub, avgOver_congr μ _ _ hpt]
    have hcs := abs_avgOver_sum_mul_mul_le μ A R (fun x a => ((Q x).effect a - W x a)ᴴ) ψ hR hAR
    have hf1 : Real.sqrt (avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * R x a))) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (avgOver_sum_stateQForm_mul_le_one μ A R ψ hμ hψ hR hAR)
    have hf2 : avgOver μ (fun x => ∑ a, stateQForm (applyOperatorToState ((Q x).effect a - W x a)ᴴ ψ) ((A x).effect a)) ≤ ζ :=
      (avgOver_mono μ _ _ fun x => Finset.sum_le_sum fun a _ =>
        (quadratic_form_mono (measurement_effect_le_one (A x) a) _).trans_eq (stateQForm_one _)).trans
        (le_of_eq_of_le (avgOver_congr μ _ _ fun x => Finset.sum_congr rfl fun a _ => by
          rw [Matrix.conjTranspose_sub, measurement_effect_hermitian]) hdist)
    exact hcs.trans ((mul_le_mul hf1 (Real.sqrt_le_sqrt hf2) (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h5 : |avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * ((Q x).effect a * R x a))) -
      avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * R x a))| ≤ Real.sqrt η := by
    have hpt (x : X) : (∑ a, stateQForm ψ ((A x).effect a * R x a)) -
        (∑ a, stateQForm ψ ((A x).effect a * ((Q x).effect a * R x a))) =
        ∑ a, stateQForm ψ ((A x).effect a * ((1 - (Q x).effect a) * R x a)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp [stateQForm, applyOperatorToState, sub_mul, mul_sub]
    rw [abs_sub_comm, ← avgOver_sub, avgOver_congr μ _ _ hpt]
    have hcs := abs_avgOver_sum_mul_mul_le μ A (fun x a => 1 - (Q x).effect a) R ψ
      (fun x a => (hQ x a).one_sub) (fun x a => (Commute.one_right _).sub_right (hAQ x a))
    have hf : avgOver μ (fun x => ∑ a, stateQForm ψ ((A x).effect a * (1 - (Q x).effect a))) = 1 - ovQ := by
      have hx (x : X) : (∑ a, stateQForm ψ ((A x).effect a * (1 - (Q x).effect a))) =
          1 - ∑ a, stateQForm ψ ((A x).effect a * (Q x).effect a) := by
        rw [← sum_stateQForm_effect_eq_one (A x) ψ hψ, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by simp [stateQForm, applyOperatorToState, mul_sub]
      rw [avgOver_congr μ _ _ hx, avgOver_sub, avgOver_const_of_isProbability μ hμ]
    have hs : avgOver μ (fun x => ∑ a, stateQForm (applyOperatorToState (R x a) ψ) ((A x).effect a)) ≤ 1 := by
      rw [avgOver_congr μ _ _ fun x => Finset.sum_congr rfl fun a _ =>
        stateQForm_apply_proj ψ (hR x a) (hAR x a)]
      exact avgOver_sum_stateQForm_mul_le_one μ A R ψ hμ hψ hR hAR
    have hs1 : Real.sqrt (avgOver μ (fun x => ∑ a, stateQForm (applyOperatorToState (R x a) ψ) ((A x).effect a))) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs
    rw [hf] at hcs
    exact hcs.trans ((mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)).trans ((mul_one _).le.trans (Real.sqrt_le_sqrt h1)))
  have h2' := abs_le.mp h2; have h4' := abs_le.mp h4; have h5' := abs_le.mp h5
  linarith [h2'.1, h4'.1, h5'.1, h2'.2, h4'.2, h5'.2]

/-! ## Conditional extended-line measurements and axis degree -/

private theorem map_weight_pos_of_weight_pos {S T : Type*} [DecidableEq T]
    (ν : Distribution S) (f : S → T) (s : S) (h : 0 < ν.weight s) :
    0 < (ν.map f).weight (f s) := by
  classical
  have hmem : s ∈ ν.support := by by_contra hnot; simp [ν.outsideSupport s hnot] at h
  exact h.trans_le (Finset.single_le_sum (fun o _ => ν.nonnegative o) (Finset.mem_filter.mpr ⟨hmem, rfl⟩))

private theorem directLinePointDist_line_weight_pos (params : DirectLdParams)
    (line : DirectLineDesc params) : 0 < ((directLinePointDist params).map Prod.fst).weight line := by
  have hunif (s : DirectLdSpace params) : 0 < (uniformDistribution (DirectLdSpace params)).weight s := by
    rw [uniformDistribution_weight_apply]; positivity
  refine map_weight_pos_of_weight_pos _ Prod.fst (line, line.base) ?_
  cases line with
  | axis base index baseFixed =>
    let s : DirectLdSpace params := ⟨base, index, 0⟩
    have ha := map_weight_pos_of_weight_pos _ (fun u => (directALineDescOf params u, u.point)) s (hunif s)
    have hd : directALineDescOf params s = .axis base index baseFixed := by simp [directALineDescOf, s, baseFixed]
    change 0 < (directALinePointDist params).weight _ at ha; rw [hd] at ha
    have ho := (directDLinePointDist params).nonnegative (.axis base index baseFixed, base)
    change 0 < (1 / 2 : ℝ) * (directALinePointDist params).weight _ + (1 - 1 / 2) * (directDLinePointDist params).weight _
    dsimp only [DirectLineDesc.base]; linarith
  | diagonal base index dir baseFixed prefixZero =>
    let s : DirectLdSpace params := ⟨base, index, dir⟩
    have hp : directPrefixProjection index dir = dir := funext fun c => by
      simp only [directPrefixProjection]; split_ifs with hb; exacts [(prefixZero c hb).symm, rfl]
    have hd0 := map_weight_pos_of_weight_pos _ (fun u => (directDLineDescOf params u, u.point)) s (hunif s)
    have hd : directDLineDescOf params s = .diagonal base index dir baseFixed prefixZero := by
      simp [directDLineDescOf, s, hp, baseFixed]
    change 0 < (directDLinePointDist params).weight _ at hd0; rw [hd] at hd0
    have ho := (directALinePointDist params).nonnegative (.diagonal base index dir baseFixed prefixZero, base)
    change 0 < (1 / 2 : ℝ) * (directALinePointDist params).weight _ + (1 - 1 / 2) * (directDLinePointDist params).weight _
    dsimp only [DirectLineDesc.base]; linarith

abbrev SubLineWitness.Fiber {params : AdmissibleParams} (sublines : SubLineWitness params)
    (line : DirectLineDesc params.extendedDirectLd) :=
  ↥(sublines.D.support.filter (fun sample => sample.1 = line))

theorem SubLineWitness.fiber_mass_pos {params : AdmissibleParams}
    (sublines : SubLineWitness params) (line : DirectLineDesc params.extendedDirectLd) :
    0 < (sublines.D.map Prod.fst).weight line := by
  rw [sublines.extended_marginal]; exact directLinePointDist_line_weight_pos _ _

def SubLineWitness.conditionalLaw {params : AdmissibleParams}
    (sublines : SubLineWitness params) (line : DirectLineDesc params.extendedDirectLd) :
    Distribution (sublines.Fiber line) where
  support := Finset.univ
  weight s := sublines.D.weight s.val / (sublines.D.map Prod.fst).weight line
  nonnegative s := div_nonneg (sublines.D.nonnegative s.val) (sublines.fiber_mass_pos line).le
  outsideSupport s h := (h (Finset.mem_univ s)).elim

theorem SubLineWitness.conditionalLaw_isProbability {params : AdmissibleParams}
    (sublines : SubLineWitness params) (line : DirectLineDesc params.extendedDirectLd) :
    (sublines.conditionalLaw line).IsProbability := by
  change (∑ s : sublines.Fiber line, sublines.D.weight s.val / (sublines.D.map Prod.fst).weight line) = 1
  rw [← Finset.sum_div, Finset.sum_coe_sort]
  exact div_self (sublines.fiber_mass_pos line).ne'

theorem SubLineWitness.exists_affineData {params : AdmissibleParams}
    (sublines : SubLineWitness params) (sample : SubLineTriple params)
    (hsample : sample ∈ sublines.D.support) :
    ∃ data : Fin 8 → PauliScalar params,
      IsCombineLineCompatible (directPointToPauli params sample.1.base)
        (directPointToPauli params sample.1.direction)
        sample.2.1.base sample.2.1.direction sample.2.2.base sample.2.2.direction
        (data 0) (data 1) (data 2) (data 3) (data 4) (data 5) (data 6) (data 7) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, h⟩ := sublines.compatibility sample hsample
  exact ⟨![a0, a1, a2, a3, a4, a5, a6, a7], h⟩

def SubLineWitness.affineData {params : AdmissibleParams}
    (sublines : SubLineWitness params) (sample : SubLineTriple params)
    (hsample : sample ∈ sublines.D.support) : Fin 8 → PauliScalar params :=
  Classical.choose (sublines.exists_affineData sample hsample)

def SubLineWitness.combinedPolynomial {params : AdmissibleParams}
    (sublines : SubLineWitness params) (sample : SubLineTriple params)
    (hsample : sample ∈ sublines.D.support)
    (polynomials : DegPoly params.toLdParams (params.m * params.d) ×
      DegPoly params.toLdParams (params.m * params.d)) :
    DirectDegPoly params.extendedDirectLd (params.m * params.d + 1) :=
  let d := sublines.affineData sample hsample
  fun i => (extendedDirectScalarEquiv params).symm
    (combineLinePoly (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) polynomials.1 polynomials.2 i)

def SubLineWitness.extendedMeasurement {params : AdmissibleParams}
    {error pointError lineError : ℝ} {setting : ProjectiveSetting params error}
    {points : CombinedPointsWitness setting pointError}
    (sublines : SubLineWitness params) (lines : CombinedLinesWitness setting points lineError)
    (side : PlayerSide) (line : DirectLineDesc params.extendedDirectLd) :
    Quantum.Measurement (DirectDegPoly params.extendedDirectLd (params.m * params.d + 1))
      (setting.ExpandedLocalSpace side) := by
  let fam (s : sublines.Fiber line) :=
    (lines.T side s.val.2.1 s.val.2.2).postprocess
      (sublines.combinedPolynomial s.val (Finset.mem_filter.mp s.property).1)
  have hsum : (∑ p, averageOperatorOverDistribution (sublines.conditionalLaw line)
      (fun s => (fam s).effect p)) = 1 := by
    rw [← averageOperatorOverDistribution_sum]; simp only [Quantum.Measurement.sum_eq_one]
    exact averageOperatorOverDistribution_const_of_isProbability _ (sublines.conditionalLaw_isProbability line) 1
  exact { effect := fun p => averageOperatorOverDistribution (sublines.conditionalLaw line) (fun s => (fam s).effect p)
          pos := fun p => averageOperatorOverDistribution_nonneg _ _ (fun s => (fam s).pos p)
          sum_le_one := hsum.le, sum_eq_one := hsum }

theorem SubLineWitness.extendedMeasurement_axis_degree {params : AdmissibleParams}
    {error pointError lineError : ℝ} {setting : ProjectiveSetting params error}
    {points : CombinedPointsWitness setting pointError}
    (sublines : SubLineWitness params) (lines : CombinedLinesWitness setting points lineError)
    (side : PlayerSide) (line : DirectLineDesc params.extendedDirectLd)
    (polynomial : DirectDegPoly params.extendedDirectLd (params.m * params.d + 1))
    (haxis : line.kind = .axis) (hdegree : ¬ ∀ index, params.d < index.val → polynomial index = 0) :
    (sublines.extendedMeasurement lines side line).effect polynomial = 0 := by
  classical
  refine Finset.sum_eq_zero fun s _ => ?_
  have hs := (Finset.mem_filter.mp s.property).1
  have hsAxis : s.val.1.kind = .axis := by rw [(Finset.mem_filter.mp s.property).2]; exact haxis
  have hsrc := sublines.axis_closure s.val hs hsAxis
  suffices h0 : ((lines.T side s.val.2.1 s.val.2.2).postprocess
      (sublines.combinedPolynomial s.val hs)).effect polynomial = 0 by
    exact (congrArg (fun op => (sublines.conditionalLaw line).weight s • op) h0).trans (smul_zero _)
  rw [Quantum.Measurement.postprocess_effect]
  refine Finset.sum_eq_zero fun pair hpair => ?_
  by_cases hX : pair.1.FitsDegree params.d
  · by_cases hZ : pair.2.FitsDegree params.d
    · refine (hdegree fun idx hidx => ?_).elim
      rw [← (Finset.mem_filter.mp hpair).2]
      let d := sublines.affineData s.val hs
      have hcompat := Classical.choose_spec (sublines.exists_affineData s.val hs)
      have haxis_alt : (d 5 = 0 ∧ d 7 = 0) ∨ (d 1 = 0 ∧ d 3 = 0) := by
        have hcoord : directPointToPauli params s.val.1.direction = coordinateDirection s.val.1.index := by
          have hl : ∀ l : DirectLineDesc params.extendedDirectLd, l.kind = .axis →
              directPointToPauli params l.direction = coordinateDirection l.index := by
            intro l hl; cases l with
            | axis => exact directPointToPauli_coordinateDirection params _
            | diagonal => cases hl
          exact hl s.val.1 hsAxis
        by_cases hsp : s.val.1.index = alphaVar params.m ∨ s.val.1.index = betaVar params.m
        · right
          have hpr : projX (directPointToPauli params s.val.1.direction) = 0 ∧
              projZ (directPointToPauli params s.val.1.direction) = 0 := by
            rw [hcoord]; rcases hsp with h | h <;> rw [h]
            · exact ⟨projX_coordinateDirection_alphaVar, projZ_coordinateDirection_alphaVar⟩
            · exact ⟨projX_coordinateDirection_betaVar, projZ_coordinateDirection_betaVar⟩
          have h0 := hcompat.2.2.2.2 0; have h1 := hcompat.2.2.2.2 1
          simp only [zero_smul, add_zero, mul_zero] at h0
          simp only [one_smul, mul_one, projX_add, projZ_add, hpr.1, hpr.2, add_zero] at h1
          have hnz (l : LineDesc params.toLdParams) (hl : l.kind = .axis) : l.direction ≠ 0 := by
            cases l with
            | axis b seed bf => intro hz; have hc := congrFun hz (chiIndex _ seed); simp [LineDesc.direction, coordinateDirection] at hc
            | diagonal => cases hl
          have hsl {pt b dir : Fin params.m → PauliScalar params} {off sl : PauliScalar params}
              (hd : dir ≠ 0) (ha : pt = b + off • dir) (hb : pt = b + (off + sl) • dir) : sl = 0 :=
            (smul_eq_zero.mp (add_left_cancel (a := off • dir) (by
              simpa only [add_smul, add_zero] using (add_left_cancel (ha.symm.trans hb)).symm))).resolve_right hd
          exact ⟨hsl (hnz _ hsrc.1) h0.1 h1.1, hsl (hnz _ hsrc.2) h0.2 h1.2⟩
        · left
          dsimp only [d, SubLineWitness.affineData]
          rw [← hcompat.2.1, ← hcompat.2.2.2.1, hcoord]
          simp [coordinateDirection, Ne.symm (not_or.mp hsp).1, Ne.symm (not_or.mp hsp).2]
      have hnd {p : Fin (params.m * params.d + 1) → PauliScalar params}
          (hp : ∀ i, params.d < i.val → p i = 0) : (linePolynomialOfCoefficients p).natDegree ≤ params.d :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => by
          by_cases hi : i.val ≤ params.d
          · refine Polynomial.natDegree_mul_le.trans ?_
            have hpow := Polynomial.natDegree_pow_le (p := (Polynomial.X : Polynomial (PauliScalar params))) (n := i.val)
            simp only [Polynomial.natDegree_X, Nat.mul_one] at hpow
            simpa using hpow.trans hi
          · simp [hp i (Nat.lt_of_not_ge hi)]
      have hcomp (q : Polynomial (PauliScalar params)) (off sl : PauliScalar params)
          (hq : q.natDegree ≤ params.d) :
          (q.comp (Polynomial.C off + Polynomial.C sl * Polynomial.X)).natDegree ≤ params.d :=
        Polynomial.natDegree_comp_le.trans (by
          have ha : (Polynomial.C off + Polynomial.C sl * Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
              (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_le])))
          simpa using Nat.mul_le_mul hq ha)
      have htot : (combineLinePolynomial (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) pair.1 pair.2).natDegree ≤ params.d := by
        unfold combineLinePolynomial
        rcases haxis_alt with ⟨ha, hb⟩ | ⟨hx, hz⟩
        · simp only [ha, hb, Polynomial.C_0, zero_mul, add_zero]
          exact (Polynomial.natDegree_add_le _ _).trans (max_le
            (Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C, Nat.zero_add] using hcomp _ _ _ (hnd hX)))
            (Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C, Nat.zero_add] using hcomp _ _ _ (hnd hZ))))
        · simp only [hx, hz, Polynomial.C_0, zero_mul, add_zero, Polynomial.comp_C]
          have ht (c sl v : PauliScalar params) : ((Polynomial.C c + Polynomial.C sl * Polynomial.X) * Polynomial.C v).natDegree ≤ params.d :=
            Polynomial.natDegree_mul_le.trans (by
              simp only [Polynomial.natDegree_C, Nat.add_zero]
              exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
                (Polynomial.natDegree_mul_le.trans (by simpa using params.hd))))
          exact (Polynomial.natDegree_add_le _ _).trans (max_le (ht _ _ _) (ht _ _ _))
      have hzero : combineLinePoly (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) pair.1 pair.2 idx = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (htot.trans_lt hidx)
      change (extendedDirectScalarEquiv params).symm _ = 0
      erw [hzero]; exact map_zero _
    · exact lines.axis_degree_Z side _ _ _ _ hsrc.2 hZ
  · exact lines.axis_degree_X side _ _ _ _ hsrc.1 hX

/-! ## Parameter resampling and unified Pauli deficits -/

private theorem avgOver_directLine_resample (params : DirectLdParams)
    (V : Fin params.m → (Fin params.m → DirectScalarQ params) → (Fin params.m → DirectScalarQ params))
    (mk : (i : Fin params.m) → (dir : Fin params.m → DirectScalarQ params) →
      (pt : Fin params.m → DirectScalarQ params) → DirectLineDesc params)
    (hbase : ∀ i dir pt, (mk i dir pt).base = lineRepMap (V i dir) pt)
    (hdir : ∀ i dir pt, (mk i dir pt).direction = V i dir)
    (hmkeq : ∀ i dir pt₁ pt₂, lineRepMap (V i dir) pt₁ = lineRepMap (V i dir) pt₂ → mk i dir pt₁ = mk i dir pt₂)
    (q : DirectLineDesc params × (Fin params.m → DirectScalarQ params) → ℝ) :
    avgOver (uniformDistribution (DirectLdSpace params)) (fun s => q (mk s.index s.direction s.point, s.point)) =
      avgOver (uniformDistribution (DirectLdSpace params)) (fun s =>
        avgOver (uniformDistribution (DirectScalarQ params)) (fun t =>
          q (mk s.index s.direction s.point, (mk s.index s.direction s.point).base + t • (mk s.index s.direction s.point).direction))) := by
  classical
  rw [← uniformDistribution_map_equiv (directLdSpaceIndexEquiv params).symm]
  simp only [Distribution.avgOver_map, uniformDistribution_prod, SandwichProduct.avgOver_distribution_prod]
  refine avgOver_congr _ _ _ fun i => ?_
  conv_lhs => rw [avgOver_comm]
  conv_rhs => rw [avgOver_comm]
  refine avgOver_congr _ _ _ fun dir => ?_
  have h := avgOver_uniform_lineRepMap_resample_parameter (V i dir)
    (fun b pt => q (mk i dir b, pt))
  refine (avgOver_congr _ _ _ fun pt => ?_).trans (h.trans (avgOver_congr _ _ _ fun pt => avgOver_congr _ _ _ fun t => ?_))
  · dsimp only [directLdSpaceIndexEquiv, Equiv.coe_fn_symm_mk]
    rw [hmkeq i dir pt (lineRepMap (V i dir) pt) (lineRepMap_apply_self _ _).symm]
  · dsimp only [directLdSpaceIndexEquiv, Equiv.coe_fn_symm_mk]
    rw [hbase, hdir, hmkeq i dir (lineRepMap (V i dir) pt) pt (lineRepMap_apply_self _ _)]

private theorem avgOver_directLinePointDist_resample_parameter (params : DirectLdParams)
    (q : DirectLineDesc params × (Fin params.m → DirectScalarQ params) → ℝ) :
    avgOver (directLinePointDist params) q =
      avgOver ((directLinePointDist params).map Prod.fst) (fun line =>
        avgOver (uniformDistribution (DirectScalarQ params)) (fun t => q (line, line.base + t • line.direction))) := by
  rw [Distribution.avgOver_map, directLinePointDist, avgOver_mix, avgOver_mix]
  congr 1
  · congr 1; unfold directALinePointDist; simp only [Distribution.avgOver_map]
    exact avgOver_directLine_resample params (fun i _ => coordinateDirection i)
      (fun i dir pt => directALineDescOf params ⟨pt, i, dir⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun i dir pt₁ pt₂ h => by simp [directALineDescOf, h]) q
  · congr 1; unfold directDLinePointDist; simp only [Distribution.avgOver_map]
    exact avgOver_directLine_resample params (fun i dir => directPrefixProjection i dir)
      (fun i dir pt => directDLineDescOf params ⟨pt, i, dir⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun i dir pt₁ pt₂ h => by simp [directDLineDescOf, h]) q

private theorem placed_overlap_postprocess {P : AdmissibleParams} {ε : ℝ}
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (S : ProjectiveSetting P ε) (p1 p2 : Placement)
    (M : Quantum.Measurement A (S.ExpandedLocalSpace p1.side)) (f : A → B)
    (R : B → Op (S.ExpandedLocalSpace p2.side)) :
    (∑ b, stateQForm S.psiHat (S.place p1 ((M.postprocess f).effect b) * S.place p2 (R b))) =
      ∑ a, stateQForm S.psiHat (S.place p1 (M.effect a) * S.place p2 (R (f a))) := by
  classical
  simp only [Quantum.Measurement.postprocess_effect, S.place_finsetSum, Finset.sum_mul, stateQForm_finset_sum]
  exact (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => by
    rw [(Finset.mem_filter.mp ha).2]).trans (Finset.sum_fiberwise _ _ _)

private theorem place_isProj {P : AdmissibleParams} {ε : ℝ} (S : ProjectiveSetting P ε) (p : Placement)
    {E : Op (S.ExpandedLocalSpace p.side)} (hE : IsProj E) : IsProj (S.place p E) :=
  isStarProjection_iff'.2 ⟨by change S.place p E * S.place p E = S.place p E
                              rw [← S.place_mul, hE.isIdempotentElem.eq],
    by rw [Matrix.star_eq_conjTranspose, ← S.place_conjTranspose, hE.isSelfAdjoint.isHermitian.eq]⟩

private theorem pointMeasExpOption_isProj {P : AdmissibleParams} {ε : ℝ} (S : ProjectiveSetting P ε)
    (side : PlayerSide) (W : PauliKind) (u : Fin P.m → PauliScalar P) (o : Option (PauliScalar P)) :
    IsProj ((S.pointMeasExpOption side W u).effect o) := by
  cases o with
  | none => rw [S.pointMeasExpOption_effect_none]; exact IsStarProjection.zero _
  | some a => rw [S.pointMeasExpOption_effect_some]; exact S.pointMeasExp_isProjective side W u a

private theorem completedPair_effect_some {β γ d : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [Fintype d] [DecidableEq d]
    (Q : Measurement (β × γ) d) (bc : β × γ) :
    (Q.postprocess fun ab => (some ab.1, some ab.2)).effect (some bc.1, some bc.2) = Q.effect bc := by
  rw [Quantum.Measurement.postprocess_effect,
    show (Finset.univ.filter fun cd : β × γ => (some cd.1, some cd.2) = (some bc.1, some bc.2)) = {bc} by
      ext cd; simp [Prod.ext_iff, eq_comm]]
  simp

private theorem completedPair_effect_none {β γ d : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [Fintype d] [DecidableEq d]
    (Q : Measurement (β × γ) d) (o : Option β × Option γ) (ho : ∀ bc : β × γ, (some bc.1, some bc.2) ≠ o) :
    (Q.postprocess fun ab => (some ab.1, some ab.2)).effect o = 0 := by
  rw [Quantum.Measurement.postprocess_effect]
  exact Finset.sum_eq_zero fun bc hbc => absurd (Finset.mem_filter.mp hbc).2 (ho bc)

private theorem completedPair_norm_sq_sum {P : AdmissibleParams} {ε δ : ℝ} {S : ProjectiveSetting P ε}
    (points : CombinedPointsWitness S δ) (p : Placement) (x z : Fin P.m → PauliScalar P)
    (Gc : Option (PauliScalar P) × Option (PauliScalar P) → Op (S.ExpandedLocalSpace p.side))
    (G : PauliScalar P × PauliScalar P → Op (S.ExpandedLocalSpace p.side))
    (hs : ∀ ab, Gc (some ab.1, some ab.2) = G ab) (hn1 : ∀ o2, Gc (none, o2) = 0) (hn2 : ∀ o1, Gc (o1, none) = 0) :
    (∑ o : Option (PauliScalar P) × Option (PauliScalar P),
      ‖applyOperatorToState (S.place p (((points.Q p.side x z).postprocess fun ab => (some ab.1, some ab.2)).effect o) -
        S.place p (Gc o)) S.psiHat‖ ^ 2) =
      ∑ ab : PauliScalar P × PauliScalar P,
        ‖applyOperatorToState (S.place p ((points.Q p.side x z).effect ab) - S.place p (G ab)) S.psiHat‖ ^ 2 := by
  have h01 (o2) : ‖applyOperatorToState (S.place p (((points.Q p.side x z).postprocess fun ab =>
      (some ab.1, some ab.2)).effect (none, o2)) - S.place p (Gc (none, o2))) S.psiHat‖ ^ 2 = 0 := by
    rw [completedPair_effect_none _ _ (fun _ => by simp), hn1, S.place_zero, sub_self]; simp [applyOperatorToState]
  have h02 (o1) : ‖applyOperatorToState (S.place p (((points.Q p.side x z).postprocess fun ab =>
      (some ab.1, some ab.2)).effect (o1, none)) - S.place p (Gc (o1, none))) S.psiHat‖ ^ 2 = 0 := by
    rw [completedPair_effect_none _ _ (fun _ => by simp), hn2, S.place_zero, sub_self]; simp [applyOperatorToState]
  rw [Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_eq_zero fun o2 _ => h01 o2, zero_add]
  rw [Finset.sum_congr rfl fun b _ => by rw [Fintype.sum_option, h02 (some b), zero_add],
    ← Fintype.sum_prod_type (f := fun ab : PauliScalar P × PauliScalar P =>
      ‖applyOperatorToState (S.place p (((points.Q p.side x z).postprocess fun ab =>
        (some ab.1, some ab.2)).effect (some ab.1, some ab.2)) - S.place p (Gc (some ab.1, some ab.2))) S.psiHat‖ ^ 2)]
  exact Finset.sum_congr rfl fun ab _ => by rw [completedPair_effect_some, hs]

private theorem ordered_dist_le_four {P : AdmissibleParams} {ε δ : ℝ} {S : ProjectiveSetting P ε}
    (points : CombinedPointsWitness S δ) (p : Placement)
    (G : (Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P) → PauliScalar P × PauliScalar P → Op (S.ExpandedLocalSpace p.side))
    (hG : ∀ q : Placement, q.IsOpposite p →
      opFamilyDistSq (uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)))
        (fun xz ab => S.place q ((points.Q q.side xz.1 xz.2).effect ab))
        (fun xz ab => S.place p (G xz ab)) S.psiHat ≤ δ) :
    opFamilyDistSq (uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)))
      (fun xz ab => S.place p ((points.Q p.side xz.1 xz.2).effect ab))
      (fun xz ab => S.place p (G xz ab)) S.psiHat ≤ 4 * δ := by
  have ⟨q, hpq, hqp⟩ : ∃ q : Placement, p.IsOpposite q ∧ q.IsOpposite p := by
    cases p <;> first | exact ⟨.BA'', trivial, trivial⟩ | exact ⟨.AA', trivial, trivial⟩
                      | exact ⟨.AB'', trivial, trivial⟩ | exact ⟨.BB', trivial, trivial⟩
  have htri := opFamilyDistSq_le_of_le_of_le
    (uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)))
    (fun xz ab => S.place p ((points.Q p.side xz.1 xz.2).effect ab))
    (fun xz ab => S.place q ((points.Q q.side xz.1 xz.2).effect ab))
    (fun xz ab => S.place p (G xz ab)) S.psiHat δ δ (points.self_consistent p q hpq) (hG q hqp)
  linarith

private theorem subline_pauli_deficit_le {P : AdmissibleParams} {ε δQ δP : ℝ} {S : ProjectiveSetting P ε}
    {points : CombinedPointsWitness S δQ} (sublines : SubLineWitness P) (lines : CombinedLinesWitness S points δP)
    (first second : Placement) (hop : first.IsOpposite second) (W : PauliKind) :
    let R (x z : Fin P.m → PauliScalar P) (o : Option (PauliScalar P) × Option (PauliScalar P)) := match W with
      | .X => (S.pointMeasExpOption second.side .X x).effect o.1
      | .Z => (S.pointMeasExpOption second.side .Z z).effect o.2
    1 - avgOver (Distribution.prod sublines.D (uniformDistribution (DirectScalarQ P.extendedDirectLd)))
      (fun s => ∑ o : Option (PauliScalar P) × Option (PauliScalar P), stateQForm S.psiHat
        ((S.placedMeasurement first ((lines.T first.side s.1.2.1 s.1.2.2).postprocess fun fs =>
          (evalOpt s.1.2.1 (projX (directPointToPauli P (s.1.1.base + s.2 • s.1.1.direction))) fs.1,
            evalOpt s.1.2.2 (projZ (directPointToPauli P (s.1.1.base + s.2 • s.1.1.direction))) fs.2))).effect o *
          S.place second (R (projX (directPointToPauli P (s.1.1.base + s.2 • s.1.1.direction)))
            (projZ (directPointToPauli P (s.1.1.base + s.2 • s.1.1.direction))) o))) ≤
      2 * Real.sqrt (4 * (P.m : ℝ) ^ 2 * δP) + 2 * Real.sqrt (4 * δQ) := by
  intro R
  let F (w : (LineDesc P.toLdParams × LineDesc P.toLdParams) × (Fin P.m → PauliScalar P)) : ℝ :=
    ∑ pair, stateQForm S.psiHat
      (S.place first ((lines.T first.side w.1.1 w.1.2).effect pair) *
        S.place second ((S.pointMeasExpOption second.side W w.2).effect
          (match W with | .X => evalOpt w.1.1 w.2 pair.1 | .Z => evalOpt w.1.2 w.2 pair.2)))
  let sel (x z : Fin P.m → PauliScalar P) : Fin P.m → PauliScalar P :=
    match W with | .X => x | .Z => z
  have hreg (lX lZ : LineDesc P.toLdParams) (x z : Fin P.m → PauliScalar P) :
      (∑ o : Option (PauliScalar P) × Option (PauliScalar P), stateQForm S.psiHat
        ((S.placedMeasurement first ((lines.T first.side lX lZ).postprocess fun fs =>
          (evalOpt lX x fs.1, evalOpt lZ z fs.2))).effect o * S.place second (R x z o))) =
      F ((lX, lZ), sel x z) := by
    simpa only [ProjectiveSetting.placedMeasurement_effect, F, R, sel] using
      (placed_overlap_postprocess S first second (lines.T first.side lX lZ)
        (fun fs => (evalOpt lX x fs.1, evalOpt lZ z fs.2)) (R x z)).trans (by cases W <;> rfl)
  obtain ⟨comp, hcomp, hmixX, hmixZ⟩ := sublines.source_mixture
  have havg_eq :
      avgOver (Distribution.prod sublines.D (uniformDistribution (DirectScalarQ P.extendedDirectLd)))
        (fun s => ∑ o : Option (PauliScalar P) × Option (PauliScalar P), stateQForm S.psiHat
          ((S.placedMeasurement first ((lines.T first.side s.1.2.1 s.1.2.2).postprocess fun fs =>
            (evalOpt s.1.2.1 (projX (directPointToPauli P (s.1.1.base + s.2 • s.1.1.direction))) fs.1,
              evalOpt s.1.2.2 (projZ (directPointToPauli P (s.1.1.base + s.2 • s.1.1.direction))) fs.2))).effect o *
            S.place second (R (projX (directPointToPauli P (s.1.1.base + s.2 • s.1.1.direction)))
              (projZ (directPointToPauli P (s.1.1.base + s.2 • s.1.1.direction))) o))) =
      avgOver comp (fun c => avgOver (Distribution.prod (restrictedLinePointDist P c.1 c.2.1)
        (restrictedLinePointDist P c.1 c.2.2)) (fun w => F ((w.1.1, w.2.1), sel w.1.2 w.2.2))) := by
    rw [avgOver_congr _ _ _ fun s => hreg _ _ _ _]
    cases W
    · have h1 : avgOver (Distribution.prod sublines.D (uniformDistribution (DirectScalarQ P.extendedDirectLd)))
          (fun s => F (s.1.2, projX (directPointToPauli P (s.1.1.base + s.2 • s.1.1.direction)))) =
          avgOver ((subLinePointDist P sublines.D).map subLineXProjection) F := by
        rw [Distribution.avgOver_map, subLinePointDist, Distribution.avgOver_map]; rfl
      dsimp only [sel]
      rw [h1, hmixX, avgOver_bind]
      exact avgOver_congr _ _ _ fun c => by
        rw [subLineXComponentDist, Distribution.avgOver_map, Distribution.prod_map_right, Distribution.avgOver_map]
    · have h1 : avgOver (Distribution.prod sublines.D (uniformDistribution (DirectScalarQ P.extendedDirectLd)))
          (fun s => F (s.1.2, projZ (directPointToPauli P (s.1.1.base + s.2 • s.1.1.direction)))) =
          avgOver ((subLinePointDist P sublines.D).map subLineZProjection) F := by
        rw [Distribution.avgOver_map, subLinePointDist, Distribution.avgOver_map]; rfl
      dsimp only [sel]
      rw [h1, hmixZ, avgOver_bind]
      exact avgOver_congr _ _ _ fun c => by
        rw [subLineZComponentDist, Distribution.avgOver_map, Distribution.prod_map_left, Distribution.avgOver_map]
  rw [havg_eq, ← avgOver_const_of_isProbability comp hcomp (1 : ℝ), ← avgOver_sub]
  refine (avgOver_mono comp _ _ fun c => ?_).trans_eq (avgOver_const_of_isProbability comp hcomp _)
  let ν := Distribution.prod (restrictedLinePointDist P c.1 c.2.1) (restrictedLinePointDist P c.1 c.2.2)
  have hrest_prob (k : LineKind) (i : Fin P.m) : (restrictedLinePointDist P k i).IsProbability := by
    cases k
    · exact restrictedALineDist_isProbability P.toLdParams i
    · exact restrictedDLineDist_isProbability P.toLdParams i
  have hν : ν.IsProbability := Distribution.prod_isProbability _ _ (hrest_prob c.1 c.2.1) (hrest_prob c.1 c.2.2)
  have hrest_snd (k : LineKind) (i : Fin P.m) :
      (restrictedLinePointDist P k i).map Prod.snd = uniformDistribution (Fin P.m → PauliScalar P) := by
    rw [restrictedLinePointDist_eq_map_prod, Distribution.map_map]
    exact Distribution.prod_map_fst _ _ (Distribution.prod_isProbability _ _
      (subLineSeedDist_isProbability P i) (uniformDistribution_isProbability _))
  have hpts : ν.map (fun s => (s.1.2, s.2.2)) = uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)) := by
    have hprod : Distribution.prod ((restrictedLinePointDist P c.1 c.2.1).map Prod.snd)
        ((restrictedLinePointDist P c.1 c.2.2).map Prod.snd) =
        uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)) := by
      rw [hrest_snd, hrest_snd, uniformDistribution_prod]
    rw [← hprod, Distribution.prod_map_left, Distribution.prod_map_right, Distribution.map_map]
  rw [avgOver_congr ν _ _ fun w => (hreg w.1.1 w.2.1 w.1.2 w.2.2).symm]
  let Wop (s : (LineDesc P.toLdParams × (Fin P.m → PauliScalar P)) × (LineDesc P.toLdParams × (Fin P.m → PauliScalar P)))
      (o : Option (PauliScalar P) × Option (PauliScalar P)) := match W with
    | .X => (S.pointMeasExpOption second.side .Z s.2.2).effect o.2 * (S.pointMeasExpOption second.side .X s.1.2).effect o.1
    | .Z => (S.pointMeasExpOption second.side .X s.1.2).effect o.1 * (S.pointMeasExpOption second.side .Z s.2.2).effect o.2
  refine one_sub_overlap_le_of_consistencyDefect ν
    (fun s => S.placedMeasurement first ((lines.T first.side s.1.1 s.2.1).postprocess fun fs =>
      (evalOpt s.1.1 s.1.2 fs.1, evalOpt s.2.1 s.2.2 fs.2)))
    (fun s => S.placedMeasurement second ((points.Q second.side s.1.2 s.2.2).postprocess fun ab => (some ab.1, some ab.2)))
    (fun s o => S.place second (R s.1.2 s.2.2 o)) (fun s o => S.place second (Wop s o))
    S.psiHat hν S.psiHat_norm
    (fun s => S.placedMeasurement_isProjective _ _ fun o => by
      rcases o with ⟨a | a, b | b⟩
      · rw [completedPair_effect_none _ _ (fun _ => by simp)]; exact IsStarProjection.zero _
      · rw [completedPair_effect_none _ _ (fun _ => by simp)]; exact IsStarProjection.zero _
      · rw [completedPair_effect_none _ _ (fun _ => by simp)]; exact IsStarProjection.zero _
      · rw [completedPair_effect_some _ (a, b)]; exact points.projective _ _ _ _)
    (fun s o => place_isProj S _ (by cases W <;> exact pointMeasExpOption_isProj S _ _ _ _))
    (fun _ _ => S.place_comm first second hop _ _)
    (fun _ _ => S.place_comm first second hop _ _)
    (fun _ _ => S.place_comm first second hop _ _)
    (fun s o => (S.place_mul second _ _).symm.trans (congrArg (S.place second) (by
      cases W <;> dsimp only [Wop, R] <;> rw [mul_assoc, (pointMeasExpOption_isProj S _ _ _ _).isIdempotentElem.eq])))
    (fun s o => stateQForm_nonneg _ (S.place_mul_place_nonneg first second hop
      (Quantum.Submeasurement.pos _ _) (Quantum.Submeasurement.pos _ _)))
    (4 * (P.m : ℝ) ^ 2 * δP) (4 * δQ) ?_ ?_
  · refine (avgOver_prod_restrictedLinePointDist_le _ (fun sample =>
        consistencyDefect_integrand_nonneg S first second hop _ _) c.1 c.1 c.2.1 c.2.2).trans
      (mul_le_mul_of_nonneg_left (lines.consistent first second hop) (by positivity))
  · have hgo (G : (Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P) →
        PauliScalar P × PauliScalar P → Op (S.ExpandedLocalSpace second.side))
        (Gc : (Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P) →
          Option (PauliScalar P) × Option (PauliScalar P) → Op (S.ExpandedLocalSpace second.side))
        (hadj : ∀ s o, (S.place second (Wop s o))ᴴ = S.place second (Gc (s.1.2, s.2.2) o))
        (hcomp : ∀ x z, (∑ o : Option (PauliScalar P) × Option (PauliScalar P),
          ‖applyOperatorToState (S.place second (((points.Q second.side x z).postprocess fun ab =>
            (some ab.1, some ab.2)).effect o) - S.place second (Gc (x, z) o)) S.psiHat‖ ^ 2) =
          ∑ ab : PauliScalar P × PauliScalar P,
            ‖applyOperatorToState (S.place second ((points.Q second.side x z).effect ab) -
              S.place second (G (x, z) ab)) S.psiHat‖ ^ 2)
        (hord : opFamilyDistSq (uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)))
          (fun xz ab => S.place second ((points.Q second.side xz.1 xz.2).effect ab))
          (fun xz ab => S.place second (G xz ab)) S.psiHat ≤ 4 * δQ) :
        opFamilyDistSq ν (fun s o => (S.placedMeasurement second ((points.Q second.side s.1.2 s.2.2).postprocess
            fun ab => (some ab.1, some ab.2))).effect o)
          (fun s o => (S.place second (Wop s o))ᴴ) S.psiHat ≤ 4 * δQ := by
      unfold opFamilyDistSq at hord ⊢
      have h1 : avgOver ν (fun s => ∑ o : Option (PauliScalar P) × Option (PauliScalar P),
          ‖applyOperatorToState ((S.placedMeasurement second ((points.Q second.side s.1.2 s.2.2).postprocess
            fun ab => (some ab.1, some ab.2))).effect o - (S.place second (Wop s o))ᴴ) S.psiHat‖ ^ 2) =
          avgOver (uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P))) (fun xz =>
            ∑ ab : PauliScalar P × PauliScalar P,
              ‖applyOperatorToState (S.place second ((points.Q second.side xz.1 xz.2).effect ab) -
                S.place second (G xz ab)) S.psiHat‖ ^ 2) := by
        rw [← hpts, Distribution.avgOver_map]
        exact avgOver_congr ν _ _ fun s => (Finset.sum_congr rfl fun o _ => by
          rw [ProjectiveSetting.placedMeasurement_effect, hadj s o]).trans (hcomp s.1.2 s.2.2)
      exact h1.le.trans hord
    cases W
    · exact hgo
        (fun xz ab => (S.pointMeasExp second.side .X xz.1).effect ab.1 * (S.pointMeasExp second.side .Z xz.2).effect ab.2)
        (fun xz o => (S.pointMeasExpOption second.side .X xz.1).effect o.1 * (S.pointMeasExpOption second.side .Z xz.2).effect o.2)
        (fun s o => (S.place_conjTranspose second _).symm.trans (congrArg (S.place second) (by
          dsimp only [Wop]; rw [Matrix.conjTranspose_mul,
            (pointMeasExpOption_isProj S _ _ _ _).isSelfAdjoint.isHermitian.eq,
            (pointMeasExpOption_isProj S _ _ _ _).isSelfAdjoint.isHermitian.eq])))
        (fun x z => completedPair_norm_sq_sum points second x z _ _
          (fun ab => by rw [S.pointMeasExpOption_effect_some, S.pointMeasExpOption_effect_some])
          (fun _ => by rw [S.pointMeasExpOption_effect_none, zero_mul])
          (fun _ => by rw [S.pointMeasExpOption_effect_none, mul_zero]))
        (ordered_dist_le_four points second _ fun q hqp => points.consistent_XZ q second hqp)
    · exact hgo
        (fun xz ab => (S.pointMeasExp second.side .Z xz.2).effect ab.2 * (S.pointMeasExp second.side .X xz.1).effect ab.1)
        (fun xz o => (S.pointMeasExpOption second.side .Z xz.2).effect o.2 * (S.pointMeasExpOption second.side .X xz.1).effect o.1)
        (fun s o => (S.place_conjTranspose second _).symm.trans (congrArg (S.place second) (by
          dsimp only [Wop]; rw [Matrix.conjTranspose_mul,
            (pointMeasExpOption_isProj S _ _ _ _).isSelfAdjoint.isHermitian.eq,
            (pointMeasExpOption_isProj S _ _ _ _).isSelfAdjoint.isHermitian.eq])))
        (fun x z => completedPair_norm_sq_sum points second x z _ _
          (fun ab => by rw [S.pointMeasExpOption_effect_some, S.pointMeasExpOption_effect_some])
          (fun _ => by rw [S.pointMeasExpOption_effect_none, mul_zero])
          (fun _ => by rw [S.pointMeasExpOption_effect_none, zero_mul]))
        (ordered_dist_le_four points second _ fun q hqp => points.consistent_ZX q second hqp)

/-! ## Final explicit extended-line consistency bound -/

theorem SubLineWitness.extended_consistencyDefect_le_explicit
    {params : AdmissibleParams} {error pointError lineError : ℝ}
    {setting : ProjectiveSetting params error} {points : CombinedPointsWitness setting pointError}
    (sublines : SubLineWitness params) (lines : CombinedLinesWitness setting points lineError)
    (first second : Placement) (hopposite : first.IsOpposite second) :
    consistencyDefect (directLinePointDist params.extendedDirectLd)
      (fun sample answer => setting.place first
        (((sublines.extendedMeasurement lines first.side sample.1).postprocess
          (fun polynomial => (directEvalOpt sample.1 sample.2 polynomial).map
            (extendedDirectScalarEquiv params))).effect answer))
      (fun sample answer => setting.place second
        (((points.Q second.side (projX (directPointToPauli params sample.2))
          (projZ (directPointToPauli params sample.2))).postprocess (fun values => some
            ((directPointToPauli params sample.2) (alphaVar params.m) * values.1 +
              (directPointToPauli params sample.2) (betaVar params.m) * values.2))).effect answer))
      setting.psiHat ≤
      6 * (pointError ^ (1 / 2 : ℝ) + Real.sqrt (params.m : ℝ) *
        (lineError ^ (1 / 4 : ℝ) + pointError ^ (1 / 4 : ℝ) + error ^ (1 / 4 : ℝ))) := by
  classical
  let law := Distribution.prod sublines.D (uniformDistribution (DirectScalarQ params.extendedDirectLd))
  have hlaw : law.IsProbability :=
    Distribution.prod_isProbability _ _ sublines.isProbability (uniformDistribution_isProbability _)
  let pt (s : SubLineTriple params × DirectScalarQ params.extendedDirectLd) :=
    directPointToPauli params (s.1.1.base + s.2 • s.1.1.direction)
  let lineM (s : SubLineTriple params × DirectScalarQ params.extendedDirectLd) :=
    setting.placedMeasurement first ((lines.T first.side s.1.2.1 s.1.2.2).postprocess fun fs =>
      (evalOpt s.1.2.1 (projX (pt s)) fs.1, evalOpt s.1.2.2 (projZ (pt s)) fs.2))
  let ovPaired := avgOver law fun s => ∑ o : Option (PauliScalar params) × Option (PauliScalar params),
    stateQForm setting.psiHat ((lineM s).effect o * setting.place second
      (((points.Q second.side (projX (pt s)) (projZ (pt s))).postprocess fun ab => (some ab.1, some ab.2)).effect o))
  let ovZX := avgOver law fun s => ∑ o : Option (PauliScalar params) × Option (PauliScalar params),
    stateQForm setting.psiHat ((lineM s).effect o * setting.place second
      ((setting.pointMeasExpOption second.side .Z (projZ (pt s))).effect o.2 *
        (setting.pointMeasExpOption second.side .X (projX (pt s))).effect o.1))
  let ovZ := avgOver law fun s => ∑ o : Option (PauliScalar params) × Option (PauliScalar params),
    stateQForm setting.psiHat ((lineM s).effect o * setting.place second
      ((setting.pointMeasExpOption second.side .Z (projZ (pt s))).effect o.2))
  -- Step 1: consistencyDefect ≤ 1 - ovPaired via conditional averaging and completed-effect monotonicity
  have hstep1 : consistencyDefect (directLinePointDist params.extendedDirectLd)
      (fun sample answer => setting.place first
        (((sublines.extendedMeasurement lines first.side sample.1).postprocess
          (fun polynomial => (directEvalOpt sample.1 sample.2 polynomial).map
            (extendedDirectScalarEquiv params))).effect answer))
      (fun sample answer => setting.place second
        (((points.Q second.side (projX (directPointToPauli params sample.2))
          (projZ (directPointToPauli params sample.2))).postprocess (fun values => some
            ((directPointToPauli params sample.2) (alphaVar params.m) * values.1 +
              (directPointToPauli params sample.2) (betaVar params.m) * values.2))).effect answer))
      setting.psiHat ≤ 1 - ovPaired := by
    erw [consistencyDefect_eq_one_sub_overlap (directLinePointDist params.extendedDirectLd)
      (fun sample => setting.placedMeasurement first
        ((sublines.extendedMeasurement lines first.side sample.1).postprocess
          (fun polynomial => (directEvalOpt sample.1 sample.2 polynomial).map
            (extendedDirectScalarEquiv params))))
      (fun sample => setting.placedMeasurement second
        ((points.Q second.side (projX (directPointToPauli params sample.2))
          (projZ (directPointToPauli params sample.2))).postprocess (fun values => some
            ((directPointToPauli params sample.2) (alphaVar params.m) * values.1 +
              (directPointToPauli params sample.2) (betaVar params.m) * values.2))))
      setting.psiHat (directLinePointDist_isProbability _) setting.psiHat_norm]
    refine sub_le_sub_left ?_ 1
    rw [avgOver_directLinePointDist_resample_parameter, ← sublines.extended_marginal]
    have hdisint (q : SubLineTriple params → ℝ) :
        avgOver (sublines.D.map Prod.fst) (fun line => avgOver (sublines.conditionalLaw line) (fun s => q s.val)) =
          avgOver sublines.D q := by
      simp only [avgOver, SubLineWitness.conditionalLaw]
      calc _ = ∑ l ∈ (sublines.D.map Prod.fst).support,
            ∑ s ∈ sublines.D.support.filter (fun s => s.1 = l), sublines.D.weight s * q s :=
          Finset.sum_congr rfl fun l _ => by
            rw [Finset.mul_sum]
            refine (Finset.sum_congr rfl fun s _ => ?_).trans (Finset.sum_coe_sort _ _)
            rw [← mul_assoc, mul_div_cancel₀ _ (sublines.fiber_mass_pos l).ne']
        _ = _ := Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image.mpr ⟨s, hs, rfl⟩) _
    have hovP : ovPaired = avgOver sublines.D fun sample =>
        avgOver (uniformDistribution (DirectScalarQ params.extendedDirectLd)) fun t =>
          let u := directPointToPauli params (sample.1.base + t • sample.1.direction)
          ∑ pair, stateQForm setting.psiHat
            (setting.place first ((lines.T first.side sample.2.1 sample.2.2).effect pair) *
              setting.place second (((points.Q second.side (projX u) (projZ u)).postprocess
                fun ab => (some ab.1, some ab.2)).effect (evalOpt sample.2.1 (projX u) pair.1, evalOpt sample.2.2 (projZ u) pair.2))) := by
      rw [show ovPaired = avgOver (Distribution.prod sublines.D _) _ from rfl, SandwichProduct.avgOver_distribution_prod]
      exact avgOver_congr _ _ _ fun sample => avgOver_congr _ _ _ fun t =>
        placed_overlap_postprocess setting first second _ _ _
    rw [hovP, ← hdisint]
    refine avgOver_mono _ _ _ fun line => ?_
    rw [avgOver_comm]
    refine avgOver_mono _ _ _ fun t => ?_
    let u0 := line.base + t • line.direction
    let uP := directPointToPauli params u0
    have hu0 : u0 ∈ line.pointSet := ⟨t, rfl⟩
    have hexp : (∑ answer, stateQForm setting.psiHat
        (setting.place first (((sublines.extendedMeasurement lines first.side line).postprocess
          (fun p => (directEvalOpt line u0 p).map (extendedDirectScalarEquiv params))).effect answer) *
          setting.place second (((points.Q second.side (projX uP) (projZ uP)).postprocess
            fun v => some (uP (alphaVar params.m) * v.1 + uP (betaVar params.m) * v.2)).effect answer))) =
        avgOver (sublines.conditionalLaw line) fun s => ∑ pair, stateQForm setting.psiHat
          (setting.place first ((lines.T first.side s.val.2.1 s.val.2.2).effect pair) *
            setting.place second (((points.Q second.side (projX uP) (projZ uP)).postprocess
              fun v => some (uP (alphaVar params.m) * v.1 + uP (betaVar params.m) * v.2)).effect
                ((directEvalOpt line u0 (sublines.combinedPolynomial s.val
                  (Finset.mem_filter.mp s.property).1 pair)).map (extendedDirectScalarEquiv params)))) := by
      rw [placed_overlap_postprocess]
      have hlin (fam : sublines.Fiber line → Op (setting.ExpandedLocalSpace first.side))
          (R0 : Op (setting.ExpandedLocalSpace second.side)) :
          stateQForm setting.psiHat (setting.place first (averageOperatorOverDistribution (sublines.conditionalLaw line) fam) * setting.place second R0) =
            avgOver (sublines.conditionalLaw line) fun x => stateQForm setting.psiHat (setting.place first (fam x) * setting.place second R0) := by
        unfold averageOperatorOverDistribution avgOver
        rw [setting.place_finsetSum, Finset.sum_mul, stateQForm_finset_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hps : setting.place first ((sublines.conditionalLaw line).weight x • fam x) = ((sublines.conditionalLaw line).weight x : ℂ) • setting.place first (fam x) := by
          ext r c; cases first <;> simp only [ProjectiveSetting.place, Matrix.smul_apply, Complex.real_smul] <;> ring
        rw [hps, smul_mul_assoc]
        simp only [stateQForm, WinImplications.applyOperatorToState_smul_op, inner_smul_right,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change (∑ p, stateQForm setting.psiHat (setting.place first (averageOperatorOverDistribution (sublines.conditionalLaw line) _) * _)) = _
      simp_rw [hlin]; rw [← avgOver_sum]
      exact avgOver_congr _ _ _ fun s => placed_overlap_postprocess setting first second _ _ _
    simp only [ProjectiveSetting.placedMeasurement_effect]
    rw [hexp]
    refine avgOver_mono _ _ _ fun s => Finset.sum_le_sum fun pair _ => ?_
    have hs := (Finset.mem_filter.mp s.property).1
    have hline : s.val.1 = line := (Finset.mem_filter.mp s.property).2
    have hptEq : directPointToPauli params (s.val.1.base + t • s.val.1.direction) = uP := by
      dsimp only [uP, u0]; rw [hline]
    rw [hptEq]
    have hle : ((points.Q second.side (projX uP) (projZ uP)).postprocess fun ab => (some ab.1, some ab.2)).effect
        (evalOpt s.val.2.1 (projX uP) pair.1, evalOpt s.val.2.2 (projZ uP) pair.2) ≤
        ((points.Q second.side (projX uP) (projZ uP)).postprocess
          fun v => some (uP (alphaVar params.m) * v.1 + uP (betaVar params.m) * v.2)).effect
          ((directEvalOpt line u0 (sublines.combinedPolynomial s.val hs pair)).map (extendedDirectScalarEquiv params)) := by
      cases hx : evalOpt s.val.2.1 (projX uP) pair.1 with
      | none => rw [completedPair_effect_none _ _ (fun _ => by simp)]; exact Quantum.Submeasurement.pos _ _
      | some vX =>
        cases hz : evalOpt s.val.2.2 (projZ uP) pair.2 with
        | none => rw [completedPair_effect_none _ _ (fun _ => by simp)]; exact Quantum.Submeasurement.pos _ _
        | some vZ =>
          have hev : DirectEvaluatesTo s.val.1 (sublines.combinedPolynomial s.val hs pair) u0
              ((extendedDirectScalarEquiv params).symm (uP (alphaVar params.m) * vX + uP (betaVar params.m) * vZ)) := by
            refine ⟨⟨t, by rw [hline]⟩, fun param hp => ?_⟩
            let d := sublines.affineData s.val hs
            have hc := Classical.choose_spec (sublines.exists_affineData s.val hs)
            have hf := combineLinePoly_spec (directPointToPauli params s.val.1.base)
              (directPointToPauli params s.val.1.direction) s.val.2.1.base s.val.2.1.direction
              s.val.2.2.base s.val.2.2.direction (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7)
              pair.1 pair.2 hc (extendedDirectScalarEquiv params param)
            have hpt : uP = directPointToPauli params s.val.1.base +
                extendedDirectScalarEquiv params param • directPointToPauli params s.val.1.direction := by
              rw [show uP = directPointToPauli params u0 from rfl, hp, directPointToPauli_add, directPointToPauli_smul]
            have hX := ((evalOpt_eq_some_iff _ _ _ _).mp hx).2 _ (hpt ▸ hf.1)
            have hZ := ((evalOpt_eq_some_iff _ _ _ _).mp hz).2 _ (hpt ▸ hf.2.1)
            apply (extendedDirectScalarEquiv params).injective
            rw [show extendedDirectScalarEquiv params (evalCoefficient _ _) =
                evalCoefficient (fun i => extendedDirectScalarEquiv params (sublines.combinedPolynomial s.val hs pair i))
                  (extendedDirectScalarEquiv params param) by simp [evalCoefficient],
              RingEquiv.apply_symm_apply]
            simp only [SubLineWitness.combinedPolynomial, RingEquiv.apply_symm_apply]
            rw [hf.2.2]; erw [hX, hZ]; rw [hpt]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]; rfl
          have hopt : directEvalOpt s.val.1 u0 (sublines.combinedPolynomial s.val hs pair) =
              some ((extendedDirectScalarEquiv params).symm (uP (alphaVar params.m) * vX + uP (betaVar params.m) * vZ)) := by
            have hex : ∃ a, DirectEvaluatesTo s.val.1 (sublines.combinedPolynomial s.val hs pair) u0 a := ⟨_, hev⟩
            rw [directEvalOpt, dif_pos hex]
            obtain ⟨t1, ht1⟩ := hev.1
            exact congrArg some (((Classical.choose_spec hex).2 t1 ht1).symm.trans (hev.2 t1 ht1))
          rw [hline] at hopt
          rw [hopt, Option.map_some, RingEquiv.apply_symm_apply,
            completedPair_effect_some _ (vX, vZ), Quantum.Measurement.postprocess_effect]
          exact Finset.single_le_sum (fun ab _ => (points.Q _ _ _).pos ab) (Finset.mem_filter.mpr ⟨Finset.mem_univ (vX, vZ), rfl⟩)
    have hpos := setting.place_mul_place_nonneg first second hopposite
      ((lines.T first.side s.val.2.1 s.val.2.2).pos pair) (sub_nonneg.mpr hle)
    rw [setting.place_sub, mul_sub] at hpos
    exact quadratic_form_mono (sub_nonneg.mp hpos) setting.psiHat
  -- Step 2: |ovPaired - ovZX| ≤ 2 * pointError^(1/2)
  have hstep2 : |ovPaired - ovZX| ≤ 2 * pointError ^ (1 / 2 : ℝ) := by
    have hdist : opFamilyDistSq law
        (fun s o => setting.place second (((points.Q second.side (projX (pt s)) (projZ (pt s))).postprocess
          fun ab => (some ab.1, some ab.2)).effect o))
        (fun s o => setting.place second ((setting.pointMeasExpOption second.side .Z (projZ (pt s))).effect o.2 *
          (setting.pointMeasExpOption second.side .X (projX (pt s))).effect o.1)) setting.psiHat ≤ 4 * pointError := by
      unfold opFamilyDistSq
      rw [avgOver_congr law _ _ fun s => completedPair_norm_sq_sum points second (projX (pt s)) (projZ (pt s)) _ _
        (fun ab => by rw [setting.pointMeasExpOption_effect_some, setting.pointMeasExpOption_effect_some])
        (fun _ => by rw [setting.pointMeasExpOption_effect_none, mul_zero])
        (fun _ => by rw [setting.pointMeasExpOption_effect_none, zero_mul])]
      rw [show law = Distribution.prod sublines.D _ from rfl, SandwichProduct.avgOver_distribution_prod]
      dsimp only [pt]
      have hmarg : ∀ f : (Fin params.m → PauliScalar params) × (Fin params.m → PauliScalar params) → ℝ,
          avgOver sublines.D (fun sample => avgOver (uniformDistribution (DirectScalarQ params.extendedDirectLd))
            (fun t => f (projX (directPointToPauli params (sample.1.base + t • sample.1.direction)),
              projZ (directPointToPauli params (sample.1.base + t • sample.1.direction))))) =
          avgOver (uniformDistribution ((Fin params.m → PauliScalar params) × (Fin params.m → PauliScalar params))) f := by
        intro f
        have hm1 : avgOver sublines.D (fun sample => avgOver (uniformDistribution (DirectScalarQ params.extendedDirectLd))
            (fun t => f (projX (directPointToPauli params (sample.1.base + t • sample.1.direction)),
              projZ (directPointToPauli params (sample.1.base + t • sample.1.direction))))) =
            avgOver (sublines.D.map Prod.fst) (fun line => avgOver (uniformDistribution (DirectScalarQ params.extendedDirectLd))
              (fun t => f (projX (directPointToPauli params (line.base + t • line.direction)),
                projZ (directPointToPauli params (line.base + t • line.direction))))) :=
          (Distribution.avgOver_map sublines.D Prod.fst (fun line =>
            avgOver (uniformDistribution (DirectScalarQ params.extendedDirectLd))
              (fun t => f (projX (directPointToPauli params (line.base + t • line.direction)),
                projZ (directPointToPauli params (line.base + t • line.direction)))))).symm
        rw [hm1, sublines.extended_marginal,
          ← avgOver_directLinePointDist_resample_parameter params.extendedDirectLd
            (fun p => f (projX (directPointToPauli params p.2), projZ (directPointToPauli params p.2))),
          directLinePointDist, avgOver_mix]
        have hside_unif (g : (Fin params.extendedDirectLd.m → DirectScalarQ params.extendedDirectLd) → ℝ) :
            avgOver (uniformDistribution (DirectLdSpace params.extendedDirectLd)) (fun s => g s.point) =
              avgOver (uniformDistribution (Fin params.extendedDirectLd.m → DirectScalarQ params.extendedDirectLd)) g := by
          rw [← uniformDistribution_map_equiv (directLdSpaceIndexEquiv params.extendedDirectLd).symm,
            Distribution.avgOver_map, uniformDistribution_prod, SandwichProduct.avgOver_distribution_prod,
            uniformDistribution_prod]
          simp_rw [SandwichProduct.avgOver_distribution_prod]
          simp only [directLdSpaceIndexEquiv, Equiv.coe_fn_symm_mk, avgOver_uniform_const]
        rw [directALinePointDist, Distribution.avgOver_map, directDLinePointDist, Distribution.avgOver_map]
        dsimp only
        rw [hside_unif (fun u => f (projX (directPointToPauli params u), projZ (directPointToPauli params u))),
          show (1 / 2 : ℝ) * _ + (1 - 1 / 2) * _ = _ by ring,
          uniformDistribution_prod, ← uniformDistribution_map_projX_projZ_pauli, Distribution.avgOver_map]
      rw [hmarg (fun xz => ∑ ab : PauliScalar params × PauliScalar params,
        ‖applyOperatorToState (setting.place second ((points.Q second.side xz.1 xz.2).effect ab) -
          setting.place second ((setting.pointMeasExp second.side .Z xz.2).effect ab.2 *
            (setting.pointMeasExp second.side .X xz.1).effect ab.1)) setting.psiHat‖ ^ 2)]
      exact ordered_dist_le_four points second _ fun q hqp => points.consistent_ZX q second hqp
    have hgap := abs_overlap_gap_le_sqrt law lineM _ _ setting.psiHat hlaw setting.psiHat_norm (4 * pointError) hdist
    refine hgap.trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num [Real.sqrt_eq_rpow]
  -- Step 3 & 4: |ovZX - ovZ| and 1 - ovZ bounded via unified subline_pauli_deficit_le
  have hδP : 0 ≤ lineError := (avgOver_nonneg _ _ fun s =>
    consistencyDefect_integrand_nonneg setting first second hopposite _ _).trans
      (lines.consistent first second hopposite)
  have hδQ : 0 ≤ pointError := (opFamilyDistSq_nonneg _ _ _ _).trans (points.self_consistent first second hopposite)
  have hm : (1 : ℝ) ≤ (params.m : ℝ) := by exact_mod_cast params.one_le_m
  have hstep3 : |ovZX - ovZ| ≤ 2 * Real.sqrt (params.m : ℝ) * (lineError ^ (1 / 4 : ℝ) + pointError ^ (1 / 4 : ℝ)) := by
    have hcs := abs_overlap_gap_le_sqrt_one_sub law lineM
      (fun s o => setting.place second ((setting.pointMeasExpOption second.side .X (projX (pt s))).effect o.1))
      (fun s o => setting.place second ((setting.pointMeasExpOption second.side .Z (projZ (pt s))).effect o.2))
      setting.psiHat hlaw setting.psiHat_norm
      (fun _ _ => place_isProj setting _ (pointMeasExpOption_isProj setting _ _ _ _))
      (fun _ _ => place_isProj setting _ (pointMeasExpOption_isProj setting _ _ _ _))
      (fun _ _ => setting.place_comm first second hopposite _ _)
      (fun _ _ => setting.place_comm first second hopposite _ _)
    rw [avgOver_congr law _ _ fun s => Finset.sum_congr rfl fun o _ => by rw [← setting.place_mul]] at hcs
    exact hcs.trans ((Real.sqrt_le_sqrt (subline_pauli_deficit_le sublines lines first second hopposite .X)).trans
      (sqrt_deficit_bound_le _ _ _ hm hδP hδQ))
  have hstep4 : 1 - ovZ ≤ 2 * Real.sqrt (params.m : ℝ) * (lineError ^ (1 / 4 : ℝ) + pointError ^ (1 / 4 : ℝ)) := by
    have hovZ0 : 0 ≤ ovZ := avgOver_nonneg law _ fun s => Finset.sum_nonneg fun o _ =>
      stateQForm_nonneg _ (setting.place_mul_place_nonneg first second hopposite
        (Quantum.Submeasurement.pos _ _) (Quantum.Submeasurement.pos _ _))
    have hovZ1 : ovZ ≤ 1 := avgOver_sum_stateQForm_mul_le_one law lineM
      (fun s o => setting.place second ((setting.pointMeasExpOption second.side .Z (projZ (pt s))).effect o.2))
      setting.psiHat hlaw setting.psiHat_norm
      (fun _ _ => place_isProj setting _ (pointMeasExpOption_isProj setting _ _ _ _))
      (fun _ _ => setting.place_comm first second hopposite _ _)
    have h0 : 0 ≤ 1 - ovZ := by linarith
    calc 1 - ovZ = Real.sqrt ((1 - ovZ) ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt (1 - ovZ) := Real.sqrt_le_sqrt (by nlinarith)
      _ ≤ _ := (Real.sqrt_le_sqrt (subline_pauli_deficit_le sublines lines first second hopposite .Z)).trans
          (sqrt_deficit_bound_le _ _ _ hm hδP hδQ)
  have h2' := (abs_le.mp hstep2).1; have h3' := (abs_le.mp hstep3).1
  have hhalf : 0 ≤ pointError ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_nonneg _
  have hsum : 0 ≤ lineError ^ (1 / 4 : ℝ) + pointError ^ (1 / 4 : ℝ) :=
    add_nonneg (rpow_quarter_nonneg _) (rpow_quarter_nonneg _)
  have hq : 0 ≤ error ^ (1 / 4 : ℝ) := rpow_quarter_nonneg error
  have hsm := Real.sqrt_nonneg (params.m : ℝ)
  have hcomb : 1 - ovPaired ≤ 6 * (pointError ^ (1 / 2 : ℝ) + Real.sqrt (params.m : ℝ) *
      (lineError ^ (1 / 4 : ℝ) + pointError ^ (1 / 4 : ℝ) + error ^ (1 / 4 : ℝ))) := by
    nlinarith [mul_nonneg hsm hsum, mul_nonneg hsm hq]
  exact hstep1.trans hcomb

end

end MIPStarRE.QPBT
