module

public import HypoellipticAleksandrov.KineticAleksandrov.Lieberman.EllipsoidGeometry
public import HypoellipticAleksandrov.Parabolic.Dirichlet.RotheDirichlet
public import HypoellipticAleksandrov.KineticAleksandrov.EllipsoidDirichlet
public import HypoellipticAleksandrov.Parabolic.ScalarDirichletGeometry
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Lieberman
open PDE Real Filter Set HypoellipticAleksandrov Parabolic Matrix
open scoped Topology Matrix MatrixOrder BigOperators

private theorem trace_mul_nonneg {d : ℕ} {A Q : Mat d}
    (hA : A.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (A * Q).trace := by
  let S := CFC.sqrt Q
  have hS := (CFC.sqrt_nonneg Q).posSemidef
  calc 0 ≤ (S * A * Sᴴ).trace := (hA.mul_mul_conjTranspose_same S).trace_nonneg
    _ = (S * A * S).trace := by rw [hS.isHermitian.eq]
    _ = (A * S * S).trace := (trace_mul_cycle A S S).symm
    _ = (A * (S * S)).trace := by rw [mul_assoc]
    _ = (A * Q).trace := by rw [CFC.sqrt_mul_sqrt_self Q hQ.nonneg]

private theorem contraction_lower {d : ℕ} {A Q : Mat d} (hQ : Q.PosDef)
    {lam : ℝ} (hA : lam • (1 : Mat d) ≤ A) :
    lam * Q.trace ≤ matrixContraction A Q := by
  have hh := trace_mul_nonneg (le_iff.mp hA) hQ.posSemidef
  rw [sub_mul, smul_mul, one_mul, trace_sub, trace_smul] at hh
  rw [matrixContraction_eq_trace_mul_of_isSymm _ _ hQ.isHermitian.isSymm]
  exact sub_nonneg.mp hh

private theorem drift_absorption {lam t B k s X Y D : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hk : 0 < k)
    (hrel : k * lam ^ 2 * t = lam ^ 2 * t + B ^ 2)
    (hX : lam * t ≤ X) (hY : lam * s ^ 2 ≤ Y) (hD : -B * s ≤ D) :
    k * lam * t ≤ 2 * k * X + 4 * k ^ 2 * Y + 2 * k * D := by
  have hyoung : 2 * k * B * s ≤ 2 * k ^ 2 * lam * s ^ 2 + B ^ 2 / (2 * lam) := by
    have hsq := sq_nonneg (2 * k * lam * s - B)
    suffices hh : 2 * k * B * s - 2 * k ^ 2 * lam * s ^ 2 ≤ B ^ 2 / (2 * lam) by linarith only [hh]
    exact (le_div_iff₀ (by positivity : 0 < 2 * lam)).mpr (by nlinarith only [hsq])
  have hmargin : B ^ 2 / (2 * lam) ≤ k * lam * t :=
    (div_le_iff₀ (by positivity : 0 < 2 * lam)).mpr (by nlinarith)
  have hx := mul_le_mul_of_nonneg_left hX (show 0 ≤ 2 * k by positivity)
  have hy := mul_le_mul_of_nonneg_left hY (show 0 ≤ 4 * k ^ 2 by positivity)
  have hd := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2 * k by positivity)
  have hsquare : 0 ≤ 2 * k ^ 2 * lam * s ^ 2 := by positivity
  linarith

/-- Every smooth signed source has a continuous zero-boundary classical correction on an ellipsoid. -/
theorem exists_signed_source_ellipsoid_correction :
    ∀ {d : ℕ}, 0 < d → ∀ {Q : Mat d}, Q.PosDef →
      ∀ (a T lam Lam : ℝ), a < T → 0 < lam → lam ≤ Lam →
      ∀ (A : CoefficientField d) (b : ℝ → Vec d → Vec d),
      (∀ t y, (A t y).IsSymm) → IsSmoothCoefficient A →
      HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
      ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2) →
      ∀ (F : TimeVelocity d → ℝ), ContDiff ℝ (⊤ : ℕ∞) F →
      ∃ W : TimeVelocity d → ℝ,
        IsClassicalBackwardDirichletSolution a T (openEllipsoid Q) A b
          (fun _ _ => 0) (fun t y => F (t, y)) (fun _ => 0) (fun _ => 0) W := by
  intro d hd Q hQ a T lam Lam haT hlam _hLam A b _hsym hA hlo _hhi hb F hF
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let Ω := openEllipsoid Q
  have hΩ := isOpen_openEllipsoid Q
  obtain ⟨hΩb, _hcl, hfront, _hcone⟩ := openEllipsoid_geometry hQ
  have hK : IsCompact (scalarParabolicClosedCylinder (a - 1) T Ω) :=
    isCompact_Icc.prod hΩb.isCompact_closure
  obtain ⟨CF, hCF⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  let M := max CF 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hFM : ∀ z ∈ scalarParabolicClosedCylinder (a - 1) T Ω, |F z| ≤ M := fun z hz => by
    rw [← norm_eq_abs]; exact (hCF z hz).trans (le_max_left _ _)
  have hb_norm_cont : Continuous (fun z : TimeVelocity d => vecEuclideanNorm (b z.1 z.2)) := by
    have heq : (fun z : TimeVelocity d => vecEuclideanNorm (b z.1 z.2)) =
        fun z => √(∑ i : Fin d, b z.1 z.2 i ^ 2) := funext fun z => by
      simp [vecEuclideanNorm, vecNormSq, vecDot, pow_two]
    rw [heq]
    exact (continuous_finsetSum Finset.univ fun i _ => ((continuous_apply i).comp hb.continuous).pow 2).sqrt
  obtain ⟨CB, hCB⟩ := hK.exists_bound_of_continuousOn hb_norm_cont.continuousOn
  let B := max CB 0
  have hbB : ∀ z ∈ scalarParabolicClosedCylinder (a - 1) T Ω, vecEuclideanNorm (b z.1 z.2) ≤ B := fun z hz => by
    have h1 := hCB z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  have ht := hQ.trace_pos
  let k : ℝ := 1 + B ^ 2 / (lam ^ 2 * Q.trace)
  let C := M / (k * lam * Q.trace)
  let q : Vec d → ℝ := fun y => C * (exp k - exp (k * vecDot y (Q *ᵥ y)))
  have hk : 0 < k := by dsimp [k]; positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hrel : k * lam ^ 2 * Q.trace = lam ^ 2 * Q.trace + B ^ 2 := by dsimp [k]; field_simp
  have hCM : C * (k * lam * Q.trace) = M := div_mul_cancel₀ M (by positivity)
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_const.mul (contDiff_const.sub (contDiff_scaled_quadratic Q k).exp)
  have hq_pos : ∀ y ∈ Ω, 0 < q y := fun y hy => by
    have hyq : vecDot y (Q *ᵥ y) < 1 := hy
    exact mul_pos hC_pos (sub_pos.mpr (exp_lt_exp.mpr (by nlinarith only [hyq, hk])))
  have hq_bdry : ∀ y ∈ frontier Ω, q y = 0 := fun y hy => by
    have hyq : vecDot y (Q *ᵥ y) = 1 := by rwa [hfront] at hy
    simp only [q, hyq, mul_one, sub_self, mul_zero]
  have hq_op : ∀ t ∈ Icc (a - 1) T, ∀ y ∈ Ω,
      scalarParabolicZeroOrderOperator A b (fun _ _ => 0) (fun p => q p.2) (t, y) ≤ -M := fun t ht' y hy => by
    have hz : (t, y) ∈ scalarParabolicClosedCylinder (a - 1) T Ω := ⟨ht', subset_closure hy⟩
    let p := Q *ᵥ y
    let s := vecEuclideanNorm p
    have hs := vecEuclideanNorm_nonneg p
    have hx := contraction_lower hQ (hlo t y)
    have hy' := vecDot_mulVec_lower_of_loewner (hlo t y) p
    rw [← vecEuclideanNorm_sq] at hy'
    have hd' : -B * s ≤ vecDot (b t y) p := by
      have hh := abs_vecDot_le_vecEuclideanNorm_mul (b t y) p
      have hb' := mul_le_mul_of_nonneg_right (hbB (t, y) hz) hs
      linarith only [hh, hb', neg_abs_le (vecDot (b t y) p)]
    have hbr := drift_absorption hlam ht hk hrel hx hy' hd'
    have hq0 : 0 ≤ vecDot y (Q *ᵥ y) := by
      simpa only [vecDot, dotProduct, star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg y
    have hexp := one_le_exp (mul_nonneg hk.le hq0)
    have hepos := exp_pos (k * vecDot y (Q *ᵥ y))
    have hprod := mul_le_mul_of_nonneg_left hbr (mul_nonneg hC_pos.le hepos.le)
    have hex := mul_le_mul_of_nonneg_left hexp (mul_nonneg hC_pos.le (by positivity : 0 ≤ k * lam * Q.trace))
    rw [show C * (k * lam * Q.trace) * 1 = M by rw [mul_one, hCM]] at hex
    change scalarParabolicZeroOrderOperator A b (fun _ _ => 0)
      (fun p => C * (exp k - exp (k * vecDot p.2 (Q *ᵥ p.2)))) (t, y) ≤ -M
    rw [scalarOperator_exp_quadratic Q hQ.isHermitian.isSymm]
    nlinarith only [hprod, hex]
  exact Parabolic.Dirichlet.exists_classical_backward_dirichlet_zero_source hd hΩ hΩb a T lam haT hlam A b
    hA hb hlo F hF q hq_cd hq_pos hq_bdry M hM_pos.le hFM hq_op

end HypoellipticAleksandrov.KineticAleksandrov.Lieberman
