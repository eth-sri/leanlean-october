module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ShortTimeExitComparison
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ShortTimeExitGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ExitDecompositionHelpers
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SpatialDerivativesDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.QuadraticCalculusVelocity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.UniquenessMeasure
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TruncationBarriers

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open Parabolic

section
open HypoellipticAleksandrov Set
open scoped MatrixOrder
section
variable {d : ℕ} (i : Fin d)

/-- A scalar exponential plane in one velocity coordinate and time. -/
def ballExitPlane (a b c : ℝ) (p : TimeVelocity d) : ℝ :=
  Real.exp (a * p.1 + b * p.2 i + c)

/-- Coordinate exponential planes are smooth at every order. -/
theorem ballExitPlane_contDiff (a b c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ballExitPlane i a b c) := by
  exact ((contDiff_const.mul contDiff_fst).add
    (contDiff_const.mul ((contDiff_apply ℝ ℝ i).comp contDiff_snd)) |>.add
      contDiff_const).exp

/-- The affine exponential has an explicit coordinate gradient. -/
theorem ballExitPlane_gradient (a b c t : ℝ) (v : Vec d) :
    classicalGradient (fun w => ballExitPlane i a b c (t, w)) v =
      (b * ballExitPlane i a b c (t, v)) • basisVec i := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) i v).const_mul b).const_add (a * t)
    |>.add_const c).exp
  ext j
  unfold classicalGradient ballExitPlane
  rw [h.fderiv]
  by_cases hj : j = i
  · subst j
    simp [basisVec_apply, smul_eq_mul]
    ring
  · simp [hj, Ne.symm hj, basisVec_apply, smul_eq_mul]

/-- Its Hessian has a single nonzero diagonal entry. -/
theorem ballExitPlane_hessian (a b c : ℝ)
    (p : TimeVelocity d) (j k : Fin d) :
    scalarSpatialHessian (ballExitPlane i a b c) p j k =
      if j = i ∧ k = i then b ^ 2 * ballExitPlane i a b c p else 0 := by
  have hg :=
    funext (ballExitPlane_gradient i a b c p.1)
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) i p.2).const_mul b).const_add (a * p.1)
    |>.add_const c).exp.const_mul b).smul_const (basisVec i)
  unfold scalarSpatialHessian
  rw [hg]
  unfold ballExitPlane
  rw [h.fderiv]
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp
      ring
    · simp [hk, basisVec_apply, smul_eq_mul]
  · simp [hj, Ne.symm hj, basisVec_apply, smul_eq_mul]

/-- The time derivative differentiates the affine time coefficient only. -/
theorem ballExitPlane_time (a b c : ℝ) (p : TimeVelocity d) :
    scalarTimeDerivative (ballExitPlane i a b c) p = a * ballExitPlane i a b c p := by
  have h := ((((hasDerivAt_id p.1).const_mul a).add_const (b * p.2 i)).add_const c).exp
  simpa only [scalarTimeDerivative, ballExitPlane, id_eq, mul_one, mul_comm] using h.deriv

end

section
variable {d : ℕ}

/-- The backward operator of a plane has no derivatives of the coefficient. -/
theorem ballExitPlane_operator (B : CoefficientField d) (i : Fin d)
    (a b c : ℝ) (p : TimeVelocity d) :
    scalarParabolicOperator B 0 (ballExitPlane i a b c) p =
      (a + B p.1 p.2 i i * b ^ 2) * ballExitPlane i a b c p := by
  rw [scalarParabolicOperator_apply, ballExitPlane_time]
  unfold matrixContraction
  simp only [ballExitPlane_hessian, Pi.zero_apply, vecDot, zero_mul,
    Finset.sum_const_zero, add_zero]
  simp only [mul_ite, mul_zero, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  ring

/-- Upper ellipticity controls every diagonal coefficient. -/
theorem ballExit_coefficient_diagonal_upper {lam Lam : ℝ}
    (B : CoefficientField d) (hB : SectionTwo.IsSectionTwoCoefficient lam Lam B)
    (t : ℝ) (v : Vec d) (i : Fin d) : B t v i i ≤ Lam := by
  have h := (hB.2.2.2.2.2 t v).diag_nonneg (i := i)
  simpa using h

/-- An upper-ellipticity exponential plane is a backward supersolution. -/
theorem ballExitPlane_operator_nonpos {lam Lam : ℝ}
    (B : CoefficientField d) (hB : SectionTwo.IsSectionTwoCoefficient lam Lam B)
    (i : Fin d) (b c : ℝ) (p : TimeVelocity d) :
    scalarParabolicOperator B 0 (ballExitPlane i (-Lam * b ^ 2) b c) p ≤ 0 := by
  rw [ballExitPlane_operator]
  have hb := mul_le_mul_of_nonneg_right
    (ballExit_coefficient_diagonal_upper B hB p.1 p.2 i) (sq_nonneg b)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hb]) (Real.exp_pos _).le
end

end

section
open HypoellipticAleksandrov Set
section
variable {d : ℕ}

/-- The zero-drift scalar operator is additive on smooth functions. -/
theorem ballExit_operator_add (B : CoefficientField d)
    (f g : TimeVelocity d → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (p : TimeVelocity d) :
    scalarParabolicOperator B 0 (fun q => f q + g q) p =
      scalarParabolicOperator B 0 f p + scalarParabolicOperator B 0 g p := by
  have hft : DifferentiableAt ℝ (fun t => f (t, p.2)) p.1 :=
    (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) p.1
  have hgt : DifferentiableAt ℝ (fun t => g (t, p.2)) p.1 :=
    (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) p.1
  have hfy : ContDiffAt ℝ 2 (fun w => f (p.1, w)) p.2 :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hgy : ContDiffAt ℝ 2 (fun w => g (p.1, w)) p.2 :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hh : scalarSpatialHessian (fun q => f q + g q) p =
      scalarSpatialHessian f p + scalarSpatialHessian g p := sliceHessian_add hfy hgy
  unfold scalarParabolicOperator scalarTimeDerivative
  rw [deriv_fun_add hft hgt, hh]
  simp only [matrixContraction, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
    Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, add_zero]
  ring

/-- Constant scalar functions have zero operator. -/
theorem ballExit_operator_const (B : CoefficientField d) (c : ℝ)
    (p : TimeVelocity d) : scalarParabolicOperator B 0 (fun _ => c) p = 0 := by
  unfold scalarParabolicOperator scalarTimeDerivative
  have hh : scalarSpatialHessian (fun _ : TimeVelocity d => c) p = 0 :=
    sliceHessian_const c p.2
  rw [deriv_const, hh]
  simp only [matrixContraction, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    Pi.zero_apply, vecDot, zero_mul, add_zero]

/-- Scalar multiplication commutes with the zero-drift scalar operator. -/
theorem ballExit_operator_mul (B : CoefficientField d) (c : ℝ)
    (f : TimeVelocity d → ℝ) (hf : ContDiff ℝ 2 f) (p : TimeVelocity d) :
    scalarParabolicOperator B 0 (fun q => c * f q) p =
      c * scalarParabolicOperator B 0 f p := by
  have hft : DifferentiableAt ℝ (fun t => f (t, p.2)) p.1 :=
    (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) p.1
  have hfy : ContDiffAt ℝ 2 (fun w => f (p.1, w)) p.2 :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  unfold scalarParabolicOperator scalarTimeDerivative
  have hh : scalarSpatialHessian (fun q => c * f q) p =
      c • scalarSpatialHessian f p := sliceHessian_const_mul c hfy
  rw [deriv_const_mul c hft, hh]
  simp only [matrixContraction, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [show ∀ a b : ℝ, a * (c * b) = c * (a * b) from fun a b => by ring]
  simp_rw [← Finset.mul_sum]
  ring

/-- The zero-drift scalar operator commutes with finite smooth sums. -/
theorem ballExit_operator_sum {ι : Type*} (B : CoefficientField d)
    (s : Finset ι) (f : ι → TimeVelocity d → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (p : TimeVelocity d) :
    scalarParabolicOperator B 0 (fun q => ∑ i ∈ s, f i q) p =
      ∑ i ∈ s, scalarParabolicOperator B 0 (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ballExit_operator_const B 0 p
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [ballExit_operator_add B (f i) (fun q => ∑ j ∈ s, f j q)
      (hf i (Finset.mem_insert_self _ _))
      (ContDiff.sum (fun j hj => hf j (Finset.mem_insert_of_mem hj)))]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- The source's two-sign coordinate barrier, without a coefficient derivative. -/
def ballExitBarrier (Lam α δ T : ℝ) (v : Vec d)
    (p : TimeVelocity d) : ℝ :=
  ∑ i : Fin d, (ballExitPlane i (-Lam * α ^ 2) α
    (Lam * α ^ 2 * T - α * v i - α * δ) p +
    ballExitPlane i (-Lam * α ^ 2) (-α)
      (Lam * α ^ 2 * T + α * v i - α * δ) p)

/-- Every summand of the barrier is positive. -/
theorem ballExitBarrier_nonneg (Lam α δ T : ℝ) (v : Vec d)
    (p : TimeVelocity d) : 0 ≤ ballExitBarrier Lam α δ T v p :=
  Finset.sum_nonneg (fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-- The barrier is smooth, including both time faces. -/
theorem ballExitBarrier_contDiff (Lam α δ T : ℝ) (v : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (ballExitBarrier Lam α δ T v) :=
  ContDiff.sum (fun i _ => (ballExitPlane_contDiff i _ _ _).add
    (ballExitPlane_contDiff i _ _ _))

/-- The barrier is a backward scalar supersolution under upper ellipticity. -/
theorem ballExitBarrier_operator_nonpos {lam Lam : ℝ}
    (B : CoefficientField d) (hB : SectionTwo.IsSectionTwoCoefficient lam Lam B)
    (α δ T : ℝ) (v : Vec d) (p : TimeVelocity d) :
    scalarParabolicOperator B 0 (ballExitBarrier Lam α δ T v) p ≤ 0 := by
  unfold ballExitBarrier
  rw [ballExit_operator_sum B _ _ (fun i _ =>
    ((ballExitPlane_contDiff i _ _ _).add (ballExitPlane_contDiff i _ _ _)).of_le
      (by simp))]
  apply Finset.sum_nonpos
  intro i _
  rw [ballExit_operator_add B _ _ ((ballExitPlane_contDiff i _ _ _).of_le (by simp))
    ((ballExitPlane_contDiff i _ _ _).of_le (by simp))]
  have hn : -Lam * α ^ 2 = -Lam * (-α) ^ 2 := by ring
  exact add_nonpos (ballExitPlane_operator_nonpos B hB i α _ p)
    (hn ▸ ballExitPlane_operator_nonpos B hB i (-α) _ p)

/-- At the starting velocity, every coordinate plane has the same exponential value. -/
theorem ballExitBarrier_at_center (Lam α δ T s : ℝ) (v : Vec d) :
    ballExitBarrier Lam α δ T v (s, v) =
      2 * (d : ℝ) * Real.exp (-α * δ + Lam * α ^ 2 * (T - s)) := by
  unfold ballExitBarrier ballExitPlane
  have hpos (i : Fin d) :
      -Lam * α ^ 2 * s + α * v i + (Lam * α ^ 2 * T - α * v i - α * δ) =
        -α * δ + Lam * α ^ 2 * (T - s) := by ring
  have hneg (i : Fin d) :
      -Lam * α ^ 2 * s + -α * v i + (Lam * α ^ 2 * T + α * v i - α * δ) =
        -α * δ + Lam * α ^ 2 * (T - s) := by ring
  simp only [hpos, hneg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A sufficiently distant signed coordinate makes a lateral summand at least one. -/
theorem ballExitBarrier_lateral (hd : 1 ≤ d) {R Lam σ : ℝ}
    (hR : 0 < R) (hLam : 0 < Lam) (α T : ℝ) (hα : 0 ≤ α)
    (v₀ v : Vec d) (hv : v ∈ euclideanBall v₀ (3 * R / 4))
    (p : TimeVelocity d) (hp : p ∈ scalarParabolicLateralFace σ T
      (euclideanBall v₀ R)) :
    1 ≤ ballExitBarrier Lam α (R / (4 * Real.sqrt d)) T v p := by
  obtain ⟨i, hi⟩ := ballExit_lateral_coordinate hd hR v₀ v p.2 hv hp.2
  let δ := R / (4 * Real.sqrt d)
  let F : Fin d → ℝ := fun j => ballExitPlane j (-Lam * α ^ 2) α
    (Lam * α ^ 2 * T - α * v j - α * δ) p +
      ballExitPlane j (-Lam * α ^ 2) (-α)
        (Lam * α ^ 2 * T + α * v j - α * δ) p
  have hterm : F i ≤ ballExitBarrier Lam α δ T v p := by
    change F i ≤ ∑ j, F j
    exact Finset.single_le_sum (f := F)
      (fun j _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Finset.mem_univ i)
  have ht :=
    mul_nonneg (mul_nonneg hLam.le (sq_nonneg α)) (sub_nonneg.mpr hp.1.2)
  have hpos : ballExitPlane i (-Lam * α ^ 2) α
      (Lam * α ^ 2 * T - α * v i - α * δ) p =
        Real.exp (α * (p.2 i - v i - δ) + Lam * α ^ 2 * (T - p.1)) := by
    unfold ballExitPlane
    congr 1
    ring
  have hneg : ballExitPlane i (-Lam * α ^ 2) (-α)
      (Lam * α ^ 2 * T + α * v i - α * δ) p =
        Real.exp (α * (-(p.2 i - v i) - δ) + Lam * α ^ 2 * (T - p.1)) := by
    unfold ballExitPlane
    congr 1
    ring
  have hone : 1 ≤ F i := by
    dsimp only [F]
    rw [hpos, hneg]
    by_cases hh : 0 ≤ p.2 i - v i
    · rw [abs_of_nonneg hh] at hi
      have he :=
        Real.one_le_exp_iff.mpr (add_nonneg
          (mul_nonneg hα (sub_nonneg.mpr hi)) ht)
      exact he.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [abs_of_neg (lt_of_not_ge hh)] at hi
      have he :=
        Real.one_le_exp_iff.mpr (add_nonneg
          (mul_nonneg hα (sub_nonneg.mpr hi)) ht)
      exact he.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  exact hone.trans hterm

/-- Optimizing the exponential parameter gives the exact source Gaussian exponent. -/
theorem ballExitBarrier_optimized (hd : 1 ≤ d) {Lam R σ τ : ℝ}
    (hLam : 0 < Lam) (hR : 0 < R) (hστ : σ < τ) (v : Vec d) :
    let δ := R / (4 * Real.sqrt d)
    let α := δ / (2 * Lam * (τ - σ))
    ballExitBarrier Lam α δ τ v (σ, v) =
      2 * (d : ℝ) * Real.exp (-R ^ 2 / (64 * (d : ℝ) * Lam * (τ - σ))) := by
  dsimp only
  rw [ballExitBarrier_at_center]
  congr 2
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hs := ne_of_gt (Real.sqrt_pos.mpr hdR)
  have hs2 := Real.sq_sqrt hdR.le
  have ht := ne_of_gt (sub_pos.mpr hστ)
  field_simp [hs, ht, hLam.ne']
  nlinarith only [hs2]
end

end

section
open HypoellipticAleksandrov Set MeasureTheory SectionTwo Decay
/-- A smooth positive supersolution dominating one on the lateral face bounds
lost marginal mass. Every supersolution premise is discharged by the exponential barrier. -/
theorem ballExit_marginal_loss_le {d : ℕ} {lam Lam R σ τ : ℝ}
    (v₀ : Vec d) (hR : 0 < R) (hστ : σ < τ)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (K : MovingFiberKernel (euclideanBall v₀ R) stationary)
    (hpar : HasParabolicMarginalBundle (euclideanBall v₀ R) stationary
      (isOpen_euclideanBall v₀ R).measurableSet (zIndependentCoefficient B) K)
    (Ψ : TimeVelocity d → ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΨpos : ∀ p ∈ scalarParabolicClosedCylinder σ τ (euclideanBall v₀ R), 0 ≤ Ψ p)
    (hΨop : ∀ p ∈ scalarParabolicOpenCylinder σ τ (euclideanBall v₀ R),
      scalarParabolicOperator B 0 Ψ p ≤ 0)
    (hΨlat : ∀ p ∈ scalarParabolicLateralFace σ τ (euclideanBall v₀ R), 1 ≤ Ψ p)
    (v : Vec d) (hv : v ∈ euclideanBall v₀ R) :
    1 - (parabolicMarginalKernel K (isOpen_euclideanBall v₀ R).measurableSet
      σ τ hστ.le ⟨v, by simpa only [movingDomain_stationary] using hv⟩).real univ ≤
        Ψ (σ, v) := by
  let D := euclideanBall v₀ R
  let hD := (isOpen_euclideanBall v₀ R).measurableSet
  let y : EvolutionPosition D stationary σ :=
    ⟨v, by simpa only [movingDomain_stationary] using hv⟩
  let μ := parabolicMarginalKernel K hD σ τ hστ.le y
  have := isFiniteKernel_parabolicMarginalKernel K hD σ τ hστ.le
  obtain ⟨Q, _hfirst, _hid, _hpos, _hsub, _hcomp, hrepr,
    _hmeas, _hend, _hkc, hsolve⟩ := hpar (fun _ _ _ _ => rfl)
  have hεbound : ∀ ε : ℝ, 0 < ε → 1 - Ψ (σ, v) - ε ≤ μ.real univ := by
    intro ε hε
    let C : Set (Vec d) := closure D ∩ {w | ε ≤ 1 - Ψ (τ, w)}
    have hclosed : IsClosed {w : Vec d | ε ≤ 1 - Ψ (τ, w)} :=
      isClosed_le continuous_const
        (continuous_const.sub (hΨ.continuous.comp (continuous_const.prodMk continuous_id)))
    have hcompact : IsCompact C :=
      (isCompact_closure_of_maximumPrinciple_domain (Or.inl ⟨v₀, R, hR, rfl⟩)).inter_right
        hclosed
    have hCD : C ⊆ D := by
      intro w hw
      by_contra hn
      have hfront : w ∈ frontier D := by
        rw [(isOpen_euclideanBall v₀ R).frontier_eq]
        exact ⟨hw.1, hn⟩
      have hl := hΨlat (τ, w) ⟨⟨hστ.le, le_rfl⟩, hfront⟩
      have hh : ε ≤ 1 - Ψ (τ, w) := hw.2
      linarith only [hl, hh, hε]
    obtain ⟨φ, hφs, hφc, hφD, hφrange, hφC⟩ :=
      SectionTwo.exists_smooth_cutoff hcompact (isOpen_euclideanBall v₀ R) hCD
    let F : BoundedBorel (Vec d) :=
      ⟨φ, hφs.continuous.measurable, ⟨1, zero_le_one, fun w => by
        rw [abs_of_nonneg (hφrange w).1]
        exact (hφrange w).2⟩⟩
    obtain ⟨V, hV, heval, _huniq⟩ := hsolve τ F
      ⟨hφs, hφc, by simpa only [movingDomain_stationary] using hφD⟩
    let U : TimeVelocity d → ℝ := fun p => (1 - ε) + (-1) * Ψ p
    have hU : ContDiff ℝ (⊤ : ℕ∞) U := contDiff_const.add (contDiff_const.mul hΨ)
    have hUV := ball_terminal_lower_comparison v₀ hR hστ hB.1 B hB F V U hV
      hU.continuous.continuousOn (fun p _ => hU.contDiffAt.of_le (by simp))
      (fun p hp => by
        rw [ballExit_operator_add B _ _ contDiff_const
          ((contDiff_const.mul hΨ).of_le (by simp)), ballExit_operator_const,
          ballExit_operator_mul B (-1) Ψ (hΨ.of_le (by simp))]
        simpa only [zero_add, neg_one_mul] using neg_nonneg.mpr (hΨop p hp))
      (fun w hw => by
        change (1 - ε) + (-1) * Ψ (τ, w) ≤ φ w
        by_cases hwC : w ∈ C
        · rw [hφC w hwC]
          have hp := hΨpos (τ, w) ⟨⟨hστ.le, le_rfl⟩, hw⟩
          linarith only [hp, hε]
        · have hn : ¬ε ≤ 1 - Ψ (τ, w) := fun hh => hwC ⟨hw, hh⟩
          have hp := (hφrange w).1
          linarith only [lt_of_not_ge hn, hp])
      (fun p hp => by
        have hh := hΨlat p hp
        dsimp only [U]
        linarith only [hh, hε])
      v (subset_closure hv)
    have he := heval σ hστ.le y
    rw [hrepr] at he
    have hi : V (σ, v) ≤ μ.real univ := by
      rw [he]
      calc
        _ ≤ ∫ _ : EvolutionPosition D stationary τ, (1 : ℝ) ∂μ := by
          apply integral_mono (boundedBorel_integrable (terminalPositionDatum F) μ)
            (integrable_const 1)
          intro w
          exact (hφrange w.1).2
        _ = μ.real univ := (integral_const (μ := μ) (1 : ℝ)).trans
          (by simp only [smul_eq_mul, mul_one])
    have hh : 1 - Ψ (σ, v) - ε ≤ V (σ, v) := by
      convert hUV using 1
      dsimp only [U]
      ring
    exact hh.trans hi
  have hlim : 1 - Ψ (σ, v) ≤ μ.real univ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have h := hεbound ε hε
    linarith only [h]
  change 1 - μ.real univ ≤ Ψ (σ, v)
  linarith only [hlim]
end

section
open HypoellipticAleksandrov SectionTwo Set MeasureTheory
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)

/-- The explicit source Gaussian bound for the lost ball-kernel mass. -/
theorem ballKernel_short_time_loss_explicit {d : ℕ} (hd : 1 ≤ d)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4)) :
    1 - (ballTransition hH hLE hd hlam hLam B hB v₀ hR P T).real univ ≤
      2 * (d : ℝ) * Real.exp
        (-R ^ 2 / (64 * (d : ℝ) * Lam * (T.1 - P.1.time))) := by
  let δ := R / (4 * Real.sqrt d)
  let α := δ / (2 * Lam * (T.1 - P.1.time))
  let Ψ := ballExitBarrier Lam α δ T.1 P.1.velocity
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hLam0 := hlam.trans_le hLam
  have hα : 0 ≤ α := by
    exact (div_pos (div_pos hR (by positivity))
      (mul_pos (mul_pos (by norm_num) hLam0) (sub_pos.mpr T.2))).le
  have h := ballExit_marginal_loss_le v₀ hR T.2 B hB
    (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
    (localBallKernel_marginal hH hLE hd hlam hLam B hB v₀ hR) Ψ
    (ballExitBarrier_contDiff _ _ _ _ _)
    (fun p _ => ballExitBarrier_nonneg _ _ _ _ _ p)
    (fun p _ => ballExitBarrier_operator_nonpos B hB _ _ _ _ p)
    (fun p hp => ballExitBarrier_lateral hd hR hLam0 α T.1 hα v₀ P.1.velocity hv p hp)
    P.1.velocity P.2
  have hm := ballTransition_mass_eq_marginal hH hLE hd hlam hLam B hB v₀ hR P T
  have hbound := h.trans_eq (ballExitBarrier_optimized hd hLam0 hR T.2 P.1.velocity)
  calc
    _ = _ := congrArg (fun m : ℝ => 1 - m) hm
    _ ≤ _ := hbound

/-- The planned short-time exit estimate, with constants uniform over the coefficient,
center, radius, physical starting point, and terminal time. -/
theorem ballKernel_short_time_loss
    (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
        (v₀ : Vec d) (R : ℝ) (hR : 0 < R)
        (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}),
      P.1.velocity ∈ euclideanBall v₀ (3 * R / 4) →
      T.1 - P.1.time ≤ R ^ 2 / 8 →
      let Kpt := ballTransition hH hLE hd hlam hLam B hB v₀ hR
      1 - (Kpt P T).real univ ≤ C * Real.exp (-c * R ^ 2 / (T.1 - P.1.time)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hLam0 := hlam.trans_le hLam
  refine ⟨2 * d, 1 / (64 * d * Lam), mul_pos (by norm_num) hdR,
    div_pos one_pos (mul_pos (mul_pos (by norm_num) hdR) hLam0), ?_⟩
  intro B hB v₀ R hR P T hv _hsmall
  have h := ballKernel_short_time_loss_explicit hH hLE hd hlam hLam B hB v₀ hR P T hv
  convert h using 1
  congr 2
  field_simp
end

end

section
open Set
section
variable {d : ℕ}

/-- Local data, after subtracting one value, extend with norm at most their raw oscillation. -/
theorem spatialData_local_extension (Z₀ P : KineticPoint d) {R : ℝ} (hR : 0 < R)
    (hP : P ∈ forwardCylinder Z₀ R hR) (U : KineticPoint d → ℝ)
    (hU : ContinuousOn U (closure (forwardCylinder Z₀ R hR))) :
    let M := Holder.oscillationOn U (forwardCylinder Z₀ R hR)
    0 ≤ M ∧ ∃ H : ℝ × (Vec d × Vec d) → ℝ,
      Continuous H ∧ HasCompactSupport H ∧ (∀ q, ‖H q‖ ≤ M) ∧
      ∀ Q ∈ closure (forwardCylinder Z₀ R hR),
        H (KineticPoint.equivProd d Q) = U Q - U P := by
  let E := forwardCylinder Z₀ R hR
  let e := KineticPoint.homeomorphProd d
  have hc := isCompact_closure_forwardCylinder Z₀ R hR
  have hab := hc.bddAbove_image hU
  have hbb := hc.bddBelow_image hU
  have ho := Holder.oscillationOn_closure ⟨P, hP⟩ hc hU
  have hM : 0 ≤ Holder.oscillationOn U E := by
    rw [← ho]
    exact Holder.oscillationOn_nonneg ⟨P, subset_closure hP⟩ hab hbb
  refine ⟨hM, ?_⟩
  have hdata : ContinuousOn (fun q => U (e.symm q) - U P) (e '' closure E) :=
    (hU.comp e.symm.continuous.continuousOn
      (fun q hq => by rcases hq with ⟨Q, hQ, rfl⟩; simpa using hQ)).sub continuousOn_const
  have hb : ∀ q ∈ e '' closure E, ‖U (e.symm q) - U P‖ ≤
      Holder.oscillationOn U E := by
    rintro q ⟨Q, hQ, rfl⟩
    simp only [e.symm_apply_apply, Real.norm_eq_abs]
    rw [← ho]
    exact Holder.abs_sub_le_oscillationOn hab hbb hQ (subset_closure hP)
  obtain ⟨H, hH, hHc, hHb, hHe⟩ := spatialData_compact_extension
    (e '' closure E) (hc.image e.continuous) _ hdata _ hM hb
  refine ⟨H, hH, hHc, hHb, fun Q hQ => ?_⟩
  have hv := hHe (e Q) ⟨Q, hQ, rfl⟩
  rw [e.symm_apply_apply] at hv
  simpa only [e, KineticPoint.homeomorphProd, KineticPoint.isometryEquivProd,
    IsometryEquiv.coe_toHomeomorph, IsometryEquiv.coe_mk] using hv

/-- Boundary displacement and exit data give literal physical product coordinates. -/
def spatialBoundaryCoordinates (P : KineticPoint d) (v₀ : Vec d)
    (p : Vec d × TimeVelocity d) : ℝ × (Vec d × Vec d) :=
  (p.2.1, (P.position + p.1 + (p.2.1 - P.time) • v₀, p.2.2))

/-- Centered free-transport reconstruction is uniformly continuous. -/
theorem uniformContinuous_spatialBoundaryCoordinates
    (P : KineticPoint d) (v₀ : Vec d) :
    UniformContinuous (spatialBoundaryCoordinates P v₀) := by
  have hs : UniformContinuous (fun p : Vec d × TimeVelocity d =>
      (p.2.1 - P.time) • v₀) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v₀).uniformContinuous.comp
      ((uniformContinuous_fst.comp uniformContinuous_snd).sub uniformContinuous_const)
  exact (uniformContinuous_fst.comp uniformContinuous_snd).prodMk
    ((uniformContinuous_const.add uniformContinuous_fst).add hs |>.prodMk
      (uniformContinuous_snd.comp uniformContinuous_snd))
end

end

section
open MeasureTheory
open scoped ENNReal BoundedContinuousFunction
section
variable {d : ℕ}

/-- The uniformly continuous compact data in centered exit coordinates. -/
theorem uniformContinuous_spatialBoundaryData
    (H : ℝ × (Vec d × Vec d) → ℝ) (hH : Continuous H)
    (hc : HasCompactSupport H) (P : KineticPoint d) (v₀ : Vec d) :
    UniformContinuous (H ∘ spatialBoundaryCoordinates P v₀) :=
  (hc.uniformContinuous_of_continuous hH).comp
    (uniformContinuous_spatialBoundaryCoordinates P v₀)

/-- The actual centered boundary data viewed in L-infinity of the exit-data marginal. -/
def spatialBoundaryLpData
    (μ : Measure (TimeVelocity d)) [IsFiniteMeasure μ]
    (H : ℝ × (Vec d × Vec d) → ℝ) (hH : Continuous H)
    (hc : HasCompactSupport H) (M : ℝ) (hb : ∀ q, ‖H q‖ ≤ M)
    (P : KineticPoint d) (v₀ : Vec d) (x : Vec d) : Lp ℝ ∞ μ :=
  BoundedContinuousFunction.toLp ∞ μ ℝ
    (spatialDataCurry (H ∘ spatialBoundaryCoordinates P v₀)
      (uniformContinuous_spatialBoundaryData H hH hc P v₀) M
      (fun _ => hb _) x)

/-- The centered L-infinity data are a continuous function of spatial displacement. -/
theorem continuous_spatialBoundaryLpData
    (μ : Measure (TimeVelocity d)) [IsFiniteMeasure μ]
    (H : ℝ × (Vec d × Vec d) → ℝ) (hH : Continuous H)
    (hc : HasCompactSupport H) (M : ℝ) (hb : ∀ q, ‖H q‖ ≤ M)
    (P : KineticPoint d) (v₀ : Vec d) :
    Continuous (spatialBoundaryLpData μ H hH hc M hb P v₀) :=
  (BoundedContinuousFunction.toLp ∞ μ ℝ).continuous.comp
    (continuous_spatialDataCurry _ (uniformContinuous_spatialBoundaryData H hH hc P v₀)
      M (fun _ => hb _))

/-- The data family is bounded by the local solution oscillation. -/
theorem spatialBoundaryLpData_norm_le
    (μ : Measure (TimeVelocity d)) [IsFiniteMeasure μ]
    (H : ℝ × (Vec d × Vec d) → ℝ) (hH : Continuous H)
    (hc : HasCompactSupport H) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ q, ‖H q‖ ≤ M)
    (P : KineticPoint d) (v₀ : Vec d) (x : Vec d) :
    ‖spatialBoundaryLpData μ H hH hc M hb P v₀ x‖ ≤ M :=
  (spatialData_toLp_norm_le μ _).trans
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _)

/-- The data family has the literal centered boundary representative almost everywhere. -/
theorem spatialBoundaryLpData_coe
    (μ : Measure (TimeVelocity d)) [IsFiniteMeasure μ]
    (H : ℝ × (Vec d × Vec d) → ℝ) (hH : Continuous H)
    (hc : HasCompactSupport H) (M : ℝ) (hb : ∀ q, ‖H q‖ ≤ M)
    (P : KineticPoint d) (v₀ : Vec d) (x : Vec d) :
    (spatialBoundaryLpData μ H hH hc M hb P v₀ x : TimeVelocity d → ℝ) =ᵐ[μ]
      fun z => H (spatialBoundaryCoordinates P v₀ (x, z)) :=
  BoundedContinuousFunction.coeFn_toLp ∞ μ ℝ _
end

end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
