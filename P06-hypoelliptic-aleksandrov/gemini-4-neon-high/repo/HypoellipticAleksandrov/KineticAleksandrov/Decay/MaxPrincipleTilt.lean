module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.Order.Compact
import HypoellipticAleksandrov.Parabolic.ScalarClassical
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Decay
open PDE
open HypoellipticAleksandrov

variable {d : ℕ}

section
open HypoellipticAleksandrov.Parabolic Filter Set Matrix
open scoped MatrixOrder Topology
private theorem hasDerivAt_affine_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x q : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • q) q s := by
  simpa only [one_smul] using
    ((hasDerivAt_id' (𝕜 := ℝ) s).smul_const q).const_add x

private theorem deriv_deriv_nonpos_of_isLocalMax
    {f : ℝ → ℝ} {a c : ℝ}
    (hmax : IsLocalMax f a)
    (hsecond : HasDerivAt (deriv f) c a)
    (hcont : ContinuousAt f a) :
    c ≤ 0 := by
  by_contra hc
  have hcpos := lt_of_not_ge hc
  have hmin :=
    isLocalMin_of_deriv_deriv_pos
      (by simpa only [hsecond.deriv] using hcpos)
      hmax.deriv_eq_zero hcont
  have heq : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [hmax, hmin] with y hymax hymin
    exact le_antisymm hymax hymin
  have hderivEq : deriv f =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [heq.deriv] with y hy
    rw [hy]
    exact deriv_const y (f a)
  have : c = 0 := by
    calc
      c = deriv (deriv f) a := hsecond.deriv.symm
      _ = deriv (fun _ => 0) a := hderivEq.deriv_eq
      _ = 0 := deriv_const _ _
  exact hcpos.ne' this

section
variable {E : Type*}

private theorem hasDerivAt_fderiv_restrict_affine_line [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x q : E}
    {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hsecond : HasFDerivAt (fderiv ℝ g) H x) :
    HasDerivAt
      (fun r : ℝ => fderiv ℝ g (x + r • q) q)
      (H q q) 0 := by
  have hline :=
    hasDerivAt_affine_line x q 0
  have hsecond' : HasFDerivAt (fderiv ℝ g) H (x + (0 : ℝ) • q) := by
    simpa using hsecond
  have hgrad :=
    hsecond'.comp_hasDerivAt 0 hline
  simpa using
    hgrad.clm_apply (hasDerivAt_const (x := 0) (c := q))

private theorem hasDerivAt_deriv_restrict_affine_line_of_contDiffAt [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x q : E}
    (hg : ContDiffAt ℝ 2 g x) :
    HasDerivAt (deriv (fun r : ℝ => g (x + r • q)))
      (fderiv ℝ (fderiv ℝ g) x q q) 0 := by
  have hgGradDiffAt : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hEvalLine : HasDerivAt
      (fun r : ℝ => fderiv ℝ g (x + r • q) q)
      (fderiv ℝ (fderiv ℝ g) x q q) 0 :=
    hasDerivAt_fderiv_restrict_affine_line hgGradDiffAt.hasFDerivAt
  have hgEventually : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y :=
    hg.eventually (by norm_num)
  have hgEventuallyAtLineZero :
      ∀ᶠ y in 𝓝 (x + (0 : ℝ) • q), ContDiffAt ℝ 2 g y := by
    simpa only [zero_smul, add_zero] using hgEventually
  apply hEvalLine.congr_of_eventuallyEq
  filter_upwards [
    (hasDerivAt_affine_line x q 0).continuousAt hgEventuallyAtLineZero] with r hr
  change ContDiffAt ℝ 2 g (x + r • q) at hr
  exact (hr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    r (hasDerivAt_affine_line x q r) |>.deriv

private theorem fderiv_fderiv_apply_nonpos_of_isLocalMax_affineLine [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x q : E}
    (hg : ContDiffAt ℝ 2 g x)
    (hmax : IsLocalMax (fun r : ℝ => g (x + r • q)) 0) :
    fderiv ℝ (fderiv ℝ g) x q q ≤ 0 := by
  have hlineCont :=
    (hasDerivAt_affine_line x q 0).continuousAt
  have hgAtLineZero : ContinuousAt g (x + (0 : ℝ) • q) := by
    simpa using hg.continuousAt
  have hcompCont :=
    hgAtLineZero.comp' (f := fun r : ℝ => x + r • q) hlineCont
  exact deriv_deriv_nonpos_of_isLocalMax hmax
    (hasDerivAt_deriv_restrict_affine_line_of_contDiffAt hg) hcompCont

end

section
variable {n : ℕ} {u : TimeVelocity n → ℝ} {z : TimeVelocity n} (hu : ContDiffAt ℝ 2 (fun y : Vec n => u (z.1, y)) z.2)
include hu

private theorem scalarSpatialHessian_apply_eq_sndFDeriv
    (i j : Fin n) :
    scalarSpatialHessian u z i j =
      fderiv ℝ (fderiv ℝ (fun y : Vec n => u (z.1, y))) z.2
        (basisVec i) (basisVec j) := by
  let g : Vec n → ℝ := fun y => u (z.1, y)
  have hsecond : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z.2) z.2 :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hdiff : ∀ j : Fin n,
      DifferentiableAt ℝ (fun y : Vec n => fderiv ℝ g y (basisVec j)) z.2 := by
    intro j
    exact (hsecond.clm_apply (hasFDerivAt_const (basisVec j) z.2)).differentiableAt
  change (fderiv ℝ (fun y : Vec n => fun j =>
      fderiv ℝ g y (basisVec j)) z.2 (basisVec i)) j = _
  rw [fderiv_pi hdiff]
  have hj := (hsecond.clm_apply (hasFDerivAt_const (basisVec j) z.2)).fderiv
  have hjapply := congrArg (fun L : Vec n →L[ℝ] ℝ => L (basisVec i)) hj
  simpa [ContinuousLinearMap.flip_apply] using hjapply

private theorem scalarSpatialHessian_quadratic_eq
    (q : Vec n) :
    dotProduct q ((scalarSpatialHessian u z).mulVec q) =
      fderiv ℝ (fderiv ℝ (fun y : Vec n => u (z.1, y))) z.2 q q := by
  let g : Vec n → ℝ := fun y => u (z.1, y)
  let H := fderiv ℝ (fderiv ℝ g) z.2
  change (∑ i : Fin n, q i * ∑ j : Fin n,
      scalarSpatialHessian u z i j * q j) = H q q
  simp_rw [scalarSpatialHessian_apply_eq_sndFDeriv hu]
  change (∑ i : Fin n, q i * ∑ j : Fin n,
      H (basisVec i) (basisVec j) * q j) = H q q
  calc
    (∑ i : Fin n, q i * ∑ j : Fin n,
        H (basisVec i) (basisVec j) * q j) =
        ∑ i : Fin n, q i * H (basisVec i)
          (∑ j : Fin n, q j • basisVec j) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [map_sum]
      simp
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin n, q i * H (basisVec i) q := by
      rw [sum_smul_basisVec]
    _ = H (∑ i : Fin n, q i • basisVec i) q := by
      rw [map_sum, _root_.sum_apply]
      simp
    _ = H q q := by rw [sum_smul_basisVec]

private theorem scalarSpatialHessian_isSymm_of_contDiffAt :
    (scalarSpatialHessian u z).IsSymm := by
  refine Matrix.IsSymm.ext ?_
  intro i j
  rw [scalarSpatialHessian_apply_eq_sndFDeriv hu,
    scalarSpatialHessian_apply_eq_sndFDeriv hu]
  exact
    (hu.isSymmSndFDerivAt (by norm_num)).eq (basisVec j) (basisVec i)

private theorem neg_scalarSpatialHessian_posSemidef_of_spatial_localMax
    (hmax : IsLocalMax (fun y : Vec n => u (z.1, y)) z.2) :
    (-scalarSpatialHessian u z).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    change -scalarSpatialHessian u z j i = -scalarSpatialHessian u z i j
    exact congrArg Neg.neg ((scalarSpatialHessian_isSymm_of_contDiffAt hu).apply i j)
  · intro q
    rw [neg_mulVec, dotProduct_neg]
    have hlineMax : IsLocalMax
        (fun r : ℝ => u (z.1, z.2 + r • q)) 0 := by
      have hmaxAtLineZero : IsLocalMax (fun y : Vec n => u (z.1, y))
          (z.2 + (0 : ℝ) • q) := by
        simpa only [zero_smul, add_zero] using hmax
      simpa only [Function.comp_def, id_eq] using hmaxAtLineZero.comp_continuous
        (g := fun r : ℝ => z.2 + r • q)
        (hasDerivAt_affine_line z.2 q 0).continuousAt
    change -dotProduct q
      ((scalarSpatialHessian u z).mulVec q) ≥ 0
    rw [scalarSpatialHessian_quadratic_eq hu q]
    exact neg_nonneg.mpr
      (fderiv_fderiv_apply_nonpos_of_isLocalMax_affineLine hu hlineMax)

end

section
variable {n : ℕ} {A H : Mat n} (hA : A.PosSemidef)
include hA

private theorem trace_mul_nonneg_of_posSemidef (hH : H.PosSemidef) :
    0 ≤ (A * H).trace := by
  classical
  let S := CFC.sqrt H
  have hS : S.PosSemidef := by
    dsimp [S]
    exact CFC.sqrt_nonneg H |>.posSemidef
  have hconj := hA.mul_mul_conjTranspose_same S
  calc
    0 ≤ (S * A * Sᴴ).trace := hconj.trace_nonneg
    _ = (S * A * S).trace := by rw [hS.isHermitian.eq]
    _ = (A * S * S).trace := (Matrix.trace_mul_cycle A S S).symm
    _ = (A * (S * S)).trace := by rw [Matrix.mul_assoc]
    _ = (A * H).trace := by rw [show S * S = H by
      dsimp [S]
      exact CFC.sqrt_mul_sqrt_self H hH.nonneg]

private theorem matrixContraction_nonpos_of_psd_neg (hH : (-H).PosSemidef) (hHsymm : H.IsSymm) :
    matrixContraction A H ≤ 0 := by
  have htrace := trace_mul_nonneg_of_posSemidef hA hH
  rw [matrixContraction_eq_trace_mul_of_isSymm A H hHsymm]
  calc
    (A * H).trace = -((A * (-H)).trace) := by simp
    _ ≤ 0 := neg_nonpos.mpr htrace

end

section
variable {u : KineticPoint d → ℝ} {p : KineticPoint d}

/-- A positive semidefinite diffusion contracts the Hessian at a diffused
slice maximum to a nonpositive scalar. -/
theorem diffused_contraction_nonpos_of_localMax {A : Mat d}
    (hu : ContDiffAt ℝ 2 (fun y => u ⟨p.time, y, p.velocity⟩) p.position)
    (hmax : IsLocalMax (fun y => u ⟨p.time, y, p.velocity⟩) p.position)
    (hA : A.PosSemidef) :
    matrixContraction A (diffusedHessian u p) ≤ 0 := by
  let f : TimeVelocity d → ℝ := fun z => u ⟨z.1, z.2, p.velocity⟩
  have heq : scalarSpatialHessian f (p.time, p.position) = diffusedHessian u p := rfl
  rw [← heq]
  exact matrixContraction_nonpos_of_psd_neg hA
    (neg_scalarSpatialHessian_posSemidef_of_spatial_localMax hu hmax)
    (scalarSpatialHessian_isSymm_of_contDiffAt hu)

/-- A differentiable transported slice has zero gradient at a local maximum. -/
theorem transported_gradient_eq_zero_of_localMax
    (hu : DifferentiableAt ℝ (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (hmax : IsLocalMax (fun z => u ⟨p.time, p.position, z⟩) p.velocity) :
    kineticVelocityGradient u p = 0 := by
  ext i
  change fderiv ℝ (fun z => u ⟨p.time, p.position, z⟩)
    p.velocity (basisVec i) = 0
  rw [hmax.hasFDerivAt_eq_zero hu.hasFDerivAt]
  rfl

end

/-- Pointwise maximum calculus for the transported operator, with only the
anisotropic derivatives used by the source. -/
theorem transportedForwardOperator_nonpos_of_slice_localMax
    {B : FullKineticCoefficient d} {b : Vec d → Vec d}
    {u : KineticPoint d → ℝ} {p : KineticPoint d}
    (htime : kineticTimeDerivative u p ≤ 0)
    (hv : ContDiffAt ℝ 2 (fun y => u ⟨p.time, y, p.velocity⟩) p.position)
    (hz : DifferentiableAt ℝ (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (hvmax : IsLocalMax (fun y => u ⟨p.time, y, p.velocity⟩) p.position)
    (hzmax : IsLocalMax (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (hB : (B p.time p.position p.velocity).PosSemidef) :
    transportedForwardOperator B b u p ≤ 0 := by
  have hdiff := diffused_contraction_nonpos_of_localMax hv hvmax hB
  rw [transportedForwardOperator_apply,
    transported_gradient_eq_zero_of_localMax hz hzmax]
  simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact add_nonpos htime hdiff
end

section
open Set
/-- The finite closed moving tube with unrestricted transported coordinate. -/
def maximumClosedTube (Ω : Set (Vec d)) (γ : ℝ → Vec d)
    (a b : ℝ) : Set (KineticPoint d) :=
  {p | p.time ∈ Icc a b ∧ p.position ∈ closure (movingDomain Ω γ p.time)}

/-- The finite open moving tube with unrestricted transported coordinate. -/
def maximumOpenTube (Ω : Set (Vec d)) (γ : ℝ → Vec d)
    (a b : ℝ) : Set (KineticPoint d) :=
  {p | p.time ∈ Ioo a b ∧ p.position ∈ movingDomain Ω γ p.time}

/-- Closure membership is expressed in the fixed translated-back domain. -/
theorem mem_closure_movingDomain_iff (Ω : Set (Vec d))
    (γ : ℝ → Vec d) (t : ℝ) (v : Vec d) :
    v ∈ closure (movingDomain Ω γ t) ↔ v - γ t ∈ closure Ω := by
  rw [movingDomain, ← preimage_subRight_eq_translateSet]
  exact (Set.ext_iff.mp ((Homeomorph.subRight (γ t)).preimage_closure Ω).symm) v

/-- A closed moving tube truncated in the transported coordinate is compact. -/
theorem isCompact_maximumClosedTube_truncated
    {Ω : Set (Vec d)} {γ : ℝ → Vec d} {a b R : ℝ}
    (hΩ : IsCompact (closure Ω)) (hγ : ContinuousOn γ (Icc a b)) (hR : 0 ≤ R) :
    IsCompact {p ∈ maximumClosedTube Ω γ a b |
      p.velocity ∈ euclideanClosedBall 0 R} := by
  let f : ℝ × (Vec d × Vec d) → KineticPoint d :=
    fun q => ⟨q.1, q.2.1 + γ q.1, q.2.2⟩
  have hf : ContinuousOn f (Icc a b ×ˢ (closure Ω ×ˢ euclideanClosedBall 0 R)) := by
    change ContinuousOn ((KineticPoint.homeomorphProd d).symm ∘
      (fun q : ℝ × (Vec d × Vec d) =>
        (q.1, (q.2.1 + γ q.1, q.2.2)))) _
    apply (KineticPoint.homeomorphProd d).symm.continuous.comp_continuousOn
    apply ContinuousOn.prodMk continuousOn_fst
    apply ContinuousOn.prodMk
    · exact continuousOn_snd.fst.add (hγ.comp continuousOn_fst (fun q hq => hq.1))
    · exact continuousOn_snd.snd
  have heq : f '' (Icc a b ×ˢ (closure Ω ×ˢ euclideanClosedBall 0 R)) =
      {p ∈ maximumClosedTube Ω γ a b |
        p.velocity ∈ euclideanClosedBall 0 R} := by
    ext p
    constructor
    · rintro ⟨q, ⟨ht, hv, hz⟩, rfl⟩
      refine ⟨⟨ht, ?_⟩, hz⟩
      rw [mem_closure_movingDomain_iff]
      simpa only [f, add_sub_cancel_right] using hv
    · rintro ⟨⟨ht, hv⟩, hz⟩
      refine ⟨(p.time, (p.position - γ p.time, p.velocity)), ⟨ht, ?_, hz⟩, ?_⟩
      · exact (mem_closure_movingDomain_iff Ω γ p.time p.position).mp hv
      · simp only [f, sub_add_cancel]
  rw [← heq]
  exact (isCompact_Icc.prod
    (hΩ.prod (isCompact_euclideanClosedBall 0 hR))).image_of_continuousOn hf

section
variable (u : KineticPoint d → ℝ) (K : Set (KineticPoint d))
include u K

/-- Independence of the transported coordinate on a given tube. -/
def IsTransportIndependentOn : Prop :=
  ∀ p ∈ K, ∀ z : Vec d, u ⟨p.time, p.position, z⟩ = u p

/-- Uniform decay to negative infinity in the explicit Euclidean transported norm. -/
def IsUniformlyNegAtInfinityOn : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, 0 ≤ R ∧
    ∀ p ∈ K, R ≤ vecEuclideanNorm p.velocity → u p ≤ M

end

/-- Under either spatial-infinity alternative, a positive value yields a positive
maximum on the entire moving tube. -/
theorem exists_positive_isMaxOn_maximumClosedTube
    {Ω : Set (Vec d)} {γ : ℝ → Vec d} {a b : ℝ}
    {u : KineticPoint d → ℝ}
    (hΩ : IsCompact (closure Ω)) (hγ : ContinuousOn γ (Icc a b))
    (hu : ContinuousOn u (maximumClosedTube Ω γ a b))
    (hcontrol : IsTransportIndependentOn u (maximumClosedTube Ω γ a b) ∨
      IsUniformlyNegAtInfinityOn u (maximumClosedTube Ω γ a b))
    {q : KineticPoint d} (hq : q ∈ maximumClosedTube Ω γ a b) (hpos : 0 < u q) :
    ∃ p ∈ maximumClosedTube Ω γ a b,
      0 < u p ∧ IsMaxOn u (maximumClosedTube Ω γ a b) p := by
  rcases hcontrol with hind | hinfty
  · let K : Set (KineticPoint d) := {p ∈ maximumClosedTube Ω γ a b |
      p.velocity ∈ euclideanClosedBall 0 0}
    let q0 : KineticPoint d := ⟨q.time, q.position, 0⟩
    have hq0 : q0 ∈ K := by
      refine ⟨hq, ?_⟩
      simp [q0, euclideanClosedBall, euclideanSqDist, vecNormSq, vecDot]
    have hK := isCompact_maximumClosedTube_truncated hΩ hγ le_rfl
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨q0, hq0⟩ (hu.mono (fun _ h => h.1))
    have hpPos : 0 < u p := by
      have heq := hind q hq 0
      exact lt_of_lt_of_le (heq.symm ▸ hpos) (hmax hq0)
    refine ⟨p, hp.1, hpPos, ?_⟩
    intro x hx
    have hx0 : (⟨x.time, x.position, 0⟩ : KineticPoint d) ∈ K := by
      refine ⟨hx, ?_⟩
      simp [euclideanClosedBall, euclideanSqDist, vecNormSq, vecDot]
    change u x ≤ u p
    rw [← hind x hx 0]
    exact hmax hx0
  · obtain ⟨R, hR, hbound⟩ := hinfty 0
    let K : Set (KineticPoint d) := {p ∈ maximumClosedTube Ω γ a b |
      p.velocity ∈ euclideanClosedBall 0 R}
    have hqR : vecEuclideanNorm q.velocity < R := by
      by_contra hnot
      exact (not_le_of_gt hpos) (hbound q hq (le_of_not_gt hnot))
    have hqK : q ∈ K := by
      refine ⟨hq, ?_⟩
      rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR]
      simpa only [sub_zero] using hqR.le
    have hK := isCompact_maximumClosedTube_truncated hΩ hγ hR
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨q, hqK⟩ (hu.mono (fun _ h => h.1))
    have hpPos := lt_of_lt_of_le hpos (hmax hqK)
    refine ⟨p, hp.1, hpPos, ?_⟩
    intro x hx
    by_cases hxR : x.velocity ∈ euclideanClosedBall 0 R
    · exact hmax ⟨hx, hxR⟩
    · have hxLarge : R ≤ vecEuclideanNorm x.velocity := by
        rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR] at hxR
        simp only [sub_zero] at hxR
        exact (lt_of_not_ge hxR).le
      exact (hbound x hx hxLarge).trans hpPos.le
end

section
open HypoellipticAleksandrov.Parabolic Filter Set
open scoped Topology
/-- The transported operator is nonpositive at a tube maximum strictly before
terminal time, with differentiability only in the slices required by the source. -/
theorem transportedForwardOperator_nonpos_at_tube_max
    {Ω : Set (Vec d)} {γ : ℝ → Vec d} {a b : ℝ}
    {B : FullKineticCoefficient d} {drift : Vec d → Vec d}
    {u : KineticPoint d → ℝ} {p : KineticPoint d}
    (hΩ : IsOpen Ω) (hγ : ContinuousAt γ p.time)
    (ht : p.time ∈ Ico a b) (hv : p.position ∈ movingDomain Ω γ p.time)
    (hmax : IsMaxOn u (maximumClosedTube Ω γ a b) p)
    (hut : DifferentiableAt ℝ (fun t => u ⟨t, p.position, p.velocity⟩) p.time)
    (huv : ContDiffAt ℝ 2 (fun y => u ⟨p.time, y, p.velocity⟩) p.position)
    (huz : DifferentiableAt ℝ (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (hB : (B p.time p.position p.velocity).PosSemidef) :
    transportedForwardOperator B drift u p ≤ 0 := by
  have hvmax : IsLocalMax (fun y => u ⟨p.time, y, p.velocity⟩) p.position := by
    filter_upwards [(isOpen_movingDomain hΩ p.time).mem_nhds hv] with y hy
    exact hmax ⟨⟨ht.1, ht.2.le⟩, subset_closure hy⟩
  have hzmax : IsLocalMax (fun z => u ⟨p.time, p.position, z⟩) p.velocity := by
    exact Filter.Eventually.of_forall (fun z =>
      hmax ⟨⟨ht.1, ht.2.le⟩, subset_closure hv⟩)
  have hmove : ∀ᶠ t in 𝓝 p.time, p.position ∈ movingDomain Ω γ t := by
    have hsub :=
      (mem_translateSet_iff_sub_mem).mp hv
    have hevent := (continuousAt_const.sub hγ) (hΩ.mem_nhds hsub)
    simp only [Filter.mem_map] at hevent
    filter_upwards [hevent] with t ht
    exact mem_translateSet_iff_sub_mem.mpr ht
  have htmax : IsLocalMaxOn (fun t => u ⟨t, p.position, p.velocity⟩)
      (Icc a b) p.time := by
    filter_upwards [hmove.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t htm hti
    exact hmax ⟨hti, subset_closure htm⟩
  have hdir : b - p.time ∈ posTangentConeAt (Icc a b) p.time := by
    apply sub_mem_posTangentConeAt_of_segment_subset
    intro t hti
    exact ⟨le_trans ht.1 (segment_subset_Icc (𝕜 := ℝ) ht.2.le hti).1,
      (segment_subset_Icc (𝕜 := ℝ) ht.2.le hti).2⟩
  have htprod := htmax.hasFDerivWithinAt_nonpos hut.hasDerivAt.hasFDerivAt.hasFDerivWithinAt hdir
  have htime : kineticTimeDerivative u p ≤ 0 := by
    have hproduct : (b - p.time) * kineticTimeDerivative u p ≤ 0 := by
      simpa only [kineticTimeDerivative, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul] using htprod
    exact nonpos_of_mul_nonpos_right hproduct (sub_pos.mpr ht.2)
  exact transportedForwardOperator_nonpos_of_slice_localMax htime huv huz hvmax hzmax hB
end

section
open HypoellipticAleksandrov.Parabolic Set
open scoped Topology
/-- A strictly positive operator excludes positive maxima on any inset tube.
All maximum-attainment and moving-boundary steps are discharged internally. -/
theorem nonpos_on_inset_maximumClosedTube_of_strict
    {Ω : Set (Vec d)} {γ : ℝ → Vec d} {a α b : ℝ}
    {B : FullKineticCoefficient d} {drift : Vec d → Vec d}
    {u : KineticPoint d → ℝ}
    (hΩ : IsOpen Ω) (hcΩ : IsCompact (closure Ω)) (haα : a < α)
    (hγ : ContinuousOn γ (Icc a b))
    (hu : ContinuousOn u (maximumClosedTube Ω γ a b))
    (hcontrol : IsTransportIndependentOn u (maximumClosedTube Ω γ a b) ∨
      IsUniformlyNegAtInfinityOn u (maximumClosedTube Ω γ a b))
    (hreg : ∀ p ∈ maximumOpenTube Ω γ a b,
      DifferentiableAt ℝ (fun t => u ⟨t, p.position, p.velocity⟩) p.time ∧
      ContDiffAt ℝ 2 (fun v => u ⟨p.time, v, p.velocity⟩) p.position ∧
      DifferentiableAt ℝ (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (hB : ∀ p ∈ maximumOpenTube Ω γ a b,
      (B p.time p.position p.velocity).PosSemidef)
    (hstrict : ∀ p ∈ maximumOpenTube Ω γ a b, 0 < transportedForwardOperator B drift u p)
    (hterminal : ∀ p ∈ maximumClosedTube Ω γ a b, p.time = b → u p ≤ 0)
    (hlateral : ∀ p ∈ maximumClosedTube Ω γ a b,
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p ≤ 0) :
    ∀ q ∈ maximumClosedTube Ω γ α b, u q ≤ 0 := by
  have hsub : maximumClosedTube Ω γ α b ⊆ maximumClosedTube Ω γ a b := by
    intro p hp
    exact ⟨⟨haα.le.trans hp.1.1, hp.1.2⟩, hp.2⟩
  have htSub : Icc α b ⊆ Icc a b := Icc_subset_Icc_left haα.le
  have hcontrol' : IsTransportIndependentOn u (maximumClosedTube Ω γ α b) ∨
      IsUniformlyNegAtInfinityOn u (maximumClosedTube Ω γ α b) := by
    rcases hcontrol with hi | hn
    · exact Or.inl (fun p hp => hi p (hsub hp))
    · right
      intro M
      obtain ⟨R, hR, hb⟩ := hn M
      exact ⟨R, hR, fun p hp => hb p (hsub hp)⟩
  intro q hq
  by_contra hnot
  obtain ⟨p, hp, hpos, hmax⟩ := exists_positive_isMaxOn_maximumClosedTube hcΩ
    (hγ.mono htSub) (hu.mono hsub) hcontrol' hq (lt_of_not_ge hnot)
  have hpFull := hsub hp
  have hpt : p.time < b := lt_of_le_of_ne hp.1.2 (by
    intro heq
    exact (not_le_of_gt hpos) (hterminal p hpFull heq))
  have hpv : p.position ∈ movingDomain Ω γ p.time := by
    by_contra hv
    have hfront : p.position ∈ frontier (movingDomain Ω γ p.time) := by
      rw [(isOpen_movingDomain hΩ p.time).frontier_eq]
      exact ⟨hp.2, hv⟩
    exact (not_le_of_gt hpos) (hlateral p hpFull hfront)
  have hpOpen : p ∈ maximumOpenTube Ω γ a b :=
    ⟨⟨haα.trans_le hp.1.1, hpt⟩, hpv⟩
  obtain ⟨hut, huv, huz⟩ := hreg p hpOpen
  have hγp : ContinuousAt γ p.time :=
    (hγ p.time hpFull.1).continuousAt (Icc_mem_nhds hpOpen.1.1 hpOpen.1.2)
  exact (not_le_of_gt (hstrict p hpOpen))
    (transportedForwardOperator_nonpos_at_tube_max hΩ hγp ⟨hp.1.1, hpt⟩ hpv
      hmax hut huv huz (hB p hpOpen))
end

section
open HypoellipticAleksandrov.Parabolic
section
variable (u : KineticPoint d → ℝ)
include u

/-- Subtract a positive affine function of remaining time. -/
def maximumTerminalTilt (ε T : ℝ) :
    KineticPoint d → ℝ := fun p => u p - ε * (T - p.time)

/-- The diffused Hessian is unchanged by the terminal perturbation. -/
theorem diffusedHessian_maximumTerminalTilt
    (ε T : ℝ) (p : KineticPoint d) :
    diffusedHessian (maximumTerminalTilt u ε T) p = diffusedHessian u p := by
  have heq : (fun y : Vec d => kineticPositionGradient
      (maximumTerminalTilt u ε T) ⟨p.time, y, p.velocity⟩) =
      fun y => kineticPositionGradient u ⟨p.time, y, p.velocity⟩ := by
    funext y
    ext i
    exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i))
      (fderiv_sub_const (𝕜 := ℝ) (f := fun v => u ⟨p.time, v, p.velocity⟩)
        (x := y) (ε * (T - p.time)))
  unfold diffusedHessian
  rw [heq]

/-- The transported gradient is unchanged by the terminal perturbation. -/
theorem kineticVelocityGradient_maximumTerminalTilt
    (ε T : ℝ) (p : KineticPoint d) :
    kineticVelocityGradient (maximumTerminalTilt u ε T) p = kineticVelocityGradient u p := by
  ext i
  exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i))
    (fderiv_sub_const (𝕜 := ℝ) (f := fun z => u ⟨p.time, p.position, z⟩)
      (x := p.velocity) (ε * (T - p.time)))

end

/-- The first time derivative gains ε under the terminal perturbation. -/
theorem kineticTimeDerivative_maximumTerminalTilt {u : KineticPoint d → ℝ}
    {p : KineticPoint d}
    (hu : DifferentiableAt ℝ (fun t => u ⟨t, p.position, p.velocity⟩) p.time)
    (ε T : ℝ) :
    kineticTimeDerivative (maximumTerminalTilt u ε T) p = kineticTimeDerivative u p + ε := by
  have hd : HasDerivAt (fun t => maximumTerminalTilt u ε T ⟨t, p.position, p.velocity⟩)
      (kineticTimeDerivative u p + ε) p.time := by
    convert hu.hasDerivAt.sub
      ((hasDerivAt_const (x := p.time) (c := ε)).mul
        ((hasDerivAt_const (x := p.time) (c := T)).sub (hasDerivAt_id p.time))) using 1
    all_goals simp only [maximumTerminalTilt, kineticTimeDerivative, Pi.sub_def,
      Pi.mul_def, id_eq] <;> ring
  exact hd.deriv

/-- The terminal perturbation strictly increases the transported operator by ε. -/
theorem transportedForwardOperator_maximumTerminalTilt
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    {u : KineticPoint d → ℝ} {p : KineticPoint d}
    (hu : DifferentiableAt ℝ (fun t => u ⟨t, p.position, p.velocity⟩) p.time)
    (ε T : ℝ) :
    transportedForwardOperator B b (maximumTerminalTilt u ε T) p =
      transportedForwardOperator B b u p + ε := by
  rw [transportedForwardOperator_apply, transportedForwardOperator_apply,
    kineticTimeDerivative_maximumTerminalTilt hu,
    diffusedHessian_maximumTerminalTilt, kineticVelocityGradient_maximumTerminalTilt]
  ring
end

end HypoellipticAleksandrov.KineticAleksandrov.Decay
