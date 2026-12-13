module

public import HypoellipticAleksandrov.KineticAleksandrov.Operator
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import HypoellipticAleksandrov.Parabolic.MinimumPrinciple
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open Filter HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set
open scoped MatrixOrder Topology

section
open Matrix
section
variable {n : ℕ} (B : FullKineticCoefficient n) (b : Vec n → Vec n)

/-- The viscous transported operator `L_ε u = ∂σ u + B : D_y² u + b(y) · ∇_z u + ε Δ_z u`
at a kinetic point `(σ, y, z)`; `ε = 0` is `transportedForwardOperator`. -/
def viscousTransportedOperator (ε : ℝ) (u : KineticPoint n → ℝ)
    (p : KineticPoint n) : ℝ :=
  transportedForwardOperator B b u p +
    ε * ∑ i, kineticVelocityHessian u p i i

/-- Unfolding of `viscousTransportedOperator`. -/
theorem viscousTransportedOperator_apply (ε : ℝ) (u : KineticPoint n → ℝ)
    (p : KineticPoint n) :
    viscousTransportedOperator B b ε u p =
      transportedForwardOperator B b u p +
        ε * ∑ i, kineticVelocityHessian u p i i :=
  rfl

/-- At `ε = 0` the viscous operator is the transported forward operator. -/
@[simp] theorem viscousTransportedOperator_zero
    (u : KineticPoint n → ℝ) (p : KineticPoint n) :
    viscousTransportedOperator B b 0 u p = transportedForwardOperator B b u p := by
  simp [viscousTransportedOperator]

end

section
variable {n : ℕ}

/-- The ambient raw-coordinate form `(σ, (y, z)) ↦ u ⟨σ, y, z⟩` of a function on
kinetic points. -/
def rawLift (u : KineticPoint n → ℝ) :
    ℝ × (Vec n × Vec n) → ℝ :=
  fun q => u ⟨q.1, q.2.1, q.2.2⟩

/-- The Hessian matrix of a scalar function of a native vector, indexed as
`D_i (D_j g)`. -/
def sliceHessian (g : Vec n → ℝ) (x : Vec n) : Mat n :=
  fun i j =>
    (fderiv ℝ (fun y : Vec n => classicalGradient g y) x
      (basisVec i)) j

/-- `diffusedHessian` is the Hessian of the diffused slice. -/
theorem diffusedHessian_eq_sliceHessian (u : KineticPoint n → ℝ)
    (p : KineticPoint n) :
    diffusedHessian u p =
      sliceHessian (fun y => u ⟨p.time, y, p.velocity⟩) p.position :=
  rfl

/-- `kineticVelocityHessian` is the Hessian of the transported slice. -/
theorem kineticVelocityHessian_eq_sliceHessian (u : KineticPoint n → ℝ)
    (p : KineticPoint n) :
    kineticVelocityHessian u p =
      sliceHessian (fun z => u ⟨p.time, p.position, z⟩) p.velocity :=
  rfl

end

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
variable {n : ℕ} {g : Vec n → ℝ} {x : Vec n}

/-- Entries of `sliceHessian` are second Fréchet derivatives. -/
theorem sliceHessian_apply_eq_sndFDeriv (hg : ContDiffAt ℝ 2 g x) (i j : Fin n) :
    sliceHessian g x i j =
      fderiv ℝ (fderiv ℝ g) x (basisVec i) (basisVec j) := by
  have hsecond : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hdiff : ∀ j : Fin n,
      DifferentiableAt ℝ (fun y : Vec n => fderiv ℝ g y (basisVec j)) x := by
    intro j
    exact (hsecond.clm_apply (hasFDerivAt_const (basisVec j) x)).differentiableAt
  change (fderiv ℝ (fun y : Vec n => fun j =>
      fderiv ℝ g y (basisVec j)) x (basisVec i)) j = _
  rw [fderiv_pi hdiff]
  have hj := (hsecond.clm_apply (hasFDerivAt_const (basisVec j) x)).fderiv
  have hjapply := congrArg (fun L : Vec n →L[ℝ] ℝ => L (basisVec i)) hj
  simpa [ContinuousLinearMap.flip_apply] using hjapply

/-- The quadratic form of `sliceHessian` is the second Fréchet derivative. -/
theorem sliceHessian_quadratic_eq (hg : ContDiffAt ℝ 2 g x)
    (q : Vec n) :
    dotProduct q ((sliceHessian g x).mulVec q) =
      fderiv ℝ (fderiv ℝ g) x q q := by
  let H := fderiv ℝ (fderiv ℝ g) x
  change (∑ i : Fin n, q i * ∑ j : Fin n, sliceHessian g x i j * q j) = H q q
  simp_rw [sliceHessian_apply_eq_sndFDeriv hg]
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

/-- `sliceHessian` of a `C²` function is symmetric. -/
theorem sliceHessian_isSymm (hg : ContDiffAt ℝ 2 g x) :
    (sliceHessian g x).IsSymm := by
  refine Matrix.IsSymm.ext ?_
  intro i j
  rw [sliceHessian_apply_eq_sndFDeriv hg, sliceHessian_apply_eq_sndFDeriv hg]
  exact (hg.isSymmSndFDerivAt (by norm_num)).eq (basisVec j) (basisVec i)

/-- The negative Hessian is positive semidefinite at a local maximum. -/
theorem neg_sliceHessian_posSemidef_of_localMax (hg : ContDiffAt ℝ 2 g x)
    (hmax : IsLocalMax g x) :
    (-sliceHessian g x).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    change -sliceHessian g x j i = -sliceHessian g x i j
    exact congrArg Neg.neg ((sliceHessian_isSymm hg).apply i j)
  · intro q
    rw [neg_mulVec, dotProduct_neg]
    have hlineMax : IsLocalMax (fun r : ℝ => g (x + r • q)) 0 := by
      have hmaxAtLineZero : IsLocalMax g (x + (0 : ℝ) • q) := by
        simpa only [zero_smul, add_zero] using hmax
      simpa only [Function.comp_def, id_eq] using hmaxAtLineZero.comp_continuous
        (g := fun r : ℝ => x + r • q)
        (hasDerivAt_affine_line x q 0).continuousAt
    change -dotProduct q ((sliceHessian g x).mulVec q) ≥ 0
    rw [sliceHessian_quadratic_eq hg q]
    exact neg_nonneg.mpr
      (fderiv_fderiv_apply_nonpos_of_isLocalMax_affineLine hg hlineMax)

/-- A positive semidefinite coefficient contracts the Hessian at a local maximum
to a nonpositive number. -/
theorem matrixContraction_sliceHessian_nonpos_of_localMax {A : Mat n}
    (hg : ContDiffAt ℝ 2 g x) (hmax : IsLocalMax g x) (hA : A.PosSemidef) :
    matrixContraction A (sliceHessian g x) ≤ 0 := by
  have hH := neg_sliceHessian_posSemidef_of_localMax hg hmax
  have htrace :=
    trace_mul_nonneg_of_posSemidef hA hH
  rw [matrixContraction_eq_trace_mul_of_isSymm A _ (sliceHessian_isSymm hg)]
  calc
    (A * sliceHessian g x).trace = -((A * (-sliceHessian g x)).trace) := by simp
    _ ≤ 0 := neg_nonpos.mpr htrace

/-- The Laplacian (trace of the Hessian) is nonpositive at a local maximum. -/
theorem sum_diag_sliceHessian_nonpos_of_localMax
    (hg : ContDiffAt ℝ 2 g x) (hmax : IsLocalMax g x) :
    ∑ i, sliceHessian g x i i ≤ 0 := by
  have h := matrixContraction_sliceHessian_nonpos_of_localMax hg hmax
    (Matrix.PosSemidef.one (n := Fin n) (R := ℝ))
  have hc : matrixContraction (1 : Mat n) (sliceHessian g x) =
      ∑ i, sliceHessian g x i i := by
    simp [matrixContraction, Matrix.one_apply]
  rw [hc] at h
  exact h

/-- The gradient of a differentiable function vanishes at a local maximum. -/
theorem classicalGradient_eq_zero_of_localMax
    (hg : DifferentiableAt ℝ g x) (hmax : IsLocalMax g x) :
    classicalGradient g x = 0 := by
  ext i
  change fderiv ℝ g x (basisVec i) = 0
  rw [hmax.hasFDerivAt_eq_zero hg.hasFDerivAt]
  rfl

end

/-- One-sided time calculus: if `f` is differentiable at `t₀` and `f t ≤ f t₀` for
all `t ≥ t₀` near `t₀`, then `deriv f t₀ ≤ 0`. -/
theorem deriv_nonpos_of_future_localMax {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : DifferentiableAt ℝ f t₀) (hmax : ∀ᶠ t in 𝓝 t₀, t₀ ≤ t → f t ≤ f t₀) :
    deriv f t₀ ≤ 0 := by
  have hmaxOn : IsLocalMaxOn f (Ici t₀) t₀ := by
    show ∀ᶠ t in 𝓝[Ici t₀] t₀, f t ≤ f t₀
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hmax] with t ht hti
    exact ht hti
  have hdir : (1 : ℝ) ∈ posTangentConeAt (Ici t₀) t₀ := by
    apply mem_posTangentConeAt_of_segment_subset
    intro t ht
    exact (segment_subset_Icc (𝕜 := ℝ) (by linarith : t₀ ≤ t₀ + 1) ht).1
  have h := hmaxOn.hasFDerivWithinAt_nonpos hf.hasDerivAt.hasFDerivAt.hasFDerivWithinAt hdir
  simpa using h

/-- Anisotropic pointwise regularity used by the maximum argument: differentiable in
time, `C²` in the diffused coordinate and `C²` in the transported coordinate.  No
joint or mixed regularity, and in particular no second time derivative, is required. -/
structure IsSliceRegularAt {n : ℕ} (w : KineticPoint n → ℝ) (p : KineticPoint n) : Prop where
  /-- Differentiability of the time slice. -/
  time : DifferentiableAt ℝ (fun t => w ⟨t, p.position, p.velocity⟩) p.time
  /-- `C²` regularity of the diffused-coordinate slice. -/
  position : ContDiffAt ℝ 2 (fun y => w ⟨p.time, y, p.velocity⟩) p.position
  /-- `C²` regularity of the transported-coordinate slice. -/
  velocity : ContDiffAt ℝ 2 (fun z => w ⟨p.time, p.position, z⟩) p.velocity

section
variable {n : ℕ}

/-- Joint `C²` regularity in raw coordinates gives slice regularity. -/
theorem IsSliceRegularAt.of_contDiffAt {w : KineticPoint n → ℝ} {p : KineticPoint n}
    (hw : ContDiffAt ℝ 2 (rawLift w) (p.time, p.position, p.velocity)) :
    IsSliceRegularAt w p := by
  refine ⟨?_, ?_, ?_⟩
  · have hg : ContDiffAt ℝ 2 (fun t : ℝ => (t, p.position, p.velocity)) p.time :=
      (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    exact (ContDiffAt.comp (g := rawLift w) (f := fun t : ℝ => (t, p.position, p.velocity))
      p.time hw hg).differentiableAt (by norm_num)
  · have hg : ContDiffAt ℝ 2 (fun y : Vec n => (p.time, y, p.velocity)) p.position :=
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    exact ContDiffAt.comp (g := rawLift w) (f := fun y : Vec n => (p.time, y, p.velocity))
      p.position hw hg
  · have hg : ContDiffAt ℝ 2 (fun z : Vec n => (p.time, p.position, z)) p.velocity :=
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    exact ContDiffAt.comp (g := rawLift w) (f := fun z : Vec n => (p.time, p.position, z))
      p.velocity hw hg

/-- Local maximum along a continuous curve through `p`. -/
theorem eventually_future_curve {w : KineticPoint n → ℝ} {p : KineticPoint n}
    (hmax : ∀ᶠ q in 𝓝 p, p.time ≤ q.time → w q ≤ w p)
    {α : Type} [TopologicalSpace α] {a : α} {c : α → KineticPoint n}
    (hc : Continuous c) (hca : c a = p) :
    ∀ᶠ x in 𝓝 a, p.time ≤ (c x).time → w (c x) ≤ w p := by
  have h : Tendsto c (𝓝 a) (𝓝 p) := by
    rw [← hca]
    exact hc.continuousAt.tendsto
  exact h.eventually hmax

/-- Pointwise sign of the viscous transported operator at a maximum over all nearby
points of no earlier time.  The point needs only the anisotropic slice regularity
and a positive semidefinite coefficient matrix. -/
theorem viscousTransportedOperator_nonpos_of_future_localMax
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} {ε : ℝ}
    {w : KineticPoint n → ℝ} {p : KineticPoint n}
    (hε : 0 ≤ ε)
    (hw : IsSliceRegularAt w p)
    (hmax : ∀ᶠ q in 𝓝 p, p.time ≤ q.time → w q ≤ w p)
    (hB : (B p.time p.position p.velocity).PosSemidef) :
    viscousTransportedOperator B b ε w p ≤ 0 := by
  have hymax : IsLocalMax (fun y => w ⟨p.time, y, p.velocity⟩) p.position := by
    have := eventually_future_curve hmax (a := p.position)
      (c := fun y => (⟨p.time, y, p.velocity⟩ : KineticPoint n))
      (KineticPoint.continuous_mk continuous_const continuous_id continuous_const) rfl
    filter_upwards [this] with y hy
    exact hy le_rfl
  have hzmax : IsLocalMax (fun z => w ⟨p.time, p.position, z⟩) p.velocity := by
    have := eventually_future_curve hmax (a := p.velocity)
      (c := fun z => (⟨p.time, p.position, z⟩ : KineticPoint n))
      (KineticPoint.continuous_mk continuous_const continuous_const continuous_id) rfl
    filter_upwards [this] with z hz
    exact hz le_rfl
  have htmax :=
    eventually_future_curve hmax (a := p.time)
      (c := fun t => (⟨t, p.position, p.velocity⟩ : KineticPoint n))
      (KineticPoint.continuous_mk continuous_id continuous_const continuous_const) rfl
  have htime : kineticTimeDerivative w p ≤ 0 :=
    deriv_nonpos_of_future_localMax (hw.time)
      htmax
  have hdiff : matrixContraction (B p.time p.position p.velocity) (diffusedHessian w p) ≤ 0 := by
    rw [diffusedHessian_eq_sliceHessian]
    exact matrixContraction_sliceHessian_nonpos_of_localMax
      hw.position hymax hB
  have hgrad : kineticVelocityGradient w p = 0 := by
    have h := classicalGradient_eq_zero_of_localMax
      (hw.velocity.differentiableAt (by norm_num)) hzmax
    exact h
  have hlap : ∑ i, kineticVelocityHessian w p i i ≤ 0 := by
    rw [kineticVelocityHessian_eq_sliceHessian]
    exact sum_diag_sliceHessian_nonpos_of_localMax hw.velocity hzmax
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply, hgrad]
  simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    fullKineticCoefficientAt_apply]
  have := mul_nonneg hε (neg_nonneg.mpr hlap)
  linarith

/-- Additivity of the classical gradient. -/
theorem classicalGradient_add {g h : Vec n → ℝ} {x : Vec n}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    classicalGradient (fun y => g y + h y) x =
      classicalGradient g x + classicalGradient h x := by
  ext i
  simp
  rw [fderiv_fun_add hg hh]
  rfl

/-- Homogeneity of the classical gradient. -/
theorem classicalGradient_const_mul {g : Vec n → ℝ} {x : Vec n} (c : ℝ)
    (hg : DifferentiableAt ℝ g x) :
    classicalGradient (fun y => c * g y) x = c • classicalGradient g x := by
  ext i
  simp
  rw [fderiv_const_mul hg]
  rfl

/-- Additivity of `sliceHessian` for `C²` functions. -/
theorem sliceHessian_add {g h : Vec n → ℝ} {x : Vec n}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    sliceHessian (fun y => g y + h y) x = sliceHessian g x + sliceHessian h x := by
  have hgh := hg.add hh
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  ext i j
  rw [sliceHessian_apply_eq_sndFDeriv hgh, Matrix.add_apply,
    sliceHessian_apply_eq_sndFDeriv hg, sliceHessian_apply_eq_sndFDeriv hh]
  have hev : fderiv ℝ (fun y => g y + h y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ g y + fderiv ℝ h y := by
    filter_upwards [hg.eventually (by norm_num), hh.eventually (by norm_num)] with y hgy hhy
    exact fderiv_add (hgy.differentiableAt (by norm_num)) (hhy.differentiableAt (by norm_num))
  rw [hev.fderiv_eq, fderiv_fun_add hdg hdh]
  rfl

/-- Homogeneity of `sliceHessian` for `C²` functions. -/
theorem sliceHessian_const_mul {g : Vec n → ℝ} {x : Vec n} (c : ℝ)
    (hg : ContDiffAt ℝ 2 g x) :
    sliceHessian (fun y => c * g y) x = c • sliceHessian g x := by
  have hcg : ContDiffAt ℝ 2 (fun y => c * g y) x := contDiffAt_const.mul hg
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  ext i j
  rw [sliceHessian_apply_eq_sndFDeriv hcg, Matrix.smul_apply,
    sliceHessian_apply_eq_sndFDeriv hg]
  have hev : fderiv ℝ (fun y => c * g y) =ᶠ[𝓝 x] fun y => c • fderiv ℝ g y := by
    filter_upwards [hg.eventually (by norm_num)] with y hgy
    exact fderiv_const_mul (hgy.differentiableAt (by norm_num)) c
  rw [hev.fderiv_eq, fderiv_fun_const_smul hdg]
  simp

/-- Slice regularity is preserved by sums. -/
theorem IsSliceRegularAt.add {u v : KineticPoint n → ℝ} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) (hv : IsSliceRegularAt v p) :
    IsSliceRegularAt (fun q => u q + v q) p :=
  ⟨hu.time.add hv.time, hu.position.add hv.position, hu.velocity.add hv.velocity⟩

/-- Slice regularity is preserved by constant multiples. -/
theorem IsSliceRegularAt.const_mul {u : KineticPoint n → ℝ} {p : KineticPoint n}
    (c : ℝ) (hu : IsSliceRegularAt u p) :
    IsSliceRegularAt (fun q => c * u q) p :=
  ⟨hu.time.const_mul c, contDiffAt_const.mul hu.position, contDiffAt_const.mul hu.velocity⟩

/-- Slice regularity is preserved by differences. -/
theorem IsSliceRegularAt.sub {u v : KineticPoint n → ℝ} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) (hv : IsSliceRegularAt v p) :
    IsSliceRegularAt (fun q => u q - v q) p :=
  ⟨hu.time.sub hv.time, hu.position.sub hv.position, hu.velocity.sub hv.velocity⟩

/-- Slice regularity is preserved by negation. -/
theorem IsSliceRegularAt.neg {u : KineticPoint n → ℝ} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) : IsSliceRegularAt (fun q => -u q) p :=
  ⟨hu.time.neg, hu.position.neg, hu.velocity.neg⟩

/-- Constants are slice regular. -/
theorem IsSliceRegularAt.const (c : ℝ) (p : KineticPoint n) :
    IsSliceRegularAt (fun _ => c) p :=
  ⟨differentiableAt_const c, contDiffAt_const, contDiffAt_const⟩

/-- Additivity of `L_ε` at a slice-regular point. -/
theorem viscousTransportedOperator_add {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} {ε : ℝ} {u v : KineticPoint n → ℝ} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) (hv : IsSliceRegularAt v p) :
    viscousTransportedOperator B b ε (fun q => u q + v q) p =
      viscousTransportedOperator B b ε u p + viscousTransportedOperator B b ε v p := by
  have ht : kineticTimeDerivative (fun q => u q + v q) p =
      kineticTimeDerivative u p + kineticTimeDerivative v p := by
    unfold kineticTimeDerivative
    exact deriv_fun_add hu.time hv.time
  have hpos : diffusedHessian (fun q => u q + v q) p =
      diffusedHessian u p + diffusedHessian v p := by
    simp only [diffusedHessian_eq_sliceHessian]
    exact sliceHessian_add hu.position hv.position
  have hvel : kineticVelocityGradient (fun q => u q + v q) p =
      kineticVelocityGradient u p + kineticVelocityGradient v p :=
    classicalGradient_add (hu.velocity.differentiableAt (by norm_num))
      (hv.velocity.differentiableAt (by norm_num))
  have hhess : kineticVelocityHessian (fun q => u q + v q) p =
      kineticVelocityHessian u p + kineticVelocityHessian v p := by
    simp only [kineticVelocityHessian_eq_sliceHessian]
    exact sliceHessian_add hu.velocity hv.velocity
  rw [viscousTransportedOperator_apply, viscousTransportedOperator_apply,
    viscousTransportedOperator_apply, transportedForwardOperator_apply,
    transportedForwardOperator_apply, transportedForwardOperator_apply, ht, hpos, hvel, hhess]
  simp only [matrixContraction_add_right, vecDot, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, Matrix.add_apply]
  ring

/-- Homogeneity of `L_ε` at a slice-regular point. -/
theorem viscousTransportedOperator_const_mul {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} {ε : ℝ} {u : KineticPoint n → ℝ} {p : KineticPoint n}
    (c : ℝ) (hu : IsSliceRegularAt u p) :
    viscousTransportedOperator B b ε (fun q => c * u q) p =
      c * viscousTransportedOperator B b ε u p := by
  have ht : kineticTimeDerivative (fun q => c * u q) p = c * kineticTimeDerivative u p := by
    unfold kineticTimeDerivative
    exact deriv_const_mul c hu.time
  have hpos : diffusedHessian (fun q => c * u q) p = c • diffusedHessian u p := by
    simp only [diffusedHessian_eq_sliceHessian]
    exact sliceHessian_const_mul c hu.position
  have hvel : kineticVelocityGradient (fun q => c * u q) p = c • kineticVelocityGradient u p :=
    classicalGradient_const_mul c (hu.velocity.differentiableAt (by norm_num))
  have hhess : kineticVelocityHessian (fun q => c * u q) p = c • kineticVelocityHessian u p := by
    simp only [kineticVelocityHessian_eq_sliceHessian]
    exact sliceHessian_const_mul c hu.velocity
  rw [viscousTransportedOperator_apply, viscousTransportedOperator_apply,
    transportedForwardOperator_apply, transportedForwardOperator_apply, ht, hpos, hvel, hhess]
  simp only [matrixContraction_smul_right, vecDot, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply]
  have hs : ∑ i, b p.position i * (c * kineticVelocityGradient u p i) =
      c * ∑ i, b p.position i * kineticVelocityGradient u p i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hs2 : ∑ i, c * kineticVelocityHessian u p i i =
      c * ∑ i, kineticVelocityHessian u p i i := (Finset.mul_sum _ _ _).symm
  rw [hs, hs2]
  ring
end

end

section
variable {n : ℕ}

/-- Maximum principle on a compact region, strict version. -/
theorem le_zero_of_strict_viscous_compact {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} {ε : ℝ} {K D : Set (KineticPoint n)}
    {w : KineticPoint n → ℝ} (hε : 0 ≤ ε) (hKc : IsCompact K)
    (hwc : ContinuousOn w K)
    (hfut : ∀ p ∈ D, ∀ᶠ q in 𝓝 p, p.time ≤ q.time → q ∈ K)
    (hreg : ∀ p ∈ D, IsSliceRegularAt w p)
    (hB : ∀ p ∈ D, (B p.time p.position p.velocity).PosSemidef)
    (hpos : ∀ p ∈ D, 0 < viscousTransportedOperator B b ε w p)
    (hbdry : ∀ p ∈ K, p ∉ D → w p ≤ 0) :
    ∀ p ∈ K, w p ≤ 0 := by
  intro p₀ hp₀
  by_contra hneg'
  have hneg := not_le.mp hneg'
  obtain ⟨p, hpK, hpmax⟩ := hKc.exists_isMaxOn ⟨p₀, hp₀⟩ hwc
  have hwp := lt_of_lt_of_le hneg (hpmax hp₀)
  have hpD : p ∈ D := by
    by_contra h
    exact absurd (hbdry p hpK h) (not_le.mpr hwp)
  have hmax : ∀ᶠ q in 𝓝 p, p.time ≤ q.time → w q ≤ w p := by
    filter_upwards [hfut p hpD] with q hq hqt using hpmax (hq hqt)
  exact absurd
    (viscousTransportedOperator_nonpos_of_future_localMax hε (hreg p hpD) hmax (hB p hpD))
    (not_le.mpr (hpos p hpD))

/-- The time coordinate has `L_ε (σ - T) = 1`. -/
theorem viscousTransportedOperator_time_sub (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (ε T : ℝ) (p : KineticPoint n) :
    viscousTransportedOperator B b ε (fun q => q.time - T) p = 1 := by
  have hh : ∀ x : Vec n, sliceHessian (fun _ : Vec n => p.time - T) x = 0 := by
    intro x
    have hz : (fun y : Vec n => classicalGradient (fun _ : Vec n => p.time - T) y) =
        fun _ => (0 : Vec n) := by
      funext y
      ext i
      simp [classicalGradient]
    ext i j
    simp only [sliceHessian, hz]
    simp
  have hg : kineticVelocityGradient (fun q : KineticPoint n => q.time - T) p = 0 := by
    ext i
    simp [kineticVelocityGradient, classicalGradient]
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply]
  have h1 : kineticTimeDerivative (fun q : KineticPoint n => q.time - T) p = 1 := by
    unfold kineticTimeDerivative
    simp
  have h2 : diffusedHessian (fun q : KineticPoint n => q.time - T) p = 0 := by
    rw [diffusedHessian_eq_sliceHessian]
    exact hh _
  have h3 : kineticVelocityHessian (fun q : KineticPoint n => q.time - T) p = 0 := by
    rw [kineticVelocityHessian_eq_sliceHessian]
    exact hh _
  rw [h1, h2, h3, hg]
  simp [vecDot]

/-- The time coordinate `σ - T` is slice regular everywhere. -/
theorem isSliceRegularAt_time_sub (T : ℝ) (p : KineticPoint n) :
    IsSliceRegularAt (fun q : KineticPoint n => q.time - T) p :=
  ⟨differentiableAt_id.sub_const T,
    (show ContDiffAt ℝ 2 (fun _ : Vec n => p.time - T) p.position from contDiffAt_const),
    (show ContDiffAt ℝ 2 (fun _ : Vec n => p.time - T) p.velocity from contDiffAt_const)⟩

/-- Maximum principle on a compact region for a subsolution `L_ε w ≥ 0`. -/
theorem le_zero_of_viscous_nonneg_compact {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} {ε : ℝ} {K D : Set (KineticPoint n)}
    {w : KineticPoint n → ℝ} {T : ℝ} (hε : 0 ≤ ε) (hKc : IsCompact K)
    (hKT : ∀ p ∈ K, p.time ≤ T) (hwc : ContinuousOn w K)
    (hfut : ∀ p ∈ D, ∀ᶠ q in 𝓝 p, p.time ≤ q.time → q ∈ K)
    (hreg : ∀ p ∈ D, IsSliceRegularAt w p)
    (hB : ∀ p ∈ D, (B p.time p.position p.velocity).PosSemidef)
    (hsub : ∀ p ∈ D, 0 ≤ viscousTransportedOperator B b ε w p)
    (hbdry : ∀ p ∈ K, p ∉ D → w p ≤ 0) :
    ∀ p ∈ K, w p ≤ 0 := by
  have hcontT : Continuous (fun q : KineticPoint n => q.time - T) :=
    continuous_time.sub continuous_const
  have hregT := isSliceRegularAt_time_sub (n := n) T
  have key : ∀ δ : ℝ, 0 < δ → ∀ p ∈ K, w p + δ * (p.time - T) ≤ 0 := by
    intro δ hδ
    refine le_zero_of_strict_viscous_compact (B := B) (b := b) (ε := ε) (K := K) (D := D)
      (w := fun q => w q + δ * (q.time - T)) hε hKc ?_ hfut ?_ hB ?_ ?_
    · exact hwc.add ((continuous_const.mul hcontT).continuousOn)
    · intro p hp
      exact (hreg p hp).add ((hregT p).const_mul δ)
    · intro p hp
      rw [viscousTransportedOperator_add (hreg p hp) ((hregT p).const_mul δ),
        viscousTransportedOperator_const_mul δ (hregT p),
        viscousTransportedOperator_time_sub]
      have := hsub p hp
      linarith
    · intro p hp hpD
      have h1 := hbdry p hp hpD
      have h2 :=
        mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr (hKT p hp))
      linarith
  intro p hp
  by_contra hneg'
  have hneg := not_le.mp hneg'
  have hTp := sub_nonneg.mpr (hKT p hp)
  have hδ : 0 < w p / (2 * (T - p.time + 1)) := by positivity
  have := key _ hδ p hp
  have hden : 0 < 2 * (T - p.time + 1) := by positivity
  have hmul : w p / (2 * (T - p.time + 1)) * (p.time - T) =
      -(w p * (T - p.time) / (2 * (T - p.time + 1))) := by
    field_simp
    ring
  rw [hmul] at this
  have hfrac : w p * (T - p.time) / (2 * (T - p.time + 1)) < w p := by
    rw [div_lt_iff₀ hden]
    nlinarith
  linarith

end

end HypoellipticAleksandrov.KineticAleksandrov
