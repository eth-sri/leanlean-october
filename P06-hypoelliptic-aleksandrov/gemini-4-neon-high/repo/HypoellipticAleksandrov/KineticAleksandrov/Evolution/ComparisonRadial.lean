module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
public import HypoellipticAleksandrov.KineticAleksandrov.MovingKernel
public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Real
open Matrix
open Filter HypoellipticAleksandrov Set
open scoped Topology

section
variable {n : ℕ}

/-- The squared Euclidean size `|y|² + |z|²` of the spatial coordinates of a kinetic
point. -/
def radialSq (p : KineticPoint n) : ℝ :=
  vecNormSq p.position + vecNormSq p.velocity

/-- The closed moving slab `{a ≤ σ ≤ b, y ∈ closure (γ(σ) + Ω)}` (all `z`). -/
def movingClosedSlab (Ω : Set (Vec n)) (γ : ℝ → Vec n) (a b : ℝ) :
    Set (KineticPoint n) :=
  {p | a ≤ p.time ∧ p.time ≤ b ∧ p.position ∈ closure (movingDomain Ω γ p.time)}

/-- The active part `{a ≤ σ < b, y ∈ γ(σ) + Ω}` of the moving slab. -/
def movingActiveSlab (Ω : Set (Vec n)) (γ : ℝ → Vec n) (a b : ℝ) :
    Set (KineticPoint n) :=
  {p | a ≤ p.time ∧ p.time < b ∧ p.position ∈ movingDomain Ω γ p.time}

/-- A point of the closed moving cylinder lies in `movingClosedSlab` exactly when its
position is in the closure of the moving domain. -/
theorem mem_closure_movingDomain_iff {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {σ : ℝ} {y : Vec n} :
    y ∈ closure (movingDomain Ω γ σ) ↔ y - γ σ ∈ closure Ω := by
  have h : movingDomain Ω γ σ = (Homeomorph.subRight (γ σ)) ⁻¹' Ω := by
    rw [movingDomain, ← preimage_subRight_eq_translateSet]
    rfl
  rw [h, ← Homeomorph.preimage_closure]
  rfl

/-- Membership in the moving domain. -/
theorem mem_movingDomain_iff {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {σ : ℝ} {y : Vec n} : y ∈ movingDomain Ω γ σ ↔ y - γ σ ∈ Ω :=
  mem_translateSet_iff_sub_mem

/-- The set of kinetic points whose position lies in the moving domain is open. -/
theorem isOpen_setOf_mem_movingDomain {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) :
    IsOpen {p : KineticPoint n | p.position ∈ movingDomain Ω γ p.time} := by
  have hc :=
    continuous_position.sub (hγ.comp continuous_time)
  have := hΩ.preimage hc
  convert this using 1
  ext p
  exact mem_movingDomain_iff

/-- The set of kinetic points whose position lies in the closure of the moving domain
is closed. -/
theorem isClosed_setOf_mem_closure_movingDomain {Ω : Set (Vec n)}
    {γ : ℝ → Vec n} (hγ : Continuous γ) :
    IsClosed {p : KineticPoint n | p.position ∈ closure (movingDomain Ω γ p.time)} := by
  have hc :=
    continuous_position.sub (hγ.comp continuous_time)
  have := (isClosed_closure (s := Ω)).preimage hc
  convert this using 1
  ext p
  exact mem_closure_movingDomain_iff

/-- Continuity of `|y|² + |z|²`. -/
theorem continuous_radialSq : Continuous (@radialSq n) := by
  unfold radialSq vecNormSq vecDot
  have h1 : Continuous (@KineticPoint.position n) := continuous_position
  have h2 : Continuous (@KineticPoint.velocity n) := continuous_velocity
  fun_prop

/-- A closed set of kinetic points with bounded times has compact bounded truncations. -/
theorem isCompact_inter_radialSq {K : Set (KineticPoint n)} (hK : IsClosed K)
    {a b : ℝ} (hKt : ∀ p ∈ K, a ≤ p.time ∧ p.time ≤ b) (R : ℝ) :
    IsCompact (K ∩ {p | radialSq p ≤ R ^ 2}) := by
  let Kbig : Set (KineticPoint n) :=
    KineticPoint.homeomorphProd n ⁻¹'
      (Icc a b ×ˢ (Metric.closedBall (0 : Vec n) |R| ×ˢ Metric.closedBall (0 : Vec n) |R|))
  have hKbig : IsCompact Kbig :=
    (KineticPoint.homeomorphProd n).isCompact_preimage.mpr
      (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hclosed : IsClosed (K ∩ {p | radialSq p ≤ R ^ 2}) :=
    hK.inter (isClosed_le continuous_radialSq continuous_const)
  refine hKbig.of_isClosed_subset hclosed ?_
  intro p hp
  obtain ⟨hpK, hr⟩ := hp
  obtain ⟨hat, htb⟩ := hKt p hpK
  have hbound : ∀ x : Vec n, vecNormSq x ≤ R ^ 2 →
      x ∈ Metric.closedBall (0 : Vec n) |R| := by
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
    intro i
    rw [norm_eq_abs]
    have hi := sq_apply_le_vecNormSq x i
    exact abs_le_of_sq_le_sq (by rw [sq_abs]; exact hi.trans hx) (abs_nonneg R)
  have hr' : radialSq p ≤ R ^ 2 := hr
  have hpos := vecNormSq_nonneg p.position
  have hvel := vecNormSq_nonneg p.velocity
  refine ⟨⟨hat, htb⟩, hbound p.position ?_, hbound p.velocity ?_⟩
  · unfold radialSq at hr'; linarith
  · unfold radialSq at hr'; linarith

/-- The closed moving slab is closed. -/
theorem isClosed_movingClosedSlab {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (hγ : Continuous γ) (a b : ℝ) : IsClosed (movingClosedSlab Ω γ a b) := by
  have h1 : IsClosed {p : KineticPoint n | a ≤ p.time} :=
    isClosed_le continuous_const continuous_time
  have h2 : IsClosed {p : KineticPoint n | p.time ≤ b} :=
    isClosed_le continuous_time continuous_const
  have h3 := isClosed_setOf_mem_closure_movingDomain (Ω := Ω) (n := n) hγ
  have := (h1.inter h2).inter h3
  convert this using 1
  ext p
  simp only [movingClosedSlab, mem_inter_iff, mem_ofPred_eq]
  tauto

/-- Bounded truncations of the closed moving slab are compact. -/
theorem isCompact_movingClosedSlab_inter {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (hγ : Continuous γ) (a b R : ℝ) :
    IsCompact (movingClosedSlab Ω γ a b ∩ {p | radialSq p ≤ R ^ 2}) :=
  isCompact_inter_radialSq (isClosed_movingClosedSlab hγ a b) (fun _ hp => ⟨hp.1, hp.2.1⟩) R

/-- The active part of the moving slab has the one-sided neighbourhood property. -/
theorem eventually_future_mem_movingClosedSlab {Ω : Set (Vec n)}
    (hΩ : IsOpen Ω) {γ : ℝ → Vec n} (hγ : Continuous γ) {a b : ℝ} {p : KineticPoint n}
    (hp : p ∈ movingActiveSlab Ω γ a b) :
    ∀ᶠ q in 𝓝 p, p.time ≤ q.time → q ∈ movingClosedSlab Ω γ a b := by
  obtain ⟨hat, htb, hpm⟩ := hp
  have h1 :=
    (isOpen_setOf_mem_movingDomain hΩ hγ).mem_nhds hpm
  have h2 :=
    (isOpen_lt continuous_time continuous_const).mem_nhds htb
  filter_upwards [h1, h2] with q hq1 hq2 hqt
  exact ⟨hat.trans hqt, hq2.le, subset_closure hq1⟩

/-- A point of the closed moving slab that is not in the active part lies on the
terminal face or the lateral frontier. -/
theorem mem_boundary_of_movingClosedSlab {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} {a b : ℝ} {p : KineticPoint n}
    (hp : p ∈ movingClosedSlab Ω γ a b) (hnot : p ∉ movingActiveSlab Ω γ a b) :
    p.time = b ∨ p.position ∈ frontier (movingDomain Ω γ p.time) := by
  obtain ⟨hat, htb, hpc⟩ := hp
  by_cases h1 : p.time < b
  · by_cases h2 : p.position ∈ movingDomain Ω γ p.time
    · exact absurd ⟨hat, h1, h2⟩ hnot
    · right
      rw [(isOpen_movingDomain hΩ p.time).frontier_eq]
      exact ⟨hpc, h2⟩
  · left
    exact le_antisymm htb (not_lt.mp h1)

/-- The active part of a bounded truncation has the one-sided neighbourhood property:
every nearby point of no earlier time still lies in the truncated closed slab. -/
theorem eventually_future_mem_truncated {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {a b R : ℝ} {p : KineticPoint n}
    (hp : p ∈ movingActiveSlab Ω γ a b ∩ {q | radialSq q < R ^ 2}) :
    ∀ᶠ q in 𝓝 p, p.time ≤ q.time →
      q ∈ movingClosedSlab Ω γ a b ∩ {q | radialSq q ≤ R ^ 2} := by
  obtain ⟨⟨hat, htb, hpm⟩, hr⟩ := hp
  have h1 :=
    (isOpen_setOf_mem_movingDomain hΩ hγ).mem_nhds hpm
  have h2 :=
    (isOpen_lt continuous_time continuous_const).mem_nhds htb
  have h3 :=
    (isOpen_lt continuous_radialSq continuous_const).mem_nhds hr
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3 hqt
  exact ⟨⟨hat.trans hqt, hq2.le, subset_closure hq1⟩, hq3.le⟩

/-- A point of the truncated closed slab that is not in the active part lies on the
terminal face, the lateral frontier, or the artificial radial boundary. -/
theorem mem_boundary_of_truncated {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} {a b R : ℝ} {p : KineticPoint n}
    (hp : p ∈ movingClosedSlab Ω γ a b ∩ {q | radialSq q ≤ R ^ 2})
    (hnot : p ∉ movingActiveSlab Ω γ a b ∩ {q | radialSq q < R ^ 2}) :
    p.time = b ∨ p.position ∈ frontier (movingDomain Ω γ p.time) ∨ radialSq p = R ^ 2 := by
  obtain ⟨⟨hat, htb, hpc⟩, hr⟩ := hp
  by_cases h1 : p.time < b
  · by_cases h2 : p.position ∈ movingDomain Ω γ p.time
    · right; right
      by_contra h3
      exact hnot ⟨⟨hat, h1, h2⟩, lt_of_le_of_ne hr h3⟩
    · right; left
      have hopen : IsOpen (movingDomain Ω γ p.time) :=
        isOpen_movingDomain hΩ p.time
      rw [hopen.frontier_eq]
      exact ⟨hpc, h2⟩
  · left
    exact le_antisymm htb (not_lt.mp h1)

/-- Membership in the moving ball: the centre of the ball at time `σ` is `γ σ + c`. -/
theorem mem_movingDomain_euclideanBall_iff {c : Vec n} {r₀ : ℝ}
    {γ : ℝ → Vec n} {σ : ℝ} {y : Vec n} :
    y ∈ movingDomain (euclideanBall c r₀) γ σ ↔
      vecNormSq (y - (γ σ + c)) < r₀ ^ 2 := by
  rw [mem_movingDomain_iff]
  change vecNormSq (y - γ σ - c) < r₀ ^ 2 ↔ _
  rw [sub_sub]

/-- Points of the closure of the moving ball have squared distance at most `r₀²`. -/
theorem vecNormSq_le_of_mem_closure_movingDomain {c : Vec n} {r₀ : ℝ}
    {γ : ℝ → Vec n} {σ : ℝ} {y : Vec n}
    (hy : y ∈ closure (movingDomain (euclideanBall c r₀) γ σ)) :
    vecNormSq (y - (γ σ + c)) ≤ r₀ ^ 2 := by
  have hcl : IsClosed {y : Vec n | vecNormSq (y - (γ σ + c)) ≤ r₀ ^ 2} := by
    have hc : Continuous (fun y : Vec n => vecNormSq (y - (γ σ + c))) := by
      have : (fun y : Vec n => vecNormSq (y - (γ σ + c))) =
          fun y => ∑ i, (y i - (γ σ + c) i) ^ 2 := by
        funext y
        rw [vecNormSq_eq_sum_sq]
        rfl
      rw [this]
      fun_prop
    exact isClosed_le hc continuous_const
  have hsub : movingDomain (euclideanBall c r₀) γ σ ⊆
      {y : Vec n | vecNormSq (y - (γ σ + c)) ≤ r₀ ^ 2} := by
    intro y hy
    exact (mem_movingDomain_euclideanBall_iff.mp hy).le
  exact closure_minimal hsub hcl hy

/-- Frontier points of the moving ball lie on the sphere. -/
theorem vecNormSq_eq_of_mem_frontier_movingDomain {c : Vec n} {r₀ : ℝ}
    {γ : ℝ → Vec n} {σ : ℝ} {y : Vec n}
    (hy : y ∈ frontier (movingDomain (euclideanBall c r₀) γ σ)) :
    vecNormSq (y - (γ σ + c)) = r₀ ^ 2 := by
  have hopen : IsOpen (movingDomain (euclideanBall c r₀) γ σ) :=
    isOpen_movingDomain (isOpen_euclideanBall c r₀) σ
  rw [hopen.frontier_eq] at hy
  have h1 := vecNormSq_le_of_mem_closure_movingDomain hy.1
  have h2 : ¬ vecNormSq (y - (γ σ + c)) < r₀ ^ 2 := fun h =>
    hy.2 (mem_movingDomain_euclideanBall_iff.mpr h)
  exact le_antisymm h1 (not_lt.mp h2)

/-- A Euclidean-Lipschitz curve has derivative of Euclidean norm at most the Lipschitz
constant. -/
theorem vecEuclideanNorm_le_of_hasDerivAt_lipschitz {γ : ℝ → Vec n}
    {γ' : Vec n} {σ Lγ : ℝ} (hLγ : 0 ≤ Lγ) (hγ : HasDerivAt γ γ' σ)
    (hL : ∀ s t, vecEuclideanNorm (γ s - γ t) ≤ Lγ * |s - t|) :
    vecEuclideanNorm γ' ≤ Lγ := by
  have hφ : HasDerivAt (fun x => vecDot γ' (γ x)) (vecDot γ' γ') σ := by
    unfold vecDot
    exact HasDerivAt.fun_sum (fun i _ => ((hasDerivAt_pi.1 hγ) i).const_mul (γ' i))
  have hlip : ∀ᶠ x in 𝓝 σ, ‖vecDot γ' (γ x) - vecDot γ' (γ σ)‖ ≤
      (vecEuclideanNorm γ' * Lγ) * ‖x - σ‖ := by
    refine Eventually.of_forall (fun x => ?_)
    have h1 : vecDot γ' (γ x) - vecDot γ' (γ σ) = vecDot γ' (γ x - γ σ) := by
      unfold vecDot
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by simp [mul_sub])
    rw [h1, norm_eq_abs, norm_eq_abs]
    calc |vecDot γ' (γ x - γ σ)| ≤
          vecEuclideanNorm γ' * vecEuclideanNorm (γ x - γ σ) :=
            abs_vecDot_le_vecEuclideanNorm_mul _ _
      _ ≤ vecEuclideanNorm γ' * (Lγ * |x - σ|) :=
            mul_le_mul_of_nonneg_left (hL x σ) (vecEuclideanNorm_nonneg _)
      _ = (vecEuclideanNorm γ' * Lγ) * |x - σ| := by ring
  have hbound := hφ.le_of_lip' (mul_nonneg (vecEuclideanNorm_nonneg _) hLγ) hlip
  rw [norm_eq_abs] at hbound
  have hsq : vecDot γ' γ' = vecEuclideanNorm γ' ^ 2 := by
    rw [vecEuclideanNorm_sq]
    rfl
  rw [hsq, abs_of_nonneg (sq_nonneg _)] at hbound
  by_cases h0 : vecEuclideanNorm γ' = 0
  · rw [h0]; exact hLγ
  · have hpos : 0 < vecEuclideanNorm γ' :=
      lt_of_le_of_ne (vecEuclideanNorm_nonneg _) (Ne.symm h0)
    nlinarith

end

/-- A continuous piecewise `C¹` curve is differentiable at the interior points of the
pieces of a partition of a compact interval. -/
theorem exists_partition_differentiableAt {n : ℕ} {γ : ℝ → Vec n}
    (hγ : IsContinuousPiecewiseC1 γ) {a b : ℝ} (hab : a < b) :
    ∃ N : ℕ, ∃ t : Fin (N + 2) → ℝ, StrictMono t ∧ t 0 = a ∧ t (Fin.last (N + 1)) = b ∧
      ∀ i : Fin (N + 1), ∀ σ ∈ Ioo (t i.castSucc) (t i.succ), DifferentiableAt ℝ γ σ := by
  obtain ⟨N, t, ht, h0, hl, hpiece⟩ := hγ.2 a b hab
  refine ⟨N, t, ht, h0, hl, fun i σ hσ => ?_⟩
  have h1 : DifferentiableOn ℝ γ (Icc (t i.castSucc) (t i.succ)) :=
    (hpiece i).differentiableOn (by norm_num)
  exact h1.differentiableAt (Icc_mem_nhds hσ.1 hσ.2)

section
variable {n : ℕ}

/-- The squared distance to a fixed centre has the expected derivative. -/
theorem hasFDerivAt_vecNormSq_sub (m x : Vec n) :
    HasFDerivAt (fun y : Vec n => vecNormSq (y - m))
      (∑ i, (2 * (x i - m i)) • (ContinuousLinearMap.proj i : Vec n →L[ℝ] ℝ)) x := by
  have hfun : (fun y : Vec n => vecNormSq (y - m)) =
      fun y => ∑ i, (y i - m i) ^ 2 := by
    funext y
    rw [vecNormSq_eq_sum_sq]
    rfl
  rw [hfun]
  apply HasFDerivAt.fun_sum
  intro i _
  have h1 : HasFDerivAt (fun y : Vec n => y i - m i)
      (ContinuousLinearMap.proj i : Vec n →L[ℝ] ℝ) x :=
    (hasFDerivAt_apply i x).sub_const (m i)
  have h2 := h1.pow 2
  convert h2 using 1
  simp

/-- Evaluation of the derivative of the squared distance on a basis vector. -/
theorem normSqGradCLM_apply_basisVec (m x : Vec n) (i : Fin n) :
    (∑ k, (2 * (x k - m k)) • (ContinuousLinearMap.proj k : Vec n →L[ℝ] ℝ))
      (basisVec i) = 2 * (x i - m i) := by
  simp [basisVec_apply]

/-- Gradient of a function of the squared distance. -/
theorem classicalGradient_comp_vecNormSq_sub {Ψ : ℝ → ℝ} {m x : Vec n}
    (hΨ : DifferentiableAt ℝ Ψ (vecNormSq (x - m))) :
    classicalGradient (fun y => Ψ (vecNormSq (y - m))) x =
      fun i => 2 * deriv Ψ (vecNormSq (x - m)) * (x i - m i) := by
  have h : HasFDerivAt (fun y => Ψ (vecNormSq (y - m)))
      (deriv Ψ (vecNormSq (x - m)) • (∑ i, (2 * (x i - m i)) •
        (ContinuousLinearMap.proj i : Vec n →L[ℝ] ℝ))) x :=
    hΨ.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_vecNormSq_sub m x)
  ext i
  rw [classicalGradient_apply, h.fderiv]
  simp only [_root_.smul_apply, normSqGradCLM_apply_basisVec, smul_eq_mul]
  ring

/-- Hessian of a function of the squared distance. -/
theorem sliceHessian_comp_vecNormSq_sub {Ψ : ℝ → ℝ} {m x : Vec n}
    (hΨ : ContDiffAt ℝ 2 Ψ (vecNormSq (x - m))) (i j : Fin n) :
    sliceHessian (fun y => Ψ (vecNormSq (y - m))) x i j =
      4 * deriv (deriv Ψ) (vecNormSq (x - m)) * (x i - m i) * (x j - m j) +
        (if i = j then 2 * deriv Ψ (vecNormSq (x - m)) else 0) := by
  set S : Vec n → ℝ := fun y => vecNormSq (y - m) with hS
  have hSc : Continuous S := by
    have : S = fun y => ∑ i, (y i - m i) ^ 2 := by
      funext y
      simp only [hS]
      rw [vecNormSq_eq_sum_sq]
      rfl
    rw [this]
    fun_prop
  have hSd :=
    hasFDerivAt_vecNormSq_sub m x
  have hΨev : ∀ᶠ s in 𝓝 (S x), ContDiffAt ℝ 2 Ψ s := hΨ.eventually (by norm_num)
  have hev := hSc.continuousAt.eventually hΨev
  have hΨ2 : HasDerivAt (deriv Ψ) (deriv (deriv Ψ) (S x)) (S x) := by
    have h1 : ContDiffAt ℝ 1 (fun s => fderiv ℝ Ψ s 1) (S x) :=
      (hΨ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact (h1.differentiableAt (by norm_num)).hasDerivAt
  have hgrad : (fun y => classicalGradient (fun y => Ψ (S y)) y) =ᶠ[𝓝 x]
      fun y => fun k => 2 * deriv Ψ (S y) * (y k - m k) := by
    filter_upwards [hev] with y hy
    exact classicalGradient_comp_vecNormSq_sub (hy.differentiableAt (by norm_num))
  have hfj : ∀ k : Fin n, ∃ L : Vec n →L[ℝ] ℝ,
      HasFDerivAt (fun y : Vec n => 2 * deriv Ψ (S y) * (y k - m k)) L x ∧
        ∀ i : Fin n, L (basisVec i) =
          4 * deriv (deriv Ψ) (S x) * (x i - m i) * (x k - m k) +
            (if i = k then 2 * deriv Ψ (S x) else 0) := by
    intro k
    have h1 := hΨ2.comp_hasFDerivAt x hSd
    have h2 : HasFDerivAt (fun y : Vec n => y k - m k)
        (ContinuousLinearMap.proj k : Vec n →L[ℝ] ℝ) x :=
      (hasFDerivAt_apply k x).sub_const (m k)
    have h3 := (h1.const_mul 2).mul h2
    refine ⟨_, h3, ?_⟩
    intro i
    simp
    by_cases h : i = k
    · subst h; simp; ring
    · have h' : k ≠ i := fun e => h e.symm
      simp [h, h']; ring
  choose L hL hLe using hfj
  have hdiff : ∀ k : Fin n, DifferentiableAt ℝ
      (fun y : Vec n => 2 * deriv Ψ (S y) * (y k - m k)) x :=
    fun k => (hL k).differentiableAt
  unfold sliceHessian
  rw [hgrad.fderiv_eq, fderiv_pi hdiff]
  simp
  rw [(hL j).fderiv, hLe j i]

/-- Contraction of a matrix with the Hessian of a function of the squared distance. -/
theorem matrixContraction_sliceHessian_comp_vecNormSq_sub {Ψ : ℝ → ℝ}
    {m x : Vec n} (hΨ : ContDiffAt ℝ 2 Ψ (vecNormSq (x - m))) (A : Mat n) :
    matrixContraction A (sliceHessian (fun y => Ψ (vecNormSq (y - m))) x) =
      4 * deriv (deriv Ψ) (vecNormSq (x - m)) * dotProduct (x - m) (A.mulVec (x - m)) +
        2 * deriv Ψ (vecNormSq (x - m)) * A.trace := by
  unfold matrixContraction
  simp_rw [sliceHessian_comp_vecNormSq_sub hΨ]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [dotProduct, mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  · simp only [trace, diag, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl (fun i _ => by ring : ∀ i ∈ Finset.univ,
      A i i * (2 * deriv Ψ (vecNormSq (x - m))) =
        2 * deriv Ψ (vecNormSq (x - m)) * A i i)]
    rw [← Finset.mul_sum]

/-- The Laplacian of a function of the squared distance. -/
theorem sum_diag_sliceHessian_comp_vecNormSq_sub {Ψ : ℝ → ℝ} {m x : Vec n}
    (hΨ : ContDiffAt ℝ 2 Ψ (vecNormSq (x - m))) :
    ∑ i, sliceHessian (fun y => Ψ (vecNormSq (y - m))) x i i =
      4 * deriv (deriv Ψ) (vecNormSq (x - m)) * vecNormSq (x - m) +
        2 * n * deriv Ψ (vecNormSq (x - m)) := by
  simp_rw [sliceHessian_comp_vecNormSq_sub hΨ]
  simp only [ite_true, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [vecNormSq_eq_sum_sq, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.sub_apply]
    ring
  · ring

/-- Time derivative of a function of the squared distance to a moving centre. -/
theorem hasDerivAt_comp_vecNormSq_sub_moving {Ψ : ℝ → ℝ} {m : ℝ → Vec n}
    {m' : Vec n} {σ : ℝ} (y : Vec n) (hm : HasDerivAt m m' σ)
    (hΨ : DifferentiableAt ℝ Ψ (vecNormSq (y - m σ))) :
    HasDerivAt (fun t => Ψ (vecNormSq (y - m t)))
      (deriv Ψ (vecNormSq (y - m σ)) * (-2 * ∑ i, (y i - m σ i) * m' i)) σ := by
  have hi : ∀ i : Fin n, HasDerivAt (fun t => (y i - m t i) ^ 2)
      (2 * (y i - m σ i) * (-(m' i))) σ := by
    intro i
    have h1 := (hasDerivAt_pi.1 hm) i
    have h2 := (h1.const_sub (y i)).pow 2
    convert h2 using 1
    norm_num
  have hsum : HasDerivAt (fun t => vecNormSq (y - m t))
      (∑ i, 2 * (y i - m σ i) * (-(m' i))) σ := by
    have hfun : (fun t => vecNormSq (y - m t)) = fun t => ∑ i, (y i - m t i) ^ 2 := by
      funext t
      rw [vecNormSq_eq_sum_sq]
      rfl
    rw [hfun]
    exact HasDerivAt.fun_sum (fun i _ => hi i)
  have h :=
    hΨ.hasDerivAt.comp σ hsum
  have e : (-2 * ∑ i, (y i - m σ i) * m' i) = ∑ i, 2 * (y i - m σ i) * -m' i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rwa [e]

end

end HypoellipticAleksandrov.KineticAleksandrov
