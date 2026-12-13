module

public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.ParabolicDuhamelSliceWeak
public import HypoellipticAleksandrov.Parabolic.Dirichlet.HilbertWeakSequentialCompactnessCLM
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Lattice

/-! # Smoothness and locality of regularized adjoint tests -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

open HypoellipticAleksandrov Set

section
variable {n : ℕ} {B : FullKineticCoefficient n}

/-- The regularized adjoint of a smooth compact test is smooth. -/
theorem contDiff_regularizedAdjoint
    {b} (hB : IsSmoothFullKineticCoefficient B)
    (hb : IsSmoothDrift b) {ψ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) ε :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedAdjoint B b ε ψ) :=
      (Occupation.contDiff_transportedAdjoint hB hb hψ).add
        (contDiff_const.mul (ContDiff.sum fun l _ =>
          contDiff_fderiv_apply (contDiff_fderiv_apply hψ (basisZ l)) (basisZ l)))

/-- The regularized adjoint vanishes outside the original test support. -/
theorem regularizedAdjoint_eq_zero_of_notMem_tsupport {b} ε
    (ψ : EvolutionVec n → ℝ) {x} (hx : x ∉ tsupport ψ) :
    regularizedAdjoint B b ε ψ x = 0 := by
  simp [regularizedAdjoint, Occupation.transportedAdjoint_eq_zero_of_notMem_tsupport ψ hx,
    fun l => by
      apply image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ (fderiv ℝ ψ · (basisZ l)) y (basisZ l))
      intro h
      exact hx (tsupport_evolution_fderiv_apply ψ (basisZ l)
        (tsupport_evolution_fderiv_apply _ (basisZ l) h)),
    Finset.sum_const_zero, mul_zero, add_zero]

end

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov MeasureTheory

/-!
# Compact finiteness of the existing kinetic volume

The existing volume is the pushforward of product Lebesgue measure under the
coordinate homeomorphism. This supplies compact finiteness without changing it.
-/

/-- The existing coordinate topology on kinetic points is locally compact. -/
instance kineticPoint_locallyCompactSpace (n : ℕ) : LocallyCompactSpace (KineticPoint n) :=
  (KineticPoint.homeomorphProd n).locallyCompactSpace_iff.mpr inferInstance

/-- The existing, exactly normalized kinetic volume is finite on compact sets. -/
instance kineticVolume_isFiniteMeasureOnCompacts (n : ℕ) :
    IsFiniteMeasureOnCompacts (volume : Measure (KineticPoint n)) where
  lt_top_of_isCompact K hK := by
    change Measure.map (KineticPoint.equivProd n).symm volume K < ⊤
    rw [Measure.map_apply (KineticPoint.measurable_equivProd_symm n) hK.measurableSet]
    exact ((KineticPoint.homeomorphProd n).symm.isCompact_preimage.mpr hK).measure_lt_top

open Set Filter Evolution
open scoped Topology MatrixOrder

/-!
# The weak equation in the zero-viscosity limit

Compact adjoint tests and their regularizing remainders are integrable. Weak
convergence against both tests removes the viscosity term by multiplication
with its vanishing coefficient. No derivative convergence is asserted.
-/

/-- Bounded weak convergence removes the regularizing viscosity term. -/
theorem weak_transport_equation_of_vanishing_viscosity
    n (hn : 1 ≤ n) lam Lam m L_b
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
    Ω γ
    B b
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    τ ε (hε : ∀ j, 0 ≤ ε j)
    (hεlim : Tendsto ε atTop (nhds 0))
    (v : ℕ → KineticPoint n → ℝ) u
    C (hC : 0 ≤ C)
    (hv : ∀ j, IsKineticWeakRegularizedSolution B b (ε j)
      (evolutionPastOpenCylinder Ω γ τ) (v j) (fun _ => 0))
    (hb : ∀ j, ∀ᵐ p ∂volume.restrict (evolutionPastOpenCylinder Ω γ τ),
      |v j p| ≤ C)
    (hu : AEStronglyMeasurable u
      (volume.restrict (evolutionPastOpenCylinder Ω γ τ)))
    (hub : ∀ᵐ p ∂volume.restrict (evolutionPastOpenCylinder Ω γ τ), |u p| ≤ C)
    (hlim : ∀ ψ,
      IntegrableOn ψ (evolutionPastOpenCylinder Ω γ τ) volume →
        Tendsto (fun j => ∫ p in evolutionPastOpenCylinder Ω γ τ, v j p * ψ p)
          atTop (nhds (∫ p in evolutionPastOpenCylinder Ω γ τ, u p * ψ p))) :
    IsKineticWeakTransportedSolution B b
      (evolutionPastOpenCylinder Ω γ τ) u (fun _ => 0) := by
        let : SecondCountableTopology (KineticPoint n) :=
          (KineticPoint.homeomorphProd n).isEmbedding.secondCountableTopology
        refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
          ((memLp_top_of_bound hu C hub).locallyIntegrable le_top), ?_⟩
        intro ψ hψ hc hs
        let A := fun p =>
          regularizedAdjoint B b 0 ψ ((evolutionHomeomorph n).symm p)
        let D := fun p =>
          regularizedAdjoint B b 1 ψ ((evolutionHomeomorph n).symm p) - A p
        have htest e : IntegrableOn (fun p =>
            regularizedAdjoint B b e ψ ((evolutionHomeomorph n).symm p)) (evolutionPastOpenCylinder Ω γ τ) volume :=
              ((contDiff_regularizedAdjoint hB_smooth hb_smooth hψ e).continuous.comp
                (evolutionHomeomorph n).symm.continuous).integrable_of_hasCompactSupport
                ((HasCompactSupport.intro hc fun x hx => regularizedAdjoint_eq_zero_of_notMem_tsupport e ψ hx).comp_homeomorph (evolutionHomeomorph n).symm) |>.integrableOn
        have hA := htest 0
        have hD := (htest 1).sub hA
        have hprod j f (hf : IntegrableOn f (evolutionPastOpenCylinder Ω γ τ) volume) := by
          apply hf.bdd_mul (hv j).1.aestronglyMeasurable
          exact hb j
        have heq := tendsto_nhds_unique ((hlim A hA).add (hεlim.mul (hlim D hD))) (by
          simpa only [fun j => by
            have heq := (hv j).2 ψ hψ hc hs
            simp only [zero_mul, integral_zero] at heq
            have hid : (fun p => v j p * regularizedAdjoint B b (ε j) ψ
                ((evolutionHomeomorph n).symm p)) =
                (fun p => v j p * A p + ε j * (v j p * D p)) := by
              funext p
              dsimp [A, D, regularizedAdjoint]
              ring
            rw [hid, integral_add (hprod j A hA) ((hprod j D hD).const_mul (ε j)),
              integral_const_mul] at heq
            exact heq] using tendsto_const_nhds)
        simpa only [A, regularizedAdjoint, zero_mul, add_zero, integral_zero] using heq

open Topology

/-!
# Weak subsequences in separable real Hilbert spaces

The sequential Banach--Alaoglu theorem and the Riesz isometry give a subsequence
converging against every Hilbert-space test vector.
-/

open scoped NNReal ENNReal

/-!
# Bounded weak subsequences for finite measures

Weak Hilbert convergence preserves pointwise bounds by testing measurable sets.
Density of simple functions then gives convergence against all integrable tests.
-/

section
variable {α : Type*} [MeasurableSpace α]

section
variable {μ : Measure α}

private theorem integral_mul_toLp {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

private theorem pairing_lipschitz {f : α → ℝ} {C : ℝ≥0}
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, |f x| ≤ C) :
    LipschitzWith C (fun ψ : Lp ℝ 1 μ => ∫ x, f x * ψ x ∂μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro ψ φ
  have hψ :=
    (memLp_one_iff_integrable.mp (Lp.memLp ψ)).bdd_mul hf hb
  have hφ :=
    (memLp_one_iff_integrable.mp (Lp.memLp φ)).bdd_mul hf hb
  rw [dist_eq_norm, ← integral_sub hψ hφ, dist_eq_norm, L1.norm_eq_integral_norm,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae
  · exact (hψ.sub hφ).norm
  · exact ((memLp_one_iff_integrable.mp (Lp.memLp (ψ - φ))).norm).const_mul _
  filter_upwards [hb, Lp.coeFn_sub ψ φ] with x hx he
  rw [he, Pi.sub_apply, ← mul_sub, norm_mul]
  bound

private theorem extend_integral_tests [IsFiniteMeasure μ]
    (v : ℕ → α → ℝ) u C (hC : 0 ≤ C)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, |v j x| ≤ C)
    (hu : AEStronglyMeasurable u μ) (hub : ∀ᵐ x ∂μ, |u x| ≤ C)
    (ht : ∀ ψ, MemLp ψ 2 μ →
      Tendsto (fun j => ∫ x, v j x * ψ x ∂μ) atTop (nhds (∫ x, u x * ψ x ∂μ))) :
    ∀ ψ, Integrable ψ μ →
      Tendsto (fun j => ∫ x, v j x * ψ x ∂μ) atTop (nhds (∫ x, u x * ψ x ∂μ)) := by
  let K : ℝ≥0 := ⟨C, hC⟩
  let F j (ψ : Lp ℝ 1 μ) := ∫ x, v j x * ψ x ∂μ
  let G (ψ : Lp ℝ 1 μ) := ∫ x, u x * ψ x ∂μ
  have hG : LipschitzWith K G := pairing_lipschitz hu hub
  have hall : ∀ ψ : Lp ℝ 1 μ, Tendsto (F · ψ) atTop (nhds (G ψ)) := by
    intro ψ
    refine (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) (p := 1) (by simp)).induction_on ψ
        ((LipschitzWith.uniformEquicontinuous F K (fun j => pairing_lipschitz (hv j) (hb j))).equicontinuous.isClosed_setOfPred_tendsto
          hG.continuous) ?_
    intro f
    let φ : Lp ℝ 1 μ := f
    let s := Lp.simpleFunc.toSimpleFunc f
    have he := Lp.simpleFunc.toSimpleFunc_eq_toFun f
    have hvEq : ∀ j, (∫ x, v j x * s x ∂μ) = F j φ := by
      intro j
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
    have huEq : (∫ x, u x * s x ∂μ) = G φ := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
    simpa [hvEq, huEq] using ht s (s.memLp_of_finite_measure_preimage 2
      (fun _ _ => measure_lt_top _ _))
  intro ψ hψ
  let φ := (memLp_one_iff_integrable.mpr hψ).toLp ψ
  have he : ⇑φ =ᵐ[μ] ψ := MemLp.coeFn_toLp _
  have hvEq : ∀ j, F j φ = ∫ x, v j x * ψ x ∂μ := by
    intro j
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have huEq : G φ = ∫ x, u x * ψ x ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  simpa [hvEq, huEq] using hall φ

end

/-- Uniformly bounded measurable functions on a finite separable measure space
have a subsequence converging against every integrable test. -/
theorem exists_finite_bounded_weak_subsequence μ [IsFiniteMeasure μ]
    [MeasureTheory.IsSeparable μ]
    (v : ℕ → α → ℝ) C (hC : 0 ≤ C)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, |v j x| ≤ C) :
    ∃ (u : α → ℝ) (ν : ℕ → ℕ), StrictMono ν ∧ AEStronglyMeasurable u μ ∧
      (∀ᵐ x ∂μ, |u x| ≤ C) ∧
      ∀ ψ, Integrable ψ μ →
        Tendsto (fun j => ∫ x, v (ν j) x * ψ x ∂μ)
          atTop (nhds (∫ x, u x * ψ x ∂μ)) := by
  have : Fact (2 ≠ ∞) := ⟨by norm_num⟩
  let hm j : MemLp (v j) 2 μ := MemLp.of_bound (hv j) C (hb j)
  let V j := (hm j).toLp (v j)
  let R := ‖(memLp_const C : MemLp (fun _ : α => C) 2 μ).toLp (fun _ => C)‖
  obtain ⟨u, ν, hν, ht⟩ := HypoellipticAleksandrov.Parabolic.Dirichlet.exists_strictMono_tendsto_inner_of_norm_le V R (by
    intro j
    change ‖(hm j).toLp (v j)‖ ≤ R
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hm j).coeFn_toLp, (memLp_const C
      : MemLp (fun _ : α => C) 2 μ).coeFn_toLp, hb j] with x hx hy hb'
    simpa only [hx, hy, Real.norm_eq_abs, abs_of_nonneg hC] using hb')
  have htest : ∀ ψ : α → ℝ, MemLp ψ 2 μ →
      Tendsto (fun j => ∫ x, v (ν j) x * ψ x ∂μ)
        atTop (nhds (∫ x, u x * ψ x ∂μ)) := by
    intro ψ hψ
    have hu : inner ℝ u (hψ.toLp ψ) = ∫ x, u x * ψ x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp] with x hx
      simp [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
    simpa [V, integral_mul_toLp, hu] using ht (hψ.toLp ψ)
  have hui := (Lp.memLp u).integrable (by norm_num)
  have hset (s : Set α) (hs : MeasurableSet s) := by
    simpa [← Set.indicator_mul_right, mul_one, integral_indicator hs] using
      htest (s.indicator (fun _ => 1))
        ((memLp_const 1).indicator hs)
  have hub : ∀ᵐ x ∂μ, |u x| ≤ C := by
    filter_upwards [(by
      apply ae_le_of_forall_setIntegral_le (integrable_const (-C)) hui
      intro s hs _
      apply ge_of_tendsto (hset s hs)
      filter_upwards with j
      apply integral_mono_ae
      · exact integrable_const (-C)
      · exact ((hm (ν j)).integrable (by norm_num)).integrableOn
      exact (ae_restrict_of_ae (hb (ν j))).mono fun x hx => (abs_le.mp hx).1), (by
      apply ae_le_of_forall_setIntegral_le hui (integrable_const C)
      intro s hs _
      apply le_of_tendsto (hset s hs)
      filter_upwards with j
      apply integral_mono_ae
      · exact ((hm (ν j)).integrable (by norm_num)).integrableOn
      · exact integrable_const C
      exact (ae_restrict_of_ae (hb (ν j))).mono fun x hx => (le_abs_self _).trans hx)] with x hx hy
    exact abs_le.mpr ⟨hx, hy⟩
  exact ⟨u, ν, hν, Lp.aestronglyMeasurable u, hub,
    extend_integral_tests (fun j => v (ν j)) u C hC (fun j => hv (ν j))
      (fun j => hb (ν j)) (Lp.aestronglyMeasurable u) hub htest⟩

end

/-!
# Bounded weak subsequences on open Euclidean sets

An equivalent finite measure reduces compactness to a separable Hilbert space.
The Radon--Nikodym derivative transfers all L1 tests back to the original measure.
In particular the open set need not have finite volume.
-/

/-- Uniformly bounded measurable functions for a sigma-finite measure on a
countably generated measurable space have a subsequence converging against all L1 tests. -/
theorem exists_sigmaFinite_bounded_weak_subsequence
    {α} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    (μ : Measure α) [SigmaFinite μ]
    (v : ℕ → α → ℝ) C (hC : 0 ≤ C)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, |v j x| ≤ C) :
    ∃ (u : α → ℝ) (ν : ℕ → ℕ), StrictMono ν ∧ AEStronglyMeasurable u μ ∧
      (∀ᵐ x ∂μ, |u x| ≤ C) ∧
      ∀ ψ, Integrable ψ μ →
        Tendsto (fun j => ∫ x, v (ν j) x * ψ x ∂μ)
          atTop (nhds (∫ x, u x * ψ x ∂μ)) := by
  obtain ⟨ρ, hρ, hμρ, hρμ⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  let : IsFiniteMeasure ρ := hρ
  obtain ⟨u, ν, hν, hu, hub, ht⟩ := exists_finite_bounded_weak_subsequence ρ v C hC
    (fun j => (hv j).mono_ac hρμ) (fun j => hρμ.ae_le (hb j))
  refine ⟨u, ν, hν, hu.mono_ac hμρ, hμρ.ae_le hub, ?_⟩
  intro ψ hψ
  have hmeasure := by
    simpa [Measure.singularPart_eq_zero_of_ac hμρ, add_zero] using
      Measure.rnDeriv_add_singularPart μ ρ
  let Ψ x := (μ.rnDeriv ρ x).toReal * ψ x
  have hΨ := by
    exact (integrable_withDensity_iff_integrable_smul'
      (Measure.measurable_rnDeriv μ ρ) (Measure.rnDeriv_lt_top μ ρ)).mp
      (hmeasure.symm ▸ hψ)
  have he (f : α → ℝ) : (∫ x, f x * ψ x ∂μ) = ∫ x, f x * Ψ x ∂ρ := by
    rw [← hmeasure, integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv μ ρ) (Measure.rnDeriv_lt_top μ ρ)]
    congr 1
    funext x
    dsimp only [Ψ]
    ring
  simpa [← he] using ht Ψ hΨ

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

open HypoellipticAleksandrov MeasureTheory Set

/-!
# Classical recovery for smooth regularized weak solutions

Integration by parts discharges the actual smooth jets. The fundamental lemma
then recovers the pointwise equation, without adding it as a hypothesis.
-/

section
variable {n : ℕ} {U : Set (EvolutionVec n)} (hU : IsOpen U)
include hU

theorem smooth_direction
    {u : EvolutionVec n → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) v :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ u x v) U :=
  (hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

section
variable {B : FullKineticCoefficient n} (hB : IsSmoothFullKineticCoefficient B)
include hB

variable (hBs : IsSymmetricFullKineticCoefficient B) {b : PDE.Vec n → PDE.Vec n}
  (hb : IsSmoothDrift b) (ε : ℝ) {u : EvolutionVec n → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
include hBs hb hu

/-- Integration against the regularized adjoint equals integration of the classical
operator for an actually smooth interior function. -/
theorem integral_regularizedAdjoint_contDiffOn
    (ψ : EvolutionVec n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, u x * regularizedAdjoint B b ε ψ x) =
      ∫ x in U, regularizedOperator B b ε u x * ψ x := by
  let D v (f : EvolutionVec n → ℝ) x :=
    fderiv ℝ f x v
  have hd :=
    smooth_direction hU hu
  have hdd :=
    fun v ↦ smooth_direction hU (hd v)
  have hline : ∀ v x, x ∈ U → HasLineDerivAt ℝ u (D v u x) x v := by
    intro v x hx
    exact ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      ).hasFDerivAt.hasLineDerivAt v
  have hline2 : ∀ v w x, x ∈ U →
      HasLineDerivAt ℝ (D v u) (D w (D v u) x) x w := by
    intro v w x hx
    exact (((hd v).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      ).hasFDerivAt.hasLineDerivAt w
  have key := integral_regularizedAdjoint_of_jets B b ε hB hb u (D basisT u)
    (fun i => D (basisV i) u) (fun i => D (basisZ i) u)
    (fun i j => D (basisV j) (D (basisV i) u))
    (fun i => D (basisZ i) (D (basisZ i) u))
    hu.continuousOn (hd basisT).continuousOn
    (fun i => (hd (basisV i)).continuousOn) (fun i => (hd (basisZ i)).continuousOn)
    (fun i j => (hdd (basisV i) (basisV j)).continuousOn)
    (fun i => (hdd (basisZ i) (basisZ i)).continuousOn)
    (hline basisT) (fun i => hline (basisV i)) (fun i => hline (basisZ i))
    (fun i j => hline2 (basisV i) (basisV j))
    (fun i => hline2 (basisZ i) (basisZ i)) ψ hψ hc hs
  refine key.trans (setIntegral_congr_fun hU.measurableSet fun x _ => ?_)
  congr 1
  congr 1
  congr 1
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact congrFun (congrFun (hBs (timeCoord n x) (diffusedCoord n x)
    (transportedCoord n x)) i) j

/-- A smooth regularized weak solution satisfies its zero-source equation pointwise. -/
theorem regularizedOperator_eq_zero_of_smooth_weak
    (hw : IsWeakRegularizedSolution B b ε U u (fun _ => 0)) :
    ∀ x ∈ U, regularizedOperator B b ε u x = 0 := by
  have hop := (show ContDiffOn ℝ (⊤ : ℕ∞) (regularizedOperator B b ε u) U from by
      refine (((smooth_direction hU hu basisT).add ?_).add ?_).add ?_
      · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((fun i j => (hB i j).comp (evolutionProdCLE n).contDiff) i j).contDiffOn.mul
          (smooth_direction hU (smooth_direction hU hu (basisV j)) (basisV i))
      · exact ContDiffOn.sum fun i _ => ((fun i => (contDiff_pi.mp hb i).comp (diffusedCoord n).contDiff) i).contDiffOn.mul
          (smooth_direction hU hu (basisZ i))
      · exact contDiffOn_const.mul (ContDiffOn.sum fun i _ =>
          smooth_direction hU (smooth_direction hU hu (basisZ i)) (basisZ i))).continuousOn
  have hae0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hop.locallyIntegrableOn hU.measurableSet) (fun ψ hψ hc hs => by
      have hEq : (∫ x in U, regularizedOperator B b ε u x * ψ x) = 0 := by
        rw [← integral_regularizedAdjoint_contDiffOn hU hB hBs hb ε hu ψ hψ hc hs, hw.2 ψ hψ hc hs]
        simp
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero])] at hEq
      simpa only [smul_eq_mul, mul_comm] using hEq)
  exact fun x hx =>
    (Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 hae0) hU hop continuousOn_const) hx

end

end

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov Set MeasureTheory Evolution

/-! # Weak equations supplied by classical viscous terminal solutions -/

/-- The exact product-coordinate interior is the image of the kinetic interior. -/
theorem evolutionPastInteriorRaw_eq_image {n} Ω
    γ τ :
    evolutionPastInteriorRaw Ω γ τ =
      KineticPoint.equivProd n '' evolutionPastOpenCylinder Ω γ τ := by
  aesop

section
variable {n : ℕ} {Ω : Set (PDE.Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → PDE.Vec n} (hγ : Continuous γ)
include hΩ hγ

/-- The past kinetic interior is open for an open domain and a continuous curve. -/
theorem isOpen_evolutionPastOpenCylinder τ :
    IsOpen (evolutionPastOpenCylinder Ω γ τ) := (isOpen_evolutionPastInteriorRaw hΩ hγ τ).preimage
    (KineticPoint.homeomorphProd n).continuous

/-- A classical viscous terminal solution satisfies the literal weak adjoint equation. -/
theorem classical_viscous_terminalSolution_isWeak
    {B : FullKineticCoefficient n} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B) {b}
    (hb : IsSmoothDrift b) {ε τ} {F}
    {u}
    (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) :
    IsKineticWeakRegularizedSolution B b ε (evolutionPastOpenCylinder Ω γ τ) u
      (fun _ => 0) := by
  let U := evolutionPastOpenCylinder Ω γ τ
  have hP := (evolutionHomeomorph n).continuous.isOpen_preimage U
    (isOpen_evolutionPastOpenCylinder hΩ hγ τ)
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' U) := by
    apply contDiffOn_comp_evolutionHomeomorph_iff.mpr
    rw [← evolutionPastInteriorRaw_eq_image]
    exact hu.2.2.1
  apply (isWeakRegularizedSolution_comp_iff B b ε U u (fun _ => 0)).mp
  refine ⟨hs.continuousOn.locallyIntegrableOn hP.measurableSet, ?_⟩
  intro ψ hψ hc hsupport
  rw [integral_regularizedAdjoint_contDiffOn hP hB hBs hb ε hs ψ hψ hc hsupport]
  have heq : (∫ x in evolutionHomeomorph n ⁻¹' U,
      regularizedOperator B b ε (u ∘ evolutionHomeomorph n) x * ψ x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [regularizedOperator_comp ε ((hs.contDiffAt (hP.mem_nhds hx)).of_le (by simp))]
    change viscousTransportedOperator B b ε u (evolutionHomeomorph n x) * ψ x = 0
    rw [hu.2.2.2.1 _ hx, zero_mul]
  rw [heq]
  simp

end

open Filter
open scoped Topology

/-!
# Local inequalities inherited by a bounded weak limit

Finite-volume indicator tests pass upper bounds to the weak limit. Continuity
of its smooth representative turns the resulting almost-everywhere inequalities
into pointwise inequalities on open sets.
-/

private theorem weak_limit_le_on_finite_set {α} [MeasurableSpace α]
    (μ : Measure α) (v : ℕ → α → ℝ) u C a
    (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, |v j x| ≤ C)
    (hu : AEStronglyMeasurable u μ) (hub : ∀ᵐ x ∂μ, |u x| ≤ C)
    (hlim : ∀ ψ, Integrable ψ μ →
      Tendsto (fun j => ∫ x, v j x * ψ x ∂μ) atTop (𝓝 (∫ x, u x * ψ x ∂μ)))
    E (hE : MeasurableSet E) (hEf : μ E < ⊤)
    (hle : ∀ j, ∀ x ∈ E, v j x ≤ a) :
    ∀ᵐ x ∂μ.restrict E, u x ≤ a := by
  let : IsFiniteMeasure (μ.restrict E) := ⟨by simpa using hEf⟩
  refine ae_le_of_forall_setIntegral_le (by
    apply (integrable_const C).mono hu.restrict
    filter_upwards [ae_restrict_of_ae hub] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hx)] using hx) (integrable_const a) ?_
  intro S hS _
  have hSE := hS.inter hE
  have hSEf : μ (S ∩ E) ≠ ⊤ := ne_of_lt ((measure_mono inter_subset_right).trans_lt hEf)
  let ψ : α → ℝ := (S ∩ E).indicator (fun _ => 1)
  have hid (f : α → ℝ) : (∫ x, f x * ψ x ∂μ) = ∫ x in S ∩ E, f x ∂μ := by
    have heq : (fun x => f x * ψ x) = (S ∩ E).indicator f := by
      funext x
      by_cases hx : x ∈ S ∩ E <;> simp [ψ, hx]
    rw [heq, integral_indicator hSE]
  have ht := hlim ψ ((integrable_indicator_iff hSE).2 (integrableOn_const hSEf))
  simp only [hid] at ht
  have hineq : ∀ j, (∫ x in S ∩ E, v j x ∂μ) ≤ ∫ x in S ∩ E, a ∂μ := by
    intro j
    have hi := by
      apply (show Integrable (fun _ => C) (μ.restrict (S ∩ E)) from
        integrableOn_const hSEf).mono (hv j).restrict
      filter_upwards [ae_restrict_of_ae (hb j)] with x hx
      simpa [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hx)] using hx
    apply integral_mono_ae hi (integrableOn_const hSEf)
    filter_upwards [ae_restrict_mem hSE] with x hx
    exact hle j x hx.2
  simpa only [Measure.restrict_restrict hS] using le_of_tendsto ht (Filter.Eventually.of_forall hineq)

/-- The existing kinetic volume assigns positive mass to every nonempty open set. -/
instance kineticVolume_isOpenPosMeasure (n : ℕ) :
    Measure.IsOpenPosMeasure (volume : Measure (KineticPoint n)) := by
  change Measure.IsOpenPosMeasure
    (Measure.map (KineticPoint.equivProd n).symm volume)
  exact (KineticPoint.homeomorphProd n).symm.continuous.isOpenPosMeasure_map
    (KineticPoint.equivProd n).symm.surjective

section
variable {n : ℕ} (U W : Set (KineticPoint n)) (hW : IsOpen W) (hWU : W ⊆ U)
  (v : ℕ → KineticPoint n → ℝ)
include hW hWU

/-- A smooth representative inherits every uniform upper bound on an open subregion. -/
theorem bounded_weak_limit_le_on_open u V C a
    (hv : ∀ j, AEStronglyMeasurable (v j) (volume.restrict U))
    (hb : ∀ j, ∀ᵐ x ∂volume.restrict U, |v j x| ≤ C)
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hub : ∀ᵐ x ∂volume.restrict U, |u x| ≤ C)
    (hlim : ∀ ψ, IntegrableOn ψ U volume →
      Tendsto (fun j => ∫ x in U, v j x * ψ x) atTop (𝓝 (∫ x in U, u x * ψ x)))
    (hV : ContinuousOn V U) (hrep : u =ᵐ[volume.restrict U] V)
    (hle : ∀ j, ∀ x ∈ W, v j x ≤ a) : ∀ x ∈ W, V x ≤ a := by
  intro x hx
  obtain ⟨E, hEx, hEf⟩ := volume.finiteAt_nhds x
  obtain ⟨O, hOE, hO, hxO⟩ := mem_nhds_iff.mp (inter_mem hEx (hW.mem_nhds hx))
  have hOU : O ⊆ U := fun p hp => hWU (hOE hp).2
  have hOW : O ⊆ W := fun p hp => (hOE hp).2
  have hweak := weak_limit_le_on_finite_set (volume.restrict U) v u C a hv hb hu hub
    hlim O hO.measurableSet (by
      rw [Measure.restrict_apply hO.measurableSet, inter_eq_left.mpr hOU]
      exact (measure_mono (fun p hp => (hOE hp).1)).trans_lt hEf) (fun j p hp => hle j p (hOW hp))
  have hrestrict : (volume.restrict U).restrict O = volume.restrict O := by
    rw [Measure.restrict_restrict hO.measurableSet, inter_eq_left.mpr hOU]
  have hleV : ∀ᵐ p ∂volume.restrict O, V p ≤ a := by
    rw [← hrestrict]
    filter_upwards [hweak, ae_restrict_of_ae hrep] with p hp he
    rwa [← he]
  have hcV := hV.mono hOU
  rw [(Measure.eqOn_open_of_ae_eq (by
    filter_upwards [hleV] with p hp
    exact (min_eq_left hp).symm) hO hcV (hcV.inf continuousOn_const)) hxO]
  exact min_le_right _ _

/-- Uniform local absolute trace bounds pass to the continuous weak-limit representative. -/
theorem bounded_weak_limit_abs_sub_le_on_open u V C a η
    (hv : ∀ j, AEStronglyMeasurable (v j) (volume.restrict U))
    (hb : ∀ j, ∀ᵐ x ∂volume.restrict U, |v j x| ≤ C)
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hub : ∀ᵐ x ∂volume.restrict U, |u x| ≤ C)
    (hlim : ∀ ψ, IntegrableOn ψ U volume →
      Tendsto (fun j => ∫ x in U, v j x * ψ x) atTop (𝓝 (∫ x in U, u x * ψ x)))
    (hV : ContinuousOn V U) (hrep : u =ᵐ[volume.restrict U] V)
    (hbound : ∀ j, ∀ x ∈ W, |v j x - a| ≤ η) :
    ∀ x ∈ W, |V x - a| ≤ η := by
  have hupp := bounded_weak_limit_le_on_open U W hW hWU v u V C (a + η)
    hv hb hu hub hlim hV hrep (fun j x hx => by
      have h := (abs_le.mp (hbound j x hx)).2
      linarith)
  have hneg := bounded_weak_limit_le_on_open U W hW hWU (fun j x => -v j x)
    (-u ·) (-V ·) C (η - a) (fun j => (hv j).neg)
    (fun j => by simpa using hb j) hu.neg
    (by simpa using hub) (by
      intro ψ hψ
      simpa [neg_mul, integral_neg] using (hlim ψ hψ).neg) hV.neg
    (by filter_upwards [hrep] with x hx; simp [hx])
    (fun j x hx => by have h := (abs_le.mp (hbound j x hx)).1; linarith)
  intro x hx
  exact abs_le.mpr ⟨by linarith [hneg x hx], by linarith [hupp x hx]⟩

end

open scoped MatrixOrder

/-! # Smooth interior representatives of vanishing-viscosity sequences -/

/-- A smooth representative of the zero-source weak equation satisfies the equation
pointwise in the original kinetic coordinates. -/
theorem transportedForwardOperator_eq_zero_of_smooth_weak {n}
    {B} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B) {b}
    (hb : IsSmoothDrift b) {U} (hU : IsOpen U)
    {u V}
    (hu : IsKineticWeakTransportedSolution B b U u (fun _ => 0))
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (V ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' U)) (hrep : u =ᵐ[volume.restrict U] V) :
    ∀ p ∈ U, transportedForwardOperator B b V p = 0 := by
  have hp := (isWeakTransportedSolution_comp_iff B b U V (fun _ => 0)).mpr (by
    refine ⟨(locallyIntegrableOn_congr hrep).mp hu.1, ?_⟩
    intro ψ hψ hc hs
    rw [← hu.2 ψ hψ hc hs]
    apply integral_congr_ae
    filter_upwards [hrep] with p hp
    rw [hp])
  have hP := (evolutionHomeomorph n).continuous.isOpen_preimage U hU
  have he := regularizedOperator_eq_zero_of_smooth_weak hP hB hBs hb 0 hV (by
    simpa only [IsWeakRegularizedSolution, IsWeakTransportedSolution,
      IsDistributionalSolution, regularizedAdjoint, transportedAdjoint,
      Function.comp_def, zero_mul, add_zero, sub_zero] using hp)
  intro p hpin
  let x := (evolutionHomeomorph n).symm p
  have hx : x ∈ evolutionHomeomorph n ⁻¹' U := by simpa [x] using hpin
  have heq := he x hx
  rw [regularizedOperator_comp 0 ((hV.contDiffAt (hP.mem_nhds hx)).of_le (by simp)),
    zero_mul, add_zero] at heq
  simpa [x] using heq

end HypoellipticAleksandrov.KineticAleksandrov
