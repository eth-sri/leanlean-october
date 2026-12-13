module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitWholeRegularity
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExternalRegularity
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitClassical
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitAdjoint
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCollarApproximation
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitSequence
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitIntegral
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactL1
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Real
open HypoellipticAleksandrov Set

section
open Filter MeasureTheory Evolution
open scoped Topology MatrixOrder
/-- Translating the whole diffused space leaves the actual moving domain equal to univ. -/
theorem movingDomain_univ_eq {n : ℕ} (Γ : ℝ → Vec n) (t : ℝ) :
    movingDomain univ Γ t = univ := by
  ext y
  rw [mem_movingDomain_iff]
  simp only [mem_univ]

section Data

variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n}
variable {b : Vec n → Vec n} (hlam : 0 < lam)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hb : HasEuclideanLipschitzDrift Lb b)
variable {ε τ α S0 C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
variable (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
variable (r : ℕ → ℝ) (hrlim : Tendsto r atTop atTop) (v : ℕ → KineticPoint n → ℝ)
variable (hv : ∀ j, IsClassicalViscousTerminalSolution (euclideanBall 0 (r j))
  (fun _ => 0) B b ε τ F (v j))
variable (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
variable (hbs : IsSmoothDrift b)
include hBs hBsym hbs
include hlam hB hb hε hε1 hC hFC hrlim hv

/-- The actual expanding-ball limit is a bounded classical whole-space solution,
including its exact terminal values, relative to the explicit Hörmander input. -/
theorem isClassicalViscousTerminalSolution_wholeSpace_ball_limit
    (hH : HormanderHypoellipticityStatement) :
    IsClassicalViscousTerminalSolution univ (fun _ => 0) B b ε τ F
      (fun p => limUnder atTop (fun j => v j p)) ∧
    ∀ p ∈ evolutionPastClosedCylinder univ (fun _ => 0) τ,
      |limUnder atTop (fun j => v j p)| ≤ C := by
  let f (p : KineticPoint n) := limUnder atTop (fun j => v j p)
  have hUnif (α S : ℝ) := tendstoUniformlyOn_wholeSpace_ball_solutions (α := α) (S0 := S)
    hlam hB hb hε.le hε1 hC F hFC r hrlim v hv
  have hLocal (α S : ℝ) := classical_wholeSpace_ball_limit (α := α) (S0 := S)
    hlam hB hb hε hε1 hC F hFC r hrlim v hv hBs hBsym hbs hH
  have hcl (p : KineticPoint n) (hp : p.time ≤ τ) :
      p ∈ movingClosedSlab univ (fun _ => 0) (p.time - 1) τ := by
    refine ⟨by linarith, hp, ?_⟩
    rw [movingDomain_univ_eq, closure_univ]
    trivial
  have hbnd : ∀ p ∈ evolutionPastClosedCylinder univ (fun _ => 0) τ, |f p| ≤ C := by
    intro p hp
    obtain ⟨S, -, hrad, -⟩ := exists_wholeSpace_closedCylinder_mem_nhdsWithin (hcl p hp.1)
    exact (hUnif (p.time - 1) S).2.2 p ⟨hcl p hp.1, hrad.le⟩
  refine ⟨⟨⟨C, hC, hbnd⟩, ?_, ?_, ?_, ?_, ?_⟩, hbnd⟩
  · intro p hp
    let α := p.time - 1
    obtain ⟨S, -, hrad, hKmem⟩ := exists_wholeSpace_closedCylinder_mem_nhdsWithin (hcl p hp.1)
    have hc := (hUnif α S).2.1 p ⟨hcl p hp.1, hrad.le⟩
    have hslab : movingClosedSlab univ (fun _ : ℝ => (0 : Vec n)) α τ ∈
        𝓝[evolutionPastClosedCylinder univ (fun _ => 0) τ] p := by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_time.continuousAt.eventually (lt_mem_nhds (by
          dsimp [α]; linarith : α < p.time))).filter_mono nhdsWithin_le_nhds]
        with q hq ht
      exact ⟨ht.le, hq.1, hq.2⟩
    have hKe : ∀ᶠ q in 𝓝[movingClosedSlab univ
        (fun _ : ℝ => (0 : Vec n)) α τ] p,
        q ∈ movingClosedSlab univ (fun _ : ℝ => (0 : Vec n)) α τ ∩
          {p | radialSq p ≤ S ^ 2} := hKmem
    exact hc.mono_of_mem_nhdsWithin (hKe.filter_mono (nhdsWithin_le_of_mem hslab))
  · intro q hq
    let p : KineticPoint n := ⟨q.1, q.2.1, q.2.2⟩
    let α := p.time - 1
    let S := radialSq p + 1
    have hrad0 : 0 ≤ radialSq p :=
      add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
    have hpU : p ∈ wholeSpaceInnerCylinder α τ S :=
      ⟨by dsimp [α]; linarith, hq.1, by dsimp [S]; nlinarith⟩
    let x := (evolutionProdCLE n).symm q
    have hxp : evolutionHomeomorph n x = p := by
      apply (KineticPoint.equivProd n).injective
      change (evolutionProdCLE n) ((evolutionProdCLE n).symm q) = q
      exact (evolutionProdCLE n).apply_symm_apply q
    have hx : x ∈ evolutionHomeomorph n ⁻¹' wholeSpaceInnerCylinder α τ S := by
      change evolutionHomeomorph n x ∈ wholeSpaceInnerCylinder α τ S
      rw [hxp]
      exact hpU
    have hV := (isOpen_wholeSpaceInnerCylinder (n := n) α τ S).preimage
      (evolutionHomeomorph n).continuous
    have hc := ((hLocal α S).1.contDiffAt (hV.mem_nhds hx)).comp q
      (evolutionProdCLE n).symm.contDiff.contDiffAt
    have hfun : (f ∘ evolutionHomeomorph n) ∘ (evolutionProdCLE n).symm =
        fun q => f ⟨q.1, q.2.1, q.2.2⟩ := by
      funext q
      change f (evolutionHomeomorph n ((evolutionProdCLE n).symm q)) = f ⟨q.1, q.2.1, q.2.2⟩
      apply congrArg f
      apply (KineticPoint.equivProd n).injective
      change (evolutionProdCLE n) ((evolutionProdCLE n).symm q) = q
      exact (evolutionProdCLE n).apply_symm_apply q
    change ContDiffAt ℝ (⊤ : ℕ∞) ((f ∘ evolutionHomeomorph n) ∘
      (evolutionProdCLE n).symm) q at hc
    rw [hfun] at hc
    exact hc.contDiffWithinAt
  · intro p hp
    let S := radialSq p + 1
    have hrad0 : 0 ≤ radialSq p :=
      add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
    exact (hLocal (p.time - 1) S).2 p
      ⟨by linarith, hp.1, by dsimp [S]; nlinarith⟩
  · intro p hp
    let α := τ - 1
    obtain ⟨S, -, hrad, -⟩ := exists_wholeSpace_closedCylinder_mem_nhdsWithin
      (hcl p hp.1.le)
    have hpK : p ∈ movingClosedSlab univ (fun _ : ℝ => (0 : Vec n)) α τ ∩
        {p | radialSq p ≤ S ^ 2} := by
      refine ⟨⟨by dsimp [α]; rw [hp.1]; linarith, hp.1.le, ?_⟩, hrad.le⟩
      rw [movingDomain_univ_eq, closure_univ]
      trivial
    have he : ∀ᶠ j : ℕ in atTop, v j p = F (p.position, p.velocity) := by
      filter_upwards [hrlim.eventually (eventually_gt_atTop |S|)] with j hj
      have hi := mem_movingBall_of_radialSq_le (abs_nonneg S) hj
        (by simpa only [sq_abs] using hrad.le)
      exact (hv j).2.2.2.2.1 p
        ⟨hp.1, by simpa only [hp.1] using subset_closure hi⟩
    exact tendsto_nhds_unique ((hUnif α S).1.tendsto_at hpK)
      (tendsto_const_nhds.congr' (he.mono fun j hj => hj.symm))
  · intro p hp
    have hfr := hp.2
    rw [movingDomain_univ_eq, frontier_univ] at hfr
    exact hfr.elim

end Data
end

section
open HypoellipticAleksandrov.Parabolic Filter Evolution
open scoped Topology MatrixOrder
section Data

variable (hLE : LiebermanEllipsoidDirichletStatement) (hH : HormanderHypoellipticityStatement)
variable {n : ℕ} (hn : 1 ≤ n) {lam Lam m Lb : ℝ}
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ Lb)
variable {B : FullKineticCoefficient n} {b : Vec n → Vec n}
variable (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hbs : IsSmoothDrift b)
variable (hb : HasEuclideanLipschitzDrift Lb b) (hbco : HasUnitDirectionDriftCoercivity m b)
variable {Γ : ℝ → Vec n} (hΓ : IsContinuousPiecewiseC1 Γ)

include hLE hH hn hlam hlamLam hm hmLb hBs hBsym hB hbs hb hbco hΓ

/-- The whole-space branch of Actual bounded classical viscous evolution,
relative only to the two analytic hypotheses. -/
theorem exists_viscous_terminalSolution_wholeSpace
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum univ Γ τ F)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (C : ℝ) (hC : 0 ≤ C) (hFC : ∀ q, |F q| ≤ C) :
    ∃ v : KineticPoint n → ℝ,
      IsClassicalViscousTerminalSolution univ Γ B b ε τ F v ∧
      (∀ p ∈ evolutionPastClosedCylinder univ Γ τ, |v p| ≤ C) ∧
      (∀ w : KineticPoint n → ℝ,
        IsClassicalViscousTerminalSolution univ Γ B b ε τ F w →
          EqOn w v (evolutionPastClosedCylinder univ Γ τ)) := by
  obtain ⟨Z0, hZ0⟩ := hF.2.1.bddAbove_image
    (continuous_vecEuclideanNorm.comp continuous_fst).continuousOn
  let Z := max Z0 0
  have hZ : 0 ≤ Z := le_max_right _ _
  let r (j : ℕ) := Z + (j : ℝ) + 1
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrZ (j : ℕ) : Z < r j := by
    dsimp [r]
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have hrlim : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun j => by dsimp [r]; linarith) tendsto_natCast_atTop_atTop
  have hΓ0 : IsContinuousPiecewiseC1 (fun _ : ℝ => (0 : Vec n)) :=
    isContinuousPiecewiseC1_of_contDiff contDiff_const
  have hex (j : ℕ) : ∃ v : KineticPoint n → ℝ,
      IsClassicalViscousTerminalSolution (euclideanBall 0 (r j))
        (fun _ => 0) B b ε τ F v := by
    have hFj : IsSmoothCompactTerminalDatum (euclideanBall 0 (r j))
        (fun _ => 0) τ F := by
      refine ⟨hF.1, hF.2.1, fun q hq => ⟨?_, mem_univ _⟩⟩
      apply (mem_movingBall_iff_norm_lt (hr j)).mpr
      simp only [sub_zero]
      exact ((hZ0 ⟨q, hq, rfl⟩).trans (le_max_left _ _)).trans_lt (hrZ j)
    obtain ⟨v, hv, -, -⟩ := exists_viscous_terminalSolution_innerBall
      hLE hH hn hlam hlamLam hm hmLb hBs hBsym hB hbs hb hbco hΓ0 (hr j)
      τ F hFj ε hε hε1 C hC hFC
    exact ⟨v, hv⟩
  choose v hv using hex
  obtain ⟨hf, hbound⟩ := isClassicalViscousTerminalSolution_wholeSpace_ball_limit
    hlam hB hb hε hε1 hC F hFC r hrlim v hv hBs hBsym hbs hH
  have hsame (w : KineticPoint n → ℝ) :
      IsClassicalViscousTerminalSolution univ Γ B b ε τ F w ↔
        IsClassicalViscousTerminalSolution univ (fun _ => 0) B b ε τ F w := by
    simp only [IsClassicalViscousTerminalSolution, evolutionPastClosedCylinder,
      evolutionPastInteriorRaw, evolutionPastOpenCylinder, evolutionTerminalClosure,
      evolutionLateralFrontier, movingDomain_univ_eq]
  have hK : evolutionPastClosedCylinder univ Γ τ =
      evolutionPastClosedCylinder univ (fun _ : ℝ => (0 : Vec n)) τ := by
    simp only [evolutionPastClosedCylinder, movingDomain_univ_eq]
  have hfΓ := (hsame _).mpr hf
  refine ⟨fun p => limUnder atTop (fun j => v j p), hfΓ, ?_, ?_⟩
  · simpa only [hK] using hbound
  · intro w hw
    exact classical_unique isOpen_univ hΓ.1 hlam hB hb hε.le hε1 hw hfΓ

end Data
end

section
open scoped MatrixOrder
section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive

/-- **Exhaustion limit.** Actual bounded classical viscous terminal
solutions exist and are unique on every admissible moving domain, relative
only to the two explicit hypotheses. -/
theorem exists_viscous_terminalSolution
    (hLE : LiebermanEllipsoidDirichletStatement) (hH : HormanderHypoellipticityStatement)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (C : ℝ) (hC : 0 ≤ C) (hFC : ∀ q, |F q| ≤ C) :
    ∃ u : KineticPoint n → ℝ,
      IsClassicalViscousTerminalSolution Ω γ B b ε τ F u ∧
      (∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C) ∧
      (∀ v : KineticPoint n → ℝ,
        IsClassicalViscousTerminalSolution Ω γ B b ε τ F v →
          EqOn v u (evolutionPastClosedCylinder Ω γ τ)) := by
  rcases hΩ with hWhole | ⟨c, r, hr, hBall⟩ | ⟨hN, lo, hi, hlohi, hInterval⟩
  · rw [hWhole] at hF ⊢
    exact exists_viscous_terminalSolution_wholeSpace hLE hH hn hlam hlamLam hm hmLb
      hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hγ
      τ F hF ε hε hε1 C hC hFC
  · rw [hBall] at hF ⊢
    exact exists_viscous_terminalSolution_ball hLE hH hn hlam hlamLam hm hmLb
      hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hγ hr
      τ F hF ε hε hε1 C hC hFC
  · exact exists_viscous_terminalSolution_interval hLE hH hn hlam hlamLam hm hmLb
      hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hγ
      hN Ω lo hi hlohi hInterval τ F hF ε hε hε1 C hC hFC

end EvolutionData
end

section
open Filter MeasureTheory Evolution
open scoped Topology MatrixOrder
private theorem weak_transport_limit {n : ℕ}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (U : Set (KineticPoint n)) (ε : ℕ → ℝ) (hεlim : Tendsto ε atTop (𝓝 0))
    (v : ℕ → KineticPoint n → ℝ) (u : KineticPoint n → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ j, IsKineticWeakRegularizedSolution B b (ε j) U (v j) (fun _ => 0))
    (hb : ∀ j, ∀ᵐ p ∂volume.restrict U, |v j p| ≤ C)
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hub : ∀ᵐ p ∂volume.restrict U, |u p| ≤ C)
    (hlim : ∀ ψ : KineticPoint n → ℝ, IntegrableOn ψ U volume →
      Tendsto (fun j => ∫ p in U, v j p * ψ p) atTop (𝓝 (∫ p in U, u p * ψ p))) :
    IsKineticWeakTransportedSolution B b U u (fun _ => 0) := by
  let : SecondCountableTopology (KineticPoint n) :=
    (KineticPoint.homeomorphProd n).isEmbedding.secondCountableTopology
  have _hC := hC
  have hub' : ∀ᵐ p ∂volume.restrict U, ‖u p‖ ≤ C := by
    simpa only [norm_eq_abs] using hub
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
    ((memLp_top_of_bound hu C hub').locallyIntegrable le_top), ?_⟩
  intro ψ hψ hc hs
  let A : KineticPoint n → ℝ := fun p =>
    regularizedAdjoint B b 0 ψ ((evolutionHomeomorph n).symm p)
  let D : KineticPoint n → ℝ := fun p =>
    regularizedAdjoint B b 1 ψ ((evolutionHomeomorph n).symm p) - A p
  have htest (e : ℝ) : IntegrableOn (fun p : KineticPoint n =>
      regularizedAdjoint B b e ψ ((evolutionHomeomorph n).symm p)) U volume := by
    have hcompact : HasCompactSupport (regularizedAdjoint B b e ψ) :=
      HasCompactSupport.intro hc fun x hx => regularizedAdjoint_eq_zero_of_notMem_tsupport e ψ hx
    exact ((contDiff_regularizedAdjoint hBs hbs hψ e).continuous.comp
      (evolutionHomeomorph n).symm.continuous).integrable_of_hasCompactSupport
      (hcompact.comp_homeomorph (evolutionHomeomorph n).symm) |>.integrableOn
  have hA := htest 0
  have hD := (htest 1).sub hA
  have hprod (j : ℕ) (f : KineticPoint n → ℝ) (hf : IntegrableOn f U volume) :
      IntegrableOn (fun p => v j p * f p) U volume := by
    apply hf.bdd_mul (hv j).1.aestronglyMeasurable
    simpa only [norm_eq_abs] using hb j
  have hsplit (j : ℕ) :
      (∫ p in U, v j p * A p) + ε j * (∫ p in U, v j p * D p) = 0 := by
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
    exact heq
  have ht := (hlim A hA).add (hεlim.mul (hlim D hD))
  have hz : Tendsto (fun j => (∫ p in U, v j p * A p) +
      ε j * (∫ p in U, v j p * D p)) atTop (𝓝 0) := by
    simpa only [hsplit] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ))
      atTop (𝓝 0))
  have heq := tendsto_nhds_unique ht hz
  simp only [zero_mul, add_zero] at heq
  simpa only [A, regularizedAdjoint, zero_mul, add_zero, integral_zero] using heq

/-- Bounded weak convergence removes the regularizing viscosity term. -/
theorem weak_transport_equation_of_vanishing_viscosity
    (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
    (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    (τ : ℝ) (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hεlim : Tendsto ε atTop (nhds 0))
    (v : ℕ → KineticPoint n → ℝ) (u : KineticPoint n → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ j, IsKineticWeakRegularizedSolution B b (ε j)
      (evolutionPastOpenCylinder Ω γ τ) (v j) (fun _ => 0))
    (hb : ∀ j, ∀ᵐ p ∂volume.restrict (evolutionPastOpenCylinder Ω γ τ),
      |v j p| ≤ C)
    (hu : AEStronglyMeasurable u
      (volume.restrict (evolutionPastOpenCylinder Ω γ τ)))
    (hub : ∀ᵐ p ∂volume.restrict (evolutionPastOpenCylinder Ω γ τ), |u p| ≤ C)
    (hlim : ∀ ψ : KineticPoint n → ℝ,
      IntegrableOn ψ (evolutionPastOpenCylinder Ω γ τ) volume →
        Tendsto (fun j => ∫ p in evolutionPastOpenCylinder Ω γ τ, v j p * ψ p)
          atTop (nhds (∫ p in evolutionPastOpenCylinder Ω γ τ, u p * ψ p))) :
    IsKineticWeakTransportedSolution B b
      (evolutionPastOpenCylinder Ω γ τ) u (fun _ => 0) := by
  have _hstanding := And.intro hn (And.intro hlam (And.intro hlamLam
    (And.intro hm (And.intro hmLb (And.intro hΩ (And.intro hγ
      (And.intro hB_symm (And.intro hB_ell (And.intro hb_lipschitz
        (And.intro hb_coercive hε))))))))))
  exact weak_transport_limit hB_smooth hb_smooth (evolutionPastOpenCylinder Ω γ τ)
    ε hεlim v u C hC hv hb hu hub hlim
end

section
open Filter MeasureTheory Evolution
open scoped Topology
private theorem weak_limit_le_on_finite_set {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (v : ℕ → α → ℝ) (u : α → ℝ) (C a : ℝ)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, |v j x| ≤ C)
    (hu : AEStronglyMeasurable u μ) (hub : ∀ᵐ x ∂μ, |u x| ≤ C)
    (hlim : ∀ ψ : α → ℝ, Integrable ψ μ →
      Tendsto (fun j => ∫ x, v j x * ψ x ∂μ) atTop (𝓝 (∫ x, u x * ψ x ∂μ)))
    (E : Set α) (hE : MeasurableSet E) (hEf : μ E < ⊤)
    (hle : ∀ j, ∀ x ∈ E, v j x ≤ a) :
    ∀ᵐ x ∂μ.restrict E, u x ≤ a := by
  let : IsFiniteMeasure (μ.restrict E) := ⟨by simpa using hEf⟩
  have hui : Integrable u (μ.restrict E) := by
    apply (integrable_const C).mono hu.restrict
    filter_upwards [ae_restrict_of_ae hub] with x hx
    simpa only [norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hx)] using hx
  refine ae_le_of_forall_setIntegral_le hui (integrable_const a) ?_
  intro S hS _
  have hSE : MeasurableSet (S ∩ E) := hS.inter hE
  have hSEf : μ (S ∩ E) ≠ ⊤ := ne_of_lt ((measure_mono inter_subset_right).trans_lt hEf)
  let ψ : α → ℝ := (S ∩ E).indicator (fun _ => 1)
  have hψ : Integrable ψ μ := (integrable_indicator_iff hSE).2 (integrableOn_const hSEf)
  have hid (f : α → ℝ) : (∫ x, f x * ψ x ∂μ) = ∫ x in S ∩ E, f x ∂μ := by
    have heq : (fun x => f x * ψ x) = (S ∩ E).indicator f := by
      funext x
      by_cases hx : x ∈ S ∩ E <;> simp [ψ, hx]
    rw [heq, integral_indicator hSE]
  have ht := hlim ψ hψ
  simp only [hid] at ht
  have hineq : ∀ j, (∫ x in S ∩ E, v j x ∂μ) ≤ ∫ x in S ∩ E, a ∂μ := by
    intro j
    have hi : IntegrableOn (v j) (S ∩ E) μ := by
      apply (show Integrable (fun _ : α => C) (μ.restrict (S ∩ E)) from
        integrableOn_const hSEf).mono (hv j).restrict
      filter_upwards [ae_restrict_of_ae (hb j)] with x hx
      simpa only [norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hx)] using hx
    apply integral_mono_ae hi (integrableOn_const hSEf)
    filter_upwards [ae_restrict_mem hSE] with x hx
    exact hle j x hx.2
  have hh := le_of_tendsto ht (Eventually.of_forall hineq)
  simpa only [Measure.restrict_restrict hS] using hh

/-- The existing kinetic volume assigns positive mass to every nonempty open set. -/
instance kineticVolume_isOpenPosMeasure (n : ℕ) :
    Measure.IsOpenPosMeasure (volume : Measure (KineticPoint n)) := by
  exact (KineticPoint.homeomorphProd n).symm.continuous.isOpenPosMeasure_map
    (KineticPoint.equivProd n).symm.surjective

section
variable {n : ℕ} (U W : Set (KineticPoint n)) (hW : IsOpen W) (hWU : W ⊆ U) (v : ℕ → KineticPoint n → ℝ) (u V : KineticPoint n → ℝ)
include hW hWU

/-- A smooth representative inherits every uniform upper bound on an open subregion. -/
theorem bounded_weak_limit_le_on_open (C a : ℝ)
    (hv : ∀ j, AEStronglyMeasurable (v j) (volume.restrict U))
    (hb : ∀ j, ∀ᵐ x ∂volume.restrict U, |v j x| ≤ C)
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hub : ∀ᵐ x ∂volume.restrict U, |u x| ≤ C)
    (hlim : ∀ ψ : KineticPoint n → ℝ, IntegrableOn ψ U volume →
      Tendsto (fun j => ∫ x in U, v j x * ψ x) atTop (𝓝 (∫ x in U, u x * ψ x)))
    (hV : ContinuousOn V U) (hrep : u =ᵐ[volume.restrict U] V)
    (hle : ∀ j, ∀ x ∈ W, v j x ≤ a) : ∀ x ∈ W, V x ≤ a := by
  intro x hx
  obtain ⟨E, hEx, hEf⟩ := (volume : Measure (KineticPoint n)).finiteAt_nhds x
  obtain ⟨O, hOE, hO, hxO⟩ := mem_nhds_iff.mp (inter_mem hEx (hW.mem_nhds hx))
  have hOU : O ⊆ U := (fun p hp => hWU (hOE hp).2)
  have hOW : O ⊆ W := fun p hp => (hOE hp).2
  have hOf : (volume.restrict U) O < ⊤ := by
    rw [Measure.restrict_apply hO.measurableSet, inter_eq_left.mpr hOU]
    exact (measure_mono (fun p hp => (hOE hp).1)).trans_lt hEf
  have hweak := weak_limit_le_on_finite_set (volume.restrict U) v u C a hv hb hu hub
    hlim O hO.measurableSet hOf (fun j p hp => hle j p (hOW hp))
  have hrestrict : (volume.restrict U).restrict O = volume.restrict O := by
    rw [Measure.restrict_restrict hO.measurableSet, inter_eq_left.mpr hOU]
  have hleV : ∀ᵐ p ∂volume.restrict O, V p ≤ a := by
    rw [← hrestrict]
    filter_upwards [hweak, ae_restrict_of_ae hrep] with p hp he
    rwa [← he]
  have hae : V =ᵐ[volume.restrict O] fun p => min (V p) a := by
    filter_upwards [hleV] with p hp
    exact (min_eq_left hp).symm
  have hcV := hV.mono hOU
  have heq := Measure.eqOn_open_of_ae_eq hae hO hcV (hcV.inf continuousOn_const)
  rw [heq hxO]
  exact min_le_right _ _

/-- Uniform local absolute trace bounds pass to the continuous weak-limit representative. -/
theorem bounded_weak_limit_abs_sub_le_on_open (C a η : ℝ)
    (hv : ∀ j, AEStronglyMeasurable (v j) (volume.restrict U))
    (hb : ∀ j, ∀ᵐ x ∂volume.restrict U, |v j x| ≤ C)
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hub : ∀ᵐ x ∂volume.restrict U, |u x| ≤ C)
    (hlim : ∀ ψ : KineticPoint n → ℝ, IntegrableOn ψ U volume →
      Tendsto (fun j => ∫ x in U, v j x * ψ x) atTop (𝓝 (∫ x in U, u x * ψ x)))
    (hV : ContinuousOn V U) (hrep : u =ᵐ[volume.restrict U] V)
    (hbound : ∀ j, ∀ x ∈ W, |v j x - a| ≤ η) :
    ∀ x ∈ W, |V x - a| ≤ η := by
  have hupp := bounded_weak_limit_le_on_open U W hW hWU v u V C (a + η)
    hv hb hu hub hlim hV hrep (fun j x hx => by
      have h := (abs_le.mp (hbound j x hx)).2
      linarith)
  have hlimneg : ∀ ψ : KineticPoint n → ℝ, IntegrableOn ψ U volume →
      Tendsto (fun j => ∫ x in U, (-v j x) * ψ x)
        atTop (𝓝 (∫ x in U, (-u x) * ψ x)) := by
    intro ψ hψ
    simpa only [neg_mul, integral_neg] using (hlim ψ hψ).neg
  have hneg := bounded_weak_limit_le_on_open U W hW hWU (fun j x => -v j x)
    (fun x => -u x) (fun x => -V x) C (η - a) (fun j => (hv j).neg)
    (fun j => by simpa only [abs_neg] using hb j) hu.neg
    (by simpa only [abs_neg] using hub) hlimneg hV.neg
    (by filter_upwards [hrep] with x hx; simp only [hx])
    (fun j x hx => by have h := (abs_le.mp (hbound j x hx)).1; linarith)
  intro x hx
  exact abs_le.mpr ⟨by linarith [hneg x hx], by linarith [hupp x hx]⟩
end

end

end HypoellipticAleksandrov.KineticAleksandrov
