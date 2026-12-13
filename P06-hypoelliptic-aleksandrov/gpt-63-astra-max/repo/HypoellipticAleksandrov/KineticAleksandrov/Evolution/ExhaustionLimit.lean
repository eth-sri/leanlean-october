module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitWholeUniform

/-! # Integral convergence for actual expanding-ball solutions -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov Set Filter
open scoped Topology

/-! # Bounded inner cylinders and neighbourhoods for whole-space exhaustion -/

section
variable {n : ℕ}

/-- A strict bounded whole-space cylinder, using the explicit Euclidean radial cutoff. -/
def wholeSpaceInnerCylinder (α τ S : ℝ) : Set (KineticPoint n) :=
  {p | α < p.time ∧ p.time < τ ∧ radialSq p < S ^ 2}

/-- Strict bounded whole-space cylinders are open. -/
theorem isOpen_wholeSpaceInnerCylinder α τ S :
    IsOpen (wholeSpaceInnerCylinder (n := n) α τ S) :=
  (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      (isOpen_lt continuous_radialSq continuous_const))

/-- The strict whole-space cylinder lies in its compact closed counterpart. -/
theorem wholeSpaceInnerCylinder_subset_closed α τ S :
    wholeSpaceInnerCylinder (n := n) α τ S ⊆
      movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S ^ 2} := fun p hp => ⟨⟨hp.1.le, hp.2.1.le, subset_closure (mem_movingDomain_iff.mpr (mem_univ _))⟩, hp.2.2.le⟩

/-- Compact radial cylinders are relative neighbourhoods of all points of a whole-space
closed slab, including its time faces. -/
theorem exists_wholeSpace_closedCylinder_mem_nhdsWithin {α τ}
    {p}
    (_hp : p ∈ movingClosedSlab univ (fun _ => 0) α τ) :
    ∃ S, 0 < S ∧ radialSq p < S ^ 2 ∧
      (movingClosedSlab univ (fun _ => 0) α τ ∩
        {p | radialSq p ≤ S ^ 2}) ∈
        𝓝[movingClosedSlab univ (fun _ => (0 : PDE.Vec n)) α τ] p := by
  let S := radialSq p + 1
  have hrad0 : 0 ≤ radialSq p :=
    add_nonneg (PDE.vecNormSq_nonneg _) (PDE.vecNormSq_nonneg _)
  have hrad : radialSq p < S ^ 2 := by nlinarith
  refine ⟨S, by linarith, hrad, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (continuous_radialSq.continuousAt.eventually (gt_mem_nhds hrad)).filter_mono
      nhdsWithin_le_nhds] with q hq hrq
  exact ⟨hq, hrq.le⟩

end

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Weak passage for the actual whole-space ball exhaustion -/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov Set Filter MeasureTheory
open Evolution
open scoped Topology MatrixOrder

section Data

variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n}
variable {b : PDE.Vec n → PDE.Vec n} (hlam : 0 < lam)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hb : HasEuclideanLipschitzDrift Lb b)
variable {ε τ α S0 C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
variable (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
variable (r : ℕ → ℝ) (hrlim : Tendsto r atTop atTop) (v : ℕ → KineticPoint n → ℝ)
variable (hv : ∀ j, IsClassicalViscousTerminalSolution (PDE.euclideanBall 0 (r j))
  (fun _ => 0) B b ε τ F (v j))
variable (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
variable (hbs : IsSmoothDrift b)
include hBs hBsym hbs
include hlam hB hb hε hε1 hC hFC hrlim hv

/-- The actual expanding-ball limit satisfies the regularized weak equation on
strict bounded whole-space cylinders. No weak equation or limit estimate is assumed. -/
theorem weakRegularized_wholeSpace_ball_limit :
    IsKineticWeakRegularizedSolution B b ε (wholeSpaceInnerCylinder α τ S0)
      (fun p => limUnder atTop (fun j => v j p)) (fun _ => 0) := by
  let U := wholeSpaceInnerCylinder (n := n) α τ S0
  let K := movingClosedSlab univ (fun _ : ℝ => (0 : PDE.Vec n)) α τ ∩
    {p | radialSq p ≤ S0 ^ 2}
  have hU : IsOpen U := isOpen_wholeSpaceInnerCylinder α τ S0
  have hUK : U ⊆ K := wholeSpaceInnerCylinder_subset_closed α τ S0
  refine ⟨((tendstoUniformlyOn_wholeSpace_ball_solutions (α := α) (S0 := S0)
    hlam hB hb hε.le hε1 hC F hFC r hrlim v hv).2.1.mono hUK).locallyIntegrableOn hU.measurableSet, ?_⟩
  intro ψ hψ hc hs
  let φ p := regularizedAdjoint B b ε ψ
    ((evolutionHomeomorph n).symm p)
  have hzeroU p (hp : p ∉ U) : φ p = 0 := by
    apply regularizedAdjoint_eq_zero_of_notMem_tsupport
    intro hx
    exact hp (by simpa using hs hx)
  have hzeroK p (hp : p ∉ K) :=
    hzeroU p (fun h => hp (hUK h))
  have hInt :
    Tendsto (fun j => ∫ p in movingClosedSlab univ (fun _ => 0) α τ ∩
    {p | radialSq p ≤ S0 ^ 2}, v j p * φ p) atTop
    (𝓝 (∫ p in movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S0 ^ 2},
      limUnder atTop (v · p) * φ p)) := by
    have hφ := (contDiff_regularizedAdjoint hBs hbs hψ ε).continuous.comp (evolutionHomeomorph n).symm.continuous
    let K := movingClosedSlab univ (fun _ : ℝ => (0 : PDE.Vec n)) α τ ∩
      {p | radialSq p ≤ S0 ^ 2}
    have hK : IsCompact K := isCompact_movingClosedSlab_inter continuous_const α τ S0
    have hU := (tendstoUniformlyOn_wholeSpace_ball_solutions (α := α) (S0 := S0)
      hlam hB hb hε.le hε1 hC F hFC r hrlim v hv).1
    have hnear :=
      hrlim.eventually (eventually_gt_atTop |S0|)
    have hclosed j hj :
        K ⊆ evolutionPastClosedCylinder (PDE.euclideanBall 0 (r j)) (fun _ => 0) τ :=
      fun p hp => ⟨hp.1.2.1, subset_closure (mem_movingBall_of_radialSq_le
        (abs_nonneg S0) hj (by simpa using show radialSq p ≤ S0 ^ 2 from hp.2))⟩
    apply tendsto_integral_filter_of_dominated_convergence (C * |φ ·|)
    · exact hnear.mono fun j hj => ((hv j).2.1.mono (hclosed j hj) |>.mul
        hφ.continuousOn).aestronglyMeasurable hK.measurableSet
    · refine hnear.mono fun j hj => ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
      have hbnd := classical_abs_le_const (PDE.isOpen_euclideanBall 0 (r j)) continuous_const
        hlam hB hb hε.le hε1 (hv j) hFC p (hclosed j hj hp)
      rw [Real.norm_eq_abs, abs_mul]
      bound
    · exact (continuous_const.mul hφ.abs).continuousOn.integrableOn_compact hK
    · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
      exact (hU.tendsto_at hp).mul tendsto_const_nhds
  have hIz : ∀ᶠ j : ℕ in atTop, (∫ p in K, v j p * φ p) = 0 := by
    filter_upwards [hrlim.eventually (eventually_gt_atTop |S0|)] with j hj
    let V := evolutionHomeomorph n ⁻¹' U
    have hV := hU.preimage (evolutionHomeomorph n).continuous
    have hball p (hp : p ∈ U) :=
      mem_movingBall_of_radialSq_le (abs_nonneg S0) hj
        (by simpa using (show radialSq p < S0 ^ 2 from hp.2.2).le)
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (v j ∘ evolutionHomeomorph n) V :=
      (hv j).2.2.1.comp (evolutionProdCLE n).contDiff.contDiffOn
        (fun x hx => ⟨hx.2.1, hball _ hx⟩)
    have hop : ∀ x ∈ V, regularizedOperator B b ε (v j ∘ evolutionHomeomorph n) x = 0 := by
      intro x hx
      rw [regularizedOperator_comp ε ((hsm.contDiffAt (hV.mem_nhds hx)).of_le (by norm_num))]
      exact (hv j).2.2.2.1 _ ⟨hx.2.1, hball _ hx⟩
    have heU : (∫ p in U, v j p * φ p) = 0 := by
      have ht := setIntegral_comp_evolutionHomeomorph (fun p => v j p * φ p) U
      simp only [φ, Homeomorph.symm_apply_apply] at ht
      refine ht.symm.trans ?_
      change (∫ x in V, (v j ∘ evolutionHomeomorph n) x *
        regularizedAdjoint B b ε ψ x) = 0
      rw [integral_regularizedAdjoint_contDiffOn hV hBs hBsym hbs ε hsm ψ hψ hc hs]
      exact (setIntegral_congr_fun hV.measurableSet
        (fun x hx => by rw [hop x hx, zero_mul])).trans (by simp only [integral_zero])
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [hzeroK p hp, mul_zero])]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [hzeroU p hp, mul_zero])] at heU
    exact heU
  have heLim :=
    tendsto_nhds_unique hInt (tendsto_const_nhds.congr' (hIz.mono fun j hj => hj.symm))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p hp => by rw [hzeroK p hp, mul_zero])] at heLim
  simp
  change (∫ p in U, limUnder atTop (v · p) * φ p) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p hp => by rw [hzeroU p hp, mul_zero])]
  exact heLim

end Data

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Classical regularity of the actual whole-space ball exhaustion -/

/-! # Whole-past classical recovery for the actual expanding-ball limit -/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov Set Filter MeasureTheory
open Evolution
open scoped Topology MatrixOrder

/-- Translating the whole diffused space leaves the actual moving domain equal to univ. -/
theorem movingDomain_univ_eq {n} (Γ : ℝ → PDE.Vec n) t :
    movingDomain univ Γ t = univ := by
  ext y
  rw [mem_movingDomain_iff]
  rfl

section Data

variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n}
variable {b : PDE.Vec n → PDE.Vec n} (hlam : 0 < lam)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hb : HasEuclideanLipschitzDrift Lb b)
variable {ε τ α S0 C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
variable (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
variable (r : ℕ → ℝ) (hrlim : Tendsto r atTop atTop) (v : ℕ → KineticPoint n → ℝ)
variable (hv : ∀ j, IsClassicalViscousTerminalSolution (PDE.euclideanBall 0 (r j))
  (fun _ => 0) B b ε τ F (v j))
variable (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
variable (hbs : IsSmoothDrift b)
include hBs hBsym hbs
include hlam hB hb hε hε1 hC hFC hrlim hv

/-- The actual expanding-ball limit is a bounded classical whole-space solution,
including its exact terminal values, relative to the explicit Hörmander input. -/
theorem isClassicalViscousTerminalSolution_wholeSpace_ball_limit :
    IsClassicalViscousTerminalSolution univ (fun _ => 0) B b ε τ F
      (fun p => limUnder atTop (fun j => v j p)) ∧
    ∀ p ∈ evolutionPastClosedCylinder univ (fun _ => 0) τ,
      |limUnder atTop (fun j => v j p)| ≤ C := by
  let f (p : KineticPoint n) := limUnder atTop (fun j => v j p)
  have hUnif (α S : ℝ) := tendstoUniformlyOn_wholeSpace_ball_solutions (α := α) (S0 := S)
    hlam hB hb hε.le hε1 hC F hFC r hrlim v hv
  have hLocal (α S : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((fun p => limUnder atTop (fun j => v j p)) ∘
      evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' wholeSpaceInnerCylinder α τ S) ∧
    ∀ p ∈ wholeSpaceInnerCylinder α τ S,
      viscousTransportedOperator B b ε (fun p => limUnder atTop (fun j => v j p)) p = 0 := by
    let U := wholeSpaceInnerCylinder (n := n) α τ S
    let f (p : KineticPoint n) := limUnder atTop (fun j => v j p)
    have hU : IsOpen U := isOpen_wholeSpaceInnerCylinder α τ S
    have hV := hU.preimage
      (evolutionHomeomorph n).continuous
    have hw := weakRegularized_wholeSpace_ball_limit (α := α) (S0 := S)
      hlam hB hb hε hε1 hC F hFC r hrlim v hv hBs hBsym hbs
    obtain ⟨w, hws, hae⟩ := exists_smooth_viscous_kinetic_representative
      hlam hBs hB hbs U hU ε hε f hw
    have heq := eqOn_of_ae_eq_of_continuousOn_kinetic hU
      (((tendstoUniformlyOn_wholeSpace_ball_solutions (α := α) (S0 := S)
        hlam hB hb hε.le hε1 hC F hFC r hrlim v hv).2.1.mono
          (wholeSpaceInnerCylinder_subset_closed α τ S)).comp (evolutionHomeomorph n).continuous.continuousOn (fun _ hx => hx)) hws.continuousOn hae
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ evolutionHomeomorph n)
        (evolutionHomeomorph n ⁻¹' U) := hws.congr (fun _ hx => heq hx)
    have hOp := regularizedOperator_eq_zero_of_smooth_weak hV hBs hBsym hbs ε hsm
      ((isWeakRegularizedSolution_comp_iff B b ε U f (fun _ => 0)).mpr hw)
    refine ⟨hsm, ?_⟩
    intro p hp
    let x := (evolutionHomeomorph n).symm p
    have hx : x ∈ evolutionHomeomorph n ⁻¹' U := by
      change _ ∈ U
      simpa [x, Homeomorph.apply_symm_apply] using hp
    have hz := hOp x hx
    rw [regularizedOperator_comp ε ((hsm.contDiffAt (hV.mem_nhds hx)).of_le (by norm_num))] at hz
    simpa [x, Homeomorph.apply_symm_apply, viscousTransportedOperator] using hz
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
    have hslab : movingClosedSlab univ (fun _ : ℝ => (0 : PDE.Vec n)) α τ ∈
        𝓝[evolutionPastClosedCylinder univ (fun _ => 0) τ] p := by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_time.continuousAt.eventually (lt_mem_nhds (by
          linarith : α < p.time))).filter_mono nhdsWithin_le_nhds]
        with q hq ht
      exact ⟨ht.le, hq.1, hq.2⟩
    have hKe : ∀ᶠ q in 𝓝[movingClosedSlab univ
        (fun _ : ℝ => (0 : PDE.Vec n)) α τ] p,
        q ∈ movingClosedSlab univ (fun _ : ℝ => (0 : PDE.Vec n)) α τ ∩
          {p | radialSq p ≤ S ^ 2} := hKmem
    exact hc.mono_of_mem_nhdsWithin (hKe.filter_mono (nhdsWithin_le_of_mem hslab))
  · intro q hq
    let p : KineticPoint n := ⟨q.1, q.2.1, q.2.2⟩
    let α := p.time - 1
    let S := radialSq p + 1
    have hrad0 : 0 ≤ radialSq p :=
      add_nonneg (PDE.vecNormSq_nonneg _) (PDE.vecNormSq_nonneg _)
    let x := (evolutionProdCLE n).symm q
    have hxp : evolutionHomeomorph n x = p := by
      apply (KineticPoint.equivProd n).injective
      exact (evolutionProdCLE n).apply_symm_apply q
    have hc := ((hLocal α S).1.contDiffAt (((isOpen_wholeSpaceInnerCylinder (n := n) α τ S).preimage
      (evolutionHomeomorph n).continuous).mem_nhds (by
      change _ ∈ wholeSpaceInnerCylinder α τ S
      rw [hxp]
      exact ⟨by linarith, hq.1, by nlinarith⟩))).comp q
      (evolutionProdCLE n).symm.contDiff.contDiffAt
    have hfun : (f ∘ evolutionHomeomorph n) ∘ (evolutionProdCLE n).symm =
        fun q => f ⟨q.1, q.2.1, q.2.2⟩ := by
      funext q
      apply congrArg f
      apply (KineticPoint.equivProd n).injective
      exact (evolutionProdCLE n).apply_symm_apply q
    rw [hfun] at hc
    exact hc.contDiffWithinAt
  · intro p hp
    let S := radialSq p + 1
    have hrad0 : 0 ≤ radialSq p :=
      add_nonneg (PDE.vecNormSq_nonneg _) (PDE.vecNormSq_nonneg _)
    exact (hLocal (p.time - 1) S).2 p
      ⟨by linarith, hp.1, by nlinarith⟩
  · intro p hp
    let α := τ - 1
    obtain ⟨S, -, hrad, -⟩ := exists_wholeSpace_closedCylinder_mem_nhdsWithin
      (hcl p hp.1.le)
    have he : ∀ᶠ j : ℕ in atTop, v j p = F (p.position, p.velocity) := by
      filter_upwards [hrlim.eventually (eventually_gt_atTop |S|)] with j hj
      have hi := mem_movingBall_of_radialSq_le (abs_nonneg S) hj
        (by simpa using hrad.le)
      exact (hv j).2.2.2.2.1 p
        ⟨hp.1, subset_closure hi⟩
    refine tendsto_nhds_unique ((hUnif α S).1.tendsto_at ?_)
      (tendsto_const_nhds.congr' (he.mono fun j hj => hj.symm))
    refine ⟨⟨by rw [hp.1]; linarith, hp.1.le, ?_⟩, hrad.le⟩
    rw [movingDomain_univ_eq, closure_univ]
    trivial
  · intro p hp
    have hfr := hp.2
    rw [movingDomain_univ_eq, frontier_univ] at hfr
    exact hfr.elim

end Data

end HypoellipticAleksandrov.KineticAleksandrov

/-! # The full moving-ball branch of the exhaustion limit, including arbitrary centres -/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter Evolution
open scoped Topology MatrixOrder

section
variable {n : ℕ}

/-- A moving ball with centre c is the zero-centred ball moved by the curve Γ + c. -/
theorem movingDomain_ball_add_const (c : PDE.Vec n) r0
    Γ σ :
    movingDomain (PDE.euclideanBall c r0) Γ σ =
      movingDomain (PDE.euclideanBall 0 r0) (fun s => Γ s + c) σ := by
  ext y
  simp [mem_movingDomain_euclideanBall_iff, add_zero]

/-- Moving the constant ball centre into the centre curve preserves the entire
classical viscous terminal-solution predicate, with coefficients and operator unchanged. -/
theorem isClassicalViscousTerminalSolution_ball_add_const_iff
    c r0 Γ
    (B : FullKineticCoefficient n) b ε τ
    F v :
    IsClassicalViscousTerminalSolution (PDE.euclideanBall c r0) Γ B b ε τ F v ↔
      IsClassicalViscousTerminalSolution (PDE.euclideanBall 0 r0)
        (fun s => Γ s + c) B b ε τ F v := by
  simp only [IsClassicalViscousTerminalSolution, evolutionPastClosedCylinder,
    evolutionPastInteriorRaw, evolutionPastOpenCylinder, evolutionTerminalClosure,
    evolutionLateralFrontier, movingDomain_ball_add_const c r0 Γ]

end

/-- The ball branch of the exhaustion limit with arbitrary centre: actual bounded classical
viscous evolution and uniqueness, relative to explicit Lieberman and Hörmander inputs. -/
theorem exists_viscous_terminalSolution_ball
    {n : ℕ} (hn : 1 ≤ n) {lam Lam m Lb : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ Lb) {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n} (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B) (hB : HasEverywhereLoewnerBounds lam Lam B) (hbs : IsSmoothDrift b) (hb : HasEuclideanLipschitzDrift Lb b) (hbco : HasUnitDirectionDriftCoercivity m b) {c : PDE.Vec n} {Γ : ℝ → PDE.Vec n} (hΓ : IsContinuousPiecewiseC1 Γ) {r0 : ℝ} (hr0 : 0 < r0)
    τ F
    (hF : IsSmoothCompactTerminalDatum (PDE.euclideanBall c r0) Γ τ F)
    ε (hε : 0 < ε) (hε1 : ε ≤ 1)
    C (hC : 0 ≤ C) (hFC : ∀ q, |F q| ≤ C) :
    ∃ v,
      IsClassicalViscousTerminalSolution (PDE.euclideanBall c r0) Γ B b ε τ F v ∧
      (∀ p ∈ evolutionPastClosedCylinder (PDE.euclideanBall c r0) Γ τ, |v p| ≤ C) ∧
      (∀ w,
        IsClassicalViscousTerminalSolution (PDE.euclideanBall c r0) Γ B b ε τ F w →
          EqOn w v (evolutionPastClosedCylinder (PDE.euclideanBall c r0) Γ τ)) := by
  obtain ⟨v, hv, hbound, huniq⟩ := exists_viscous_terminalSolution_innerBall
    hn hlam hlamLam hm hmLb hBs hBsym hB hbs hb hbco (show IsContinuousPiecewiseC1 (Γ · + c) from by
        refine ⟨hΓ.1.add continuous_const, fun a b hab => ?_⟩
        obtain ⟨N, t, ht, h0, hl, hpiece⟩ := hΓ.2 a b hab
        exact ⟨N, t, ht, h0, hl, fun i => (hpiece i).add contDiffOn_const⟩) hr0
    τ F (by
      simpa [IsSmoothCompactTerminalDatum, evolutionStateSet, movingDomain_ball_add_const] using hF) ε hε hε1 C hC hFC
  have hK : evolutionPastClosedCylinder (PDE.euclideanBall c r0) Γ τ =
      evolutionPastClosedCylinder (PDE.euclideanBall 0 r0) (Γ · + c) τ := by
    simp [evolutionPastClosedCylinder, movingDomain_ball_add_const]
  refine ⟨v, (isClassicalViscousTerminalSolution_ball_add_const_iff
    c r0 Γ B b ε τ F v).mpr hv, ?_, ?_⟩
  · simpa [hK] using hbound
  · intro w hw
    simpa [hK] using huniq w ((isClassicalViscousTerminalSolution_ball_add_const_iff
      c r0 Γ B b ε τ F w).mp hw)

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Constructed whole-space classical viscous evolution

Actual moving-ball solutions are constructed internally from the two explicit
inputs. Their growing radii and pure-growth comparison yield a classical
whole-space limit with the original terminal bound and uniqueness.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter Evolution
open scoped Topology MatrixOrder

/-- The whole-space branch of Actual bounded classical viscous evolution,
relative only to the two analytic hypotheses. -/
theorem exists_viscous_terminalSolution_wholeSpace
    {n : ℕ} (hn : 1 ≤ n) {lam Lam m Lb : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ Lb) {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n} (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B) (hB : HasEverywhereLoewnerBounds lam Lam B) (hbs : IsSmoothDrift b) (hb : HasEuclideanLipschitzDrift Lb b) (hbco : HasUnitDirectionDriftCoercivity m b) {Γ : ℝ → PDE.Vec n} (hΓ : IsContinuousPiecewiseC1 Γ)
    τ F
    (hF : IsSmoothCompactTerminalDatum univ Γ τ F)
    ε (hε : 0 < ε) (hε1 : ε ≤ 1)
    C (hC : 0 ≤ C) (hFC : ∀ q, |F q| ≤ C) :
    ∃ v,
      IsClassicalViscousTerminalSolution univ Γ B b ε τ F v ∧
      (∀ p ∈ evolutionPastClosedCylinder univ Γ τ, |v p| ≤ C) ∧
      (∀ w,
        IsClassicalViscousTerminalSolution univ Γ B b ε τ F w →
          EqOn w v (evolutionPastClosedCylinder univ Γ τ)) := by
  obtain ⟨Z0, hZ0⟩ := hF.2.1.bddAbove_image
    (PDE.continuous_vecEuclideanNorm.comp continuous_fst).continuousOn
  let Z := max Z0 0
  have hZ : 0 ≤ Z := le_max_right _ _
  let r (j : ℕ) := Z + j + 1
  have hr j : 0 < r j := by positivity
  have hrZ (j : ℕ) : Z < r j := by
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have hΓ0 : IsContinuousPiecewiseC1 (fun _ => (0 : PDE.Vec n)) :=
    isContinuousPiecewiseC1_of_contDiff contDiff_const
  have hex (j : ℕ) : ∃ v,
      IsClassicalViscousTerminalSolution (PDE.euclideanBall 0 (r j))
        (fun _ => 0) B b ε τ F v := by
    obtain ⟨v, hv, -, -⟩ := exists_viscous_terminalSolution_innerBall
      hn hlam hlamLam hm hmLb hBs hBsym hB hbs hb hbco hΓ0 (hr j)
      τ F (by
        refine ⟨hF.1, hF.2.1, fun q hq => ⟨?_, mem_univ _⟩⟩
        apply (mem_movingBall_iff_norm_lt (hr j)).mpr
        simp [sub_zero]
        exact ((hZ0 ⟨q, hq, rfl⟩).trans (le_max_left _ _)).trans_lt (hrZ j)) ε hε hε1 C hC hFC
    exact ⟨v, hv⟩
  choose v hv using hex
  obtain ⟨hf, hbound⟩ := isClassicalViscousTerminalSolution_wholeSpace_ball_limit
    hlam hB hb hε hε1 hC F hFC r (tendsto_atTop_mono
      (fun j => by linarith) tendsto_natCast_atTop_atTop) v hv hBs hBsym hbs
  have hsame w :
      IsClassicalViscousTerminalSolution univ Γ B b ε τ F w ↔
        IsClassicalViscousTerminalSolution univ (fun _ => 0) B b ε τ F w := by
    simp [IsClassicalViscousTerminalSolution, evolutionPastClosedCylinder,
      evolutionPastInteriorRaw, evolutionPastOpenCylinder, evolutionTerminalClosure,
      evolutionLateralFrontier, movingDomain_univ_eq]
  have hK : evolutionPastClosedCylinder univ Γ τ =
      evolutionPastClosedCylinder univ (fun _ => 0) τ := by
    simp [evolutionPastClosedCylinder, movingDomain_univ_eq]
  have hfΓ := (hsame _).mpr hf
  refine ⟨fun p => limUnder atTop (v · p), hfΓ, ?_, ?_⟩
  · simpa [hK] using hbound
  · intro w hw
    exact classical_unique isOpen_univ hΓ.1 hlam hB hb hε.le hε1 hw hfΓ

end HypoellipticAleksandrov.KineticAleksandrov

/-! # The bounded one-dimensional interval branch of the exhaustion limit -/

/-!
# Actual classical viscous terminal evolution by exhaustion

For every source-admissible domain, the actual finite Dirichlet construction,
proved comparison estimates, locally uniform convergence, compact-test passage,
Hörmander regularity, boundary continuity and finite-past gluing yield the literal
classical terminal-solution predicate with the original bound and uniqueness.

Classical Dirichlet solvability (Lieberman, Theorem 5.14) and Hörmander's theorem remain
explicit hypotheses. This is
a classical viscous evolution result relative to those hypotheses.
-/

