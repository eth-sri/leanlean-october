module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMass
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.DualityPotential
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelWeak
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalIteration
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
import HypoellipticAleksandrov.KineticAleksandrov.Occupation.ParabolicDuhamelTerminal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE Real
open HypoellipticAleksandrov Set

variable (H : Interval)

section
open MeasureTheory Evolution Occupation SectionTwo
private theorem integrableOn_weak_mul_test {U : Set (EvolutionVec 1)}
    {u ψ : EvolutionVec 1 → ℝ} (hu : LocallyIntegrableOn u U volume)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    IntegrableOn (fun x => u x * ψ x) U volume := by
  have hi := hu.integrableOn_compact_subset hs hc.isCompact
  have hm := hi.mul_continuousOn hψ.continuousOn hc.isCompact
  have hglobal : Integrable (fun x => u x * ψ x) volume := by
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp hm
    intro x hx
    exact tsupport_mul_subset_right (subset_closure hx)
  exact hglobal.integrableOn

section
variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)

/-- Weak transported equations restrict to any smaller domain. -/
theorem weak_solution_restrict
    {U D : Set (EvolutionVec 1)} (hDU : D ⊆ U) {u g : EvolutionVec 1 → ℝ}
    (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u g) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) D u g := by
  refine ⟨hu.1.mono_set hDU, ?_⟩
  intro ψ hψ hc hs
  have hl : ∀ x ∉ D,
      u x * transportedAdjoint (evolutionCoefficient A.a) (identityDrift 1) ψ x = 0 := by
    intro x hx
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun h => hx (hs h)), mul_zero]
  have hr : ∀ x ∉ D, g x * ψ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  have heq := hu.2 ψ hψ hc (hs.trans hDU)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hl x (fun h => hx (hDU h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hr x (fun h => hx (hDU h)))] at heq
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr]
  exact heq

/-- Two weak transported solutions with the same source have homogeneous difference. -/
theorem weak_same_source_sub
    {U : Set (EvolutionVec 1)} {u v g : EvolutionVec 1 → ℝ}
    (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u g)
    (hv : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U v g) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U
      (fun x => u x - v x) (fun _ => 0) := by
  refine ⟨hu.1.sub hv.1, ?_⟩
  intro ψ hψ hc hs
  have hLc := (contDiff_transportedAdjoint (evolutionCoefficient_smooth A)
    (identityDrift_smooth 1) hψ).continuous
  have hLk := hasCompactSupport_transportedAdjoint
    (B := evolutionCoefficient A.a) (b := identityDrift 1) hc
  have hLs : tsupport (transportedAdjoint (evolutionCoefficient A.a)
      (identityDrift 1) ψ) ⊆ U := by
    refine (closure_minimal ?_ (isClosed_tsupport ψ)).trans hs
    intro x hx
    by_contra hn
    exact hx (transportedAdjoint_eq_zero_of_notMem_tsupport ψ hn)
  have hiu := integrableOn_weak_mul_test hu.1 hLc hLk hLs
  have hiv := integrableOn_weak_mul_test hv.1 hLc hLk hLs
  simp_rw [sub_mul]
  rw [integral_sub hiu hiv, hu.2 ψ hψ hc hs, hv.2 ψ hψ hc hs, sub_self]
  simp

end

section
variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (A : SmoothAutonomous lam Lam) {U : Set (EvolutionVec 1)} (hU : IsOpen U) {u : EvolutionVec 1 → ℝ} (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u (fun _ => 0))
include hH Lam hlam hU hu

/-- The homogeneous weak difference has a smooth almost-everywhere representative. -/
theorem homogeneous_weak_smooth_representative :
    ∃ f : EvolutionVec 1 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      u =ᵐ[volume.restrict U] f := by
  exact exists_smooth_representative_transported_source hH hlam
    (evolutionCoefficient_smooth A) (evolutionCoefficient_bounds A)
    (identityDrift_smooth 1) zero_lt_one (identityDrift_bounds 1).2 hU hu
    contDiffOn_const

/-- A continuous homogeneous weak solution is pointwise smooth on its open domain. -/
theorem homogeneous_weak_contDiffOn (hc : ContinuousOn u U) :
    ContDiffOn ℝ (⊤ : ℕ∞) u U := by
  obtain ⟨f, hf, hae⟩ := homogeneous_weak_smooth_representative hH hlam A hU hu
  have heq := Measure.eqOn_open_of_ae_eq hae hU hc hf.continuousOn
  exact hf.congr (fun x hx => heq hx)

/-- The smooth representative of a homogeneous weak solution solves the equation pointwise. -/
theorem homogeneous_weak_smooth_solution :
    ∃ f : EvolutionVec 1 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      u =ᵐ[volume.restrict U] f ∧
      ∀ x ∈ U, transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f x = 0 := by
  obtain ⟨f, hf, hae⟩ := homogeneous_weak_smooth_representative hH hlam A hU hu
  have hw : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U
      f (fun _ => 0) := by
    refine ⟨hf.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
    intro ψ hψ hc hs
    refine (integral_congr_ae ?_).trans (hu.2 ψ hψ hc hs)
    filter_upwards [hae] with x hx
    rw [hx]
  exact ⟨f, hf, hae, duhamel_operator_eq_of_smooth_weak hU
    (evolutionCoefficient_smooth A) (evolutionCoefficient_symmetric A.a)
    (identityDrift_smooth 1) hf continuousOn_const hw⟩
end

end

section
open MeasureTheory SectionTwo Evolution Occupation
variable {d : ℕ}

/-- Full kinetic integration by parts, with all jets discharged by interior smoothness. -/
theorem integral_transportedAdjoint_contDiffOn_two {U : Set (EvolutionVec d)} (hU : IsOpen U)
    {B : FullKineticCoefficient d} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B)
    {b : Vec d → Vec d} (hb : IsSmoothDrift b)
    {u : EvolutionVec d → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (ψ : EvolutionVec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, u x * transportedAdjoint B b ψ x) =
      ∫ x in U, transportedOperator B b u x * ψ x := by
  let D (v : EvolutionVec d) (f : EvolutionVec d → ℝ) (x : EvolutionVec d) :=
    fderiv ℝ f x v
  have hd : ∀ v, ContDiffOn ℝ 1 (D v u) U :=
    fun v => (hu.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hdd : ∀ v w, ContDiffOn ℝ 0 (D w (D v u)) U :=
    fun v w => ((hd v).fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hline : ∀ v x, x ∈ U → HasLineDerivAt ℝ u (D v u x) x v := by
    intro v x hx
    exact ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      ).hasFDerivAt.hasLineDerivAt v
  have hline2 : ∀ v w x, x ∈ U →
      HasLineDerivAt ℝ (D v u) (D w (D v u) x) x w := by
    intro v w x hx
    exact (((hd v).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      ).hasFDerivAt.hasLineDerivAt w
  have key := integral_regularizedAdjoint_of_jets B b 0 hB hb u (D basisT u)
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
  simp only [regularizedAdjoint, zero_mul, add_zero] at key
  refine key.trans (setIntegral_congr_fun hU.measurableSet fun x _ => ?_)
  congr 1
  dsimp only [D, transportedOperator]
  congr 1
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact congrFun (congrFun (hBs (timeCoord d x) (diffusedCoord d x)
    (transportedCoord d x)) i) j

/-- The literal scalar kinetic operator of a C² function is continuous. -/
theorem continuous_transportedOperator_c2 {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    {f : EvolutionVec 1 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f) := by
  have hd (v : EvolutionVec 1) : ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
    contDiffOn_univ.mp
      ((hf.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)).clm_apply contDiffOn_const)
  have hdd (v w : EvolutionVec 1) :
      Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x w) :=
    (contDiffOn_univ.mp
      (((hd v).contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)).clm_apply
        contDiffOn_const) : ContDiff ℝ 0 _).continuous
  unfold transportedOperator
  refine ((hd basisT).continuous.add ?_).add ?_
  · apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((evolutionCoefficient_smooth A) i j).comp
      (evolutionProdCLE 1).contDiff).continuous.mul (hdd (basisV j) (basisV i))
  · apply continuous_finsetSum
    intro i _
    exact (((contDiff_pi.mp (identityDrift_smooth 1)) i).comp
      (diffusedCoord 1).contDiff).continuous.mul (hd (basisZ i)).continuous

/-- Outside a test's closed support all terms of its actual operator vanish. -/
theorem transportedOperator_eq_zero_of_notMem_tsupport {f : EvolutionVec 1 → ℝ}
    {x : EvolutionVec 1} (hx : x ∉ tsupport f) (B : FullKineticCoefficient 1)
    (b : Vec 1 → Vec 1) : transportedOperator B b f x = 0 := by
  have h0 := fderiv_of_notMem_tsupport ℝ hx
  have hn : x ∉ tsupport (fun y => fderiv ℝ f y (basisV (0 : Fin 1))) :=
    fun h => hx (tsupport_fderiv_apply_subset ℝ (basisV 0) h)
  have h1 := fderiv_of_notMem_tsupport ℝ hn
  simp only [transportedOperator, Fin.sum_univ_one, h0, h1,
    zero_apply, mul_zero, add_zero]

/-- A C² test satisfies the weak equation for its actual kinetic operator. -/
theorem c2_isWeakTransportedSolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    {U : Set (EvolutionVec 1)} (hU : IsOpen U) {u : EvolutionVec 1 → ℝ}
    (hu : ContDiffOn ℝ 2 u U) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u
      (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) u) := by
  refine ⟨hu.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
  intro ψ hψ hc hs
  exact integral_transportedAdjoint_contDiffOn_two hU (evolutionCoefficient_smooth A)
    (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1) hu ψ hψ hc hs
end

section
open MeasureTheory HypoellipticAleksandrov.KineticAleksandrov.SectionTwo Evolution Occupation
open scoped Topology
/-- Closing the native interval gives precisely the scalar endpoint inequalities. -/
theorem intervalDomain_closure_bounds {v : Vec 1}
    (hv : v ∈ closure (intervalDomain H)) : H.lo ≤ v 0 ∧ v 0 ≤ H.hi := by
  constructor
  · exact closure_minimal (fun y hy =>
      (mem_oneDimensionalAxisBox_iff.mp hy).1.le)
      (isClosed_le continuous_const (continuous_apply 0)) hv
  · exact closure_minimal (fun y hy =>
      (mem_oneDimensionalAxisBox_iff.mp hy).2.le)
      (isClosed_le (continuous_apply 0) continuous_const) hv

/-- The literal interval barrier is continuous on spacetime. -/
theorem stripQuadraticBarrier_continuous (lam : ℝ) :
    Continuous (stripQuadraticBarrier H lam) := by
  have heq :=
    funext (stripQuadraticBarrier_eq H lam)
  rw [heq]
  have hv : Continuous (fun p : Point => p.position 0) :=
    (continuous_apply 0).comp continuous_position
  exact ((hv.sub continuous_const).mul (continuous_const.sub hv)).div_const _

private theorem sliceRegular_of_smooth {u : Point → ℝ} {D : Set Point}
    (hD : IsOpen D)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D)) (p : Point) (hp : p ∈ D) :
    IsSliceRegularAt u p := by
  have hx : (evolutionHomeomorph 1).symm p ∈ evolutionHomeomorph 1 ⁻¹' D := by
    simpa using hp
  have hj := hu.contDiffAt
    ((hD.preimage (evolutionHomeomorph 1).continuous).mem_nhds hx)
  have h := (hj.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      (p.time, p.position, p.velocity) (evolutionProdCLE 1).symm.contDiff.contDiffAt
  apply IsSliceRegularAt.of_contDiffAt
  have heq : (fun q => (u ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm q)) =
      rawLift u := by
    funext q
    simp [evolutionHomeomorph, rawLift, KineticPoint.homeomorphProd,
      KineticPoint.isometryEquivProd, KineticPoint.equivProd]
    rfl
  change ContDiffAt ℝ 2
    (fun q => (u ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm q))
    (p.time, p.position, p.velocity) at h
  rwa [heq] at h

/-- The exact `1/(2 lambda)` barrier bounds each nonnegative compact interior unit source. -/
theorem strip_duhamel_le_quadratic
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (g : Point → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g)) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T)
    (p₀ : Point) (hp₀ : p₀ ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    duhamelPotential E.2 T g p₀ ≤ stripQuadraticBarrier H lam p₀ := by
  obtain ⟨⟨-, C, -, hCb⟩, -, hsm, -, heq, hc, ht, hl, -⟩ :=
    kinetic_duhamel hH (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T g hgn hgs hgc hgU
  have hΩ := isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)
  have hD := isOpen_duhamelCylinder (γ := fun _ => 0) hΩ continuous_const T
  have hs : ∀ a, movingClosedSlab (intervalDomain H) (fun _ => 0) a T ⊆
      evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T :=
    fun _ _ hp => ⟨hp.2.1, hp.2.2⟩
  have ha : ∀ a, movingActiveSlab (intervalDomain H) (fun _ => 0) a T ⊆
      evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T :=
    fun _ _ hp => ⟨hp.2.1, hp.2.2⟩
  have hq : ∀ a, ∀ p ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) a T,
      0 ≤ stripQuadraticBarrier H lam p := by
    intro a p hp
    apply stripQuadraticBarrier_nonneg H hlam p
    apply intervalDomain_closure_bounds H
    simpa only [mem_closure_movingDomain_iff, sub_zero] using hp.2.2
  have hreg := fun p hp => sliceRegular_of_smooth hD hsm p (ha p₀.time hp)
  have hmax := growth_comparison hΩ continuous_const hlam (evolutionCoefficient_bounds A)
    (identityDrift_bounds 1).1 (le_refl 0) zero_le_one
    (a := p₀.time) (T := T) (u := fun p => duhamelPotential E.2 T g p -
      stripQuadraticBarrier H lam p)
    ⟨C, fun p hp => by
      have h1 := le_abs_self (duhamelPotential E.2 T g p)
      have h2 := hCb p
      have h3 := hq p₀.time p hp
      linarith⟩
    ((hc.mono (hs p₀.time)).sub (stripQuadraticBarrier_continuous H lam).continuousOn)
    (fun p hp => (hreg p hp).sub (stripQuadraticBarrier_regular H lam p))
    (fun p hp => by
      rw [viscousTransportedOperator_sub (hreg p hp) (stripQuadraticBarrier_regular H lam p),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero,
        heq p (ha p₀.time hp), stripQuadraticBarrier_operator]
      have hb := (A.bounds (p.velocity 0) (p.position 0)).1
      have hv : 1 ≤ A.a (p.velocity 0) (p.position 0) / lam :=
        (le_div_iff₀ hlam).2 (by simpa using hb)
      rw [neg_div]
      linarith [hg1 p])
    (fun p hp hpt => by rw [ht p hpt]; linarith [hq p₀.time p hp])
    (fun p hp hpf => by rw [hl p hpf]; linarith [hq p₀.time p hp])
  have hp : p₀ ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) p₀.time T :=
    ⟨le_rfl, hp₀.1.le, subset_closure hp₀.2⟩
  exact sub_nonpos.mp (hmax p₀ hp)
end

section
open MeasureTheory Parabolic SectionTwo Evolution Occupation
/-- Joint native smoothness supplies the slice regularity used by comparison. -/
theorem reconstruction_slice_regular_of_contDiffOn {u : Point → ℝ} {D : Set Point}
    (hD : IsOpen D)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D)) (p : Point) (hp : p ∈ D) :
    IsSliceRegularAt u p := by
  have hx : (evolutionHomeomorph 1).symm p ∈ evolutionHomeomorph 1 ⁻¹' D := by
    simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hp
  have hj := hu.contDiffAt
    ((hD.preimage (evolutionHomeomorph 1).continuous).mem_nhds hx)
  have h := (hj.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
    (p.time, p.position, p.velocity) (evolutionProdCLE 1).symm.contDiff.contDiffAt
  apply IsSliceRegularAt.of_contDiffAt
  have heq : (fun q => (u ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm q)) =
      rawLift u := by
    funext q
    simp [evolutionHomeomorph, rawLift, KineticPoint.homeomorphProd,
      KineticPoint.isometryEquivProd, KineticPoint.equivProd]
    rfl
  change ContDiffAt ℝ 2
    (fun q => (u ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm q))
    (p.time, p.position, p.velocity) at h
  rwa [heq] at h

/-- A nonnegative supersolution bounds the actual compact interior source potential. -/
theorem reconstruction_duhamel_le_barrier
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (g q : Point → ℝ)
    (hgn : ∀ p, 0 ≤ g p)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g)) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T)
    (hqc : Continuous q) (hqr : ∀ p, IsSliceRegularAt q p)
    (hqn : ∀ p ∈ evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T, 0 ≤ q p)
    (hqo : ∀ p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T,
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) q p ≤ -g p)
    (p₀ : Point) (hp₀ : p₀ ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    duhamelPotential E.2 T g p₀ ≤ q p₀ := by
  obtain ⟨⟨-, C, -, hCb⟩, -, hsm, -, heq, hc, ht, hl, -⟩ :=
    kinetic_duhamel hH (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T g hgn hgs hgc hgU
  have hΩ := isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)
  have hD := isOpen_duhamelCylinder (γ := fun _ => 0) hΩ continuous_const T
  have hs : movingClosedSlab (intervalDomain H) (fun _ => 0) p₀.time T ⊆
      evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T :=
    fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have ha : movingActiveSlab (intervalDomain H) (fun _ => 0) p₀.time T ⊆
      evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T :=
    fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have hreg := fun p hp => reconstruction_slice_regular_of_contDiffOn hD hsm p (ha hp)
  have hmax := growth_comparison hΩ continuous_const hlam (evolutionCoefficient_bounds A)
    (identityDrift_bounds 1).1 (le_refl 0) zero_le_one
    (a := p₀.time) (T := T) (u := fun p => duhamelPotential E.2 T g p - q p)
    ⟨C, fun p hp => by
      have h1 := (le_abs_self (duhamelPotential E.2 T g p)).trans (hCb p)
      have h2 := hqn p (hs hp)
      linarith only [h1, h2]⟩
    ((hc.mono hs).sub hqc.continuousOn)
    (fun p hp => (hreg p hp).sub (hqr p))
    (fun p hp => by
      rw [viscousTransportedOperator_sub (hreg p hp) (hqr p),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero, heq p (ha hp)]
      have h := hqo p (ha hp)
      linarith only [h])
    (fun p hp hpt => by rw [ht p hpt]; linarith only [hqn p (hs hp)])
    (fun p hp hpf => by rw [hl p hpf]; linarith only [hqn p (hs hp)])
  exact sub_nonpos.mp (hmax p₀ ⟨le_rfl, hp₀.1.le, subset_closure hp₀.2⟩)
end

section
open Parabolic Evolution
/-- Positive exponential weights at the two velocity faces. -/
def reconstructionCollarWeight (H : Interval) (δ v : ℝ) : ℝ :=
  exp ((H.lo - v) / δ) + exp ((v - H.hi) / δ)

/-- Scalar diffused profile of the collar supersolution. -/
def reconstructionCollarProfile (H : Interval) (lam δ v : ℝ) : ℝ :=
  δ ^ 2 / lam * (2 - reconstructionCollarWeight H δ v)

/-- Both exponential weights are strictly positive. -/
theorem reconstructionCollarWeight_nonneg (δ v : ℝ) :
    0 ≤ reconstructionCollarWeight H δ v :=
  add_nonneg (exp_pos _).le (exp_pos _).le

/-- Inside the closed interval each exponential weight is at most one. -/
theorem reconstructionCollarWeight_le_two {δ v : ℝ}
    (hδ : 0 < δ) (hv : H.lo ≤ v ∧ v ≤ H.hi) :
    reconstructionCollarWeight H δ v ≤ 2 := by
  have hl := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.1) hδ.le)
  have hh := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.2) hδ.le)
  exact (add_le_add hl hh).trans_eq (by norm_num)

/-- The collar profile is nonnegative and uniformly small on the closed interval. -/
theorem reconstructionCollarProfile_bounds {lam δ v : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) (hv : H.lo ≤ v ∧ v ≤ H.hi) :
    0 ≤ reconstructionCollarProfile H lam δ v ∧
      reconstructionCollarProfile H lam δ v ≤ 2 * δ ^ 2 / lam := by
  have hc := div_nonneg (sq_nonneg δ) hlam.le
  refine ⟨mul_nonneg hc (sub_nonneg.mpr (reconstructionCollarWeight_le_two H hδ hv)), ?_⟩
  have h := mul_le_mul_of_nonneg_left
    (sub_le_self (2 : ℝ) (reconstructionCollarWeight_nonneg H δ v)) hc
  exact h.trans_eq (by ring)

/-- The two exponential collar weights are globally smooth. -/
theorem reconstructionCollarWeight_smooth (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (reconstructionCollarWeight H δ) :=
  ((contDiff_const.sub contDiff_id).div_const δ).exp.add
    ((contDiff_id.sub contDiff_const).div_const δ).exp

/-- The collar profile is smooth on the whole scalar line. -/
theorem reconstructionCollarProfile_smooth (lam δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (reconstructionCollarProfile H lam δ) :=
  contDiff_const.mul (contDiff_const.sub
    (((contDiff_const.sub contDiff_id).div_const δ).exp.add
      ((contDiff_id.sub contDiff_const).div_const δ).exp))

private theorem collar_left_deriv (δ v : ℝ) :
    HasDerivAt (fun w => exp ((H.lo - w) / δ))
      (exp ((H.lo - v) / δ) * (-1 / δ)) v := by
  simpa using!
    (((hasDerivAt_const v H.lo).sub (hasDerivAt_id v)).div_const δ).exp

private theorem collar_right_deriv (δ v : ℝ) :
    HasDerivAt (fun w => exp ((w - H.hi) / δ))
      (exp ((v - H.hi) / δ) * (1 / δ)) v := by
  simpa using!
    (((hasDerivAt_id v).sub (hasDerivAt_const v H.hi)).div_const δ).exp

private theorem collar_profile_deriv (lam δ v : ℝ) :
    deriv (reconstructionCollarProfile H lam δ) v =
      δ ^ 2 / lam * (exp ((H.lo - v) / δ) - exp ((v - H.hi) / δ)) / δ := by
  have h := ((hasDerivAt_const v (2 : ℝ)).sub
    ((collar_left_deriv H δ v).add (collar_right_deriv H δ v))).const_mul (δ ^ 2 / lam)
  change HasDerivAt (reconstructionCollarProfile H lam δ) _ v at h
  rw [h.deriv]
  ring

/-- The second derivative exactly absorbs the collar weights. -/
theorem reconstructionCollarProfile_secondDeriv (lam : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (v : ℝ) :
    deriv (deriv (reconstructionCollarProfile H lam δ)) v =
      -reconstructionCollarWeight H δ v / lam := by
  have heq :=
    funext (collar_profile_deriv H lam δ)
  rw [heq]
  have h := (((collar_left_deriv H δ v).sub (collar_right_deriv H δ v)).const_mul
    (δ ^ 2 / lam)).div_const δ
  simp at h
  rw [h.deriv]
  unfold reconstructionCollarWeight
  by_cases hl : lam = 0
  · simp [hl]
  · field_simp [hl, ne_of_gt hδ]
    ring

/-- The actual native collar barrier dominates its positive forcing weight. -/
theorem reconstructionCollarProfile_operator_le {lam Lam : ℝ}
    (hlam : 0 < lam) (A : SmoothAutonomous lam Lam) (H : Interval)
    {δ : ℝ} (hδ : 0 < δ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient A.a) (SectionTwo.identityDrift 1)
      (reconstructionProfile (reconstructionCollarProfile H lam δ)) p ≤
        -reconstructionCollarWeight H δ (p.position 0) := by
  rw [reconstructionProfile_operator A.a
    ((reconstructionCollarProfile_smooth H lam δ).of_le (by simp)),
    reconstructionCollarProfile_secondDeriv H lam hδ]
  have hk := reconstructionCollarWeight_nonneg H δ (p.position 0)
  have ha := (A.bounds (p.velocity 0) (p.position 0)).1
  have hr : 1 ≤ A.a (p.velocity 0) (p.position 0) / lam :=
    (le_div_iff₀ hlam).mpr (by simpa only [one_mul] using ha)
  have hm := mul_le_mul_of_nonneg_right hr hk
  calc
    A.a (p.velocity 0) (p.position 0) *
        (-reconstructionCollarWeight H δ (p.position 0) / lam) =
      -(A.a (p.velocity 0) (p.position 0) / lam *
        reconstructionCollarWeight H δ (p.position 0)) := by ring
    _ ≤ -reconstructionCollarWeight H δ (p.position 0) := by
      simpa only [one_mul] using neg_le_neg hm
end

section
open MeasureTheory Filter SectionTwo TheoremA
open scoped Topology ENNReal
/-- Finite-horizon quadratic mass follows from actual compact interior sources by exhaustion. -/
theorem stripGreenOfRealization_quadratic_mass
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    stripGreenOfKernel H E.2 T e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) := by
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  let U := (KineticPoint.equivProd 1).symm ⁻¹' D
  have hD := isOpen_duhamelCylinder
    (γ := fun _ => 0) (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T
  have hU := hD.preimage (KineticPoint.homeomorphProd 1).symm.continuous
  obtain ⟨χ, hχ, hb, -, hcover⟩ := exists_increasing_smooth_interior_cutoffs hU
  let g (n : ℕ) := χ n ∘ KineticPoint.equivProd 1
  have hgc (n : ℕ) :=
    (hχ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd 1)
  have hgs (n : ℕ) := (hχ n).1
  have hgcont (n : ℕ) :=
    (hχ n).1.continuous.comp (KineticPoint.homeomorphProd 1).continuous
  have hgD (n : ℕ) : tsupport (g n) ⊆ D := by
    intro p hp
    have hx := (tsupport_comp_subset_preimage (χ n)
      (KineticPoint.homeomorphProd 1).continuous) hp
    have hu := (hχ n).2.2 hx
    change (KineticPoint.equivProd 1).symm (KineticPoint.equivProd 1 p) ∈ D at hu
    simpa only [Equiv.symm_apply_apply] using hu
  let F (n : ℕ) : BoundedBorel Point :=
    ⟨g n ∘ sectionTwoPoint,
      (hgcont n).measurable.comp (continuous_sectionTwoPoint 1).measurable,
      ⟨1, zero_le_one, fun p => by
        change |χ n (KineticPoint.equivProd 1 (sectionTwoPoint p))| ≤ 1
        rw [abs_of_nonneg (hb n _).1]
        exact (hb n _).2⟩⟩
  have hlim : ∀ᵐ p ∂stripGreenOfKernel H E.2 T e,
      Tendsto (fun n => F n p) atTop (𝓝 ((1 : BoundedBorel Point) p)) := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    have hnp : sectionTwoPoint p ∈ D := by
      refine ⟨hp.1, ?_⟩
      apply mem_translateSet_iff_sub_mem.mpr
      simpa only [sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff,
        vecOneCoordinate, sectionTwoPoint, Interval.carrier] using hp.2
    have hnU : KineticPoint.equivProd 1 (sectionTwoPoint p) ∈ U := by
      simpa only [U, mem_preimage, Equiv.symm_apply_apply] using hnp
    obtain ⟨N, hN⟩ := hcover _ hnU
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hN n hn).symm
  have hI := stripPotentialOfKernel_tendsto H E.2 T e F 1 1
    (fun n p => by
      change |χ n (KineticPoint.equivProd 1 (sectionTwoPoint p))| ≤ 1
      rw [abs_of_nonneg (hb n _).1]
      exact (hb n _).2) hlim
  let q := (e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)
  have hbound (n : ℕ) : stripPotentialOfKernel H E.2 T (F n) e ≤ q := by
    have heT := WithTop.coe_lt_coe.mp e.2.1
    let p := sectionTwoPoint e.1
    have hp : p ∈ D := ⟨heT, (stripPoleState H T e).2.1⟩
    have hcmp := strip_duhamel_le_quadratic hH hlam hLam A H E hE T (g n)
      (fun p => (hb n _).1) (fun p => (hb n _).2) (hgs n) (hgc n) (hgD n) p hp
    have hpot := duhamelPotential_eq_greenMeasure E.2 (intervalDomain_measurable H)
      continuous_const T (g n) (fun p => (hb n _).1) (hgcont n) (hgc n)
      e.1.time heT (stripPoleState H T e)
    have hIeq : stripPotentialOfKernel H E.2 T (F n) e = duhamelPotential E.2 T (g n) p := by
      rw [stripPotentialOfKernel, stripGreenOfKernel,
        integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
          (F n).measurable.aestronglyMeasurable]
      exact hpot.symm
    rw [hIeq]
    simpa only [stripQuadraticBarrier_eq, q, p, sectionTwoPoint] using hcmp
  have hreal : (stripGreenOfKernel H E.2 T e).real univ ≤ q := by
    have hc : stripPotentialOfKernel H E.2 T (1 : BoundedBorel Point) e =
        (stripGreenOfKernel H E.2 T e).real univ := by
      simp [stripPotentialOfKernel, integral_const, smul_eq_mul]
    rw [hc] at hI
    exact le_of_tendsto hI (Eventually.of_forall hbound)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (stripGreenOfKernel H E.2 T e) univ)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The canonical autonomous measure obeys the exact finite-horizon quadratic bound. -/
theorem stripGreen_finite_quadratic_mass
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) :
    stripGreen hH hLE hlam hLam A H T e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) :=
  stripGreenOfRealization_quadratic_mass hH hlam hLam A H _
    (stripEvolution_spec hH hLE hlam hLam A H) T e
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
