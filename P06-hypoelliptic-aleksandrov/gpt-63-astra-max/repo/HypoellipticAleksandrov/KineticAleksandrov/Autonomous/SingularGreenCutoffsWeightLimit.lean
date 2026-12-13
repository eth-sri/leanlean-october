module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BoxConcentrationSetting
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsMollifier
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceInterior
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Integration by parts for twice continuously differentiable compact tests -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open HypoellipticAleksandrov MeasureTheory Set SectionTwo Evolution Occupation
variable {d : ℕ}

/-- Full kinetic integration by parts, with all jets discharged by interior smoothness. -/
theorem integral_transportedAdjoint_contDiffOn_two {U} (hU : IsOpen U)
    {B} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B)
    {b} (hb : IsSmoothDrift b)
    {u} (hu : ContDiffOn ℝ 2 u U)
    (ψ : EvolutionVec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, u x * transportedAdjoint B b ψ x) =
      ∫ x in U, transportedOperator B b u x * ψ x := by
  let D v (f : EvolutionVec d → ℝ) x :=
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
theorem continuous_transportedOperator_c2 {lam Lam} (A : SmoothAutonomous lam Lam)
    {f} (hf : ContDiff ℝ 2 f) :
    Continuous (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f) := by
  have hd v : ContDiff ℝ 1 (fderiv ℝ f · v) :=
    contDiffOn_univ.mp
      ((hf.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)).clm_apply contDiffOn_const)
  have hdd v w :
      Continuous (fun x => fderiv ℝ (fderiv ℝ f · v) x w) :=
    (contDiffOn_univ.mp
      (((hd v).contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)).clm_apply
        contDiffOn_const) : ContDiff ℝ 0 _).continuous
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
theorem transportedOperator_eq_zero_of_notMem_tsupport {f}
    {x} (hx : x ∉ tsupport f) (B : FullKineticCoefficient 1)
    b : transportedOperator B b f x = 0 := by
  simp [transportedOperator, Fin.sum_univ_one, fderiv_of_notMem_tsupport ℝ hx,
    fderiv_of_notMem_tsupport ℝ (fun h => hx (tsupport_fderiv_apply_subset ℝ (basisV 0) h)),
    zero_apply, mul_zero, add_zero]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open HypoellipticAleksandrov Parabolic SectionTwo Evolution Occupation Set MeasureTheory

/-! # Derived whole-space Green formula for zero-terminal smooth tests

The potential is the actual evolution integral. Its weak equation, continuity,
and bounded comparison identify it with the supplied smooth test.
-/

/-- A C² test with a bounded terminal error obeys the same error bound against
its actual signed Green potential. No Green identity is taken as a premise. -/
theorem fullspace_green_terminal_error {lam Lam}
    (hlam : 0 < lam) (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E) T
    (u g : Point → ℝ)
    (hu : ContDiffOn ℝ 2 (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹'
        evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T))
    (huc : ContinuousOn u
      (evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T))
    (hg : Measurable g) Cu M (hM : 0 ≤ M)
    (hub : ∀ p, p.time ≤ T → |u p| ≤ Cu) (hgb : ∀ p, |g p| ≤ M)
    (hgz : ∀ p, T ≤ p.time → g p = 0)
    δ (hut : ∀ p, p.time = T → |u p| ≤ δ)
    (hop : ∀ p, p.time < T →
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) u p = -g p)
    (p₀ : Point) (hp₀ : p₀.time < T) : |duhamelPotential E.2 T g p₀ - u p₀| ≤ δ := by
  let D := evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T
  let U := evolutionHomeomorph 1 ⁻¹' D
  let W := duhamelPotential E.2 T g
  let v := fun p => W p - u p
  have hD : IsOpen D := isOpen_duhamelCylinder
    (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
    continuous_const T
  have hU := hD.preimage (evolutionHomeomorph 1).continuous
  have huw :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) (⇑(evolutionHomeomorph 1) ⁻¹' D) (u ∘ ⇑(evolutionHomeomorph 1))
    (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) (u ∘ ⇑(evolutionHomeomorph 1))) := by
    refine ⟨hu.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
    intro ψ hψ hc hs
    exact integral_transportedAdjoint_contDiffOn_two hU (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1) hu ψ hψ hc hs
  have hvw := weak_same_source_sub A
    ((isWeakTransportedSolution_comp_iff _ _ _ _ _).2 (duhamel_bounded_isKineticWeakTransportedSolution
      autonomousWholeDomain_admissible autonomousWholeDomain_measurable continuous_const
      (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE
      (evolutionCoefficient_smooth A) (evolutionCoefficient_symmetric A.a)
      (identityDrift_smooth 1) g hg M hM hgb T)) (by
    refine ⟨huw.1, ?_⟩
    intro ψ hψ hc hs
    rw [huw.2 ψ hψ hc hs]
    apply setIntegral_congr_fun hU.measurableSet
    intro x hx
    have he := transportedOperator_comp (B := evolutionCoefficient A.a)
      (b := identityDrift 1) ((hu.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) (x := x)
    dsimp only [Function.comp_apply]
    rw [he, hop _ hx.1])
  have hvc :=
    (continuousOn_duhamelPotential_bounded_signed autonomousWholeDomain_admissible
      autonomousWholeDomain_measurable continuous_const (evolutionCoefficient A.a)
      (identityDrift 1) E.1 E.2 hE (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1)
      lam Lam 1 hlam one_pos (evolutionCoefficient_bounds A) (identityDrift_bounds 1).2
      T g hg M hM hgb (by
        intro p hp
        apply hgz p
        by_contra hn
        apply hp
        exact ⟨lt_of_not_ge hn, by
          change p.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) p.time
          rw [movingDomain_wholeSpace]; trivial⟩)).sub (huc.mono (fun _ hp => ⟨hp.1.le, subset_closure hp.2⟩))
  have hvs : ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ evolutionHomeomorph 1) U := by
    obtain ⟨f, hf, hae⟩ := homogeneous_weak_smooth_representative hlam A hU hvw
    exact hf.congr (fun x hx => (Measure.eqOn_open_of_ae_eq hae hU (hvc.comp (evolutionHomeomorph 1).continuous.continuousOn (fun _ hx => hx)) hf.continuousOn) hx)
  have hvr p hp :=
    reconstruction_slice_regular_of_contDiffOn hD hvs p hp
  have hvop p (hp : p ∈ D) :
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) v p = 0 := by
    have hx : (evolutionHomeomorph 1).symm p ∈ U := by
      simpa only [U, mem_preimage, Homeomorph.apply_symm_apply] using hp
    have he := (duhamel_operator_eq_of_smooth_weak hU (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1) hvs
      continuousOn_const hvw) _ hx
    rw [transportedOperator_comp ((hvs.contDiffAt (hU.mem_nhds hx)).of_le (by simp))] at he
    simpa using he
  have hclosed : ContinuousOn v
      (evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T) := by
    intro p hp
    by_cases ht : p.time = T
    · exact (continuousAt_duhamelPotential_terminal E.2 g M hM hgb T p ht).continuousWithinAt.sub
        (huc p hp)
    · apply (hvc p ⟨lt_of_le_of_ne hp.1 ht, ?_⟩).continuousAt
        (hD.mem_nhds ⟨lt_of_le_of_ne hp.1 ht, ?_⟩) |>.continuousWithinAt
      all_goals
        change p.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) p.time
        rw [movingDomain_wholeSpace]; trivial
  have hvterm p (ht : p.time = T) : |v p| ≤ δ := by
    dsimp [v, W]
    rw [duhamelPotential_eq_zero_of_terminal_le E.2 T g p ht.ge, zero_sub, abs_neg]
    exact hut p ht
  have hbound p (hp : p ∈ movingClosedSlab autonomousWholeDomain
      (fun _ => 0) p₀.time T) : |v p| ≤ (T - p₀.time) * M + Cu := by
    have hh := abs_duhamelPotential_le_abs_time E.2 g M hM hgb p T
    calc
      |duhamelPotential E.2 T g p - u p| ≤
          |duhamelPotential E.2 T g p| + |u p| := abs_sub _ _
      _ ≤ |T - p.time| * M + Cu := add_le_add hh (hub p hp.2.1)
      _ ≤ (T - p₀.time) * M + Cu := by
        rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [hp.1]) hM) le_rfl
  have hcmp (f : Point → ℝ) (hfc : ContinuousOn f
      (evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T))
      (hfr : ∀ p ∈ D, IsSliceRegularAt f p)
      (hfo : ∀ p ∈ D, transportedForwardOperator (evolutionCoefficient A.a)
        (identityDrift 1) f p = 0)
      (hft : ∀ p, p.time = T → f p ≤ δ)
      (hfb : ∀ p ∈ movingClosedSlab autonomousWholeDomain (fun _ => 0) p₀.time T,
        |f p| ≤ (T - p₀.time) * M + Cu) : f p₀ ≤ δ := by
    have hh := growth_comparison
      (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
      continuous_const hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
      (le_refl 0) zero_le_one (a := p₀.time) (T := T) (u := fun p => f p - δ)
      ⟨_, fun p hp => sub_le_sub_right ((le_abs_self _).trans (hfb p hp)) δ⟩
      ((hfc.sub continuousOn_const).mono (fun _ hp => ⟨hp.2.1, hp.2.2⟩))
      (fun p hp => (hfr p ⟨hp.2.1, hp.2.2⟩).sub (IsSliceRegularAt.const δ p))
      (fun p hp => by
        rw [viscousTransportedOperator_sub (hfr p ⟨hp.2.1, hp.2.2⟩)
          (IsSliceRegularAt.const δ p), viscousTransportedOperator_const,
          viscousTransportedOperator_zero, hfo p ⟨hp.2.1, hp.2.2⟩]
        norm_num)
      (fun p _ ht => sub_nonpos.mpr (hft p ht))
      (fun p _ hf => by
        change p.position ∈ frontier (movingDomain (wholeSpace 1) (fun _ => 0) p.time) at hf
        rw [movingDomain_wholeSpace, frontier_univ] at hf
        exact False.elim hf)
    apply sub_nonpos.mp
    exact hh p₀ ⟨le_rfl, hp₀.le, by
      change p₀.position ∈ closure (movingDomain (wholeSpace 1) (fun _ => 0) p₀.time)
      rw [movingDomain_wholeSpace, closure_univ]; trivial⟩
  have h1 := hcmp v hclosed hvr hvop (fun p ht => (le_abs_self _).trans (hvterm p ht)) hbound
  have h2 := hcmp (fun p => -v p) hclosed.neg (fun p hp => (hvr p hp).neg)
    (fun p hp => by
      have hh := viscousTransportedOperator_const_mul
        (B := evolutionCoefficient A.a) (b := identityDrift 1) (ε := 0) (-1) (hvr p hp)
      rw [viscousTransportedOperator_zero, viscousTransportedOperator_zero,
        hvop p hp, mul_zero] at hh
      simpa only [neg_one_mul] using hh)
    (fun p ht => (neg_le_abs _).trans (hvterm p ht))
    (fun p hp => by rw [abs_neg]; exact hbound p hp)
  exact abs_le.mpr ⟨by linarith only [h2], h1⟩

/-! # Derived terminal Green identity for bounded smooth tests -/

/-- The actual signed Green potential of a smooth test is its value minus its
actual terminal-kernel value. The forcing is its literal kinetic operator. -/
theorem fullspace_green_terminal_error_smooth_datum {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E) T
    (f : Point → ℝ) (hf : ContDiff ℝ 2 (f ∘ evolutionHomeomorph 1))
    Cf M (hM : 0 ≤ M) (hfb : ∀ p, |f p| ≤ Cf)
    (hLf : ∀ p, |transportedForwardOperator (evolutionCoefficient A.a)
      (identityDrift 1) f p| ≤ M)
    (F : BoundedBorel (EvolutionAmbientState 1)) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    δ (hFt : ∀ p, p.time = T → |f p - F (p.position, p.velocity)| ≤ δ)
    (p : Point) (hp : p.time < T) :
    |duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
          (identityDrift 1) f q)) p -
      (f p - ∫ x, F x ∂E.2.master
        (wholeSpaceQuery p.time T hp.le p.position p.velocity))| ≤ δ := by
  obtain ⟨u, hu, hr⟩ := fullspace_bounded_smooth_solution hlam hLam A E hE T F hF
  let D := evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T
  let g := D.indicator (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
    (identityDrift 1) f q)
  have hD : IsOpen D := isOpen_duhamelCylinder
    (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
    continuous_const T
  have hus : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D) := by
    apply contDiffOn_comp_evolutionHomeomorph_iff.mpr
    rw [← evolutionPastInteriorRaw_eq_image]
    exact hu.2.2.1
  have hfc : Continuous f := by
    have he : f = (f ∘ evolutionHomeomorph 1) ∘ (evolutionHomeomorph 1).symm := by
      funext q; simp
    rw [he]
    exact hf.continuous.comp (evolutionHomeomorph 1).symm.continuous
  have hL : Continuous (transportedForwardOperator (evolutionCoefficient A.a)
      (identityDrift 1) f) := by
    have hc := (continuous_transportedOperator_c2 A hf).comp
      (evolutionHomeomorph 1).symm.continuous
    convert hc using 1
    funext q
    rw [Function.comp_apply,
      transportedOperator_comp hf.contDiffAt, Homeomorph.apply_symm_apply]
  obtain ⟨Cu, -, hCu⟩ := hu.1
  have hwhole (q : Point) :
      q.position ∈ closure (movingDomain autonomousWholeDomain (fun _ => 0) q.time) := by
    change q.position ∈ closure (movingDomain (wholeSpace 1) (fun _ => 0) q.time)
    rw [movingDomain_wholeSpace, closure_univ]; trivial
  have hreg q (hq : q ∈ D) :=
    IsSliceRegularAt.of_contDiffAt (by
      have hh := hf.contDiffAt.comp (q.time, q.position, q.velocity)
        (evolutionProdCLE 1).symm.contDiff.contDiffAt
      have he : (fun x => (f ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm x)) =
          rawLift f := by
        funext x
        change f ((KineticPoint.homeomorphProd 1).symm (evolutionProdCLE 1 ((evolutionProdCLE 1).symm x))) = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
        rfl
      change ContDiffAt ℝ 2
        (fun x => (f ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm x))
        _ at hh
      rwa [he] at hh)
  have hureg q hq :=
    reconstruction_slice_regular_of_contDiffOn hD hus q hq
  have hgreen := fullspace_green_terminal_error hlam A E hE T (fun q => f q - u q) g
    (hf.contDiffOn.sub (hus.of_le (by simp))) (hfc.continuousOn.sub hu.2.1)
      (hL.neg.measurable.indicator hD.measurableSet) (Cf + Cu) M hM
    (fun q hq => (abs_sub _ _).trans
      (add_le_add (hfb q) (hCu q ⟨hq, hwhole q⟩))) (fun q => by
        by_cases hq : q ∈ D
        · simpa only [g, indicator_of_mem hq, abs_neg] using hLf q
        · simp [g, indicator_of_notMem hq, abs_zero]; exact hM)
    (fun q hq => indicator_of_notMem ((not_lt_of_ge hq) ·.1) _)
    δ (fun q hq => by
      rw [hu.2.2.2.2.1 q ⟨hq, hwhole q⟩]
      exact hFt q hq)
    (fun q hq => by
      have hqd : q ∈ D := ⟨hq, by
        change q.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) q.time
        rw [movingDomain_wholeSpace]; trivial⟩
      rw [← viscousTransportedOperator_zero,
        viscousTransportedOperator_sub (hreg q hqd) (hureg q hqd),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero,
        hu.2.2.2.1 q hqd, sub_zero]
      dsimp [g]
      rw [indicator_of_mem hqd, neg_neg]) p hp
  have hrepr := hr (wholeSpaceQuery p.time T hp.le p.position p.velocity) rfl
  change u p = _ at hrepr
  rw [hrepr] at hgreen
  exact hgreen

open Filter
open scoped Topology

/-! # Terminal Green identity for C² tests

Uniform smooth approximation is applied only to the terminal datum. The test's
actual C² operator stays fixed, so no convergence of coefficient derivatives is used.
-/

/-- A bounded C² test with uniformly continuous terminal datum obeys the exact actual
Green identity. Smoothness of the terminal datum is discharged by uniform approximation. -/
theorem fullspace_green_terminal_c2 {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E) T
    (f : Point → ℝ) (hf : ContDiff ℝ 2 (f ∘ evolutionHomeomorph 1))
    Cf M (hM : 0 ≤ M) (hfb : ∀ p, |f p| ≤ Cf)
    (hLf : ∀ p, |transportedForwardOperator (evolutionCoefficient A.a)
      (identityDrift 1) f p| ≤ M)
    (F : BoundedBorel (EvolutionAmbientState 1)) (hF : UniformContinuous F)
    (hFt : ∀ p, p.time = T → f p = F (p.position, p.velocity))
    (p : Point) (hp : p.time < T) :
    duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
          (identityDrift 1) f q)) p =
      f p - ∫ x, F x ∂E.2.master
        (wholeSpaceQuery p.time T hp.le p.position p.velocity) := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hεp n : 0 < ε n := by positivity
  have hε1 n : ε n ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G hGs hGa using fun n => hF.exists_contDiff_dist_le (hεp n)
  obtain ⟨C, hC, hCb⟩ := F.exists_bound
  have hGb n x := by
    have hh := hGa n x
    rw [Real.dist_eq] at hh
    calc
      |G n x| ≤ |G n x - F x| + |F x| := by
        simpa using abs_add_le (G n x - F x) (F x)
      _ ≤ ε n + C := add_le_add hh.le (hCb x)
      _ ≤ C + 1 := by linarith only [hε1 n]
  let Fn n : BoundedBorel (EvolutionAmbientState 1) :=
    ⟨G n, (hGs n).continuous.measurable,
      ⟨C + 1, by positivity, hGb n⟩⟩
  let μ := E.2.master (wholeSpaceQuery p.time T hp.le p.position p.velocity)
  have : IsFiniteMeasure μ := ⟨(E.2.mass_le_one _).trans_lt ENNReal.one_lt_top⟩
  have hh : |(duhamelPotential E.2 T
    ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
      (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
        (identityDrift 1) f q)) p) - (f p - ∫ x, F x ∂μ)| ≤ 0 :=
    le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub
      (tendsto_const_nhds.sub (by
        apply tendsto_integral_of_dominated_convergence (fun _ => C + 1)
          (fun n => (Fn n).measurable.aestronglyMeasurable) (integrable_const _)
        · intro n
          exact Eventually.of_forall (hGb n)
        · exact Eventually.of_forall (fun x => by
            apply tendsto_iff_norm_sub_tendsto_zero.mpr
            apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hεlim
            exact (hGa n x).le)))).abs) hεlim (fun (n : ℕ) => by
        apply fullspace_green_terminal_error_smooth_datum hlam hLam A E hE T f hf
          Cf M hM hfb hLf (Fn n) (hGs n) (ε n) ?_ p hp
        intro q hq
        rw [hFt q hq, abs_sub_comm]
        exact (hGa n _).le)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

/-! # Derived Green identity for actual compact C² spatial tests -/

/-- Compact C² spatial tests obey the actual full-space Green identity.
Size and operator bounds are derived, and no Green identity is assumed. -/
theorem fullspace_green_spatial_compact_c2 {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E) T
    (F : BoundedBorel (EvolutionAmbientState 1)) (hF : ContDiff ℝ 2 F)
    (hc : HasCompactSupport F) (p : Point) (hp : p.time < T) :
    duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
          (identityDrift 1) (fun q => F (q.position, q.velocity)) q)) p =
      F (p.position, p.velocity) - ∫ x, F x ∂E.2.master
        (wholeSpaceQuery p.time T hp.le p.position p.velocity) := by
  let f := fun q : Point => F (q.position, q.velocity)
  let π := fun x : EvolutionVec 1 => (diffusedCoord 1 x, transportedCoord 1 x)
  let fraw := fun x : EvolutionVec 1 => F (π x)
  have hπ :=
    (diffusedCoord 1).continuous.prodMk (transportedCoord 1).continuous
  have hfraw := hF.comp
    ((diffusedCoord 1).contDiff.prodMk (transportedCoord 1).contDiff)
  have hfeq : f ∘ evolutionHomeomorph 1 = fraw := rfl
  let H := fun x : EvolutionAmbientState 1 =>
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) f ⟨0, x.1, x.2⟩
  let x0 := fun x : EvolutionAmbientState 1 => (evolutionProdCLE 1).symm (0, x)
  have hHeq : H = (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) fraw)
      ∘ x0 := by
    funext x
    have hh := transportedOperator_comp (B := evolutionCoefficient A.a)
      (b := identityDrift 1) (u := f) (x := x0 x) (hfraw.contDiffAt)
    rw [hfeq] at hh
    have hx : evolutionHomeomorph 1 (x0 x) = ⟨0, x.1, x.2⟩ := by
      change (KineticPoint.homeomorphProd 1).symm (evolutionProdCLE 1 ((evolutionProdCLE 1).symm (0, x))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [hx] at hh
    exact hh.symm
  have hHc : Continuous H := by
    rw [hHeq]
    exact (continuous_transportedOperator_c2 A hfraw).comp
      ((evolutionProdCLE 1).symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hHk : HasCompactSupport H := by
    apply hc.of_isClosed_subset (isClosed_tsupport H)
    apply closure_minimal ?_ (isClosed_tsupport F)
    intro x hx
    by_contra hn
    have hz := transportedOperator_eq_zero_of_notMem_tsupport (by
      intro hh
      have hhit := tsupport_comp_subset_preimage F hπ hh
      apply hn
      change π (x0 x) ∈ tsupport F at hhit
      have hpx : π (x0 x) = x := by
        exact congrArg Prod.snd ((evolutionProdCLE 1).apply_symm_apply (0, x))
      rwa [hpx] at hhit)
      (evolutionCoefficient A.a) (identityDrift 1)
    exact hx (by rw [hHeq]; exact hz)
  have hstation (q : Point) :
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) f q =
        H (q.position, q.velocity) := by
    have ht (z : Point) : kineticTimeDerivative f z = 0 := deriv_const z.time (F (z.position, z.velocity))
    dsimp only [H]
    rw [transportedForwardOperator_apply, transportedForwardOperator_apply, ht, ht]
    rfl
  obtain ⟨M, hMb⟩ := hHc.bounded_above_of_compact_support hHk
  obtain ⟨C, -, hCb⟩ := F.exists_bound
  exact fullspace_green_terminal_c2 hlam hLam A E hE T f
    (hfraw) C (max M 0) (le_max_right _ _) (fun q => hCb _)
    (fun q => by
      rw [hstation]
      exact (hMb (q.position, q.velocity)).trans
        (le_max_left M 0)) F (hc.uniformContinuous_of_continuous hF.continuous)
    (fun _ _ => rfl) p hp

open ProbabilityTheory
open scoped ENNReal

/-! # The finite physical occupation measure of the actual full-space kernel -/

/-- The actual physical terminal kernel as a measurable function of elapsed real time. -/
def physicalElapsedKernel (E : FullSpaceEvolution) (z : Z) : Kernel ℝ Z where
  toFun t := kernelXV E (Real.toNNReal t) z
  measurable' := Measure.measurable_of_measurable_coe _
    (fun s hs => kernelXV_realTime_measurable E z s hs)

/-- The elapsed physical kernel is uniformly sub-Markov, hence finite. -/
instance physicalElapsedKernel_isFinite (E : FullSpaceEvolution) (z : Z) :
    IsFiniteKernel (physicalElapsedKernel E z) :=
  ⟨⟨1, ENNReal.one_lt_top, fun t => kernelXV_mass_le_one E (Real.toNNReal t) z⟩⟩

/-- Occupation is integration of the actual terminal kernel over the source time window. -/
def physicalOccupationMeasure (E : FullSpaceEvolution) (z : Z) (T : ℝ) : Measure Z :=
  physicalElapsedKernel E z ∘ₘ volume.restrict (Ioc 0 T)

/-- Source boxes are evaluated by the exact time integral of physical kernel masses. -/
theorem physicalOccupationMeasure_apply E z T
    s (hs : MeasurableSet s) :
    physicalOccupationMeasure E z T s =
      ∫⁻ t in Ioc 0 T, kernelXV E (Real.toNNReal t) z s :=
  Measure.bind_apply hs (physicalElapsedKernel E z).aemeasurable

/-- The actual occupation measure has total mass at most the observation time. -/
theorem physicalOccupationMeasure_mass_le E z T :
    physicalOccupationMeasure E z T univ ≤ ENNReal.ofReal T := by
  rw [physicalOccupationMeasure_apply _ _ _ _ MeasurableSet.univ]
  apply (lintegral_mono (fun t => kernelXV_mass_le_one E (Real.toNNReal t) z)).trans_eq
  simp

/-- Every finite observation window gives a genuinely finite occupation measure. -/
instance physicalOccupationMeasure_isFinite (E : FullSpaceEvolution) (z : Z) (T : ℝ) :
    IsFiniteMeasure (physicalOccupationMeasure E z T) :=
  ⟨(physicalOccupationMeasure_mass_le E z T).trans_lt ENNReal.ofReal_lt_top⟩

/-! # The physical coordinate equivalence for compact spatial Green tests -/

/-- The physical position-velocity order is the swapped native scalar order. -/
def physicalStateCLE : EvolutionAmbientState 1 ≃L[ℝ] Z :=
  (PDE.scalarToVecOneContinuousLinearEquiv.symm.prodCongr
    PDE.scalarToVecOneContinuousLinearEquiv.symm).trans
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

/-- The physical scalar spatial generator, with the source sign and coordinate convention. -/
def physicalSpatialOperator (a : ℝ → ℝ → ℝ) (f : Z → ℝ) (z : Z) : ℝ :=
  z.2 * deriv (fun X => f (X, z.2)) z.1 +
    a z.1 z.2 * deriv (deriv (fun v => f (z.1, v))) z.2

/-- The physical spatial generator agrees with the established physical operator. -/
theorem physicalSpatialOperator_eq_forward a f
    p :
    physicalSpatialOperator a f (p.position 0, p.velocity 0) =
      forwardScalarOperator a (fun q => f (q.position 0, q.velocity 0)) p := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar,
    kineticVelocityHessian_scalar]
  have ht : kineticTimeDerivative (fun q => f (q.position 0, q.velocity 0)) p = 0 := by
    change deriv (fun _ => f (p.position 0, p.velocity 0)) p.time = 0
    simp
  rw [ht]
  dsimp [physicalSpatialOperator]
  ring

/-- Native compact spatial tests have exactly the physical generator after coordinate exchange. -/
theorem physicalSpatialOperator_eq_native a f (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (fun q => f (nativeToXV (q.position, q.velocity))) p =
      physicalSpatialOperator a f (p.velocity 0, p.position 0) := (terminalPhysicalPoint_operator a
    (fun q => f (q.position 0, q.velocity 0)) p).trans
      (physicalSpatialOperator_eq_forward a f (terminalPhysicalPoint p)).symm

/-- A physical compact C² spatial test gives a native bounded Borel terminal datum. -/
def physicalCompactDatum (f : Z → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    BoundedBorel (EvolutionAmbientState 1) := by
  let C := (hf.bounded_above_of_compact_support hc).choose
  have hb := (hf.bounded_above_of_compact_support hc).choose_spec
  refine ⟨f ∘ nativeToXV, hf.measurable.comp nativeToXV_measurable,
    max C 0, le_max_right _ _, fun x => ?_⟩
  have hh : |f (nativeToXV x)| ≤ C := by
    simpa only [Real.norm_eq_abs] using hb (nativeToXV x)
  exact hh.trans (le_max_left _ _)

/-- Compact physical C² tests retain native joint regularity. -/
theorem physicalCompactDatum_contDiff f (hf : ContDiff ℝ 2 f)
    hc : ContDiff ℝ 2 (physicalCompactDatum f hf.continuous hc) := hf.comp physicalStateCLE.contDiff

/-- Compact physical support remains compact under the native coordinate equivalence. -/
theorem physicalCompactDatum_hasCompactSupport f hf
    hc : HasCompactSupport (physicalCompactDatum f hf hc) := hc.comp_homeomorph physicalStateCLE.toHomeomorph

/-! # Source box domination by the singular gauge weight

This measure inequality is unconditional and retains origin mass.
It does not assume or assert a Green identity or occupation estimate.
-/

/-- The singular weight is infinite at the origin for a positive exponent. -/
theorem rhoWeight_origin {g} (hg : 0 < g) : rhoWeight g (0,0) = ⊤ := by
  have hr : rho (0,0) = 0 := by
    dsimp [rho]
    norm_num
  rw [rhoWeight, hr, ENNReal.ofReal_zero]
  exact ENNReal.zero_rpow_of_neg (by linarith)

/-- On the source box the singular weight dominates its indicator, including the origin. -/
theorem box_indicator_le_weight {A0 r Y g} (hA0 : 0 < A0) (hr : 0 < r)
    (hg : 0 ≤ g) z :
    (box A0 r Y).indicator (fun _ => 1) z ≤
      ENNReal.ofReal (((A0^2+A0^6)^(1/6 : ℝ)*r)^g)*rhoWeight g (z.1-Y,z.2) := by
  by_cases hz : z ∈ box A0 r Y
  · rw [indicator_of_mem hz]
    let D := (A0^2+A0^6)^(1/6 : ℝ)*r
    have hD : 0 < D := by positivity
    have hC : 0 < D^g := Real.rpow_pos_of_pos hD _
    have box_rho_le : rho (z.1-Y,z.2) ≤ (A0^2+A0^6)^(1/6 : ℝ)*r := by
      have hx := pow_le_pow_left₀ (abs_nonneg (z.1-Y)) hz.1 2
      have hv := pow_le_pow_left₀ (abs_nonneg z.2) hz.2 6
      rw [sq_abs] at hx
      rw [pow_abs, abs_of_nonneg (Even.pow_nonneg (by decide : Even 6) z.2)] at hv
      have hs : (z.1-Y)^2+z.2^6 ≤ (A0^2+A0^6)*r^6 := by
        bound
      have ha : 0 ≤ A0^2+A0^6 := by positivity
      have hb := Real.rpow_le_rpow (bellmanGaugePower_nonneg (z.1-Y,z.2)) hs
        (by norm_num : 0 ≤ (1/6 : ℝ))
      have he : (r^6)^(1/6 : ℝ) = r := by
        convert Real.pow_rpow_inv_natCast hr.le (by decide : 6 ≠ 0) using 1
        norm_num
      have hm := Real.mul_rpow (z := (1/6 : ℝ)) ha (pow_nonneg hr.le 6)
      rw [he] at hm
      exact hb.trans_eq hm
    have hi := ENNReal.inv_le_inv' ((ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal box_rho_le) hg).trans_eq
        (ENNReal.ofReal_rpow_of_pos hD))
    rw [← ENNReal.rpow_neg] at hi
    calc
      1 = ENNReal.ofReal (D^g)*(ENNReal.ofReal (D^g))⁻¹ :=
        (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_lt_top.ne).symm
      _ ≤ _ := mul_le_mul le_rfl hi bot_le bot_le
  · rw [indicator_of_notMem hz]
    exact bot_le

/-! # The literal regularized singular weight, with all measurability discharged -/

/-- A measurable position convolution is a measurable physical-plane function. -/
theorem positionConvolution_measurable eta (heta : Measurable eta)
    (Phi : Z → ℝ) (hPhi : Measurable Phi) : Measurable (positionConvolution eta Phi) :=
      ((heta.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)).mul
        (hPhi.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable

/-- The actual source singular-weight regularization at the n-th position scale. -/
def regularizedBarrierWeight (alpha : ℝ) (n : ℕ) : Z → ℝ :=
  positionConvolution (barrierMollifier n) (fun q => bellmanGauge q ^ (alpha - 2))

/-- On the zero-velocity axis, the weight has precisely the integrable position power. -/
theorem barrier_weight_position_axis (beta X : ℝ) :
    bellmanGauge (X, 0) ^ beta = |X| ^ (beta / 3) := by
  simp only [bellmanGauge, bellmanGaugePower, zero_pow (by decide : 6 ≠ 0),
    add_zero, (sq_abs X).symm]
  rw [← Real.rpow_natCast_mul (abs_nonneg X), ← Real.rpow_mul (abs_nonneg X)]
  congr 1
  ring

/-! # Quantitative divergence of the actual regularized weight at the singular origin -/

/-- The regularized origin value has the explicit negative position-scale power lower bound. -/
theorem regularizedBarrierWeight_origin_lower (alpha : ℝ) (ha : 0 < alpha) (ha1 : alpha < 1) n :
    barrierMollifierRadius n ^ ((alpha - 2) / 3) ≤ regularizedBarrierWeight alpha n (0, 0) := by
  let eta := barrierMollifier n
  have heta := barrierMollifier_spec n
  have hi := position_kernel_integrable eta (fun X => bellmanGauge (X, 0) ^ (alpha - 2))
    heta.1.continuous heta.2.1 (barrier_weight_fiber_locallyIntegrable alpha ha ha1 0) 0
  have hbound : ∀ᵐ X : ℝ ∂volume,
      eta (0 - X) * barrierMollifierRadius n ^ ((alpha - 2) / 3) ≤
      eta (0 - X) * bellmanGauge (X, 0) ^ (alpha - 2) := by
    filter_upwards [volume.ae_ne 0] with X hX
    by_cases hη : eta (0 - X) = 0
    · simp only [hη, zero_mul, le_refl]
    have hsupport : 0 - X ∈ Function.support ((barrierMollifierBump n).normed volume) := hη
    rw [(barrierMollifierBump n).support_normed_eq] at hsupport
    have hx := by
      simpa [barrierMollifierBump] using hsupport
    rw [barrier_weight_position_axis]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hX) hx.le (by linarith)) (heta.2.2.1 _)
  have hh := integral_mono_ae ((((barrierMollifierBump n).integrable_normed (μ := volume)).comp_sub_left 0).mul_const
    (barrierMollifierRadius n ^ ((alpha - 2) / 3))) hi hbound
  rw [integral_mul_const, integral_sub_left_eq_self, (barrierMollifierBump n).integral_normed,
    one_mul] at hh
  exact hh

open scoped Convolution

/-! # Pointwise extended-weight limits, including the origin -/

/-- The extended source weight is the pointwise mollifier limit at every point, including atoms. -/
theorem regularizedBarrierWeight_tendsto alpha (ha : 0 < alpha) (ha1 : alpha < 1)
    q :
    Tendsto (fun n => ENNReal.ofReal (regularizedBarrierWeight alpha n q))
      atTop (𝓝 (rhoWeight (gamma alpha) q)) := by
  by_cases hq : q = (0, 0)
  · subst q
    rw [rhoWeight_origin (by dsimp [gamma]; linarith : 0 < gamma alpha)]
    exact ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_mono (regularizedBarrierWeight_origin_lower alpha ha ha1)
        ((tendsto_rpow_neg_nhdsGT_zero (by linarith : (alpha - 2) / 3 < 0)).comp
          (tendsto_nhdsWithin_iff.mpr ⟨barrierMollifierRadius_tendsto,
            Eventually.of_forall barrierMollifierRadius_pos⟩)))
  · have hr := bellmanGauge_pos q hq
    have hc : ContinuousAt (fun X => bellmanGauge (X, q.2) ^ (alpha - 2)) q.1 :=
      ((bellmanGauge_continuous.comp (continuous_id.prodMk continuous_const)).continuousAt).rpow_const (Or.inl hr.ne')
    have hh := ContDiffBump.convolution_tendsto_right (μ := volume)
      (φ := barrierMollifierBump) barrierMollifierRadius_tendsto
      (Eventually.of_forall (fun _ => ((bellmanGauge_continuous.measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const _).aestronglyMeasurable))
      (hc.tendsto.comp tendsto_snd) tendsto_const_nhds
    have he : rhoWeight (gamma alpha) q = ENNReal.ofReal (bellmanGauge q ^ (alpha - 2)) := by
      change ENNReal.ofReal (bellmanGauge q) ^ (-(2 - alpha)) = _
      have he : -(2 - alpha) = alpha - 2 := by ring
      rw [he, ENNReal.ofReal_rpow_of_pos hr]
    rw [he]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa [regularizedBarrierWeight, positionConvolution_displacement, barrierMollifier,
      convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hh

open HypoellipticAleksandrov.Parabolic

/-! # Quadratic terminal-moment supersolutions

These are actual polynomials for the physical operator, independent of
full-space kernel construction. They are not terminal-kernel moment estimates.
-/

/-- Quadratic velocity moment with its sharp diffusion correction. -/
def velocitySecondBarrier (Lam v0 tau : ℝ) (p : Point) : ℝ :=
  (p.velocity 0-v0)^2+2*Lam*(tau-p.time)

/-- Quadratic transported position moment with its integrated diffusion correction. -/
def positionSecondBarrier (Lam X0 tau : ℝ) (p : Point) : ℝ :=
  (p.position 0-X0+(tau-p.time)*p.velocity 0)^2+
    (2/3 : ℝ)*Lam*(tau-p.time)^3

/-- Terminal velocity data of the quadratic polynomial. -/
theorem velocitySecondBarrier_terminal Lam v0 p :
    velocitySecondBarrier Lam v0 p.time p = (p.velocity 0-v0)^2 := by
  simp [velocitySecondBarrier]

/-- Terminal position data of the quadratic polynomial. -/
theorem positionSecondBarrier_terminal Lam X0 p :
    positionSecondBarrier Lam X0 p.time p = (p.position 0-X0)^2 := by
  simp [positionSecondBarrier]

/-- Exact quadratic velocity computation for the physical kinetic operator. -/
theorem velocitySecondBarrier_operator a Lam v0 tau
    p :
    forwardScalarOperator a (velocitySecondBarrier Lam v0 tau) p =
      -2*(Lam-a (p.position 0) (p.velocity 0)) := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  have ht : deriv (fun s => velocitySecondBarrier Lam v0 tau
      ⟨s, p.position, p.velocity⟩) p.time = -2*Lam := by
    apply HasDerivAt.deriv
    convert (hasDerivAt_const p.time ((p.velocity 0-v0)^2)).add
      (((hasDerivAt_const p.time tau).sub (hasDerivAt_id p.time)).const_mul
        (2*Lam)) using 1 <;>
      (aesop)
  have hx : deriv (fun x => velocitySecondBarrier Lam v0 tau
      ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) = 0 := by
    change deriv (fun _ => (p.velocity 0-v0)^2+2*Lam*(tau-p.time)) _ = 0
    simp
  have hv : deriv (fun v => velocitySecondBarrier Lam v0 tau
      ⟨p.time, p.position, fun _ => v⟩) = fun v => 2*(v-v0) := by
    funext v
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id v).sub_const v0).fun_pow 2).add_const
      (2*Lam*(tau-p.time)) using 1 <;>
      (aesop)
  rw [kineticTimeDerivative, ht, hx, hv]
  have hvv : deriv (fun v => 2*(v-v0)) (p.velocity 0) = 2 := by simp
  rw [hvv]
  ring

/-- Exact quadratic position computation; transport cancels the time derivative. -/
theorem positionSecondBarrier_operator a Lam X0 tau
    p :
    forwardScalarOperator a (positionSecondBarrier Lam X0 tau) p =
      -2*(Lam-a (p.position 0) (p.velocity 0))*(tau-p.time)^2 := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  have ht : deriv (fun s => positionSecondBarrier Lam X0 tau
      ⟨s, p.position, p.velocity⟩) p.time =
      -2*(p.position 0-X0+(tau-p.time)*p.velocity 0)*p.velocity 0-
        2*Lam*(tau-p.time)^2 := by
    have hs := (hasDerivAt_const p.time tau).sub (hasDerivAt_id p.time)
    apply HasDerivAt.deriv
    convert ((hs.mul_const (p.velocity 0)).const_add (p.position 0-X0)).fun_pow 2 |>.add
      ((hs.fun_pow 3).const_mul ((2/3)*Lam)) using 1 <;>
      ((try funext s); (try dsimp [velocitySecondBarrier, positionSecondBarrier]); all_goals ring)
  have hx : deriv (fun x => positionSecondBarrier Lam X0 tau
      ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) =
      2*(p.position 0-X0+(tau-p.time)*p.velocity 0) := by
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id (p.position 0)).sub_const X0).add_const
      ((tau-p.time)*p.velocity 0)).fun_pow 2 |>.add_const
        ((2/3)*Lam*(tau-p.time)^3) using 1 <;>
      (aesop)
  have hv : deriv (fun v => positionSecondBarrier Lam X0 tau
      ⟨p.time, p.position, fun _ => v⟩) =
      fun v => 2*(p.position 0-X0+(tau-p.time)*v)*(tau-p.time) := by
    funext v
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id v).const_mul (tau-p.time)).const_add
      (p.position 0-X0)).fun_pow 2 |>.add_const
        ((2/3)*Lam*(tau-p.time)^3) using 1 <;>
      (aesop)
  have hvv : deriv (fun v => 2*(p.position 0-X0+(tau-p.time)*v)*(tau-p.time))
      (p.velocity 0) = 2*(tau-p.time)^2 := by
    apply HasDerivAt.deriv
    convert ((((hasDerivAt_id (p.velocity 0)).const_mul (tau-p.time)).const_add
      (p.position 0-X0)).const_mul 2).mul_const (tau-p.time) using 1 <;>
      (grind)
  rw [kineticTimeDerivative, ht, hx, hv, hvv]
  ring

/-- The velocity polynomial is a supersolution under the pointwise upper bound. -/
theorem velocitySecondBarrier_operator_nonpos a
    Lam v0 tau p (ha : a (p.position 0) (p.velocity 0) ≤ Lam) :
    forwardScalarOperator a (velocitySecondBarrier Lam v0 tau) p ≤ 0 := by
  rw [velocitySecondBarrier_operator]
  nlinarith only [ha]

/-- The position polynomial is a supersolution under the same upper bound. -/
theorem positionSecondBarrier_operator_nonpos a
    Lam X0 tau p (ha : a (p.position 0) (p.velocity 0) ≤ Lam) :
    forwardScalarOperator a (positionSecondBarrier Lam X0 tau) p ≤ 0 := by
  rw [positionSecondBarrier_operator]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

/-- Starting-point quadratic velocity value has the exact source constant. -/
theorem velocitySecondBarrier_start Lam X0 v0 T :
    velocitySecondBarrier Lam v0 T ⟨0, fun _ => X0, fun _ => v0⟩ = 2*Lam*T := by
  simp [velocitySecondBarrier]

/-- Starting-point quadratic position value has the integrated diffusion time power. -/
theorem positionSecondBarrier_start Lam X0 v0 T :
    positionSecondBarrier Lam X0 T ⟨0, fun _ => X0, fun _ => v0⟩ =
      v0^2*T^2+(2/3)*Lam*T^3 := by
  simp only [positionSecondBarrier, sub_self, zero_add, sub_zero]
  ring

section
variable {Lam : ℝ} (hLam : 0 ≤ Lam)
include hLam

/-- Velocity second-moment barrier is nonnegative on its terminal past. -/
theorem velocitySecondBarrier_nonneg
    v0 tau p (ht : p.time ≤ tau) :
    0 ≤ velocitySecondBarrier Lam v0 tau p := by
  dsimp [velocitySecondBarrier]
  positivity

/-- Position second-moment barrier is nonnegative on the same past. -/
theorem positionSecondBarrier_nonneg
    X0 tau p (ht : p.time ≤ tau) :
    0 ≤ positionSecondBarrier Lam X0 tau p := by
  dsimp [positionSecondBarrier]
  positivity

end

/-! # Regularity of the concrete polynomial supersolutions in evolution coordinates -/

section
variable (W : Point → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) (rawLift W))
include hW

/-- Raw smoothness supplies global continuity on the native point carrier. -/
theorem terminal_raw_continuous : Continuous W := hW.continuous.comp (KineticPoint.homeomorphProd 1).continuous_toFun

/-- Raw smoothness supplies all comparison slices. -/
theorem terminal_raw_regular (p : Point) : IsSliceRegularAt W p := by
  apply IsSliceRegularAt.of_contDiffAt
  exact (hW.of_le (by norm_num)).contDiffAt

end

open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Actual terminal moments of every realizing autonomous full-space kernel

Compact polynomial tests, epsilon-Lyapunov comparison and Fatou establish the
unbounded terminal moments without a diffusion realization or coefficient derivatives.
-/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution)
  (hE : IsFullSpaceEvolution A E)
include hlam hE

/-- The actual velocity terminal moment, with the polynomial's sharp start value. -/
theorem kernelXV_velocity_2_moment
    z T :
    (∫⁻ w, ENNReal.ofReal ((w.2-z.2)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (2*Lam*T) := by
  let W := velocitySecondBarrier Lam z.2 T ∘ terminalPhysicalPoint
  let g := fun x : EvolutionAmbientState 1 => (x.1 0-z.2)^2
  have hw :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (velocitySecondBarrier Lam z.2 T ∘ terminalPhysicalPoint)) := by
    change ContDiff ℝ _ (fun q : ℝ × (PDE.Vec 1 × PDE.Vec 1) =>
      (q.2.1 0-z.2)^2+2*Lam*(T-q.1))
    fun_prop
  have h := terminal_polynomial_lintegral_le hlam A E hE g (by fun_prop)
    (fun x => sq_nonneg _) W (terminal_raw_continuous W hw)
    (terminal_raw_regular W hw) T
    (fun p ↦ velocitySecondBarrier_nonneg ((hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2) z.2 T (terminalPhysicalPoint p))
    (fun p hp => by
      rw [terminalPhysicalPoint_operator]
      exact velocitySecondBarrier_operator_nonpos A.a Lam z.2 T (terminalPhysicalPoint p)
        (A.bounds _ _).2)
    (fun p hp => by
      dsimp [g, W, terminalPhysicalPoint]
      rw [← hp]
      exact (velocitySecondBarrier_terminal Lam z.2 (terminalPhysicalPoint p)).symm)
    (wholeQuery T z) rfl
  rw [kernelXV, lintegral_map (by fun_prop) nativeToXV_measurable]
  simpa [g, W, wholeQuery, wholeSpaceQuery, terminalPhysicalPoint, Function.comp_apply,
    nativeToXV, velocitySecondBarrier_start] using h

/-- The actual position terminal moment, with the polynomial's sharp start value. -/
theorem kernelXV_position_2_moment
    z T :
    (∫⁻ w, ENNReal.ofReal ((w.1-z.1)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (z.2^2*T^2+(2/3)*Lam*T^3) := by
  let W := positionSecondBarrier Lam z.1 T ∘ terminalPhysicalPoint
  let g := fun x : EvolutionAmbientState 1 => (x.2 0-z.1)^2
  have hw :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (positionSecondBarrier Lam z.1 T ∘ terminalPhysicalPoint)) := by
    change ContDiff ℝ _ (fun q : ℝ × (PDE.Vec 1 × PDE.Vec 1) =>
      (q.2.2 0-z.1+(T-q.1)*q.2.1 0)^2+(2/3:ℝ)*Lam*(T-q.1)^3)
    fun_prop
  have h := terminal_polynomial_lintegral_le hlam A E hE g (by fun_prop)
    (fun x => sq_nonneg _) W (terminal_raw_continuous W hw)
    (terminal_raw_regular W hw) T
    (fun p ↦ positionSecondBarrier_nonneg ((hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2) z.1 T (terminalPhysicalPoint p))
    (fun p hp => by
      rw [terminalPhysicalPoint_operator]
      exact positionSecondBarrier_operator_nonpos A.a Lam z.1 T (terminalPhysicalPoint p)
        (A.bounds _ _).2)
    (fun p hp => by
      dsimp [g, W, terminalPhysicalPoint]
      rw [← hp]
      exact (positionSecondBarrier_terminal Lam z.1 (terminalPhysicalPoint p)).symm)
    (wholeQuery T z) rfl
  rw [kernelXV, lintegral_map (by fun_prop) nativeToXV_measurable]
  simpa [g, W, wholeQuery, wholeSpaceQuery, terminalPhysicalPoint, Function.comp_apply,
    nativeToXV, positionSecondBarrier_start] using h

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
