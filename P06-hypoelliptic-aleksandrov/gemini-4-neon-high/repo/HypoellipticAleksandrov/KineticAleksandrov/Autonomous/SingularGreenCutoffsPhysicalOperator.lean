module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMassQuadratic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TerminalMomentBoundsKernel
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceBarrierMeasure
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomyGenerator
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.IntegratedVelocitySource
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Filter
open scoped Topology
open Evolution HypoellipticAleksandrov MeasureTheory Parabolic SectionTwo Set

variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)

section
variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam)
include hH hlam

/-- A C² test with a bounded terminal error obeys the same error bound against
its actual signed Green potential. No Green identity is taken as a premise. -/
theorem fullspace_green_terminal_error (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (T : ℝ)
    (u g : Point → ℝ)
    (hu : ContDiffOn ℝ 2 (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹'
        evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T))
    (huc : ContinuousOn u
      (evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T))
    (hg : Measurable g) (Cu M : ℝ) (hM : 0 ≤ M)
    (hub : ∀ p, p.time ≤ T → |u p| ≤ Cu) (hgb : ∀ p, |g p| ≤ M)
    (hgz : ∀ p, T ≤ p.time → g p = 0)
    (δ : ℝ) (hut : ∀ p, p.time = T → |u p| ≤ δ)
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
  have hU : IsOpen U := hD.preimage (evolutionHomeomorph 1).continuous
  have hwk := duhamel_bounded_isKineticWeakTransportedSolution
    autonomousWholeDomain_admissible autonomousWholeDomain_measurable continuous_const
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE
    (evolutionCoefficient_smooth A) (evolutionCoefficient_symmetric A.a)
    (identityDrift_smooth 1) g hg M hM hgb T
  have hw :=
    (isWeakTransportedSolution_comp_iff _ _ _ _ _).2 hwk
  have huw := c2_isWeakTransportedSolution A hU hu
  have hue : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U
      (u ∘ evolutionHomeomorph 1) ((fun p => -g p) ∘ evolutionHomeomorph 1) := by
    refine ⟨huw.1, ?_⟩
    intro ψ hψ hc hs
    rw [huw.2 ψ hψ hc hs]
    apply setIntegral_congr_fun hU.measurableSet
    intro x hx
    have he := transportedOperator_comp (B := evolutionCoefficient A.a)
      (b := identityDrift 1) ((hu.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) (x := x)
    dsimp only [Function.comp_apply]
    rw [he, hop _ hx.1]
  have hvw := weak_same_source_sub A hw hue
  have hWc :=
    continuousOn_duhamelPotential_bounded_signed hH autonomousWholeDomain_admissible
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
          rw [movingDomain_wholeSpace]; trivial⟩)
  have hvc := hWc.sub (huc.mono (fun _ hp => ⟨hp.1.le, subset_closure hp.2⟩))
  have hvs : ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ evolutionHomeomorph 1) U :=
    homogeneous_weak_contDiffOn hH hlam A hU hvw
      (hvc.comp (evolutionHomeomorph 1).continuous.continuousOn (fun _ hx => hx))
  have hve := duhamel_operator_eq_of_smooth_weak hU (evolutionCoefficient_smooth A)
    (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1) hvs
    continuousOn_const hvw
  have hvr (p : Point) (hp : p ∈ D) : IsSliceRegularAt v p :=
    reconstruction_slice_regular_of_contDiffOn hD hvs p hp
  have hvop (p : Point) (hp : p ∈ D) :
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) v p = 0 := by
    have hx : (evolutionHomeomorph 1).symm p ∈ U := by
      simpa only [U, mem_preimage, Homeomorph.apply_symm_apply] using hp
    have he := hve _ hx
    rw [transportedOperator_comp ((hvs.contDiffAt (hU.mem_nhds hx)).of_le (by simp))] at he
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using he
  have hclosed : ContinuousOn v
      (evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T) := by
    intro p hp
    by_cases ht : p.time = T
    · exact ((continuousAt_duhamelPotential_terminal E.2 g M hM hgb T p ht).continuousWithinAt.sub
        (huc p hp))
    · apply (hvc p ⟨lt_of_le_of_ne hp.1 ht, ?_⟩).continuousAt
        (hD.mem_nhds ⟨lt_of_le_of_ne hp.1 ht, ?_⟩) |>.continuousWithinAt
      all_goals
        change p.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) p.time
        rw [movingDomain_wholeSpace]; trivial
  have hvterm (p : Point) (ht : p.time = T) : |v p| ≤ δ := by
    dsimp [v, W]
    rw [duhamelPotential_eq_zero_of_terminal_le E.2 T g p ht.ge, zero_sub, abs_neg]
    exact hut p ht
  have hbound (p : Point) (hp : p ∈ movingClosedSlab autonomousWholeDomain
      (fun _ => 0) p₀.time T) : |v p| ≤ (T - p₀.time) * M + Cu := by
    have hh := abs_duhamelPotential_le_abs_time E.2 g M hM hgb p T
    dsimp [v, W]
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

/-- The actual signed Green potential of a smooth test is its value minus its
actual terminal-kernel value. The forcing is its literal kinetic operator. -/
theorem fullspace_green_terminal_error_smooth_datum (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (T : ℝ)
    (f : Point → ℝ) (hf : ContDiff ℝ 2 (f ∘ evolutionHomeomorph 1))
    (Cf M : ℝ) (hM : 0 ≤ M) (hfb : ∀ p, |f p| ≤ Cf)
    (hLf : ∀ p, |transportedForwardOperator (evolutionCoefficient A.a)
      (identityDrift 1) f p| ≤ M)
    (F : BoundedBorel (EvolutionAmbientState 1)) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (δ : ℝ) (hFt : ∀ p, p.time = T → |f p - F (p.position, p.velocity)| ≤ δ)
    (p : Point) (hp : p.time < T) :
    |duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
          (identityDrift 1) f q)) p -
      (f p - ∫ x, F x ∂E.2.master
        (wholeSpaceQuery p.time T hp.le p.position p.velocity))| ≤ δ := by
  obtain ⟨u, hu, hr⟩ := fullspace_bounded_smooth_solution hH hlam hLam A E hE T F hF
  let D := evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T
  let g := D.indicator (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
    (identityDrift 1) f q)
  have hD : IsOpen D := isOpen_duhamelCylinder
    (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
    continuous_const T
  have hU : IsOpen (evolutionHomeomorph 1 ⁻¹' D) :=
    hD.preimage (evolutionHomeomorph 1).continuous
  have hus : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D) := by
    apply contDiffOn_comp_evolutionHomeomorph_iff.mpr
    rw [← evolutionPastInteriorRaw_eq_image]
    exact hu.2.2.1
  have hfc : Continuous f := by
    have he : f = (f ∘ evolutionHomeomorph 1) ∘ (evolutionHomeomorph 1).symm := by
      funext q; simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    rw [he]
    exact hf.continuous.comp (evolutionHomeomorph 1).symm.continuous
  have hL : Continuous (fun q => transportedForwardOperator (evolutionCoefficient A.a)
      (identityDrift 1) f q) := by
    have hc := (continuous_transportedOperator_c2 A hf).comp
      (evolutionHomeomorph 1).symm.continuous
    convert hc using 1
    funext q
    rw [Function.comp_apply,
      transportedOperator_comp hf.contDiffAt, Homeomorph.apply_symm_apply]
  have hgm := hL.neg.measurable.indicator hD.measurableSet
  have hgb (q : Point) : |g q| ≤ M := by
    by_cases hq : q ∈ D
    · simpa only [g, indicator_of_mem hq, abs_neg] using hLf q
    · simp only [g, indicator_of_notMem hq, abs_zero]; exact hM
  obtain ⟨Cu, -, hCu⟩ := hu.1
  have hwhole (q : Point) :
      q.position ∈ closure (movingDomain autonomousWholeDomain (fun _ => 0) q.time) := by
    change q.position ∈ closure (movingDomain (wholeSpace 1) (fun _ => 0) q.time)
    rw [movingDomain_wholeSpace, closure_univ]; trivial
  have hreg (q : Point) (hq : q ∈ D) : IsSliceRegularAt f q :=
    IsSliceRegularAt.of_contDiffAt (by
      have hh := hf.contDiffAt.comp (q.time, q.position, q.velocity)
        (evolutionProdCLE 1).symm.contDiff.contDiffAt
      have he : (fun x => (f ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm x)) =
          rawLift f := by
        funext x
        simp [evolutionHomeomorph, rawLift, KineticPoint.homeomorphProd,
          KineticPoint.isometryEquivProd, KineticPoint.equivProd]
        rfl
      change ContDiffAt ℝ 2
        (fun x => (f ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm x))
        (q.time, q.position, q.velocity) at hh
      rwa [he] at hh)
  have hureg (q : Point) (hq : q ∈ D) :=
    reconstruction_slice_regular_of_contDiffOn hD hus q hq
  have hgreen := fullspace_green_terminal_error hH hlam A E hE T (fun q => f q - u q) g
    (hf.contDiffOn.sub (hus.of_le (by simp))) (hfc.continuousOn.sub hu.2.1) hgm (Cf + Cu) M hM
    (fun q hq => (abs_sub _ _).trans
      (add_le_add (hfb q) (hCu q ⟨hq, hwhole q⟩))) hgb
    (fun q hq => indicator_of_notMem (by intro hh; exact (not_lt_of_ge hq) hh.1) _)
    δ (fun q hq => by
      rw [hu.2.2.2.2.1 q ⟨hq, by simpa only [hq] using hwhole q⟩]
      exact hFt q hq)
    (fun q hq => by
      have hqd : q ∈ D := ⟨hq, by
        change q.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) q.time
        rw [movingDomain_wholeSpace]; trivial⟩
      rw [← viscousTransportedOperator_zero,
        viscousTransportedOperator_sub (hreg q hqd) (hureg q hqd),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero,
        hu.2.2.2.1 q hqd, sub_zero]
      dsimp only [g]
      rw [indicator_of_mem hqd, neg_neg]) p hp
  have hrepr := hr (wholeSpaceQuery p.time T hp.le p.position p.velocity) rfl
  change u p = _ at hrepr
  rw [hrepr] at hgreen
  exact hgreen

/-- A bounded C² test with uniformly continuous terminal datum obeys the exact actual
Green identity. Smoothness of the terminal datum is discharged by uniform approximation. -/
theorem fullspace_green_terminal_c2 (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (T : ℝ)
    (f : Point → ℝ) (hf : ContDiff ℝ 2 (f ∘ evolutionHomeomorph 1))
    (Cf M : ℝ) (hM : 0 ≤ M) (hfb : ∀ p, |f p| ≤ Cf)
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
  have hεp (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G hGs hGa using fun n => hF.exists_contDiff_dist_le (hεp n)
  obtain ⟨C, hC, hCb⟩ := F.exists_bound
  have hGb (n : ℕ) (x : EvolutionAmbientState 1) : |G n x| ≤ C + 1 := by
    have hh := hGa n x
    rw [Real.dist_eq] at hh
    calc
      |G n x| ≤ |G n x - F x| + |F x| := by
        simpa only [sub_add_cancel] using abs_add_le (G n x - F x) (F x)
      _ ≤ ε n + C := add_le_add hh.le (hCb x)
      _ ≤ C + 1 := by linarith only [hε1 n]
  let Fn (n : ℕ) : BoundedBorel (EvolutionAmbientState 1) :=
    ⟨G n, (hGs n).continuous.measurable,
      ⟨C + 1, by linarith only [hC], hGb n⟩⟩
  let μ := E.2.master (wholeSpaceQuery p.time T hp.le p.position p.velocity)
  have : IsFiniteMeasure μ := ⟨(E.2.mass_le_one _).trans_lt ENNReal.one_lt_top⟩
  have hGl (x : EvolutionAmbientState 1) : Tendsto (fun n => G n x) atTop (𝓝 (F x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hεlim
    rw [Real.norm_eq_abs]
    simpa only [Real.dist_eq] using (hGa n x).le
  have hIl : Tendsto (fun n => ∫ x, Fn n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C + 1)
      (fun n => (Fn n).measurable.aestronglyMeasurable) (integrable_const _)
    · intro n
      exact Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs]; exact hGb n x)
    · exact Eventually.of_forall hGl
  let V := duhamelPotential E.2 T
    ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
      (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
        (identityDrift 1) f q)) p
  have herr (n : ℕ) : |V - (f p - ∫ x, Fn n x ∂μ)| ≤ ε n := by
    apply fullspace_green_terminal_error_smooth_datum hH hlam hLam A E hE T f hf
      Cf M hM hfb hLf (Fn n) (hGs n) (ε n) ?_ p hp
    intro q hq
    rw [hFt q hq, abs_sub_comm]
    exact (hGa n _).le
  have hh :=
    le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub
      (tendsto_const_nhds.sub hIl)).abs) hεlim herr
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

/-- Compact C² spatial tests obey the actual full-space Green identity.
Size and operator bounds are derived, and no Green identity is assumed. -/
theorem fullspace_green_spatial_compact_c2 (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (T : ℝ)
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
  have hπ : Continuous π :=
    (diffusedCoord 1).continuous.prodMk (transportedCoord 1).continuous
  have hfraw := hF.comp
    ((diffusedCoord 1).contDiff.prodMk (transportedCoord 1).contDiff)
  have hfeq : f ∘ evolutionHomeomorph 1 = fraw := by
    funext x
    simp [f, fraw, π, evolutionHomeomorph, KineticPoint.homeomorphProd,
      KineticPoint.isometryEquivProd, KineticPoint.equivProd]
    rfl
  let H := fun x : EvolutionAmbientState 1 =>
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) f ⟨0, x.1, x.2⟩
  let x0 := fun x : EvolutionAmbientState 1 => (evolutionProdCLE 1).symm (0, x)
  have hx0 : Continuous x0 :=
    (evolutionProdCLE 1).symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hHeq : H = (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) fraw)
      ∘ x0 := by
    funext x
    have hh := transportedOperator_comp (B := evolutionCoefficient A.a)
      (b := identityDrift 1) (u := f) (x := x0 x) (by rw [hfeq]; exact hfraw.contDiffAt)
    rw [hfeq] at hh
    have hx : evolutionHomeomorph 1 (x0 x) = ⟨0, x.1, x.2⟩ := by
      simp [x0, evolutionHomeomorph, KineticPoint.homeomorphProd,
        KineticPoint.isometryEquivProd, KineticPoint.equivProd]
      rfl
    rw [hx] at hh
    exact hh.symm
  have hHc : Continuous H := by
    rw [hHeq]
    exact (continuous_transportedOperator_c2 A hfraw).comp hx0
  have hHk : HasCompactSupport H := by
    apply hc.of_isClosed_subset (isClosed_tsupport H)
    apply closure_minimal ?_ (isClosed_tsupport F)
    intro x hx
    by_contra hn
    have hnx : x0 x ∉ tsupport fraw := by
      intro hh
      have hhit := tsupport_comp_subset_preimage F hπ hh
      apply hn
      change π (x0 x) ∈ tsupport F at hhit
      have hpx : π (x0 x) = x := by
        have hh := (evolutionProdCLE 1).apply_symm_apply (0, x)
        exact congrArg Prod.snd hh
      rwa [hpx] at hhit
    have hz := transportedOperator_eq_zero_of_notMem_tsupport hnx
      (evolutionCoefficient A.a) (identityDrift 1)
    exact hx (by rw [hHeq]; exact hz)
  have hstation (q : Point) :
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) f q =
        H (q.position, q.velocity) := by
    have ht (z : Point) : kineticTimeDerivative f z = 0 := by
      change deriv (fun _ : ℝ => F (z.position, z.velocity)) z.time = 0
      exact deriv_const z.time (F (z.position, z.velocity))
    dsimp only [H]
    rw [transportedForwardOperator_apply, transportedForwardOperator_apply, ht, ht]
    rfl
  obtain ⟨M, hMb⟩ := hHc.bounded_above_of_compact_support hHk
  obtain ⟨C, -, hCb⟩ := F.exists_bound
  exact fullspace_green_terminal_c2 hH hlam hLam A E hE T f
    (by rw [hfeq]; exact hfraw) C (max M 0) (le_max_right _ _) (fun q => hCb _)
    (fun q => by
      rw [hstation]
      simpa using (hMb (q.position, q.velocity)).trans
        (le_max_left M 0)) F (hc.uniformContinuous_of_continuous hF.continuous)
    (fun _ _ => rfl) p hp

end

/-- The physical position-velocity order is the swapped native scalar order. -/
def physicalStateCLE : EvolutionAmbientState 1 ≃L[ℝ] Z :=
  (PDE.scalarToVecOneContinuousLinearEquiv.symm.prodCongr
    PDE.scalarToVecOneContinuousLinearEquiv.symm).trans
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

section
variable (a : ℝ → ℝ → ℝ) (f : Z → ℝ)
include a f

/-- The physical scalar spatial generator, with the source sign and coordinate convention. -/
def physicalSpatialOperator (z : Z) : ℝ :=
  z.2 * deriv (fun X => f (X, z.2)) z.1 +
    a z.1 z.2 * deriv (deriv (fun v => f (z.1, v))) z.2

/-- The physical spatial generator agrees with the established physical operator. -/
theorem physicalSpatialOperator_eq_forward
    (p : Point) :
    physicalSpatialOperator a f (p.position 0, p.velocity 0) =
      forwardScalarOperator a (fun q => f (q.position 0, q.velocity 0)) p := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar,
    kineticVelocityHessian_scalar]
  have ht : kineticTimeDerivative (fun q : Point => f (q.position 0, q.velocity 0)) p = 0 := by
    change deriv (fun _ : ℝ => f (p.position 0, p.velocity 0)) p.time = 0
    exact deriv_const _ _
  rw [ht]
  dsimp only [physicalSpatialOperator]
  ring

/-- Native compact spatial tests have exactly the physical generator after coordinate exchange. -/
theorem physicalSpatialOperator_eq_native (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (fun q => f (nativeToXV (q.position, q.velocity))) p =
      physicalSpatialOperator a f (p.velocity 0, p.position 0) := by
  exact (terminalPhysicalPoint_operator a
    (fun q => f (q.position 0, q.velocity 0)) p).trans
      (physicalSpatialOperator_eq_forward a f (terminalPhysicalPoint p)).symm

end

section
variable (f : Z → ℝ)

/-- A physical compact C² spatial test gives a native bounded Borel terminal datum. -/
def physicalCompactDatum (hf : Continuous f) (hc : HasCompactSupport f) :
    BoundedBorel (EvolutionAmbientState 1) := by
  let C := (hf.bounded_above_of_compact_support hc).choose
  have hb := (hf.bounded_above_of_compact_support hc).choose_spec
  refine ⟨f ∘ nativeToXV, hf.measurable.comp nativeToXV_measurable,
    max C 0, le_max_right _ _, fun x => ?_⟩
  have hh : |f (nativeToXV x)| ≤ C := by
    simpa only [Real.norm_eq_abs] using hb (nativeToXV x)
  exact hh.trans (le_max_left _ _)

/-- Compact physical C² tests retain native joint regularity. -/
theorem physicalCompactDatum_contDiff (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : ContDiff ℝ 2 (physicalCompactDatum f hf.continuous hc) := by
  have he : (physicalCompactDatum f hf.continuous hc : EvolutionAmbientState 1 → ℝ) =
      f ∘ physicalStateCLE := rfl
  rw [he]
  exact hf.comp physicalStateCLE.contDiff

/-- Compact physical support remains compact under the native coordinate equivalence. -/
theorem physicalCompactDatum_hasCompactSupport (hf : Continuous f)
    (hc : HasCompactSupport f) : HasCompactSupport (physicalCompactDatum f hf hc) := by
  have he : (physicalCompactDatum f hf hc : EvolutionAmbientState 1 → ℝ) =
      f ∘ physicalStateCLE.toHomeomorph := rfl
  rw [he]
  exact hc.comp_homeomorph physicalStateCLE.toHomeomorph

end

/-- An actual compact C² native spatial test has a continuous compactly supported generator. -/
theorem compact_spatial_generator
    (F : EvolutionAmbientState 1 → ℝ) (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) :
    Continuous (fun x : EvolutionAmbientState 1 =>
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
        (fun q => F (q.position, q.velocity)) ⟨0, x.1, x.2⟩) ∧
    HasCompactSupport (fun x : EvolutionAmbientState 1 =>
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
        (fun q => F (q.position, q.velocity)) ⟨0, x.1, x.2⟩) := by
  let f := fun q : Point => F (q.position, q.velocity)
  let π := fun x : EvolutionVec 1 => (diffusedCoord 1 x, transportedCoord 1 x)
  let fraw := fun x : EvolutionVec 1 => F (π x)
  have hπ : Continuous π :=
    (diffusedCoord 1).continuous.prodMk (transportedCoord 1).continuous
  have hfraw := hF.comp
    ((diffusedCoord 1).contDiff.prodMk (transportedCoord 1).contDiff)
  have hfeq : f ∘ evolutionHomeomorph 1 = fraw := by
    funext x
    simp [f, fraw, π, evolutionHomeomorph, KineticPoint.homeomorphProd,
      KineticPoint.isometryEquivProd, KineticPoint.equivProd]
    rfl
  let H := fun x : EvolutionAmbientState 1 =>
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) f ⟨0, x.1, x.2⟩
  let x0 := fun x : EvolutionAmbientState 1 => (evolutionProdCLE 1).symm (0, x)
  have hx0 : Continuous x0 :=
    (evolutionProdCLE 1).symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hHeq : H = (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) fraw)
      ∘ x0 := by
    funext x
    have hh := transportedOperator_comp (B := evolutionCoefficient A.a)
      (b := identityDrift 1) (u := f) (x := x0 x) (by rw [hfeq]; exact hfraw.contDiffAt)
    rw [hfeq] at hh
    have hx : evolutionHomeomorph 1 (x0 x) = ⟨0, x.1, x.2⟩ := by
      simp [x0, evolutionHomeomorph, KineticPoint.homeomorphProd,
        KineticPoint.isometryEquivProd, KineticPoint.equivProd]
      rfl
    rw [hx] at hh
    exact hh.symm
  have hHc : Continuous H := by
    rw [hHeq]
    exact (continuous_transportedOperator_c2 A hfraw).comp hx0
  have hHk : HasCompactSupport H := by
    apply hc.of_isClosed_subset (isClosed_tsupport H)
    apply closure_minimal ?_ (isClosed_tsupport F)
    intro x hx
    by_contra hn
    have hnx : x0 x ∉ tsupport fraw := by
      intro hh
      have hhit := tsupport_comp_subset_preimage F hπ hh
      apply hn
      change π (x0 x) ∈ tsupport F at hhit
      have hpx : π (x0 x) = x := by
        have hh := (evolutionProdCLE 1).apply_symm_apply (0, x)
        exact congrArg Prod.snd hh
      rwa [hpx] at hhit
    have hz := transportedOperator_eq_zero_of_notMem_tsupport hnx
      (evolutionCoefficient A.a) (identityDrift 1)
    exact hx (by rw [hHeq]; exact hz)
  exact ⟨hHc, hHk⟩

section
variable (f : Z → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

/-- A compact physical C² test has a continuous compactly supported physical generator. -/
theorem physicalSpatialOperator_continuous_compact :
    Continuous (physicalSpatialOperator A.a f) ∧
      HasCompactSupport (physicalSpatialOperator A.a f) := by
  let F := physicalCompactDatum f hf.continuous hc
  have hh := compact_spatial_generator A F
    (physicalCompactDatum_contDiff f hf hc) (physicalCompactDatum_hasCompactSupport f _ hc)
  let H := fun x : EvolutionAmbientState 1 => transportedForwardOperator (evolutionCoefficient
    A.a) (identityDrift 1)
    (fun q => F (q.position, q.velocity)) ⟨0, x.1, x.2⟩
  have he : physicalSpatialOperator A.a f = H ∘ physicalStateCLE.symm := by
    funext q
    exact (physicalSpatialOperator_eq_native A.a f
      ⟨0, fun _ => q.2, fun _ => q.1⟩).symm
  rw [he]
  exact ⟨hh.1.comp physicalStateCLE.symm.continuous,
    hh.2.comp_homeomorph physicalStateCLE.symm.toHomeomorph⟩

/-- Every compact physical generator is integrable for the finite actual occupation measure. -/
theorem physicalSpatialOperator_occupation_integrable (E : FullSpaceEvolution) (z : Z) (T : ℝ) :
    Integrable (physicalSpatialOperator A.a f) (physicalOccupationMeasure E z T) := by
  obtain ⟨hL, hcL⟩ := physicalSpatialOperator_continuous_compact A f hf hc
  obtain ⟨C, hb⟩ := hL.bounded_above_of_compact_support hcL
  apply (integrable_const C).mono' hL.measurable.aestronglyMeasurable
  exact Eventually.of_forall hb

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
