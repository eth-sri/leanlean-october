module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceTracesLateral
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceFutureInterior
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceBarrierMeasure
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BallEvolution
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyRegion
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open Parabolic Occupation
open scoped Topology
open Evolution MeasureTheory SectionTwo Set TheoremA

variable {d : ℕ}

/-- The killed source potential with the literal finite-strip zero extension. -/
def boundedBallSourcePotential {v₀ : Vec d} {R : ℝ}
    (K : MovingFiberKernel (euclideanBall v₀ R) (fun _ => 0))
    (a T : ℝ) (F : KineticPoint d → ℝ) (P : KineticPoint d) : ℝ :=
  duhamelPotential K T ((localStrip a T v₀ R).indicator F ∘ sectionTwoPoint)
    (sectionTwoPoint P)

/-- Strip-bounded sources have a globally bounded measurable literal zero extension. -/
theorem boundedBallSource_extension (a T M : ℝ) (v₀ : Vec d) (R : ℝ)
    (hM : 0 ≤ M) (F : KineticPoint d → ℝ) (hF : Measurable F)
    (hb : ∀ P ∈ localStrip a T v₀ R, |F P| ≤ M) :
    Measurable ((localStrip a T v₀ R).indicator F ∘ sectionTwoPoint) ∧
      ∀ Q, |(localStrip a T v₀ R).indicator F (sectionTwoPoint Q)| ≤ M := by
  refine ⟨(hF.indicator (measurableSet_localStrip a T v₀ R)).comp
    (continuous_sectionTwoPoint d).measurable, fun Q => ?_⟩
  by_cases hQ : sectionTwoPoint Q ∈ localStrip a T v₀ R
  · rw [indicator_of_mem hQ]
    exact hb _ hQ
  · rw [indicator_of_notMem hQ, abs_zero]
    exact hM

/-- The finite strip swaps into the existing past evolution domain. -/
theorem boundedBallSource_strip_subset_past (a T : ℝ) (v₀ : Vec d) (R : ℝ) :
    sectionTwoPoint '' localStrip a T v₀ R ⊆
      evolutionPastOpenCylinder (euclideanBall v₀ R) (fun _ => 0) T := by
  rintro Q ⟨P, hP, rfl⟩
  refine ⟨hP.2.1, ?_⟩
  rw [boundedSource_stationary_domain]
  exact hP.2.2

/-- Bounded physical strip sources satisfy the exact signed kinetic weak equation. -/
theorem boundedBallSourcePotential_weak {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (S : TerminalOperatorFamily (euclideanBall v₀ R) (fun _ => 0))
    (K : MovingFiberKernel (euclideanBall v₀ R) (fun _ => 0))
    (hreal : RealizesTerminalEvolution (euclideanBall v₀ R) (fun _ => 0)
      (isOpen_euclideanBall v₀ R).measurableSet
      (zIndependentCoefficient B) (identityDrift d) S K)
    (a T M : ℝ) (hM : 0 ≤ M) (F : KineticPoint d → ℝ) (hF : Measurable F)
    (hb : ∀ P ∈ localStrip a T v₀ R, |F P| ≤ M) :
    IsKineticWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d)
      (sectionTwoPoint '' localStrip a T v₀ R)
      (boundedBallSourcePotential K a T F ∘ sectionTwoPoint)
      (fun Q => -F (sectionTwoPoint Q)) := by
  obtain ⟨hBs, hBsym, _⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  obtain ⟨hgm, hgb⟩ := boundedBallSource_extension a T M v₀ R hM F hF hb
  let g := (localStrip a T v₀ R).indicator F ∘ sectionTwoPoint
  have hw := duhamel_bounded_isKineticWeakTransportedSolution (localBall_admissible v₀ hR)
    (isOpen_euclideanBall v₀ R).measurableSet continuous_const
    (zIndependentCoefficient B) (identityDrift d) S K hreal hBs hBsym
    (identityDrift_smooth d) g hgm M hM hgb T
  have hsub := boundedBallSource_strip_subset_past a T v₀ R
  have hr := boundedSource_weak_restrict hsub (zIndependentCoefficient B) (identityDrift d)
    (duhamelPotential K T g) (fun Q => -g Q) hw
  have hU :=
    ((sectionTwoHomeomorph d).isOpenMap _ (isOpen_localStrip a T v₀ R)).measurableSet
  have hfg : EqOn (fun Q => -g Q) (fun Q => -F (sectionTwoPoint Q))
      (sectionTwoPoint '' localStrip a T v₀ R) := by
    rintro Q ⟨P, hP, rfl⟩
    change -(localStrip a T v₀ R).indicator F (sectionTwoPoint (sectionTwoPoint P)) =
      -F (sectionTwoPoint (sectionTwoPoint P))
    rw [sectionTwoPoint_involutive P, indicator_of_mem hP]
  have heq : boundedBallSourcePotential K a T F ∘ sectionTwoPoint = duhamelPotential K T g := by
    funext Q
    change duhamelPotential K T g (sectionTwoPoint (sectionTwoPoint Q)) = _
    rw [sectionTwoPoint_involutive Q]
  rw [heq]
  exact boundedSource_weak_source_congr hU _ _ _ _ _ hfg hr

/-- The physical finite-strip source potential has the exact time/quadratic minimum bound. -/
theorem boundedBallSourcePotential_abs_le
    (hH : HormanderHypoellipticityStatement) {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (S : TerminalOperatorFamily (euclideanBall v₀ R) (fun _ => 0))
    (K : MovingFiberKernel (euclideanBall v₀ R) (fun _ => 0))
    (hreal : RealizesTerminalEvolution (euclideanBall v₀ R) (fun _ => 0)
      (isOpen_euclideanBall v₀ R).measurableSet
      (zIndependentCoefficient B) (identityDrift d) S K)
    (a T M : ℝ) (hM : 0 ≤ M) (F : KineticPoint d → ℝ) (hF : Measurable F)
    (hb : ∀ P ∈ localStrip a T v₀ R, |F P| ≤ M)
    (P : KineticPoint d) (hP : P ∈ localClosedStrip a T v₀ R) :
    |boundedBallSourcePotential K a T F P| ≤ M * min (T - P.time)
      ((R ^ 2 - vecNormSq (P.velocity - v₀)) / (2 * (d : ℝ) * lam)) := by
  obtain ⟨hBs, hBsym, hell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  obtain ⟨hgm, hgb⟩ := boundedBallSource_extension a T M v₀ R hM F hF hb
  have hp : sectionTwoPoint P ∈
      evolutionPastClosedCylinder (euclideanBall v₀ R) (fun _ => 0) T := by
    refine ⟨hP.2.1, ?_⟩
    rw [boundedSource_stationary_domain]
    exact hP.2.2
  have h := abs_duhamelPotential_le_time_min_quadratic hH (lt_of_lt_of_le Nat.zero_lt_one hd)
    hR hB.1 zero_lt_one (zIndependentCoefficient B) hBs hBsym hell (identityDrift d)
    (identityDrift_smooth d) (identityDrift_bounds d) S K hreal
    ((localStrip a T v₀ R).indicator F ∘ sectionTwoPoint) hgm M hM hgb T (sectionTwoPoint P) hp
  simpa only [boundedBallSourcePotential, boundedSourceQuadratic, sectionTwoPoint, mul_comm] using h

/-- The finite-strip literal potential vanishes on both trace faces, including their corner. -/
theorem boundedBallSourcePotential_trace_zero {v₀ : Vec d} {R : ℝ}
    (K : MovingFiberKernel (euclideanBall v₀ R) (fun _ => 0))
    (a T : ℝ) (F : KineticPoint d → ℝ) (P : KineticPoint d)
    (hp : P ∈ localTrace a T v₀ R) : boundedBallSourcePotential K a T F P = 0 := by
  rcases hp with hterm | hlat
  · exact duhamelPotential_eq_zero_of_terminal_le K T _ (sectionTwoPoint P) hterm.1.ge
  · apply duhamelPotential_eq_zero_of_not_mem
    rw [boundedSource_stationary_domain]
    rw [(isOpen_euclideanBall v₀ R).frontier_eq] at hlat
    exact hlat.2.2.2

section
variable (hH : HormanderHypoellipticityStatement) {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B) (v₀ : Vec d) {R : ℝ} (hR : 0 < R) (S : TerminalOperatorFamily (euclideanBall v₀ R) (fun _ => 0)) (K : MovingFiberKernel (euclideanBall v₀ R) (fun _ => 0)) (hreal : RealizesTerminalEvolution (euclideanBall v₀ R) (fun _ => 0) (isOpen_euclideanBall v₀ R).measurableSet (zIndependentCoefficient B) (identityDrift d) S K) (a T M : ℝ)
include hH hd hB hR hreal

/-- The physical potential is continuous within the closed strip at either trace face. -/
theorem boundedBallSourcePotential_continuousWithinAt_trace (hM : 0 ≤ M) (F : KineticPoint d → ℝ) (hF : Measurable F)
    (hb : ∀ P ∈ localStrip a T v₀ R, |F P| ≤ M)
    (haT : a ≤ T) (P : KineticPoint d) (hP : P ∈ localTrace a T v₀ R) :
    ContinuousWithinAt (boundedBallSourcePotential K a T F) (localClosedStrip a T v₀ R) P := by
  obtain ⟨hgm, hgb⟩ := boundedBallSource_extension a T M v₀ R hM F hF hb
  let g := (localStrip a T v₀ R).indicator F ∘ sectionTwoPoint
  rcases hP with ht | hl
  · have hc := continuousAt_duhamelPotential_terminal K g M hM hgb T (sectionTwoPoint P) ht.1
    exact (hc.comp (continuous_sectionTwoPoint d).continuousAt).continuousWithinAt
  · obtain ⟨hBs, hBsym, hell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
    have hclosed := localTrace_subset_closed haT v₀ R (Or.inr hl)
    have hmaps : MapsTo sectionTwoPoint (localClosedStrip a T v₀ R)
        (evolutionPastClosedCylinder (euclideanBall v₀ R) (fun _ => 0) T) := by
      intro Q hQ
      refine ⟨hQ.2.1, ?_⟩
      rw [boundedSource_stationary_domain]
      exact hQ.2.2
    have hc := continuousWithinAt_duhamelPotential_bounded_lateral hH
      (lt_of_lt_of_le Nat.zero_lt_one hd) hR hB.1 zero_lt_one
      (zIndependentCoefficient B) hBs hBsym hell (identityDrift d)
      (identityDrift_smooth d) (identityDrift_bounds d) S K hreal
      g hgm M hM hgb T (sectionTwoPoint P) (hmaps hclosed) hl.2.2
    exact hc.comp (continuous_sectionTwoPoint d).continuousWithinAt hmaps

/-- The literal signed bounded ball potential is continuous on the entire closed strip,
including its initial face and both zero trace faces. -/
theorem boundedBallSourcePotential_continuousOn (haT : a ≤ T) (hM : 0 ≤ M)
    (F : KineticPoint d → ℝ) (hF : Measurable F)
    (hb : ∀ P ∈ localStrip a T v₀ R, |F P| ≤ M) :
    ContinuousOn (boundedBallSourcePotential K a T F) (localClosedStrip a T v₀ R) := by
  obtain ⟨hBs, hBsym, hell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  obtain ⟨hgm, hgb⟩ := boundedBallSource_extension a T M v₀ R hM F hF hb
  let g := (localStrip a T v₀ R).indicator F ∘ sectionTwoPoint
  have hgz : ∀ Q, KineticPoint.equivProd d Q ∉
      boundedSourcePast (euclideanBall v₀ R) (fun _ => 0) T → g Q = 0 := by
    intro Q hQ
    by_cases hm : sectionTwoPoint Q ∈ localStrip a T v₀ R
    · have hpast : KineticPoint.equivProd d Q ∈
          boundedSourcePast (euclideanBall v₀ R) (fun _ => 0) T := by
        refine ⟨hm.2.1, ?_⟩
        rw [boundedSource_stationary_domain]
        exact hm.2.2
      exact False.elim (hQ hpast)
    · exact indicator_of_notMem hm F
  have hi := continuousOn_duhamelPotential_bounded_signed hH (localBall_admissible v₀ hR)
    (isOpen_euclideanBall v₀ R).measurableSet continuous_const
    (zIndependentCoefficient B) (identityDrift d) S K hreal hBs hBsym
    (identityDrift_smooth d) lam Lam 1 hB.1 zero_lt_one hell (identityDrift_bounds d).2
    T g hgm M hM hgb hgz
  intro P hP
  by_cases ht : P.time = T
  · exact boundedBallSourcePotential_continuousWithinAt_trace hH hd B hB v₀ hR S K hreal
      a T M hM F hF hb haT P (Or.inl ⟨ht, hP.2.2⟩)
  by_cases hv : P.velocity ∈ frontier (euclideanBall v₀ R)
  · exact boundedBallSourcePotential_continuousWithinAt_trace hH hd B hB v₀ hR S K hreal
      a T M hM F hF hb haT P (Or.inr ⟨hP.1, hP.2.1, hv⟩)
  have hball : P.velocity ∈ euclideanBall v₀ R := by
    by_contra hn
    apply hv
    rw [(isOpen_euclideanBall v₀ R).frontier_eq]
    exact ⟨hP.2.2, hn⟩
  have hpast : sectionTwoPoint P ∈
      evolutionPastOpenCylinder (euclideanBall v₀ R) (fun _ => 0) T := by
    refine ⟨lt_of_le_of_ne hP.2.1 ht, ?_⟩
    rwa [boundedSource_stationary_domain]
  have hc := hi.continuousAt
    ((isOpen_evolutionPastOpenCylinder (isOpen_euclideanBall v₀ R)
      continuous_const T).mem_nhds hpast)
  exact (hc.comp (continuous_sectionTwoPoint d).continuousAt).continuousWithinAt

/-- Full bounded-source continuity, zero terminal/lateral traces, and the exact minimum
barrier are proved for the supplied actual ball evolution. -/
theorem boundedBallSourcePotential_bounded_traces (haT : a < T) (hM : 0 ≤ M)
    (F : KineticPoint d → ℝ) (hF : Measurable F)
    (hb : ∀ P ∈ localStrip a T v₀ R, |F P| ≤ M) :
    ContinuousOn (boundedBallSourcePotential K a T F) (localClosedStrip a T v₀ R) ∧
      (∀ P ∈ localTrace a T v₀ R, boundedBallSourcePotential K a T F P = 0) ∧
      ∀ P ∈ localStrip a T v₀ R,
        |boundedBallSourcePotential K a T F P| ≤ M * min (T - P.time)
          ((R ^ 2 - vecNormSq (P.velocity - v₀)) / (2 * (d : ℝ) * lam)) := by
  refine ⟨boundedBallSourcePotential_continuousOn hH hd B hB v₀ hR S K hreal
    a T M haT.le hM F hF hb, boundedBallSourcePotential_trace_zero K a T F, ?_⟩
  intro P hP
  exact boundedBallSourcePotential_abs_le hH hd B hB v₀ hR S K hreal a T M hM F hF hb
    P ⟨hP.1.le, hP.2.1.le, subset_closure hP.2.2⟩

end

section
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- The uniquely characterized actual terminal evolution on the original Euclidean ball. -/
def localBallEvolution : LocalBallEvolution v₀ R :=
  (existsUnique_localBallEvolution hH hLE hd hlam hLam B hB v₀ hR).exists.choose

/-- The selected pair satisfies the full terminal-evolution characterization. -/
theorem localBallEvolution_realizes :
    RealizesTerminalEvolution (euclideanBall v₀ R) (fun _ => 0)
      (isOpen_euclideanBall v₀ R).measurableSet
      (zIndependentCoefficient B) (identityDrift d)
      (localBallEvolution hH hLE hd hlam hLam B hB v₀ hR).1
      (localBallEvolution hH hLE hd hlam hLam B hB v₀ hR).2 :=
  (existsUnique_localBallEvolution hH hLE hd hlam hLam B hB v₀ hR).exists.choose_spec

/-- Every actual realizing pair equals the chosen ball evolution. -/
theorem localBallEvolution_unique (E : LocalBallEvolution v₀ R)
    (hE : RealizesTerminalEvolution (euclideanBall v₀ R) (fun _ => 0)
      (isOpen_euclideanBall v₀ R).measurableSet
      (zIndependentCoefficient B) (identityDrift d) E.1 E.2) :
    E = localBallEvolution hH hLE hd hlam hLam B hB v₀ hR := by
  obtain ⟨E₀, hE₀, huniq⟩ := existsUnique_localBallEvolution hH hLE hd hlam hLam B hB v₀ hR
  exact (huniq E hE).trans (huniq _
    (localBallEvolution_realizes hH hLE hd hlam hLam B hB v₀ hR)).symm

/-- The master kernel is the second projection of that same unique evolution pair. -/
def localBallKernel : MovingFiberKernel (euclideanBall v₀ R) (fun _ => 0) :=
  (localBallEvolution hH hLE hd hlam hLam B hB v₀ hR).2

/-- The literal canonical signed finite-strip source potential in physical coordinates. -/
def ballSourcePotential (a T : ℝ) (F : KineticPoint d → ℝ) (P : KineticPoint d) : ℝ :=
  duhamelPotential (localBallKernel hH hLE hd hlam hLam B hB v₀ hR) T
    ((localStrip a T v₀ R).indicator F ∘ sectionTwoPoint) (sectionTwoPoint P)

/-- The canonical definition is exactly the potential used in the proof. -/
theorem ballSourcePotential_eq_boundedBallSourcePotential (a T : ℝ)
    (F : KineticPoint d → ℝ) :
    ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F =
      boundedBallSourcePotential (localBallKernel hH hLE hd hlam hLam B hB v₀ hR) a T F := by
  funext P
  rfl

/-- The exact planned signed bounded-source weak equation for the canonical ball potential. -/
theorem ballSourcePotential_weak
    (a T : ℝ) (haT : a < T) (F : KineticPoint d → ℝ)
    (hF : Measurable F) (hFb : ∃ M : ℝ, ∀ P ∈ localStrip a T v₀ R, |F P| ≤ M) :
    IsKineticWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d)
      (sectionTwoPoint '' localStrip a T v₀ R)
      (ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F ∘ sectionTwoPoint)
      (fun Q => -F (sectionTwoPoint Q)) := by
  obtain ⟨M, hb⟩ := hFb
  rw [ballSourcePotential_eq_boundedBallSourcePotential]
  exact boundedBallSourcePotential_weak B hB v₀ hR
    (localBallEvolution hH hLE hd hlam hLam B hB v₀ hR).1
    (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
    (localBallEvolution_realizes hH hLE hd hlam hLam B hB v₀ hR)
    a T (max M 0) (le_max_right _ _) F hF
    (fun P hP => (hb P hP).trans (le_max_left _ _))

/-- The exact planned bounded-Borel continuity, traces, and minimum barrier, including
continuity at initial and interior points of the literal canonical potential. -/
theorem ballSourcePotential_bounded_traces
    (a T M : ℝ) (haT : a < T) (hM : 0 ≤ M)
    (F : KineticPoint d → ℝ) (hF : Measurable F)
    (hFb : ∀ P ∈ localStrip a T v₀ R, |F P| ≤ M) :
    ContinuousOn (ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F)
      (localClosedStrip a T v₀ R) ∧
      (∀ P ∈ localTrace a T v₀ R,
        ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F P = 0) ∧
      ∀ P ∈ localStrip a T v₀ R,
        |ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F P| ≤
          M * min (T - P.time)
            ((R ^ 2 - vecNormSq (P.velocity - v₀)) / (2 * (d : ℝ) * lam)) := by
  rw [ballSourcePotential_eq_boundedBallSourcePotential]
  exact boundedBallSourcePotential_bounded_traces hH hd B hB v₀ hR
    (localBallEvolution hH hLE hd hlam hLam B hB v₀ hR).1
    (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
    (localBallEvolution_realizes hH hLE hd hlam hLam B hB v₀ hR)
    a T M haT hM F hF hFb
end

/-- Smoothness in physical product coordinates gives smoothness in the fixed native packing. -/
theorem boundary_probe_native_smooth (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm)) :
    ContDiff ℝ (⊤ : ℕ∞) ((φ ∘ sectionTwoPoint) ∘ evolutionHomeomorph d) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Vec d × Vec d => (q.1, q.2.2, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)
  exact (hφ.comp hs).comp (evolutionProdCLE d).contDiff

/-- Smooth physical compact probes have globally continuous values. -/
theorem boundary_probe_continuous (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm)) : Continuous φ := by
  have hc := hφ.continuous.comp (KineticPoint.homeomorphProd d).continuous
  have heq : (φ ∘ (KineticPoint.equivProd d).symm) ∘ KineticPoint.homeomorphProd d = φ := by
    funext P
    rfl
  rw [heq] at hc
  exact hc

/-- The compact-support finite-sum API in pointwise form. -/
theorem boundary_compact_sum {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i, f i x) := by
  have h := HasCompactSupport.finset_sum (s := Finset.univ) (f := f) (fun i _ => hf i)
  have heq : (∑ i, f i) = fun x => ∑ i, f i x := by
    funext x
    simp
  rw [heq] at h
  exact h

/-- An actual smooth compact probe has a compactly supported native kinetic operator. -/
theorem boundary_probe_operator_compact
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    {f : EvolutionVec d → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (transportedOperator B b f) := by
  have hij (i j : Fin d) : HasCompactSupport (fun x =>
      B (timeCoord d x) (diffusedCoord d x) (transportedCoord d x) i j *
        fderiv ℝ (fun y => fderiv ℝ f y (basisV j)) x (basisV i)) :=
    ((hc.fderiv_apply ℝ (basisV j)).fderiv_apply ℝ (basisV i)).mul_left
  have hj (i : Fin d) : HasCompactSupport (fun x => ∑ j,
      B (timeCoord d x) (diffusedCoord d x) (transportedCoord d x) i j *
        fderiv ℝ (fun y => fderiv ℝ f y (basisV j)) x (basisV i)) := by
    exact boundary_compact_sum (fun j => fun x =>
      B (timeCoord d x) (diffusedCoord d x) (transportedCoord d x) i j *
        fderiv ℝ (fun y => fderiv ℝ f y (basisV j)) x (basisV i)) (fun j => hij i j)
  have hh : HasCompactSupport (fun x => ∑ i, ∑ j,
      B (timeCoord d x) (diffusedCoord d x) (transportedCoord d x) i j *
        fderiv ℝ (fun y => fderiv ℝ f y (basisV j)) x (basisV i)) := by
    exact boundary_compact_sum (fun i => fun x => ∑ j,
      B (timeCoord d x) (diffusedCoord d x) (transportedCoord d x) i j *
        fderiv ℝ (fun y => fderiv ℝ f y (basisV j)) x (basisV i)) (fun i => hj i)
  have hzi (i : Fin d) : HasCompactSupport
      (fun x => b (diffusedCoord d x) i * fderiv ℝ f x (basisZ i)) :=
    (hc.fderiv_apply ℝ (basisZ i)).mul_left
  have hz : HasCompactSupport (fun x => ∑ i,
      b (diffusedCoord d x) i * fderiv ℝ f x (basisZ i)) := by
    exact boundary_compact_sum (fun i => fun x =>
      b (diffusedCoord d x) i * fderiv ℝ f x (basisZ i)) (fun i => hzi i)
  exact ((hc.fderiv_apply ℝ basisT).add hh).add hz

/-- The physical kinetic operator equals the native operator at the fixed swapped packing. -/
theorem boundary_probe_operator_native (B : CoefficientField d)
    (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (x : EvolutionVec d) :
    forwardKineticOperator (ofTimeVelocityCoefficient B) φ
      (sectionTwoPoint (evolutionHomeomorph d x)) =
    transportedOperator (zIndependentCoefficient B) (identityDrift d)
      ((φ ∘ sectionTwoPoint) ∘ evolutionHomeomorph d) x := by
  rw [forwardKineticOperator_eq_lop_identity]
  exact (transportedOperator_comp
    ((boundary_probe_native_smooth φ hφ).of_le (by simp)).contDiffAt).symm

/-- Smooth compact physical tests have smooth bounded actual operator data. -/
theorem boundary_probe_operator_bounded {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (hc : HasCompactSupport φ) :
    Continuous (forwardKineticOperator (ofTimeVelocityCoefficient B) φ) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ P,
        |forwardKineticOperator (ofTimeVelocityCoefficient B) φ P| ≤ M := by
  let H := (evolutionHomeomorph d).trans (sectionTwoHomeomorph d)
  let f := φ ∘ H
  have hfc := hc.comp_homeomorph H
  have hfs := boundary_probe_native_smooth φ hφ
  have hsm := (contDiffOn_duhamel_operator isOpen_univ
    (sectionTwoCoefficient_fullBounds lam Lam B hB).1 (identityDrift_smooth d)
    hfs.contDiffOn)
  have hopc :=
    (contDiffOn_univ.mp hsm).continuous
  have hopk := boundary_probe_operator_compact
    (zIndependentCoefficient B) (identityDrift d) hfc
  have heq : forwardKineticOperator (ofTimeVelocityCoefficient B) φ =
      transportedOperator (zIndependentCoefficient B) (identityDrift d) f ∘ H.symm := by
    funext P
    have h := boundary_probe_operator_native B φ hφ (H.symm P)
    change forwardKineticOperator (ofTimeVelocityCoefficient B) φ (H (H.symm P)) =
      transportedOperator (zIndependentCoefficient B) (identityDrift d) f (H.symm P) at h
    rw [Homeomorph.apply_symm_apply] at h
    exact h
  refine ⟨by rw [heq]; exact hopc.comp H.symm.continuous, ?_⟩
  obtain ⟨M, hM⟩ := hopk.exists_bound_of_continuous hopc
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro P
  rw [heq]
  exact (hM _).trans (le_max_left _ _)

/-- A continuous actual kinetic weak solution with smooth forcing is pointwise smooth. -/
theorem boundary_continuous_weak_smooth
    (hH : HormanderHypoellipticityStatement) {d : ℕ} {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (D : Set (KineticPoint d)) (hD : IsOpen D)
    (u g : KineticPoint d → ℝ) (hc : ContinuousOn u D)
    (hw : IsKineticWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d) D u g)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' D)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' D) ∧
      ∀ x ∈ evolutionHomeomorph d ⁻¹' D,
        transportedOperator (zIndependentCoefficient B) (identityDrift d)
          (u ∘ evolutionHomeomorph d) x = g (evolutionHomeomorph d x) := by
  obtain ⟨hsm, hsym, hell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  have hU := hD.preimage (evolutionHomeomorph d).continuous
  have hweak := (isWeakTransportedSolution_comp_iff _ _ _ _ _).2 hw
  have huc := hc.comp (evolutionHomeomorph d).continuous.continuousOn (fun _ hx => hx)
  obtain ⟨f, hf, hae⟩ := exists_smooth_representative_transported_source hH hB.1
    hsm hell (identityDrift_smooth d) zero_lt_one (identityDrift_bounds d).2 hU hweak hg
  have heq := Measure.eqOn_open_of_ae_eq hae hU huc hf.continuousOn
  have hu := hf.congr (fun x hx => heq hx)
  exact ⟨hu, duhamel_operator_eq_of_smooth_weak hU hsm hsym
    (identityDrift_smooth d) hu hg.continuousOn hweak⟩

/-- Native smoothness converts back to the stipulated physical product-coordinate carrier. -/
theorem boundary_native_smooth_to_physical
    (D : Set (KineticPoint d)) (u : KineticPoint d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' (sectionTwoPoint '' D))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' D) := by
  let a : ℝ × Vec d × Vec d → EvolutionVec d := fun q =>
    (evolutionProdCLE d).symm (q.1, q.2.2, q.2.1)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := (evolutionProdCLE d).symm.contDiff.comp
    (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
  have haeq (q : ℝ × Vec d × Vec d) :
      evolutionHomeomorph d (a q) = sectionTwoPoint ((KineticPoint.equivProd d).symm q) := by
    ext <;> simp only [a, evolutionProdCLE_symm_apply, time_evolutionHomeomorph,
      position_evolutionHomeomorph, velocity_evolutionHomeomorph, timeCoord_packPoint,
      diffusedCoord_packPoint, transportedCoord_packPoint] <;> rfl
  have hm : MapsTo a ((KineticPoint.equivProd d) '' D)
      (evolutionHomeomorph d ⁻¹' (sectionTwoPoint '' D)) := by
    rintro q ⟨P, hP, rfl⟩
    refine ⟨P, hP, ?_⟩
    simpa only [Equiv.symm_apply_apply] using (haeq ((KineticPoint.equivProd d) P)).symm
  have h := hu.comp ha.contDiffOn hm
  have heq : ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph d) ∘ a =
      u ∘ (KineticPoint.equivProd d).symm := by
    funext q
    simp only [Function.comp_apply, haeq]
    rfl
  rw [heq] at h
  exact h

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
