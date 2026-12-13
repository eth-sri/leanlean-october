module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundarySolutionRegularity
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceWeakIntegrability
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TerminalPointValue
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.UniquenessMeasure
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients
import Mathlib.Topology.TietzeExtension

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open Set

variable {d : ℕ}

section
open MeasureTheory SectionTwo Evolution TheoremA Parabolic
open scoped Topology
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- The literal boundary extension obtained by correcting the actual probe source. -/
def ballBoundarySolution (a T : ℝ) (φ : KineticPoint d → ℝ) (P : KineticPoint d) : ℝ :=
  φ P + ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T
    (forwardKineticOperator (ofTimeVelocityCoefficient B) φ) P

omit hH hLE hd hlam hLam B hB v₀ hR in
/-- Physical product-coordinate smoothness supplies the unswapped native regularity API. -/
theorem boundary_physical_smooth_to_native {D : Set (KineticPoint d)}
    {u : KineticPoint d → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' D)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' D) := by
  exact hu.comp (evolutionProdCLE d).contDiff.contDiffOn
    (fun x hx => ⟨evolutionHomeomorph d x, hx, rfl⟩)

/-- The source-planned smoothness, homogeneous equation, continuity and exact traces. -/
theorem ballBoundarySolution_smooth_traces
    (a T : ℝ) (haT : a < T) (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (hc : HasCompactSupport φ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ) ∘
        (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' localStrip a T v₀ R) ∧
    (∀ P ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B)
        (ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ) P = 0) ∧
    ContinuousOn (ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ)
      (localClosedStrip a T v₀ R) ∧
    EqOn (ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ) φ
      (localTrace a T v₀ R) := by
  let F := forwardKineticOperator (ofTimeVelocityCoefficient B) φ
  let W := ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F
  let D := localStrip a T v₀ R
  let D' := sectionTwoPoint '' D
  have hD : IsOpen D := isOpen_localStrip a T v₀ R
  have hD' := (sectionTwoHomeomorph d).isOpenMap _ hD
  obtain ⟨hFc, M, hM, hFb⟩ := boundary_probe_operator_bounded B hB φ hφ hc
  obtain ⟨hWc, hWtr, hWb⟩ := ballSourcePotential_bounded_traces hH hLE hd hlam hLam
    B hB v₀ hR a T M haT hM F hFc.measurable (fun P _ => hFb P)
  have hweak := ballSourcePotential_weak hH hLE hd hlam hLam B hB v₀ hR a T haT
    F hFc.measurable ⟨M, fun P _ => hFb P⟩
  have hWsc : ContinuousOn (W ∘ sectionTwoPoint) D' :=
    (hWc.mono (localStrip_subset_closed a T v₀ R)).comp
      (continuous_sectionTwoPoint d).continuousOn (by
        rintro Q ⟨P, hP, rfl⟩
        exact hP)
  have hsource : ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun Q => -F (sectionTwoPoint Q)) ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' D') := by
    have hsm := contDiffOn_duhamel_operator
      (hD'.preimage (evolutionHomeomorph d).continuous)
      (sectionTwoCoefficient_fullBounds lam Lam B hB).1 (identityDrift_smooth d)
      (boundary_probe_native_smooth φ hφ).contDiffOn
    have heq : ((fun Q => -F (sectionTwoPoint Q)) ∘ evolutionHomeomorph d) =
        fun x => -transportedOperator (zIndependentCoefficient B) (identityDrift d)
          ((φ ∘ sectionTwoPoint) ∘ evolutionHomeomorph d) x := by
      funext x
      exact congrArg Neg.neg (boundary_probe_operator_native B φ hφ x)
    rw [heq]
    exact hsm.neg
  obtain ⟨hWsm, hWop⟩ := boundary_continuous_weak_smooth hH B hB D' hD'
    (W ∘ sectionTwoPoint) (fun Q => -F (sectionTwoPoint Q)) hWsc hweak hsource
  have hWp := boundary_native_smooth_to_physical D W hWsm
  have hEsm :=
    hφ.contDiffOn.add hWp
  refine ⟨hEsm, ?_, (boundary_probe_continuous φ hφ).continuousOn.add hWc, ?_⟩
  · have hφr := isKineticC112On_of_contDiffOn hD
      (hφ.comp (evolutionProdCLE d).contDiff).contDiffOn
    have hWr := isKineticC112On_of_contDiffOn hD (boundary_physical_smooth_to_native hWp)
    intro P hP
    change forwardKineticOperator (ofTimeVelocityCoefficient B) (fun Q => φ Q + W Q) P = 0
    rw [comparison_forwardOperator_add hφr hWr _ hP]
    let x := (evolutionHomeomorph d).symm (sectionTwoPoint P)
    have hx : x ∈ evolutionHomeomorph d ⁻¹' D' := by
      change evolutionHomeomorph d x ∈ D'
      rw [Homeomorph.apply_symm_apply]
      exact ⟨P, hP, rfl⟩
    have h := hWop x hx
    have hs : ContDiffAt ℝ 2 ((W ∘ sectionTwoPoint) ∘ evolutionHomeomorph d) x :=
      (hWsm.contDiffAt
      ((hD'.preimage (evolutionHomeomorph d).continuous).mem_nhds hx)).of_le (by simp)
    rw [transportedOperator_comp hs] at h
    dsimp only [x] at h
    rw [Homeomorph.apply_symm_apply] at h
    change transportedForwardOperator (zIndependentCoefficient B) (identityDrift d)
      (W ∘ sectionTwoPoint) (sectionTwoPoint P) = -F P at h
    rw [forwardKineticOperator_eq_lop_identity B W]
    change F P + transportedForwardOperator (zIndependentCoefficient B) (identityDrift d)
      (W ∘ sectionTwoPoint) (sectionTwoPoint P) = 0
    rw [h, add_neg_cancel]
  · intro P hP
    change φ P + W P = φ P
    exact congrArg (fun x => φ P + x) (hWtr P hP) |>.trans (add_zero _)
end

section
open SectionTwo Evolution TheoremA Parabolic
open scoped Topology
/-- The closure of the nonempty open physical strip is the prescribed closed strip. -/
theorem closure_localStrip {a T : ℝ} (haT : a < T) (v₀ : Vec d) (R : ℝ) :
    closure (localStrip a T v₀ R) = localClosedStrip a T v₀ R := by
  let H := KineticPoint.homeomorphProd d
  have heq : localStrip a T v₀ R = H ⁻¹'
      (Ioo a T ×ˢ (univ ×ˢ euclideanBall v₀ R)) := by
    ext P
    simp
    change (a < P.time ∧ P.time < T ∧ P.velocity ∈ euclideanBall v₀ R) ↔
      (a < P.time ∧ P.time < T) ∧ P.velocity ∈ euclideanBall v₀ R
    tauto
  rw [heq, ← H.preimage_closure, closure_prod_eq, closure_prod_eq,
    closure_Ioo haT.ne, closure_univ]
  ext P
  simp
  change ((a ≤ P.time ∧ P.time ≤ T) ∧
    P.velocity ∈ closure (euclideanBall v₀ R)) ↔
    (a ≤ P.time ∧ P.time ≤ T ∧ P.velocity ∈ closure (euclideanBall v₀ R))
  tauto

/-- Physical joint smoothness supplies the swapped slice regularity for comparison. -/
theorem boundary_swapped_slice_regular {D : Set (KineticPoint d)}
    (hD : IsOpen D) {u : KineticPoint d → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' D)) (Q : KineticPoint d) (hQ : sectionTwoPoint Q ∈ D) :
    IsSliceRegularAt (u ∘ sectionTwoPoint) Q := by
  have hO : IsOpen ((KineticPoint.equivProd d) '' D) :=
    (KineticPoint.homeomorphProd d).isOpenMap D hD
  have hx : (KineticPoint.equivProd d) (sectionTwoPoint Q) ∈
      ((KineticPoint.equivProd d) '' D) := mem_image_of_mem _ hQ
  have hs := (hu.contDiffAt (hO.mem_nhds hx)).of_le
    (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have ha : ContDiff ℝ 2
      (fun q : ℝ × Vec d × Vec d => (q.1, q.2.2, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)
  change ContDiffAt ℝ 2 (u ∘ (KineticPoint.equivProd d).symm)
    (Q.time, Q.velocity, Q.position) at hs
  have h := hs.comp (f := fun q : ℝ × Vec d × Vec d => (q.1, q.2.2, q.2.1))
    (Q.time, Q.position, Q.velocity) ha.contDiffAt
  apply IsSliceRegularAt.of_contDiffAt
  exact h
end

section
open MeasureTheory SectionTwo Evolution TheoremA Parabolic
open scoped Topology
/-- A bounded homogeneous physical solution is ordered by its terminal and lateral traces. -/
theorem bounded_homogeneous_trace_comparison {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (a T : ℝ) (haT : a < T) (v₀ : Vec d) (R : ℝ)
    (u : KineticPoint d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' localStrip a T v₀ R))
    (he : ∀ P ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) u P = 0)
    (hc : ContinuousOn u (localClosedStrip a T v₀ R))
    (hb : ∃ M : ℝ, ∀ P ∈ localClosedStrip a T v₀ R, |u P| ≤ M)
    (c : ℝ) (htr : ∀ P ∈ localTrace a T v₀ R, u P ≤ c) :
    ∀ P ∈ localClosedStrip a T v₀ R, u P ≤ c := by
  obtain ⟨M, hM⟩ := hb
  have hopen : ∀ P ∈ localStrip a T v₀ R, u P ≤ c := by
    intro P hP
    let s := (a + P.time) / 2
    have has : a < s := by dsimp [s]; linarith only [hP.1]
    have hsP : s < P.time := by dsimp [s]; linarith only [hP.1]
    have hmclosed : MapsTo sectionTwoPoint
        (movingClosedSlab (euclideanBall v₀ R) (fun _ => 0) s T)
        (localClosedStrip a T v₀ R) := by
      intro Q hQ
      refine ⟨has.le.trans hQ.1, hQ.2.1, ?_⟩
      simpa only [mem_closure_movingDomain_iff, sub_zero, sectionTwoPoint] using hQ.2.2
    have hmactive : MapsTo sectionTwoPoint
        (movingActiveSlab (euclideanBall v₀ R) (fun _ => 0) s T)
        (localStrip a T v₀ R) := by
      intro Q hQ
      refine ⟨has.trans_le hQ.1, hQ.2.1, ?_⟩
      simpa only [mem_movingDomain_iff, mem_translateSet_iff_sub_mem, sub_zero,
        sectionTwoPoint] using hQ.2.2
    have hreg (Q : KineticPoint d)
        (hQ : Q ∈ movingActiveSlab (euclideanBall v₀ R) (fun _ => 0) s T) :
        IsSliceRegularAt (u ∘ sectionTwoPoint) Q :=
      boundary_swapped_slice_regular (isOpen_localStrip a T v₀ R) hu Q (hmactive hQ)
    have hmax := growth_comparison (isOpen_euclideanBall v₀ R) continuous_const
      hB.1 (sectionTwoCoefficient_fullBounds lam Lam B hB).2.2
      (identityDrift_bounds d).1 (le_refl 0) zero_le_one
      (a := s) (T := T) (u := fun Q => u (sectionTwoPoint Q) - c)
      ⟨M + |c|, fun Q hQ => by
        have hbQ := le_of_abs_le (hM _ (hmclosed hQ))
        have hcc := neg_le_abs c
        linarith only [hbQ, hcc]⟩
      ((hc.comp (continuous_sectionTwoPoint d).continuousOn hmclosed).sub continuousOn_const)
      (fun Q hQ => (hreg Q hQ).sub (IsSliceRegularAt.const c Q))
      (fun Q hQ => by
        change 0 ≤ viscousTransportedOperator (zIndependentCoefficient B) (identityDrift d) 0
          (fun Q => (u ∘ sectionTwoPoint) Q - (fun _ : KineticPoint d => c) Q) Q
        rw [viscousTransportedOperator_sub (hreg Q hQ) (IsSliceRegularAt.const c Q),
          viscousTransportedOperator_zero, viscousTransportedOperator_const]
        have hop := he _ (hmactive hQ)
        rw [forwardKineticOperator_eq_lop_identity] at hop
        change transportedForwardOperator (zIndependentCoefficient B) (identityDrift d)
          (u ∘ sectionTwoPoint) Q = 0 at hop
        rw [hop, sub_zero])
      (fun Q hQ hqt => by
        apply sub_nonpos.mpr
        apply htr
        refine Or.inl ⟨hqt, ?_⟩
        exact (hmclosed hQ).2.2)
      (fun Q hQ hqv => by
        apply sub_nonpos.mpr
        apply htr
        refine Or.inr ⟨(hmclosed hQ).1, (hmclosed hQ).2.1, ?_⟩
        simpa only [movingDomain, translateSet_zero, sectionTwoPoint] using hqv)
    have hQ : sectionTwoPoint P ∈
        movingClosedSlab (euclideanBall v₀ R) (fun _ => 0) s T := by
      refine ⟨hsP.le, hP.2.1.le, ?_⟩
      simpa only [mem_closure_movingDomain_iff, sub_zero, sectionTwoPoint] using
        subset_closure hP.2.2
    exact sub_nonpos.mp (hmax _ hQ)
  have hcl := le_on_closure hopen
    (by rwa [closure_localStrip haT]) continuousOn_const
  intro P hP
  exact hcl (by rwa [closure_localStrip haT])
end

section
open MeasureTheory SectionTwo Evolution TheoremA Parabolic
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- The literal boundary solution is bounded on its full closed strip. -/
theorem ballBoundarySolution_bounded
    (a T : ℝ) (_haT : a < T) (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (hc : HasCompactSupport φ) :
    ∃ M : ℝ, ∀ P ∈ localClosedStrip a T v₀ R,
      |ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ P| ≤ M := by
  let F := forwardKineticOperator (ofTimeVelocityCoefficient B) φ
  obtain ⟨hFc, M, hM, hFb⟩ := boundary_probe_operator_bounded B hB φ hφ hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous (boundary_probe_continuous φ hφ)
  have hgb := (boundedBallSource_extension a T M v₀ R hM F hFc.measurable
    (fun P _ => hFb P)).2
  refine ⟨C + (T - a) * M, ?_⟩
  intro P hP
  have hw := abs_duhamelPotential_le (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
    _ M hM hgb (sectionTwoPoint P) T hP.2.1
  have ht :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hP.1 T) hM
  exact (abs_add_le _ _).trans (add_le_add (hC P) (hw.trans ht))

/-- Boundary order controls the actual solution at every closed-strip point. -/
theorem ballBoundarySolution_le_of_trace
    (a T : ℝ) (haT : a < T) (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (hc : HasCompactSupport φ) (c : ℝ)
    (htrace : ∀ P ∈ localTrace a T v₀ R, φ P ≤ c) :
    ∀ P ∈ localClosedStrip a T v₀ R,
      ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ P ≤ c := by
  obtain ⟨hsm, he, hcont, htr⟩ :=
    ballBoundarySolution_smooth_traces hH hLE hd hlam hLam B hB v₀ hR a T haT φ hφ hc
  exact bounded_homogeneous_trace_comparison B hB a T haT v₀ R _ hsm he hcont
    (ballBoundarySolution_bounded hH hLE hd hlam hLam B hB v₀ hR a T haT φ hφ hc)
    c (fun P hP => by rw [htr hP]; exact htrace P hP)
end

section
open MeasureTheory SectionTwo
/-- Finite physical measures are determined by the stipulated smooth product-coordinate tests. -/
theorem boundary_measure_ext (μ ν : Measure (KineticPoint d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : KineticPoint d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm) →
      HasCompactSupport φ → (∫ P, φ P ∂μ) = ∫ P, φ P ∂ν) : μ = ν := by
  let H := KineticPoint.homeomorphProd d
  have hmap : μ.map H = ν.map H := by
    apply measure_eq_of_smooth_integral_eq isOpen_univ
    · simp only [compl_univ, measure_empty]
    · simp only [compl_univ, measure_empty]
    intro ψ hψ hc _ _
    rw [integral_map H.measurable.aemeasurable hψ.continuous.measurable.aestronglyMeasurable,
      integral_map H.measurable.aemeasurable hψ.continuous.measurable.aestronglyMeasurable]
    apply h (ψ ∘ H)
    · have heq : (ψ ∘ H) ∘ (KineticPoint.equivProd d).symm = ψ := by
        funext q
        exact congrArg ψ (H.apply_symm_apply q)
      rwa [heq]
    · exact hc.comp_homeomorph H
  exact H.measurableEmbedding.map_injective hmap
end

section
open MeasureTheory SectionTwo Evolution TheoremA Parabolic
/-- Scalar factors commute with the literal Duhamel potential. -/
theorem boundary_duhamelPotential_const_mul {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (c : ℝ)
    (g : KineticPoint d → ℝ) (T : ℝ) (P : KineticPoint d) :
    duhamelPotential K T (fun Q => c * g Q) P = c * duhamelPotential K T g P := by
  unfold duhamelPotential
  have heq : duhamelIntegrand K (fun Q => c * g Q) P =
      fun r => c * duhamelIntegrand K g P r := by
    funext r
    unfold duhamelIntegrand
    split
    · exact integral_const_mul c _
    · exact (mul_zero c).symm
  rw [heq, integral_const_mul]

variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- Bounded measurable sources add under the canonical finite-strip integral. -/
theorem boundary_ballSourcePotential_add (a T : ℝ) (F G : KineticPoint d → ℝ)
    (hF : Measurable F) (hG : Measurable G)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hFb : ∀ P ∈ localStrip a T v₀ R, |F P| ≤ M)
    (hGb : ∀ P ∈ localStrip a T v₀ R, |G P| ≤ N) (P : KineticPoint d) :
    ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T (fun Q => F Q + G Q) P =
      ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F P +
      ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T G P := by
  have heq : (localStrip a T v₀ R).indicator (fun Q => F Q + G Q) ∘ sectionTwoPoint =
      fun Q => (localStrip a T v₀ R).indicator F (sectionTwoPoint Q) +
        (localStrip a T v₀ R).indicator G (sectionTwoPoint Q) := by
    funext Q
    by_cases hQ : sectionTwoPoint Q ∈ localStrip a T v₀ R
    · simp only [Function.comp_apply, indicator_of_mem hQ]
    · simp only [Function.comp_apply, indicator_of_notMem hQ, add_zero]
  unfold ballSourcePotential
  rw [heq]
  obtain ⟨hFm, hFbound⟩ := boundedBallSource_extension a T M v₀ R hM F hF hFb
  obtain ⟨hGm, hGbound⟩ := boundedBallSource_extension a T N v₀ R hN G hG hGb
  exact duhamelPotential_add_bounded _ (isOpen_euclideanBall v₀ R).measurableSet
    continuous_const _ _ hFm hGm M N hM hN hFbound hGbound T (sectionTwoPoint P)

/-- Scalar factors pass through the canonical finite-strip source potential. -/
theorem boundary_ballSourcePotential_const_mul (a T c : ℝ)
    (F : KineticPoint d → ℝ) (P : KineticPoint d) :
    ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T (fun Q => c * F Q) P =
      c * ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F P := by
  have heq : (localStrip a T v₀ R).indicator (fun Q => c * F Q) ∘ sectionTwoPoint =
      fun Q => c * (localStrip a T v₀ R).indicator F (sectionTwoPoint Q) := by
    funext Q
    by_cases hQ : sectionTwoPoint Q ∈ localStrip a T v₀ R
    · simp only [Function.comp_apply, indicator_of_mem hQ]
    · simp only [Function.comp_apply, indicator_of_notMem hQ, mul_zero]
  unfold ballSourcePotential
  rw [heq, boundary_duhamelPotential_const_mul]
  rfl

/-- The actual homogeneous boundary reconstruction adds for smooth compact probes. -/
theorem ballBoundarySolution_add (a T : ℝ) (φ ψ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (hψ : ContDiff ℝ (⊤ : ℕ∞) (ψ ∘ (KineticPoint.equivProd d).symm))
    (hcφ : HasCompactSupport φ) (hcψ : HasCompactSupport ψ) (P : KineticPoint d) :
    ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T (fun Q => φ Q + ψ Q) P =
      ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ P +
      ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T ψ P := by
  have hφr := isKineticC112On_of_contDiffOn isOpen_univ
    (hφ.comp (evolutionProdCLE d).contDiff).contDiffOn
  have hψr := isKineticC112On_of_contDiffOn isOpen_univ
    (hψ.comp (evolutionProdCLE d).contDiff).contDiffOn
  have heq : forwardKineticOperator (ofTimeVelocityCoefficient B) (fun Q => φ Q + ψ Q) =
      fun Q => forwardKineticOperator (ofTimeVelocityCoefficient B) φ Q +
        forwardKineticOperator (ofTimeVelocityCoefficient B) ψ Q :=
    funext (fun Q => comparison_forwardOperator_add hφr hψr _ (mem_univ Q))
  obtain ⟨hFc, M, hM, hFb⟩ := boundary_probe_operator_bounded B hB φ hφ hcφ
  obtain ⟨hGc, N, hN, hGb⟩ := boundary_probe_operator_bounded B hB ψ hψ hcψ
  unfold ballBoundarySolution
  rw [heq, boundary_ballSourcePotential_add hH hLE hd hlam hLam B hB v₀ hR
    a T _ _ hFc.measurable hGc.measurable M N hM hN
    (fun Q _ => hFb Q) (fun Q _ => hGb Q)]
  ring

/-- The boundary reconstruction is homogeneous under scalar multiplication of probes. -/
theorem ballBoundarySolution_const_mul (a T c : ℝ) (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm)) (P : KineticPoint d) :
    ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T (fun Q => c * φ Q) P =
      c * ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ P := by
  have hφr := isKineticC112On_of_contDiffOn isOpen_univ
    (hφ.comp (evolutionProdCLE d).contDiff).contDiffOn
  have heq : forwardKineticOperator (ofTimeVelocityCoefficient B) (fun Q => c * φ Q) =
      fun Q => c * forwardKineticOperator (ofTimeVelocityCoefficient B) φ Q :=
    funext (fun Q => comparison_forwardOperator_const_mul hφr c _ (mem_univ Q))
  unfold ballBoundarySolution
  rw [heq, boundary_ballSourcePotential_const_mul]
  ring
end

section
open MeasureTheory SectionTwo Evolution TheoremA Parabolic
open scoped CompactlySupported
/-- Ambient smooth compact probes in exactly the stipulated physical product coordinates. -/
def boundaryProbeSubmodule (d : ℕ) : Submodule ℝ (ℝ × Vec d × Vec d → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun _c _f hf => ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

section
variable {d : ℕ}

/-- The literal physical function represented by an ambient product probe. -/
def boundaryProbePhysical (f : boundaryProbeSubmodule d) : KineticPoint d → ℝ :=
  f.1 ∘ KineticPoint.equivProd d

/-- Every probe has the full stipulated smoothness, continuity and compact support. -/
theorem boundaryProbePhysical_regular (f : boundaryProbeSubmodule d) :
    ContDiff ℝ (⊤ : ℕ∞) (boundaryProbePhysical f ∘ (KineticPoint.equivProd d).symm) ∧
      Continuous (boundaryProbePhysical f) ∧ HasCompactSupport (boundaryProbePhysical f) := by
  have heq : boundaryProbePhysical f ∘ (KineticPoint.equivProd d).symm = f.1 := by
    funext q
    exact congrArg f.1 ((KineticPoint.equivProd d).apply_symm_apply q)
  refine ⟨by rw [heq]; exact f.2.1, ?_, ?_⟩
  · exact f.2.1.continuous.comp (KineticPoint.homeomorphProd d).continuous
  · exact f.2.2.comp_homeomorph (KineticPoint.homeomorphProd d)

/-- A probe restricts to a genuine compactly supported continuous function on the full trace. -/
def boundaryProbeCc (a T : ℝ) (v₀ : Vec d) (R : ℝ)
    (f : boundaryProbeSubmodule d) : C_c(localTrace a T v₀ R, ℝ) where
  toFun P := boundaryProbePhysical f P.1
  continuous_toFun := (boundaryProbePhysical_regular f).2.1.comp continuous_subtype_val
  hasCompactSupport' := (boundaryProbePhysical_regular f).2.2.comp_isClosedEmbedding
    (isClosed_localTrace a T v₀ R).isClosedEmbedding_subtypeVal

/-- Trace restriction is linear before any functional or measure is selected. -/
def boundaryProbeCcLinear (a T : ℝ) (v₀ : Vec d) (R : ℝ) :
    boundaryProbeSubmodule d →ₗ[ℝ] C_c(localTrace a T v₀ R, ℝ) where
  toFun := boundaryProbeCc a T v₀ R
  map_add' f g := by ext P; rfl
  map_smul' c f := by ext P; rfl

/-- Products of a probe with itself supply squares in the dense trace range. -/
theorem boundaryProbeCc_sq (a T : ℝ) (v₀ : Vec d) (R : ℝ)
    (f : boundaryProbeSubmodule d) :
    ∃ g : boundaryProbeSubmodule d,
      boundaryProbeCcLinear a T v₀ R g =
        boundaryProbeCcLinear a T v₀ R f * boundaryProbeCcLinear a T v₀ R f := by
  refine ⟨⟨fun x => f.1 x * f.1 x, f.2.1.mul f.2.1, f.2.2.mul_left⟩, ?_⟩
  ext P
  rfl

end

variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- Actual homogeneous reconstruction values form a linear functional on smooth probes. -/
def boundaryProbeValueLinear (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}) :
    boundaryProbeSubmodule d →ₗ[ℝ] ℝ where
  toFun f := ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR
    P.1.time T.1 (boundaryProbePhysical f) P.1
  map_add' f g := ballBoundarySolution_add hH hLE hd hlam hLam B hB v₀ hR _ _ _ _
    (boundaryProbePhysical_regular f).1 (boundaryProbePhysical_regular g).1
    (boundaryProbePhysical_regular f).2.2 (boundaryProbePhysical_regular g).2.2 P.1
  map_smul' c f := ballBoundarySolution_const_mul hH hLE hd hlam hLam B hB v₀ hR _ _ c _
    (boundaryProbePhysical_regular f).1 P.1
end

section
open MeasureTheory Evolution Topology
open scoped CompactlySupported Topology
/-- Every compact continuous datum on the closed trace is uniformly approximated by probes. -/
theorem boundaryProbeCc_dense (a T : ℝ) (v₀ : Vec d) (R : ℝ)
    (g : C_c(localTrace a T v₀ R, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : boundaryProbeSubmodule d,
      ∀ P, |boundaryProbeCcLinear a T v₀ R f P - g P| ≤ ε := by
  let j : localTrace a T v₀ R → ℝ × Vec d × Vec d :=
    fun P => (KineticPoint.homeomorphProd d) P.1
  have hj := (KineticPoint.homeomorphProd d).isClosedEmbedding.comp
    (isClosed_localTrace a T v₀ R).isClosedEmbedding_subtypeVal
  obtain ⟨G, -, hG⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
    g.toBoundedContinuousFunction hj
  have hK : IsCompact (j '' tsupport (g : localTrace a T v₀ R → ℝ)) :=
    g.hasCompactSupport.isCompact.image hj.continuous
  obtain ⟨χ, hχ, hc, -, -, hone⟩ :=
    exists_smooth_bump_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ _)
  let F : C_c(ℝ × Vec d × Vec d, ℝ) :=
    ⟨⟨fun q => χ q * G q, hχ.continuous.mul G.continuous⟩, hc.mul_right⟩
  have hFg (P : localTrace a T v₀ R) : F (j P) = g P := by
    have heq : G (j P) = g P := congrFun hG P
    by_cases hP : g P = 0
    · change χ (j P) * G (j P) = g P
      rw [heq, hP, mul_zero]
    · change χ (j P) * G (j P) = g P
      rw [hone _ ⟨P, subset_tsupport _ hP, rfl⟩, one_mul, heq]
  obtain ⟨f, hf, hclose⟩ := exists_smooth_compact_probe_close F ε hε
  refine ⟨⟨f, hf, f.hasCompactSupport⟩, ?_⟩
  intro P
  have h := hclose (j P)
  rw [hFg] at h
  exact h
end

section
open SectionTwo Evolution TheoremA Parabolic
open scoped CompactlySupported
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

section
variable (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})

/-- Smooth probe values obey the boundary supremum contraction. -/
theorem boundaryProbeValueLinear_bound (f : boundaryProbeSubmodule d) (c : ℝ)
    (_hc : 0 ≤ c) (hbd : ∀ Q, |boundaryProbeCcLinear P.1.time T.1 v₀ R f Q| ≤ c) :
    |boundaryProbeValueLinear hH hLE hd hlam hLam B hB v₀ hR P T f| ≤ c := by
  have hp : P.1 ∈ localClosedStrip P.1.time T.1 v₀ R :=
    ⟨le_rfl, T.2.le, subset_closure P.2⟩
  have hu := ballBoundarySolution_le_of_trace hH hLE hd hlam hLam B hB v₀ hR
    P.1.time T.1 T.2 (boundaryProbePhysical f) (boundaryProbePhysical_regular f).1
    (boundaryProbePhysical_regular f).2.2 c
    (fun Q hQ => (le_abs_self _).trans (hbd ⟨Q, hQ⟩)) P.1 hp
  have hn := ballBoundarySolution_le_of_trace hH hLE hd hlam hLam B hB v₀ hR
    P.1.time T.1 T.2 (boundaryProbePhysical (-f)) (boundaryProbePhysical_regular (-f)).1
    (boundaryProbePhysical_regular (-f)).2.2 c (fun Q hQ => by
      exact (neg_le_abs _).trans (hbd ⟨Q, hQ⟩)) P.1 hp
  have heq := (boundaryProbeValueLinear hH hLE hd hlam hLam B hB v₀ hR P T).map_neg f
  change boundaryProbeValueLinear hH hLE hd hlam hLam B hB v₀ hR P T (-f) = _ at heq
  change boundaryProbeValueLinear hH hLE hd hlam hLam B hB v₀ hR P T (-f) ≤ c at hn
  rw [heq] at hn
  exact abs_le.mpr ⟨neg_le.mp hn, hu⟩

/-- Nonnegative trace data have nonnegative actual homogeneous values. -/
theorem boundaryProbeValueLinear_nonneg (f : boundaryProbeSubmodule d)
    (hbd : ∀ Q, 0 ≤ boundaryProbeCcLinear P.1.time T.1 v₀ R f Q) :
    0 ≤ boundaryProbeValueLinear hH hLE hd hlam hLam B hB v₀ hR P T f := by
  have hp : P.1 ∈ localClosedStrip P.1.time T.1 v₀ R :=
    ⟨le_rfl, T.2.le, subset_closure P.2⟩
  have hn := ballBoundarySolution_le_of_trace hH hLE hd hlam hLam B hB v₀ hR
    P.1.time T.1 T.2 (boundaryProbePhysical (-f)) (boundaryProbePhysical_regular (-f)).1
    (boundaryProbePhysical_regular (-f)).2.2 0 (fun Q hQ => by
      exact neg_nonpos.mpr (hbd ⟨Q, hQ⟩)) P.1 hp
  have heq := (boundaryProbeValueLinear hH hLE hd hlam hLam B hB v₀ hR P T).map_neg f
  change boundaryProbeValueLinear hH hLE hd hlam hLam B hB v₀ hR P T (-f) ≤ 0 at hn
  rw [heq] at hn
  exact neg_nonpos.mp hn

/-- Existence and uniqueness of the positive contraction extending the actual probe values. -/
theorem existsUnique_ballBoundaryFunctional :
    ∃! ℓ : C_c(localTrace P.1.time T.1 v₀ R, ℝ) →ₚ[ℝ] ℝ,
      (∀ (f : C_c(localTrace P.1.time T.1 v₀ R, ℝ)) (c : ℝ), 0 ≤ c →
        (∀ Q, |f Q| ≤ c) → |ℓ f| ≤ c) ∧
      ∀ f : boundaryProbeSubmodule d, ℓ (boundaryProbeCcLinear P.1.time T.1 v₀ R f) =
        boundaryProbeValueLinear hH hLE hd hlam hLam B hB v₀ hR P T f := by
  obtain ⟨ℓ, hbd, hagree⟩ := exists_positive_extension_of_dense
    (boundaryProbeCcLinear P.1.time T.1 v₀ R)
    (boundaryProbeValueLinear hH hLE hd hlam hLam B hB v₀ hR P T)
    (boundaryProbeValueLinear_bound hH hLE hd hlam hLam B hB v₀ hR P T)
    (boundaryProbeValueLinear_nonneg hH hLE hd hlam hLam B hB v₀ hR P T)
    (boundaryProbeCc_sq P.1.time T.1 v₀ R) (boundaryProbeCc_dense P.1.time T.1 v₀ R)
  refine ⟨ℓ, ⟨hbd, hagree⟩, fun k hk => ?_⟩
  have hlin := eq_of_bounded_of_dense
    (boundaryProbeCcLinear P.1.time T.1 v₀ R) k.toLinearMap ℓ.toLinearMap hk.1 hbd
    (fun f => (hk.2 f).trans (hagree f).symm) (boundaryProbeCc_dense P.1.time T.1 v₀ R)
  exact PositiveLinearMap.ext (fun f => LinearMap.congr_fun hlin f)
end

end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
