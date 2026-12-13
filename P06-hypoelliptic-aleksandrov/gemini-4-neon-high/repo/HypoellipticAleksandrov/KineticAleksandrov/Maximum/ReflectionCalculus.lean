module

public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonBoundary
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.MajorantKinetic
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.BorelConvolution
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.BorelMatrixError
import Mathlib.Topology.Order.OrderClosed
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open Set

variable {d : ℕ}

section
open HypoellipticAleksandrov.Parabolic
section
variable {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)

/-- The terminal face supplies an exit-boundary point for every positive-radius cylinder. -/
theorem comparison_exitBoundary_nonempty :
    (exitBoundary Z₀ R hR).Nonempty := by
  let P : KineticPoint d := ⟨Z₀.time + R ^ 2,Z₀.position + R ^ 2 • Z₀.velocity,Z₀.velocity⟩
  refine ⟨P,(mem_exitBoundary_iff Z₀ P R hR).2 ⟨?_,Or.inl rfl⟩⟩
  rw [comparison_closure_forwardCylinder_eq]
  have hx : relativePosition Z₀ P = 0 := by
    ext i
    simp only [relativePosition,P,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    ring
  change (Z₀.time ≤ Z₀.time + R ^ 2 ∧ Z₀.time + R ^ 2 ≤ Z₀.time + R ^ 2) ∧
    relativePosition Z₀ P ∈ euclideanClosedBall 0 (R ^ 3) ∧
    relativeVelocity Z₀ P ∈ euclideanClosedBall 0 R
  rw [hx]
  simp [P,relativeVelocity,euclideanClosedBall,euclideanSqDist,
    vecNormSq,vecDot,sq_nonneg]

/-- A scalar boundary bound propagates for a strict subsolution on a compact cylinder. -/
theorem comparison_strict_compact_bound
    {D : Set (KineticPoint d)} (hD : IsOpen D)
    (hQD : closure (forwardCylinder Z₀ R hR) ⊆ D)
    {u : KineticPoint d → ℝ} (hu : IsKineticC112On u D)
    (A : FullKineticCoefficient d)
    (hA : ∀ P ∈ D, (A P.time P.position P.velocity).PosSemidef)
    (hstrict : ∀ P ∈ D, 0 < u P → 0 < forwardKineticOperator A u P)
    (M : ℝ) (hM : 0 ≤ M) (hboundary : ∀ P ∈ exitBoundary Z₀ R hR, u P ≤ M) :
    ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤ M := by
  intro P hP
  by_contra hn
  have hpos := not_le.mp hn
  obtain ⟨p,hp,hmax⟩ := (isCompact_closure_forwardCylinder Z₀ R hR).exists_isMaxOn
    ⟨P,hP⟩ (hu.continuousOn.mono hQD)
  have hpPos := lt_of_le_of_lt hM (lt_of_lt_of_le hpos (hmax hP))
  have hpexit := comparison_inner_maximum_exclusion Z₀ R hR hD hQD hu A hA hstrict hp hmax hpPos
  exact (not_le.mpr hpos) ((hmax hP).trans (hboundary p hpexit))

/-- Retractions and exhaustion pass a strict comparison bound to the original closure. -/
theorem comparison_boundary_limit
    (A : FullKineticCoefficient d) (u : KineticPoint d → ℝ)
    (hA : ∀ P ∈ forwardCylinder Z₀ R hR, (A P.time P.position P.velocity).PosSemidef)
    (hcont : ContinuousOn u (closure (forwardCylinder Z₀ R hR)))
    (hreg : IsKineticC112On u (forwardCylinder Z₀ R hR))
    (hstrict : ∀ P ∈ forwardCylinder Z₀ R hR, 0 < u P →
      0 < forwardKineticOperator A u P)
    (M : ℝ) (hM : 0 ≤ M) (hboundary : ∀ P ∈ exitBoundary Z₀ R hR, u P ≤ M) :
    ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤ M := by
  have hb : sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) ≤ M := by
    apply csSup_le ((comparison_exitBoundary_nonempty Z₀ R hR).image _)
    rintro _ ⟨P,hP,rfl⟩
    exact max_le (hboundary P hP) hM
  have hinterior : ∀ P ∈ forwardCylinder Z₀ R hR, u P ≤ M := by
    intro P hP
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨η,hη,hbound⟩ := comparison_exit_boundary_approx Z₀ R hR u hcont hε
    obtain ⟨τ,hτ,hexhaust⟩ := innerCylinder_exhaustion Z₀ R hR P hP
    let δ := min (R ^ 2 / 4) (min η τ / 2)
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδlt : δ < R ^ 2 / 2 := by
      have h := min_le_left (R ^ 2 / 4) (min η τ / 2)
      nlinarith [sq_pos_of_pos hR]
    have hδη : δ < η := by
      have h1 : δ ≤ min η τ / 2 := min_le_right _ _
      have h2 := min_le_left η τ
      linarith
    have hδτ : δ < τ := by
      have h1 : δ ≤ min η τ / 2 := min_le_right _ _
      have h2 := min_le_right η τ
      linarith
    obtain ⟨hr,heq⟩ := innerCylinder_eq_forwardCylinder Z₀ R hR δ hδ0 hδlt
    obtain ⟨hr',heqB⟩ := innerExitBoundary_eq_exitBoundary Z₀ R hR δ hδ0 hδlt
    have hQD : closure (forwardCylinder (innerCentre Z₀ δ)
        (innerRatio R hR δ hδ0 hδlt * R) hr) ⊆ forwardCylinder Z₀ R hR := by
      rw [← heq]
      exact closure_innerCylinder_subset Z₀ R hR δ hδ0 hδlt
    have hPinner := hexhaust δ hδ0 hδlt hδτ
    rw [heq] at hPinner
    apply comparison_strict_compact_bound (innerCentre Z₀ δ) _ hr
      (isOpen_forwardCylinder Z₀ R hR) hQD hreg A hA hstrict (M + ε)
      (by linarith only [hM,hε]) ?_ P (subset_closure hPinner)
    intro p hp
    have hpB : p ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt := by
      rwa [heqB]
    exact (le_max_left (u p) 0).trans ((hbound δ hδ0 hδlt hδη p hpB).trans
      (by linarith only [hb]))
  exact le_on_closure hinterior hcont continuousOn_const

/-- The source kinetic comparison principle with pointwise positive semidefinite coefficients. -/
theorem kinetic_comparison
    (A : FullKineticCoefficient d) (u : KineticPoint d → ℝ)
    (hA : ∀ P ∈ forwardCylinder Z₀ R hR, (A P.time P.position P.velocity).PosSemidef)
    (hcont : ContinuousOn u (closure (forwardCylinder Z₀ R hR)))
    (hreg : IsKineticC112On u (forwardCylinder Z₀ R hR))
    (hsub : ∀ P ∈ forwardCylinder Z₀ R hR, 0 < u P →
      0 ≤ forwardKineticOperator A u P) :
    ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤
      sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) := by
  let M := sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR)
  have hbd : BddAbove ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) :=
    ((isCompact_closure_forwardCylinder Z₀ R hR).bddAbove_image
      (hcont.sup continuousOn_const)).mono (image_mono (fun _ h => h.1))
  have hM : 0 ≤ M := by
    obtain ⟨p,hp⟩ := comparison_exitBoundary_nonempty Z₀ R hR
    exact (le_max_right (u p) 0).trans (le_csSup hbd (mem_image_of_mem _ hp))
  intro P hP
  apply le_of_forall_pos_le_add
  intro ε hε
  let e := ε / (R ^ 2 + 1)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨hle,hregular,hstrict⟩ := comparison_strictification Z₀ R hR A u hreg hsub e he
  have hc : ContinuousOn (fun p => u p + e * (p.time - Z₀.time - R ^ 2))
      (closure (forwardCylinder Z₀ R hR)) :=
    hcont.add (continuous_const.mul
      ((continuous_time.sub continuous_const).sub continuous_const)).continuousOn
  have hbound := comparison_boundary_limit Z₀ R hR A _ hA hc hregular
    (fun p hp hpos => lt_of_lt_of_le he (hstrict p hp hpos)) M hM
    (fun p hp => (hle p hp.1).trans ((le_max_left (u p) 0).trans
      (le_csSup hbd (mem_image_of_mem _ hp)))) P hP
  have ht := (closure_forwardCylinder_bounds Z₀ R hR hP).1.1
  change Z₀.time ≤ P.time at ht
  have herr : e * R ^ 2 ≤ ε := by
    dsimp only [e]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [hε.le]
  change u P + e * (P.time - Z₀.time - R ^ 2) ≤ M at hbound
  nlinarith only [hbound,ht,he.le,herr]
end

end

section
open HypoellipticAleksandrov.Parabolic MeasureTheory
/-- The source cutoff vanishes below half the positive threshold and equals one above it. -/
def abpPositiveCutoff (ε : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((2 * s - ε) / ε)

/-- Smoothness and the exact range and threshold properties of the cutoff. -/
theorem abpPositiveCutoff_spec {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (abpPositiveCutoff ε) ∧
      (∀ s, 0 ≤ abpPositiveCutoff ε s ∧ abpPositiveCutoff ε s ≤ 1) ∧
      (∀ s, s ≤ ε / 2 → abpPositiveCutoff ε s = 0) ∧
      (∀ s, ε ≤ s → abpPositiveCutoff ε s = 1) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (2 * s - ε) / ε) := by fun_prop
  refine ⟨Real.smoothTransition.contDiff.comp hc,?_,?_,?_⟩
  · intro s
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hε.le
    linarith only [hs]
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hε]
    linarith only [hs]

/-- Contraction of two continuous matrix fields is continuous in the native matrix API. -/
theorem continuousOn_matrixContraction {E : Type*} [TopologicalSpace E] {d : ℕ}
    {D : Set E} {A H : E → Mat d}
    (hA : ContinuousOn A D) (hH : ContinuousOn H D) :
    ContinuousOn (fun P => HypoellipticAleksandrov.matrixContraction (A P) (H P)) D := by
  unfold HypoellipticAleksandrov.matrixContraction
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact ((continuous_apply j).comp_continuousOn
    ((continuous_apply i).comp_continuousOn hA)).mul
    ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hH))

/-- The forward operator of a classical function is continuous for continuous coefficients. -/
theorem continuousOn_forwardKineticOperator {D : Set (KineticPoint d)}
    {u : KineticPoint d → ℝ} (hu : IsKineticC112On u D) (A : FullKineticCoefficient d)
    (hA : ContinuousOn (fun P : KineticPoint d => A P.time P.position P.velocity) D) :
    ContinuousOn (forwardKineticOperator A u) D := by
  have hdot : ContinuousOn (fun P => vecDot P.velocity (kineticPositionGradient u P)) D := by
    unfold vecDot
    apply continuousOn_finsetSum
    intro i _
    exact ((continuous_apply i).comp continuous_velocity).continuousOn.mul
      ((continuous_apply i).comp_continuousOn hu.continuousOn_kineticPositionGradient)
  exact (hu.continuousOn_kineticTimeDerivative.add hdot).add
    (continuousOn_matrixContraction hA hu.continuousOn_kineticVelocityHessian)

/-- The continuous defect and its positive-set cutoff have the source a.e. domination. -/
theorem abp_defect_cutoff {Q : Set (KineticPoint d)} (hQ : MeasurableSet Q)
    (A : FullKineticCoefficient d) (u g₀ : KineticPoint d → ℝ)
    (hu : IsKineticC112On u Q)
    (hA : ContinuousOn (fun P : KineticPoint d => A P.time P.position P.velocity) Q)
    (hg₀0 : ∀ P ∈ Q, 0 ≤ g₀ P)
    (hsub : ∀ᵐ P ∂(volume.restrict Q), -g₀ P ≤ forwardKineticOperator A u P)
    (ε : ℝ) (hε : 0 < ε) :
    let g := fun P => max (-forwardKineticOperator A u P) 0
    ContinuousOn g Q ∧ (∀ P, 0 ≤ g P) ∧
      (∀ P, 0 ≤ forwardKineticOperator A u P + g P) ∧
      (∀ᵐ P ∂(volume.restrict Q), 0 ≤ abpPositiveCutoff ε (u P) * g P ∧
        abpPositiveCutoff ε (u P) * g P ≤ {z | 0 < u z}.indicator g₀ P) := by
  dsimp only
  have hcut := abpPositiveCutoff_spec hε
  refine ⟨(continuousOn_forwardKineticOperator hu A hA).neg.sup continuousOn_const,
    fun P => le_max_right _ _,fun P => ?_,?_⟩
  · have h := le_max_left (-forwardKineticOperator A u P) 0
    linarith only [h]
  · filter_upwards [hsub,ae_restrict_mem hQ] with P hP hPQ
    refine ⟨mul_nonneg (hcut.2.1 _).1 (le_max_right _ _),?_⟩
    by_cases hpos : 0 < u P
    · rw [indicator_of_mem (show P ∈ {z | 0 < u z} from hpos)]
      have hg : max (-forwardKineticOperator A u P) 0 ≤ g₀ P :=
        max_le (by linarith only [hP]) (hg₀0 P hPQ)
      exact (mul_le_of_le_one_left (le_max_right _ _) (hcut.2.1 _).2).trans hg
    · rw [indicator_of_notMem (show P ∉ {z | 0 < u z} from hpos),
        hcut.2.2.1 _ (by linarith [not_lt.mp hpos]),zero_mul]
end

section
open HypoellipticAleksandrov.Parabolic
/-- Potential comparison with the operator inequality derived from its source premises. -/
theorem abp_potential_comparison
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (A : FullKineticCoefficient d) (u W g : KineticPoint d → ℝ)
    (hu : IsKineticC112On u (forwardCylinder Z₀ R hR))
    (hW : IsKineticC112On W (forwardCylinder Z₀ R hR))
    (hW0 : ∀ P ∈ forwardCylinder Z₀ R hR, 0 ≤ W P)
    (hWop : ∀ P ∈ forwardCylinder Z₀ R hR, forwardKineticOperator A W P = -g P)
    (hA : ∀ P ∈ forwardCylinder Z₀ R hR, (A P.time P.position P.velocity).PosSemidef)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2)
    (ε : ℝ) (hε : 0 < ε)
    (hmajor : ∀ P ∈ closure (innerCylinder Z₀ R hR δ hδ0 hδlt),
      abpPositiveCutoff ε (u P) * max (-forwardKineticOperator A u P) 0 ≤ g P)
    (M : ℝ) (hboundary : ∀ P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt,
      max (u P) 0 ≤ M) :
    ∀ P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt, u P ≤ M + W P + ε := by
  let w := fun P : KineticPoint d => u P + (-1) * W P + (-ε)
  have hw := comparison_regular_add
    (comparison_regular_add hu (comparison_regular_const_mul hW (-1)))
    (comparison_regular_const (-ε) (forwardCylinder Z₀ R hR))
  have hc := closure_innerCylinder_subset Z₀ R hR δ hδ0 hδlt
  obtain ⟨hr,heq⟩ := innerCylinder_eq_forwardCylinder Z₀ R hR δ hδ0 hδlt
  obtain ⟨hr',heqB⟩ := innerExitBoundary_eq_exitBoundary Z₀ R hR δ hδ0 hδlt
  let Q := forwardCylinder (innerCentre Z₀ δ) (innerRatio R hR δ hδ0 hδlt * R) hr
  have hcl : closure Q ⊆ forwardCylinder Z₀ R hR := by
    dsimp only [Q]
    rw [← heq]
    exact hc
  have hQi := subset_closure.trans hcl
  have hsub : ∀ P ∈ Q, 0 < w P → 0 ≤ forwardKineticOperator A w P := by
    intro P hP hpos
    have hPQ := hQi hP
    have hup : ε ≤ u P := by
      have hn := hW0 P hPQ
      dsimp only [w] at hpos
      linarith
    have hθ := (abpPositiveCutoff_spec hε).2.2.2 (u P) hup
    have hPc : P ∈ closure (innerCylinder Z₀ R hR δ hδ0 hδlt) := by
      rw [heq]
      exact subset_closure hP
    have hm := hmajor P hPc
    rw [hθ,one_mul] at hm
    have hd := le_max_left (-forwardKineticOperator A u P) 0
    rw [comparison_forwardOperator_add
      (comparison_regular_add hu (comparison_regular_const_mul hW (-1)))
      (comparison_regular_const (-ε) _) A hPQ,
      comparison_forwardOperator_add hu (comparison_regular_const_mul hW (-1)) A hPQ,
      comparison_forwardOperator_const_mul hW (-1) A hPQ,
      comparison_forwardOperator_const, hWop P hPQ]
    linarith only [hm,hd]
  have hcompare := kinetic_comparison (innerCentre Z₀ δ) _ hr A w
    (fun P hP => hA P (hQi hP)) (hw.continuousOn.mono hcl)
    (comparison_regular_mono hw hQi) hsub
  have hb : sSup ((fun P => max (w P) 0) '' exitBoundary (innerCentre Z₀ δ)
      (innerRatio R hR δ hδ0 hδlt * R) hr) ≤ M := by
    apply csSup_le ((comparison_exitBoundary_nonempty (innerCentre Z₀ δ) _ hr).image _)
    rintro _ ⟨P,hP,rfl⟩
    have hPb : P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt := by
      rwa [heqB]
    have hPQ := hcl hP.1
    have hle : w P ≤ u P := by
      have hn := hW0 P hPQ
      linarith only [hn,hε]
    exact (max_le_max_right 0 hle).trans (hboundary P hPb)
  intro P hP
  rw [heq] at hP
  have h := (hcompare P (subset_closure hP)).trans hb
  dsimp only [w] at h
  linarith only [h]
end

section
open HypoellipticAleksandrov.Parabolic MeasureTheory
open scoped MatrixOrder Matrix.Norms.Elementwise
variable {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
local notation "Q" => forwardCylinder Z₀ R hR
local notation "μQ" => volume.restrict Q

/-- The Green-measure argument needs only continuous, pointwise positive diffusion. -/
theorem kinetic_abp_abstract_of_continuous
    (A : FullKineticCoefficient d)
    (hAcont : ContinuousOn (fun P : KineticPoint d => A P.time P.position P.velocity) Q)
    (hApos : ∀ P ∈ Q, (A P.time P.position P.velocity).PosSemidef)
    (q : ℝ) (hq : 1 < q) (K : ℝ) (hK : 0 < K)
    (Γ : KineticPoint d → Measure (KineticPoint d))
    (hpotential : ∀ g : KineticPoint d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (fun z => g ((KineticPoint.equivProd d).symm z)) →
      HasCompactSupport g → tsupport g ⊆ Q → (∀ P, 0 ≤ g P) →
      IsKineticC112On (fun P => ∫ z, g z ∂Γ P) Q ∧
      (∀ P ∈ Q, 0 ≤ ∫ z, g z ∂Γ P) ∧
      (∀ P ∈ Q, forwardKineticOperator A (fun P => ∫ z, g z ∂Γ P) P = -g P))
    (hdensity : ∀ P ∈ Q, ∃ G : KineticPoint d → ℝ,
      Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      Γ P = (μQ).withDensity (fun z => ENNReal.ofReal (G z)) ∧
      (eLpNorm G (ENNReal.ofReal q) μQ).toReal ≤ K ∧ MemLp G (ENNReal.ofReal q) μQ)
    (u g₀ : KineticPoint d → ℝ)
    (hcont : ContinuousOn u (closure Q)) (hreg : IsKineticC112On u Q)
    (hg₀0 : ∀ P ∈ Q, 0 ≤ g₀ P)
    (hLp : MemLp g₀ (ENNReal.ofReal (q / (q - 1))) μQ)
    (hsub : ∀ᵐ P ∂μQ, -g₀ P ≤ forwardKineticOperator A u P) :
    ∀ P ∈ closure Q, u P ≤
      sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) +
      K * (eLpNorm ({P | 0 < u P}.indicator g₀)
        (ENNReal.ofReal (q / (q - 1))) μQ).toReal := by
  let : IsFiniteMeasureOnCompacts (volume : Measure (KineticPoint d)) :=
    Measure.IsFiniteMeasureOnCompacts.map
      (volume : Measure (ℝ × (Vec d × Vec d)))
      (KineticPoint.homeomorphProd d).symm
  let p := q / (q - 1)
  have hpq := Real.HolderConjugate.conjExponent hq
  have hp := hpq.symm.lt
  have hQ := isOpen_forwardCylinder Z₀ R hR
  let F := {P | 0 < u P}.indicator g₀
  have hFeq : (Q ∩ {P | 0 < u P}).indicator g₀ =ᵐ[μQ] F := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with P hP
    simp only [indicator,mem_inter_iff,mem_ofPred_eq,hP,true_and,F]
  have hFs : MeasurableSet (Q ∩ {P | 0 < u P}) :=
    (hreg.continuousOn.isOpen_inter_preimage hQ isOpen_Ioi).measurableSet
  have hFp : MemLp F (ENNReal.ofReal p) μQ := (hLp.indicator hFs).ae_eq hFeq
  let N := (eLpNorm F (ENNReal.ofReal p) μQ).toReal
  let M := sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR)
  have hinterior : ∀ P ∈ Q, u P ≤ M + K * N := by
    intro P hP
    apply le_of_forall_pos_le_add
    intro ζ hζ
    let ε := ζ / 4
    let η := ζ / (4 * (K + 1))
    have hε : 0 < ε := by positivity
    have hη : 0 < η := div_pos hζ (by positivity)
    have hbudget : K * η ≤ ζ / 4 := by
      dsimp only [η]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [hK.le,hζ.le]
    obtain ⟨τ,hτ,hboundary⟩ := comparison_exit_boundary_approx Z₀ R hR u hcont hε
    obtain ⟨a,ha,hexhaust⟩ := innerCylinder_exhaustion Z₀ R hR P hP
    let δ := min (R ^ 2 / 4) (min τ a / 2)
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδlt : δ < R ^ 2 / 2 := by
      have hd : δ ≤ R ^ 2 / 4 := min_le_left _ _
      nlinarith [sq_pos_of_pos hR]
    have hδτ : δ < τ := by
      have h1 : δ ≤ min τ a / 2 := min_le_right _ _
      have h2 := min_le_left τ a
      linarith only [h1,h2,hτ]
    have hδa : δ < a := by
      have h1 : δ ≤ min τ a / 2 := min_le_right _ _
      have h2 := min_le_right τ a
      linarith only [h1,h2,ha]
    obtain ⟨hdef,hdef0,_,hdom⟩ := abp_defect_cutoff hQ.measurableSet A u g₀
      hreg hAcont hg₀0 hsub ε hε
    have hcut := abpPositiveCutoff_spec hε
    obtain ⟨g,hgs,hgc,hgQ,hg0,hmajor,hgnorm⟩ := exists_smooth_majorant_kinetic hQ
      (isCompact_closure_innerCylinder Z₀ R hR δ hδ0 hδlt)
      (closure_innerCylinder_subset Z₀ R hR δ hδ0 hδlt)
      (h := fun P => abpPositiveCutoff ε (u P) * max (-forwardKineticOperator A u P) 0)
      (F := F) ((hcut.1.continuous.comp_continuousOn hreg.continuousOn).mul hdef)
      (fun P _ => mul_nonneg (hcut.2.1 _).1 (hdef0 P))
      (hdom.mono fun _ h => h.2) (ENNReal.one_le_ofReal.mpr hp.le)
      ENNReal.ofReal_ne_top hη
    have hgc' : Continuous g := by
      have he : (fun P : KineticPoint d =>
          g ((KineticPoint.equivProd d).symm ((KineticPoint.homeomorphProd d) P))) = g := by
        funext P
        exact congrArg g ((KineticPoint.equivProd d).symm_apply_apply P)
      rw [← he]
      exact hgs.continuous.comp (KineticPoint.homeomorphProd d).continuous
    have hgp : MemLp g (ENNReal.ofReal p) μQ :=
      (hgc'.memLp_of_hasCompactSupport hgc).mono_measure Measure.restrict_le_self
    have hgN : (eLpNorm g (ENNReal.ofReal p) μQ).toReal ≤ N + η := by
      have hn := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hFp.eLpNorm_ne_top,ENNReal.ofReal_ne_top⟩) hgnorm
      rw [ENNReal.toReal_add hFp.eLpNorm_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hη.le] at hn
      exact hn
    obtain ⟨hW,hW0,hWop⟩ := hpotential g hgs hgc hgQ hg0
    have hcompare := abp_potential_comparison Z₀ R hR A u
      (fun P => ∫ z, g z ∂Γ P) g hreg hW hW0 hWop hApos δ hδ0 hδlt ε hε
      hmajor (M + ε) (hboundary δ hδ0 hδlt hδτ) P (hexhaust δ hδ0 hδlt hδa)
    obtain ⟨G,hG,hG0,hΓ,hGnorm,hGq⟩ := hdensity P hP
    have hWbound := abp_potential_holder μQ (Γ P) G g hpq hG hG0
      (Filter.Eventually.of_forall hg0) hΓ hGq hgp hGnorm
    have hb :=
      hWbound.trans (mul_le_mul_of_nonneg_left hgN hK.le)
    dsimp only [ε] at hcompare
    nlinarith only [hcompare,hb,hbudget,hζ]
  exact le_on_closure hinterior hcont continuousOn_const
end

section
open MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Elementwise Topology
/-- The coefficient defect is the absolute literal Hessian contraction. -/
def borelCoefficientError (C A : CoefficientField d)
    (H : KineticPoint d → Mat d) (P : KineticPoint d) : ℝ :=
  |matrixContraction (C P.time P.velocity - A P.time P.velocity) (H P)|

/-- On each fixed compact set the classical coefficient error vanishes in Lp. -/
theorem borel_inner_error {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : CoefficientField d) (hBorel : IsBorelCoefficient A)
    (hlo : HasLowerEllipticityAE lam A) (hhi : HasUpperEllipticityAE Lam A)
    (C : ℕ → CoefficientField d)
    (hC : ∀ j, IsSmoothCoefficient (C j) ∧ IsSymmetricCoefficient (C j) ∧
      HasLowerEllipticity lam (C j) ∧ HasUpperEllipticity Lam (C j))
    (hc : ∀ᵐ z ∂(volume : Measure (ℝ × Vec d)),
      Tendsto (fun j => coefficientAt (C j) z) atTop (𝓝 (coefficientAt A z)))
    (K : Set (KineticPoint d)) (hK : IsCompact K)
    (H : KineticPoint d → Mat d) (hH : ContinuousOn H K) {p : ℝ} (hp : 0 < p) :
    (∀ j, ∀ᵐ P ∂(volume.restrict K), borelCoefficientError (C j) A H P ≤
      2 * Real.sqrt d * Lam * borelFrobeniusNorm (H P)) ∧
    (∀ j, MemLp (borelCoefficientError (C j) A H) (ENNReal.ofReal p)
      (volume.restrict K)) ∧
    Tendsto (fun j => (eLpNorm (borelCoefficientError (C j) A H)
      (ENNReal.ofReal p) (volume.restrict K)).toReal) atTop (𝓝 0) := by
  let : IsFiniteMeasureOnCompacts (volume : Measure (KineticPoint d)) :=
    Measure.IsFiniteMeasureOnCompacts.map
      (volume : Measure (ℝ × (Vec d × Vec d)))
      (KineticPoint.homeomorphProd d).symm
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) :=
    inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  change Measurable (coefficientAt A) at hBorel
  have hproj : Measurable (fun P : KineticPoint d => (P.time,P.velocity)) :=
    ((continuous_time (d := d)).prodMk (continuous_velocity (d := d))).measurable
  have hAm : AEStronglyMeasurable
      (fun P : KineticPoint d => A P.time P.velocity) (volume.restrict K) :=
    (hBorel.comp hproj).aestronglyMeasurable.restrict
  have hHm : AEStronglyMeasurable H (volume.restrict K) := hH.aestronglyMeasurable hK.measurableSet
  have hcontr : Continuous (fun z : Mat d × Mat d =>
      matrixContraction z.1 z.2) :=
    continuousOn_univ.mp (continuousOn_matrixContraction
      continuous_fst.continuousOn continuous_snd.continuousOn)
  have hm j : AEStronglyMeasurable (borelCoefficientError (C j) A H)
      (volume.restrict K) := by
    have hCs : Continuous (coefficientAt (C j)) := by
      exact (hC j).1.continuous
    have hCm : AEStronglyMeasurable
        (fun P : KineticPoint d => C j P.time P.velocity) (volume.restrict K) :=
      (hCs.measurable.comp hproj).aestronglyMeasurable.restrict
    have he i k : Continuous (fun M : Mat d => M i k) :=
      (continuous_apply k).comp (continuous_apply i)
    have hsum : AEStronglyMeasurable (fun P =>
        matrixContraction (C j P.time P.velocity - A P.time P.velocity) (H P))
        (volume.restrict K) := by
      unfold matrixContraction
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
          (((he i k).comp_aestronglyMeasurable hCm).sub
            ((he i k).comp_aestronglyMeasurable hAm)).mul
            ((he i k).comp_aestronglyMeasurable hHm)
    exact (continuous_abs : Continuous (abs : ℝ → ℝ)).comp_aestronglyMeasurable hsum
  have hbounds j : ∀ᵐ P ∂(volume.restrict K), borelCoefficientError (C j) A H P ≤
      2 * Real.sqrt d * Lam * borelFrobeniusNorm (H P) := by
    filter_upwards [ae_restrict_of_ae (borel_timeVelocity_ae_lift hlo),
      ae_restrict_of_ae (borel_timeVelocity_ae_lift hhi)] with P hl hh
    exact borel_coefficient_error_bound hlam hLam hl hh
      ((hC j).2.2.1 P.time P.velocity) ((hC j).2.2.2 P.time P.velocity) (H P)
  have hFN : ContinuousOn (fun P => borelFrobeniusNorm (H P)) K := by
    have ht := Real.continuous_sqrt.comp_continuousOn (continuousOn_matrixContraction hH hH)
    convert ht using 1
    funext P
    simp only [borelFrobeniusNorm_eq,matrixContraction,pow_two,Function.comp_def]
  obtain ⟨B,hB⟩ := hK.bddAbove_image hFN
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hHM P (hP : P ∈ K) : borelFrobeniusNorm (H P) ≤ M :=
    (hB (mem_image_of_mem _ hP)).trans (le_max_left _ _)
  have hLam0 := hlam.le.trans hLam
  have hbound j : ∀ᵐ P ∂(volume.restrict K), borelCoefficientError (C j) A H P ≤
      2 * Real.sqrt d * Lam * M := by
    filter_upwards [hbounds j,ae_restrict_mem hK.measurableSet] with P hb hP
    exact hb.trans (mul_le_mul_of_nonneg_left (hHM P hP) (by positivity))
  have heconv : ∀ᵐ P ∂(volume.restrict K),
      Tendsto (fun j => borelCoefficientError (C j) A H P) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (borel_timeVelocity_ae_lift hc)] with P hP
    have ht := hcontr.continuousAt.tendsto.comp
      ((hP.sub_const (A P.time P.velocity)).prodMk_nhds
        (tendsto_const_nhds (x := H P)))
    have ht' := ht.abs
    simpa only [coefficientAt,sub_self,matrixContraction,Matrix.zero_apply,
      zero_mul,Finset.sum_const_zero,abs_zero,Function.comp_def,borelCoefficientError] using ht'
  refine ⟨hbounds,?_,borel_bounded_error_norm_tendsto (volume.restrict K) hp (by positivity)
    (fun j => borelCoefficientError (C j) A H) hm ?_ hbound heconv⟩
  · intro j
    apply (memLp_const (2 * Real.sqrt d * Lam * M)).of_le (hm j)
    filter_upwards [hbound j] with P hP
    simpa only [borelCoefficientError,Real.norm_eq_abs,abs_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt d * Lam * M)] using hP
  · exact fun j => Filter.Eventually.of_forall fun P => abs_nonneg _
end

section
open HypoellipticAleksandrov.Parabolic
section
variable {d : ℕ} (u : KineticPoint d → ℝ) (P : KineticPoint d)

/-- Time differentiation under reflection reverses sign, including total derivative values. -/
theorem kineticTimeDerivative_reflection :
    kineticTimeDerivative (u ∘ kineticReflection) P =
      -kineticTimeDerivative u (kineticReflection P) := by
  exact deriv_comp_neg (fun r : ℝ => u ⟨r, -P.position, P.velocity⟩) P.time

/-- Position differentiation under reflection reverses sign. -/
theorem kineticPositionGradient_reflection :
    kineticPositionGradient (u ∘ kineticReflection) P =
      -kineticPositionGradient u (kineticReflection P) := by
  ext i
  let f : Vec d → ℝ := fun x => u ⟨-P.time,x,P.velocity⟩
  let e := ContinuousLinearEquiv.neg ℝ (M := Vec d)
  change (fderiv ℝ (f ∘ e) P.position) (basisVec i) =
    -(fderiv ℝ f (-P.position)) (basisVec i)
  rw [e.comp_right_fderiv]
  simp [e]

/-- The unchanged velocity coordinate leaves the velocity Hessian unchanged. -/
theorem kineticVelocityHessian_reflection :
    kineticVelocityHessian (u ∘ kineticReflection) P =
      kineticVelocityHessian u (kineticReflection P) := rfl

end

/-- Reflection reverses the operator, including the total derivative evaluator convention. -/
theorem reflectedKineticOperator_reflection
    (A : CoefficientField d) (u : KineticPoint d → ℝ) (P : KineticPoint d) :
    forwardKineticOperator (ofTimeVelocityCoefficient (kineticReflectedCoefficient A))
        (u ∘ kineticReflection) P =
      -backwardOperatorOfTimeVelocityCoefficient A u (kineticReflection P) := by
  rw [forwardKineticOperator_apply, backwardOperatorOfTimeVelocityCoefficient_apply,
    kineticTimeDerivative_reflection, kineticPositionGradient_reflection,
    kineticVelocityHessian_reflection]
  simp only [ofTimeVelocityCoefficient, kineticReflectedCoefficient, kineticReflection]
  have hdot : vecDot P.velocity (-kineticPositionGradient u (kineticReflection P)) =
      -vecDot P.velocity (kineticPositionGradient u (kineticReflection P)) := by
    simp [vecDot, Finset.sum_neg_distrib]
  simp only [kineticReflection] at hdot
  rw [hdot]
  ring

/-- Anisotropic regularity is preserved by source reflection on any domain. -/
theorem isKineticC112On_kineticReflection
    (u : KineticPoint d → ℝ) (D : Set (KineticPoint d))
    (hu : IsKineticC112On u D) :
    IsKineticC112On (u ∘ kineticReflection) (kineticReflection ⁻¹' D) := by
  rcases hu with ⟨hc,ht,hx,hv,hct,hcx,hcv,hch⟩
  have hR : ContinuousOn (kineticReflection (d := d)) (kineticReflection ⁻¹' D) :=
    (continuous_kineticReflection d).continuousOn
  have hm : MapsTo (kineticReflection (d := d)) (kineticReflection ⁻¹' D) D :=
    fun _ h => h
  refine ⟨hc.comp hR hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    exact (ht (kineticReflection P) hP).comp P.time differentiableAt_id.neg
  · intro P hP
    change ContDiffAt ℝ 1 (fun x : Vec d => u ⟨-P.time, -x, P.velocity⟩) P.position
    have hf : ContDiffAt ℝ 1 (fun x : Vec d => u ⟨-P.time, x, P.velocity⟩)
        (-P.position) := hx (kineticReflection P) hP
    exact hf.comp P.position
      (contDiffAt_id.neg : ContDiffAt ℝ 1 (fun x : Vec d => -x) P.position)
  · intro P hP
    exact hv (kineticReflection P) hP
  · rw [show kineticTimeDerivative (u ∘ kineticReflection) =
        fun P => -kineticTimeDerivative u (kineticReflection P) from
          funext (kineticTimeDerivative_reflection u)]
    exact (hct.comp hR hm).neg
  · rw [show kineticPositionGradient (u ∘ kineticReflection) =
        fun P => -kineticPositionGradient u (kineticReflection P) from
          funext (kineticPositionGradient_reflection u)]
    exact (hcx.comp hR hm).neg
  · exact hcv.comp hR hm
  · exact hch.comp hR hm
end

end HypoellipticAleksandrov.KineticAleksandrov
