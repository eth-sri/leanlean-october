module

public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.ParabolicDuhamelTerminal
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExternalRegularity
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.OccupationScalingTime
public import HypoellipticAleksandrov.Measure.TimeVelocity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open PDE
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set

section
open Filter HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
variable (K : MovingFiberKernel Ω γ)

/-- The source slice integrand vanishes after the terminal time. -/
theorem integrand_eq_zero_of_ge {hΩ : MeasurableSet Ω} (g : TimeVelocity d → ℝ)
    (hg : ∀ r, Measurable (fun v : Vec d => g (r, v))) (T : ℝ)
    (hgU : tsupport g ⊆ duhamelFiber Ω γ T) (p : TimeVelocity d) {r : ℝ} (hr : T ≤ r) :
    parabolicDuhamelIntegrand K hΩ g p r = 0 := by
  refine parabolicDuhamelIntegrand_eq_zero_of_slice K hΩ g hg p r (fun v => ?_)
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact absurd (hgU h).1 (not_lt.2 hr)

/-- The potential is the integral of the integrand over all later source times. -/
theorem potential_eq_integral_Ioi {hΩ : MeasurableSet Ω} (g : TimeVelocity d → ℝ)
    (hg : ∀ r, Measurable (fun v : Vec d => g (r, v))) (T : ℝ)
    (hgU : tsupport g ⊆ duhamelFiber Ω γ T) (p : TimeVelocity d) :
    parabolicDuhamelPotential K hΩ T g p =
      ∫ r in Ioi p.1, parabolicDuhamelIntegrand K hΩ g p r := by
  unfold parabolicDuhamelPotential
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self (fun r hr => ?_)
  have hrT := not_lt.1 fun h => hr.2 ⟨hr.1, h.le⟩
  exact integrand_eq_zero_of_ge K g hg T hgU p hrT

/-- **The weak equation of the Duhamel potential.**  For every smooth compactly supported test
`ψ` with support in the preimage of `U₀`, `∫ W Lop^* ψ = -∫ g ψ`. -/
theorem duhamel_weak_identity {B : CoefficientField d}
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hγ : Continuous γ)
    (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩa) (zIndependentCoefficient B) K)
    (hB : IsSmoothFullKineticCoefficient (zIndependentCoefficient B))
    {b : Vec d → Vec d} (hb : IsSmoothDrift b)
    (g : TimeVelocity d → ℝ) (hgn : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (T : ℝ) (hgU : tsupport g ⊆ duhamelFiber Ω γ T)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ evolutionToTimeVelocity d ⁻¹' duhamelFiber Ω γ T) :
    (∫ x, parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) T g
        (evolutionToTimeVelocity d x) *
        transportedAdjoint (zIndependentCoefficient B) b ψ x) =
      -∫ x, g (evolutionToTimeVelocity d x) * ψ x := by
  have hΩ := measurableSet_of_isAdmissibleEvolutionDomain hΩa
  obtain ⟨a, b₀, hab⟩ := exists_time_range g hgc
  obtain ⟨C, hC⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  have hgb : ∀ p, g p ≤ C := fun p => (le_abs_self _).trans (by simpa using hC p)
  have hC0 := (hgn (0, 0)).trans (hgb _)
  have hgm := hgs.continuous.measurable
  have hg : ∀ r, Measurable (fun v : Vec d => g (r, v)) := fun r =>
    hgm.comp (measurable_const.prodMk measurable_id)
  have hmeas := measurable_parabolicDuhamelIntegrand K hΩ hγ g hgm
  have hub : ∀ p r, |parabolicDuhamelIntegrand K hΩ g p r| ≤ C := fun p r => by
    rw [abs_of_nonneg (parabolicDuhamelIntegrand_nonneg K hΩ g hg hgn p r)]
    exact parabolicDuhamelIntegrand_le K hΩ g hg hgn C hgb p r
  let Λ : ℝ × (Vec d × Vec d) → ℝ := fun q =>
    transportedAdjoint (zIndependentCoefficient B) b ψ (packQ d q)
  let Ψ : ℝ × (Vec d × Vec d) → ℝ := fun q => ψ (packQ d q)
  have hΛc : Continuous Λ :=
    (contDiff_transportedAdjoint hB hb hψ).continuous.comp continuous_packQ
  have hΛs : HasCompactSupport Λ :=
    hasCompactSupport_comp_packQ (hasCompactSupport_transportedAdjoint hc)
  have hΨc : Continuous Ψ := hψ.continuous.comp continuous_packQ
  have hΨs : HasCompactSupport Ψ := hasCompactSupport_comp_packQ hc
  have per : ∀ r : ℝ, (∫ q : ℝ × (Vec d × Vec d),
      {q : ℝ × (Vec d × Vec d) | q.1 < r}.indicator
        (fun q => parabolicDuhamelIntegrand K hΩ g (q.1, q.2.1) r * Λ q) q) +
      ∫ w : Vec d × Vec d, g (r, w.1) * Ψ (r, w) = 0 := by
    intro r
    obtain ⟨V, -, -, hVsm, hVeq, -, hVint⟩ := slice_regularity K hΩa hP g hgs hgc T hgU r
    have hD :=
      isOpen_duhamelFiber (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ r
    exact slice_weak_identity (u := fun p => parabolicDuhamelIntegrand K hΩ g p r) hB hb hD
      hVsm hVeq (fun p hp => hVint p ⟨hp.1.le, subset_closure hp.2⟩)
      (hmeas.comp (measurable_id.prodMk measurable_const)) C hC0 (fun p => hub p r) hψ hc r
      (fun x hx hxr => ⟨hxr, (hψs hx).2⟩)
      (fun w => g (r, w.1) * ψ (packQ d (r, w)))
      (slice_terminal_limit K hΩa hγ hP g hgs hgc T hgU C hub hψ.continuous hψs r)
  -- Fubini in the source time `r` and the packed coordinates `q`.
  let F1 : ℝ × (ℝ × (Vec d × Vec d)) → ℝ := fun z =>
    {z : ℝ × (ℝ × (Vec d × Vec d)) | z.2.1 < z.1}.indicator
      (fun z => parabolicDuhamelIntegrand K hΩ g (z.2.1, z.2.2.1) z.1 * Λ z.2) z
  have hS : MeasurableSet {z : ℝ × (ℝ × (Vec d × Vec d)) | z.2.1 < z.1} :=
    measurableSet_lt (measurable_snd.fst) measurable_fst
  have hGm : Measurable (fun z : ℝ × (ℝ × (Vec d × Vec d)) =>
      parabolicDuhamelIntegrand K hΩ g (z.2.1, z.2.2.1) z.1 * Λ z.2) :=
    (hmeas.comp (((measurable_snd.fst).prodMk (measurable_snd.snd.fst)).prodMk
      measurable_fst)).mul (hΛc.measurable.comp measurable_snd)
  have hF1m : Measurable F1 := hGm.indicator hS
  have hbnd : Integrable (fun z : ℝ × (ℝ × (Vec d × Vec d)) =>
      (Icc a b₀).indicator (fun _ => C) z.1 * ‖Λ z.2‖)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × (Vec d × Vec d)))) :=
    Integrable.mul_prod ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by simp))) (hΛc.integrable_of_hasCompactSupport hΛs).norm
  have hF1int : Integrable F1
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × (Vec d × Vec d)))) := by
    refine hbnd.mono' hF1m.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ (Icc a b₀).indicator (fun _ => C) z.1 * ‖Λ z.2‖ :=
      mul_nonneg (indicator_nonneg (fun _ _ => hC0) _) (norm_nonneg _)
    by_cases hz : z.2.1 < z.1
    · have hF : F1 z = parabolicDuhamelIntegrand K hΩ g (z.2.1, z.2.2.1) z.1 * Λ z.2 :=
        indicator_of_mem (show z ∈ {z : ℝ × (ℝ × (Vec d × Vec d)) | z.2.1 < z.1} from hz) _
      rw [hF, norm_mul, Real.norm_eq_abs]
      by_cases hr : z.1 ∈ Icc a b₀
      · rw [indicator_of_mem hr]
        exact mul_le_mul_of_nonneg_right (hub _ _) (norm_nonneg _)
      · rw [parabolicDuhamelIntegrand_eq_zero_of_slice K hΩ g hg _ _ (hab _ hr)]
        simpa using hnn
    · have hF : F1 z = 0 :=
        indicator_of_notMem
          (show z ∉ {z : ℝ × (ℝ × (Vec d × Vec d)) | z.2.1 < z.1} from hz) _
      rw [hF, norm_zero]
      exact hnn
  let F2 : ℝ × (Vec d × Vec d) → ℝ := fun q => g (q.1, q.2.1) * Ψ q
  have hF2c : Continuous F2 :=
    (hgs.continuous.comp (continuous_fst.prodMk (continuous_snd.fst))).mul hΨc
  have hF2int : Integrable F2
      ((volume : Measure ℝ).prod (volume : Measure (Vec d × Vec d))) :=
    hF2c.integrable_of_hasCompactSupport hΨs.mul_left
  have hAint : Integrable (fun r => ∫ q, F1 (r, q)) :=
    hF1int.integral_prod_left
  have hMint : Integrable (fun r => ∫ w, F2 (r, w)) :=
    hF2int.integral_prod_left
  have hsum : (∫ r, ∫ q, F1 (r, q)) + ∫ r, ∫ w, F2 (r, w) = 0 := by
    rw [← integral_add hAint hMint]
    have : (fun r => (∫ q, F1 (r, q)) + ∫ w, F2 (r, w)) = fun _ => (0 : ℝ) := funext per
    rw [this, integral_zero]
  have hA : (∫ r, ∫ q, F1 (r, q)) =
      ∫ q : ℝ × (Vec d × Vec d), Λ q *
        parabolicDuhamelPotential K hΩ T g (q.1, q.2.1) := by
    rw [← integral_prod F1 hF1int, integral_prod_symm F1 hF1int]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have hfun : (fun r => F1 (r, q)) = (Ioi q.1).indicator
        (fun r => Λ q * parabolicDuhamelIntegrand K hΩ g (q.1, q.2.1) r) := by
      funext r
      by_cases hr : q.1 < r
      · rw [indicator_of_mem (show r ∈ Ioi q.1 from hr)]
        exact (indicator_of_mem (show (r, q) ∈ {z : ℝ × (ℝ × (Vec d × Vec d)) |
          z.2.1 < z.1} from hr) _).trans (mul_comm _ _)
      · rw [indicator_of_notMem (show r ∉ Ioi q.1 from hr)]
        exact indicator_of_notMem (show (r, q) ∉ {z : ℝ × (ℝ × (Vec d × Vec d)) |
          z.2.1 < z.1} from hr) _
    have hq : ∫ r, F1 (r, q) = Λ q * ∫ r in Ioi q.1,
        parabolicDuhamelIntegrand K hΩ g (q.1, q.2.1) r := by
      change ∫ r, (fun r => F1 (r, q)) r = _
      rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul]
    show (∫ r, F1 (r, q)) = Λ q * parabolicDuhamelPotential K hΩ T g (q.1, q.2.1)
    rw [hq, potential_eq_integral_Ioi K g hg T hgU (q.1, q.2.1)]
  have hM : (∫ r, ∫ w, F2 (r, w)) = ∫ q : ℝ × (Vec d × Vec d), F2 q :=
    (integral_prod F2 hF2int).symm
  rw [hA, hM] at hsum
  have e1 : (∫ x, parabolicDuhamelPotential K hΩ T g (evolutionToTimeVelocity d x) *
      transportedAdjoint (zIndependentCoefficient B) b ψ x) =
      ∫ q : ℝ × (Vec d × Vec d), Λ q *
        parabolicDuhamelPotential K hΩ T g (q.1, q.2.1) := by
    rw [integral_evolution_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [evolutionToTimeVelocity_packQ, Λ]
    ring
  have e2 : (∫ x, g (evolutionToTimeVelocity d x) * ψ x) = ∫ q, F2 q := by
    rw [integral_evolution_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [evolutionToTimeVelocity_packQ, F2, Ψ]
  rw [e1, e2]
  linarith
end

section
open Filter HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology MatrixOrder
variable {n : ℕ}

/-- Hörmander regularity for a distributional solution of `Lop u = g` with smooth `g`
(packed coordinates), with Hörmander's theorem as the explicit hypothesis `hH`. -/
theorem exists_smooth_representative_transported_source
    (hH : HormanderHypoellipticityStatement) {lam Lam m : ℝ}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hlam : 0 < lam)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
    (hm : 0 < m) (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    {U : Set (EvolutionVec n)} (hU : IsOpen U) {u g : EvolutionVec n → ℝ}
    (hu : IsWeakTransportedSolution B b U u g) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∃ f : EvolutionVec n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      u =ᵐ[volume.restrict U] f := by
  obtain ⟨hX, hspan⟩ :=
    hormander_hypotheses_transportedFields hlam hB_smooth hB_ell hb_smooth hm hb_coercive U
  have hEq := hasWeakHormanderEquation_transportedFields hlam hB_smooth hB_ell hb_smooth hu hg
  exact hH hU _ _ _ _ hX hspan contDiffOn_const hEq

section Potential

variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
variable (K : MovingFiberKernel Ω γ)

/-- The parabolic operator of a smooth function with continuous coefficient is continuous. -/
theorem continuousOn_scalarParabolicOperator_of_contDiffOn {B' : CoefficientField d}
    (hBc : ∀ i j, Continuous (fun p : TimeVelocity d => B' p.1 p.2 i j))
    {D : Set (TimeVelocity d)} (hD : IsOpen D) {w : TimeVelocity d → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w D) :
    ContinuousOn (scalarParabolicOperator B' (fun _ _ => 0) w) D := by
  have hu : IsScalarC12On w D :=
    isScalarC12On_of_isOpen_contDiffOn_two hD (hw.of_le (by norm_num))
  have hfun : scalarParabolicOperator B' (fun _ _ => 0) w = fun p =>
      scalarTimeDerivative w p + ∑ i, ∑ j, B' p.1 p.2 i j * scalarSpatialHessian w p i j := by
    funext p
    simp [scalarParabolicOperator_apply, matrixContraction, vecDot]
  rw [hfun]
  refine hu.continuousOn_scalarTimeDerivative.add (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (hBc i j).continuousOn.mul ?_)
  exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
      hu.continuousOn_scalarSpatialHessian

/-- The lift `(σ, v) ↦ (σ, v, 0)` is smooth. -/
theorem contDiff_zeroLift : ContDiff ℝ (⊤ : ℕ∞) (fun p : TimeVelocity d =>
    packPoint p.1 p.2 (0 : Vec d) : TimeVelocity d → EvolutionVec d) := by
  have : (fun p : TimeVelocity d => packPoint p.1 p.2 (0 : Vec d)) =
      (evolutionProdCLE d).symm ∘ (fun p : TimeVelocity d => (p.1, (p.2, (0 : Vec d)))) := by
    funext p; rfl
  rw [this]
  exact (evolutionProdCLE d).symm.contDiff.comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))

/-- **Smoothness and the source equation.**  Under Hörmander's theorem (`hH`), the Duhamel
potential is smooth in `U₀` and satisfies `∂_σ W + B : D_v² W = -g` there. -/
theorem duhamel_smooth_equation (hH : HormanderHypoellipticityStatement)
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hγ : Continuous γ) {lam Lam : ℝ}
    {B : CoefficientField d} (hB : SectionTwo.IsSectionTwoCoefficient lam Lam B)
    (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩa) (zIndependentCoefficient B) K)
    (g : TimeVelocity d → ℝ) (hgn : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (T : ℝ) (hgU : tsupport g ⊆ duhamelFiber Ω γ T) :
    ContDiffOn ℝ (⊤ : ℕ∞)
        (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) T g)
        (duhamelFiber Ω γ T) ∧
      ∀ p ∈ duhamelFiber Ω γ T,
        scalarParabolicOperator B (fun _ _ => 0)
          (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) T g)
          p = -g p := by
  have hΩ := measurableSet_of_isAdmissibleEvolutionDomain hΩa
  set W := parabolicDuhamelPotential K hΩ T g with hW
  obtain ⟨hsm, hsymm, hell⟩ := SectionTwo.sectionTwoCoefficient_fullBounds lam Lam B hB
  have hlam := hB.1
  have hb := SectionTwo.identityDrift_smooth d
  have hcoerc := (SectionTwo.identityDrift_bounds d).2
  set Qp := evolutionToTimeVelocity d with hQp
  have hU₀ : IsOpen (duhamelFiber Ω γ T) :=
    isOpen_duhamelFiber (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T
  have hU := hU₀.preimage Qp.continuous
  have hWc :=
    (continuousOn_duhamelPotential K hΩa hγ hP g hgn hgs hgc T hgU).mono
      (duhamelFiber_subset_closedFiber T)
  have hWQ :=
    hWc.comp Qp.continuous.continuousOn (fun x hx => hx)
  -- the weak equation on the packed set
  have hweak : IsWeakTransportedSolution (zIndependentCoefficient B) (SectionTwo.identityDrift d)
      (Qp ⁻¹' duhamelFiber Ω γ T) (fun x => W (Qp x)) (fun x => -g (Qp x)) := by
    refine ⟨hWQ.locallyIntegrableOn hU.measurableSet, fun ψ hψ hc hs => ?_⟩
    have hfull := duhamel_weak_identity K hΩa hγ hP hsm hb g hgn hgs hgc T hgU hψ hc hs
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [neg_mul, integral_neg]
      exact hfull
    · intro x hx
      have : x ∉ tsupport ψ := fun h => hx (hs h)
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · intro x hx
      have : x ∉ tsupport ψ := fun h => hx (hs h)
      rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ this, mul_zero]
  have hg' : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => -g (Qp x)) (Qp ⁻¹' duhamelFiber Ω γ T) :=
    ((hgs.comp Qp.contDiff).neg).contDiffOn
  obtain ⟨f, hf, hae⟩ := exists_smooth_representative_transported_source hH hlam hsm hell hb
    one_pos hcoerc hU hweak hg'
  have heq :=
    Measure.eqOn_open_of_ae_eq hae hU hWQ hf.continuousOn
  -- smoothness of `W`
  have hι : ∀ p : TimeVelocity d, Qp (packPoint p.1 p.2 (0 : Vec d)) = p := fun p => by
    simp [hQp]
  have hmaps : MapsTo (fun p : TimeVelocity d => packPoint p.1 p.2 (0 : Vec d))
      (duhamelFiber Ω γ T) (Qp ⁻¹' duhamelFiber Ω γ T) := fun p hp => by
    simpa only [mem_preimage, hι] using hp
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) W (duhamelFiber Ω γ T) := by
    have h1 :=
      hf.comp contDiff_zeroLift.contDiffOn hmaps
    refine h1.congr fun p hp => ?_
    have := heq (hmaps hp)
    simpa only [hι, Function.comp_apply] using this
  refine ⟨hsmooth, ?_⟩
  -- the classical equation
  have hBc : ∀ i j, Continuous (fun p : TimeVelocity d => B p.1 p.2 i j) := fun i j =>
    (hsm i j).continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk
      (continuous_const : Continuous fun _ : TimeVelocity d => (0 : Vec d))))
  have hopc := continuousOn_scalarParabolicOperator_of_contDiffOn hBc hU₀ hsmooth
  have hopQ : ContinuousOn (fun x => scalarParabolicOperator B (fun _ _ => 0) W (Qp x))
      (Qp ⁻¹' duhamelFiber Ω γ T) := hopc.comp Qp.continuous.continuousOn (fun x hx => hx)
  have hgQ : Continuous (fun x => g (Qp x)) := hgs.continuous.comp Qp.continuous
  have hzero : ∀ x ∈ Qp ⁻¹' duhamelFiber Ω γ T,
      scalarParabolicOperator B (fun _ _ => 0) W (Qp x) + g (Qp x) = 0 := by
    have hcont : ContinuousOn (fun x => scalarParabolicOperator B (fun _ _ => 0) W (Qp x) +
        g (Qp x)) (Qp ⁻¹' duhamelFiber Ω γ T) := hopQ.add hgQ.continuousOn
    have hae0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn hU.measurableSet) (fun ψ hψ hc hs => by
        have h1 := integral_transportedAdjoint_zIndep hsm hb hU₀ hsmooth hψ hc hs
        have h2 := hweak.2 ψ hψ hc hs
        have iA := integrable_evolution_mul_test hopQ hψ.continuous hc hs
        have iG := integrable_evolution_mul_test hgQ.continuousOn hψ.continuous hc hs
        have hAeq : (∫ x in Qp ⁻¹' duhamelFiber Ω γ T,
            scalarParabolicOperator B (fun _ _ => 0) W (Qp x) * ψ x) =
            ∫ x, scalarParabolicOperator B (fun _ _ => 0) W (Qp x) * ψ x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
        have hGeq : (∫ x in Qp ⁻¹' duhamelFiber Ω γ T, -g (Qp x) * ψ x) =
            -∫ x, g (Qp x) * ψ x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero])]
          simp only [neg_mul, integral_neg]
        rw [hAeq] at h1
        have h3 : (∫ x, scalarParabolicOperator B (fun _ _ => 0) W (Qp x) * ψ x) +
            ∫ x, g (Qp x) * ψ x = 0 := by
          have := h1.symm.trans h2
          rw [hGeq] at this
          linarith
        have : (fun x => ψ x • (scalarParabolicOperator B (fun _ _ => 0) W (Qp x) + g (Qp x))) =
            fun x => scalarParabolicOperator B (fun _ _ => 0) W (Qp x) * ψ x + g (Qp x) * ψ x := by
          funext x; simp only [smul_eq_mul]; ring
        rw [this, integral_add iA iG, h3])
    have hae1 : (fun x => scalarParabolicOperator B (fun _ _ => 0) W (Qp x) + g (Qp x))
        =ᵐ[volume.restrict (Qp ⁻¹' duhamelFiber Ω γ T)] fun _ => (0 : ℝ) :=
      (ae_restrict_iff' hU.measurableSet).2 hae0
    exact Measure.eqOn_open_of_ae_eq hae1 hU hcont continuousOn_const
  intro p hp
  have := hzero (packPoint p.1 p.2 (0 : Vec d)) (hmaps hp)
  rw [hι] at this
  linarith

end Potential
end

section
open Filter HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- **Parabolic Duhamel lemma** (Lemma 2.3), without the transport data. -/
theorem parabolic_duhamel (hH : HormanderHypoellipticityStatement)
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ) {lam Lam : ℝ}
    {B : CoefficientField d} (hB : SectionTwo.IsSectionTwoCoefficient lam Lam B)
    (K : MovingFiberKernel Ω γ)
    (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) (zIndependentCoefficient B) K)
    (T : ℝ) (g : TimeVelocity d → ℝ) (hg0 : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ {p : TimeVelocity d | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1}) :
    ContDiffOn ℝ (⊤ : ℕ∞)
        (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g)
        {p : TimeVelocity d | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1} ∧
      (∀ p ∈ {p : TimeVelocity d | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1},
        0 ≤ parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p ∧
        parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p ≤
          (T - p.1) * ⨆ q, g q) ∧
      (∀ p ∈ {p : TimeVelocity d | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1},
        scalarParabolicOperator B (fun _ _ => 0)
          (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g)
          p = -g p) ∧
      ContinuousOn
        (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g)
        {p : TimeVelocity d | p.1 ≤ T ∧ p.2 ∈ closure (movingDomain Ω γ p.1)} ∧
      (∀ p : TimeVelocity d, p.1 = T →
        parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p = 0) ∧
      (∀ p : TimeVelocity d, p.2 ∈ frontier (movingDomain Ω γ p.1) →
        parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p =
          0) := by
  have hΩm := measurableSet_of_isAdmissibleEvolutionDomain hΩ
  have hγc : Continuous γ := hγ.1
  obtain ⟨hsmooth, heq⟩ := duhamel_smooth_equation K hH hΩ hγc hB hP g hg0 hgs hgc T hgU
  have hg : ∀ r, Measurable (fun v : Vec d => g (r, v)) := fun r =>
    hgs.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨C, hC⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  have hbdd : BddAbove (range g) := ⟨C, by
    rintro _ ⟨p, rfl⟩
    exact (le_abs_self _).trans (by simpa using hC p)⟩
  have hgb : ∀ p, g p ≤ ⨆ q, g q := fun p => le_ciSup hbdd p
  refine ⟨hsmooth, fun p hp => ⟨parabolicDuhamelPotential_nonneg K hΩm T g hg hg0 p,
    parabolicDuhamelPotential_le K hΩm T g hg hg0 _ hgb p hp.1.le⟩, heq,
    continuousOn_duhamelPotential K hΩ hγc hP g hg0 hgs hgc T hgU,
    fun p hp => parabolicDuhamelPotential_eq_zero_of_terminal_le K hΩm T g p hp.ge,
    fun p hp => parabolicDuhamelPotential_eq_zero_of_not_mem K hΩm T g p ?_⟩
  rw [(isOpen_movingDomain_of_isAdmissibleEvolutionDomain γ hΩ p.1).frontier_eq] at hp
  exact hp.2
end

section
open Filter HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal ProbabilityTheory
/-- Integration over the elapsed-time carrier is Lebesgue integration over `(0, L)`. -/
theorem integral_elapsed_eq (L : ℝ) (hL : 0 < L) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ τ : ElapsedTime (ENNReal.ofReal L), f τ.1 ∂elapsedVolume (ENNReal.ofReal L) =
      ∫ x in Ioo 0 L, f x := by
  have h1 := integral_map (μ := elapsedVolume (ENNReal.ofReal L))
    (φ := (Subtype.val : ElapsedTime (ENNReal.ofReal L) → ℝ))
    measurable_subtype_coe.aemeasurable (f := f) hf.aestronglyMeasurable
  have h2 : (elapsedVolume (ENNReal.ofReal L)).map
      (Subtype.val : ElapsedTime (ENNReal.ofReal L) → ℝ) = volume.restrict (Ioo 0 L) := by
    have he : {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ENNReal.ofReal L} = Ioo 0 L := by
      ext τ
      simp only [mem_ofPred_eq, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff hL]
    exact (map_comap_subtype_coe (measurableSet_elapsedTime (ENNReal.ofReal L)) volume).trans
      (by rw [he])
  rw [← h1, h2]

/-- A translation of the elapsed-time interval. -/
theorem integral_Ioo_shift (f : ℝ → ℝ) (s L : ℝ) (hL : 0 ≤ L) :
    ∫ x in Ioo 0 L, f (s + x) = ∫ r in Ioc s (s + L), f r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_comp_add_left f s, intervalIntegral.integral_of_le (by linarith)]
  simp

variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
variable (K : MovingFiberKernel Ω γ)
end

section
open SectionTwo
open scoped ENNReal
variable {d : ℕ}

/-- Smooth-source occupation integration is integration of the zero-time potential. -/
theorem integral_unitOccupationMeasure_eq_potential (K : WholeKernel d)
    (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] (F : TimeVelocity d → ℝ)
    (hFs : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    (∫ q, F q ∂unitOccupationMeasure K ρ) =
      ∫ v, parabolicDuhamelPotential K MeasurableSet.univ 1 F (0, v) ∂ρ := by
  have hΩm : MeasurableSet (wholeSpace d) := MeasurableSet.univ
  have hFm := hFs.continuous.measurable
  obtain ⟨M, hM⟩ := hFs.continuous.bounded_above_of_compact_support hFc
  rw [integral_unitOccupationMeasure K ρ F hFm ⟨M, fun q => by simpa using hM q⟩]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  change (∫ τ : ElapsedTime (ENNReal.ofReal (1 : ℝ)),
    ∫ w, F (τ.1, w) ∂K.firstMarginal
      (wholeSpaceQuery 0 (0 + τ.1) (le_add_of_nonneg_right τ.2.1.le) v 0)
    ∂elapsedVolume (ENNReal.ofReal (1 : ℝ))) =
    parabolicDuhamelPotential K hΩm 1 F (0, v)
  have hint (τ : ElapsedTime (ENNReal.ofReal (1 : ℝ))) :
      (∫ w, F (τ.1, w) ∂K.firstMarginal
        (wholeSpaceQuery 0 (0 + τ.1) (le_add_of_nonneg_right τ.2.1.le) v 0)) =
      parabolicDuhamelIntegrand K MeasurableSet.univ F (0, v) τ.1 := by
    rw [parabolicDuhamelIntegrand_of_valid K MeasurableSet.univ F (0, v) τ.1
      ⟨τ.2.1.le, by rw [movingDomain_wholeSpace]; exact mem_univ v⟩,
      parabolicSourceIntegral_eq_master K MeasurableSet.univ F 0 τ.1 τ.2.1.le
        ⟨v, by rw [movingDomain_wholeSpace]; exact mem_univ v⟩
        (hFm.comp (measurable_const.prodMk measurable_id))]
    unfold MovingFiberKernel.firstMarginal
    rw [ProbabilityTheory.Kernel.fst_apply,
      integral_map (f := fun w => F (τ.1, w)) measurable_fst.aemeasurable
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    simp only [parabolicMasterIntegral, wholeSpaceQuery, zero_add]
  rw [integral_congr_ae (Filter.Eventually.of_forall hint)]
  have htime : Measurable (fun r => parabolicDuhamelIntegrand K
      MeasurableSet.univ F (0, v) r) := by
    exact (measurable_parabolicDuhamelIntegrand K MeasurableSet.univ
      continuous_const F hFm).comp (measurable_const.prodMk measurable_id)
  rw [integral_elapsed_eq 1 zero_lt_one _ htime]
  change (∫ r in Ioo 0 1, parabolicDuhamelIntegrand K hΩm F (0, v) r) =
    ∫ r in Ioc 0 1, parabolicDuhamelIntegrand K hΩm F (0, v) r
  exact (integral_Ioc_eq_integral_Ioo).symm

/-- The endpoint density exponent is strictly greater than one in positive dimension. -/
theorem occupation_endpoint_gt_one (hd : 0 < d) : 1 < ((d : ℝ) + 1) / d := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  exact (lt_div_iff₀ hdR).2 (by linarith)

/-- The endpoint conjugate exponent is exactly `d+1`. -/
theorem occupation_endpoint_conjugate (hd : 0 < d) :
    (((d : ℝ) + 1) / d) / ((((d : ℝ) + 1) / d) - 1) = (d : ℝ) + 1 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

/-- An interior-supported source has the same full-space and slab conjugate norms. -/
theorem parabolicLpNorm_eq_slab (hd : 0 < d) (F : TimeVelocity d → ℝ)
    (hF : tsupport F ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) :
    parabolicLpNorm d F =
      (eLpNorm F (ENNReal.ofReal
        ((((d : ℝ) + 1) / d) / ((((d : ℝ) + 1) / d) - 1)))
        (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ))).toReal := by
  rw [occupation_endpoint_conjugate hd]
  have he : ENNReal.ofReal ((d : ℝ) + 1) = parabolicExponent d := by
    simp [parabolicExponent, ENNReal.ofReal_add, Nat.cast_nonneg]
  rw [he]
  have hind :=
    indicator_eq_self.2 ((Function.support_subset_iff').2 fun q hq =>
      image_eq_zero_of_notMem_tsupport (fun h => hq (hF h)))
  unfold parabolicLpNorm parabolicELpNorm
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_Ioo.prod MeasurableSet.univ), hind]
end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
