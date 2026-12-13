module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceWeakDetermination
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelWeak
public import HypoellipticAleksandrov.KineticAleksandrov.ClassicalInputs
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.DualityPotential
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceSmoothApproximation
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceWeakIntegrability
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceHomogeneousLimit
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceL2Convergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyRegion
import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.FourierKernelsVariation
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open PDE
open Evolution MeasureTheory Set

section
open Occupation
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- Product-coordinate test sources retain their closed support under the homeomorphism. -/
theorem boundedSourceTest_support (φ : ℝ × EvolutionAmbientState d → ℝ) :
    tsupport (φ ∘ KineticPoint.equivProd d) =
      (KineticPoint.equivProd d) ⁻¹' tsupport φ := by
  change tsupport (φ ∘ KineticPoint.homeomorphProd d) = _
  rw [tsupport_comp_eq_preimage]
  rfl

/-- The smooth Duhamel theorem gives the exact product-coordinate test identity. -/
theorem duhamel_smooth_product_identity (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (T : ℝ)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T)
    (φ : ℝ × EvolutionAmbientState d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ boundedSourcePast Ω γ T)
    (hφr : ∀ q, 0 ≤ φ q ∧ φ q ≤ 1) :
    (∫ q, transportedAdjoint B b ψ (packQ d q) *
      duhamelPotential K T (φ ∘ KineticPoint.equivProd d) ⟨q.1, q.2.1, q.2.2⟩) =
      -(∫ q, ψ (packQ d q) * φ q) := by
  let g := φ ∘ KineticPoint.equivProd d
  have hg := hφ.continuous.comp (KineticPoint.homeomorphProd d).continuous
  have hgc := hφc.comp_homeomorph (KineticPoint.homeomorphProd d)
  have hgs := hφ
  have hgn : ∀ p, 0 ≤ g p := fun p => (hφr _).1
  have hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T := by
    intro p hp
    rw [boundedSourceTest_support] at hp
    exact hφU hp
  have h := duhamel_weak_identity hΩa hΩ hγ B b S K hreal hB hBs hb g hgn
    hg hgc hgs T hgU hψ hc hψs
  rw [integral_evolution_eq_prod, integral_evolution_eq_prod] at h
  simp at h
  have hleft : (∫ q, transportedAdjoint B b ψ (packQ d q) *
      duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩) =
      ∫ q, duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩ *
        transportedAdjoint B b ψ (packQ d q) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => mul_comm _ _
  have hright : (∫ q, φ q * ψ (packQ d q)) = ∫ q, ψ (packQ d q) * φ q := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => mul_comm _ _
  exact hleft.trans (h.trans (congrArg Neg.neg hright))

/-- The transported adjoint's support is contained in the support of its test. -/
theorem boundedSourceAdjoint_support {B : FullKineticCoefficient d}
    {b : Vec d → Vec d} (ψ : EvolutionVec d → ℝ) :
    tsupport (transportedAdjoint B b ψ) ⊆ tsupport ψ := by
  apply closure_minimal
  · intro x hx
    by_contra hnot
    exact hx (transportedAdjoint_eq_zero_of_notMem_tsupport ψ hnot)
  · exact isClosed_tsupport ψ

/-- Compact weak tests have a uniform lower time bound in product coordinates. -/
theorem exists_boundedSource_test_floor (Λ : ℝ × EvolutionAmbientState d → ℝ)
    (hc : HasCompactSupport Λ) (T : ℝ) :
    ∃ a : ℝ, a < T ∧ ∀ q, Λ q ≠ 0 → a ≤ q.1 := by
  obtain ⟨lower, hLower⟩ := (hc.image continuous_fst).bddBelow
  refine ⟨min lower (T - 1), ?_, ?_⟩
  · exact (min_le_right lower (T - 1)).trans_lt (by linarith)
  · intro q hq
    exact (min_le_left lower (T - 1)).trans (hLower ⟨q, subset_tsupport Λ hq, rfl⟩)
end

section
open Occupation
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- The bounded-source weak identity in product coordinates. -/
theorem duhamel_bounded_product_identity (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M) (T : ℝ)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) :
    (∫ q, transportedAdjoint B b ψ (packQ d q) *
      duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩) =
      -(∫ q, ψ (packQ d q) * g ⟨q.1, q.2.1, q.2.2⟩) := by
  let Λ : ℝ × EvolutionAmbientState d → ℝ := fun q => transportedAdjoint B b ψ (packQ d q)
  let Ψ : ℝ × EvolutionAmbientState d → ℝ := fun q => ψ (packQ d q)
  have hΛ : Continuous Λ :=
    (contDiff_transportedAdjoint hB hb hψ).continuous.comp continuous_packQ
  have hΛc : HasCompactSupport Λ :=
    hasCompactSupport_comp_packQ (hasCompactSupport_transportedAdjoint hc)
  have hΨ : Continuous Ψ := hψ.continuous.comp continuous_packQ
  have hΨc : HasCompactSupport Ψ := hasCompactSupport_comp_packQ hc
  have hpreΨ : tsupport Ψ = (packQ d) ⁻¹' tsupport ψ := by
    change tsupport (ψ ∘ (evolutionProdCLE d).symm.toHomeomorph) = _
    rw [tsupport_comp_eq_preimage]
    rfl
  have hpreΛ : tsupport Λ = (packQ d) ⁻¹' tsupport (transportedAdjoint B b ψ) := by
    change tsupport (transportedAdjoint B b ψ ∘ (evolutionProdCLE d).symm.toHomeomorph) = _
    rw [tsupport_comp_eq_preimage]
    rfl
  have hΨU : tsupport Ψ ⊆ boundedSourcePast Ω γ T := by
    rw [hpreΨ]
    intro q hq
    have hp := hψs hq
    change evolutionHomeomorph d (packQ d q) ∈ evolutionPastOpenCylinder Ω γ T at hp
    rw [duhamel_homeomorph_packQ] at hp
    exact hp
  have hΛU : tsupport Λ ⊆ boundedSourcePast Ω γ T := by
    rw [hpreΛ]
    intro q hq
    apply hΨU
    rw [hpreΨ]
    exact boundedSourceAdjoint_support ψ hq
  obtain ⟨a, haT, hfloor⟩ := exists_boundedSource_test_floor Λ hΛc T
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩa
  have heq := weakSourceMeasures_eq_of_smooth_identity K hΩo hγ Λ Ψ hΛ hΛc hΨ hΨc
    a T haT hfloor hΛU hΨU (fun φ hφ hφc hφU hφr =>
      duhamel_smooth_product_identity hΩa hΩ hγ B b S K hreal hB hBs hb T
        hψ hc hψs φ hφ hφc hφU hφr)
  have hΛstart := sourcePositiveStartMeasure_isFinite Λ hΛ hΛc
  have hΛnstart := sourcePositiveStartMeasure_isFinite (fun q => -Λ q) hΛ.neg hΛc.neg
  have hΨfin := sourcePositiveMeasure_isFinite Ψ hΨ hΨc
  have hΨnfin := sourcePositiveMeasure_isFinite (fun q => -Ψ q) hΨ.neg hΨc.neg
  let μ := boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T
  let μn := boundedSourceActionMeasure K (sourcePositiveStartMeasure (fun q => -Λ q)) a T
  have hfin : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hnfin : IsFiniteMeasure μn := by dsimp only [μn]; infer_instance
  let f : ℝ × EvolutionAmbientState d → ℝ := fun q => g ⟨q.1, q.2.1, q.2.2⟩
  have hf := hg.comp (KineticPoint.measurable_equivProd_symm d)
  have hfb : ∀ q, |f q| ≤ M := fun q => hgb _
  have hμ := integrable_bounded_real μ f hf M hfb
  have hμn := integrable_bounded_real μn f hf M hfb
  have hν := integrable_bounded_real (sourcePositiveMeasure Ψ) f hf M hfb
  have hνn := integrable_bounded_real (sourcePositiveMeasure (fun q => -Ψ q)) f hf M hfb
  have hint : (∫ q, f q ∂(μ + sourcePositiveMeasure Ψ)) =
      ∫ q, f q ∂(μn + sourcePositiveMeasure (fun q => -Ψ q)) :=
    congrArg (fun ν => ∫ q, f q ∂ν) heq
  rw [integral_add_measure hμ hν, integral_add_measure hμn hνn] at hint
  have hfloorN : ∀ q, -Λ q ≠ 0 → a ≤ q.1 := fun q hq => hfloor q (neg_ne_zero.mp hq)
  have hact := integral_boundedSourceAction_positive_potential K hΩ hγ
    Λ hΛ hΛc a T hfloor g hg M hM hgb
  have hactn := integral_boundedSourceAction_positive_potential K hΩ hγ
    (fun q => -Λ q) hΛ.neg hΛc.neg a T hfloorN g hg M hM hgb
  have hbase := integral_sourcePositiveMeasure Ψ hΨ.measurable f
  have hbasen := integral_sourcePositiveMeasure (fun q => -Ψ q) hΨ.neg.measurable f
  change (∫ q, f q ∂μ) = _ at hact
  change (∫ q, f q ∂μn) = _ at hactn
  rw [hact, hactn, hbase, hbasen] at hint
  let W : ℝ × EvolutionAmbientState d → ℝ :=
    fun q => duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩
  have hWm :=
    (measurable_duhamelPotential K hΩ hγ T g hg).comp
      (KineticPoint.measurable_equivProd_symm d)
  have hWb : ∀ q, Λ q ≠ 0 → |W q| ≤ (T - a) * M := by
    intro q hq
    have ht := (hΛU (subset_tsupport Λ hq)).1
    exact (abs_duhamelPotential_le K g M hM hgb ⟨q.1, q.2.1, q.2.2⟩ T ht.le).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (hfloor q hq) T) hM)
  have hsub := integral_positive_negative_weight_sub Λ hΛ hΛc W hWm
    ((T - a) * M) (mul_nonneg (sub_nonneg.mpr haT.le) hM) hWb
  have hsubbase := integral_positive_negative_weight_sub Ψ hΨ hΨc f hf M hM
    (fun q _ => hfb q)
  change (∫ q, Λ q * W q) = -(∫ q, Ψ q * f q)
  linarith only [hint, hsub, hsubbase]

/-- The signed bounded Borel identity in the existing transported coordinates. -/
theorem duhamel_bounded_weak_identity (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M) (T : ℝ)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) :
    (∫ q, transportedAdjoint B b ψ q *
      duhamelPotential K T g (evolutionHomeomorph d q)) =
      -(∫ q, ψ q * g (evolutionHomeomorph d q)) := by
  rw [integral_evolution_eq_prod, integral_evolution_eq_prod]
  simp
  exact duhamel_bounded_product_identity hΩa hΩ hγ B b S K hreal hB hBs hb
    g hg M hM hgb T hψ hc hψs

/-- Bounded Borel sources give the existing kinetic weak-solution carrier. -/
theorem duhamel_bounded_isKineticWeakTransportedSolution
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M) (T : ℝ) :
    IsKineticWeakTransportedSolution B b (evolutionPastOpenCylinder Ω γ T)
      (duhamelPotential K T g) (fun p => -g p) := by
  have hU := (isOpen_duhamelCylinder
    (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T).preimage
      (evolutionHomeomorph d).continuous
  have hbound : Continuous (fun q : EvolutionVec d =>
      |T - (evolutionHomeomorph d q).time| * M) :=
    (continuous_const.sub (continuous_time.comp
      (evolutionHomeomorph d).continuous)).abs.mul continuous_const
  have hloc := hbound.continuousOn.locallyIntegrableOn
    (μ := (volume : Measure (EvolutionVec d))) hU.measurableSet
  have hmeas := (measurable_duhamelPotential K hΩ hγ T g hg).comp
    (evolutionHomeomorph d).continuous.measurable
  have hW := hloc.mono hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) hM)]
      exact abs_duhamelPotential_le_abs_time K g M hM hgb _ T)
  apply (isWeakTransportedSolution_comp_iff B b _ _ _).1
  refine ⟨hW, fun ψ hψ hc hs => ?_⟩
  have hfull := duhamel_bounded_weak_identity hΩa hΩ hγ B b S K hreal hB hBs hb
    g hg M hM hgb T hψ hc hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [Function.comp_apply, neg_mul, integral_neg]
    simpa only [mul_comm] using hfull
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  · intro x hx
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun h => hx (hs h)), mul_zero]
end

section
open Occupation
section
variable {d : ℕ}

/-- Restrict a kinetic weak solution to a subdomain without changing its source. -/
theorem boundedSource_weak_restrict {U V : Set (KineticPoint d)}
    (hUV : U ⊆ V)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (u f : KineticPoint d → ℝ) (h : IsKineticWeakTransportedSolution B b V u f) :
    IsKineticWeakTransportedSolution B b U u f := by
  refine ⟨h.1.mono_set hUV, fun ψ hψ hc hs => ?_⟩
  have hsV : tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' V := fun x hx => hUV (hs hx)
  have heq := h.2 ψ hψ hc hsV
  have htest : ∀ W : Set (KineticPoint d),
      tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' W →
      (∫ z in W, f z * ψ ((evolutionHomeomorph d).symm z)) =
        ∫ z, f z * ψ ((evolutionHomeomorph d).symm z) := by
    intro W hW
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hn : (evolutionHomeomorph d).symm z ∉ tsupport ψ := fun hx =>
      hz (by simpa using hW hx)
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  have hadj : ∀ W : Set (KineticPoint d),
      tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' W →
      (∫ z in W, u z * transportedAdjoint B b ψ ((evolutionHomeomorph d).symm z)) =
        ∫ z, u z * transportedAdjoint B b ψ ((evolutionHomeomorph d).symm z) := by
    intro W hW
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hn : (evolutionHomeomorph d).symm z ∉ tsupport ψ := fun hx =>
      hz (by simpa using hW hx)
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ hn, mul_zero]
  rw [hadj V hsV, htest V hsV] at heq
  rwa [hadj U hs, htest U hs]

/-- Restrict an ambient homogeneous weak solution while retaining the literal adjoint. -/
theorem boundedSource_ambientWeak_restrict {U V : Set (EvolutionVec d)}
    (hUV : U ⊆ V) (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (u : EvolutionVec d → ℝ) (h : IsWeakTransportedSolution B b V u (fun _ => 0)) :
    IsWeakTransportedSolution B b U u (fun _ => 0) := by
  refine ⟨h.1.mono_set hUV, fun ψ hψ hc hs => ?_⟩
  have heq := h.2 ψ hψ hc (hs.trans hUV)
  have hadj : ∀ W : Set (EvolutionVec d), tsupport ψ ⊆ W →
      (∫ z in W, u z * transportedAdjoint B b ψ z) =
        ∫ z, u z * transportedAdjoint B b ψ z := by
    intro W hW
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun hm => hz (hW hm)), mul_zero]
  simp only [zero_mul, integral_zero] at heq ⊢
  rw [hadj V (hs.trans hUV)] at heq
  rwa [hadj U hs]

/-- Changing the source only outside the tested domain preserves the kinetic weak equation. -/
theorem boundedSource_weak_source_congr {U : Set (KineticPoint d)}
    (hU : MeasurableSet U) (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (u f g : KineticPoint d → ℝ) (hfg : EqOn f g U)
    (h : IsKineticWeakTransportedSolution B b U u f) :
    IsKineticWeakTransportedSolution B b U u g := by
  refine ⟨h.1, fun ψ hψ hc hs => ?_⟩
  rw [h.2 ψ hψ hc hs]
  apply setIntegral_congr_fun hU
  intro z hz
  change f z * ψ ((evolutionHomeomorph d).symm z) = g z * ψ ((evolutionHomeomorph d).symm z)
  rw [hfg hz]
end

end

section
open Occupation
open scoped Topology
/-- A bounded potential is an actual homogeneous weak solution before its source starts. -/
theorem duhamelPotential_weak_before_source
    {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M) (s T : ℝ) (hsT : s ≤ T)
    (hgz : ∀ p : KineticPoint d, p.time < s → g p = 0) :
    IsWeakTransportedSolution B b
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ s)
      (duhamelPotential K T g ∘ evolutionHomeomorph d) (fun _ => 0) := by
  have hU := isOpen_evolutionPastOpenCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa)
    hγ s
  have hsub : evolutionPastOpenCylinder Ω γ s ⊆ evolutionPastOpenCylinder Ω γ T :=
    fun p hp => ⟨hp.1.trans_le hsT, hp.2⟩
  have hw := duhamel_bounded_isKineticWeakTransportedSolution hΩa hΩ hγ B b S K hreal
    hB hBs hb g hg M hM hgb T
  have hwr := boundedSource_weak_restrict hsub B b (duhamelPotential K T g)
    (fun p => -g p) hw
  have hsource : EqOn (fun p => -g p) (fun _ => 0)
      (evolutionPastOpenCylinder Ω γ s) := by
    intro p hp
    change -g p = 0
    rw [hgz p hp.1, neg_zero]
  have hzero := boundedSource_weak_source_congr hU.measurableSet B b
    (duhamelPotential K T g) (fun p => -g p) (fun _ => 0) hsource hwr
  exact (isWeakTransportedSolution_comp_iff B b _ _ _).2 hzero
end

section
open Filter
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- The literal source domain strictly after a chosen separating time. -/
def boundedSourceFutureSet (Ω : Set (Vec d)) (γ : ℝ → Vec d) (s T : ℝ) :
    Set (ℝ × EvolutionAmbientState d) :=
  {q | s < q.1 ∧ q ∈ boundedSourcePast Ω γ T}

/-- The future source region is open with the original moving geometry. -/
theorem isOpen_boundedSourceFutureSet (hΩ : IsOpen Ω) (hγ : Continuous γ) (s T : ℝ) :
    IsOpen (boundedSourceFutureSet Ω γ s T) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_boundedSourcePast hΩ hγ T)

/-- Actual positive bounded future potentials have continuous homogeneous approximants
converging for any supplied finite starting measure. -/
theorem exists_duhamelFuture_approximating_sequence
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (a s T : ℝ) (hsT : s ≤ T)
    (ν : Measure (KineticPoint d)) [IsFiniteMeasure ν] (hfloor : ∀ᵐ p ∂ν, a ≤ p.time)
    (F : KineticPoint d → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hFb : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourceFutureSet Ω γ s T → F p = 0) :
    ∃ f : ℕ → KineticPoint d → ℝ,
      (∀ n, Measurable (f n)) ∧ (∀ n p, 0 ≤ f n p ∧ f n p ≤ M + 2) ∧
      (∀ n, ContinuousOn (duhamelPotential K T (f n))
        (evolutionPastClosedCylinder Ω γ T)) ∧
      (∀ n, IsWeakTransportedSolution B b
        (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ s)
        (duhamelPotential K T (f n) ∘ evolutionHomeomorph d) (fun _ => 0)) ∧
      (∀ᵐ p ∂ν, Tendsto (fun n => duhamelPotential K T (f n) p) atTop
        (𝓝 (duhamelPotential K T F p))) := by
  classical
  let μ := boundedSourceActionMeasure K ν a T
  let G : ℝ × EvolutionAmbientState d → ℝ :=
    fun q => F ⟨q.1, q.2.1, q.2.2⟩
  have hG := hF.comp (KineticPoint.measurable_equivProd_symm d)
  have hU := isOpen_boundedSourceFutureSet (isOpen_of_isAdmissibleEvolutionDomain hΩa)
    hγ s T
  obtain ⟨φ, hφ, hφb, hφlim⟩ := exists_boundedSourceSmoothApproximation μ
    (boundedSourceFutureSet Ω γ s T) hU G hG M hM (fun q => hFb _) (by
      intro q hq
      exact hFz _ hq)
  let f (n : ℕ) := φ n ∘ KineticPoint.equivProd d
  have hfc (n : ℕ) :=
    (hφ n).1.continuous.comp (KineticPoint.homeomorphProd d).continuous
  have hfs (n : ℕ) := (hφ n).1
  have hfn (n : ℕ) : ∀ p, 0 ≤ f n p := fun p => (hφb n _).1
  have hfb (n : ℕ) : ∀ p, |f n p| ≤ M + 2 := fun p => by
    rw [abs_of_nonneg (hfn n p)]
    exact (hφb n _).2
  have hfsup (n : ℕ) : tsupport (f n) ⊆ evolutionPastOpenCylinder Ω γ T := by
    intro p hp
    change p ∈ tsupport (φ n ∘ KineticPoint.equivProd d) at hp
    rw [boundedSourceTest_support] at hp
    exact ((hφ n).2.2 hp).2
  have hzero (n : ℕ) : ∀ p : KineticPoint d, p.time < s → f n p = 0 := by
    intro p hp
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    change p ∈ tsupport (φ n ∘ KineticPoint.equivProd d) at hm
    rw [boundedSourceTest_support] at hm
    have hs := ((hφ n).2.2 hm).1
    exact (not_lt_of_gt hp) hs
  refine ⟨f, fun n => (hfc n).measurable, fun n p => hφb n _, ?_, ?_, ?_⟩
  · intro n
    exact continuousOn_duhamelPotential hΩa hΩ hγ B b S K hreal (f n) (hfn n)
      (hfc n) ((hφ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd d))
      (hfs n) T (hfsup n)
  · intro n
    exact duhamelPotential_weak_before_source hΩa hΩ hγ B b S K hreal hB hBs hb
      (f n) (hfc n).measurable (M + 2) (by linarith) (hfb n) s T hsT (hzero n)
  · exact ae_tendsto_duhamelPotential_of_action_ae K hΩ hγ ν a T hfloor f
      (fun n => (hfc n).measurable) F hF (M + 2) (by linarith) hfb hφlim
end

section
open Filter
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- A positive bounded source supported strictly in the future gives a continuous literal
potential on every compact regular collar lying strictly before the source starts. -/
theorem continuousOn_duhamelFuture_compact_collar
    (hH : HormanderHypoellipticityStatement)
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (lam Lam m : ℝ) (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    (a s T : ℝ) (has : a ≤ s) (hsT : s ≤ T)
    (U C : Set (EvolutionVec d)) (hU : IsOpen U) (hC : IsCompact C)
    (hCi : C ⊆ closure (interior C)) (hCU : C ⊆ U)
    [IsFiniteMeasure (volume.restrict U)]
    (hUpast : U ⊆ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ s)
    (hUfloor : ∀ z ∈ U, a ≤ (evolutionHomeomorph d z).time)
    (F : KineticPoint d → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hFb : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourceFutureSet Ω γ s T → F p = 0) :
    ContinuousOn (duhamelPotential K T F ∘ evolutionHomeomorph d) C := by
  classical
  let P := evolutionHomeomorph d
  let u := duhamelPotential K T F ∘ P
  let μ := volume.restrict U
  have hzero : ∀ p : KineticPoint d, p.time < s → F p = 0 := by
    intro p hp
    apply hFz p
    intro h
    exact (not_lt_of_gt hp) h.1
  have hweak := duhamelPotential_weak_before_source hΩa hΩ hγ B b S K hreal hB hBs hb
    F hF M hM (fun p => by rw [abs_of_nonneg (hFb p).1]; exact (hFb p).2)
    s T hsT hzero
  have hw := boundedSource_ambientWeak_restrict hUpast B b u hweak
  have hbound (g : KineticPoint d → ℝ) (Cg : ℝ) (hCg : 0 ≤ Cg)
      (hgb : ∀ p, |g p| ≤ Cg) : ∀ z ∈ U,
      |duhamelPotential K T g (P z)| ≤ (T - a) * Cg := by
    intro z hz
    have hzT := (hUpast hz).1.le.trans hsT
    exact (abs_duhamelPotential_le K g Cg hCg hgb (P z) T hzT).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (hUfloor z hz) T) hCg)
  have hum : Measurable u := (measurable_duhamelPotential K hΩ hγ T F hF).comp P.measurable
  have hub : ∀ᵐ z ∂μ, |u z| ≤ (T - a) * (M + 2) := by
    apply ae_restrict_of_forall_mem hU.measurableSet
    intro z hz
    exact hbound F (M + 2) (by linarith) (fun p => by
      rw [abs_of_nonneg (hFb p).1]; linarith [(hFb p).2]) z hz
  have hu : MemLp u 2 μ := MemLp.of_bound hum.aestronglyMeasurable.restrict
    ((T - a) * (M + 2)) (by simpa only [Real.norm_eq_abs] using hub)
  obtain ⟨v, hvc, hve, hidentify⟩ :=
    exists_continuousRepresentative_identified_by_homogeneous_limits hH B b hB hb
      lam Lam m hlam hm hell hcoerc U C hU hC hCi hCU u hu hw
  have heq : EqOn u v C := by
    intro z hz
    let ν : Measure (KineticPoint d) := μ.map P + Measure.dirac (P z)
    have hfloor : ∀ᵐ p ∂ν, a ≤ p.time := by
      apply ae_add_measure_iff.mpr
      refine ⟨?_, ?_⟩
      · apply (ae_map_iff P.measurable.aemeasurable
          (measurableSet_le measurable_const continuous_time.measurable)).2
        exact ae_restrict_of_forall_mem hU.measurableSet hUfloor
      · simpa only [ae_dirac_eq, eventually_pure] using hUfloor z (hCU hz)
    obtain ⟨f, hfm, hfb, hfc, hfw, hlim⟩ := exists_duhamelFuture_approximating_sequence
      hΩa hΩ hγ B b S K hreal hB hBs hb a s T hsT ν hfloor F hF M hM hFb hFz
    let fn (n : ℕ) := duhamelPotential K T (f n) ∘ P
    have hfnm (n : ℕ) : Measurable (fn n) :=
      (measurable_duhamelPotential K hΩ hγ T (f n) (hfm n)).comp P.measurable
    have hfnb (n : ℕ) : ∀ᵐ w ∂μ, |fn n w| ≤ (T - a) * (M + 2) := by
      apply ae_restrict_of_forall_mem hU.measurableSet
      exact hbound (f n) (M + 2) (by linarith) (fun p => by
        rw [abs_of_nonneg (hfb n p).1]; exact (hfb n p).2)
    have hfn (n : ℕ) : MemLp (fn n) 2 μ :=
      MemLp.of_bound (hfnm n).aestronglyMeasurable.restrict ((T - a) * (M + 2))
        (by simpa only [Real.norm_eq_abs] using hfnb n)
    have hconv := ae_add_measure_iff.mp hlim
    have hae :=
      ae_of_ae_map P.measurable.aemeasurable hconv.1
    have hp : Tendsto (fun n => fn n z) atTop (𝓝 (u z)) := by
      simpa only [ae_dirac_eq, eventually_pure, fn, u, Function.comp_def] using hconv.2
    have hstrong := tendsto_toLp_two_of_bounded_ae μ fn u hfn hu
      ((T - a) * (M + 2)) (mul_nonneg (sub_nonneg.mpr (has.trans hsT)) (by linarith))
      hfnb hub hae
    have hfnc (n : ℕ) :=
      (hfc n).comp P.continuous.continuousOn (fun w hw =>
        ⟨(hUpast hw).1.le.trans hsT, subset_closure (hUpast hw).2⟩)
    have hfnw (n : ℕ) := boundedSource_ambientWeak_restrict hUpast B b (fn n) (hfw n)
    exact hidentify fn hfn hfnc hfnw hstrong z hz hp
  exact (hvc.mono hCU).congr (fun z hz => heq hz)
end

section
open Filter Metric
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- A positive bounded future source has a continuous literal potential at every earlier
interior starting point. This is pointwise continuity, rather than an AE representative. -/
theorem continuousOn_duhamelFuture_before_source
    (hH : HormanderHypoellipticityStatement)
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (lam Lam m : ℝ) (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    (s T : ℝ) (hsT : s ≤ T)
    (F : KineticPoint d → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hFb : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourceFutureSet Ω γ s T → F p = 0) :
    ContinuousOn (duhamelPotential K T F) (evolutionPastOpenCylinder Ω γ s) := by
  classical
  let P := evolutionHomeomorph d
  let D := P ⁻¹' evolutionPastOpenCylinder Ω γ s
  have hD :=
    (isOpen_evolutionPastOpenCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa)
      hγ s).preimage P.continuous
  have hc : ContinuousOn (duhamelPotential K T F ∘ P) D := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD z hz
    let U := ball z r
    let C := closedBall z (r / 2)
    have hC : IsCompact C := isCompact_closedBall z (r / 2)
    have hCU : C ⊆ U := closedBall_subset_ball (half_lt_self hr)
    have hCi : C ⊆ closure (interior C) := by
      rw [interior_closedBall z (half_pos hr).ne', closure_ball z (half_pos hr).ne']
    have hbig := isCompact_closedBall z r
    let : IsFiniteMeasure (volume.restrict U) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono ball_subset_closedBall).trans_lt hbig.measure_lt_top⟩
    have htime :=
      continuous_time.comp P.continuous
    obtain ⟨q, hq, hmin⟩ := hbig.exists_isMinOn
      ⟨z, mem_closedBall_self hr.le⟩ htime.continuousOn
    let a := min (P q).time s
    have hfloor : ∀ w ∈ U, a ≤ (P w).time := by
      intro w hw
      exact (min_le_left _ _).trans (hmin (ball_subset_closedBall hw))
    have hcont := continuousOn_duhamelFuture_compact_collar hH hΩa hΩ hγ B b S K hreal
      hB hBs hb lam Lam m hlam hm hell hcoerc a s T (min_le_right _ _) hsT U C
      isOpen_ball hC hCi hCU hball hfloor F hF M hM hFb hFz
    exact (hcont.continuousAt (closedBall_mem_nhds z (half_pos hr))).continuousWithinAt
  have hcomp := hc.comp P.symm.continuous.continuousOn (fun p hp => by
    simpa only [D, mem_preimage, Homeomorph.apply_symm_apply] using hp)
  simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using hcomp
end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
