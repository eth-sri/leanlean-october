module

public import HypoellipticAleksandrov.KineticAleksandrov.Reconstruction.Main
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.FourierKernelsVariation
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The slab setting of Proposition 5.3 and the outputs of Lemma 5.1 (case W)

Case W is the whole space `D = ℝ^d`, with stationary curve; the infinite-horizon Green measure
`Γ_μ^∞` lives on `ElapsedTime ⊤ × (ℝ^d × ℝ^d)` with coordinates `(τ, (w, z))`
(`SectionTwo.IsGreenMeasure`).  For `T > 0` the slab is `T < τ < 2T`.

`SlabFourierBounds` is the literal conjunction of the conclusions of Lemma 5.1
(companion paper, Lemma 5.1) for one pair `(μ, T)`:

* the `(τ, w)`-marginal of `Γ_μ^∞` on the slab has a density `g` with
  `‖g‖_{L^γ} ≤ C_γ M T^{β_γ}` for `1 ≤ γ ≤ γ₀ = (d+1)/d`;
* for every `ξ` the Fourier marginal `Φ ↦ ∫_{T<τ<2T} e^{-iξ·z} Φ(τ,w) dΓ` has a density `k^ξ`
  with `‖k^ξ‖_{L^γ} ≤ C_γ M T^{β_γ} exp(-c T |ξ|^{2/3})`, and
  `(2π)^{-d} ∫ ‖k^ξ‖_{L^γ} dξ ≤ C_γ M T^{β_γ - 3d/2}`.

The constants `C_γ` (a function `ℝ → ℝ≥0`) and `c` are the structural constants of the source.
This file only defines the predicate (a premise of the conditional results in
`Green.SlabDensity` and `Green.Main`, discharged by Lemma 5.1) and proves
the elementary measure facts about the slab.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Green

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal NNReal

/-- The `(τ, w)` carrier `Y = (0,∞) × ℝ^d` of the position/time marginal. -/
abbrev SlabBase (d : ℕ) := ElapsedTime ⊤ × PDE.Vec d

/-- The carrier `(0,∞) × ℝ^d × ℝ^d` of the infinite-horizon Green measure, `(τ, (w, z))`. -/
abbrev GreenCarrier (d : ℕ) := ElapsedTime ⊤ × EvolutionAmbientState d

/-- Elapsed times in the open slab `T < τ < 2T`. -/
def slabTimeSet (T : ℝ) : Set (ElapsedTime ⊤) := {τ | T < τ.1 ∧ τ.1 < 2 * T}

/-- The slab `(T,2T) × ℝ^d × ℝ^d` inside the Green carrier. -/
def slabSet {d : ℕ} (T : ℝ) : Set (GreenCarrier d) := Prod.fst ⁻¹' slabTimeSet T

section
variable (d : ℕ)

/-- Lebesgue measure on the base `(T,2T) × ℝ^d` of the slab, as a measure on `SlabBase d`. -/
def slabBase (T : ℝ) : Measure (SlabBase d) :=
  ((elapsedVolume ⊤).restrict (slabTimeSet T)).prod volume

/-- Lebesgue measure on `(0,∞) × ℝ^d × ℝ^d`, the reference measure of the Green density. -/
def greenLebesgue : Measure (GreenCarrier d) :=
  (elapsedVolume ⊤).prod (volume : Measure (EvolutionAmbientState d))

end

/-- The exponent `β_γ = (d+2)/(2γ) - d/2` of Proposition Proposition 4.2. -/
def slabBeta (d : ℕ) (γ : ℝ) : ℝ := ((d : ℝ) + 2) / (2 * γ) - (d : ℝ) / 2

/-- The upper Lebesgue exponent `γ₀ = (d+1)/d`. -/
def slabGamma0 (d : ℕ) : ℝ := ((d : ℝ) + 1) / (d : ℝ)

section
variable (d : ℕ)

/-- The slab restriction of `Γ`, regrouped from `(τ, (w, z))` to `((τ, w), z)`. -/
def slabRegroup : GreenCarrier d ≃ᵐ SlabBase d × PDE.Vec d :=
  MeasurableEquiv.prodAssoc.symm

/-- **The outputs of Lemma 5.1 (case W) for one `(μ, T)`.**

`M` is the mass of `μ`, `C : ℝ → ℝ≥0` the constants `C_γ`, `c` the decay rate and `Γ` the
infinite-horizon Green measure.  See the module docstring. -/
def SlabFourierBounds (C : ℝ → ℝ≥0) (c : ℝ) (M : ℝ≥0∞) (T : ℝ)
    (Γ : Measure (GreenCarrier d)) : Prop :=
  (∃ g : SlabBase d → ℝ≥0∞, AEMeasurable g (slabBase d T) ∧
      (∀ E : Set (SlabBase d), MeasurableSet E →
        Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
          ∫⁻ y in E, g y ∂slabBase d T) ∧
      ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
        eLpNorm g (ENNReal.ofReal γ) (slabBase d T) ≤
          (C γ : ℝ≥0∞) * M * ENNReal.ofReal (T ^ slabBeta d γ)) ∧
  (∃ k : PDE.Vec d → SlabBase d → ℂ,
      (∀ ξ, Integrable (k ξ) (slabBase d T) ∧
        ∀ E : Set (SlabBase d), MeasurableSet E →
          ∫ y in E, k ξ y ∂slabBase d T =
            ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
              Complex.exp (-((PDE.vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ) ∧
      ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
        (∀ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (C γ : ℝ≥0∞) * M * ENNReal.ofReal (T ^ slabBeta d γ) *
            ENNReal.ofReal (Real.exp (-(c * T * PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))) ∧
        ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (C γ : ℝ≥0∞) * M * ENNReal.ofReal (T ^ (slabBeta d γ - 3 * (d : ℝ) / 2)))

/-- The slab regrouped measure `Γ.restrict (slab)` on `(SlabBase d) × ℝ^d`. -/
def slabMeasure (T : ℝ) (Γ : Measure (GreenCarrier d)) :
    Measure (SlabBase d × PDE.Vec d) :=
  (Γ.restrict (slabSet T)).map (slabRegroup d)

end

lemma measurableSet_slabTimeSet (T : ℝ) : MeasurableSet (slabTimeSet T) := measurable_subtype_coe measurableSet_Ioo

lemma measurableSet_slabSet {d : ℕ} (T : ℝ) : MeasurableSet (slabSet (d := d) T) :=
  measurable_fst (measurableSet_slabTimeSet T)

/-- The slab has elapsed Lebesgue measure `T`. -/
lemma elapsedVolume_slabTimeSet {T : ℝ} (hT : 0 < T) :
    elapsedVolume ⊤ (slabTimeSet T) = ENNReal.ofReal T := by
  rw [elapsedVolume_apply _ _ (measurableSet_slabTimeSet T)]
  have : Subtype.val '' slabTimeSet T = Set.Ioo T (2 * T) := by
    ext t
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact hτ
    · intro ht
      exact ⟨⟨t, by linarith [ht.1], ENNReal.ofReal_lt_top⟩, ht, rfl⟩
  rw [this, Real.volume_Ioo]
  congr 1
  ring

instance slabBase_sigmaFinite (d : ℕ) (T : ℝ) : SigmaFinite (slabBase d T) := by
  unfold slabBase; infer_instance

/-- A Green measure has mass at most `M T` on the slab `(T, 2T)`. -/
lemma green_slab_le {d : ℕ} {γ : ℝ → PDE.Vec d} {Ω : Set (PDE.Vec d)}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (μ : Measure (EvolutionState Ω γ σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d))
    (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ) {T : ℝ} (hT : 0 < T) :
    Γ (slabSet T) ≤ μ univ * ENNReal.ofReal T := by
  have := greenMeasure_timeMarginal_le K σ₀ ⊤ μ Γ hΓ (slabTimeSet T)
    (measurableSet_slabTimeSet T)
  rwa [elapsedVolume_slabTimeSet] at this

/-!
# The two predecessor conclusions consumed by Lemma 5.1 (case W)

Lemma 5.1 of the companion paper consumes the conclusions of Proposition 4.2 (the density of the
parabolic occupation measure and its `L^γ` bound) and of Proposition 3.1 ((3.1)).  This module only
states their conclusions, for the one realized kernel `K`, as `Prop`s used as explicit premises by
the conditional assembly `Green.SlabFourier`:

* `ParabolicOccupationConclusion d K`: for every finite positive measure `ρ`, start time `σ₀` and
  horizon `S > 0` there is a non-negative Borel density `g` on `(0,S) × ℝ^d` of the occupation
  measure `∫ρ(dv) ∫_0^S ∫ φ(τ,w) P_{σ₀,σ₀+τ}(v,dw) dτ`, with `‖g‖_{L^γ} ≤ C_γ M S^{β_γ}`
  for `1 ≤ γ ≤ γ₀`.  The constants `C_γ` are quantified before `ρ, σ₀, S`.
* `FourierDecayConclusion d K`: `‖K̂^ξ_{σ,τ}(v,·)‖_TV ≤ C exp(-c (τ-σ) |ξ|^{2/3})`.

Here `P_{σ₀,σ₀+τ}(v,·)` is the first marginal of the master kernel from `(σ₀, (v, 0))`.
-/

section
variable {d : ℕ}

/-- The parabolic velocity marginal `P_{σ,σ+t}(v,·)` of the realized kernel, for `t ≥ 0`
(negative `t` is clamped to `0`; only `t > 0` is used). -/
def occupationKernel (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d)))
    (σ t : ℝ) (v : PDE.Vec d) : Measure (PDE.Vec d) :=
  K.firstMarginal (wholeSpaceQuery σ (σ + max t 0) (le_add_of_nonneg_right (le_max_right t 0)) v 0)

/-- `g` is a non-negative Borel density on `(0,S) × ℝ^d` of the occupation measure of `ρ`
(companion paper, (4.2)), tested against all bounded Borel `φ`. -/
def SlabOccupationDensity (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d)))
    (σ₀ S : ℝ) (ρ : Measure (PDE.Vec d)) (g : ℝ × PDE.Vec d → ℝ) : Prop :=
  Measurable g ∧ (∀ q, 0 ≤ g q) ∧
    ∀ φ : BoundedBorel (ℝ × PDE.Vec d),
      (∫ q, φ q * g q ∂volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (PDE.Vec d)))) =
        ∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal S), ∫ w, φ (τ.1, w)
            ∂K.firstMarginal (wholeSpaceQuery σ₀ (σ₀ + τ.1)
              (le_add_of_nonneg_right τ.2.1.le) v 0)
          ∂elapsedVolume (ENNReal.ofReal S) ∂ρ

/-- The occupation estimate of Proposition 4.2 with constants `C` (whole-space case, kernel `K`):
nonnegative constants for `1 ≤ γ ≤ γ₀`, and for every finite `ρ`, start time and horizon an
occupation density with `‖g‖_{L^γ} ≤ C_γ M S^{β_γ}`. -/
def OccupationBoundedBy
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d))) (C : ℝ → ℝ) : Prop :=
  (∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d → 0 ≤ C γ) ∧
    ∀ (ρ : Measure (PDE.Vec d)) [IsFiniteMeasure ρ] (σ₀ S : ℝ), 0 < S →
      ∃ g : ℝ × PDE.Vec d → ℝ, SlabOccupationDensity K σ₀ S ρ g ∧
        ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
          MemLp g (ENNReal.ofReal γ) (volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (PDE.Vec d)))) ∧
          (eLpNorm g (ENNReal.ofReal γ)
              (volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (PDE.Vec d))))).toReal ≤
            C γ * (ρ univ).toReal * S ^ slabBeta d γ

/-- The decay estimate (3.1) with constants `C, c` for the kernel `K`. -/
def FourierDecayBoundedBy
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d))) (C c : ℝ) : Prop :=
  ∀ (σ τ : ℝ) (h : σ < τ) (v ξ : PDE.Vec d),
    totalVariationNorm (fourierKernel K σ τ h.le ξ v) ≤
      ENNReal.ofReal (C * Real.exp (-(c * (τ - σ) * PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))

end

/-- Family form of the conclusion of Proposition 4.2 (case W): the structural constants `C_γ`
depend on `d, λ, Λ` only and serve every coefficient with bounds `λ, Λ` and every realizing
evolution `(S, K)`. -/
def ParabolicOccupationFamily (d : ℕ) (lam Lam : ℝ) : Prop :=
  ∃ C : ℝ → ℝ, ∀ B : CoefficientField d, IsSectionTwoCoefficient lam Lam B →
    ∀ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : PDE.Vec d)))
      (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d))),
      RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : PDE.Vec d)) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K → OccupationBoundedBy K C

/-- Family form of the conclusion of Proposition 3.1 (case W, (3.1)): constants `C, c > 0`
depend on `d, λ, Λ` only. -/
def FourierDecayFamily (d : ℕ) (lam Lam : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ B : CoefficientField d, IsSectionTwoCoefficient lam Lam B →
    ∀ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : PDE.Vec d)))
      (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d))),
      RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : PDE.Vec d)) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K → FourierDecayBoundedBy K C c

/-!
# Transport of the slab to the real line

`SlabBase d = ElapsedTime ⊤ × ℝ^d` carries Lebesgue measure on `(T,2T) × ℝ^d`
(`Green.slabBase`).  The occupation densities of Proposition 4.2 live on `ℝ × ℝ^d`.  The measurable
embedding `slabShift d s : (τ, w) ↦ (τ - s, w)` identifies the two; it maps `slabBase d T` to
Lebesgue measure on `(T - s, 2T - s) × ℝ^d`.  Also: elapsed-time integrals as ordinary integrals.
-/

/-- The time-shifted real-line image of a slab point: `(τ, w) ↦ (τ - s, w)`. -/
def slabShift (d : ℕ) (s : ℝ) (y : SlabBase d) : ℝ × PDE.Vec d := (y.1.1 - s, y.2)

lemma measurableEmbedding_elapsed_sub (s : ℝ) :
    MeasurableEmbedding (fun τ : ElapsedTime ⊤ => τ.1 - s) := by
  exact ((Homeomorph.subRight s).measurableEmbedding).comp (MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime ⊤))

section
variable (d : ℕ) (s : ℝ)

lemma measurableEmbedding_slabShift :
    MeasurableEmbedding (slabShift d s) :=
  (measurableEmbedding_elapsed_sub s).prodMap MeasurableEmbedding.id

lemma measurable_slabShift : Measurable (slabShift d s) :=
  (measurableEmbedding_slabShift d s).measurable

end

/-- Translating Lebesgue measure on an interval. -/
lemma map_sub_restrict_Ioo (a b s : ℝ) :
    (volume.restrict (Ioo a b)).map (fun t : ℝ => t - s) =
      volume.restrict (Ioo (a - s) (b - s)) := by
  have hf : Measurable (fun t : ℝ => t - s) := measurable_id.sub_const s
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) hf
    (measurableSet_Ioo (a := a - s) (b := b - s))
  have hpre : (· - s) ⁻¹' Ioo (a - s) (b - s) = Ioo a b := by simp
  have hm : volume.map (fun t : ℝ => t - s) = volume := by
    have := map_add_right_eq_self (volume : Measure ℝ) (-s)
    exact this
  rw [hpre, hm] at h
  exact h.symm

/-- The slab time measure, as a measure on the real line. -/
lemma map_slabTime (T : ℝ) (hT : 0 ≤ T) :
    ((elapsedVolume ⊤).restrict (slabTimeSet T)).map (Subtype.val : ElapsedTime ⊤ → ℝ) =
      volume.restrict (Ioo T (2 * T)) := by
  have hset : slabTimeSet T = (Subtype.val : ElapsedTime ⊤ → ℝ) ⁻¹' Ioo T (2 * T) := rfl
  rw [hset, ← Measure.restrict_map measurable_subtype_coe measurableSet_Ioo]
  have key : (elapsedVolume ⊤).map (Subtype.val : ElapsedTime ⊤ → ℝ) =
      volume.restrict {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ⊤} :=
    map_comap_subtype_coe (measurableSet_elapsedTime ⊤) volume
  rw [key, Measure.restrict_restrict measurableSet_Ioo]
  congr 1
  apply inter_eq_left.2
  intro t ht
  exact ⟨by linarith [ht.1], ENNReal.ofReal_lt_top⟩

/-- The slab base measure is Lebesgue measure on `(T - s, 2T - s) × ℝ^d` under `slabShift`. -/
lemma map_slabBase_slabShift (d : ℕ) (T s : ℝ) (hT : 0 ≤ T) :
    (slabBase d T).map (slabShift d s) =
      volume.restrict (Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (PDE.Vec d))) := by
  have h1 : slabShift d s =
      Prod.map (fun τ : ElapsedTime ⊤ => τ.1 - s) (id : PDE.Vec d → PDE.Vec d) := rfl
  unfold slabBase
  rw [h1, ← Measure.map_prod_map _ _ ((measurableEmbedding_elapsed_sub s).measurable) measurable_id, Measure.map_id]
  have h2 : ((elapsedVolume ⊤).restrict (slabTimeSet T)).map (·.1 - s) =
      volume.restrict (Ioo (T - s) (2 * T - s)) := by
    have hg : Measurable (fun t : ℝ => t - s) := measurable_id.sub_const s
    have := Measure.map_map (μ := (elapsedVolume ⊤).restrict (slabTimeSet T)) hg
      (measurable_subtype_coe)
    refine this.symm.trans ?_
    rw [map_slabTime T hT, map_sub_restrict_Ioo]
  rw [h2, Measure.volume_eq_prod]
  have := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure (PDE.Vec d)))
    (Ioo (T - s) (2 * T - s)) univ
  rw [Measure.restrict_univ] at this
  exact this

/-- Elapsed-time integrals are ordinary integrals over `(0, ∞)`. -/
lemma lintegral_elapsed_top (F : ℝ → ℝ≥0∞) :
    ∫⁻ τ : ElapsedTime ⊤, F τ.1 ∂elapsedVolume ⊤ = ∫⁻ t in Ioi (0 : ℝ), F t := by
  have hs : {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ⊤} = Ioi 0 := by
    ext t; simp
  refine Eq.trans (lintegral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_elapsedTime ⊤) F) ?_
  rw [hs]

/-!
# From bounded-Borel occupation densities to set identities

`SlabOccupationDensity` (the characterization (4.2), tested on bounded Borel `φ`) is
specialised to indicators `φ = 1_A` and converted to an identity of lower Lebesgue integrals
on the real line:
`∫⁻ q in A, ofReal (g q) = ∫⁻ v ∂ρ, ∫⁻ t in (0,S), P_{σ₀,σ₀+t}(v){w | (t,w) ∈ A}`.
-/

lemma occupationKernel_of_nonneg {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d)))
    (σ t : ℝ) (ht : 0 ≤ t) (v : PDE.Vec d) :
    occupationKernel K σ t v =
      K.firstMarginal (wholeSpaceQuery σ (σ + t) (le_add_of_nonneg_right ht) v 0) := by
  unfold occupationKernel
  grind

instance firstMarginal_isFiniteKernel {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
    (K : MovingFiberKernel Ω γ) : ProbabilityTheory.IsFiniteKernel K.firstMarginal := by
  unfold MovingFiberKernel.firstMarginal
  infer_instance

instance occupationKernel_isFiniteMeasure {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d))) (σ t : ℝ) (v : PDE.Vec d) :
    IsFiniteMeasure (occupationKernel K σ t v) := by
  unfold occupationKernel; infer_instance

section
variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d)))

lemma occupationKernel_univ_le (σ t : ℝ) (v : PDE.Vec d) :
    occupationKernel K σ t v univ ≤ 1 := by
  unfold occupationKernel
  rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  exact K.mass_le_one _

lemma measurable_occupationKernel_section (σ : ℝ)
    {A : Set (ℝ × PDE.Vec d)} (hA : MeasurableSet A) :
    Measurable (fun x : ℝ × PDE.Vec d => occupationKernel K σ x.1 x.2 {w | (x.1, w) ∈ A}) := by
  let κ :=
    K.firstMarginal.comap _ (show Measurable (fun x : ℝ × PDE.Vec d => wholeSpaceQuery σ (σ + max x.1 0) (le_add_of_nonneg_right (le_max_right x.1 0)) x.2 0) from by
        apply Measurable.subtype_mk
        fun_prop)
  have hS : MeasurableSet {z : (ℝ × PDE.Vec d) × PDE.Vec d | (z.1.1, z.2) ∈ A} :=
    hA.preimage (by fun_prop)
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hS

end

/-- Bounded Borel indicator of a measurable set. -/
def indicatorBB {α : Type*} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A) :
    BoundedBorel α :=
  ⟨A.indicator (fun _ => (1 : ℝ)), measurable_const.indicator hA, 1, zero_le_one,
    fun x => by by_cases hx : x ∈ A <;> simp [hx]⟩

lemma indicatorBB_apply {α : Type*} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A)
    (x : α) : indicatorBB hA x = A.indicator (fun _ => (1 : ℝ)) x := rfl

section
variable (S : ℝ) (hS : 0 < S)
include hS

lemma elapsed_finite_set :
    {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ENNReal.ofReal S} = Ioo 0 S := by
  ext τ
  simp [mem_ofPred_eq, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff hS]

lemma integral_elapsed_finite (F : ℝ → ℝ) :
    ∫ τ : ElapsedTime (ENNReal.ofReal S), F τ.1 ∂elapsedVolume (ENNReal.ofReal S) =
      ∫ t in Ioo 0 S, F t := by
  refine Eq.trans (integral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_elapsedTime (ENNReal.ofReal S)) F) ?_
  rw [elapsed_finite_set S hS]

lemma lintegral_elapsed_finite (F : ℝ → ℝ≥0∞) :
    ∫⁻ τ : ElapsedTime (ENNReal.ofReal S), F τ.1 ∂elapsedVolume (ENNReal.ofReal S) =
      ∫⁻ t in Ioo 0 S, F t := by
  refine Eq.trans (lintegral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_elapsedTime (ENNReal.ofReal S)) F) ?_
  rw [elapsed_finite_set S hS]

end

section
variable {d : ℕ}

section
variable (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d))) (σ S : ℝ) (hS : 0 < S)
  (ρ : Measure (PDE.Vec d)) [IsFiniteMeasure ρ]
include hS

/-- The right-hand side of (4.2) for an indicator, as a real number. -/
lemma occupation_rhs_indicator {A : Set (ℝ × PDE.Vec d)}
    (hA : MeasurableSet A) :
    (∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal S), ∫ w, indicatorBB hA (τ.1, w)
        ∂K.firstMarginal (wholeSpaceQuery σ (σ + τ.1)
          (le_add_of_nonneg_right τ.2.1.le) v 0)
        ∂elapsedVolume (ENNReal.ofReal S) ∂ρ) =
      (∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ).toReal := by
  have hmeas := measurable_occupationKernel_section K σ hA
  have h1 : ∀ v, (∫ τ : ElapsedTime (ENNReal.ofReal S), ∫ w, indicatorBB hA (τ.1, w)
        ∂K.firstMarginal (wholeSpaceQuery σ (σ + τ.1)
          (le_add_of_nonneg_right τ.2.1.le) v 0) ∂elapsedVolume (ENNReal.ofReal S)) =
      (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}).toReal := by
    intro v
    have h2 : ∀ τ : ElapsedTime (ENNReal.ofReal S),
        (∫ w, indicatorBB hA (τ.1, w) ∂K.firstMarginal (wholeSpaceQuery σ (σ + τ.1)
          (le_add_of_nonneg_right τ.2.1.le) v 0)) =
        (fun t => (occupationKernel K σ t v {w | (t, w) ∈ A}).toReal) τ.1 := by
      intro τ
      rw [← occupationKernel_of_nonneg K σ τ.1 τ.2.1.le v]
      have hs : MeasurableSet {w : PDE.Vec d | (τ.1, w) ∈ A} := measurable_prodMk_left hA
      have hf : (fun w => indicatorBB hA (τ.1, w)) =
          {w : PDE.Vec d | (τ.1, w) ∈ A}.indicator (fun _ => 1) := rfl
      rw [hf, integral_indicator_const _ hs]
      simp [measureReal_def]
    refine (integral_congr_ae (Filter.Eventually.of_forall h2)).trans ?_
    refine (integral_elapsed_finite S hS
      (fun t => (occupationKernel K σ t v {w | (t, w) ∈ A}).toReal)).trans ?_
    refine integral_toReal ?_ ?_
    · exact (hmeas.comp (measurable_id.prodMk measurable_const)).aemeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      exact measure_lt_top _ _
  simp_rw [h1]
  refine integral_toReal ?_ ?_
  · refine Measurable.aemeasurable ?_
    exact (hmeas.comp measurable_swap).lintegral_prod_right'
  · refine Filter.Eventually.of_forall (fun v => ?_)
    calc ∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}
        ≤ ∫⁻ t in Ioo 0 S, 1 := by
          refine lintegral_mono (fun t => ?_)
          exact (measure_mono (subset_univ _)).trans (occupationKernel_univ_le K σ t v)
      _ < ⊤ := by
          simp

/-- **Occupation identity for sets.**  (4.2) tested on `1_A`, as lower integrals. -/
theorem occupation_set_identity g
    (hg : SlabOccupationDensity K σ S ρ g)
    (hint : Integrable g (volume.restrict (Ioo 0 S ×ˢ univ)))
    {A} (hA : MeasurableSet A)
    (hAS : A ⊆ Ioo 0 S ×ˢ (univ : Set (PDE.Vec d))) :
    ∫⁻ q in A, ENNReal.ofReal (g q) =
      ∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ := by
  obtain ⟨hgm, hgn, hchar⟩ := hg
  have h := hchar (indicatorBB hA)
  rw [occupation_rhs_indicator K σ S hS ρ hA] at h
  set R : Set (ℝ × PDE.Vec d) := Ioo 0 S ×ˢ univ with hR
  have hrestr : (volume.restrict R).restrict A = volume.restrict A := by
    rw [Measure.restrict_restrict hA, inter_eq_left.2 hAS]
  have hL : (∫ q, indicatorBB hA q * g q ∂volume.restrict R) =
      (∫⁻ q in A, ENNReal.ofReal (g q)).toReal := by
    have h1 : (fun q => indicatorBB hA q * g q) = A.indicator g := by
      funext q; by_cases hq : q ∈ A <;> simp [indicatorBB_apply, Set.indicator, hq]
    rw [h1, integral_indicator hA, hrestr]
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgn)
      hgm.aestronglyMeasurable
  rw [hL] at h
  have hfin2 := by
    have hle : (∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ) ≤
        ∫⁻ _v, ENNReal.ofReal S ∂ρ := by
      refine lintegral_mono (fun v => ?_)
      calc ∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}
          ≤ ∫⁻ t in Ioo 0 S, 1 := by
            refine lintegral_mono (fun t => ?_)
            exact (measure_mono (subset_univ _)).trans (occupationKernel_univ_le K σ t v)
        _ = ENNReal.ofReal S := by
            simp
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine (ENNReal.toReal_eq_toReal_iff' ?_ hfin2).1 h
  refine ne_top_of_le_ne_top hint.hasFiniteIntegral.ne ?_
  rw [← hrestr]
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono (fun q => ?_))
  simpa [Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (le_abs_self (g q))

end

/-- Measurability of the occupation kernel evaluated on a measurable family of sections. -/
lemma measurable_occupationKernel_sectionGen {γ : Type*} [MeasurableSpace γ]
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d))) (σ : ℝ)
    {f : γ → ℝ} (hf : Measurable f) {u : γ → PDE.Vec d} (hu : Measurable u)
    {E : Set (γ × PDE.Vec d)} (hE : MeasurableSet E) :
    Measurable (fun x : γ => occupationKernel K σ (f x) (u x) {w | (x, w) ∈ E}) := by
  have hq : Measurable (fun x =>
      wholeSpaceQuery σ (σ + max (f x) 0)
        (le_add_of_nonneg_right (le_max_right (f x) 0)) (u x) 0) := by
    apply Measurable.subtype_mk
    fun_prop
  let κ := K.firstMarginal.comap _ hq
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hE

end

/-- The real-line set carried by `E ⊆ SlabBase`: shift and cut to the slab. -/
def slabImage (d : ℕ) (T s : ℝ) (E : Set (SlabBase d)) : Set (ℝ × PDE.Vec d) :=
  slabShift d s '' E ∩ (Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (PDE.Vec d)))

/-- **Occupation identity on the slab.**  If `g` is the occupation density (at horizon `S`, start
time `σ₁`) of `ρ`, then for measurable `E ⊆ SlabBase`, the `slabBase`-mass of `E` under the density
`ofReal (g ∘ slabShift s)` equals the occupation of `ρ` over the slab sections of `E`. -/
theorem slab_occupation_identity {d : ℕ}
    K σ₁ s T S
    (hs : s ≤ T) (hT : 0 < T) (hTS : 2 * T - s ≤ S) (hS : 0 < S)
    ρ [IsFiniteMeasure ρ] g
    (hg : SlabOccupationDensity K σ₁ S ρ g)
    (hint : Integrable g (volume.restrict (Ioo 0 S ×ˢ univ)))
    {E} (hE : MeasurableSet E) :
    ∫⁻ y in E, ENNReal.ofReal (g (slabShift d s y)) ∂slabBase d T =
      ∫⁻ v, (∫⁻ τ in slabTimeSet T, occupationKernel K σ₁ (τ.1 - s) v {w | (τ, w) ∈ E}
        ∂elapsedVolume ⊤) ∂ρ := by
  have hA : MeasurableSet (slabImage d T s E) :=
    ((measurableEmbedding_slabShift d s).measurableSet_image.2 hE).inter
      (measurableSet_Ioo.prod MeasurableSet.univ)
  have hAB : slabImage d T s E ⊆ Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (PDE.Vec d)) :=
    inter_subset_right
  have hid := occupation_set_identity K σ₁ S hS ρ g hg hint hA (by
    grind)
  -- left side
  have hL : ∫⁻ q in slabImage d T s E, ENNReal.ofReal (g q) =
      ∫⁻ y in E, ENNReal.ofReal (g (slabShift d s y)) ∂slabBase d T := by
    have h1 : ∫⁻ q in slabImage d T s E, ENNReal.ofReal (g q) =
        ∫⁻ q in slabImage d T s E, ENNReal.ofReal (g q) ∂(slabBase d T).map (slabShift d s) := by
      rw [(map_slabBase_slabShift d T s hT.le), Measure.restrict_restrict hA, inter_eq_left.2 hAB]
    have hm : Measurable (fun q : ℝ × PDE.Vec d => ENNReal.ofReal (g q)) :=
      ENNReal.measurable_ofReal.comp hg.1
    rw [h1, setLIntegral_map hA hm (measurable_slabShift d s), (show slabShift d s ⁻¹' slabImage d T s E = E ∩ {y | y.1.1 ∈ Ioo T (2 * T)} from by
        ext y
        simp only [slabImage, mem_preimage, mem_inter_iff, mem_image, mem_prod, mem_Ioo, mem_univ,
          and_true, mem_ofPred_eq, slabShift]
        constructor
        · grind
        · grind)]
    have hae : (E ∩ {y : SlabBase d | y.1.1 ∈ Ioo T (2 * T)}) =ᵐ[slabBase d T] E := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [(show ∀ᵐ y ∂slabBase d T, y.1.1 ∈ Ioo T (2 * T) from by
          have hB : MeasurableSet (Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (PDE.Vec d))) :=
            measurableSet_Ioo.prod MeasurableSet.univ
          rw [ae_iff]
          refine measure_mono_null (fun y hy => ?_) (by
            rw [← Measure.map_apply (measurable_slabShift d s) hB.compl, map_slabBase_slabShift d T s hT.le,
              Measure.restrict_apply hB.compl]
            simp)
          simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_prod, mem_Ioo, mem_univ, and_true,
            slabShift] at hy ⊢
          intro h
          exact hy ⟨by linarith [h.1], by linarith [h.2]⟩)] with y hy
      grind
    rw [Measure.restrict_congr_set hae]
  rw [hL] at hid
  rw [hid]
  refine lintegral_congr (fun v => ?_)
  have hBt : MeasurableSet (Ioo (T - s) (2 * T - s)) := measurableSet_Ioo
  have hBsub : Ioo (T - s) (2 * T - s) ⊆ Ioo (0 : ℝ) S := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set H : ℝ → ℝ≥0∞ := fun t =>
    occupationKernel K σ₁ t v {w | (t, w) ∈ slabShift d s '' E} with hH
  have h1 : ∀ t : ℝ, occupationKernel K σ₁ t v {w | (t, w) ∈ slabImage d T s E} =
      (Ioo (T - s) (2 * T - s)).indicator H t := by
    intro t
    rw [(show {w | (t, w) ∈ slabImage d T s E} = if t ∈ Ioo (T - s) (2 * T - s) then {w | (t, w) ∈ slabShift d s '' E} else ∅ from by
        by_cases ht : t ∈ Ioo (T - s) (2 * T - s)
        · ext w
          simp [slabImage, ht, mem_prod]
        · ext w
          simp [slabImage, ht, mem_prod])]
    by_cases ht : t ∈ Ioo (T - s) (2 * T - s) <;> simp [hH, ht]
  simp_rw [h1]
  rw [lintegral_indicator hBt, Measure.restrict_restrict hBt, inter_eq_left.2 hBsub,
    ← (show ∫⁻ t in Ioo T (2 * T), H (t - s) = ∫⁻ t in Ioo (T - s) ((2 * T) - s), H t from by
        have he : MeasurableEmbedding (fun t : ℝ => t - s) := (Homeomorph.subRight s).measurableEmbedding
        rw [← map_sub_restrict_Ioo, he.lintegral_map]), ← (show ∫⁻ τ in slabTimeSet T, (fun t => H (t - s)) τ.1 ∂elapsedVolume ⊤ = ∫⁻ t in Ioo T (2 * T), (fun t => H (t - s)) t from by
        have he : MeasurableEmbedding (Subtype.val : ElapsedTime ⊤ → ℝ) :=
          MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime ⊤)
        rw [← map_slabTime T hT.le, he.lintegral_map])]
  refine lintegral_congr (fun τ => ?_)
  simp only [hH, (show {w | (τ.1 - s, w) ∈ slabShift d s '' E} = {w | (τ, w) ∈ E} from by
      ext w
      constructor
      · intro ⟨y, hy, hyψ⟩
        have h1 : y.1.1 - s = τ.1 - s := congrArg Prod.fst hyψ
        have h2 : y.2 = w := congrArg Prod.snd hyψ
        have h3 : y.1 = τ := Subtype.ext (by linarith)
        have h4 : y = (τ, w) := Prod.ext h3 h2
        rwa [h4] at hy
      · intro hw
        exact ⟨(τ, w), hw, rfl⟩)]

end HypoellipticAleksandrov.KineticAleksandrov.Green
