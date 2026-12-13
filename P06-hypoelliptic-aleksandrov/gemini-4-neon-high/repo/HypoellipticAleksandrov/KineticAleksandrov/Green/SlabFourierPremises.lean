module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelEvolution
public import HypoellipticAleksandrov.KineticAleksandrov.Reconstruction.Main
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.FourierKernelsVariation
public import HypoellipticAleksandrov.KineticAleksandrov.BoundedBorel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Green
open PDE
open MeasureTheory Set
open scoped ENNReal NNReal

section
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
/-- The `(τ, w)` carrier `Y = (0,∞) × ℝ^d` of the position/time marginal. -/
abbrev SlabBase (d : ℕ) := ElapsedTime ⊤ × Vec d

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

/-- The exponent `β_γ = (d+2)/(2γ) - d/2` of Proposition Proposition 4.2. -/
def slabBeta (γ : ℝ) : ℝ := ((d : ℝ) + 2) / (2 * γ) - (d : ℝ) / 2

/-- The upper Lebesgue exponent `γ₀ = (d+1)/d`. -/
def slabGamma0 : ℝ := ((d : ℝ) + 1) / (d : ℝ)

/-- The slab restriction of `Γ`, regrouped from `(τ, (w, z))` to `((τ, w), z)`. -/
def slabRegroup : GreenCarrier d ≃ᵐ SlabBase d × Vec d :=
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
  (∃ k : Vec d → SlabBase d → ℂ,
      (∀ ξ, Integrable (k ξ) (slabBase d T) ∧
        ∀ E : Set (SlabBase d), MeasurableSet E →
          ∫ y in E, k ξ y ∂slabBase d T =
            ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
              Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ) ∧
      ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
        (∀ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (C γ : ℝ≥0∞) * M * ENNReal.ofReal (T ^ slabBeta d γ) *
            ENNReal.ofReal (Real.exp (-(c * T * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))) ∧
        ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (C γ : ℝ≥0∞) * M * ENNReal.ofReal (T ^ (slabBeta d γ - 3 * (d : ℝ) / 2)))

/-- The slab regrouped measure `Γ.restrict (slab)` on `(SlabBase d) × ℝ^d`. -/
def slabMeasure (T : ℝ) (Γ : Measure (GreenCarrier d)) :
    Measure (SlabBase d × Vec d) :=
  (Γ.restrict (slabSet T)).map (slabRegroup d)

end

lemma measurableSet_slabTimeSet (T : ℝ) : MeasurableSet (slabTimeSet T) := by
  have h : slabTimeSet T = (Subtype.val : ElapsedTime ⊤ → ℝ) ⁻¹' Ioo T (2 * T) := by
    ext τ; simp [slabTimeSet]
  rw [h]
  exact measurable_subtype_coe measurableSet_Ioo

lemma measurableSet_slabSet {d : ℕ} (T : ℝ) : MeasurableSet (slabSet (d := d) T) :=
  measurable_fst (measurableSet_slabTimeSet T)

/-- The slab has elapsed Lebesgue measure `T`. -/
lemma elapsedVolume_slabTimeSet {T : ℝ} (hT : 0 < T) :
    elapsedVolume ⊤ (slabTimeSet T) = ENNReal.ofReal T := by
  rw [elapsedVolume_apply _ _ (measurableSet_slabTimeSet T)]
  have : (Subtype.val : ElapsedTime ⊤ → ℝ) '' slabTimeSet T = Ioo T (2 * T) := by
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
lemma green_slab_le {d : ℕ} {γ : ℝ → Vec d} {Ω : Set (Vec d)}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (μ : Measure (EvolutionState Ω γ σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d))
    (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ) {T : ℝ} (hT : 0 < T) :
    Γ (slabSet T) ≤ μ univ * ENNReal.ofReal T := by
  have := greenMeasure_timeMarginal_le K σ₀ ⊤ μ Γ hΓ (slabTimeSet T)
    (measurableSet_slabTimeSet T)
  rwa [elapsedVolume_slabTimeSet hT] at this

/-- The time-shifted real-line image of a slab point: `(τ, w) ↦ (τ - s, w)`. -/
def slabShift (d : ℕ) (s : ℝ) (y : SlabBase d) : ℝ × Vec d := (y.1.1 - s, y.2)

lemma measurableEmbedding_elapsed_sub (s : ℝ) :
    MeasurableEmbedding (fun τ : ElapsedTime ⊤ => τ.1 - s) := by
  have h1 :=
    MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime ⊤)
  have h2 :=
    (Homeomorph.subRight s).measurableEmbedding
  exact h2.comp h1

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
  have hpre : (fun t : ℝ => t - s) ⁻¹' Ioo (a - s) (b - s) = Ioo a b := by
    ext t; simp
  have hm : (volume : Measure ℝ).map (fun t : ℝ => t - s) = volume := by
    have := map_add_right_eq_self (volume : Measure ℝ) (-s)
    simpa only [sub_eq_add_neg] using this
  rw [hpre, hm] at h
  exact h.symm

/-- The slab time measure, as a measure on the real line. -/
lemma map_slabTime (T : ℝ) (hT : 0 ≤ T) :
    ((elapsedVolume ⊤).restrict (slabTimeSet T)).map (Subtype.val : ElapsedTime ⊤ → ℝ) =
      volume.restrict (Ioo T (2 * T)) := by
  have hset : slabTimeSet T = (Subtype.val : ElapsedTime ⊤ → ℝ) ⁻¹' Ioo T (2 * T) := by
    ext τ; simp [slabTimeSet]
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
      volume.restrict (Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (Vec d))) := by
  have h1 : slabShift d s =
      Prod.map (fun τ : ElapsedTime ⊤ => τ.1 - s) (id : Vec d → Vec d) := rfl
  have hmeas :=
    (measurableEmbedding_elapsed_sub s).measurable
  unfold slabBase
  rw [h1, ← Measure.map_prod_map _ _ hmeas measurable_id, Measure.map_id]
  have h2 : ((elapsedVolume ⊤).restrict (slabTimeSet T)).map (fun τ : ElapsedTime ⊤ => τ.1 - s) =
      volume.restrict (Ioo (T - s) (2 * T - s)) := by
    have hg : Measurable (fun t : ℝ => t - s) := measurable_id.sub_const s
    have := Measure.map_map (μ := (elapsedVolume ⊤).restrict (slabTimeSet T)) hg
      (measurable_subtype_coe (p := fun τ : ℝ => 0 < τ ∧ ENNReal.ofReal τ < ⊤))
    refine this.symm.trans ?_
    rw [map_slabTime T hT, map_sub_restrict_Ioo]
  rw [h2, Measure.volume_eq_prod]
  have := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Vec d)))
    (Ioo (T - s) (2 * T - s)) univ
  rw [Measure.restrict_univ] at this
  exact this

/-- Elapsed-time integrals are ordinary integrals over `(0, ∞)`. -/
lemma lintegral_elapsed_top (F : ℝ → ℝ≥0∞) :
    ∫⁻ τ : ElapsedTime ⊤, F τ.1 ∂elapsedVolume ⊤ = ∫⁻ t in Ioi (0 : ℝ), F t := by
  have h := lintegral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_elapsedTime ⊤) F
  have hs : {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ⊤} = Ioi 0 := by
    ext t; simp
  refine Eq.trans h ?_
  rw [hs]
end

/-- The decay profile `exp(-c |ζ|^{2/3})` (Euclidean norm), as an `ℝ≥0∞`-valued function. -/
def decayProfile (d : ℕ) (c : ℝ) (ζ : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c * vecEuclideanNorm ζ ^ ((2 : ℝ) / 3))))

/-- The decay profile is Lebesgue integrable: `∫ exp(-c |ζ|^{2/3}) dζ < ∞`. -/
theorem lintegral_decayProfile_lt_top {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ζ, decayProfile d c ζ < ⊤ := by
  have : Nontrivial (Vec d) := by
    unfold Vec
    exact ⟨⟨0, 1, fun h => by simpa using congrFun h ⟨0, hd⟩⟩⟩
  have hint : Integrable (fun ζ : Vec d => Real.exp (-(c * ‖ζ‖ ^ ((2 : ℝ) / 3)))) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (Vec d))
      (f := fun y : ℝ => Real.exp (-(c * y ^ ((2 : ℝ) / 3))))).2 ?_
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ) / 3) (s := (d : ℝ) - 1)
      (b := c) (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                   linarith) (by norm_num) hc
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only [Module.finrank_fin_fun, smul_eq_mul]
    rw [neg_mul, ← Real.rpow_natCast, Nat.cast_sub hd]
    simp
  have hle : ∀ ζ : Vec d, decayProfile d c ζ ≤
      ENNReal.ofReal (Real.exp (-(c * ‖ζ‖ ^ ((2 : ℝ) / 3)))) := by
    intro ζ
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 := norm_le_vecEuclideanNorm ζ
    have h2 : ‖ζ‖ ^ ((2 : ℝ) / 3) ≤ vecEuclideanNorm ζ ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
    nlinarith
  exact (lintegral_mono hle).trans_lt hint.lintegral_lt_top


lemma measurable_decayProfile (d : ℕ) (c : ℝ) : Measurable (decayProfile d c) := by
  have h : Measurable (fun ζ : Vec d => vecEuclideanNorm ζ) := by
    unfold vecEuclideanNorm vecNormSq vecDot
    fun_prop
  unfold decayProfile
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_const.mul (h.pow_const _))).neg))

/-- **Scaling `ζ = T^{3/2} ξ`.** -/
theorem lintegral_decayProfile_scaling (d : ℕ) (c T : ℝ) (hT : 0 < T) :
    ∫⁻ ξ : Vec d,
        ENNReal.ofReal (Real.exp (-(c * T * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) =
      ENNReal.ofReal (T ^ (-(3 * (d : ℝ) / 2))) * ∫⁻ ζ, decayProfile d c ζ := by
  set a : ℝ := T ^ ((3 : ℝ) / 2) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hT _
  have hfun : ∀ ξ : Vec d,
      ENNReal.ofReal (Real.exp (-(c * T * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) =
        decayProfile d c (a • ξ) := by
    intro ξ
    unfold decayProfile
    rw [vecEuclideanNorm_smul, abs_of_pos ha0, Real.mul_rpow ha0.le
      (vecEuclideanNorm_nonneg ξ), ha, ← Real.rpow_mul hT.le]
    norm_num
    ring_nf
  simp_rw [hfun]
  have hmap := Measure.map_addHaar_smul (volume : Measure (Vec d)) ha0.ne'
  have hm : Measurable (fun ξ : Vec d => a • ξ) := measurable_const_smul a
  rw [← lintegral_map (measurable_decayProfile d c) hm, hmap, lintegral_smul_measure]
  congr 1
  simp only [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos ha0]
  congr 1
  rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hT.le, ← Real.rpow_neg hT.le]
  congr 1
  ring

section
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
section
variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))

/-- The parabolic velocity marginal `P_{σ,σ+t}(v,·)` of the realized kernel, for `t ≥ 0`
(negative `t` is clamped to `0`; only `t > 0` is used). -/
def occupationKernel
    (σ t : ℝ) (v : Vec d) : Measure (Vec d) :=
  K.firstMarginal (wholeSpaceQuery σ (σ + max t 0) (le_add_of_nonneg_right (le_max_right t 0)) v 0)

/-- `g` is a non-negative Borel density on `(0,S) × ℝ^d` of the occupation measure of `ρ`
(companion paper, (4.2)), tested against all bounded Borel `φ`. -/
def SlabOccupationDensity
    (σ₀ S : ℝ) (ρ : Measure (Vec d)) (g : ℝ × Vec d → ℝ) : Prop :=
  Measurable g ∧ (∀ q, 0 ≤ g q) ∧
    ∀ φ : BoundedBorel (ℝ × Vec d),
      (∫ q, φ q * g q ∂volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (Vec d)))) =
        ∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal S), ∫ w, φ (τ.1, w)
            ∂K.firstMarginal (wholeSpaceQuery σ₀ (σ₀ + τ.1)
              (le_add_of_nonneg_right τ.2.1.le) v 0)
          ∂elapsedVolume (ENNReal.ofReal S) ∂ρ

/-- The occupation estimate of Proposition 4.2 with constants `C` (whole-space case, kernel `K`):
nonnegative constants for `1 ≤ γ ≤ γ₀`, and for every finite `ρ`, start time and horizon an
occupation density with `‖g‖_{L^γ} ≤ C_γ M S^{β_γ}`. -/
def OccupationBoundedBy (C : ℝ → ℝ) : Prop :=
  (∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d → 0 ≤ C γ) ∧
    ∀ (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] (σ₀ S : ℝ), 0 < S →
      ∃ g : ℝ × Vec d → ℝ, SlabOccupationDensity K σ₀ S ρ g ∧
        ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
          MemLp g (ENNReal.ofReal γ) (volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (Vec d)))) ∧
          (eLpNorm g (ENNReal.ofReal γ)
              (volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (Vec d))))).toReal ≤
            C γ * (ρ univ).toReal * S ^ slabBeta d γ

/-- The decay estimate (3.1) with constants `C, c` for the kernel `K`. -/
def FourierDecayBoundedBy (C c : ℝ) : Prop :=
  ∀ (σ τ : ℝ) (h : σ < τ) (v ξ : Vec d),
    totalVariationNorm (fourierKernel K σ τ h.le ξ v) ≤
      ENNReal.ofReal (C * Real.exp (-(c * (τ - σ) * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))

end

section
variable (d : ℕ) (lam Lam : ℝ)

/-- Family form of the conclusion of Proposition 4.2 (case W): the structural constants `C_γ`
depend on `d, λ, Λ` only and serve every coefficient with bounds `λ, Λ` and every realizing
evolution `(S, K)`. -/
def ParabolicOccupationFamily : Prop :=
  ∃ C : ℝ → ℝ, ∀ B : CoefficientField d, IsSectionTwoCoefficient lam Lam B →
    ∀ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
      (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))),
      RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d)) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K → OccupationBoundedBy K C

/-- Family form of the conclusion of Proposition 3.1 (case W, (3.1)): constants `C, c > 0`
depend on `d, λ, Λ` only. -/
def FourierDecayFamily : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ B : CoefficientField d, IsSectionTwoCoefficient lam Lam B →
    ∀ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
      (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))),
      RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d)) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K → FourierDecayBoundedBy K C c
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Green
