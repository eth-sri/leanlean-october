module

public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ReflectionCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.FrequencyBlocksRadius
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelEvolution
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
public import HypoellipticAleksandrov.KineticAleksandrov.Green.Main
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeOperator
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
import Mathlib.MeasureTheory.Group.Prod

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.TheoremA
open PDE

variable {d : ℕ}

section
open MeasureTheory Set
open scoped ENNReal
section
variable {Q : Set (KineticPoint d)} (hQ : MeasurableSet Q) (f : KineticPoint d → ℝ)
include hQ

/-- Subtype measurability yields a globally measurable zero extension. -/
theorem measurable_source_indicator
    (hf : Measurable (fun P : Q => f P)) : Measurable (Q.indicator f) := by
  classical
  apply measurable_of_restrict_of_restrict_compl hQ
  · have heq : Q.domRestrict (Q.indicator f) = fun P : Q => f P := by
      funext P
      exact indicator_of_mem P.property f
    rw [heq]
    exact hf
  · have heq : Qᶜ.domRestrict (Q.indicator f) = fun _ => (0 : ℝ) := by
      funext P
      exact indicator_of_notMem P.property f
    rw [heq]
    exact measurable_const

/-- Zero extension agrees with the original source almost everywhere on its cylinder. -/
theorem source_indicator_ae_eq :
    Q.indicator f =ᵐ[volume.restrict Q] f := by
  filter_upwards [ae_restrict_mem hQ] with P hP
  exact indicator_of_mem hP f
end

end

section
open Set HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Decay
open scoped MatrixOrder ContDiff Matrix.Norms.Elementwise
/-- A kinetic point `(s,X,v)` read as the Section 2 point `(σ,v,z) = (s,v,X)`. -/
def sectionTwoPoint (P : KineticPoint d) : KineticPoint d :=
  ⟨P.time, P.velocity, P.position⟩

/-- The coordinate swap is an involution. -/
theorem sectionTwoPoint_involutive :
    Function.Involutive (sectionTwoPoint (d := d)) := fun _ => rfl

/-- (6.3) is (2.3) with `z = X`, `b(v) = v` and the same time-velocity coefficient. -/
theorem forwardKineticOperator_eq_lop_identity (B : CoefficientField d)
    (U : KineticPoint d → ℝ) (P : KineticPoint d) :
    forwardKineticOperator (ofTimeVelocityCoefficient B) U P =
      lop B (identityDrift d) (U ∘ sectionTwoPoint) (sectionTwoPoint P) := by
  rw [forwardKineticOperator_apply, lop,
    transportedForwardOperatorOfTimeDiffusedCoefficient_apply]
  have h1 : kineticTimeDerivative (U ∘ sectionTwoPoint) (sectionTwoPoint P) =
      kineticTimeDerivative U P := rfl
  have h2 : diffusedHessian (U ∘ sectionTwoPoint) (sectionTwoPoint P) =
      kineticVelocityHessian U P := rfl
  have h3 : kineticVelocityGradient (U ∘ sectionTwoPoint) (sectionTwoPoint P) =
      kineticPositionGradient U P := rfl
  have h4 : identityDrift d (sectionTwoPoint P).position = P.velocity := rfl
  rw [h1, h2, h3, h4]
  exact add_right_comm _ _ _

/-- Entrywise smoothness of the `z`-independent lift of a smooth time-velocity coefficient. -/
theorem isSmoothFullKineticCoefficient_zIndependent {B : CoefficientField d}
    (hB : IsSmoothCoefficient B) :
    IsSmoothFullKineticCoefficient (zIndependentCoefficient B) := by
  intro i j
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Vec d × Vec d) =>
      coefficientAt B (q.1, q.2.1)) :=
    hB.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact (contDiff_pi.1 ((contDiff_pi.1 hcomp) i)) j

/-- The reflected coefficient and the identity drift satisfy the setting (W) premises,
with `m = L_b = 1` and `D = ℝ^d`. -/
theorem caseW_sourceSetting {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {A : CoefficientField d} (hsm : IsSmoothCoefficient A) (hsymm : IsSymmetricCoefficient A)
    (hlo : HasLowerEllipticity lam A) (hhi : HasUpperEllipticity Lam A) :
    SourceSetting lam Lam 1 1 (wholeSpace d) (kineticReflectedCoefficient A)
      (identityDrift d) := by
  refine ⟨⟨hlam, hLam, isSmoothFullKineticCoefficient_zIndependent
      (isSmoothCoefficient_kineticReflectedCoefficient A hsm),
    isSymmetricCoefficient_kineticReflectedCoefficient A hsymm,
    fun s v => hlo (-s) v, fun s v => hhi (-s) v⟩,
    identityDrift_smooth d, one_pos, le_rfl, identityDrift_bounds d,
    Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
end

section
open MeasureTheory Set HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal
section
variable (d : ℕ)

/-- A Green-carrier point `(τ,(w,z))` started at time `σ₀`, as the kinetic point
`(σ₀ + τ, X = z, v = w)` in absolute time. -/
def greenKineticPoint (σ₀ : ℝ) {S : ℝ≥0∞}
    (q : ElapsedTime S × EvolutionAmbientState d) : KineticPoint d :=
  ⟨σ₀ + q.1.1, q.2.2, q.2.1⟩

/-- The kinetic points whose absolute time lies strictly between `σ₀` and `σ₀ + S`. -/
def elapsedSlab (σ₀ : ℝ) (S : ℝ≥0∞) : Set (KineticPoint d) :=
  {P | σ₀ < P.time ∧ ENNReal.ofReal (P.time - σ₀) < S}

/-- The coordinate change `(t,(w,z)) ↦ (σ₀ + t, X = z, v = w)` as a measurable equivalence. -/
def absoluteTimeEquiv (σ₀ : ℝ) : ℝ × EvolutionAmbientState d ≃ᵐ KineticPoint d :=
  ((MeasurableEquiv.addLeft σ₀).prodCongr MeasurableEquiv.prodComm).trans
    (KineticPoint.homeomorphProd d).symm.toMeasurableEquiv

theorem absoluteTimeEquiv_apply (σ₀ : ℝ) (q : ℝ × EvolutionAmbientState d) :
    absoluteTimeEquiv d σ₀ q = ⟨σ₀ + q.1, q.2.2, q.2.1⟩ := rfl

/-- The absolute-time coordinate change preserves Lebesgue measure. -/
theorem measurePreserving_absoluteTimeEquiv (σ₀ : ℝ) :
    MeasurePreserving (absoluteTimeEquiv d σ₀) volume volume := by
  let e := (KineticPoint.homeomorphProd d).toMeasurableEquiv
  have he := KineticPoint.measurePreserving_equivProd d
  have h1 : MeasurePreserving (MeasurableEquiv.addLeft σ₀) (volume : Measure ℝ) volume :=
    measurePreserving_add_left volume σ₀
  have h2 : MeasurePreserving (MeasurableEquiv.prodComm :
      EvolutionAmbientState d ≃ᵐ EvolutionAmbientState d)
      (volume : Measure (EvolutionAmbientState d)) volume :=
    Measure.measurePreserving_swap
  exact (he.symm e).comp (h1.prod h2)

theorem greenKineticPoint_eq (σ₀ : ℝ) (S : ℝ≥0∞) :
    greenKineticPoint d σ₀ (S := S) =
      absoluteTimeEquiv d σ₀ ∘ Prod.map (Subtype.val : ElapsedTime S → ℝ) id := rfl

/-- Absolute-time writing is a measurable embedding. -/
theorem measurableEmbedding_greenKineticPoint (σ₀ : ℝ) (S : ℝ≥0∞) :
    MeasurableEmbedding (greenKineticPoint d σ₀ (S := S)) := by
  rw [greenKineticPoint_eq]
  exact (absoluteTimeEquiv d σ₀).measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime S)).prodMap
      MeasurableEmbedding.id)

/-- Elapsed-time Lebesgue measure times Lebesgue measure is pushed to the slab Lebesgue measure. -/
theorem map_greenKineticPoint (σ₀ : ℝ) (S : ℝ≥0∞) :
    ((elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d))).map
        (greenKineticPoint d σ₀) = volume.restrict (elapsedSlab d σ₀ S) := by
  have hj : Measurable (Prod.map (Subtype.val : ElapsedTime S → ℝ)
      (id : EvolutionAmbientState d → EvolutionAmbientState d)) :=
    measurable_subtype_coe.prodMap measurable_id
  have h1 : ((elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d))).map
      (Prod.map (Subtype.val : ElapsedTime S → ℝ)
        (id : EvolutionAmbientState d → EvolutionAmbientState d)) =
      (volume : Measure (ℝ × EvolutionAmbientState d)).restrict
        ({τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < S} ×ˢ univ) := by
    have h := Measure.map_prod_map (elapsedVolume S)
      (volume : Measure (EvolutionAmbientState d)) measurable_subtype_coe
      (measurable_id : Measurable (id : EvolutionAmbientState d → EvolutionAmbientState d))
    rw [Measure.map_id] at h
    rw [← h]
    have h2 : (elapsedVolume S).map (Subtype.val : ElapsedTime S → ℝ) =
        volume.restrict {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < S} :=
      map_comap_subtype_coe (measurableSet_elapsedTime S) volume
    rw [h2]
    have h3 := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (EvolutionAmbientState d)))
      {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < S} univ
    rw [Measure.restrict_univ] at h3
    exact h3
  rw [greenKineticPoint_eq, ← Measure.map_map (absoluteTimeEquiv d σ₀).measurable hj, h1,
    ((measurePreserving_absoluteTimeEquiv d σ₀).restrict_image_emb
      (absoluteTimeEquiv d σ₀).measurableEmbedding _).map_eq]
  congr 1
  ext P
  constructor
  · rintro ⟨⟨t, w, z⟩, ⟨ht, -⟩, rfl⟩
    refine ⟨by simpa [absoluteTimeEquiv_apply] using ht.1, ?_⟩
    simpa [absoluteTimeEquiv_apply] using ht.2
  · rintro ⟨h0, hS⟩
    refine ⟨(P.time - σ₀, P.velocity, P.position), ⟨⟨sub_pos.2 h0, hS⟩, mem_univ _⟩, ?_⟩
    ext <;> simp [absoluteTimeEquiv_apply]

/-- The absolute-time slab is a measurable subset of kinetic space. -/
theorem measurableSet_elapsedSlab (σ₀ : ℝ) (S : ℝ≥0∞) :
    MeasurableSet (elapsedSlab d σ₀ S) := by
  have ht : Measurable (@KineticPoint.time d) := continuous_time.measurable
  exact (measurableSet_lt measurable_const ht).inter
    ((ENNReal.measurable_ofReal.comp (ht.sub_const σ₀)) measurableSet_Iio)

end

/-- Transport of a Green density and its `L^q` norm to Lebesgue measure on kinetic space.

If `Γ = (elapsedVolume S ⊗ Leb).withDensity G`, then on every measurable `Q` the absolute-time
pushforward of `Γ`, restricted to `Q`, has the density `extend ι G 0` (zero off the slab) with
respect to Lebesgue measure restricted to `Q`, and its `L^q(Q)` norm is at most that of `G`. -/
theorem greenKineticPoint_density (σ₀ : ℝ) (S : ℝ≥0∞)
    (Γ : Measure (ElapsedTime S × EvolutionAmbientState d))
    (G : ElapsedTime S × EvolutionAmbientState d → ℝ≥0∞) (hG : Measurable G)
    (hΓ : Γ = ((elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d))).withDensity G)
    {Q : Set (KineticPoint d)} (hQ : MeasurableSet Q) :
    Measurable (Function.extend (greenKineticPoint d σ₀ (S := S)) G 0) ∧
      (Γ.map (greenKineticPoint d σ₀)).restrict Q =
        (volume.restrict Q).withDensity
          (Function.extend (greenKineticPoint d σ₀ (S := S)) G 0) ∧
      ∀ q : ℝ≥0∞, eLpNorm (Function.extend (greenKineticPoint d σ₀ (S := S)) G 0) q
          (volume.restrict Q) ≤
        eLpNorm G q ((elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d))) := by
  set ν := (elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d)) with hν
  set ι := greenKineticPoint d σ₀ (S := S) with hι
  have hemb : MeasurableEmbedding ι := measurableEmbedding_greenKineticPoint d σ₀ S
  set Gx := Function.extend ι G 0 with hGx
  have hGxm : Measurable Gx := hemb.measurable_extend hG measurable_const
  have hGxι : Gx ∘ ι = G := by
    funext x
    exact hemb.injective.extend_apply G 0 x
  have hslab := measurableSet_elapsedSlab d σ₀ S
  have hGxs : Gx = (elapsedSlab d σ₀ S).indicator Gx := by
    funext P
    by_cases hP : P ∈ elapsedSlab d σ₀ S
    · rw [indicator_of_mem hP]
    · rw [indicator_of_notMem hP]
      refine (Function.extend_apply' G (0 : KineticPoint d → ℝ≥0∞) P ?_).trans rfl
      rintro ⟨x, rfl⟩
      exact hP ⟨by simpa [hι, greenKineticPoint] using x.1.2.1,
        by simpa [hι, greenKineticPoint] using x.1.2.2⟩
  have hmap : Γ.map ι = (ν.map ι).withDensity Gx := by
    ext B hB
    rw [Measure.map_apply hemb.measurable hB, hΓ, withDensity_apply _ (hemb.measurable hB),
      withDensity_apply _ hB]
    calc ∫⁻ x in ι ⁻¹' B, G x ∂ν
        = ∫⁻ x, (ι ⁻¹' B).indicator G x ∂ν := (lintegral_indicator (hemb.measurable hB) _).symm
      _ = ∫⁻ x, B.indicator Gx (ι x) ∂ν := by
          refine lintegral_congr fun x => ?_
          by_cases hx : ι x ∈ B
          · simp only [indicator_of_mem (show x ∈ ι ⁻¹' B from hx),
              indicator_of_mem hx, ← hGxι]
            rfl
          · simp only [indicator_of_notMem (show x ∉ ι ⁻¹' B from hx),
              indicator_of_notMem hx]
      _ = ∫⁻ b, B.indicator Gx b ∂(ν.map ι) := (hemb.lintegral_map _).symm
      _ = ∫⁻ b in B, Gx b ∂(ν.map ι) := lintegral_indicator hB _
  have hvol : Γ.map ι = volume.withDensity Gx := by
    rw [hmap, hν, hι, map_greenKineticPoint, ← withDensity_indicator hslab, ← hGxs]
  refine ⟨hGxm, ?_, fun q => ?_⟩
  · rw [hvol, restrict_withDensity hQ]
  · have hnorm : eLpNorm Gx q (volume.restrict Q) =
        eLpNorm Gx q ((volume.restrict Q).restrict (elapsedSlab d σ₀ S)) := by
      conv_lhs => rw [hGxs]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hslab
    calc eLpNorm Gx q (volume.restrict Q)
        = eLpNorm Gx q ((volume.restrict Q).restrict (elapsedSlab d σ₀ S)) := hnorm
      _ ≤ eLpNorm Gx q (volume.restrict (elapsedSlab d σ₀ S)) :=
          eLpNorm_mono_measure _ (by
            rw [Measure.restrict_restrict hslab, inter_comm, ← Measure.restrict_restrict hQ]
            exact Measure.restrict_le_self)
      _ = eLpNorm Gx q (ν.map ι) := by rw [hν, hι, map_greenKineticPoint]
      _ = eLpNorm (Gx ∘ ι) q ν :=
          eLpNorm_map_measure hGxm.aestronglyMeasurable hemb.measurable.aemeasurable
      _ = eLpNorm G q ν := by rw [hGxι]
end

section
open MeasureTheory Set HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Green
open scoped ENNReal NNReal
/-- The case-W starting state `(v,z) = (V,X)` of a kinetic point `P = (σ,X,V)`. -/
def kineticStartState (d : ℕ) (P : KineticPoint d) :
    EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) P.time :=
  ⟨(P.velocity, P.position), by
    rw [evolutionStateSet, movingDomain_wholeSpace]
    exact ⟨mem_univ _, mem_univ _⟩⟩

/-- The remaining time `S_P = s₀ + R² - s` of a point `P = (s,X,v)` in a forward cylinder
with bottom time `s₀ = Z₀.time`. -/
def remainingTime (Z₀ P : KineticPoint d) (R : ℝ) : ℝ := Z₀.time + R ^ 2 - P.time

/-- Forward cylinders are open, hence measurable. -/
theorem measurableSet_forwardCylinder' (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    MeasurableSet (forwardCylinder Z₀ R hR) := by
  have ht : Continuous (@KineticPoint.time d) := continuous_time
  have hv : Continuous (@KineticPoint.velocity d) := continuous_velocity
  have hrel : Continuous (fun P : KineticPoint d => relativePosition Z₀ P) :=
    ((continuous_position.sub continuous_const).sub
      ((ht.sub continuous_const).smul continuous_const))
  exact ((isOpen_lt continuous_const ht).inter ((isOpen_lt ht continuous_const).inter
    (((isOpen_euclideanBall Z₀.velocity R).preimage hv).inter
      ((isOpen_euclideanBall (0 : Vec d) (R ^ 3)).preimage hrel)))).measurableSet

/-- Exponent algebra: with `q = p/(p-1)` and `p > 2d+1`, `S^{δ_q/q} ≤ (R²)^{δ_q/q} = R^{2-(4d+2)/p}`
for `0 ≤ S ≤ R²`. -/
theorem greenDelta_rpow_le {p S R : ℝ} (hp : 2 * (d : ℝ) + 1 < p) (hS : 0 ≤ S)
    (hSR : S ≤ R ^ 2) (hR : 0 < R) :
    S ^ ((1 - 2 * (d : ℝ) * (p / (p - 1) - 1)) / (p / (p - 1))) ≤
      R ^ (2 - (4 * (d : ℝ) + 2) / p) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have he : (1 - 2 * (d : ℝ) * (p / (p - 1) - 1)) / (p / (p - 1)) = (p - 1 - 2 * d) / p := by
    field_simp
    ring
  have h2 : 2 - (4 * (d : ℝ) + 2) / p = 2 * ((p - 1 - 2 * d) / p) := by
    field_simp
    ring
  have hnn : 0 ≤ (p - 1 - 2 * d) / p := div_nonneg (by linarith) hp0.le
  rw [he, h2, Real.rpow_mul hR.le]
  calc S ^ ((p - 1 - 2 * (d : ℝ)) / p) ≤ (R ^ 2) ^ ((p - 1 - 2 * (d : ℝ)) / p) :=
        Real.rpow_le_rpow hS hSR hnn
    _ = (R ^ (2 : ℝ)) ^ ((p - 1 - 2 * (d : ℝ)) / p) := by
        rw [Real.rpow_two]

/-- **Conditional Theorem 1.1.**  See the module docstring.  The premise `hbounds`
is the conclusion of Lemma 5.1 for all case-W coefficients and realizing `(S,K)`, with
structural constants `C_γ, c` fixed first; `C = greenConstant d (p/(p-1)) C_γ` depends only on
`d, λ, Λ, p`. -/
theorem green_density_bound_of_slabFourierBounds (hd : 1 ≤ d) (lam Lam p : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 2 * (d : ℝ) + 1 < p)
    (hbounds : ∃ (C : ℝ → ℝ≥0) (c : ℝ), ∀ (B : CoefficientField d),
      IsSectionTwoCoefficient lam Lam B →
      ∀ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
        (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))),
      RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d)) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K →
      ∀ (σ₀ : ℝ) (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
        [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)), IsGreenMeasure K σ₀ ⊤ μ Γ →
      ∀ T : ℝ, 0 < T → SlabFourierBounds d C c (μ univ) T Γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) (A : CoefficientField d),
        IsSmoothCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
      ∀ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
        (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))),
      RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d)) MeasurableSet.univ
        (zIndependentCoefficient (kineticReflectedCoefficient A)) (identityDrift d) S K →
      ∀ P ∈ forwardCylinder (kineticReflection P₀) R hR,
      ∀ ΓP : Measure (ElapsedTime (ENNReal.ofReal (remainingTime (kineticReflection P₀) P R)) ×
          EvolutionAmbientState d),
        IsGreenMeasure K P.time (ENNReal.ofReal (remainingTime (kineticReflection P₀) P R))
          (Measure.dirac (kineticStartState d P)) ΓP →
      ∃ G : KineticPoint d → ℝ≥0∞, Measurable G ∧
        (ΓP.map (greenKineticPoint d P.time)).restrict
            (forwardCylinder (kineticReflection P₀) R hR) =
          (volume.restrict (forwardCylinder (kineticReflection P₀) R hR)).withDensity G ∧
        eLpNorm G (ENNReal.ofReal (p / (p - 1)))
            (volume.restrict (forwardCylinder (kineticReflection P₀) R hR)) ≤
          ENNReal.ofReal (C * remainingTime (kineticReflection P₀) P R ^
            ((1 - 2 * (d : ℝ) * (p / (p - 1) - 1)) / (p / (p - 1)))) ∧
        C * remainingTime (kineticReflection P₀) P R ^
            ((1 - 2 * (d : ℝ) * (p / (p - 1) - 1)) / (p / (p - 1))) ≤
          C * R ^ (2 - (4 * (d : ℝ) + 2) / p) := by
  obtain ⟨Cγ, c, hb⟩ := hbounds
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq : 1 < p / (p - 1) := by
    rw [lt_div_iff₀ hp1]
    linarith
  have hqd : p / (p - 1) < 1 + 1 / (2 * (d : ℝ)) := by
    have h : p / (p - 1) = 1 + 1 / (p - 1) := by field_simp; ring
    rw [h]
    have : 1 / (p - 1) < 1 / (2 * (d : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  refine ⟨((greenConstant d (p / (p - 1)) Cγ : ℝ≥0) : ℝ), NNReal.coe_nonneg _, ?_⟩
  intro P₀ R hR A hsm hsymm hlo hhi S K hreal P hP ΓP hΓP
  have hP' := (mem_forwardCylinder_iff _ _ _ hR).1 hP
  have hSP : 0 < remainingTime (kineticReflection P₀) P R := by
    unfold remainingTime
    linarith [hP'.2.1]
  have hSR : remainingTime (kineticReflection P₀) P R < R ^ 2 := by
    unfold remainingTime
    linarith [hP'.1]
  have hset := (caseW_sourceSetting hlam hLam hsm hsymm hlo hhi).1
  let μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) P.time) :=
    Measure.dirac (kineticStartState d P)
  have hΓ := greenMeasure_spec K P.time ⊤ (by simp) μ
  have hbd := hb _ hset S K hreal P.time μ _ hΓ
  obtain ⟨G₀, hG₀m, hΓP', hnorm⟩ := green_density_of_slab_marginals Cγ c K P.time μ _ hΓ hbd
    hq hqd hSP ΓP hΓP
  obtain ⟨hGm, hGden, hGnorm⟩ := greenKineticPoint_density P.time _ ΓP G₀ hG₀m hΓP'
    (measurableSet_forwardCylinder' (kineticReflection P₀) R hR)
  refine ⟨_, hGm, hGden, ?_, ?_⟩
  · refine (hGnorm _).trans (hnorm.trans (le_of_eq ?_))
    have hμ : μ univ = 1 := measure_univ
    rw [hμ, mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    rfl
  · exact mul_le_mul_of_nonneg_left
      (greenDelta_rpow_le hp hSP.le hSR.le hR) (NNReal.coe_nonneg _)
end

section
open Set MeasureTheory
/-- The Section 2 coordinate permutation is continuous in the fixed kinetic topology. -/
theorem continuous_sectionTwoPoint (d : ℕ) : Continuous (sectionTwoPoint (d := d)) :=
  KineticPoint.continuous_mk continuous_time continuous_velocity continuous_position

/-- The Section 2 coordinate permutation is a homeomorphism with its own inverse. -/
def sectionTwoHomeomorph (d : ℕ) : KineticPoint d ≃ₜ KineticPoint d where
  toFun := sectionTwoPoint
  invFun := sectionTwoPoint
  left_inv := sectionTwoPoint_involutive
  right_inv := sectionTwoPoint_involutive
  continuous_toFun := continuous_sectionTwoPoint d
  continuous_invFun := continuous_sectionTwoPoint d

/-- Swapping position and velocity preserves compact support. -/
theorem hasCompactSupport_sectionTwoPoint {g : KineticPoint d → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (g ∘ sectionTwoPoint) :=
  hg.comp_homeomorph (sectionTwoHomeomorph d)

/-- A smooth test source remains smooth after the Section 2 permutation. -/
theorem contDiff_sectionTwoPoint_source {g : KineticPoint d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞)
      (fun z => g ((KineticPoint.equivProd d).symm z))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      (g ∘ sectionTwoPoint) ⟨q.1, q.2.1, q.2.2⟩) := by
  exact hg.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
end

section
open Parabolic Filter
open scoped Topology
/-- The total classical kinetic operator depends only on a neighbourhood of its point. -/
theorem forwardKineticOperator_eq_of_eventuallyEq
    (A : FullKineticCoefficient d) {u v : KineticPoint d → ℝ} {P : KineticPoint d}
    (h : u =ᶠ[𝓝 P] v) : forwardKineticOperator A u P = forwardKineticOperator A v P := by
  have ht : (fun t => u ⟨t, P.position, P.velocity⟩) =ᶠ[𝓝 P.time]
      (fun t => v ⟨t, P.position, P.velocity⟩) :=
    h.comp_tendsto (by
      simpa using (KineticPoint.continuous_mk continuous_id continuous_const
        continuous_const).continuousAt.tendsto (x := P.time))
  have hx : (fun x => u ⟨P.time, x, P.velocity⟩) =ᶠ[𝓝 P.position]
      (fun x => v ⟨P.time, x, P.velocity⟩) :=
    h.comp_tendsto (by
      simpa using (KineticPoint.continuous_mk continuous_const continuous_id
        continuous_const).continuousAt.tendsto (x := P.position))
  have hv : (fun w => u ⟨P.time, P.position, w⟩) =ᶠ[𝓝 P.velocity]
      (fun w => v ⟨P.time, P.position, w⟩) :=
    h.comp_tendsto (by
      simpa using (KineticPoint.continuous_mk continuous_const continuous_const
        continuous_id).continuousAt.tendsto (x := P.velocity))
  have hgrad : kineticPositionGradient u P = kineticPositionGradient v P := by
    ext i
    exact congrArg (fun L => L (basisVec i)) (hx.fderiv_eq (𝕜 := ℝ))
  have hvg : (fun w => classicalGradient (fun y => u ⟨P.time, P.position, y⟩) w)
      =ᶠ[𝓝 P.velocity]
      (fun w => classicalGradient (fun y => v ⟨P.time, P.position, y⟩) w) := by
    filter_upwards [hv.fderiv (𝕜 := ℝ)] with w hw
    ext i
    exact congrArg (fun L => L (basisVec i)) hw
  have hh : kineticVelocityHessian u P = kineticVelocityHessian v P := by
    ext i j
    exact congrArg (fun L => L (basisVec i) j) (hvg.fderiv_eq (𝕜 := ℝ))
  rw [forwardKineticOperator_apply, forwardKineticOperator_apply, hgrad, hh]
  have htime : kineticTimeDerivative u P = kineticTimeDerivative v P := ht.deriv_eq
  rw [htime]
end

section
open Set Evolution Parabolic
open scoped Topology
variable {d : ℕ}

/-- Joint smoothness in packed Euclidean coordinates supplies the full kinetic C112 API. -/
theorem isKineticC112On_of_contDiffOn {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hD : IsOpen D)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' D)) : IsKineticC112On u D := by
  let e := evolutionHomeomorph d
  let U := e ⁻¹' D
  let f := u ∘ e
  have hU := hD.preimage e.continuous
  have hx : ∀ p ∈ D, e.symm p ∈ U := fun p hp => by simpa [U] using hp
  have hs : ∀ x ∈ U, ContDiffAt ℝ 2 f x :=
    fun x hx => (hu.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hd : ∀ x ∈ U, DifferentiableAt ℝ f x :=
    fun x hx => (hs x hx).differentiableAt (by norm_num)
  have hj : ∀ v : EvolutionVec d,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x v) U :=
    fun v => (hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hjj : ∀ v w : EvolutionVec d,
      ContinuousOn (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x w) U :=
    fun v w => (((hj v).fderiv_of_isOpen (m := 0) hU (by simp)).clm_apply
      contDiffOn_const).continuousOn
  have hc : ContinuousOn e.symm D := e.symm.continuous.continuousOn
  have hm : MapsTo e.symm D U := hx
  have hslice : ∀ p ∈ D, IsSliceRegularAt u p := by
    intro p hp
    apply IsSliceRegularAt.of_contDiffAt
    have h := (hs (e.symm p) (hx p hp)).comp
      (p.time, p.position, p.velocity) (evolutionProdCLE d).symm.contDiff.contDiffAt
    have heq : (fun q => f ((evolutionProdCLE d).symm q)) = rawLift u := by
      funext q
      simp [f, e, evolutionHomeomorph, rawLift, KineticPoint.homeomorphProd,
        KineticPoint.isometryEquivProd, KineticPoint.equivProd]
      rfl
    change ContDiffAt ℝ 2 (fun q => f ((evolutionProdCLE d).symm q))
      (p.time, p.position, p.velocity) at h
    rw [heq] at h
    exact h
  refine ⟨?_, fun p hp => (hslice p hp).time,
    fun p hp => (hslice p hp).position.of_le (by norm_num),
    fun p hp => (hslice p hp).velocity, ?_, ?_, ?_, ?_⟩
  · simpa [f, e, Function.comp_def] using
      hu.continuousOn.comp hc hm
  · apply ((hj basisT).continuousOn.comp hc hm).congr
    intro p hp
    simpa [f, e] using kineticTimeDerivative_comp (hd _ (hx p hp))
  · apply continuousOn_pi.mpr
    intro i
    apply ((hj (basisV i)).continuousOn.comp hc hm).congr
    intro p hp
    simpa [f, e] using kineticPositionGradient_comp (hd _ (hx p hp)) i
  · apply continuousOn_pi.mpr
    intro i
    apply ((hj (basisZ i)).continuousOn.comp hc hm).congr
    intro p hp
    simpa [f, e] using kineticVelocityGradient_comp (hd _ (hx p hp)) i
  · apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    apply ((hjj (basisZ j) (basisZ i)).comp hc hm).congr
    intro p hp
    simpa [f, e] using kineticVelocityHessian_comp (hs _ (hx p hp)) i j
end

section
open MeasureTheory Set
open scoped ENNReal
/-- Localization to positive solution values commutes with source zero extension on Q. -/
theorem eLpNorm_localized_source_indicator {Q : Set (KineticPoint d)} (hQ : MeasurableSet Q)
    (f u : KineticPoint d → ℝ) (p : ℝ≥0∞) :
    eLpNorm ({P | 0 < u P}.indicator (fun P => max (Q.indicator f P) 0))
      p (volume.restrict Q) =
    eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0))
      p (volume.restrict Q) := by
  classical
  apply eLpNorm_congr_ae
  filter_upwards [source_indicator_ae_eq hQ f] with P hP
  by_cases hu : 0 < u P
  · simp only [mem_ofPred_eq, hu, indicator_of_mem, hP]
  · simp only [mem_ofPred_eq, hu, not_false_eq_true, indicator_of_notMem]
end

section
open Set MeasureTheory Parabolic
variable {d : ℕ}

/-- The reflected backward domain is literally the source forward cylinder. -/
theorem preimage_backwardCylinder_reflection (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    kineticReflection ⁻¹' backwardCylinder P₀ R =
      forwardCylinder (kineticReflection P₀) R hR := by
  rw [← kineticReflection_image_backwardCylinder P₀ R hR]
  ext P
  constructor
  · intro hP
    exact ⟨kineticReflection P, hP, kineticReflection_involutive P⟩
  · rintro ⟨q, hq, heq⟩
    have h := congrArg kineticReflection heq
    rw [kineticReflection_involutive q] at h
    change kineticReflection P ∈ backwardCylinder P₀ R
    rw [← h]
    exact hq

/-- Reflection preserves the restricted cylinder volumes, with no scale factor. -/
theorem measurePreserving_reflection_forward (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    MeasurePreserving (kineticReflection (d := d))
      (volume.restrict (forwardCylinder (kineticReflection P₀) R hR))
      (volume.restrict (backwardCylinder P₀ R)) := by
  have h := (measurePreserving_kineticReflection d).restrict_preimage_emb
    (kineticReflectionHomeomorph d).toMeasurableEquiv.measurableEmbedding
    (backwardCylinder P₀ R)
  rw [preimage_backwardCylinder_reflection P₀ R hR] at h
  exact h

/-- Reflection maps the closures used in the boundary-value estimate exactly. -/
theorem preimage_closure_backwardCylinder_reflection
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    kineticReflection ⁻¹' closure (backwardCylinder P₀ R) =
      closure (forwardCylinder (kineticReflection P₀) R hR) := by
  rw [← preimage_backwardCylinder_reflection P₀ R hR]
  exact (kineticReflectionHomeomorph d).preimage_closure _

/-- The reflected boundary supremum is the original kinetic boundary supremum. -/
theorem boundarySup_reflection (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (u : KineticPoint d → ℝ) :
    sSup ((fun P => max ((u ∘ kineticReflection) P) 0) ''
      exitBoundary (kineticReflection P₀) R hR) =
    sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) := by
  rw [← kineticReflection_image_kineticBoundary P₀ R hR, ← image_comp]
  congr 1
  congr 1
  funext P
  simp
  rw [kineticReflection_involutive P]
end

end HypoellipticAleksandrov.KineticAleksandrov.TheoremA
