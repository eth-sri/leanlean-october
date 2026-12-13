module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.BlockInterior
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.InnerCylinderReflectedRetraction
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
import Mathlib.MeasureTheory.Group.Prod

/-!
# Case W: the reflected time-velocity coefficient is in the whole-space setting (W)

Companion paper, proof of Theorem 1.1: for a smooth coefficient `A(t,v)` independent of position,
reflection gives the operator of case (W), with `z = X`, `B(s,v) = A(-s,v)`, `b(v) = v`, `D = ℝ^d`
and `m = L_b = 1`.

Carrier dictionary.  A kinetic point `(s,X,v)` is read as the Section 2 point `(σ,v,z) = (s,v,X)`
(the `position` field of a Section 2 point is the diffused coordinate `v`, its `velocity` field the
transported coordinate `z`, see `Operator.lean`): this is the coordinate swap `sectionTwoPoint`.

* `forwardKineticOperator_eq_lop_identity`: (6.3) equals (2.3) for `b = id`, `z = X`;
* `reflected_lop_identity`: with (6.4), `L̃ (u ∘ ℛ) = -(P_A u) ∘ ℛ`;
* `caseW_sourceSetting`: `SourceSetting λ Λ 1 1 ℝ^d Ã id`, i.e. the reflected coefficient and the
  identity drift satisfy all Section 2 setting premises of case (W) (this is the shared discharge
  object of Proposition 2.1);
* `kinetic_aleksandrov_caseW`: the conjunction of the above.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.TheoremA

open Set
open HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay
open scoped MatrixOrder ContDiff Matrix.Norms.Elementwise

section
variable {d : ℕ}

/-- A kinetic point `(s,X,v)` read as the Section 2 point `(σ,v,z) = (s,v,X)`. -/
def sectionTwoPoint (P : KineticPoint d) : KineticPoint d :=
  ⟨P.time, P.velocity, P.position⟩

/-- The coordinate swap is an involution. -/
theorem sectionTwoPoint_involutive :
    Function.Involutive (sectionTwoPoint (d := d)) := fun _ => rfl

/-- (6.3) is (2.3) with `z = X`, `b(v) = v` and the same time-velocity coefficient. -/
theorem forwardKineticOperator_eq_lop_identity B
    U P :
    forwardKineticOperator (ofTimeVelocityCoefficient B) U P =
      lop B (identityDrift d) (U ∘ sectionTwoPoint) (sectionTwoPoint P) := add_right_comm _ _ _

/-- Entrywise smoothness of the `z`-independent lift of a smooth time-velocity coefficient. -/
theorem isSmoothFullKineticCoefficient_zIndependent {B : CoefficientField d}
    (hB : IsSmoothCoefficient B) :
    IsSmoothFullKineticCoefficient (zIndependentCoefficient B) := fun i j => (contDiff_pi.1 ((contDiff_pi.1 (hB.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))) i)) j

/-- The reflected coefficient and the identity drift satisfy the setting (W) premises,
with `m = L_b = 1` and `D = ℝ^d`. -/
theorem caseW_sourceSetting {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {A} (hsm : IsSmoothCoefficient A) (hsymm : IsSymmetricCoefficient A)
    (hlo : HasLowerEllipticity lam A) (hhi : HasUpperEllipticity Lam A) :
    SourceSetting lam Lam 1 1 (wholeSpace d) (kineticReflectedCoefficient A)
      (identityDrift d) := by
  refine ⟨⟨hlam, hLam, isSmoothFullKineticCoefficient_zIndependent
      (isSmoothCoefficient_kineticReflectedCoefficient A hsm),
    isSymmetricCoefficient_kineticReflectedCoefficient A hsymm,
    fun s ↦ hlo (-s), fun s ↦ hhi (-s)⟩,
    identityDrift_smooth d, one_pos, le_rfl, identityDrift_bounds d,
    Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

end

open MeasureTheory
open scoped ENNReal

/-!
# Writing a Green measure in absolute time on kinetic space

The Green measure `Γ_μ^S` of (2.6) lives on `ElapsedTime S × (ℝ^d × ℝ^d)` with
coordinates `(τ,(w,z))`, elapsed time `τ`, velocity `w` and transported coordinate `z = X`.
Started at time `σ₀` it is written in absolute time on kinetic points by
`greenKineticPoint d σ₀ (τ,(w,z)) = (σ₀ + τ, z, w)`.  This module proves that this map is a
measurable embedding which pushes `elapsedVolume S ⊗ Leb` to Lebesgue measure restricted to the
slab `σ₀ < t < σ₀ + S`, and transports densities and `L^q` norms to Lebesgue measure of kinetic
space restricted to any measurable subset of the slab.
-/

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

theorem absoluteTimeEquiv_apply σ₀ q :
    absoluteTimeEquiv d σ₀ q = ⟨σ₀ + q.1, q.2.2, q.2.1⟩ := rfl

/-- The absolute-time coordinate change preserves Lebesgue measure. -/
theorem measurePreserving_absoluteTimeEquiv σ₀ :
    MeasurePreserving (absoluteTimeEquiv d σ₀) volume volume := by
  exact ((KineticPoint.measurePreserving_equivProd d).symm
    ((KineticPoint.homeomorphProd d).toMeasurableEquiv)).comp ((measurePreserving_add_left volume σ₀).prod Measure.measurePreserving_swap)

theorem greenKineticPoint_eq σ₀ S :
    greenKineticPoint d σ₀ =
      absoluteTimeEquiv d σ₀ ∘ Prod.map (Subtype.val : ElapsedTime S → ℝ) id := rfl

/-- Absolute-time writing is a measurable embedding. -/
theorem measurableEmbedding_greenKineticPoint σ₀ S :
    MeasurableEmbedding (greenKineticPoint d σ₀ (S := S)) :=
      (absoluteTimeEquiv d σ₀).measurableEmbedding.comp
        ((MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime S)).prodMap
          MeasurableEmbedding.id)

/-- Elapsed-time Lebesgue measure times Lebesgue measure is pushed to the slab Lebesgue measure. -/
theorem map_greenKineticPoint σ₀ S :
    ((elapsedVolume S).prod volume).map
        (greenKineticPoint d σ₀) = volume.restrict (elapsedSlab d σ₀ S) := by
  have h1 : ((elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d))).map
      (Prod.map Subtype.val
        id) =
      (volume : Measure (ℝ × EvolutionAmbientState d)).restrict
        ({τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < S} ×ˢ univ) := by
    have h := Measure.map_prod_map (elapsedVolume S)
      (volume : Measure (EvolutionAmbientState d)) measurable_subtype_coe
      measurable_id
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
  rw [greenKineticPoint_eq, ← Measure.map_map (absoluteTimeEquiv d σ₀).measurable
    (measurable_subtype_coe.prodMap measurable_id), h1,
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

end

/-- Transport of a Green density and its `L^q` norm to Lebesgue measure on kinetic space.

If `Γ = (elapsedVolume S ⊗ Leb).withDensity G`, then on every measurable `Q` the absolute-time
pushforward of `Γ`, restricted to `Q`, has the density `extend ι G 0` (zero off the slab) with
respect to Lebesgue measure restricted to `Q`, and its `L^q(Q)` norm is at most that of `G`. -/
theorem greenKineticPoint_density {d} σ₀ S
    (Γ : Measure (ElapsedTime S × EvolutionAmbientState d))
    G (hG : Measurable G)
    (hΓ : Γ = ((elapsedVolume S).prod volume).withDensity G)
    {Q} (hQ : MeasurableSet Q) :
    Measurable (Function.extend (greenKineticPoint d σ₀) G 0) ∧
      (Γ.map (greenKineticPoint d σ₀)).restrict Q =
        (volume.restrict Q).withDensity
          (Function.extend (greenKineticPoint d σ₀) G 0) ∧
      ∀ q, eLpNorm (Function.extend (greenKineticPoint d σ₀) G 0) q
          (volume.restrict Q) ≤
        eLpNorm G q ((elapsedVolume S).prod volume) := by
  set ν := (elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d)) with hν
  set ι := greenKineticPoint d σ₀ (S := S) with hι
  have hemb := measurableEmbedding_greenKineticPoint d σ₀ S
  set Gx := Function.extend ι G 0 with hGx
  have hGxm : Measurable Gx := hemb.measurable_extend hG measurable_const
  have hGxι : Gx ∘ ι = G := by
    funext x
    exact hemb.injective.extend_apply G 0 x
  have hslab : MeasurableSet (elapsedSlab d σ₀ S) := by
    have ht : Measurable (@KineticPoint.time d) := continuous_time.measurable
    exact (measurableSet_lt measurable_const ht).inter
      ((ENNReal.measurable_ofReal.comp (ht.sub_const σ₀)) measurableSet_Iio)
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
          · simp [indicator_of_notMem (show x ∉ ι ⁻¹' B from hx), indicator_of_notMem hx]
      _ = ∫⁻ b, B.indicator Gx b ∂ν.map ι := (hemb.lintegral_map _).symm
      _ = ∫⁻ b in B, Gx b ∂ν.map ι := lintegral_indicator hB _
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

/-! # Continuous and measurable coordinates for whole-space source potentials -/

/-- The Section 2 coordinate permutation is continuous in the fixed kinetic topology. -/
theorem continuous_sectionTwoPoint d : Continuous (sectionTwoPoint (d := d)) :=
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
theorem hasCompactSupport_sectionTwoPoint {d : ℕ} {g : KineticPoint d → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (g ∘ sectionTwoPoint) :=
  hg.comp_homeomorph (sectionTwoHomeomorph d)

/-! # Measurable zero extension of a cylinder source -/

section
variable {d : ℕ} {Q : Set (KineticPoint d)} (hQ : MeasurableSet Q) (f : KineticPoint d → ℝ)
include hQ

/-- Subtype measurability yields a globally measurable zero extension. -/
theorem measurable_source_indicator
    (hf : Measurable (fun P : Q => f P)) : Measurable (Q.indicator f) := by
  classical
  apply measurable_of_restrict_of_restrict_compl hQ
  · have heq : Q.domRestrict (Q.indicator f) = fun P : Q => f P := by
      funext P
      simp
    rw [heq]
    exact hf
  · have heq : Qᶜ.domRestrict (Q.indicator f) = fun _ => (0 : ℝ) := by
      funext P
      exact Set.indicator_of_notMem P.property f
    rw [heq]
    exact measurable_const

/-- Zero extension agrees with the original source almost everywhere on its cylinder. -/
theorem source_indicator_ae_eq :
    Q.indicator f =ᵐ[volume.restrict Q] f := by
  filter_upwards [ae_restrict_mem hQ] with P hP
  exact Set.indicator_of_mem hP f

/-- The positive source norm is unchanged by the measurable zero extension. -/
theorem eLpNorm_positive_source_indicator p :
    eLpNorm (fun P => max (Q.indicator f P) 0) p (volume.restrict Q) =
      eLpNorm (fun P => max (f P) 0) p (volume.restrict Q) := by
  apply eLpNorm_congr_ae
  filter_upwards [source_indicator_ae_eq hQ f] with P hP
  rw [hP]

end

/-! # Localized source norms under zero extension -/

/-- Localization to positive solution values commutes with source zero extension on Q. -/
theorem eLpNorm_localized_source_indicator
    {d} {Q} (hQ : MeasurableSet Q)
    (f u : KineticPoint d → ℝ) p :
    eLpNorm ({P | 0 < u P}.indicator (fun P => max (Q.indicator f P) 0))
      p (volume.restrict Q) =
    eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0))
      p (volume.restrict Q) := by
  classical
  apply eLpNorm_congr_ae
  filter_upwards [source_indicator_ae_eq hQ f] with P hP
  by_cases hu : 0 < u P
  · simp [hu, hP]
  · simp [hu]

end HypoellipticAleksandrov.KineticAleksandrov.TheoremA
