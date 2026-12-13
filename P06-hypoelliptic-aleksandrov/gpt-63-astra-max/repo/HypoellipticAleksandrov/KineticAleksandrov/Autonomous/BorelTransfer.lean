module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BelowFourBandStatement
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimate
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateSource

/-! # Autonomous scalar mollification in position and velocity

Pointwise ellipticity is preserved without an exceptional-set replacement.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory Filter ContinuousLinearMap
open scoped Convolution Topology

/-- Shrinking normalized scalar bumps with fixed inner-to-outer radius ratio. -/
def scalarBorelBump (j : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨(1 / ((j : ℝ) + 1)) / 2, 1 / ((j : ℝ) + 1), by positivity,
    half_lt_self (by positivity)⟩

/-- Mollification in the two physical scalar coordinates. -/
def scalarBorelConvolution (φ : ContDiffBump (0 : ℝ × ℝ))
    (a : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x v => (φ.normed volume ⋆[lsmul ℝ ℝ, volume] Function.uncurry a) (x, v)

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (a : ℝ → ℝ → ℝ) (ha : Measurable (Function.uncurry a))
  (hb : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam)
include hlam ha hb

/-- Bounded Borel scalar coefficients are locally integrable. -/
theorem scalar_borel_locallyIntegrable :
    LocallyIntegrable (Function.uncurry a) volume := by
  apply (locallyIntegrable_const Lam).mono ha.aestronglyMeasurable
  filter_upwards with z
  dsimp only [Function.uncurry]
  rw [Real.norm_of_nonneg (hlam.le.trans (hb z.1 z.2).1),
    Real.norm_of_nonneg (hlam.le.trans (hb z.1 z.2).1 |>.trans (hb z.1 z.2).2)]
  exact (hb z.1 z.2).2

end

/-- Tonelli lifts position-velocity null sets to physical spacetime. -/
theorem scalar_borel_phase_ae_lift {p : (ℝ × ℝ) → Prop}
    (hp : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ P ∂(volume : Measure Point), p (P.position 0, P.velocity 0) := by
  have hpv := (PDE.volumePreserving_vecOneEquivReal.prod PDE.volumePreserving_vecOneEquivReal).quasiMeasurePreserving.ae hp
  have hproj : Measure.QuasiMeasurePreserving
      (Prod.snd : ℝ × (PDE.Vec 1 × PDE.Vec 1) → PDE.Vec 1 × PDE.Vec 1) volume volume :=
    Measure.quasiMeasurePreserving_snd
  exact (KineticPoint.measurePreserving_equivProd 1).quasiMeasurePreserving.ae (hproj.ae hpv)

open HypoellipticAleksandrov.Parabolic
open scoped ENNReal

/-! # The autonomous scalar coefficient defect on a fixed compact inner cylinder -/

/-- The literal scalar Hessian contraction defect; the classical solution stays fixed. -/
def scalarBorelError (C a : ℝ → ℝ → ℝ) (H : Point → ℝ) (P : Point) : ℝ :=
  |(C (P.position 0) (P.velocity 0) - a (P.position 0) (P.velocity 0)) * H P|

/-- Scalar ellipticity bounds the contraction defect without differentiating coefficients. -/
theorem scalar_borel_error_bound {lam Lam : ℝ} (hlam : 0 < lam)
    {C a} (hC : ∀ x v, lam ≤ C x v ∧ C x v ≤ Lam)
    (ha : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) H P :
    scalarBorelError C a H P ≤ 2 * Lam * |H P| := by
  change |(C (P.position 0) (P.velocity 0) - a (P.position 0) (P.velocity 0)) * H P| ≤ _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hl := hC (P.position 0) (P.velocity 0)
  have hr := ha (P.position 0) (P.velocity 0)
  apply abs_le.mpr
  constructor <;> linarith

/-! # Passing the coefficient limit on a fixed compact inner cylinder -/

/-- The coefficient limit preserves the complete source estimate on a fixed inner cylinder. -/
theorem scalar_borel_smooth_inner_limit lam Lam (hlam : 0 < lam) (_hLam : lam ≤ Lam)
    p (hp : 1 ≤ p) (alpha C₀ : ℝ) localised
    (hsmooth : ∀ a,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a) →
      (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (P₀ : Point) R, 0 < R → ∀ u f : Point → ℝ,
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) → Measurable f →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R), autonomousScalarOperator a u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
        sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + C₀ * R ^ alpha *
        (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
          (volume.restrict (backwardCylinder P₀ R))).toReal)
    a (ha : Measurable (Function.uncurry a))
    (hb : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam)
    (C : ℕ → ℝ → ℝ → ℝ)
    (hC : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (C j)) ∧
      ∀ x v, lam ≤ C j x v ∧ C j x v ≤ Lam)
    (hc : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      Tendsto (fun j => C j z.1 z.2) atTop (𝓝 (a z.1 z.2)))
    {D : Set (Point)} (u f : Point → ℝ) (hreg : IsKineticC112On u D)
    (P₁ : Point) r (hr : 0 < r)
    (hK : IsCompact (closure (backwardCylinder P₁ r)))
    (hKD : closure (backwardCylinder P₁ r) ⊆ D) (hf : Measurable f)
    (hLp : MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₁ r)))
    (hsub : ∀ᵐ P ∂(volume.restrict (backwardCylinder P₁ r)),
      autonomousScalarOperator a u P ≤ f P) :
    ∀ P ∈ closure (backwardCylinder P₁ r), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₁ r) + C₀ * r ^ alpha *
      (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₁ r))).toReal := by
  classical
  let Q := backwardCylinder P₁ r
  let K := closure Q
  let H := fun P => kineticVelocityHessian u P 0 0
  have hH :=
    (continuous_apply 0).comp_continuousOn
      ((continuous_apply 0).comp_continuousOn
        (hreg.continuousOn_kineticVelocityHessian.mono hKD))
  let Hext := K.indicator H
  let e := fun j => scalarBorelError (C j) a Hext
  have he0 j P : 0 ≤ e j P := abs_nonneg _
  have hQ := isOpen_backwardCylinder P₁ r hr
  have hQK : Q ⊆ K := subset_closure
  have hregQ := comparison_regular_mono hreg (hQK.trans hKD)
  have hproj : Measurable (fun P : Point => (P.position 0, P.velocity 0)) :=
    (((continuous_apply 0).comp continuous_position).prodMk
      ((continuous_apply 0).comp continuous_velocity)).measurable
  have hem j : Measurable (e j) :=
    continuous_abs.measurable.comp
      ((((hC j).1.continuous.measurable.comp hproj).sub (ha.comp hproj)).mul
        (hH.measurable_piecewise continuousOn_const hK.measurableSet))
  have heq j : e j =ᵐ[volume.restrict K] scalarBorelError (C j) a H := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with P hP
    simp [e, scalarBorelError, Hext, indicator_of_mem hP]
  have : IsFiniteMeasureOnCompacts (volume : Measure Point) :=
    Measure.IsFiniteMeasureOnCompacts.map
      volume (KineticPoint.homeomorphProd 1).symm
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hproj : Measurable (fun P : Point => (P.position 0, P.velocity 0)) :=
    (((continuous_apply 0).comp continuous_position).prodMk
      ((continuous_apply 0).comp continuous_velocity)).measurable
  have hHm : AEStronglyMeasurable H (volume.restrict K) :=
    hH.aestronglyMeasurable hK.measurableSet
  have hm j : AEStronglyMeasurable (scalarBorelError (C j) a H) (volume.restrict K) :=
    continuous_abs.comp_aestronglyMeasurable
      ((((hC j).1.continuous.measurable.comp hproj).aestronglyMeasurable.restrict.sub
        (ha.comp hproj).aestronglyMeasurable.restrict).mul hHm)
  have hbounds j := scalar_borel_error_bound hlam (hC j).2 hb H
  obtain ⟨B, hB⟩ := hK.bddAbove_image hH.abs
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hHM P (hP : P ∈ K) : |H P| ≤ M :=
    (hB (mem_image_of_mem _ hP)).trans (le_max_left _ _)
  have hLam0 := hlam.le.trans (hb 0 0).1 |>.trans (hb 0 0).2
  have hbound j : ∀ᵐ P ∂(volume.restrict K), scalarBorelError (C j) a H P ≤
      2 * Lam * M := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with P hP
    exact (hbounds j P).trans (mul_le_mul_of_nonneg_left (hHM P hP) (by positivity))
  have hmraw : ∀ j, MemLp (scalarBorelError (C j) a H) (ENNReal.ofReal p) (volume.restrict K) := by
    intro j
    apply (memLp_const (2 * Lam * M)).of_le (hm j)
    filter_upwards [hbound j] with P hP
    simpa only [scalarBorelError, Real.norm_eq_abs, abs_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Lam * M)] using hP
  have htraw := borel_bounded_error_norm_tendsto (volume.restrict K) (lt_of_lt_of_le zero_lt_one hp)
    (by positivity) (fun j => scalarBorelError (C j) a H) hm
    (fun j => Filter.Eventually.of_forall fun P => abs_nonneg _) hbound (by
      filter_upwards [ae_restrict_of_ae (scalar_borel_phase_ae_lift hc)] with P hP
      simpa [scalarBorelError] using
        (((hP.sub_const (a (P.position 0) (P.velocity 0))).mul_const (H P)).abs))
  have hmK j :=
    (hmraw j).ae_eq (heq j).symm
  have hμ := Measure.restrict_mono_set volume hQK
  have hme j := (hmK j).mono_measure hμ
  have hte : Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p)
      (volume.restrict Q)).toReal) atTop (𝓝 0) := by
    have htK : Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p)
        (volume.restrict K)).toReal) atTop (𝓝 0) := by
      simpa only [eLpNorm_congr_ae (heq _)] using htraw
    apply squeeze_zero (fun j => ENNReal.toReal_nonneg) _ htK
    intro j
    exact ENNReal.toReal_mono (hmK j).eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)
  let F := borelSource localised u f
  let G := fun j => borelSource localised u (f + e j)
  have hpert j := by
    apply (hLp.add (hme j)).of_le ((hf.add (hem j)).sup measurable_const).aestronglyMeasurable
    filter_upwards with P
    change ‖max (f P + e j P) 0‖ ≤ ‖max (f P) 0 + e j P‖
    simp only [Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (add_nonneg (le_max_right _ _) (he0 j P))]
    bound
  have hGp j := borelSource_memLp hQ localised u (f + e j) hregQ.continuousOn (hpert j)
  have htG := borel_source_norm_tendsto hp F G e
    (borelSource_memLp hQ localised u f hregQ.continuousOn hLp) hme
    (fun j => (hGp j).aestronglyMeasurable)
    (Filter.Eventually.of_forall (borelSource_nonneg localised u f))
    (fun j => Filter.Eventually.of_forall (borelSource_nonneg localised u (f + e j)))
    (fun j => Filter.Eventually.of_forall (he0 j))
    (fun j => Filter.Eventually.of_forall fun P => borelSource_error_le localised u f P (he0 j P))
    hte
  have hineq j : ∀ P ∈ K, u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₁ r) +
      C₀ * r ^ alpha * (eLpNorm (G j) (ENNReal.ofReal p) (volume.restrict Q)).toReal := by
    apply hsmooth (C j) (hC j).1 (hC j).2
      P₁ r hr u (f + e j) (hreg.continuousOn.mono hKD) hregQ (hf.add (hem j)) (hpert j)
    filter_upwards [hsub,ae_restrict_mem hQ.measurableSet] with P hsubP hP
    have heP : e j P = scalarBorelError (C j) a H P := by
      simp [e, scalarBorelError, Hext, indicator_of_mem (hQK hP)]
    have hab := neg_le_abs ((C j (P.position 0) (P.velocity 0) -
      a (P.position 0) (P.velocity 0)) * H P)
    dsimp only [scalarBorelError, H] at heP
    change _ ≤ f P + e j P
    rw [heP]
    linarith only [(show autonomousScalarOperator (C j) u P - autonomousScalarOperator a u P = -((C j) (P.position 0) (P.velocity 0) - a (P.position 0) (P.velocity 0)) * kineticVelocityHessian u P 0 0 from by
        unfold autonomousScalarOperator
        ring), hsubP, hab]
  intro P hP
  exact ge_of_tendsto
    (tendsto_const_nhds.add (tendsto_const_nhds.mul htG))
    (Filter.Eventually.of_forall fun j => hineq j P hP)

/-! # The source smooth-to-Borel passage for autonomous scalar coefficient class (b) -/

/-- Source lemma `l:borel#autonomous`, class (b), with C₀ fixed before all coefficient and
  solution data. -/
theorem autonomous_abp_smooth_to_borel
    lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam)
    p (hp : 1 ≤ p) (alpha C₀ : ℝ) localised
    (hsmoothEstimate :
      ∀ a,
        ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a) →
        (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
        ∀ (P₀ : Point) R, 0 < R →
        ∀ u f : Point → ℝ,
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        IsKineticC112On u (backwardCylinder P₀ R) →
        Measurable f → MemLp (fun P => max (f P) 0)
          (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)) →
        (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          autonomousScalarOperator a u P ≤ f P) →
        ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
          sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C₀ * R ^ alpha * (eLpNorm (borelSource localised u f)
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal)
    a (ha : Measurable (Function.uncurry a))
    (hb : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam)
    (P₀ : Point) R (hR : 0 < R)
    (u f : Point → ℝ)
    (hcont : ContinuousOn u (closure (backwardCylinder P₀ R)))
    (hreg : IsKineticC112On u (backwardCylinder P₀ R))
    (hf : Measurable f) (hLp : MemLp (fun P => max (f P) 0)
      (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)))
    (hsub : ∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
      autonomousScalarOperator a u P ≤ f P) :
    ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + C₀ * R ^ alpha *
      (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C,hC,hc⟩ :
    ∃ C : ℕ → ℝ → ℝ → ℝ,
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (C j)) ∧
      ∀ x v, lam ≤ C j x v ∧ C j x v ≤ Lam) ∧
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      Tendsto (C · z.1 z.2) atTop (𝓝 (a z.1 z.2)) := by
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure volume volume
    refine ⟨fun j => scalarBorelConvolution (scalarBorelBump j) a, fun j => by
        let φ := scalarBorelBump j
        have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
          Measure.prod.instIsAddHaarMeasure volume volume
        have hloc := scalar_borel_locallyIntegrable hlam a ha hb
        refine ⟨φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
          φ.contDiff_normed hloc, ?_⟩
        intro x v
        have hi := φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) (φ.continuous_normed (μ := volume)) hloc (x, v)
        have hl := integral_mono ((φ.integrable_normed (μ := volume)).smul_const lam) hi
          (fun y => mul_le_mul_of_nonneg_left (hb ((x, v) - y).1 ((x, v) - y).2).1
            (φ.nonneg_normed y))
        have hu := integral_mono hi ((φ.integrable_normed (μ := volume)).smul_const Lam)
          (fun y => mul_le_mul_of_nonneg_left (hb ((x, v) - y).1 ((x, v) - y).2).2
            (φ.nonneg_normed y))
        simpa [scalarBorelConvolution, convolution, lsmul_apply, smul_eq_mul, integral_mul_const,
          φ.integral_normed, one_mul] using And.intro hl hu, ?_⟩
    have hratio : ∀ᶠ j in atTop, (scalarBorelBump j).rOut ≤ 2 * (scalarBorelBump j).rIn := by
      filter_upwards with j
      dsimp [scalarBorelBump]
      linarith
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      tendsto_one_div_add_atTop_nhds_zero_nat hratio
      (scalar_borel_locallyIntegrable hlam a ha hb)
  apply borel_boundary_limit p hp alpha C₀ localised P₀ R hR u f hcont hLp
  intro n P hP
  have hk := isCompact_closure_reflected_innerCylinder P₀ R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2
  have hKD := closure_reflected_innerCylinder_subset P₀ R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2
  rw [kineticReflection_image_innerCylinder] at hk hKD
  have hμ := Measure.restrict_mono_set volume (subset_closure.trans hKD)
  exact scalar_borel_smooth_inner_limit lam Lam hlam hLam p hp alpha C₀ localised hsmoothEstimate
    a ha hb C hC hc u f hreg (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)
    (borelInnerRadius_pos R hR n) hk hKD hf (hLp.mono_measure hμ)
    (hsub.filter_mono (ae_mono hμ)) P hP

open HypoellipticAleksandrov Parabolic Topology
open SectionTwo TheoremA Evolution

/-! # Canonical cylinder restrictions of autonomous strip source potentials -/

section
variable {lam Lam : ℝ}

/-- The actual strip Green measure restricted to the observation cylinder.
The zero value outside the cylinder is immaterial to all interior assertions. -/
def autonomousCylinderGreen (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (Z₀ : Point) (R : ℝ) (hR : 0 < R)
    (P : Point) : Measure Point := by
  classical
  exact
  if hP : P ∈ forwardCylinder Z₀ R hR then
    (stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
      (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
        (forwardCylinder Z₀ R hR)
  else 0

/-- Compact cylinder sources have the exact ABP potential regularity and equation. -/
theorem autonomous_cylinder_green_potentials hlam hLam
    (A : SmoothAutonomous lam Lam) (Z₀ : Point) R hR
    (g : Point → ℝ)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun z => g ((KineticPoint.equivProd 1).symm z)))
    (hgc : HasCompactSupport g) (hgQ : tsupport g ⊆ forwardCylinder Z₀ R hR)
    (hg0 : ∀ P, 0 ≤ g P) :
    IsKineticC112On (fun P => ∫ z, g z ∂autonomousCylinderGreen hlam hLam A
        Z₀ R hR P) (forwardCylinder Z₀ R hR) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        0 ≤ ∫ z, g z ∂autonomousCylinderGreen hlam hLam A Z₀ R hR P) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        forwardKineticOperator (autonomousCoefficient A.a)
          (fun P => ∫ z, g z ∂autonomousCylinderGreen hlam hLam A Z₀ R hR P)
          P = -g P) := by
  classical
  let Q := forwardCylinder Z₀ R hR
  let H := capacityCylinderInterval Z₀ R hR
  let T := Z₀.time + R ^ 2
  let E := stripEvolution hlam hLam A H
  have hE := stripEvolution_spec hlam hLam A H
  let f : exitProbeSubmodule :=
    ⟨g ∘ reconstructionPhysicalHomeomorph, by
      convert hgs.comp ((evolutionProdCLE 1).contDiff.comp nestedSwapPacked_contDiff) using 1
      funext x
      apply congrArg g
      exact (nestedSwapPacked_physical x).symm,
      hgc.comp_homeomorph reconstructionPhysicalHomeomorph⟩
  have hf : exitProbePhysical f = g := by
    funext P
    change g (reconstructionPhysicalHomeomorph
      (reconstructionPhysicalHomeomorph.symm P)) = g P
    rw [Homeomorph.apply_symm_apply]
  have hs : tsupport (exitProbePhysical f) ⊆ {P | P.time < T ∧ P.velocity 0 ∈ H.carrier} := by
    rw [hf]
    intro P hP
    exact ⟨WithTop.coe_lt_coe.mp (capacityCylinderPole Z₀ P R hR (hgQ hP)).2.1,
      (capacityCylinderPole Z₀ P R hR (hgQ hP)).2.2⟩
  let V := nestedSourcePotential H E T f
  let F := fun P => ∫ z, g z ∂autonomousCylinderGreen hlam hLam A Z₀ R hR P
  have heq : ∀ P ∈ Q, F P = V P := by
    intro P hP
    have hi := by
      funext z
      by_cases hz : z ∈ Q
      · exact indicator_of_mem hz g
      · rw [indicator_of_notMem hz]
        symm
        by_contra hgz
        exact hz (hgQ (subset_closure hgz))
    dsimp [F, autonomousCylinderGreen]
    rw [dite_eq_left hP,
      ← integral_indicator (isOpen_forwardCylinder Z₀ R hR).measurableSet, hi]
    have hr := nestedSourcePotential_eq_green A H E T f
      (capacityCylinderPole Z₀ P R hR hP)
    rw [hf] at hr
    exact hr.symm
  obtain ⟨-, -, hsm, -, -, -, -, -, -⟩ :=
    kinetic_duhamel (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T (exitProbePhysical f ∘ sectionTwoPoint) (fun P => hg0 _)
      (nested_native_probe_raw_smooth f) ((exitProbePhysical_continuous_compact f).2.comp_homeomorph
        (sectionTwoHomeomorph 1)) (nested_native_probe_source_support H T f hs)
  have hmap : MapsTo (evolutionHomeomorph 1) (evolutionHomeomorph 1 ⁻¹' Q)
      (sectionTwoPoint ⁻¹' evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) := by
    intro x hx
    exact (nested_mem_native_past H T _).mpr
      ⟨WithTop.coe_lt_coe.mp (capacityCylinderPole Z₀ _ R hR hx).2.1,
        (capacityCylinderPole Z₀ _ R hR hx).2.2⟩
  have hF := ((nested_physical_contDiffOn hsm).mono (fun _ hx => hmap hx)).congr (fun x ↦ heq _)
  obtain ⟨-, -, hop⟩ := nestedSourcePotential_regular_source hlam hLam A H E hE T f
    (fun P => hg0 _) hs
  refine ⟨isKineticC112On_of_contDiffOn (isOpen_forwardCylinder Z₀ R hR) hF,
    fun P _ => integral_nonneg hg0, ?_⟩
  intro P hP
  have hn : F =ᶠ[𝓝 P] V := by
    filter_upwards [(isOpen_forwardCylinder Z₀ R hR).mem_nhds hP] with z hz
    exact heq z hz
  rw [forwardKineticOperator_eq_of_eventuallyEq _ hn, forwardOperator_autonomous]
  rw [hop P (WithTop.coe_lt_coe.mp (capacityCylinderPole Z₀ P R hR hP).2.1)
    (capacityCylinderPole Z₀ P R hR hP).2.2, hf]

end

open scoped MatrixOrder Matrix.Norms.Elementwise

/-! # The forward autonomous ABP estimate conditional on improved cylinder density -/

/-- The uniform smooth forward estimate uses no additional analytic hypothesis beyond
the exact improved density statement. -/
theorem forward_autonomous_abp_of_below_four_density
    (hdensity : BelowFourDensityStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) p
    (hp : criticalP ⟨Lam / lam, (le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)⟩ < p) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (Z₀ : Point) R hR (u g : Point → ℝ),
      ContinuousOn u (closure (forwardCylinder Z₀ R hR)) →
      IsKineticC112On u (forwardCylinder Z₀ R hR) →
      (∀ P ∈ forwardCylinder Z₀ R hR, 0 ≤ g P) →
      MemLp g (ENNReal.ofReal p) (volume.restrict (forwardCylinder Z₀ R hR)) →
      (∀ᵐ P ∂volume.restrict (forwardCylinder Z₀ R hR),
        -g P ≤ forwardScalarOperator A.a u P) →
      ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤
        sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) +
          C * R ^ (2 - 6 / p) *
            (eLpNorm ({P | 0 < u P}.indicator g) (ENNReal.ofReal p)
              (volume.restrict (forwardCylinder Z₀ R hR))).toReal := by
  obtain ⟨alpha, ha, ha1, -, hq, hqa⟩ :
    ∃ alpha,
    bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
      (by bound)) - 2 < alpha ∧
    alpha < 1 ∧ alpha < p - 3 ∧
    1 < p / (p - 1) ∧ p / (p - 1) < (4 - (1 - alpha)) / (3 - (1 - alpha)) := by
    let ratio : {r : ℝ // 1 ≤ r} :=
      ⟨Lam / lam, (le_div_iff₀ hlam).2 (by simpa using hLam)⟩
    have hb := bellmanAdjointExponent_range ratio.1 ratio.2
    have hp' : 1 + bellmanAdjointExponent ratio.1 ratio.2 < p := hp
    have hinterval : bellmanAdjointExponent ratio.1 ratio.2 - 2 < min 1 (p - 3) :=
      lt_min (by linarith only [hb.2]) (by linarith only [hp'])
    obtain ⟨alpha, ha, hupper⟩ := exists_between hinterval
    have hap := (lt_min_iff.mp hupper).2
    have hapos : 0 < alpha := by linarith only [hb.1, ha]
    have hpm : 0 < p - 1 := by linarith
    refine ⟨alpha, ha, (lt_min_iff.mp hupper).1, hap, ?_, ?_⟩
    · bound
    · apply (div_lt_div_iff₀ hpm (by linarith only [hapos])).2
      nlinarith only [hap]
  obtain ⟨C, hC, hden⟩ := hdensity lam Lam hlam hLam alpha (p / (p - 1))
    ⟨ha, ha1⟩ ⟨hq, hqa⟩
  have hid : p / (p - 1) / (p / (p - 1) - 1) = p ∧ 6 / (p / (p - 1)) - 4 = 2 - 6 / p := by
    grind
  refine ⟨C, hC, ?_⟩
  intro A Z₀ R hR u g hcont hreg hg0 hLp hsub
  have hb := kinetic_abp_abstract_of_continuous Z₀ R hR (autonomousCoefficient A.a)
    (by
      apply continuousOn_pi.mpr
      intro i
      apply continuousOn_pi.mpr
      intro j
      exact (A.smooth.continuous.comp
        (((continuous_apply 0).comp continuous_position).prodMk
          ((continuous_apply 0).comp continuous_velocity))).continuousOn) (by
      intro P _
      have heq : autonomousCoefficient A.a P.time P.position P.velocity =
          A.a (P.position 0) (P.velocity 0) • (1 : PDE.Mat 1) := by
        ext i j
        fin_cases i
        fin_cases j
        simp [autonomousCoefficient]
      rw [heq]
      exact Matrix.PosSemidef.smul Matrix.PosSemidef.one
        (hlam.le.trans (A.bounds _ _).1)) (p / (p - 1)) hq (C * R ^ (2 - 6 / p))
    (mul_pos hC (Real.rpow_pos_of_pos hR _))
    (autonomousCylinderGreen hlam hLam A Z₀ R hR)
    (autonomous_cylinder_green_potentials hlam hLam A Z₀ R hR)
    (by
      intro P hP
      obtain ⟨G, hG, hG0, heq, hGLp, hGN⟩ := hden A Z₀ R hR P hP
      rw [hid.2] at hGN
      refine ⟨G, hG, hG0, ?_, hGN, hGLp⟩
      simp [autonomousCylinderGreen, dite_eq_left hP]
      exact heq) u g hcont hreg hg0 (by rwa [hid.1]) (by
      simpa [forwardOperator_autonomous] using hsub)
  simpa [hid.1] using hb

/-! # Reflection of the conditional smooth autonomous estimate -/

/-- The backward smooth estimate retains the positive-set source and the same constant. -/
theorem autonomous_smooth_localised_of_below_four_density
    (hdensity : BelowFourDensityStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) p
    (hp : criticalP ⟨Lam / lam, (le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)⟩ < p) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (P₀ : Point) R, 0 < R → ∀ (u f : Point → ℝ),
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        autonomousScalarOperator A.a u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
        sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C * R ^ (2 - 6 / p) *
            (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0))
              (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C, hC, hforward⟩ := forward_autonomous_abp_of_below_four_density hdensity
    lam Lam hlam hLam p hp
  refine ⟨C, hC, ?_⟩
  intro A P₀ R hR u f hcont hreg hLp hsub P hP
  let Z₀ := kineticReflection P₀
  let U := u ∘ kineticReflection
  let g := (fun P => max (f P) 0) ∘ kineticReflection
  have hmp := measurePreserving_reflection_forward P₀ R hR
  have hbound := hforward
    ⟨reflectedAutonomous A.a, reflectedAutonomous_smooth A, reflectedAutonomous_bounds A⟩ Z₀ R hR U g (by
    simpa only [preimage_closure_backwardCylinder_reflection P₀ R hR] using
      (hcont.comp (continuous_kineticReflection 1).continuousOn
        (fun x hx => hx : MapsTo kineticReflection
          (kineticReflection ⁻¹' closure (backwardCylinder P₀ R)) _))) (by
    simpa only [preimage_backwardCylinder_reflection P₀ R hR] using
      isKineticC112On_kineticReflection u (backwardCylinder P₀ R) hreg) (fun _ _ => le_max_right _ _)
    (hLp.comp_measurePreserving hmp) (by
    filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with P hP
    rw [autonomousScalarOperator_reflection]
    grind)
  have hresult := hbound (kineticReflection P) (by
    rw [← preimage_closure_backwardCylinder_reflection]
    change _ ∈ closure (backwardCylinder P₀ R)
    rw [kineticReflection_involutive]
    exact hP)
  have hnorm : eLpNorm ({P | 0 < U P}.indicator g) (ENNReal.ofReal p)
      (volume.restrict (forwardCylinder Z₀ R hR)) =
      eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) := by
    exact eLpNorm_comp_measurePreserving (borelSource_memLp (isOpen_backwardCylinder P₀ R hR) true u f
      hreg.continuousOn hLp).aestronglyMeasurable hmp
  rw [hnorm, boundarySup_reflection] at hresult
  simpa [U, Function.comp_apply, kineticReflection_involutive P] using hresult

/-! # Class-(b) Borel transfer of the conditional autonomous estimate -/

/-- The scalar Borel passage applies with the coefficient-uniform smooth constant. -/
theorem autonomous_borel_of_below_four_density
    (hdensity : BelowFourDensityStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) p
    (hp : criticalP ⟨Lam / lam, (le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)⟩ < p) :
    ∃ C, 0 < C ∧ ∀ a,
      Measurable (Function.uncurry a) → (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (P₀ : Point) R, 0 < R → ∀ (u f : Point → ℝ),
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) → Measurable f →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        autonomousScalarOperator a u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
        sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C * R ^ (2 - 6 / p) *
            (eLpNorm (fun P => max (f P) 0) (ENNReal.ofReal p)
              (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C, hC, hsm⟩ := autonomous_smooth_localised_of_below_four_density hdensity
    lam Lam hlam hLam p hp
  refine ⟨C, hC, ?_⟩
  intro a ha hb P₀ R hR u f hcont hreg hf hLp hsub
  refine autonomous_abp_smooth_to_borel lam Lam hlam hLam p ?_ (2 - 6 / p) C false
    (by
      intro a ha hb P₀ R hR u f hcont hreg _hf hLp hsub P hP
      apply (hsm ⟨a, ha, hb⟩ P₀ R hR u f hcont hreg hLp hsub P hP).trans
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left
        (TheoremA.localized_positive_source_norm_le volume (isOpen_backwardCylinder P₀ R hR)
          u f hreg.continuousOn (ENNReal.ofReal p) hLp)
        (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))) a ha hb P₀ R hR u f hcont hreg hf hLp hsub
  linarith only [(criticalP_bounds ⟨Lam / lam, (le_div_iff₀ hlam).2
  (by simpa using hLam)⟩).1, hp]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
