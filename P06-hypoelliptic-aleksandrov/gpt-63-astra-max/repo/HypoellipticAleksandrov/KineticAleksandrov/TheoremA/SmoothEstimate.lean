module

public import HypoellipticAleksandrov.KineticAleksandrov.Green.Main
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.GreenPotentialsGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.GreenPotentialsRegularity
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Locality of the classical kinetic operator -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.TheoremA

open Parabolic Filter
open scoped Topology

/-- The total classical kinetic operator depends only on a neighbourhood of its point. -/
theorem forwardKineticOperator_eq_of_eventuallyEq {d}
    (A : FullKineticCoefficient d) {u v} {P}
    (h : u =ᶠ[𝓝 P] v) : forwardKineticOperator A u P = forwardKineticOperator A v P := by
  have hgrad : kineticPositionGradient u P = kineticPositionGradient v P := by
    ext i
    exact congrArg (· (PDE.basisVec i)) ((h.comp_tendsto ((KineticPoint.continuous_mk continuous_const continuous_id
      continuous_const).continuousAt.tendsto)).fderiv_eq (𝕜 := ℝ))
  have hvg : (PDE.classicalGradient (u ⟨P.time, P.position, ·⟩))
      =ᶠ[𝓝 P.velocity]
      (PDE.classicalGradient (v ⟨P.time, P.position, ·⟩)) := by
    filter_upwards [(h.comp_tendsto ((KineticPoint.continuous_mk continuous_const continuous_const
      continuous_id).continuousAt.tendsto)).fderiv (𝕜 := ℝ)] with w hw
    ext i
    exact congrArg (· (PDE.basisVec i)) hw
  have hh : kineticVelocityHessian u P = kineticVelocityHessian v P := by
    ext i j
    exact congrArg (· (PDE.basisVec i) j) (hvg.fderiv_eq (𝕜 := ℝ))
  rw [forwardKineticOperator_apply, forwardKineticOperator_apply, hgrad, hh]
  have htime : kineticTimeDerivative u P = kineticTimeDerivative v P :=
    (h.comp_tendsto ((KineticPoint.continuous_mk continuous_id continuous_const
      continuous_const).continuousAt.tendsto)).deriv_eq
  rw [htime]

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Green
open scoped ENNReal NNReal

/-!
# Theorem 1.1: uniform finite-horizon density bound on the reflected cylinder

Companion paper, proof of Theorem 1.1.  After reflection (case W), let `Q = 𝒬_R(-t₀,-x₀,v₀)` be the
forward cylinder `forwardCylinder (kineticReflection P₀) R hR`, let `P ∈ Q`, let `S_P < R²` be the
remaining time and `q = p/(p-1)`, `p > 2d+1`.  The whole-space Green measure `Γ_P` from the unit
point mass at `P`, restricted to `Q` and written in absolute time, has a Lebesgue density `G_P` with
`‖G_P‖_{L^q(Q)} ≤ C S_P^{(1-2d(q-1))/q} ≤ C R^{2-(4d+2)/p}`, `C = C(d,λ,Λ,p)`.

The theorem is **conditional** (distinct name `..._of_slabFourierBounds`): its only premise besides
the source data is `hbounds`, the family-level conclusion of Lemma 5.1 (the premise of
`Green.green_density_of_slab_marginals`, with the structural constants `C_γ, c` fixed before the
coefficient and uniform over the Section 2 coefficients of case (W) with realizing `(S,K)`).  It is
discharged by Lemma 5.1.
-/

/-- The case-W starting state `(v,z) = (V,X)` of a kinetic point `P = (σ,X,V)`. -/
def kineticStartState (d : ℕ) (P : KineticPoint d) :
    EvolutionState (wholeSpace d) (fun _ => (0 : PDE.Vec d)) P.time :=
  ⟨(P.velocity, P.position), by
    rw [evolutionStateSet, movingDomain_wholeSpace]
    exact ⟨mem_univ _, mem_univ _⟩⟩

section
variable {d : ℕ}

/-- The remaining time `S_P = s₀ + R² - s` of a point `P = (s,X,v)` in a forward cylinder
with bottom time `s₀ = Z₀.time`. -/
def remainingTime (Z₀ P : KineticPoint d) (R : ℝ) : ℝ := Z₀.time + R ^ 2 - P.time

/-- **Conditional Theorem 1.1.**  See the module docstring.  The premise `hbounds`
is the conclusion of Lemma 5.1 for all case-W coefficients and realizing `(S,K)`, with
structural constants `C_γ, c` fixed first; `C = greenConstant d (p/(p-1)) C_γ` depends only on
`d, λ, Λ, p`. -/
theorem green_density_bound_of_slabFourierBounds (hd : 1 ≤ d) lam Lam p
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 2 * (d : ℝ) + 1 < p)
    (hbounds : ∃ (C : ℝ → ℝ≥0) (c : ℝ), ∀ B,
      IsSectionTwoCoefficient lam Lam B →
      ∀ S
        K,
      RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K →
      ∀ σ₀ μ
        [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)), IsGreenMeasure K σ₀ ⊤ μ Γ →
      ∀ T, 0 < T → SlabFourierBounds d C c (μ univ) T Γ) :
    ∃ C, 0 ≤ C ∧
      ∀ P₀ R hR A,
        IsSmoothCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
      ∀ S
        K,
      RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
        (zIndependentCoefficient (kineticReflectedCoefficient A)) (identityDrift d) S K →
      ∀ P ∈ forwardCylinder (kineticReflection P₀) R hR,
      ∀ ΓP,
        IsGreenMeasure K P.time (ENNReal.ofReal (remainingTime (kineticReflection P₀) P R))
          (Measure.dirac (kineticStartState d P)) ΓP →
      ∃ G, Measurable G ∧
        (ΓP.map (greenKineticPoint d P.time)).restrict
            (forwardCylinder (kineticReflection P₀) R hR) =
          (volume.restrict (forwardCylinder (kineticReflection P₀) R hR)).withDensity G ∧
        eLpNorm G (ENNReal.ofReal (p / (p - 1)))
            (volume.restrict (forwardCylinder (kineticReflection P₀) R hR)) ≤
          ENNReal.ofReal (C * remainingTime (kineticReflection P₀) P R ^
            ((1 - 2 * d * (p / (p - 1) - 1)) / (p / (p - 1)))) ∧
        C * remainingTime (kineticReflection P₀) P R ^
            ((1 - 2 * d * (p / (p - 1) - 1)) / (p / (p - 1))) ≤
          C * R ^ (2 - (4 * d + 2) / p) := by
  obtain ⟨Cγ, c, hb⟩ := hbounds
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hqd : p / (p - 1) < 1 + 1 / (2 * (d : ℝ)) := by
    have h : p / (p - 1) = 1 + 1 / (p - 1) := by field_simp; ring
    rw [h]
    bound
  refine ⟨(greenConstant d (p / (p - 1)) Cγ), NNReal.coe_nonneg _, ?_⟩
  intro P₀ R hR A hsm hsymm hlo hhi S K hreal P hP ΓP hΓP
  have hP' := (mem_forwardCylinder_iff _ _ _ hR).1 hP
  have hSP : 0 < remainingTime (kineticReflection P₀) P R := by
    unfold remainingTime
    linarith [hP'.2.1]
  have hSR : remainingTime (kineticReflection P₀) P R < R ^ 2 := by
    unfold remainingTime
    linarith [hP'.1]
  let μ :=
    Measure.dirac (kineticStartState d P)
  have hΓ := greenMeasure_spec K P.time ⊤ (by simp) μ
  obtain ⟨G₀, hG₀m, hΓP', hnorm⟩ := green_density_of_slab_marginals Cγ c K P.time μ _ hΓ
    (hb _ (caseW_sourceSetting hlam hLam hsm hsymm hlo hhi).1 S K hreal P.time μ _ hΓ)
    (by
      rw [lt_div_iff₀ hp1]
      linarith) hqd hSP ΓP hΓP
  obtain ⟨hGm, hGden, hGnorm⟩ := greenKineticPoint_density P.time _ ΓP G₀ hG₀m hΓP'
    (show MeasurableSet (forwardCylinder (kineticReflection P₀) R hR) from by
        have ht : Continuous (@KineticPoint.time d) := continuous_time
        exact ((isOpen_lt continuous_const ht).inter ((isOpen_lt ht continuous_const).inter
          (((PDE.isOpen_euclideanBall (kineticReflection P₀).velocity R).preimage continuous_velocity).inter
            ((PDE.isOpen_euclideanBall (0 : PDE.Vec d) (R ^ 3)).preimage
              ((continuous_position.sub continuous_const).sub
                ((ht.sub continuous_const).smul continuous_const)))))).measurableSet)
  refine ⟨_, hGm, hGden, ?_, ?_⟩
  · refine (hGnorm _).trans (hnorm.trans (le_of_eq ?_))
    rw [measure_univ, mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    rfl
  · exact mul_le_mul_of_nonneg_left
      (by
        have hp0 : 0 < p := by linarith
        have he : (1 - 2 * (d : ℝ) * (p / (p - 1) - 1)) / (p / (p - 1)) = (p - 1 - 2 * d) / p := by
          field_simp
          ring
        have h2 : 2 - (4 * (d : ℝ) + 2) / p = 2 * ((p - 1 - 2 * d) / p) := by
          field_simp
          ring
        have hnn : 0 ≤ (p - 1 - 2 * d) / p := div_nonneg (by linarith) hp0.le
        rw [he, h2, Real.rpow_mul hR.le]
        calc remainingTime (kineticReflection P₀) P R ^ ((p - 1 - 2 * (d : ℝ)) / p) ≤ (R ^ 2) ^ ((p - 1 - 2 * (d : ℝ)) / p) :=
              Real.rpow_le_rpow hSP.le hSR.le hnn
          _ = (R ^ (2 : ℝ)) ^ ((p - 1 - 2 * (d : ℝ)) / p) := by simp) (NNReal.coe_nonneg _)

end

end HypoellipticAleksandrov.KineticAleksandrov.TheoremA

/-! # Finite-horizon cylinder Green measures and their source integrals -/

namespace HypoellipticAleksandrov.KineticAleksandrov.TheoremA
open Set MeasureTheory SectionTwo
open scoped ENNReal
variable {d : ℕ}

/-- Whole-space Green measure ending at the cylinder's terminal time, in absolute coordinates. -/
def cylinderGreenMeasure
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d)))
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) (P : KineticPoint d) :
    Measure (KineticPoint d) :=
  if h : P.time < Z₀.time + R ^ 2 then
    ((greenMeasure K P.time (ENNReal.ofReal (Z₀.time + R ^ 2 - P.time))
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))
      (Measure.dirac (kineticStartState d P))).map (greenKineticPoint d P.time)).restrict
      (forwardCylinder Z₀ R hR)
  else 0

/-- Interior source integrals are exactly the Section 2 Duhamel potentials. -/
theorem integral_cylinderGreenMeasure
    K
    Z₀ R hR
    g (hg0 : ∀ P, 0 ≤ g P)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgQ : tsupport g ⊆ forwardCylinder Z₀ R hR)
    (P : KineticPoint d) (hP : P.time < Z₀.time + R ^ 2) :
    (∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P) =
      duhamelPotential K (Z₀.time + R ^ 2) (g ∘ sectionTwoPoint) (sectionTwoPoint P) := by
  classical
  rw [cylinderGreenMeasure, dite_eq_left hP]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun h => hz (hgQ h)))]
  rw [(measurableEmbedding_greenKineticPoint d P.time _).integral_map]
  symm
  exact duhamelPotential_eq_green K MeasurableSet.univ continuous_const
    (Z₀.time + R ^ 2) (g ∘ sectionTwoPoint) (fun q => hg0 _) (hg.comp (continuous_sectionTwoPoint d)) (hasCompactSupport_sectionTwoPoint hgc) P.time hP
    (kineticStartState d P) _
    (greenMeasure_spec K P.time _ _ (Measure.dirac (kineticStartState d P)))

end HypoellipticAleksandrov.KineticAleksandrov.TheoremA

/-! # The whole-space Green source potentials for Theorem A -/

namespace HypoellipticAleksandrov.KineticAleksandrov.TheoremA
open Set MeasureTheory SectionTwo Evolution Parabolic
open scoped Topology
variable {d : ℕ}

/-- The Green source integral has the regularity, sign and equation required by abstract ABP. -/
theorem green_potentials
    {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    B (hB : IsSmoothCoefficient B)
    (hBs : IsSymmetricCoefficient B) (hlo : HasLowerEllipticity lam B)
    (hhi : HasUpperEllipticity Lam B)
    S
    K
    (hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => 0)
      MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
    Z₀ R hR
    g
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun z => g ((KineticPoint.equivProd d).symm z)))
    (hgc : HasCompactSupport g) (hgQ : tsupport g ⊆ forwardCylinder Z₀ R hR)
    (hg0 : ∀ P, 0 ≤ g P) :
    IsKineticC112On (fun P => ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P)
        (forwardCylinder Z₀ R hR) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        0 ≤ ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        forwardKineticOperator (ofTimeVelocityCoefficient B)
          (fun P => ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P) P = -g P) := by
  let T := Z₀.time + R ^ 2
  let g₂ := g ∘ sectionTwoPoint
  let W := duhamelPotential K T g₂
  let V := W ∘ sectionTwoPoint
  have hg := hgs.continuous.comp (KineticPoint.homeomorphProd d).continuous
  have hg₂ := hg.comp (continuous_sectionTwoPoint d)
  have hgc₂ := hasCompactSupport_sectionTwoPoint hgc
  have hgs₂ :=
    hgs.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
  have hg₂0 : ∀ P, 0 ≤ g₂ P := fun P => hg0 _
  have hgU : tsupport g₂ ⊆ evolutionPastOpenCylinder (wholeSpace d) (fun _ => 0) T := by
    intro P hP
    exact ⟨((mem_forwardCylinder_iff _ _ _ hR).1
      (hgQ ((tsupport_comp_subset_preimage g (continuous_sectionTwoPoint d)) hP))).2.1, by simp [movingDomain_wholeSpace]⟩
  obtain ⟨hfull, hsym, hell⟩ := sectionTwoCoefficient_fullBounds lam Lam B
    ⟨hlam, hLam, isSmoothFullKineticCoefficient_zIndependent hB, hBs, hlo, hhi⟩
  have hW := duhamelPotential_contDiffOn (wholeSpace_admissible d)
    MeasurableSet.univ continuous_const (zIndependentCoefficient B) (identityDrift d)
    S K hreal hfull hsym (identityDrift_smooth d) g₂ hg₂0 hg₂ hgc₂ hgs₂ T hgU
    hlam (by norm_num : (0 : ℝ) < 1) hell (identityDrift_bounds d).2
  have hEQ := duhamelPotential_source_equation (wholeSpace_admissible d)
    MeasurableSet.univ continuous_const (zIndependentCoefficient B) (identityDrift d)
    S K hreal hfull hsym (identityDrift_smooth d) g₂ hg₂0 hg₂ hgc₂ hgs₂ T hgU
    hlam (by norm_num : (0 : ℝ) < 1) hell (identityDrift_bounds d).2
  have heq :=
    integral_cylinderGreenMeasure K Z₀ R hR g hg0 hg hgc hgQ
  have hQt : ∀ P ∈ forwardCylinder Z₀ R hR, P.time < T :=
    fun P hP => ((mem_forwardCylinder_iff _ _ _ hR).1 hP).2.1
  let swap := fun x =>
    packPoint (timeCoord d x) (transportedCoord d x) (diffusedCoord d x)
  have hmap : MapsTo swap (evolutionHomeomorph d ⁻¹' forwardCylinder Z₀ R hR)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder (wholeSpace d) (fun _ => 0) T) := by
    intro x hx
    refine ⟨?_, by simp [movingDomain_wholeSpace]⟩
    simpa [swap] using hQt _ hx
  have hV : ContDiffOn ℝ (⊤ : ℕ∞) (V ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' forwardCylinder Z₀ R hR) := by
    have hv := hW.comp ((evolutionProdCLE d).symm.contDiff.comp
      ((Evolution.timeCoord d).contDiff.prodMk
        ((transportedCoord d).contDiff.prodMk (diffusedCoord d).contDiff))).contDiffOn hmap
    convert hv using 1
    funext x
    simp [V, W, swap, Function.comp_apply, evolutionHomeomorph_apply, timeCoord_packPoint,
      diffusedCoord_packPoint, transportedCoord_packPoint]
    rfl
  refine ⟨isKineticC112On_of_contDiffOn (isOpen_forwardCylinder Z₀ R hR) (hV.congr (fun x hx => heq _ (hQt _ hx))), ?_, ?_⟩
  · intro P hP
    exact integral_nonneg hg0
  · intro P hP
    have hn : (fun P => ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P) =ᶠ[𝓝 P] V := by
      filter_upwards [(isOpen_lt continuous_time continuous_const).mem_nhds (hQt P hP)]
        with z hz
      exact heq z hz
    rw [forwardKineticOperator_eq_of_eventuallyEq _ hn,
      forwardKineticOperator_eq_lop_identity]
    exact hEQ _ ⟨hQt P hP, by simp [movingDomain_wholeSpace]⟩

end HypoellipticAleksandrov.KineticAleksandrov.TheoremA

namespace HypoellipticAleksandrov.KineticAleksandrov.TheoremA

open MeasureTheory Filter
open scoped ENNReal

/-! # Real representatives of finite-power Green densities -/

/-- A finite positive-power density norm gives a measurable nonnegative real representative. -/
theorem real_density_of_eLpNorm_bound {α} [MeasurableSpace α]
    (μ Γ : Measure α) G (hG : Measurable G)
    (hΓ : Γ = μ.withDensity G) q C (hq : 0 < q) (hC : 0 ≤ C)
    (hnorm : eLpNorm G (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C) :
    ∃ F, Measurable F ∧ (∀ x, 0 ≤ F x) ∧
      Γ = μ.withDensity (fun x => ENNReal.ofReal (F x)) ∧
      (eLpNorm F (ENNReal.ofReal q) μ).toReal ≤ C ∧
      MemLp F (ENNReal.ofReal q) μ := by
  have hfin :=
    hnorm.trans_lt ENNReal.ofReal_lt_top
  have hpow := by
    simpa [enorm_eq_self, ENNReal.toReal_ofReal hq.le] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hfin
  have hFm := hG.ennreal_toReal
  have heq : (fun x => ENNReal.ofReal (G x).toReal) =ᵐ[μ] G := by
    filter_upwards [by
      filter_upwards [ae_lt_top (hG.pow_const q) hpow.ne] with x hx
      exact fun h => hx.ne ((ENNReal.rpow_eq_top_iff_of_pos hq).mpr h)] with x hx
    exact ENNReal.ofReal_toReal hx
  have hN : eLpNorm (fun x => (G x).toReal) (ENNReal.ofReal q) μ =
      eLpNorm G (ENNReal.ofReal q) μ := by
    apply eLpNorm_congr_enorm_ae hFm.aestronglyMeasurable hG.aestronglyMeasurable
    filter_upwards [heq] with x hx
    simpa [Real.enorm_of_nonneg, enorm_eq_self] using hx
  refine ⟨_, hFm, fun x => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · rw [hΓ, withDensity_congr_ae heq]
  · rw [hN]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm).trans_eq
      (ENNReal.toReal_ofReal hC)
  · change _ < ⊤
    rw [hN]
    exact hfin

end HypoellipticAleksandrov.KineticAleksandrov.TheoremA

/-! # Reflection of cylinder measures, regularity and boundary suprema -/

namespace HypoellipticAleksandrov.KineticAleksandrov.TheoremA
open Set MeasureTheory Parabolic
variable {d : ℕ}

section
variable (P₀ : KineticPoint d)

/-- The reflected backward domain is literally the source forward cylinder. -/
theorem preimage_backwardCylinder_reflection R hR :
    kineticReflection ⁻¹' backwardCylinder P₀ R =
      forwardCylinder (kineticReflection P₀) R hR := by
  rw [← kineticReflection_image_backwardCylinder]
  ext P
  constructor
  · intro hP
    exact ⟨kineticReflection P, hP, kineticReflection_involutive P⟩
  · rintro ⟨q, hq, heq⟩
    have h := congrArg kineticReflection heq
    rw [kineticReflection_involutive] at h
    change kineticReflection P ∈ backwardCylinder P₀ R
    rw [← h]
    exact hq

/-- Reflection preserves the restricted cylinder volumes, with no scale factor. -/
theorem measurePreserving_reflection_forward R hR :
    MeasurePreserving (kineticReflection (d := d))
      (volume.restrict (forwardCylinder (kineticReflection P₀) R hR))
      (volume.restrict (backwardCylinder P₀ R)) := by
  have h := (measurePreserving_kineticReflection d).restrict_preimage_emb
    (kineticReflectionHomeomorph d).toMeasurableEquiv.measurableEmbedding
    (backwardCylinder P₀ R)
  rw [preimage_backwardCylinder_reflection P₀ R hR] at h
  exact h

/-- Reflection maps the closures used in the boundary-value estimate exactly. -/
theorem preimage_closure_backwardCylinder_reflection R hR :
    kineticReflection ⁻¹' closure (backwardCylinder P₀ R) =
      closure (forwardCylinder (kineticReflection P₀) R hR) := by
  rw [← preimage_backwardCylinder_reflection]
  exact (kineticReflectionHomeomorph d).preimage_closure _

/-- The reflected boundary supremum is the original kinetic boundary supremum. -/
theorem boundarySup_reflection R hR
    (u : KineticPoint d → ℝ) :
    sSup ((fun P => max ((u ∘ kineticReflection) P) 0) ''
      exitBoundary (kineticReflection P₀) R hR) =
    sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) := by
  rw [← kineticReflection_image_kineticBoundary, ← image_comp]
  congr 1
  congr 1
  funext P
  simp [Function.comp_apply]
  rw [kineticReflection_involutive]

end

end HypoellipticAleksandrov.KineticAleksandrov.TheoremA

namespace HypoellipticAleksandrov.KineticAleksandrov.TheoremA

open MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.Elementwise

/-! # Everywhere ellipticity of continuous time--velocity coefficients -/

section
variable {d : ℕ}

/-- A continuous coefficient's almost-everywhere lower bound holds everywhere. -/
theorem lowerEllipticity_of_continuous_ae {lam}
    {A : CoefficientField d} (hA : IsContinuousCoefficient A)
    (hlo : HasLowerEllipticityAE lam A) : HasLowerEllipticity lam A := fun t v => (isClosed_le continuous_const hA).closure_subset ((volume.dense_of_ae hlo) (t, v))

/-- A continuous coefficient's almost-everywhere upper bound holds everywhere. -/
theorem upperEllipticity_of_continuous_ae {Lam}
    {A : CoefficientField d} (hA : IsContinuousCoefficient A)
    (hhi : HasUpperEllipticityAE Lam A) : HasUpperEllipticity Lam A := fun t v => (isClosed_le hA continuous_const).closure_subset ((volume.dense_of_ae hhi) (t, v))

/-- Smoothness supplies the continuity needed to recover both pointwise bounds. -/
theorem ellipticity_of_smooth_ae {lam Lam}
    {A : CoefficientField d} (hA : IsSmoothCoefficient A)
    (hlo : HasLowerEllipticityAE lam A) (hhi : HasUpperEllipticityAE Lam A) :
    HasLowerEllipticity lam A ∧ HasUpperEllipticity Lam A :=
  ⟨lowerEllipticity_of_continuous_ae hA.continuous hlo,
    upperEllipticity_of_continuous_ae hA.continuous hhi⟩

end

end HypoellipticAleksandrov.KineticAleksandrov.TheoremA

/-! # Uniform smooth time--velocity Aleksandrov estimate from the Green density bound -/

namespace HypoellipticAleksandrov.KineticAleksandrov.TheoremA
open Set MeasureTheory SectionTwo Green Parabolic
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.Elementwise
variable {d : ℕ}

/-- The localized smooth estimate, with its constant fixed before all coefficient and PDE data. -/
theorem smooth_estimate_of_slabFourierBounds (hd : 1 ≤ d) lam Lam p
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 2 * (d : ℝ) + 1 < p)
    (hbounds : ∃ (C : ℝ → ℝ≥0) (c : ℝ), ∀ B,
      IsSectionTwoCoefficient lam Lam B →
      ∀ S
        K,
      RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K →
      ∀ σ₀ μ
        [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)), IsGreenMeasure K σ₀ ⊤ μ Γ →
      ∀ T, 0 < T → SlabFourierBounds d C c (μ univ) T Γ)
    (hevolution : ∀ B, IsSectionTwoCoefficient lam Lam B →
      ∃ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => 0))
        (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)),
        RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
          (zIndependentCoefficient B) (identityDrift d) S K) :
    ∃ C, 0 ≤ C ∧ ∀ A,
      IsSmoothCoefficient A → IsSymmetricCoefficient A →
      HasLowerEllipticityAE lam A → HasUpperEllipticityAE Lam A →
      ∀ (P₀ : KineticPoint d) R, 0 < R →
      ∀ u f,
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) → Measurable f →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R),
      u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
        C * R ^ (2 - (4 * d + 2) / p) *
          (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0))
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C, hC, hgreen⟩ := green_density_bound_of_slabFourierBounds hd lam Lam p
    hlam hLam hp hbounds
  let q := p / (p - 1)
  have hq : 1 < q := by
    bound
  have hqp : q / (q - 1) = p := by
    grind
  refine ⟨C + 1, by positivity, ?_⟩
  intro A hAs hsym hloAE hhiAE P₀ R hR u f hcont hreg hf hLp hsub P hP
  obtain ⟨hlo, hhi⟩ := ellipticity_of_smooth_ae hAs hloAE hhiAE
  let B := kineticReflectedCoefficient A
  have hBs := isSmoothCoefficient_kineticReflectedCoefficient A hAs
  have hBsym := isSymmetricCoefficient_kineticReflectedCoefficient A hsym
  have hBlo := fun t ↦ hlo (-t)
  have hBhi := fun t ↦ hhi (-t)
  obtain ⟨S, K, hreal⟩ := hevolution B
    ⟨hlam, hLam, isSmoothFullKineticCoefficient_zIndependent hBs, hBsym, hBlo, hBhi⟩
  let Z₀ := kineticReflection P₀
  let Q := forwardCylinder Z₀ R hR
  let Γ := cylinderGreenMeasure K Z₀ R hR
  let U := u ∘ kineticReflection
  let g₀ := (fun P => max (f P) 0) ∘ kineticReflection
  let α := 2 - (4 * (d : ℝ) + 2) / p
  have hRp : 0 < R ^ α := Real.rpow_pos_of_pos hR _
  have hdensity : ∀ P ∈ Q, ∃ G, Measurable G ∧
      (∀ z, 0 ≤ G z) ∧ Γ P = (volume.restrict Q).withDensity (fun z => ENNReal.ofReal (G z)) ∧
      (eLpNorm G (ENNReal.ofReal q) (volume.restrict Q)).toReal ≤ (C + 1) * R ^ α ∧
      MemLp G (ENNReal.ofReal q) (volume.restrict Q) := by
    intro P hP
    have ht := ((mem_forwardCylinder_iff Z₀ P R hR).1 hP).2.1
    obtain ⟨G, hG, hden, hnorm, hscale⟩ := hgreen P₀ R hR A hAs hsym hlo hhi S K hreal P hP
      (greenMeasure K P.time (ENNReal.ofReal (remainingTime Z₀ P R))
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)) (Measure.dirac (kineticStartState d P))) (greenMeasure_spec K P.time _
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)) (Measure.dirac (kineticStartState d P)))
    obtain ⟨F, hFm, hFn, hFd, hFN, hFLp⟩ := real_density_of_eLpNorm_bound
      (volume.restrict Q) (Γ P) G hG (by
        dsimp [Γ, cylinderGreenMeasure]
        rw [dite_eq_left ht]
        convert hden using 1
        rfl) q (C * R ^ α) (lt_trans zero_lt_one hq)
      (mul_nonneg hC hRp.le) (hnorm.trans (ENNReal.ofReal_le_ofReal hscale))
    refine ⟨F, hFm, hFn, hFd, hFN.trans ?_, hFLp⟩
    linarith
  have hmp := measurePreserving_reflection_forward P₀ R hR
  have hbound := kinetic_abp_abstract_of_continuous Z₀ R hR (ofTimeVelocityCoefficient B)
    (hBs.continuous.comp (continuous_time.prodMk continuous_velocity)).continuousOn (fun P _ => (posDef_of_loewner_lower hlam (hBlo P.time P.velocity)).posSemidef) q hq ((C + 1) * R ^ α) (mul_pos (by positivity) hRp) Γ
      (green_potentials hlam hLam B hBs hBsym hBlo hBhi S K hreal Z₀ R hR) hdensity U g₀ (by
      simpa only [preimage_closure_backwardCylinder_reflection P₀ R hR] using
        (hcont.comp (continuous_kineticReflection d).continuousOn
          (fun x hx => hx : MapsTo kineticReflection
            (kineticReflection ⁻¹' closure (backwardCylinder P₀ R)) _))) (by
      simpa only [preimage_backwardCylinder_reflection P₀ R hR] using
        isKineticC112On_kineticReflection u (backwardCylinder P₀ R) hreg)
    (fun P _ => le_max_right _ _) (by
      rw [hqp]
      exact hLp.comp_measurePreserving hmp) (by
      filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with P hP
      rw [reflectedKineticOperator_reflection]
      grind)
  have hresult := hbound (kineticReflection P) (by
    rw [← preimage_closure_backwardCylinder_reflection]
    change _ ∈ closure (backwardCylinder P₀ R)
    rw [kineticReflection_involutive]
    exact hP)
  have hnorm : eLpNorm ({P | 0 < U P}.indicator g₀) (ENNReal.ofReal p)
      (volume.restrict Q) =
      eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) := by
    have hEq : (backwardCylinder P₀ R ∩ {P | 0 < u P}).indicator
        (fun P => max (f P) 0) =ᵐ[volume.restrict (backwardCylinder P₀ R)]
        {P | 0 < u P}.indicator (fun P => max (f P) 0) := by
      filter_upwards [ae_restrict_mem (isOpen_backwardCylinder P₀ R hR).measurableSet]
        with P hP
      simp [indicator, hP]
    exact eLpNorm_comp_measurePreserving
      ((hLp.indicator (hreg.continuousOn.isOpen_inter_preimage (isOpen_backwardCylinder P₀ R hR)
        isOpen_Ioi).measurableSet).ae_eq hEq).aestronglyMeasurable hmp
  rw [hqp, hnorm, boundarySup_reflection] at hresult
  simpa [U, Function.comp_apply, kineticReflection_involutive P] using hresult

end HypoellipticAleksandrov.KineticAleksandrov.TheoremA
