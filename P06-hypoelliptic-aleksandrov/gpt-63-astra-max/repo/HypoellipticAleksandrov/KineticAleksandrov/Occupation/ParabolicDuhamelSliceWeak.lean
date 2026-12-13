module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TruncationWeak
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
public import HypoellipticAleksandrov.Parabolic.ContDiffOnTwoToScalarC12
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Literal parabolic occupation-density characterization

These are the definitions used for the occupation estimate. Density existence and
finite norm estimates are separate proof steps.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal

/-- The stationary whole-space kinetic kernel underlying the parabolic marginal. -/
abbrev WholeKernel (d : ℕ) :=
  MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d))

/-- The stationary whole-space terminal operator family. -/
abbrev WholeFamily (d : ℕ) :=
  TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : PDE.Vec d))

section
variable {d : ℕ}

/-- The bounded-Borel characterization of the elapsed-time velocity density. -/
def IsOccupationDensity (K : WholeKernel d)
    (σ₀ T : ℝ) (ρ : Measure (PDE.Vec d)) (g : TimeVelocity d → ℝ) : Prop :=
  Measurable g ∧ (∀ q, 0 ≤ g q) ∧
    ∀ φ : BoundedBorel (TimeVelocity d),
      (∫ q, φ q * g q ∂volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) =
        ∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal T),
          ∫ w, φ (τ.1, w) ∂K.firstMarginal
            (wholeSpaceQuery σ₀ (σ₀ + τ.1)
              (le_add_of_nonneg_right τ.2.1.le) v 0)
          ∂elapsedVolume (ENNReal.ofReal T) ∂ρ

/-- The unnormalised real-valued occupation norm; finite-norm results also assert `MemLp`. -/
def occupationLpNorm (T γ : ℝ) (g : TimeVelocity d → ℝ) : ℝ :=
  (eLpNorm g (ENNReal.ofReal γ)
    (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ))).toReal

end

/-- The source parabolic scaling exponent. -/
def occupationBeta (d : ℕ) (γ : ℝ) : ℝ :=
  ((d : ℝ) + 2) / (2 * γ) - (d : ℝ) / 2

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Parabolic Duhamel potentials against the marginal kernel

For a source `g` on `ℝ × ℝ^d` the parabolic Duhamel potential is
`W(s,v) = ∫_s^T ∫ g(r,w) P_{s,r}(v,dw) dr`, where `P` is the parabolic marginal kernel
`parabolicMarginalKernel` of a supplied moving-fiber kernel, extended by zero outside the
starting fiber.  This module defines the integrand and the potential, identifies the source
integrals with integrals against the master kernel, and proves joint Borel measurability and the
elementary bounds `0 ≤ W ≤ (T - s) sup g`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped ENNReal ProbabilityTheory

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- The source integral `∫ g(r,w) P_{s,r}(y,dw)` against the parabolic marginal kernel. -/
def parabolicSourceIntegral (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (g : TimeVelocity d → ℝ) (s r : ℝ) (h : s ≤ r) (y : EvolutionPosition Ω γ s) : ℝ :=
  ∫ y', g (r, y'.1) ∂(parabolicMarginalKernel K hΩ s r h y)

/-- The source-time integrand, extended by zero outside the valid starting fiber. -/
def parabolicDuhamelIntegrand (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (g : TimeVelocity d → ℝ) (p : TimeVelocity d) (r : ℝ) : ℝ := by
  classical
  exact if h : p.1 ≤ r ∧ p.2 ∈ movingDomain Ω γ p.1 then
    parabolicSourceIntegral K hΩ g p.1 r h.1 ⟨p.2, h.2⟩ else 0

/-- The parabolic Duhamel potential `W(s,v) = ∫_s^T ∫ g(r,w) P_{s,r}(v,dw) dr`,
extended by zero outside the starting fiber. -/
def parabolicDuhamelPotential (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (T : ℝ)
    (g : TimeVelocity d → ℝ) (p : TimeVelocity d) : ℝ :=
  ∫ r in Ioc p.1 T, parabolicDuhamelIntegrand K hΩ g p r

/-- The source integral against the master kernel, at a valid query. -/
def parabolicMasterIntegral (K : MovingFiberKernel Ω γ) (g : TimeVelocity d → ℝ)
    (q : EvolutionQuery Ω γ) : ℝ :=
  ∫ w, g (q.1.2.1, w.1) ∂K.master q

section
variable (K : MovingFiberKernel Ω γ)

/-- If the marginal kernel at `y` is the first marginal of the fiber kernel at the state `(y, z)`,
the marginal-kernel source integral is the master-kernel integral of the first coordinate. -/
theorem parabolicSourceIntegral_eq_master_of_state
    hΩ g s r h
    y z
    (hz : parabolicMarginalKernel K hΩ s r h y =
      K.fiberFirstMarginal hΩ s r h (evolutionStateOfPosition Ω γ s y z))
    (hg : Measurable (fun v => g (r, v))) :
    parabolicSourceIntegral K hΩ g s r h y =
      parabolicMasterIntegral K g ⟨(s, (r, (y.1, z))), h, y.2, mem_univ _⟩ := by
  unfold parabolicSourceIntegral parabolicMasterIntegral
  rw [hz, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ r)]
  rw [integral_map (f := fun y' => g (r, y'.1))
    (MovingFiberKernel.measurable_firstPosition Ω γ r).aemeasurable (hg.comp measurable_subtype_coe).aestronglyMeasurable]
  change _ = ∫ w, g (r, w.1) ∂K.master
    (evolutionQueryOfState Ω γ s r h (evolutionStateOfPosition Ω γ s y z))
  rw [← (K.map_fiberKernel_eq_master hΩ s r h (evolutionStateOfPosition Ω γ s y z)), integral_map (f := fun w : EvolutionAmbientState d => g (r, w.1))
    measurable_subtype_coe.aemeasurable (hg.comp measurable_fst).aestronglyMeasurable]
  rfl

/-- The marginal-kernel source integral is the master-kernel integral at `z = 0`. -/
theorem parabolicSourceIntegral_eq_master hΩ
    g s r h y
    (hg : Measurable (fun v => g (r, v))) :
    parabolicSourceIntegral K hΩ g s r h y =
      parabolicMasterIntegral K g ⟨(s, (r, (y.1, 0))), h, y.2, mem_univ _⟩ :=
  parabolicSourceIntegral_eq_master_of_state K hΩ g s r h y 0 rfl hg

/-- Nonnegative sources have nonnegative master integrals. -/
theorem parabolicMasterIntegral_nonneg g
    (hgn : ∀ p, 0 ≤ g p) (q : EvolutionQuery Ω γ) : 0 ≤ parabolicMasterIntegral K g q :=
  integral_nonneg (fun _ => hgn _)

/-- Contraction bounds the master integral of a bounded nonnegative source. -/
theorem parabolicMasterIntegral_le g
    (hgn : ∀ p, 0 ≤ g p) C (hgb : ∀ p, g p ≤ C) (q : EvolutionQuery Ω γ) :
    parabolicMasterIntegral K g q ≤ C := by
  have hC := (hgn (0, 0)).trans (hgb _)
  have hn : ‖parabolicMasterIntegral K g q‖ ≤ C * (K.master q).real univ := by
    apply norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn _)]
      exact hgb _
  have hm : (K.master q).real univ ≤ 1 := by
    simpa only [Measure.real, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one q)
  exact (le_abs_self _).trans (hn.trans (by nlinarith))

end

variable (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)

/-- Away from the valid fiber the integrand is zero. -/
theorem parabolicDuhamelIntegrand_of_not_valid g p
    r (h : ¬ (p.1 ≤ r ∧ p.2 ∈ movingDomain Ω γ p.1)) :
    parabolicDuhamelIntegrand K hΩ g p r = 0 := dite_eq_right h

/-- On the valid fiber the integrand is the marginal-kernel source integral. -/
theorem parabolicDuhamelIntegrand_of_valid g p
    r (h : p.1 ≤ r ∧ p.2 ∈ movingDomain Ω γ p.1) :
    parabolicDuhamelIntegrand K hΩ g p r =
      parabolicSourceIntegral K hΩ g p.1 r h.1 ⟨p.2, h.2⟩ := dite_eq_left h

open Classical in
/-- The integrand equals the zero-extended master-kernel integral. -/
theorem parabolicDuhamelIntegrand_eq_master (g : TimeVelocity d → ℝ)
    (hg : ∀ r, Measurable (fun v : PDE.Vec d => g (r, v))) (p : TimeVelocity d) (r : ℝ) :
    parabolicDuhamelIntegrand K hΩ g p r =
      if h : p.1 ≤ r ∧ p.2 ∈ movingDomain Ω γ p.1 then
        parabolicMasterIntegral K g ⟨(p.1, (r, (p.2, 0))), h.1, h.2, mem_univ _⟩ else 0 := by
  by_cases h : p.1 ≤ r ∧ p.2 ∈ movingDomain Ω γ p.1
  · rw [parabolicDuhamelIntegrand_of_valid K hΩ g p r h]
    simp only [h, and_self, ↓reduceDIte]
    exact parabolicSourceIntegral_eq_master K hΩ g p.1 r h.1 ⟨p.2, h.2⟩ (hg r)
  · rw [parabolicDuhamelIntegrand_of_not_valid K hΩ g p r h]
    simp only [h, ↓reduceDIte]

section
variable (g : TimeVelocity d → ℝ) (hg : ∀ r, Measurable (fun v : PDE.Vec d => g (r, v)))
  (hgn : ∀ p, 0 ≤ g p)
include hg hgn

/-- Nonnegativity of the integrand for a nonnegative Borel source. -/
theorem parabolicDuhamelIntegrand_nonneg
    p r : 0 ≤ parabolicDuhamelIntegrand K hΩ g p r := by
  rw [parabolicDuhamelIntegrand_eq_master K hΩ g hg]
  split_ifs
  · exact parabolicMasterIntegral_nonneg K g hgn _
  · exact le_rfl

/-- Upper bound of the integrand by any upper bound of a nonnegative source. -/
theorem parabolicDuhamelIntegrand_le
    C (hgb : ∀ p, g p ≤ C) p r :
    parabolicDuhamelIntegrand K hΩ g p r ≤ C := by
  rw [parabolicDuhamelIntegrand_eq_master K hΩ g hg]
  split_ifs
  · exact parabolicMasterIntegral_le K g hgn C hgb _
  · exact (hgn (0, 0)).trans (hgb _)

end

/-- Joint Borel dependence of the integrand on the point and the source time. -/
theorem measurable_parabolicDuhamelIntegrand (hγ : Continuous γ) g
    (hgm : Measurable g) :
    Measurable (fun q : TimeVelocity d × ℝ => parabolicDuhamelIntegrand K hΩ g q.1 q.2) := by
  classical
  let D : Set (TimeVelocity d × ℝ) :=
    {q | q.1.1 ≤ q.2 ∧ q.1.2 ∈ movingDomain Ω γ q.1.1}
  have hD : MeasurableSet D := by
    have ht : MeasurableSet {q : TimeVelocity d × ℝ | q.1.1 ≤ q.2} :=
      measurableSet_le measurable_fst.fst measurable_snd
    have hp : MeasurableSet {q : TimeVelocity d × ℝ | q.1.2 - γ q.1.1 ∈ Ω} :=
      hΩ.preimage ((measurable_fst.snd).sub (hγ.measurable.comp measurable_fst.fst))
    convert ht.inter hp using 1
    ext q
    simp
    change _ ∧ _ ∈ PDE.translateSet (γ q.1.1) Ω ↔ _
    rw [PDE.mem_translateSet_iff_sub_mem]
  let Q : D → EvolutionQuery Ω γ := fun q =>
    ⟨(q.1.1.1, (q.1.2, (q.1.1.2, 0))), q.2.1, q.2.2, mem_univ _⟩
  have hQ : Measurable Q := by
    apply Measurable.subtype_mk
    exact (measurable_subtype_coe.fst.fst).prodMk
      (measurable_subtype_coe.snd.prodMk
        ((measurable_subtype_coe.fst.snd).prodMk measurable_const))
  have hmi : Measurable (fun q : TimeVelocity d × ℝ =>
      if h : q.1.1 ≤ q.2 ∧ q.1.2 ∈ movingDomain Ω γ q.1.1 then
        parabolicMasterIntegral K g ⟨(q.1.1, (q.2, (q.1.2, 0))), h.1, h.2, mem_univ _⟩
      else 0) :=
    ((show Measurable (parabolicMasterIntegral K g) from by
        have hm : Measurable (fun q : EvolutionQuery Ω γ × EvolutionAmbientState d =>
            g (q.1.1.2.1, q.2.1)) := by fun_prop
        exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K.master)).measurable).comp hQ).dite measurable_const hD
  convert hmi using 1
  funext q
  exact parabolicDuhamelIntegrand_eq_master K hΩ g (fun r =>
    hgm.comp (measurable_const.prodMk measurable_id)) q.1 q.2

/-- The integrand vanishes at source times whose slice of the source is zero. -/
theorem parabolicDuhamelIntegrand_eq_zero_of_slice g
    (hg : ∀ r, Measurable (fun v => g (r, v))) p r
    (h0 : ∀ v, g (r, v) = 0) : parabolicDuhamelIntegrand K hΩ g p r = 0 := by
  rw [parabolicDuhamelIntegrand_eq_master K hΩ g hg]
  split_ifs
  · simp [parabolicMasterIntegral, h0]
  · exact rfl

section
variable (T : ℝ) (g : TimeVelocity d → ℝ) (hg : ∀ r, Measurable (fun v : PDE.Vec d => g (r, v)))
  (hgn : ∀ p, 0 ≤ g p)
include hg hgn

/-- The potential of a nonnegative source is nonnegative. -/
theorem parabolicDuhamelPotential_nonneg
    p : 0 ≤ parabolicDuhamelPotential K hΩ T g p :=
  integral_nonneg (parabolicDuhamelIntegrand_nonneg K hΩ g hg hgn p)

/-- Contraction gives the Duhamel estimate `W ≤ (T - s) C` for `g ≤ C`. -/
theorem parabolicDuhamelPotential_le
    C (hgb : ∀ p, g p ≤ C) p (hp : p.1 ≤ T) :
    parabolicDuhamelPotential K hΩ T g p ≤ (T - p.1) * C := by
  have hnon := parabolicDuhamelPotential_nonneg K hΩ T g hg hgn p
  have hn := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Ioc p.1 T)) (Filter.Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (parabolicDuhamelIntegrand_nonneg K hΩ g hg hgn p r)]
      exact parabolicDuhamelIntegrand_le K hΩ g hg hgn C hgb p r)
  unfold parabolicDuhamelPotential at hnon ⊢
  rw [Real.norm_eq_abs, abs_of_nonneg hnon] at hn
  simpa [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp), mul_comm] using hn

end

/-- At and after the terminal time the potential vanishes. -/
theorem parabolicDuhamelPotential_eq_zero_of_terminal_le T g
    p (hp : T ≤ p.1) : parabolicDuhamelPotential K hΩ T g p = 0 := by
  rw [parabolicDuhamelPotential, Ioc_eq_empty_of_le hp, Measure.restrict_empty,
    integral_zero_measure]

/-- Outside the open starting fiber the zero extension vanishes. -/
theorem parabolicDuhamelPotential_eq_zero_of_not_mem T g
    p (hp : p.2 ∉ movingDomain Ω γ p.1) :
    parabolicDuhamelPotential K hΩ T g p = 0 := by
  have hz := by
    funext r
    exact parabolicDuhamelIntegrand_of_not_valid K hΩ g p r (hp ·.2)
  simp [parabolicDuhamelPotential, hz]

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Source slices and their classical solutions

For a smooth compactly supported source `g` with `tsupport g ⊆ U₀ = {(s,v) : s < T, v ∈ Ω_s}`,
each slice `g(r,·)` is a smooth compact terminal datum on the moving domain at time `r`.  The
supplied parabolic marginal bundle then provides the classical solution `V_r` with terminal value
`g(r,·)` and zero lateral values, and `V_r` is the marginal-kernel source integral.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped ENNReal ProbabilityTheory

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- The open starting set `U₀ = {(s,v) : s < T, v ∈ Ω_s}` of the Duhamel potential. -/
def duhamelFiber (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d) (T : ℝ) : Set (TimeVelocity d) :=
  {p | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1}

/-- The closed region `{(s,v) : s ≤ T, v ∈ closure Ω_s}` carrying the continuous extension. -/
def duhamelClosedFiber (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d) (T : ℝ) :
    Set (TimeVelocity d) :=
  {p | p.1 ≤ T ∧ p.2 ∈ closure (movingDomain Ω γ p.1)}

/-- The open past cylinder at the source time `r`. -/
def sliceOpenCylinder (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d) (r : ℝ) :
    Set (TimeVelocity d) :=
  ParabolicProbe.scalarPastOpenCylinder Ω γ r

/-- The closed past cylinder at the source time `r`. -/
def sliceClosedCylinder (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d) (r : ℝ) :
    Set (TimeVelocity d) :=
  ParabolicProbe.scalarPastClosedCylinder Ω γ r

/-- The fiber `U₀` is open when the curve is continuous and the base domain is open. -/
theorem isOpen_duhamelFiber (hΩ : IsOpen Ω) (hγ : Continuous γ) T :
    IsOpen (duhamelFiber Ω γ T) := by
  have h1 := hΩ.preimage
    (continuous_snd.sub (hγ.comp continuous_fst))
  have h2 : IsOpen {p : TimeVelocity d | p.1 < T} := isOpen_lt continuous_fst continuous_const
  convert h2.inter h1 using 1
  ext p
  simp
  change _ ∧ _ ∈ PDE.translateSet (γ p.1) Ω ↔ _
  rw [PDE.mem_translateSet_iff_sub_mem]

/-- The slice `v ↦ g(r,v)` of a continuous compactly supported source, as a bounded Borel
function. -/
def sliceBorel (g : TimeVelocity d → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) (r : ℝ) :
    BoundedBorel (PDE.Vec d) :=
  ⟨fun v => g (r, v), (hg.comp (continuous_const.prodMk continuous_id)).measurable, by
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
    refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
    simpa only [Real.norm_eq_abs] using (hC (r, v)).trans (le_max_left _ _)⟩

variable (K : MovingFiberKernel Ω γ)

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Weak integration by parts for `z`-independent functions

A function `w` of `(σ, v)` that is smooth on an open set `D` gives a function `w ∘ π` of the
packed point `(σ, v, z)` that is smooth on `π ⁻¹' D`.  Against a compactly supported smooth test
`ψ` in `π ⁻¹' D`, the transported adjoint `Lop^*` satisfies
`∫ (w ∘ π) Lop^* ψ = ∫ (P₀ w ∘ π) ψ`, where `P₀ = ∂_σ + B : D_v²` is the parabolic operator.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology

variable {d : ℕ}

/-- The projection `(σ, v, z) ↦ (σ, v)` of packed evolution space onto time and velocity. -/
def evolutionToTimeVelocity (d : ℕ) : EvolutionVec d →L[ℝ] TimeVelocity d :=
  (Evolution.timeCoord d).prod (diffusedCoord d)

theorem timeCoord_basisT : Evolution.timeCoord d basisT = 1 := rfl

theorem timeCoord_basisV j :
    Evolution.timeCoord d (basisV j) = 0 := rfl

theorem timeCoord_basisZ l :
    Evolution.timeCoord d (basisZ l) = 0 := rfl

theorem evolutionToTimeVelocity_basisT :
    evolutionToTimeVelocity d basisT = (1, 0) := by
  simp [basisT, evolutionToTimeVelocity]

theorem diffusedCoord_basisV j :
    diffusedCoord d (basisV j) = PDE.basisVec j := by
  simp [basisV]
  rfl

theorem evolutionToTimeVelocity_line x w
    (hw : Evolution.timeCoord d w = 0) (t : ℝ) :
    evolutionToTimeVelocity d (x + t • w) =
      ((evolutionToTimeVelocity d x).1,
        (evolutionToTimeVelocity d x).2 + t • diffusedCoord d w) := by
  simp [evolutionToTimeVelocity, map_add, map_smul, hw, Prod.smul_mk, smul_zero,
    Prod.mk_add_mk, add_zero]

section
variable {w : TimeVelocity d → ℝ} {D : Set (TimeVelocity d)} (hw : IsScalarC12On w D)
  {x v : EvolutionVec d} (hx : evolutionToTimeVelocity d x ∈ D) (hv : Evolution.timeCoord d v = 0)
include hw hx hv

/-- Spatial line derivatives of a `z`-independent function. -/
theorem hasLineDerivAt_zIndep_spatial :
    HasLineDerivAt ℝ (w ∘ evolutionToTimeVelocity d)
      (PDE.vecDot (scalarSpatialGradient w (evolutionToTimeVelocity d x))
        (diffusedCoord d v)) x v := by
  have h := ((hw.spatialSlice_contDiffAt hx).differentiableAt (by norm_num)).hasFDerivAt
    |>.hasLineDerivAt (diffusedCoord d v)
  rw [PDE.fderiv_apply_eq_vecDot_classicalGradient] at h
  unfold HasLineDerivAt at h ⊢
  simpa only [Function.comp_def, evolutionToTimeVelocity_line x v hv,
    scalarSpatialGradient] using! h

end

/-- **Weak form for `z`-independent smooth functions.**  For `w` smooth on the open set `D`
and a smooth compactly supported test `ψ` supported in `π ⁻¹' D`,
`∫ (w ∘ π) Lop^* ψ = ∫ (P₀ w ∘ π) ψ` with `P₀ = ∂_σ + B : D_v²`. -/
theorem integral_transportedAdjoint_zIndep {B'}
    (hB : IsSmoothFullKineticCoefficient (zIndependentCoefficient B'))
    {b} (hb : IsSmoothDrift b)
    {D} (hD : IsOpen D) {w}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w D)
    {ψ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ evolutionToTimeVelocity d ⁻¹' D) :
    (∫ x in evolutionToTimeVelocity d ⁻¹' D, w (evolutionToTimeVelocity d x) *
        transportedAdjoint (zIndependentCoefficient B') b ψ x) =
      ∫ x in evolutionToTimeVelocity d ⁻¹' D,
        scalarParabolicOperator B' (fun _ _ => 0) w (evolutionToTimeVelocity d x) * ψ x := by
  have hu :=
    isScalarC12On_of_isOpen_contDiffOn_two hD (hw.of_le (by norm_num))
  set Qp := evolutionToTimeVelocity d with hQp
  have hQc := Qp.continuous
  let T := fun x => scalarTimeDerivative w (Qp x)
  let V := fun i x => scalarSpatialGradient w (Qp x) i
  let Z : Fin d → EvolutionVec d → ℝ := fun _ _ => 0
  let H := fun i j x => scalarSpatialHessian w (Qp x) i j
  let K : Fin d → EvolutionVec d → ℝ := fun _ _ => 0
  have hmaps : Set.MapsTo Qp (Qp ⁻¹' D) D := fun x hx => hx
  have hdH : ∀ i j x, x ∈ Qp ⁻¹' D → HasLineDerivAt ℝ (V i) (H i j x) x (basisV j) := by
    intro i j x hx
    have h :
      HasLineDerivAt ℝ (fun y => scalarSpatialGradient w (evolutionToTimeVelocity d y) i)
      (scalarSpatialHessian w (evolutionToTimeVelocity d x) j i) x (basisV j) := by
      have hc2 := hu.spatialSlice_contDiffAt hx
      have hd :=
        (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have h := (hd.clm_apply (differentiableAt_const (PDE.basisVec i))).hasFDerivAt
        |>.hasLineDerivAt (PDE.basisVec j)
      have he : fderiv ℝ (fun y => fderiv ℝ
          (fun y => w ((evolutionToTimeVelocity d x).1, y)) y (PDE.basisVec i))
          (evolutionToTimeVelocity d x).2 (PDE.basisVec j) =
          scalarSpatialHessian w (evolutionToTimeVelocity d x) j i := by
        have hz : fderiv ℝ (fun _ => PDE.basisVec i)
            (evolutionToTimeVelocity d x).2 = 0 := (hasFDerivAt_const (PDE.basisVec i) _).fderiv
        rw [fderiv_clm_apply hd (differentiableAt_const (PDE.basisVec i))]
        erw [hz]
        simpa only [ContinuousLinearMap.comp_zero, zero_add,
          ContinuousLinearMap.flip_apply] using! (scalarSpatialHessian_eq_secondFDeriv hc2 j i).symm
      rw [he] at h
      unfold HasLineDerivAt at h ⊢
      simpa only [evolutionToTimeVelocity_line x (basisV j) (timeCoord_basisV j), diffusedCoord_basisV j,
        scalarSpatialGradient, PDE.classicalGradient] using! h
    have he : scalarSpatialHessian w (Qp x) j i = H i j x :=
      congrFun (congrFun (scalarSpatialHessian_isSymm_of_c12 hu hx) i) j
    rw [he] at h
    exact h
  have key := integral_regularizedAdjoint_of_jets (U := Qp ⁻¹' D) (zIndependentCoefficient B') b
    0 hB hb (w ∘ Qp) T V Z H K (hu.continuousOn.comp hQc.continuousOn hmaps) (hu.continuousOn_scalarTimeDerivative.comp hQc.continuousOn hmaps) (fun i =>
      (continuous_apply i).comp_continuousOn
        (hu.continuousOn_scalarSpatialGradient.comp hQc.continuousOn hmaps)) (fun _ => continuousOn_const)
    (fun i j =>
      (show Continuous (fun A : PDE.Mat d => A i j) from
        (continuous_apply j).comp (continuous_apply i)).comp_continuousOn
          (hu.continuousOn_scalarSpatialHessian.comp hQc.continuousOn hmaps)) (fun _ => continuousOn_const) (fun x hx =>
      by
        simpa only [ContinuousLinearMap.comp_apply, evolutionToTimeVelocity_basisT,
          ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, one_smul, map_zero, add_zero] using
            ((scalarC12_hasFDerivAt hD hu hx).comp x
              (evolutionToTimeVelocity d).hasFDerivAt).hasLineDerivAt basisT) (by
      intro i x hx
      have h := hasLineDerivAt_zIndep_spatial hu hx (timeCoord_basisV i)
      rw [diffusedCoord_basisV, PDE.vecDot_basisVec_right] at h
      exact h) (by
      intro i x hx
      have h := hasLineDerivAt_zIndep_spatial hu hx (timeCoord_basisZ i)
      have hz : diffusedCoord d (basisZ i) = 0 := by
        simp [basisZ]
      rw [hz] at h
      simpa [PDE.vecDot] using h) hdH (fun i x _ => (hasFDerivAt_const (0 : ℝ) x).hasLineDerivAt _) ψ hψ hc hs
  have hreg : ∀ x, regularizedAdjoint (zIndependentCoefficient B') b 0 ψ x =
      transportedAdjoint (zIndependentCoefficient B') b ψ x := fun x => by
    simp [regularizedAdjoint]
  simp only [hreg] at key
  refine key.trans ?_
  refine setIntegral_congr_fun (hD.preimage hQc).measurableSet fun x hx => ?_
  congr 1
  simp only [T, H, Z, K, mul_zero, Finset.sum_const_zero, add_zero,
    scalarParabolicOperator_apply, matrixContraction, PDE.vecDot, zIndependentCoefficient_apply]
  simp [hQp, evolutionToTimeVelocity]

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open scoped Topology

/-!
# A smooth terminal-layer cutoff

`layerStep` is a smooth step, `0` on `(-∞,1]` and `1` on `[2,∞)`; `layerKernel` is its
derivative, a continuous function supported in `[1,2]` with total mass `1`.  The rescaled kernels
`t ↦ h⁻¹ layerKernel ((r - t)/h)` approximate the point mass at `t = r` from the left.  We prove
the affine substitution identity used to pass to the limit `h → 0`.
-/

/-- A smooth step: `0` on `(-∞, 1]`, `1` on `[2, ∞)`. -/
def layerStep (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

/-- The derivative of the smooth step, supported in `[1,2]` with total mass one. -/
def layerKernel : ℝ → ℝ := deriv layerStep

theorem contDiff_layerStep : ContDiff ℝ (⊤ : ℕ∞) layerStep :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem layerStep_of_le {s} (h : s ≤ 1) : layerStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem layerStep_of_ge {s} (h : 2 ≤ s) : layerStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem hasDerivAt_layerStep s : HasDerivAt layerStep (layerKernel s) s :=
  ((contDiff_layerStep.differentiable (by simp)) s).hasDerivAt

theorem continuous_layerKernel : Continuous layerKernel :=
  contDiff_layerStep.continuous_deriv (by simp)

theorem layerKernel_eq_zero_of_le {s} (h : s ≤ 1) : layerKernel s = 0 := by
  have hz : ∀ x ∈ Iio 1, layerKernel x = 0 := by
    intro x hx
    have hev : layerStep =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using layerStep_of_le (le_of_lt hy)
    exact (hev.deriv_eq).trans (deriv_const _ _)
  have := closure_minimal hz (isClosed_eq continuous_layerKernel continuous_const)
  rw [closure_Iio] at this
  exact this h

theorem layerKernel_eq_zero_of_ge {s} (h : 2 ≤ s) : layerKernel s = 0 := by
  have hz : ∀ x ∈ Ioi 2, layerKernel x = 0 := by
    intro x hx
    have hev : layerStep =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using layerStep_of_ge (le_of_lt hy)
    exact (hev.deriv_eq).trans (deriv_const _ _)
  have := closure_minimal hz (isClosed_eq continuous_layerKernel continuous_const)
  rw [closure_Ioi] at this
  exact this h

theorem hasCompactSupport_layerKernel : HasCompactSupport layerKernel := by
  apply HasCompactSupport.intro (isCompact_Icc)
  intro x hx
  by_cases h : x ≤ 1
  · exact layerKernel_eq_zero_of_le h
  · exact layerKernel_eq_zero_of_ge (by
      by_contra h2
      exact hx ⟨le_of_lt (not_le.1 h), le_of_lt (not_le.1 h2)⟩)

theorem integrable_layerKernel : Integrable layerKernel :=
  continuous_layerKernel.integrable_of_hasCompactSupport hasCompactSupport_layerKernel

/-- The smooth step has total derivative mass one. -/
theorem integral_layerKernel : ∫ s, layerKernel s = 1 := by
  have := integral_of_hasDerivAt_of_tendsto hasDerivAt_layerStep integrable_layerKernel (by
    apply tendsto_const_nhds.congr'
    filter_upwards [Iic_mem_atBot 1] with y hy using (layerStep_of_le hy).symm) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ici_mem_atTop 2] with y hy using (layerStep_of_ge hy).symm)
  simpa using this

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Time cutoffs and the transported adjoint

For a smooth function `χ` of the time coordinate alone,
`Lop^*(χ(σ) ψ) = χ(σ) Lop^* ψ - χ'(σ) ψ`, and `Lop^* ψ` vanishes off the topological support of
`ψ`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology

variable {d : ℕ}

/-- Product rule for a time cutoff. -/
theorem fderiv_cutoff_mul {χ} (hχ : Differentiable ℝ χ) {f}
    {x} (hf : DifferentiableAt ℝ f x) v :
    fderiv ℝ (fun y => χ (Evolution.timeCoord d y) * f y) x v =
      χ (Evolution.timeCoord d x) * fderiv ℝ f x v +
        deriv χ (Evolution.timeCoord d x) * Evolution.timeCoord d v * f x := by
  have hc : HasFDerivAt (fun y => χ (Evolution.timeCoord d y))
      (deriv χ (Evolution.timeCoord d x) • Evolution.timeCoord d) x :=
    (hχ _).hasDerivAt.comp_hasFDerivAt x (Evolution.timeCoord d).hasFDerivAt
  rw [(hc.fun_mul hf.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The cutoff commutation formula for the transported adjoint. -/
theorem transportedAdjoint_cutoff_mul {B} {b}
    (hB : IsSmoothFullKineticCoefficient B) {χ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {ψ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) x :
    transportedAdjoint B b (fun y => χ (Evolution.timeCoord d y) * ψ y) x =
      χ (Evolution.timeCoord d x) * transportedAdjoint B b ψ x -
        deriv χ (Evolution.timeCoord d x) * ψ x := by
  have hχd := hχ.differentiable (by simp)
  have hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j) :=
    fun i j => (hB i j).comp (evolutionProdCLE d).contDiff
  have hF :=
    fun i j => (hA i j).mul hψ
  have hψd := differentiableAt_of_contDiff hψ
  unfold transportedAdjoint
  have t3 : ∀ l, fderiv ℝ (fun y => χ (Evolution.timeCoord d y) * ψ y) x (basisZ l) =
      χ (Evolution.timeCoord d x) * fderiv ℝ ψ x (basisZ l) := by
    intro l
    rw [fderiv_cutoff_mul hχd (hψd x), timeCoord_basisZ]
    ring
  have t2 : ∀ i j, fderiv ℝ (fun y => fderiv ℝ (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j *
        (χ (Evolution.timeCoord d w) * ψ w)) y (basisV j)) x (basisV i) =
      χ (Evolution.timeCoord d x) * fderiv ℝ (fun y => fderiv ℝ (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
        (basisV j)) x (basisV i) := by
    intro i j
    have hin : (fun y => fderiv ℝ (fun w : EvolutionVec d =>
        B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j *
          (χ (Evolution.timeCoord d w) * ψ w)) y (basisV j)) =
        fun y => χ (Evolution.timeCoord d y) * fderiv ℝ (fun w : EvolutionVec d =>
          B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
            (basisV j) := by
      funext y
      have hfun : (fun w =>
          B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j *
            (χ (Evolution.timeCoord d w) * ψ w)) =
          fun w => χ (Evolution.timeCoord d w) * (B (Evolution.timeCoord d w)
            (diffusedCoord d w) (transportedCoord d w) i j * ψ w) := by
        funext w; ring
      rw [hfun, fderiv_cutoff_mul hχd ((hF i j).differentiable (by simp) y), timeCoord_basisV]
      ring
    rw [hin, fderiv_cutoff_mul hχd ((((fun i j => contDiff_fderiv_apply (hF i j) _) i j).differentiable (by simp)) x), timeCoord_basisV]
    ring
  simp only [t2, t3, (fderiv_cutoff_mul (d := d) hχd (hψd x) basisT), timeCoord_basisT]
  simp only [mul_left_comm _ (χ (Evolution.timeCoord d x)), ← Finset.mul_sum]
  ring

/-- The transported adjoint vanishes off the topological support of the test. -/
theorem transportedAdjoint_eq_zero_of_notMem_tsupport {B}
    {b} (ψ : EvolutionVec d → ℝ) {x}
    (hx : x ∉ tsupport ψ) : transportedAdjoint B b ψ x = 0 := by
  have hz : ∀ (φ : EvolutionVec d → ℝ) v, tsupport φ ⊆ tsupport ψ →
      fderiv ℝ φ x v = 0 := fun φ v hφ =>
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y v)
      (fun h => hx (hφ (tsupport_evolution_fderiv_apply φ v h)))
  have h2 : ∀ i j, fderiv ℝ (fun y => fderiv ℝ (fun w =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
        (basisV j)) x (basisV i) = 0 := by
    intro i j
    refine hz _ _ ?_
    intro y hy
    exact tsupport_mul_subset_right (tsupport_evolution_fderiv_apply _ (basisV j) hy)
  unfold transportedAdjoint
  simp_all

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Cut-off weak identity for one source slice

For one source time `r`, let `V` be the classical solution of `P₀ V = 0` in the open cylinder
`{s < r, v ∈ Ω_s}`.  Testing the transported adjoint against `Θ((r - σ)/h) ψ`, whose support lies
in the open cylinder, gives the cut-off weak identity
`∫ u Θ_h Lop^*ψ + ∫ u h⁻¹ Θ'_h ψ = 0` for the bounded Borel extension `u` of `V`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology

variable {d : ℕ}

section
variable {B : FullKineticCoefficient d}

/-- The transported adjoint of a smooth test is smooth. -/
theorem contDiff_transportedAdjoint {b}
    (hB : IsSmoothFullKineticCoefficient B) (hb : IsSmoothDrift b)
    {ψ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (transportedAdjoint B b ψ) := by
  refine (((contDiff_fderiv_apply hψ _).neg).add ?_).sub ?_
  · exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_fderiv_apply ((fun i j => contDiff_fderiv_apply ((fun i j => ((fun i j => (hB i j).comp (evolutionProdCLE d).contDiff) i j).mul hψ) i j) _) i j) _
  · refine ContDiff.sum fun l _ => ?_
    exact ((contDiff_pi.1 hb l).comp (diffusedCoord d).contDiff).mul
      (contDiff_fderiv_apply hψ _)

/-- The transported adjoint of a compactly supported test is compactly supported. -/
theorem hasCompactSupport_transportedAdjoint
    {b} {ψ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (transportedAdjoint B b ψ) :=
  HasCompactSupport.intro hc fun _ hx => transportedAdjoint_eq_zero_of_notMem_tsupport ψ hx

end

/-- The cutoff in the source-time variable. -/
def sliceCutoff (r h t : ℝ) : ℝ := layerStep ((r - t) / h)

theorem contDiff_sliceCutoff r h : ContDiff ℝ (⊤ : ℕ∞) (sliceCutoff r h) :=
  contDiff_layerStep.comp ((contDiff_const.sub contDiff_id).div_const h)

theorem deriv_sliceCutoff r h t :
    deriv (sliceCutoff r h) t = -(h⁻¹ * layerKernel ((r - t) / h)) := by
  have h2 := (hasDerivAt_layerStep ((r - t) / h)).comp t (by
    have := ((hasDerivAt_id t).const_sub r).div_const h
    simpa [div_eq_mul_inv] using this)
  have : deriv (sliceCutoff r h) t = layerKernel ((r - t) / h) * -h⁻¹ := h2.deriv
  rw [this]
  ring

/-- Where the cutoff is nonzero, the time is below `r - h`. -/
theorem lt_of_sliceCutoff_ne_zero {r h t} (hh : 0 < h) (hne : sliceCutoff r h t ≠ 0) :
    t < r - h := by
  by_contra hlt
  apply hne
  apply layerStep_of_le
  bound

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
