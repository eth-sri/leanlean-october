module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.EllipticityScaling
public import HypoellipticAleksandrov.KineticAleksandrov.Scaling.Calculus
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Conjugation of kernels by measurable equivalences

`kernelConj e f κ` is the kernel `x ↦ (κ (e x)).map f.symm`.  It is compatible with the
identity kernel and with kernel composition (`map_map` and Fubini for the bind).  `depMap`
pushes a kernel forward by a family of measurable equivalences that depends on the source
point, again as a kernel.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open MeasureTheory ProbabilityTheory

variable {α β γ α' β' γ' : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ']

/-- Conjugate a kernel `κ : α' → β'` by measurable equivalences `e : α ≃ᵐ α'`, `f : β ≃ᵐ β'`:
`x ↦ (κ (e x)).map f.symm`. -/
def kernelConj (e : α ≃ᵐ α') (f : β ≃ᵐ β') (κ : Kernel α' β') : Kernel α β :=
  (κ.comap e e.measurable).map f.symm

section
variable (e : α ≃ᵐ α')

theorem kernelConj_apply (f : β ≃ᵐ β') κ a :
    kernelConj e f κ a = (κ (e a)).map f.symm := by
  rw [kernelConj, Kernel.map_apply _ f.symm.measurable, Kernel.comap_apply]

theorem kernelConj_id :
    kernelConj e e Kernel.id = Kernel.id := by
  ext a : 1
  rw [kernelConj_apply, Kernel.id_apply, Kernel.id_apply]
  exact (Measure.map_dirac' e.symm.measurable (e a)).trans (by simp)

theorem kernelConj_comp (f : β ≃ᵐ β') (g : γ ≃ᵐ γ')
    κ η :
    kernelConj e g (η ∘ₖ κ) = kernelConj f g η ∘ₖ kernelConj e f κ := by
  ext a S hS
  rw [kernelConj_apply, Kernel.comp_apply, Kernel.comp_apply, kernelConj_apply,
    Measure.map_apply g.symm.measurable hS,
    Measure.bind_apply (g.symm.measurable hS) η.measurable.aemeasurable,
    Measure.bind_apply hS (kernelConj f g η).measurable.aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hS) f.symm.measurable]
  refine lintegral_congr fun y => ?_
  rw [kernelConj_apply, f.apply_symm_apply, Measure.map_apply g.symm.measurable hS]

end

/-- Push a kernel forward by a family of measurable equivalences depending on the source. -/
def depMap (κ : Kernel α β) [IsSFiniteKernel κ] (g : α → β ≃ᵐ β')
    (_hg : Measurable fun p : α × β => g p.1 p.2) : Kernel α β' :=
  (Kernel.id ×ₖ κ).map (fun p : α × β => g p.1 p.2)

theorem depMap_apply κ [IsSFiniteKernel κ] (g : α → β ≃ᵐ β')
    hg a :
    depMap κ g hg a = (κ a).map (g a) := by
  rw [depMap, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hg measurable_prodMk_left]
  rfl

end HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-!
# The pushed-forward moving-fiber kernel

For a kinetic affine scaling `Φ` and compatible moving domains, the original master kernel `K`
pushes forward to the rescaled kernel
`K̂.master q' = (K.master (Φ q')).map (Φ_{τ'})⁻¹`,
where `q' = (τ, (τ', (Y, Z)))` is a rescaled query and `Φ q'` is the corresponding original
query.  Its fixed-time fibre kernels are the conjugates of the original fibre kernels by the
state equivalences `Φ_τ : EvolutionState Ω' γ' τ ≃ᵐ EvolutionState Ω γ (σ₀ + a τ)`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open MeasureTheory ProbabilityTheory Set
open HypoellipticAleksandrov
open scoped ENNReal

/-- A measurable equivalence restricts to measurable equivalences of subtypes. -/
def measurableEquivSubtype {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) {p : α → Prop} {q : β → Prop} (h : ∀ x, p x ↔ q (e x)) :
    {x // p x} ≃ᵐ {y // q y} where
  toEquiv := e.toEquiv.subtypeEquiv h
  measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk

/-- Every master kernel is a finite kernel, by its sub-Markov bound. -/
instance isFiniteKernel_master {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
    (K : MovingFiberKernel Ω γ) : IsFiniteKernel K.master :=
  ⟨1, ENNReal.one_lt_top, fun q => by simpa using K.mass_le_one q⟩

namespace KineticAffineScaling

variable {d : ℕ} (Φ : KineticAffineScaling d)

/-- The change of variables on raw queries `(σ, (τ, (y, z)))`. -/
def rawQuery (q : RawEvolutionQuery d) : RawEvolutionQuery d :=
  (Φ.time q.1, (Φ.time q.2.1, (Φ.position q.2.2.1, Φ.transport q.1 q.2.2.2)))

theorem continuous_rawQuery : Continuous Φ.rawQuery := by
  unfold rawQuery time position transport
  fun_prop

theorem continuous_ambientSymm :
    Continuous (fun p : ℝ × EvolutionAmbientState d => (Φ.ambientEquiv p.1).symm p.2) := by
  simp only [ambientEquiv_symm_apply]
  unfold positionInv transportInv
  fun_prop

variable {Φ} {Ω Ω' : Set (PDE.Vec d)} {γ γ' : ℝ → PDE.Vec d}

/-- The change of variables on queries, rescaled to original. -/
def queryMap (h : Φ.MapsDomain Ω γ Ω' γ') (q : EvolutionQuery Ω' γ') :
    EvolutionQuery Ω γ :=
  ⟨Φ.rawQuery q.1, Φ.time_le_iff.2 q.2.1, (h.stateSet_mem_iff q.1.1 q.1.2.2).1 q.2.2⟩

theorem measurable_queryMap (h : Φ.MapsDomain Ω γ Ω' γ') : Measurable (queryMap h) :=
  Measurable.subtype_mk (Φ.continuous_rawQuery.measurable.comp measurable_subtype_coe)

theorem measurable_outEquiv Ω' (γ' : ℝ → PDE.Vec d) :
    Measurable (fun p : EvolutionQuery Ω' γ' × EvolutionAmbientState d =>
      (Φ.ambientEquiv p.1.1.2.1).symm p.2) :=
  Φ.continuous_ambientSymm.measurable.comp
    ((measurable_fst.comp (measurable_snd.comp (measurable_subtype_coe.comp
      measurable_fst))).prodMk measurable_snd)

/-- The pushed-forward master kernel. -/
def pushMaster (h : Φ.MapsDomain Ω γ Ω' γ') (K : MovingFiberKernel Ω γ) :
    Kernel (EvolutionQuery Ω' γ') (EvolutionAmbientState d) :=
  depMap (K.master.comap (queryMap h) (measurable_queryMap h))
    (fun q => (Φ.ambientEquiv q.1.2.1).symm) (measurable_outEquiv Ω' γ')

theorem pushMaster_apply (h : Φ.MapsDomain Ω γ Ω' γ') K
    q :
    pushMaster h K q = (K.master (queryMap h q)).map (Φ.ambientEquiv q.1.2.1).symm := by
  rw [pushMaster, depMap_apply, Kernel.comap_apply]

/-- The pushed-forward moving-fiber kernel
`K̂.master q' = (K.master (Φ q')).map (Φ_{τ'})⁻¹`. -/
def pushKernel (h : Φ.MapsDomain Ω γ Ω' γ') (K : MovingFiberKernel Ω γ) :
    MovingFiberKernel Ω' γ' where
  master := pushMaster h K
  terminal_support := by
    intro q
    rw [pushMaster_apply]
    have hset : (Φ.ambientEquiv q.1.2.1).symm ⁻¹' evolutionStateSet Ω' γ' q.1.2.1 =
        evolutionStateSet Ω γ (Φ.time q.1.2.1) := by
      ext x
      rw [mem_preimage, h.stateSet_mem_iff, MeasurableEquiv.apply_symm_apply]
    rw [(Φ.ambientEquiv q.1.2.1).symm.measurableEmbedding.restrict_map, hset]
    exact congrArg (Measure.map _) (K.terminal_support (queryMap h q))
  mass_le_one := by
    intro q
    rw [pushMaster_apply, Measure.map_apply (Φ.ambientEquiv q.1.2.1).symm.measurable
      MeasurableSet.univ, preimage_univ]
    exact K.mass_le_one (queryMap h q)

/-- **Master pushforward**: `K̂.master q' = (K.master (Φ q')).map (Φ_{τ'})⁻¹`. -/
theorem pushKernel_master_apply (h : Φ.MapsDomain Ω γ Ω' γ') K
    q :
    (pushKernel h K).master q =
      (K.master (queryMap h q)).map (Φ.ambientEquiv q.1.2.1).symm :=
  pushMaster_apply h K q

/-- The change of variables on moving fibre states, hat to original. -/
def stateEquiv (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ) :
    EvolutionState Ω' γ' τ ≃ᵐ EvolutionState Ω γ (Φ.time τ) :=
  measurableEquivSubtype (Φ.ambientEquiv τ) (h.stateSet_mem_iff τ)

/-- **Fibre pushforward**: the fixed-time fibre kernel of `K̂` is the conjugate of that of
`K` by the state equivalences. -/
theorem fiberKernel_pushKernel h (K : MovingFiberKernel Ω γ)
    hΩ hΩ' τ τ' hττ'
    (p : EvolutionState Ω' γ' τ) :
    (pushKernel h K).fiberKernel hΩ' τ τ' hττ' p =
      (K.fiberKernel hΩ (Φ.time τ) (Φ.time τ') (Φ.time_le_iff.2 hττ')
        (stateEquiv h τ p)).map (stateEquiv h τ').symm := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_evolutionStateSet (γ := γ') hΩ' τ')
  rw [← hemb.comap_map ((pushKernel h K).fiberKernel hΩ' τ τ' hττ' p),
    ← hemb.comap_map ((K.fiberKernel hΩ (Φ.time τ) (Φ.time τ') (Φ.time_le_iff.2 hττ')
      (stateEquiv h τ p)).map (stateEquiv h τ').symm)]
  congr 1
  rw [MovingFiberKernel.map_fiberKernel_eq_master, Measure.map_map measurable_subtype_coe
    (stateEquiv h τ').symm.measurable]
  have hcomp : ((↑) : EvolutionState Ω' γ' τ' → EvolutionAmbientState d) ∘
      (stateEquiv h τ').symm =
      (Φ.ambientEquiv τ').symm ∘ ((↑) : EvolutionState Ω γ (Φ.time τ') →
        EvolutionAmbientState d) := rfl
  rw [hcomp, ← Measure.map_map (Φ.ambientEquiv τ').symm.measurable measurable_subtype_coe,
    MovingFiberKernel.map_fiberKernel_eq_master, pushKernel_master_apply,
    queryMap]
  rfl

end KineticAffineScaling

end HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-!
# Classical terminal solutions under an affine change of variables

For compatible moving domains, `u` is a classical terminal solution of the original problem
with terminal datum `F` if and only if `u ∘ Φ` is one for the rescaled data with the
terminal datum `F ∘ Φ_τ`.  Every clause of `IsClassicalTerminalSolution` (boundedness,
continuity, smoothness, the equation, terminal values, lateral values) is transported by
the chain rule `Scaling.Calculus` and the cylinder identities of `Scaling.Cylinders`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open MeasureTheory Set
open HypoellipticAleksandrov

namespace KineticAffineScaling

variable {d : ℕ} (Φ : KineticAffineScaling d)

/-! ### Transport of quantifiers and regularity -/

section
variable {S S' : Set (KineticPoint d)} (hS : ∀ p, p ∈ S' ↔ Φ.point p ∈ S)
include hS

theorem forall_mem_iff
    {f : KineticPoint d → Prop} : (∀ p ∈ S', f (Φ.point p)) ↔ ∀ p ∈ S, f p := by
  constructor
  · intro h p hp
    have hmem := (hS _).2 (by rwa [Φ.point_pointInv])
    simpa [Φ.point_pointInv] using h _ hmem
  · intro h p hp
    exact h _ ((hS p).1 hp)

theorem continuousOn_iff
    {u : KineticPoint d → ℝ} :
    ContinuousOn (fun p => u (Φ.point p)) S' ↔ ContinuousOn u S := by
  constructor
  · intro h
    have := h.comp Φ.continuous_pointInv.continuousOn (fun p hp =>
      (hS _).2 (by rwa [Φ.point_pointInv]))
    refine this.congr ?_
    intro p _
    simp [Function.comp_apply, Φ.point_pointInv]
  · intro h
    exact h.comp Φ.continuous_point.continuousOn (fun p ↦ (hS p).1)

end

theorem contDiffOn_raw_iff {S S'}
    (hS : ∀ q, q ∈ S' ↔ Φ.raw q ∈ S) {g : ℝ × (PDE.Vec d × PDE.Vec d) → ℝ} :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => g (Φ.raw q)) S' ↔ ContDiffOn ℝ (⊤ : ℕ∞) g S := by
  constructor
  · intro h
    have := h.comp Φ.contDiff_rawInv.contDiffOn (fun q hq =>
      (hS _).2 (by rwa [Φ.raw_rawInv]))
    refine this.congr ?_
    intro q _
    simp [Function.comp_apply, Φ.raw_rawInv]
  · intro h
    exact h.comp Φ.contDiff_raw.contDiffOn (fun q ↦ (hS q).1)

variable {Ω Ω' : Set (PDE.Vec d)} {γ γ' : ℝ → PDE.Vec d}

/-- **Classical solutions are transported by the change of variables.**  If the moving
domains correspond, `Ω` is open, `γ` is continuous, and the terminal data correspond
(`F' = F ∘ Φ_τ`), then `u ∘ Φ` is a classical terminal solution for the rescaled data
(`B̂`, `b̂`, `Ω'`, `γ'`, `τ`, `F'`) exactly when `u` is one for `(B, b, Ω, γ, σ₀ + a τ, F)`. -/
theorem isClassicalTerminalSolution_comp_point_iff
    (h : Φ.MapsDomain Ω γ Ω' γ') (hΩ : IsOpen Ω) (hγ : Continuous γ)
    B b τ
    F F'
    (hF : ∀ x, F' x = F (Φ.ambientEquiv τ x)) u :
    IsClassicalTerminalSolution Ω' γ' (Φ.coefficient B) (Φ.drift b) τ F'
        (fun p => u (Φ.point p)) ↔
      IsClassicalTerminalSolution Ω γ B b (Φ.time τ) F u := by
  have c1 : (∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ evolutionPastClosedCylinder Ω' γ' τ,
        |u (Φ.point p)| ≤ C) ↔
      (∃ C, 0 ≤ C ∧ ∀ p ∈ evolutionPastClosedCylinder Ω γ (Φ.time τ), |u p| ≤ C) := by
    refine exists_congr fun C => and_congr_right fun _ => ?_
    exact Φ.forall_mem_iff (f := fun q => |u q| ≤ C) (h.mem_closedCylinder_iff τ)
  have c2 : ContinuousOn (fun p => u (Φ.point p)) (evolutionPastClosedCylinder Ω' γ' τ) ↔
      ContinuousOn u (evolutionPastClosedCylinder Ω γ (Φ.time τ)) :=
    Φ.continuousOn_iff (h.mem_closedCylinder_iff τ)
  have c3 :=
    Φ.contDiffOn_raw_iff (g := rawLift u) (h.mem_interiorRaw_iff τ)
  have hnhds : ∀ p : KineticPoint d, p ∈ evolutionPastOpenCylinder Ω' γ' τ →
      evolutionPastInteriorRaw Ω γ (Φ.time τ) ∈
        nhds (rawPoint (Φ.point p)) := by
    intro p hp
    refine (show IsOpen (evolutionPastInteriorRaw Ω γ (Φ.time τ)) from by
        have h : evolutionPastInteriorRaw Ω γ (Φ.time τ) =
            {q : ℝ × (PDE.Vec d × PDE.Vec d) | q.1 < Φ.time τ} ∩
              (fun q => q.2.1 - γ q.1) ⁻¹' Ω := by
          ext q
          simp [evolutionPastInteriorRaw, mem_ofPred_eq, mem_inter_iff, mem_preimage,
            mem_movingDomain_iff]
        rw [h]
        refine (isOpen_lt continuous_fst continuous_const).inter (hΩ.preimage ?_)
        exact (continuous_fst.comp continuous_snd).sub (hγ.comp continuous_fst)).mem_nhds ?_
    have := (h.mem_openCylinder_iff τ p).1 hp
    exact this
  have c4 : ContDiffOn ℝ (⊤ : ℕ∞) (rawLift u) (evolutionPastInteriorRaw Ω γ (Φ.time τ)) →
      ((∀ p ∈ evolutionPastOpenCylinder Ω' γ' τ,
        transportedForwardOperator (Φ.coefficient B) (Φ.drift b) (fun p => u (Φ.point p)) p = 0)
        ↔ ∀ p ∈ evolutionPastOpenCylinder Ω γ (Φ.time τ),
          transportedForwardOperator B b u p = 0) := by
    intro hsm
    have hop : ∀ p ∈ evolutionPastOpenCylinder Ω' γ' τ,
        transportedForwardOperator (Φ.coefficient B) (Φ.drift b) (fun p => u (Φ.point p)) p =
          Φ.a * transportedForwardOperator B b u (Φ.point p) := by
      intro p hp
      refine transportedForwardOperator_comp_point Φ B b ?_
      exact (hsm.contDiffAt (hnhds p hp)).of_le (by norm_cast)
    have key : (∀ p ∈ evolutionPastOpenCylinder Ω' γ' τ,
        transportedForwardOperator (Φ.coefficient B) (Φ.drift b) (fun p => u (Φ.point p)) p = 0)
        ↔ ∀ p ∈ evolutionPastOpenCylinder Ω' γ' τ,
          transportedForwardOperator B b u (Φ.point p) = 0 := by
      refine forall_congr' fun p => forall_congr' fun hp => ?_
      rw [hop p hp]
      exact mul_eq_zero.trans (or_iff_right Φ.a_pos.ne')
    rw [key]
    exact Φ.forall_mem_iff (f := fun q => transportedForwardOperator B b u q = 0)
      (h.mem_openCylinder_iff τ)
  have c5 : (∀ p ∈ evolutionTerminalClosure Ω' γ' τ, u (Φ.point p) = F' (p.position, p.velocity))
      ↔ ∀ p ∈ evolutionTerminalClosure Ω γ (Φ.time τ), u p = F (p.position, p.velocity) := by
    have hFp : ∀ p ∈ evolutionTerminalClosure Ω' γ' τ,
        F' (p.position, p.velocity) = F ((Φ.point p).position, (Φ.point p).velocity) := by
      intro p hp
      rw [hF]
      simp [point, hp.1]
    rw [forall_congr' fun p => forall_congr' fun hp => by rw [hFp p hp]]
    exact Φ.forall_mem_iff
      (f := fun q => u q = F (q.position, q.velocity)) (h.mem_terminalClosure_iff τ)
  have c6 :=
    Φ.forall_mem_iff (f := fun q => u q = 0) (h.mem_lateralFrontier_iff τ)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hsm := c3.1 h3
    exact ⟨c1.1 h1, c2.1 h2, hsm, (c4 hsm).1 h4, c5.1 h5, c6.1 h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨c1.2 h1, c2.2 h2, c3.2 h3, (c4 h3).2 h4, c5.2 h5, c6.2 h6⟩

end KineticAffineScaling

end HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-!
# Transport of the terminal evolution under an affine change of variables

If `(S, K)` realizes the terminal evolution for the data `(Ω, γ, B, b)` and `Φ` is a kinetic
affine scaling with compatible moving domains, then the pushed-forward pair
`(Ŝ, K̂)` (`K̂.master q' = (K.master (Φ q')).map (Φ_{τ'})⁻¹`, `Ŝ` by integration against `K̂`)
realizes the terminal evolution for the rescaled data `(Ω', γ', Φ.coefficient B, Φ.drift b)`.

Every clause of `RealizesTerminalEvolution` is proved by change of variables: classical
solutions transform by the chain rule (`Scaling.Solutions`), uniqueness is inherited from the
original, and endpoint and composition follow from `kernelConj_id`, `kernelConj_comp`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open MeasureTheory ProbabilityTheory Set
open HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo (boundedBorel_integrable)
open scoped ENNReal

section
variable {n : ℕ} {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n}

/-- The terminal operator family obtained by integrating bounded Borel data against the
fibre kernels of `K`. -/
def fiberOperator
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) : TerminalOperatorFamily Ω γ :=
  fun σ τ hστ =>
    { toFun := fun f =>
        ⟨fun p => ∫ q, f q ∂K.fiberKernel hΩ σ τ hστ p,
          ⟨(StronglyMeasurable.integral_kernel (κ := K.fiberKernel hΩ σ τ hστ)
              f.measurable.stronglyMeasurable).measurable, by
            obtain ⟨C, hC, hb⟩ := f.exists_bound
            refine ⟨C, hC, fun p => ?_⟩
            have : IsFiniteMeasure (K.fiberKernel hΩ σ τ hστ p) :=
              ⟨(K.fiberKernel_mass_le_one hΩ σ τ hστ p).trans_lt ENNReal.one_lt_top⟩
            have h1 := norm_integral_le_of_norm_le_const (μ := K.fiberKernel hΩ σ τ hστ p)
              (f := f) (C := C) (Filter.Eventually.of_forall fun x => by
                simpa only [Real.norm_eq_abs] using hb x)
            have h2 : (K.fiberKernel hΩ σ τ hστ p).real univ ≤ 1 := by
              rw [measureReal_def]
              simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
                (K.fiberKernel_mass_le_one hΩ σ τ hστ p)
            calc |∫ q, f q ∂K.fiberKernel hΩ σ τ hστ p|
                = ‖∫ q, f q ∂K.fiberKernel hΩ σ τ hστ p‖ := (Real.norm_eq_abs _).symm
              _ ≤ C * (K.fiberKernel hΩ σ τ hστ p).real univ := h1
              _ ≤ C * 1 := by gcongr
              _ = C := mul_one C⟩⟩
      map_add' := by
        intro f g
        apply BoundedBorel.ext
        intro p
        have : IsFiniteMeasure (K.fiberKernel hΩ σ τ hστ p) :=
          ⟨(K.fiberKernel_mass_le_one hΩ σ τ hστ p).trans_lt ENNReal.one_lt_top⟩
        exact integral_add (boundedBorel_integrable f _) (boundedBorel_integrable g _)
      map_smul' := by
        intro c f
        apply BoundedBorel.ext
        intro p
        exact integral_smul c f }

theorem fiberOperator_apply
    (K : MovingFiberKernel Ω γ) hΩ σ τ hστ
    f p :
    fiberOperator K hΩ σ τ hστ f p = ∫ q, f q ∂K.fiberKernel hΩ σ τ hστ p := rfl

end

namespace KineticAffineScaling

variable {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (PDE.Vec d)}
  {γ γ' : ℝ → PDE.Vec d}

section
variable (h : Φ.MapsDomain Ω γ Ω' γ')
include h

/-- The fibre kernels of `K̂` are conjugates of those of `K`. -/
theorem fiberKernel_pushKernel_eq_conj K
    hΩ hΩ' τ τ' hττ' :
    (pushKernel h K).fiberKernel hΩ' τ τ' hττ' =
      kernelConj (stateEquiv h τ) (stateEquiv h τ')
        (K.fiberKernel hΩ (Φ.time τ) (Φ.time τ') (Φ.time_le_iff.2 hττ')) := by
  ext p : 1
  rw [kernelConj_apply]
  exact fiberKernel_pushKernel h K hΩ hΩ' τ τ' hττ' p

/-- Integrals against the rescaled fibre kernel are integrals against the original one. -/
theorem integral_fiberKernel_pushKernel
    (K : MovingFiberKernel Ω γ) hΩ hΩ'
    τ τ' hττ' p
    (f : EvolutionState Ω' γ' τ' → ℝ) :
    ∫ q, f q ∂(pushKernel h K).fiberKernel hΩ' τ τ' hττ' p =
      ∫ q, f ((stateEquiv h τ').symm q)
        ∂K.fiberKernel hΩ (Φ.time τ) (Φ.time τ') (Φ.time_le_iff.2 hττ') (stateEquiv h τ p) := by
  rw [fiberKernel_pushKernel, integral_map_equiv]

/-- **Realization transport.**  If `(S, K)` realizes the terminal evolution for the data
`(Ω, γ, B, b)` (`Ω` open, `γ` continuous), then `(Ŝ, K̂)` realizes it for the rescaled data
`(Ω', γ', Φ.coefficient B, Φ.drift b)`. -/
theorem realizes_pushKernel (hΩo : IsOpen Ω)
    (hγ : Continuous γ) hΩ'
    {B} {b}
    {S} {K}
    (hreal : SectionTwo.RealizesTerminalEvolution Ω γ hΩo.measurableSet B b S K) :
    SectionTwo.RealizesTerminalEvolution Ω' γ' hΩ' (Φ.coefficient B) (Φ.drift b)
      (fiberOperator (pushKernel h K) hΩ') (pushKernel h K) := by
  refine ⟨?_, fun σ τ hστ p f => rfl, ?_, ?_⟩
  · intro τ F' hF'
    obtain ⟨F, hF, hFF'⟩ :
      ∃ F,
      IsSmoothCompactTerminalDatum Ω γ (Φ.time τ) F ∧
        ∀ x, F' x = F (Φ.ambientEquiv τ x) := by
      refine ⟨F'.pullback (Φ.ambientEquiv τ).symm (Φ.ambientEquiv τ).symm.measurable, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · exact hF'.1.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun x => (Φ.ambientEquiv τ).symm x) from by
              simp [ambientEquiv_symm_apply]
              unfold positionInv transportInv
              fun_prop)
        · exact hF'.2.1.comp_homeomorph (Φ.ambientHomeo τ).symm
        · intro x hx
          have := (h.stateSet_mem_iff τ _).1
            (hF'.2.2 (tsupport_comp_subset_preimage F'
              (Φ.ambientHomeo τ).symm.continuous hx))
          rw [← (Φ.ambientHomeo τ).apply_symm_apply x]
          exact this
      · intro x
        simp only [BoundedBorel.pullback_apply, MeasurableEquiv.symm_apply_apply]
    obtain ⟨u, hu, hup, huniq⟩ := hreal.1 (Φ.time τ) F hF
    refine ⟨fun p => u (Φ.point p), ?_, ?_, ?_⟩
    · exact (Φ.isClassicalTerminalSolution_comp_point_iff h hΩo hγ B b τ F F' hFF' u).2 hu
    · intro σ hστ p
      have hlhs : u (Φ.point ⟨σ, p.1.1, p.1.2⟩) =
          u ⟨Φ.time σ, (stateEquiv h σ p).1.1, (stateEquiv h σ p).1.2⟩ := rfl
      beta_reduce
      rw [hlhs, hup (Φ.time σ) (Φ.time_le_iff.2 hστ) (stateEquiv h σ p),
        hreal.2.1,
        fiberOperator_apply, integral_fiberKernel_pushKernel h K hΩo.measurableSet hΩ' σ τ hστ p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      change F q.1 = F' ((Φ.ambientEquiv τ).symm q.1)
      rw [hFF', MeasurableEquiv.apply_symm_apply]
    · intro v' hv'
      intro p hp
      have h1 := huniq _ (by
        rw [← Φ.isClassicalTerminalSolution_comp_point_iff h hΩo hγ B b τ F F' hFF'
          (fun p => v' (Φ.pointInv p))]
        have : (fun p => (fun p => v' (Φ.pointInv p)) (Φ.point p)) = v' := by
          funext p
          simp [Φ.pointInv_point]
        rw [this]
        exact hv') ((h.mem_closedCylinder_iff τ p).1 hp)
      simpa [Φ.pointInv_point] using h1
  · intro σ
    rw [fiberKernel_pushKernel_eq_conj h K hΩo.measurableSet hΩ']
    rw [hreal.2.2.1, kernelConj_id]
  · intro σ r τ hσr hrτ
    rw [fiberKernel_pushKernel_eq_conj h K hΩo.measurableSet hΩ' σ τ (hσr.trans hrτ),
      fiberKernel_pushKernel_eq_conj,
      fiberKernel_pushKernel_eq_conj,
      hreal.2.2.2,
      kernelConj_comp (stateEquiv h σ) (stateEquiv h r) (stateEquiv h τ)]

end

end KineticAffineScaling

end HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-!
# Any realization of the rescaled problem is the pushforward

Combining the realization transport (`Scaling.Transport`) with the terminal-evolution
uniqueness (`SectionTwo.terminalEvolution_unique`): every realization `(Ŝ', K̂')` of the
rescaled problem has kernels equal to the pushforward of the original kernel.  This is the
statement used by consumers of Lemma 2.5.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open MeasureTheory Set
open HypoellipticAleksandrov

namespace KineticAffineScaling

variable {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (PDE.Vec d)}
  {γ γ' : ℝ → PDE.Vec d}

section
variable (h : Φ.MapsDomain Ω γ Ω' γ') (hΩ : IsAdmissibleEvolutionDomain Ω)
  (hγ : IsContinuousPiecewiseC1 γ) (hΩ' : IsAdmissibleEvolutionDomain Ω')
  {B : FullKineticCoefficient d} {b : PDE.Vec d → PDE.Vec d} {S : TerminalOperatorFamily Ω γ}
  {K : MovingFiberKernel Ω γ}
  (hreal : SectionTwo.RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S K)
  {S' : TerminalOperatorFamily Ω' γ'} {K' : MovingFiberKernel Ω' γ'}
  (hreal' : SectionTwo.RealizesTerminalEvolution Ω' γ'
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ') (Φ.coefficient B) (Φ.drift b) S' K')
include hγ hreal hreal'

/-- **Kernel transport.**  If `(S, K)` realizes the terminal evolution for `(Ω, γ, B, b)`
and `(S', K')` realizes it for the rescaled data `(Ω', γ', Φ.coefficient B, Φ.drift b)`, then
`K'` is the pushforward of `K` and `S'` is integration against it. -/
theorem realizes_unique_pushKernel :
    K' = pushKernel h K ∧
      S' = fiberOperator (pushKernel h K) (measurableSet_of_isAdmissibleEvolutionDomain hΩ') := by
  obtain ⟨hS, hK⟩ := SectionTwo.terminalEvolution_unique Ω' γ' hΩ' (Φ.coefficient B)
    (Φ.drift b) S' _ K' _ hreal' (realizes_pushKernel h (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ') hreal)
  exact ⟨hK, hS⟩

/-- The master kernel of any realization of the rescaled problem, in the pushforward form
`K̂'.master q' = (K.master (Φ q')).map (Φ_{τ'})⁻¹`. -/
theorem realizes_master_eq_map
    q :
    K'.master q = (K.master (queryMap h q)).map (Φ.ambientEquiv q.1.2.1).symm := by
  rw [(realizes_unique_pushKernel h hΩ hγ hΩ' hreal hreal').1]
  exact pushKernel_master_apply h K q

end

end KineticAffineScaling

/-! ### Case W -/

/-- The whole space with the stationary curve is mapped to itself by every scaling. -/
theorem KineticAffineScaling.mapsDomain_wholeSpace {d} (Φ : KineticAffineScaling d) :
    Φ.MapsDomain Set.univ (fun _ => 0) Set.univ (fun _ => 0) := by
  intro τ
  have h : ∀ σ : ℝ, movingDomain (Set.univ : Set (PDE.Vec d)) (fun _ => (0 : PDE.Vec d)) σ =
      Set.univ := SectionTwo.movingDomain_wholeSpace d
  rw [h, h, preimage_univ]

end HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-!
# Fourier projections under an affine change of variables (companion paper, (2.12))

Since `z' - z = a (τ' - τ) w + e (Z' - Z)`, the Fourier projection of the original kernel at
frequency `ξ` is the constant phase `exp (-i a (τ' - τ) ξ · w)` times the affine image of the
Fourier projection of the rescaled kernel at frequency `e ξ`.  The affine image and the
constant phase preserve total variation.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open MeasureTheory Set
open HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

theorem vecDot_sub_right {d} (x y z : PDE.Vec d) :
    PDE.vecDot x (y - z) = PDE.vecDot x y - PDE.vecDot x z := by
  simp [PDE.vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem vecDot_smul_right {d} c (x y : PDE.Vec d) :
    PDE.vecDot x (c • y) = c * PDE.vecDot x y := by
  simp [PDE.vecDot, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

namespace KineticAffineScaling

variable {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (PDE.Vec d)}
  {γ γ' : ℝ → PDE.Vec d}

/-- The affine change of the diffused coordinate as a measurable equivalence. -/
def positionEquiv (Φ : KineticAffineScaling d) : PDE.Vec d ≃ᵐ PDE.Vec d :=
  Φ.positionHomeo.toMeasurableEquiv

/-- The constant phase `exp (-i a (τ' - τ) ξ · w)` of the source's Lemma 2.5. -/
def fourierShiftPhase (Φ : KineticAffineScaling d) (τ τ' : ℝ) (ξ : PDE.Vec d) : ℂ :=
  Complex.exp (-Complex.I * ((Φ.a * (τ' - τ) * PDE.vecDot ξ Φ.w : ℝ) : ℂ))

/-- Pointwise phase identity: the original phase is the constant phase times the rescaled
phase at frequency `e ξ`. -/
theorem fourierPhase_comp (Φ : KineticAffineScaling d) τ τ' ξ Z
    x :
    fourierPhase ξ (Φ.transport τ Z) x =
      Φ.fourierShiftPhase τ τ' ξ *
        fourierPhase (Φ.e • ξ) Z ((Φ.ambientEquiv τ').symm x) := by
  unfold fourierPhase fourierShiftPhase
  rw [← Complex.exp_add]
  congr 1
  have hdiff : Φ.transportInv τ' x.2 - Z =
      Φ.e⁻¹ • (x.2 - Φ.transport τ Z - (Φ.a * τ' - Φ.a * τ) • Φ.w) := by
    have hZ := (Φ.transportInv_transport τ Z).symm
    conv_lhs => rw [hZ]
    unfold transportInv transport
    rw [← smul_sub]
    congr 1
    module
  have hreal : PDE.vecDot (Φ.e • ξ) (Φ.transportInv τ' x.2 - Z) =
      PDE.vecDot ξ (x.2 - Φ.transport τ Z) - Φ.a * (τ' - τ) * PDE.vecDot ξ Φ.w := by
    rw [hdiff, vecDot_smul_left, vecDot_smul_right, vecDot_sub_right, vecDot_smul_right,
      ← mul_assoc, mul_inv_cancel₀ Φ.e_pos.ne', one_mul]
    ring
  simp only [ambientEquiv_symm_apply]
  rw [hreal]
  push_cast
  ring

section
variable (h : Φ.MapsDomain Ω γ Ω' γ')

/-- **Fourier projections** (companion paper, Lemma 2.5).  If `ν` is the Fourier projection
of `K` at the original query `Φ q'` and frequency `ξ`, and `ν'` that of the pushed-forward
kernel at `q'` and frequency `e ξ`, then
`ν E = exp (-i a (τ' - τ) ξ · w) · ν' (Φ⁻¹ E)` for every Borel set `E`. -/
theorem isFourierProjection_pushKernel
    (K : MovingFiberKernel Ω γ) (q' : EvolutionQuery Ω' γ') (ξ : PDE.Vec d) (ν ν' : ComplexMeasure (PDE.Vec d)) (hν : IsFourierProjection K (queryMap h q') ξ ν) (hν' : IsFourierProjection (pushKernel h K) q' (Φ.e • ξ) ν')
    E (hE : MeasurableSet E) :
    ν E = Φ.fourierShiftPhase q'.1.1 q'.1.2.1 ξ * ν' (Φ.position ⁻¹' E) := by
  have hE' : MeasurableSet (Φ.position ⁻¹' E) := Φ.positionEquiv.measurable hE
  rw [hν E hE, hν' _ hE', pushKernel_master_apply, setIntegral_map_equiv]
  have hset : (Φ.ambientEquiv q'.1.2.1).symm ⁻¹' ((Φ.position ⁻¹' E) ×ˢ univ) =
      E ×ˢ (univ : Set (PDE.Vec d)) := by
    ext x
    simp [mem_preimage, mem_prod, mem_univ, and_true, ambientEquiv_symm_apply,
      Φ.position_positionInv]
  rw [hset, ← integral_const_mul]
  refine setIntegral_congr_fun (hE.prod MeasurableSet.univ) fun x _ => ?_
  exact Φ.fourierPhase_comp q'.1.1 q'.1.2.1 ξ q'.1.2.2.2 x

/-- **Fourier projections of any two realizations** (companion paper, Lemma 2.5 and
(2.12)): for realizations `(S, K)` of the original problem and `(S', K')` of the rescaled
one, the Fourier projections `ν` of `K` (at `Φ q'`, frequency `ξ`) and `ν'` of `K'` (at `q'`,
frequency `e ξ`) satisfy `ν E = exp (-i a (τ' - τ) ξ · w) · ν' (Φ⁻¹ E)` and have equal total
variation. -/
theorem realizes_fourier_tv
    hΩ (hγ : IsContinuousPiecewiseC1 γ)
    hΩ'
    {B} {b}
    {S} {K}
    (hreal : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S K)
    {S'} {K'}
    (hreal' : RealizesTerminalEvolution Ω' γ'
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ') (Φ.coefficient B) (Φ.drift b) S' K')
    q' ξ ν ν'
    (hν : IsFourierProjection K (queryMap h q') ξ ν)
    (hν' : IsFourierProjection K' q' (Φ.e • ξ) ν') :
    (∀ E, MeasurableSet E →
      ν E = Φ.fourierShiftPhase q'.1.1 q'.1.2.1 ξ * ν' (Φ.position ⁻¹' E)) ∧
      totalVariationNorm ν = totalVariationNorm ν' := by
  have hK := (realizes_unique_pushKernel h hΩ hγ hΩ' hreal hreal').1
  subst hK
  exact ⟨isFourierProjection_pushKernel h K q' ξ ν ν' hν hν',
    by
      have hmap : ν = Φ.fourierShiftPhase q'.1.1 q'.1.2.1 ξ • ν'.map Φ.positionEquiv := by
        apply VectorMeasure.ext
        intro E hE
        rw [isFourierProjection_pushKernel h K q' ξ ν ν' hν hν' E hE,
          smul_apply, VectorMeasure.map_apply _ Φ.positionEquiv.measurable hE]
        rfl
      unfold totalVariationNorm
      rw [hmap, VectorMeasure.variation_smul, Measure.smul_apply, variation_map_equiv_univ]
      have : ‖Φ.fourierShiftPhase q'.1.1 q'.1.2.1 ξ‖₊ = 1 := by
        rw [← NNReal.coe_inj]
        simp [fourierShiftPhase, Complex.norm_exp, Complex.mul_re]
      rw [this, one_smul]⟩

end

end KineticAffineScaling

end HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-!
# Structural bounds are unchanged by the kinetic scaling (companion paper, Lemma 2.5)

For `b_r(Y) = r⁻¹ (b(v₀ + r Y) - b(v₀))` one has `D b_r (Y) = D b (v₀ + r Y)`, so the transport
bounds `HasTransportBounds m L_b` and smoothness pass from `b` to `b_r` with the same constants.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open Set
open HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo (scaledDrift HasTransportBounds)

variable {d : ℕ} (b : PDE.Vec d → PDE.Vec d) (v₀ : PDE.Vec d) (r : {r : ℝ // 0 < r})

theorem scaledDrift_apply Y :
    scaledDrift b v₀ r Y = r.1⁻¹ • (b (v₀ + r.1 • Y) - b v₀) := rfl

/-- The affine rescaling of the drift has the shifted derivative. -/
theorem fderiv_scaledDrift Y :
    fderiv ℝ (scaledDrift b v₀ r) Y = fderiv ℝ b (v₀ + r.1 • Y) := by
  have hr := r.2.ne'
  by_cases hb : DifferentiableAt ℝ b (v₀ + r.1 • Y)
  · have h1 := ((hb.hasFDerivAt.comp Y (((hasFDerivAt_id (𝕜 := ℝ) Y).const_smul r.1).const_add v₀)).sub_const (b v₀)).const_smul r.1⁻¹
    have h2 : r.1⁻¹ • (fderiv ℝ b (v₀ + r.1 • Y)).comp
        (r.1 • ContinuousLinearMap.id ℝ (PDE.Vec d)) = fderiv ℝ b (v₀ + r.1 • Y) := by simp [smul_smul, hr]
    rw [h2] at h1
    exact h1.fderiv
  · have hnd : ¬ DifferentiableAt ℝ (scaledDrift b v₀ r) Y := by
      intro hd
      apply hb
      have hA : DifferentiableAt ℝ (fun y => r.1⁻¹ • (y - v₀)) (v₀ + r.1 • Y) := by
        fun_prop
      have hpt : r.1⁻¹ • (v₀ + r.1 • Y - v₀) = Y := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]
      have hd' := hd
      rw [← hpt] at hd'
      have hcomp := ((hd'.comp (v₀ + r.1 • Y) hA).const_smul r.1).add_const (b v₀)
      have hfun : b = fun y => r.1 • (scaledDrift b v₀ r ∘ fun y => r.1⁻¹ • (y - v₀)) y +
          b v₀ := by
        funext y
        simp [Function.comp_apply, scaledDrift_apply, smul_smul, smul_sub, mul_inv_cancel₀ hr,
          one_smul, add_sub_cancel, sub_add_cancel]
      convert hcomp using 1
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hb]

/-- Both transport bounds are unchanged (`D b_r (Y) = D b (v_* + r Y)`). -/
theorem scaledDrift_transportBounds {m L_b} (h : HasTransportBounds m L_b b) :
    HasTransportBounds m L_b (scaledDrift b v₀ r) :=
  ⟨by
    intro Y Y'
    have hr := r.2.ne'
    have hsub : scaledDrift b v₀ r Y - scaledDrift b v₀ r Y' =
        r.1⁻¹ • (b (v₀ + r.1 • Y) - b (v₀ + r.1 • Y')) := by
      rw [scaledDrift_apply, scaledDrift_apply]
      module
    have harg : v₀ + r.1 • Y - (v₀ + r.1 • Y') = r.1 • (Y - Y') := by module
    rw [hsub, PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.2 r.2)]
    have h1 := h.1 (v₀ + r.1 • Y) (v₀ + r.1 • Y')
    rw [harg, PDE.vecEuclideanNorm_smul, abs_of_pos r.2] at h1
    calc r.1⁻¹ * PDE.vecEuclideanNorm (b (v₀ + r.1 • Y) - b (v₀ + r.1 • Y'))
        ≤ r.1⁻¹ * (L_b * (r.1 * PDE.vecEuclideanNorm (Y - Y'))) := by
          gcongr
          exact inv_nonneg.2 r.2.le
      _ = L_b * PDE.vecEuclideanNorm (Y - Y') := by field_simp, by
      intro Y ξ hξ
      rw [fderiv_scaledDrift]
      exact h.2 _ ξ hξ⟩

/-- Smoothness of the drift is preserved. -/
theorem scaledDrift_smooth (h : IsSmoothDrift b) : IsSmoothDrift (scaledDrift b v₀ r) := by
  exact ((h.comp (by fun_prop)).sub (contDiff_const)).const_smul r.1⁻¹

end HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-!
# The source kinetic scaling (companion paper, (2.10), (2.11), Lemma 2.5)

`KineticAffineScaling.ofRadius σ₀ v₀ z₀ b r` is the change of variables
`σ = σ₀ + r² τ`, `v = v₀ + r Y`, `z = z₀ + (σ - σ₀) b(v₀) + r³ Z`.  Its rescaled coefficient and
drift are the source's `B_r` and `b_r` (`SectionTwo.scaledCoefficient`,
`SectionTwo.scaledDrift`), and its change of variables on points is
`SectionTwo.scaledPoint`.  The terminal evolution of the whole space (case W) is transported
to the rescaled whole space.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open MeasureTheory Set
open HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
  (scaledCoefficient scaledDrift identityDrift wholeSpace_admissible
    zeroCurve_piecewiseC1 scaledDrift_identity lop RealizesTerminalEvolution
    IsFourierProjection totalVariationNorm scaledDomain wholeSpace HasTransportBounds
    IsSectionTwoCoefficient identityDrift_bounds scaledCoefficient_sectionTwo)

namespace KineticAffineScaling

variable {d : ℕ}

/-- The source kinetic scaling `r ↦ (σ₀ + r² τ, v₀ + r Y, z₀ + (σ - σ₀) b(v₀) + r³ Z)`. -/
def ofRadius (σ₀ : ℝ) (v₀ z₀ : PDE.Vec d) (b : PDE.Vec d → PDE.Vec d)
    (r : {r : ℝ // 0 < r}) : KineticAffineScaling d where
  a := r.1 ^ 2
  c := r.1
  e := r.1 ^ 3
  σ₀ := σ₀
  y₀ := v₀
  z₀ := z₀
  w := b v₀
  a_pos := pow_pos r.2 2
  c_pos := r.2
  e_pos := pow_pos r.2 3

variable (σ₀ : ℝ) (v₀ z₀ : PDE.Vec d) (b : PDE.Vec d → PDE.Vec d) (r : {r : ℝ // 0 < r})

/-- The rescaled coefficient of `ofRadius` is the source `B_r`. -/
theorem ofRadius_coefficient B :
    (ofRadius σ₀ v₀ z₀ b r).coefficient (zIndependentCoefficient B) =
      zIndependentCoefficient (scaledCoefficient B σ₀ v₀ r) := by
  funext τ Y Z
  change (r.1 ^ 2 / r.1 ^ 2) • B (σ₀ + r.1 ^ 2 * τ) (v₀ + r.1 • Y) = _
  rw [div_self (pow_pos r.2 2).ne', one_smul]
  rfl

/-- The rescaled drift of `ofRadius` is the source `b_r`. -/
theorem ofRadius_drift : (ofRadius σ₀ v₀ z₀ b r).drift b = scaledDrift b v₀ r := by
  funext Y
  have hr : r.1 ^ 2 / r.1 ^ 3 = r.1⁻¹ := by
    have := r.2.ne'
    field_simp
  change (r.1 ^ 2 / r.1 ^ 3) • (b (v₀ + r.1 • Y) - b v₀) = _
  rw [hr]
  rfl

end KineticAffineScaling

variable {d : ℕ}

/-- **Kernel transport for the source scaling, case W.**  If `(S, K)` realizes the terminal
evolution on the whole space with identity transport, then `(Ŝ, K̂)` (pushforward by the source
kinetic scaling) realizes it for the rescaled coefficient `B_r`, again with identity
transport. -/
theorem realizes_ofRadius_wholeSpace σ₀ v₀ z₀ r
    {B}
    {S}
    {K}
    (hreal : RealizesTerminalEvolution Set.univ (fun _ => 0) MeasurableSet.univ
      (zIndependentCoefficient B) (identityDrift d) S K) :
    RealizesTerminalEvolution Set.univ (fun _ => 0) MeasurableSet.univ
      (zIndependentCoefficient (scaledCoefficient B σ₀ v₀ r)) (identityDrift d)
      (fiberOperator (KineticAffineScaling.pushKernel
        (KineticAffineScaling.mapsDomain_wholeSpace (KineticAffineScaling.ofRadius σ₀ v₀ z₀
          (identityDrift d) r)) K) MeasurableSet.univ)
      (KineticAffineScaling.pushKernel
        (KineticAffineScaling.mapsDomain_wholeSpace (KineticAffineScaling.ofRadius σ₀ v₀ z₀
          (identityDrift d) r)) K) := by
  have h := KineticAffineScaling.realizes_pushKernel
    (KineticAffineScaling.mapsDomain_wholeSpace (KineticAffineScaling.ofRadius σ₀ v₀ z₀
      (identityDrift d) r)) isOpen_univ continuous_const MeasurableSet.univ hreal
  rw [KineticAffineScaling.ofRadius_coefficient, KineticAffineScaling.ofRadius_drift,
    scaledDrift_identity] at h
  exact h

/-- **Fourier total variation under the source scaling, case W** (companion paper, Lemma 2.5
and (2.12)).  For realizations `(S, K)` of `(B, id)` and `(S', K')` of `(B_r, id)` on the
whole space, a rescaled query `q'` (that is, `(τ, (τ', (Y, Z)))`, corresponding to the
original query `σ = σ₀ + r² τ`, `σ' = σ₀ + r² τ'`, `v = v₀ + r Y`, `z = z₀ + (σ - σ₀) v₀ + r³ Z`),
and Fourier projections `ν` (frequency `ξ`) of `K` and `ν'` (frequency `r³ ξ`) of `K'`:
`ν E = exp (-i r² (τ' - τ) ξ · v₀) ν' (r⁻¹ (E - v₀))` and `‖ν‖_TV = ‖ν'‖_TV`. -/
theorem realizes_ofRadius_fourier_tv σ₀ v₀ z₀ r
    {B}
    {S}
    {K}
    (hreal : RealizesTerminalEvolution Set.univ (fun _ => 0)
      (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d))
      (zIndependentCoefficient B) (identityDrift d) S K)
    {S'}
    {K'}
    (hreal' : RealizesTerminalEvolution Set.univ (fun _ => 0)
      (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d))
      (zIndependentCoefficient (scaledCoefficient B σ₀ v₀ r)) (identityDrift d) S' K')
    q'
    ξ ν ν'
    (hν : IsFourierProjection K (KineticAffineScaling.queryMap
      (KineticAffineScaling.mapsDomain_wholeSpace
        (KineticAffineScaling.ofRadius σ₀ v₀ z₀ (identityDrift d) r)) q') ξ ν)
    (hν' : IsFourierProjection K' q' (r.1 ^ 3 • ξ) ν') :
    (∀ E, MeasurableSet E →
      ν E = Complex.exp (-Complex.I *
          ((r.1 ^ 2 * (q'.1.2.1 - q'.1.1) * PDE.vecDot ξ v₀ : ℝ))) *
        ν' ((fun Y => v₀ + r.1 • Y) ⁻¹' E)) ∧
      totalVariationNorm ν = totalVariationNorm ν' :=
        KineticAffineScaling.realizes_fourier_tv _ (wholeSpace_admissible d)
          (zeroCurve_piecewiseC1 d) (wholeSpace_admissible d) hreal (by
            rw [KineticAffineScaling.ofRadius_coefficient, KineticAffineScaling.ofRadius_drift,
              scaledDrift_identity]
            exact hreal') q' ξ ν ν' hν hν'

end HypoellipticAleksandrov.KineticAleksandrov.Scaling
