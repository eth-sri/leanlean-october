module

public import HypoellipticAleksandrov.KineticAleksandrov.Geometry
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Topology.Algebra.Support

/-!
# Moving-fiber kernels

This module fixes the carrier for the terminal evolution kernel.  Invalid
time pairs and off-domain source states have no values: the master kernel is
defined only on the corresponding valid-query subtype.  Fixed-time kernels
are obtained from that one master kernel by `Kernel.comap` and
`Kernel.comapRight`.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace HypoellipticAleksandrov.KineticAleksandrov

/-- The ambient fixed-time state `(y, z)`. -/
abbrev EvolutionAmbientState (n : ℕ) := PDE.Vec n × PDE.Vec n

section
variable {n : ℕ}

/-- The moving spatial domain obtained by translating the base domain. -/
def movingDomain (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n) (σ : ℝ) :
    Set (PDE.Vec n) :=
  PDE.translateSet (γ σ) Ω

/-- The open ambient state fiber at a fixed time. -/
def evolutionStateSet (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (σ : ℝ) : Set (EvolutionAmbientState n) :=
  movingDomain Ω γ σ ×ˢ Set.univ

/-- A state whose diffused coordinate lies in the moving spatial domain. -/
abbrev EvolutionState (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (σ : ℝ) :=
  {p : EvolutionAmbientState n // p ∈ evolutionStateSet Ω γ σ}

/-- The diffused-coordinate subtype in a moving spatial fiber. -/
abbrev EvolutionPosition (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (σ : ℝ) :=
  {y : PDE.Vec n // y ∈ movingDomain Ω γ σ}

end

/-- The raw `(sigma, (tau, (y, z)))` query carrier. -/
abbrev RawEvolutionQuery (n : ℕ) :=
  ℝ × (ℝ × EvolutionAmbientState n)

section
variable {n : ℕ}

/-- A query with valid time order and a source state in the moving fiber. -/
abbrev EvolutionQuery (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) :=
  {q : RawEvolutionQuery n //
    q.1 ≤ q.2.1 ∧ q.2.2 ∈ evolutionStateSet Ω γ q.1}

section
variable {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n}

/-- Measurability of the translated moving spatial domain. -/
theorem measurableSet_movingDomain (hΩ : MeasurableSet Ω) σ :
    MeasurableSet (movingDomain Ω γ σ) := by
  rw [movingDomain, ← PDE.preimage_subRight_eq_translateSet]
  exact hΩ.preimage (measurable_id.sub measurable_const)

/-- Openness of the translated moving spatial domain. -/
theorem isOpen_movingDomain (hΩ : IsOpen Ω) σ :
    IsOpen (movingDomain Ω γ σ) := by
  rw [movingDomain, ← PDE.preimage_subRight_eq_translateSet]
  exact hΩ.preimage (continuous_id.sub continuous_const)

/-- Measurability of the ambient moving state fiber. -/
theorem measurableSet_evolutionStateSet (hΩ : MeasurableSet Ω) σ :
    MeasurableSet (evolutionStateSet Ω γ σ) := (measurableSet_movingDomain hΩ σ).prod MeasurableSet.univ

end

section
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n) (σ τ : ℝ)

/-- The canonical valid query associated with a fixed-time source state. -/
def evolutionQueryOfState (hστ : σ ≤ τ)
    (p : EvolutionState Ω γ σ) : EvolutionQuery Ω γ :=
  ⟨(σ, (τ, p.1)), hστ, p.2⟩

/-- The canonical query lift is measurable on its subtype source. -/
theorem measurable_evolutionQueryOfState hστ :
    Measurable (evolutionQueryOfState Ω γ σ τ hστ) := by
  apply Measurable.subtype_mk
  fun_prop

end

end

/-- One master kernel on all valid source/time queries. -/
structure MovingFiberKernel {n : ℕ} (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) where
  master : ProbabilityTheory.Kernel
    (EvolutionQuery Ω γ) (EvolutionAmbientState n)
  /-- Every master output is supported on the open terminal state fiber. -/
  terminal_support : ∀ q : EvolutionQuery Ω γ,
    (master q).restrict (evolutionStateSet Ω γ q.1.2.1) = master q
  /-- The master kernel has sub-Markov mass. -/
  mass_le_one : ∀ q : EvolutionQuery Ω γ, master q Set.univ ≤ 1

namespace MovingFiberKernel

section
variable {n : ℕ}

section
variable {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n}

/-- Evaluation on a measurable target is jointly measurable in the query. -/
theorem jointlyMeasurable_apply
    (K : MovingFiberKernel Ω γ) (E : Set (EvolutionAmbientState n))
    (hE : MeasurableSet E) :
    Measurable (fun q => K.master q E) := K.master.measurable_coe hE

/-- Derive the fixed-time kernel from the one ambient master kernel. -/
def fiberKernel
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    ProbabilityTheory.Kernel
      (EvolutionState Ω γ σ) (EvolutionState Ω γ τ) :=
  ProbabilityTheory.Kernel.comapRight
    (ProbabilityTheory.Kernel.comap K.master
      (evolutionQueryOfState Ω γ σ τ hστ)
      (measurable_evolutionQueryOfState Ω γ σ τ hστ))
    (MeasurableEmbedding.subtype_coe
      (measurableSet_evolutionStateSet hΩ τ))

section
variable (K : MovingFiberKernel Ω γ)

/-- The derived fiber is the right-measure comap of the master output. -/
theorem fiberKernel_apply hΩ
    σ τ hστ p :
    K.fiberKernel hΩ σ τ hστ p =
      Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p)) := rfl

/-- Mapping a derived fiber measure back to the ambient state recovers master. -/
theorem map_fiberKernel_eq_master hΩ
    σ τ hστ p :
    Measure.map
        ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (K.fiberKernel hΩ σ τ hστ p) =
      K.master (evolutionQueryOfState Ω γ σ τ hστ p) := by
  rw [MovingFiberKernel.fiberKernel_apply]
  have hmap :
      Measure.map
          ((↑) : {x : EvolutionAmbientState n //
            x ∈ evolutionStateSet Ω γ τ} → EvolutionAmbientState n)
          (Measure.comap
            (↑)
            (K.master (evolutionQueryOfState Ω γ σ τ hστ p))) =
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p)).restrict
          (evolutionStateSet Ω γ τ) := by
    simpa using
      (MeasurableEmbedding.subtype_coe
        (measurableSet_evolutionStateSet hΩ τ)).map_comap
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p))
  exact hmap.trans
    (K.terminal_support (evolutionQueryOfState Ω γ σ τ hστ p))

/-- Every derived fiber measure is sub-Markov. -/
theorem fiberKernel_mass_le_one hΩ
    σ τ hστ p :
    K.fiberKernel hΩ σ τ hστ p Set.univ ≤ 1 := by
  rw [MovingFiberKernel.fiberKernel_apply]
  calc
    Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p)) Set.univ =
        K.master (evolutionQueryOfState Ω γ σ τ hστ p)
          (((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n) '' Set.univ) := (MeasurableEmbedding.subtype_coe
              (measurableSet_evolutionStateSet hΩ τ)).comap_apply _ _
    _ ≤ K.master (evolutionQueryOfState Ω γ σ τ hστ p) Set.univ :=
      measure_mono (Set.subset_univ _)
    _ ≤ 1 := K.mass_le_one (evolutionQueryOfState Ω γ σ τ hστ p)

end

end

section
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n) (τ : ℝ)

/-- The first coordinate of a terminal ambient state, with its domain proof. -/
def firstPosition : EvolutionState Ω γ τ → EvolutionPosition Ω γ τ :=
  fun p => ⟨p.1.1, p.2.1⟩

/-- Measurability of the first-coordinate map between moving fibers. -/
theorem measurable_firstPosition :
    Measurable (firstPosition Ω γ τ) := by
  apply Measurable.subtype_mk
  fun_prop

end

section
variable {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n}

/-- The master first marginal, defined by Mathlib's `Kernel.fst`. -/
def firstMarginal
    (K : MovingFiberKernel Ω γ) :
    ProbabilityTheory.Kernel (EvolutionQuery Ω γ) (PDE.Vec n) :=
  K.master.fst

/-- Application of the first marginal is the first-coordinate projection. -/
theorem firstMarginal_apply
    (K : MovingFiberKernel Ω γ) q
    (E : Set (PDE.Vec n)) (hE : MeasurableSet E) :
    K.firstMarginal q E = K.master q {p | p.1 ∈ E} := ProbabilityTheory.Kernel.fst_apply' K.master q hE

/-- The fixed-time first marginal derived from the same fiber kernel. -/
def fiberFirstMarginal
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    ProbabilityTheory.Kernel
      (EvolutionState Ω γ σ) (EvolutionPosition Ω γ τ) :=
  ProbabilityTheory.Kernel.map
    (K.fiberKernel hΩ σ τ hστ) (firstPosition Ω γ τ)

/-- Mapping the fixed-time first marginal back gives the master first marginal. -/
theorem map_fiberFirstMarginal_eq_firstMarginal
    (K : MovingFiberKernel Ω γ) hΩ
    σ τ hστ p :
    Measure.map
        ((↑) : EvolutionPosition Ω γ τ → PDE.Vec n)
        (K.fiberFirstMarginal hΩ σ τ hστ p) =
      K.firstMarginal (evolutionQueryOfState Ω γ σ τ hστ p) := by
  rw [MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _
      (measurable_firstPosition Ω γ τ) p]
  calc
    Measure.map Subtype.val
        (Measure.map (firstPosition Ω γ τ)
          (K.fiberKernel hΩ σ τ hστ p)) =
        Measure.map Prod.fst
          (Measure.map ((↑) : EvolutionState Ω γ τ →
            EvolutionAmbientState n) (K.fiberKernel hΩ σ τ hστ p)) := by
      rw [Measure.map_map measurable_subtype_coe
        (measurable_firstPosition Ω γ τ),
        Measure.map_map measurable_fst measurable_subtype_coe]
      rfl
    _ = Measure.map Prod.fst
          (K.master (evolutionQueryOfState Ω γ σ τ hστ p)) := by
      rw [MovingFiberKernel.map_fiberKernel_eq_master]
    _ = K.firstMarginal (evolutionQueryOfState Ω γ σ τ hστ p) := rfl

/-- Endpoint identity for the derived fixed-time kernel. -/
def HasEndpoint
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) : Prop :=
  ∀ σ : ℝ,
    K.fiberKernel hΩ σ σ le_rfl =
      (ProbabilityTheory.Kernel.id :
        ProbabilityTheory.Kernel (EvolutionState Ω γ σ) (EvolutionState Ω γ σ))

/-- Chapman--Kolmogorov equality for the same derived kernel family. -/
def HasComposition
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) : Prop :=
  ∀ (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ),
    K.fiberKernel hΩ σ τ (hσr.trans hrτ) =
      K.fiberKernel hΩ r τ hrτ ∘ₖ K.fiberKernel hΩ σ r hσr

end

end

end MovingFiberKernel

/-- Lift a small-domain query to the corresponding large-domain query. -/
def largeQueryOfSmall {n : ℕ}
    {Ωsmall Ωlarge : Set (PDE.Vec n)}
    {γsmall γlarge : ℝ → PDE.Vec n}
    (hsub : ∀ σ, movingDomain Ωsmall γsmall σ ⊆
      movingDomain Ωlarge γlarge σ)
    (q : EvolutionQuery Ωsmall γsmall) : EvolutionQuery Ωlarge γlarge :=
  ⟨q.1, q.2.1, ⟨hsub q.1.1 q.2.2.1, q.2.2.2⟩⟩

namespace MovingFiberKernel

/-- Ambient measure domination after zero extension outside the small fiber. -/
def IsZeroExtensionDominatedBy {n : ℕ}
    {Ωsmall Ωlarge : Set (PDE.Vec n)}
    {γsmall γlarge : ℝ → PDE.Vec n}
    (Ksmall : MovingFiberKernel Ωsmall γsmall)
    (Klarge : MovingFiberKernel Ωlarge γlarge)
    (hsub : ∀ σ, movingDomain Ωsmall γsmall σ ⊆
      movingDomain Ωlarge γlarge σ) : Prop :=
  ∀ q : EvolutionQuery Ωsmall γsmall,
    Ksmall.master q ≤ Klarge.master (largeQueryOfSmall hsub q)

end MovingFiberKernel

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Bounded Borel functions

This module defines the bounded real Borel-function carrier used by the
kinetic evolution statement.  Bounds are existential witnesses, so the
carrier has extensional equality and inherits its real vector-space API from
a `Submodule` of all real-valued functions.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

/-- Bounded real Borel functions, represented as a submodule of all functions. -/
def boundedBorelSubmodule (α : Type*) [MeasurableSpace α] :
    Submodule ℝ (α → ℝ) where
  carrier := {f | Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, abs (f x) ≤ C}
  zero_mem' := by
    constructor
    · exact measurable_const
    · exact ⟨0, le_rfl, fun x => by simp⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · exact hf.1.add hg.1
    · rcases hf.2 with ⟨Cf, hCf, hf⟩
      rcases hg.2 with ⟨Cg, hCg, hg⟩
      refine ⟨Cf + Cg, add_nonneg hCf hCg, ?_⟩
      intro x
      exact (abs_add_le _ _).trans (add_le_add (hf x) (hg x))
  smul_mem' := by
    intro c f hf
    constructor
    · exact measurable_const.smul hf.1
    · rcases hf.2 with ⟨C, hC, hf⟩
      refine ⟨abs c * C, mul_nonneg (abs_nonneg _) hC, ?_⟩
      intro x
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c)

/-- The literal bounded-Borel real-function carrier. -/
abbrev BoundedBorel (α : Type*) [MeasurableSpace α] :=
  ↥(boundedBorelSubmodule α)

instance {α : Type*} [MeasurableSpace α] :
    CoeFun (BoundedBorel α) (fun _ => α → ℝ) where
  coe f := f.1

namespace BoundedBorel

section
variable {α : Type*} [MeasurableSpace α]

/-- Bounded-Borel functions are equal when they agree pointwise. -/
@[ext]
theorem ext
    {f g : BoundedBorel α} (h : ∀ x, f x = g x) : f = g := by
  apply Subtype.ext
  funext x
  exact h x

section
variable (f : BoundedBorel α)

/-- The underlying function of a bounded-Borel function is measurable. -/
theorem measurable : Measurable f := f.property.1

/-- A bounded-Borel function has a finite nonnegative uniform absolute bound. -/
theorem exists_bound : ∃ C, 0 ≤ C ∧ ∀ x, abs (f x) ≤ C :=
  f.property.2

end

end

/-- The bounded-Borel constant function with value `c`. -/
def const {α : Type*} [MeasurableSpace α] (c : ℝ) : BoundedBorel α :=
  ⟨fun _ => c, measurable_const, ⟨abs c, abs_nonneg _, fun _ => le_rfl⟩⟩

/-- The constant-one bounded-Borel function. -/
instance {α : Type*} [MeasurableSpace α] : One (BoundedBorel α) :=
  ⟨const 1⟩

section
variable {α : Type*} [MeasurableSpace α]

@[simp]
theorem zero_apply x :
    (0 : BoundedBorel α) x = 0 := rfl

@[simp]
theorem one_apply x :
    (1 : BoundedBorel α) x = 1 := rfl

@[simp]
theorem neg_apply
    (f : BoundedBorel α) x : (-f) x = -f x := rfl

end

/-- Pull a bounded-Borel function back along a measurable map. -/
def pullback {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (g : β → α) (hg : Measurable g) (f : BoundedBorel α) : BoundedBorel β :=
  ⟨fun x => f (g x), by
    constructor
    · exact f.measurable.comp hg
    · rcases f.exists_bound with ⟨C, hC, hf⟩
      exact ⟨C, hC, fun x => hf (g x)⟩⟩

@[simp]
theorem pullback_apply {α β} [MeasurableSpace α]
    [MeasurableSpace β] g hg
    (f : BoundedBorel α) (x : β) : f.pullback g hg x = f (g x) := rfl

/-- Restrict a bounded-Borel function to a subtype. -/
def restrict {α : Type*} [MeasurableSpace α]
    (s : Set α) (f : BoundedBorel α) : BoundedBorel s :=
  pullback ((↑) : s → α) measurable_subtype_coe f

end BoundedBorel
end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Terminal evolution problem

This module contains the literal carriers and hypotheses for the author-
terminal-evolution statement.  It records the moving domain, the
classical solution predicate, and the scalar marginal constructions used by
that statement.  It does not prove an existence or uniqueness theorem.
-/

open Set MeasureTheory
open HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov
open HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder ProbabilityTheory

namespace HypoellipticAleksandrov.KineticAleksandrov

/-! ## Domains and moving cylinders -/

section
variable {n : ℕ}

/-- The base domains allowed by the terminal-evolution conditions. -/
def IsAdmissibleEvolutionDomain (Ω : Set (PDE.Vec n)) : Prop :=
  Ω = Set.univ ∨
    (∃ c r, 0 < r ∧ Ω = PDE.euclideanBall c r) ∨
      (∃ hn : n = 1, ∃ a b, a < b ∧
        hn ▸ Ω = PDE.oneDimensionalAxisBox a b)

section
variable {Ω : Set (PDE.Vec n)} (hΩ : IsAdmissibleEvolutionDomain Ω)
include hΩ

/-- An admissible base domain is open. -/
theorem isOpen_of_isAdmissibleEvolutionDomain : IsOpen Ω := by
  rcases hΩ with hΩ | ⟨c, r, hr, hΩ⟩ | ⟨hn, a, b, hab, hΩ⟩
  · rw [hΩ]
    exact isOpen_univ
  · rw [hΩ]
    exact PDE.isOpen_euclideanBall c r
  · cases hn
    have hΩ' := by
      simpa using hΩ
    rw [hΩ']
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

/-- An admissible base domain is Borel measurable. -/
theorem measurableSet_of_isAdmissibleEvolutionDomain : MeasurableSet Ω :=
  (isOpen_of_isAdmissibleEvolutionDomain hΩ).measurableSet

end

/-- The moving domain is open for an admissible base domain. -/
theorem isOpen_movingDomain_of_isAdmissibleEvolutionDomain
    {Ω} (γ : ℝ → PDE.Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω) σ :
    IsOpen (movingDomain Ω γ σ) :=
  isOpen_movingDomain (isOpen_of_isAdmissibleEvolutionDomain hΩ) σ

/-- A continuous curve that is piecewise `C¹` on every compact subinterval. -/
def IsContinuousPiecewiseC1 (γ : ℝ → PDE.Vec n) : Prop :=
  Continuous γ ∧
    ∀ a b, a < b →
      ∃ N : ℕ, ∃ t : Fin (N + 2) → ℝ, StrictMono t ∧ t 0 = a ∧
        t (Fin.last (N + 1)) = b ∧
          ∀ i : Fin (N + 1),
            ContDiffOn ℝ 1 γ (Set.Icc (t i.castSucc) (t i.succ))

end

/-! ## Coefficient and drift hypotheses -/

section
variable {n : ℕ}

/-- Smoothness of a full coefficient in the ordered `(σ,y,z)` variables. -/
def IsSmoothFullKineticCoefficient
    (B : FullKineticCoefficient n) : Prop :=
  ∀ i j, ContDiff ℝ (⊤ : ℕ∞)
    (fun q : ℝ × (PDE.Vec n × PDE.Vec n) => B q.1 q.2.1 q.2.2 i j)

/-- Pointwise symmetry of every matrix of a full coefficient. -/
def IsSymmetricFullKineticCoefficient
    (B : FullKineticCoefficient n) : Prop :=
  ∀ σ y z, (B σ y z).IsSymm

/-- A full coefficient obeys the source's everywhere Loewner bounds. -/
def HasEverywhereLoewnerBounds (lam Lam : ℝ)
    (B : FullKineticCoefficient n) : Prop :=
  ∀ σ y z,
    lam • (1 : PDE.Mat n) ≤ B σ y z ∧
      B σ y z ≤ Lam • (1 : PDE.Mat n)

/-- Smoothness of the drift in the Euclidean vector carrier. -/
def IsSmoothDrift (b : PDE.Vec n → PDE.Vec n) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) b

/-- The Euclidean Lipschitz estimate for the drift. -/
def HasEuclideanLipschitzDrift (L_b : ℝ)
    (b : PDE.Vec n → PDE.Vec n) : Prop :=
  ∀ y y',
    PDE.vecEuclideanNorm (b y - b y') ≤
      L_b * PDE.vecEuclideanNorm (y - y')

/-- The unit-direction derivative coercivity estimate for the drift. -/
def HasUnitDirectionDriftCoercivity (m : ℝ)
    (b : PDE.Vec n → PDE.Vec n) : Prop :=
  ∀ y ξ, PDE.vecEuclideanNorm ξ = 1 →
    m ≤ PDE.vecDot ξ ((fderiv ℝ b y) ξ)

end

/-! ## Smooth compactly supported terminal data -/

/-- Smooth compactly supported data supported in the terminal state fiber. -/
def IsSmoothCompactTerminalDatum {n : ℕ}
    (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n) (τ : ℝ)
    (F : BoundedBorel (EvolutionAmbientState n)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
    tsupport F ⊆ evolutionStateSet Ω γ τ

/-! ## Operator and classical-solution carriers -/

section
variable {n : ℕ}

/-- The one shared real-linear terminal operator family. -/
abbrev TerminalOperatorFamily (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) :=
  ∀ (σ τ : ℝ), σ ≤ τ →
    BoundedBorel (EvolutionState Ω γ τ) →ₗ[ℝ]
      BoundedBorel (EvolutionState Ω γ σ)

/-- The one shared real-linear scalar marginal operator family. -/
abbrev ParabolicOperatorFamily (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) :=
  ∀ (σ τ : ℝ), σ ≤ τ →
    BoundedBorel (EvolutionPosition Ω γ τ) →ₗ[ℝ]
      BoundedBorel (EvolutionPosition Ω γ σ)

/-- The open past moving cylinder, with arbitrary transported coordinate. -/
def evolutionPastOpenCylinder (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (τ : ℝ) : Set (KineticPoint n) :=
  {p | p.time < τ ∧ p.position ∈ movingDomain Ω γ p.time}

/-- The closed past moving cylinder, with arbitrary transported coordinate. -/
def evolutionPastClosedCylinder (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (τ : ℝ) : Set (KineticPoint n) :=
  {p | p.time ≤ τ ∧ p.position ∈ closure (movingDomain Ω γ p.time)}

/-- Raw coordinate carrier for interior smoothness of a kinetic solution. -/
def evolutionPastInteriorRaw (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (τ : ℝ) : Set (ℝ × (PDE.Vec n × PDE.Vec n)) :=
  {q | q.1 < τ ∧ q.2.1 ∈ movingDomain Ω γ q.1}

/-- The terminal face of the closed past moving cylinder. -/
def evolutionTerminalClosure (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (τ : ℝ) : Set (KineticPoint n) :=
  {p | p.time = τ ∧ p.position ∈ closure (movingDomain Ω γ τ)}

/-- The lateral frontier of the closed past moving cylinder. -/
def evolutionLateralFrontier (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (τ : ℝ) : Set (KineticPoint n) :=
  {p | p.time ≤ τ ∧ p.position ∈ frontier (movingDomain Ω γ p.time)}

/-- The literal classical terminal-solution predicate for the transported
operator.  It contains regularity, equation, and boundary conditions. -/
def IsClassicalTerminalSolution
    (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
    (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (u : KineticPoint n → ℝ) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, abs (u p) ≤ C) ∧
    ContinuousOn u (evolutionPastClosedCylinder Ω γ τ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => u ⟨q.1, q.2.1, q.2.2⟩)
      (evolutionPastInteriorRaw Ω γ τ) ∧
    (∀ p ∈ evolutionPastOpenCylinder Ω γ τ,
      transportedForwardOperator B b u p = 0) ∧
    (∀ p ∈ evolutionTerminalClosure Ω γ τ,
      u p = F (p.position, p.velocity)) ∧
    (∀ p ∈ evolutionLateralFrontier Ω γ τ, u p = 0)

/-- Shift the transported coordinate in an ambient fixed-time state. -/
def evolutionAmbientStateShift (h : PDE.Vec n)
    (p : EvolutionAmbientState n) : EvolutionAmbientState n :=
  (p.1, p.2 + h)

section
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n) (σ : ℝ)

/-- Shift the transported coordinate in a moving fiber state. -/
def evolutionStateShift (h : PDE.Vec n)
    (p : EvolutionState Ω γ σ) : EvolutionState Ω γ σ :=
  ⟨evolutionAmbientStateShift h p.1, ⟨p.2.1, mem_univ _⟩⟩

/-- Insert a position and transported coordinate into a moving state fiber. -/
def evolutionStateOfPosition
    (y : EvolutionPosition Ω γ σ) (z : PDE.Vec n) : EvolutionState Ω γ σ :=
  ⟨(y.1, z), ⟨y.2, mem_univ _⟩⟩

/-- The measurable zero-transport-coordinate lift of a position state. -/
def positionStateZero :
    EvolutionPosition Ω γ σ → EvolutionState Ω γ σ :=
  fun y => evolutionStateOfPosition Ω γ σ y 0

/-- Measurability of the zero-transport-coordinate position-state lift. -/
theorem measurable_positionStateZero :
    Measurable (positionStateZero Ω γ σ) := by
  apply Measurable.subtype_mk
  fun_prop

end

section
variable {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n}

/-- The scalar marginal kernel pulled back from the same fiber kernel. -/
def parabolicMarginalKernel
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    ProbabilityTheory.Kernel
      (EvolutionPosition Ω γ σ) (EvolutionPosition Ω γ τ) :=
  ProbabilityTheory.Kernel.comap
    (K.fiberFirstMarginal hΩ σ τ hστ)
    (positionStateZero Ω γ σ)
    (measurable_positionStateZero Ω γ σ)

/-- Evaluation of the scalar marginal pullback at a source position. -/
theorem parabolicMarginalKernel_apply
    K hΩ
    σ τ hστ y :
    parabolicMarginalKernel K hΩ σ τ hστ y =
      K.fiberFirstMarginal hΩ σ τ hστ (positionStateZero Ω γ σ y) :=
  rfl

end

end

namespace ParabolicProbe

section
variable {n : ℕ}

/-- Smooth compactly supported scalar data on the moving terminal domain. -/
def IsSmoothCompactScalarTerminalDatum
    (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n) (τ : ℝ)
    (F : BoundedBorel (PDE.Vec n)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (F : PDE.Vec n → ℝ) ∧
    IsCompact (tsupport (F : PDE.Vec n → ℝ)) ∧
    tsupport (F : PDE.Vec n → ℝ) ⊆ movingDomain Ω γ τ

/-- The open past moving scalar-parabolic cylinder. -/
def scalarPastOpenCylinder (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (τ : ℝ) : Set (TimeVelocity n) :=
  {p | p.1 < τ ∧ p.2 ∈ movingDomain Ω γ p.1}

/-- The closed past moving scalar-parabolic cylinder. -/
def scalarPastClosedCylinder (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (τ : ℝ) : Set (TimeVelocity n) :=
  {p | p.1 ≤ τ ∧ p.2 ∈ closure (movingDomain Ω γ p.1)}

/-- The terminal face of the scalar-parabolic cylinder. -/
def scalarTerminalClosure (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (τ : ℝ) : Set (TimeVelocity n) :=
  {p | p.1 = τ ∧ p.2 ∈ closure (movingDomain Ω γ τ)}

/-- The lateral frontier of the scalar-parabolic cylinder. -/
def scalarLateralFrontier (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (τ : ℝ) : Set (TimeVelocity n) :=
  {p | p.1 ≤ τ ∧ p.2 ∈ frontier (movingDomain Ω γ p.1)}

/-- The literal classical terminal-solution predicate for the scalar
equation with coefficient `B σ y 0`; no uniqueness package is included. -/
def IsClassicalScalarTerminalSolution
    (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
    (B : FullKineticCoefficient n) (τ : ℝ)
    (F : BoundedBorel (PDE.Vec n)) (V : TimeVelocity n → ℝ) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ scalarPastClosedCylinder Ω γ τ, abs (V p) ≤ C) ∧
    ContinuousOn V (scalarPastClosedCylinder Ω γ τ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) V (scalarPastOpenCylinder Ω γ τ) ∧
    (∀ p ∈ scalarPastOpenCylinder Ω γ τ,
      scalarParabolicOperator (fun σ y => B σ y 0) 0 V p = 0) ∧
    (∀ p ∈ scalarTerminalClosure Ω γ τ, V p = F p.2) ∧
    (∀ p ∈ scalarLateralFrontier Ω γ τ, V p = 0)

end

end ParabolicProbe

/-! The query carrier and ambient push-forward used to state the constrained
joint measurability clause for the derived scalar kernel. -/

section
variable {n : ℕ}

/-- A query with ordered times and a source position in the moving domain. -/
abbrev ParabolicEvolutionQuery (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) :=
  {q : ℝ × (ℝ × PDE.Vec n) //
    q.1 ≤ q.2.1 ∧ q.2.2 ∈ movingDomain Ω γ q.1}

section
variable {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n}

/-- The source position associated with a parabolic evolution query. -/
def parabolicQuerySource (q : ParabolicEvolutionQuery Ω γ) :
    EvolutionPosition Ω γ q.1.1 :=
  ⟨q.1.2.2, q.property.2⟩

/-- The ambient spatial measure obtained from the scalar marginal kernel. -/
def parabolicMarginalAmbientMeasure
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (q : ParabolicEvolutionQuery Ω γ) : Measure (PDE.Vec n) :=
  Measure.map
    ((↑) : EvolutionPosition Ω γ q.1.2.1 → PDE.Vec n)
    (parabolicMarginalKernel K hΩ q.1.1 q.1.2.1 q.property.1
      (parabolicQuerySource q))

section
variable {τ : ℝ}

/-- Restriction of ambient terminal data to a terminal state fiber. -/
def terminalStateDatum
    (F : BoundedBorel (EvolutionAmbientState n)) :
    BoundedBorel (EvolutionState Ω γ τ) :=
  BoundedBorel.restrict (evolutionStateSet Ω γ τ) F

/-- Restriction of scalar terminal data to a moving position fiber. -/
def terminalPositionDatum
    (F : BoundedBorel (PDE.Vec n)) :
    BoundedBorel (EvolutionPosition Ω γ τ) :=
  BoundedBorel.restrict (movingDomain Ω γ τ) F

end

end

end

end HypoellipticAleksandrov.KineticAleksandrov
