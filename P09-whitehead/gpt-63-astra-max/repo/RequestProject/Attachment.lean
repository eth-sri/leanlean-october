module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical

namespace FiniteChains

open Topology
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : X → Y)
  (g : X → Z) (hf : IsQuotientMap f) (hg : IsQuotientMap g) (hfg : ∀ a b, f a = f b ↔ g a = g b)

/-! Two quotient maps with exactly the same fibers identify their targets by
an actual homeomorphism. Its value on every quotient representative is fixed. -/

def sameFiberForward y := g (hf.surjective y).choose

include hfg in
omit [TopologicalSpace Z] in
theorem sameFiberForward_apply x :
    sameFiberForward f g hf (f x) = g x :=
  (hfg ..).mp (hf.surjective (f x)).choose_spec

def quotientSameFibersHomeomorph : Y ≃ₜ Z where
  toFun := sameFiberForward f g hf
  invFun := sameFiberForward g f hg
  left_inv y := by
    obtain ⟨x, rfl⟩ := hf.surjective y
    simp_all [sameFiberForward_apply]
  right_inv z := by
    obtain ⟨x, rfl⟩ := hg.surjective z
    simp_all [sameFiberForward_apply]
  continuous_toFun := by
    apply hf.continuous_iff.mpr
    have he : sameFiberForward f g hf ∘ f = g :=
      funext (sameFiberForward_apply f g hf hfg)
    rw [he]
    exact hg.continuous
  continuous_invFun := by
    apply hg.continuous_iff.mpr
    have he : sameFiberForward g f hg ∘ g = f :=
      funext (sameFiberForward_apply g f hg fun a b => (hfg a b).symm)
    rw [he]
    exact hf.continuous

@[simp] theorem quotientSameFibersHomeomorph_apply x :
    quotientSameFibersHomeomorph f g hf hg hfg (f x) = g x :=
  sameFiberForward_apply f g hf hfg x

end FiniteChains

namespace Whitehead

open scoped unitInterval Topology

/-! Connectedness of the boundary used in Mathlib's two-dimensional based-loop model. -/

/-- A side of the unit square. -/
def squareEdge (i : Fin 2) v (s : I) :=
  fun j => if j = i then v else s

theorem squareEdge_continuous i v : Continuous (squareEdge i v) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simpa [squareEdge, h] using continuous_const
  · exact continuous_id.congr fun s => by simp_all [squareEdge]

theorem square_boundary_eq : Cube.boundary (Fin 2) =
    ((Set.range (squareEdge 0 0) ∪ Set.range (squareEdge 1 0)) ∪
      Set.range (squareEdge 0 1)) ∪ Set.range (squareEdge 1 1) := by
  ext t
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · rcases hi with hi | hi
      · exact Or.inl (Or.inl (Or.inl ⟨t 1, by apply funext; intro j; fin_cases j; exact hi.symm; rfl⟩))
      · exact Or.inl (Or.inr ⟨t 1, by apply funext; intro j; fin_cases j; exact hi.symm; rfl⟩)
    · rcases hi with hi | hi
      · exact Or.inl (Or.inl (Or.inr ⟨t 0, by apply funext; intro j; fin_cases j; rfl; exact hi.symm⟩))
      · exact Or.inr ⟨t 0, by apply funext; intro j; fin_cases j; rfl; exact hi.symm⟩
  · rintro (((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩)
    · exact ⟨0, Or.inl (by simp [squareEdge])⟩
    · exact ⟨1, Or.inl (by simp [squareEdge])⟩
    · exact ⟨0, Or.inr (by simp [squareEdge])⟩
    · exact ⟨1, Or.inr (by simp [squareEdge])⟩

/-- The boundary of the two-dimensional cube is preconnected. -/
theorem square_boundary_isPreconnected : IsPreconnected (Cube.boundary (Fin 2)) := by
  rw [square_boundary_eq]
  have he i v :=
    isPreconnected_range (squareEdge_continuous i v)
  have h00 : squareEdge 0 0 0 = squareEdge 1 0 0 := by
    ext j; simp [squareEdge]
  have h10 : squareEdge 0 1 0 = squareEdge 1 0 1 := by
    ext j; fin_cases j <;> simp [squareEdge]
  have h01 : squareEdge 1 1 0 = squareEdge 0 0 1 := by
    ext j; fin_cases j <;> simp [squareEdge]
  have hleft : IsPreconnected (Set.range (squareEdge 0 0) ∪ Set.range (squareEdge 1 0)) := (he 0 0).union' ⟨squareEdge 0 0 0, ⟨0, rfl⟩, ⟨0, h00.symm⟩⟩ (he 1 0)
  have hthree : IsPreconnected ((Set.range (squareEdge 0 0) ∪ Set.range (squareEdge 1 0)) ∪ Set.range (squareEdge 0 1)) := hleft.union'
    ⟨squareEdge 0 1 0, Or.inr ⟨1, h10.symm⟩, ⟨0, rfl⟩⟩ (he 0 1)
  exact hthree.union'
    ⟨squareEdge 1 1 0, Or.inl (Or.inl ⟨1, h01.symm⟩), ⟨0, rfl⟩⟩ (he 1 1)

end Whitehead

namespace FiniteChains.RelativeAttachment

section

open scoped Topology unitInterval
open Topology

/-! The four closed sides give an actual compact quotient presentation
of the square boundary. Maps and homotopies on the sides descend whenever
their values agree at the corners. -/

abbrev SquareSide := Fin 2 × Bool

abbrev SquareBoundary := Cube.boundary (Fin 2)

def boolEndpoint (b : Bool) : I := if b then 1 else 0

theorem boolEndpoint_injective : Function.Injective boolEndpoint := by
  simp [boolEndpoint]

theorem boolEndpoint_zero_or_one b : boolEndpoint b = 0 ∨ boolEndpoint b = 1 := by
  simp [boolEndpoint]

def squareSideMap (s : SquareSide) : C(I, SquareBoundary) where
  toFun t := ⟨Whitehead.squareEdge s.1 (boolEndpoint s.2) t, s.1, by
    rcases boolEndpoint_zero_or_one s.2 with h | h
    · simp_all [Whitehead.squareEdge]
    · simp_all [Whitehead.squareEdge]⟩
  continuous_toFun := (Whitehead.squareEdge_continuous ..).subtype_mk _

def squareSideQuotient : C((Σ _ : SquareSide, I), SquareBoundary) :=
  ⟨fun st => squareSideMap st.1 st.2, continuous_sigma fun s => (squareSideMap s).continuous⟩

theorem squareSideQuotient_surjective : Function.Surjective squareSideQuotient := by
  intro x
  obtain ⟨i, hi⟩ := x.property
  rcases hi with hi | hi
  · refine ⟨⟨(i, false), x.val (if i = 0 then 1 else 0)⟩, ?_⟩
    apply Subtype.ext
    funext j
    fin_cases i <;> fin_cases j <;> simp_all [squareSideQuotient, squareSideMap,
      Whitehead.squareEdge, boolEndpoint]
  · refine ⟨⟨(i, true), x.val (if i = 0 then 1 else 0)⟩, ?_⟩
    apply Subtype.ext
    funext j
    fin_cases i <;> fin_cases j <;> simp_all [squareSideQuotient, squareSideMap,
      Whitehead.squareEdge, boolEndpoint]

/-- Two different sides meet only at their prescribed endpoints. -/
theorem squareSideMap_fiber {s r : SquareSide} {t u : I}
    (h : squareSideMap s t = squareSideMap r u) :
    (s = r ∧ t = u) ∨ (t = boolEndpoint r.2 ∧ u = boolEndpoint s.2) := by
  have hv : Whitehead.squareEdge s.1 (boolEndpoint s.2) t =
      Whitehead.squareEdge r.1 (boolEndpoint r.2) u := congrArg Subtype.val h
  by_cases hi : s.1 = r.1
  · have hb : boolEndpoint s.2 = boolEndpoint r.2 := by
      have he := congrFun hv s.1
      simpa [Whitehead.squareEdge, hi] using he
    have hs := Prod.ext hi (boolEndpoint_injective hb)
    subst r
    have ht : t = u := by
      have he := congrFun hv (if s.1 = 0 then 1 else 0)
      grind [Whitehead.squareEdge]
    simp_all
  · refine Or.inr ⟨?_, ?_⟩
    · have he := congrFun hv r.1
      simp_all [Whitehead.squareEdge, Ne.symm]
    · have he := congrFun hv s.1
      simp_all [Whitehead.squareEdge, Ne.symm]

theorem squareSideQuotient_isQuotientMap : IsQuotientMap squareSideQuotient :=
  squareSideQuotient.continuous.isClosedMap.isQuotientMap
    squareSideQuotient.continuous squareSideQuotient_surjective

variable {X : Type} [TopologicalSpace X]

def squareBoundaryDesc (f : C((Σ _ : SquareSide, I), X))
    (hf : ∀ a b, squareSideQuotient a = squareSideQuotient b → f a = f b) :
    C(SquareBoundary, X) where
  toFun x := f (Function.surjInv squareSideQuotient_surjective x)
  continuous_toFun := by
    apply squareSideQuotient_isQuotientMap.continuous_iff.mpr
    have he : (fun x => f (Function.surjInv squareSideQuotient_surjective x)) ∘
        squareSideQuotient = f := by
      funext a
      exact hf _ a (Function.surjInv_eq squareSideQuotient_surjective _)
    rw [he]
    exact f.continuous

@[simp] theorem squareBoundaryDesc_side (f : C((Σ _ : SquareSide, I), X))
    hf
    s t :
    squareBoundaryDesc f hf (squareSideMap s t) = f ⟨s, t⟩ :=
  hf _ _ (Function.surjInv_eq squareSideQuotient_surjective _)

def squareBoundaryPasting (f : SquareSide → C(I, X))
    (V : SquareBoundary → X)
    (hV : ∀ s t, t = 0 ∨ t = 1 → f s t = V (squareSideMap s t)) :
    C(SquareBoundary, X) := by
  let F : C((Σ _ : SquareSide, I), X) :=
    ⟨fun st => f st.1 st.2, continuous_sigma fun s => (f s).continuous⟩
  apply squareBoundaryDesc F
  rintro ⟨s, t⟩ ⟨r, u⟩ he
  change f s t = f r u
  rcases squareSideMap_fiber he with ⟨rfl, rfl⟩ | ⟨ht, hu⟩
  · rfl
  · change t = boolEndpoint r.2 at ht
    change u = boolEndpoint s.2 at hu
    rw [hV s t (by rw [ht]; exact boolEndpoint_zero_or_one r.2),
      hV r u (by rw [hu]; exact boolEndpoint_zero_or_one s.2)]
    exact congrArg V he

@[simp] theorem squareBoundaryPasting_side f
    (V : SquareBoundary → X)
    hV
    s t :
    squareBoundaryPasting f V hV (squareSideMap s t) = f s t := by
  simp [squareBoundaryPasting]

/-- Jointly continuous side homotopies paste to a jointly continuous
boundary homotopy. Only corner values of `V` are used, so no continuity
of a chosen family of vertex paths over the whole boundary is required. -/
def squareBoundaryHomotopyPasting (H : SquareSide → C(I × I, X))
    (V : I → SquareBoundary → X)
    (hV : ∀ s τ t, t = 0 ∨ t = 1 → H s (τ, t) = V τ (squareSideMap s t)) :
    C(I × SquareBoundary, X) := by
  let F : C((Σ _ : SquareSide, I), C(I, X)) :=
    ⟨fun st => ((H st.1).comp ⟨Prod.swap, continuous_swap⟩).curry st.2,
      continuous_sigma fun s => ((H s).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous⟩
  have hF : ∀ a b, squareSideQuotient a = squareSideQuotient b → F a = F b := by
    rintro ⟨s, t⟩ ⟨r, u⟩ he
    apply ContinuousMap.ext
    intro τ
    change H s (τ, t) = H r (τ, u)
    rcases squareSideMap_fiber he with ⟨rfl, rfl⟩ | ⟨ht, hu⟩
    · rfl
    · change t = boolEndpoint r.2 at ht
      change u = boolEndpoint s.2 at hu
      rw [hV s τ t (by rw [ht]; exact boolEndpoint_zero_or_one r.2),
        hV r τ u (by rw [hu]; exact boolEndpoint_zero_or_one s.2)]
      exact congrArg (V τ) he
  exact (squareBoundaryDesc F hF).uncurry.comp ⟨Prod.swap, continuous_swap⟩

@[simp] theorem squareBoundaryHomotopyPasting_side
    H (V : I → SquareBoundary → X)
    hV
    s τ t :
    squareBoundaryHomotopyPasting H V hV (τ, squareSideMap s t) = H s (τ, t) := by
  simp [squareBoundaryHomotopyPasting]

end

section

open scoped unitInterval
open Set Topology

/-! A genuine once-around interval parametrization of the square boundary. -/

def squareCorner00 := squareSideMap (0, false) 0

def squareCorner01 := squareSideMap (0, false) 1

def squareCorner11 := squareSideMap (0, true) 1

def squareCorner10 := squareSideMap (0, true) 0

def squareTraversalLeft : Path squareCorner00 squareCorner01 where
  toContinuousMap := squareSideMap (0, false)
  source' := rfl
  target' := rfl

def squareTraversalTop : Path squareCorner01 squareCorner11 where
  toContinuousMap := squareSideMap (1, true)
  source' := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  target' := by apply Subtype.ext; funext i; fin_cases i <;> rfl

def squareTraversalRight :=
  ({ toContinuousMap := squareSideMap (0, true)
     source' := rfl
     target' := rfl } : Path squareCorner10 squareCorner11).symm

def squareTraversalBottom :=
  ({ toContinuousMap := squareSideMap (1, false)
     source' := by apply Subtype.ext; funext i; fin_cases i <;> rfl
     target' := by apply Subtype.ext; funext i; fin_cases i <;> rfl } :
      Path squareCorner00 squareCorner10).symm

/-- The balanced concatenation allocates one quarter of the interval to
each side, in positive once-around order. -/
def squareBoundaryTraversal :=
  (squareTraversalLeft.trans squareTraversalTop).trans
    (squareTraversalRight.trans squareTraversalBottom)

theorem squareBoundaryTraversal_surjective : Function.Surjective squareBoundaryTraversal := by
  intro z
  obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
  change squareSideMap s t ∈ Set.range squareBoundaryTraversal
  simp only [squareBoundaryTraversal, Path.trans_range]
  rcases s with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact Or.inl (Or.inl ⟨t, rfl⟩)
  · exact Or.inr (Or.inl ⟨unitInterval.symm t, by
      simp [squareTraversalRight]⟩)
  · exact Or.inr (Or.inr ⟨unitInterval.symm t, by
      simp [squareTraversalBottom]⟩)
  · exact Or.inl (Or.inr ⟨t, rfl⟩)

/-- There is no hidden multiple traversal: only zero and one coincide. -/
theorem squareBoundaryTraversal_fiber {s t : I}
    (h : squareBoundaryTraversal s = squareBoundaryTraversal t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have coords u :
      (((squareBoundaryTraversal u).val 0 : ℝ), ((squareBoundaryTraversal u).val 1 : ℝ)) =
        if (u : ℝ) ≤ 1 / 2 then
          if 2 * (u : ℝ) ≤ 1 / 2 then (0, 4 * (u : ℝ)) else (4 * (u : ℝ) - 1, 1)
        else if 2 * (u : ℝ) - 1 ≤ 1 / 2 then (1, 3 - 4 * u)
        else (4 - 4 * (u : ℝ), 0) := by
    simp only [squareBoundaryTraversal, Path.trans_apply]
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · rw [dif_pos hu, if_pos hu]
      by_cases hv : 2 * (u : ℝ) ≤ 1 / 2
      · rw [dif_pos hv, if_pos hv]
        simp [squareTraversalLeft, squareSideMap, Whitehead.squareEdge, boolEndpoint]
        ring
      · rw [dif_neg hv, if_neg hv]
        simp [squareTraversalTop, squareSideMap, Whitehead.squareEdge, boolEndpoint]
        ring
    · rw [dif_neg hu, if_neg hu]
      by_cases hv : 2 * (u : ℝ) - 1 ≤ 1 / 2
      · rw [dif_pos hv, if_pos hv]
        simp [squareTraversalRight, squareSideMap, Whitehead.squareEdge, boolEndpoint,
          Path.symm_apply, Function.comp_apply, unitInterval.coe_symm_eq]
        ring
      · rw [dif_neg hv, if_neg hv]
        simp [squareTraversalBottom, squareSideMap, Whitehead.squareEdge, boolEndpoint,
          Path.symm_apply, Function.comp_apply, unitInterval.coe_symm_eq]
        ring
  have he := (coords s).symm.trans
    ((congrArg (fun z : SquareBoundary => ((z.val 0 : ℝ), (z.val 1 : ℝ))) h).trans (coords t))
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> rcases he with ⟨h₀, h₁⟩ <;>
    first
    | exact Or.inl (Subtype.ext (by linarith))
    | exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith),
        Subtype.ext (show (t : ℝ) = 1 by linarith)⟩)
    | exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith),
        Subtype.ext (show (t : ℝ) = 0 by linarith)⟩)

theorem squareBoundaryTraversal_isQuotientMap : IsQuotientMap squareBoundaryTraversal :=
  squareBoundaryTraversal.continuous.isClosedMap.isQuotientMap
    squareBoundaryTraversal.continuous squareBoundaryTraversal_surjective

variable {X : Type} [TopologicalSpace X]

def squareLoopDesc {x : X} (p : Path x x) : C(SquareBoundary, X) where
  toFun z := p (Function.surjInv squareBoundaryTraversal_surjective z)
  continuous_toFun := by
    apply squareBoundaryTraversal_isQuotientMap.continuous_iff.mpr
    have he : (fun z => p (Function.surjInv squareBoundaryTraversal_surjective z)) ∘
        squareBoundaryTraversal = p := by
      funext t
      change p (Function.surjInv squareBoundaryTraversal_surjective (squareBoundaryTraversal t)) = p t
      have h := Function.surjInv_eq squareBoundaryTraversal_surjective (squareBoundaryTraversal t)
      rcases squareBoundaryTraversal_fiber h with h | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact congrArg p h
      · simp_all
      · simp_all
    rw [he]
    exact p.continuous

@[simp] theorem squareLoopDesc_traversal {x : X} (p : Path x x) t :
    squareLoopDesc p (squareBoundaryTraversal t) = p t := by
  have h := Function.surjInv_eq squareBoundaryTraversal_surjective (squareBoundaryTraversal t)
  rcases squareBoundaryTraversal_fiber h with h | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact congrArg p h
  · change p _ = p t
    simp_all
  · change p _ = p t
    simp_all

theorem squareLoopDesc_map (f : C(SquareBoundary, X)) :
    squareLoopDesc (squareBoundaryTraversal.map f.continuous) = f := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := squareBoundaryTraversal_surjective z
  exact squareLoopDesc_traversal _ t

/-- A homotopy of based traversal loops gives a homotopy of the actual
attaching maps; equality of group words is never used as a substitute. -/
def squareLoopDescHomotopy {x : X} {p q : Path x x} (H : p.Homotopy q) :
    (squareLoopDesc p).Homotopy (squareLoopDesc q) := by
  let F := (H.toHomotopy.toContinuousMap.comp
    ⟨Prod.swap, continuous_swap⟩).curry
  let D : C(SquareBoundary, C(I, X)) := {
    toFun z := F (Function.surjInv squareBoundaryTraversal_surjective z)
    continuous_toFun := by
      apply squareBoundaryTraversal_isQuotientMap.continuous_iff.mpr
      have he : (fun z => F (Function.surjInv squareBoundaryTraversal_surjective z)) ∘
          squareBoundaryTraversal = F := by
        funext s
        apply ContinuousMap.ext
        intro τ
        have hs := Function.surjInv_eq squareBoundaryTraversal_surjective (squareBoundaryTraversal s)
        rcases squareBoundaryTraversal_fiber hs with hs | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
        · exact congrArg (fun z => H (τ, z)) hs
        · change H (τ, _) = H (τ, s)
          rw [h₀, h₁, H.source, H.target]
        · change H (τ, _) = H (τ, s)
          rw [h₀, h₁, H.source, H.target]
      rw [he]
      exact F.continuous }
  exact {
    toContinuousMap := D.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun z => H.apply_zero _
    map_one_left := fun z => H.apply_one _ }

theorem squareLoopDesc_homotopic {x : X} {p q : Path x x} (H : p.Homotopic q) :
    (squareLoopDesc p).Homotopic (squareLoopDesc q) :=
  Nonempty.map squareLoopDescHomotopy H

end

section

open scoped unitInterval Topology
variable (E : Type u) [NormedAddCommGroup E]

/-! An explicit homotopy extension for the boundary of a closed unit ball.
Projection away from `(2, 0)` retracts the cylinder onto its bottom and sides.
No homotopy extension hypothesis is assumed. -/

abbrev ClosedUnitBall := {x : E // ‖x‖ ≤ 1}

abbrev UnitBoundary := {x : E // ‖x‖ = 1}

def unitBoundaryInclusion : C(UnitBoundary E, ClosedUnitBall E) :=
  ⟨fun x => ⟨x.val, x.property.le⟩, continuous_subtype_val.subtype_mk _⟩

abbrev BallCylinderBoundary :=
  {z : I × ClosedUnitBall E // z.1 = 0 ∨ ‖z.2.val‖ = 1}

variable {E}

def cylinderDenominator (z : I × ClosedUnitBall E) :=
  max (2 - (z.1 : ℝ)) (2 * ‖z.2.val‖)

theorem cylinderDenominator_pos (z : I × ClosedUnitBall E) :
    0 < cylinderDenominator z := by
  have h := z.1.2.2
  have hle : 2 - (z.1 : ℝ) ≤ cylinderDenominator z := le_max_left ..
  linarith

theorem cylinderDenominator_le_two (z : I × ClosedUnitBall E) :
    cylinderDenominator z ≤ 2 := by
  apply max_le <;> grind

def cylinderScale (z : I × ClosedUnitBall E) :=
  2 / cylinderDenominator z

theorem cylinderScale_nonneg (z : I × ClosedUnitBall E) :
    0 ≤ cylinderScale z :=
  div_nonneg (by norm_num) (cylinderDenominator_pos z).le

theorem cylinderScale_mul_denominator (z : I × ClosedUnitBall E) :
    cylinderScale z * cylinderDenominator z = 2 :=
  div_mul_cancel₀ _ (ne_of_gt (cylinderDenominator_pos z))

theorem cylinderScale_one_le (z : I × ClosedUnitBall E) :
    1 ≤ cylinderScale z := by
  apply (le_div_iff₀ (cylinderDenominator_pos z)).mpr
  simpa using cylinderDenominator_le_two z

theorem cylinderScale_continuous :
    Continuous (cylinderScale : I × ClosedUnitBall E → ℝ) := by
  apply continuous_const.div
  · unfold cylinderDenominator
    fun_prop
  · exact fun z => ne_of_gt (cylinderDenominator_pos z)

def cylinderTime (z : I × ClosedUnitBall E) : I :=
  ⟨2 - cylinderScale z * (2 - z.1), by
    have hscale := cylinderScale_nonneg z
    have hmul := cylinderScale_mul_denominator z
    have hden : 2 - (z.1 : ℝ) ≤ cylinderDenominator z := le_max_left ..
    have hbound := mul_le_mul_of_nonneg_left hden hscale
    constructor
    · linarith
    · have hone := cylinderScale_one_le z
      have ht : 1 ≤ 2 - (z.1 : ℝ) := by grind
      have hlower := mul_le_mul_of_nonneg_left ht hscale
      linarith⟩

theorem cylinderTime_continuous :
    Continuous (cylinderTime : I × ClosedUnitBall E → I) :=
  (continuous_const.sub (cylinderScale_continuous.mul
    (continuous_const.sub continuous_fst.subtype_val))).subtype_mk _

variable [NormedSpace ℝ E]

def cylinderPoint (z : I × ClosedUnitBall E) : ClosedUnitBall E :=
  ⟨cylinderScale z • z.2.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cylinderScale_nonneg z)]
    have hden : 2 * ‖z.2.val‖ ≤ cylinderDenominator z := le_max_right ..
    have hm := mul_le_mul_of_nonneg_left hden (cylinderScale_nonneg z)
    have he := cylinderScale_mul_denominator z
    nlinarith⟩

theorem cylinderPoint_continuous :
    Continuous (cylinderPoint : I × ClosedUnitBall E → ClosedUnitBall E) :=
  (cylinderScale_continuous.smul continuous_snd.subtype_val).subtype_mk _

theorem cylinderTime_or_point_boundary (z : I × ClosedUnitBall E) :
    cylinderTime z = 0 ∨ ‖(cylinderPoint z).val‖ = 1 := by
  by_cases h : 2 * ‖z.2.val‖ ≤ 2 - z.1
  · left
    apply Subtype.ext
    have he := cylinderScale_mul_denominator z
    rw [cylinderDenominator, max_eq_left h] at he
    change 2 - cylinderScale z * (2 - z.1) = 0
    linarith
  · right
    have he := cylinderScale_mul_denominator z
    rw [cylinderDenominator, max_eq_right (le_of_not_ge h)] at he
    erw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cylinderScale_nonneg z)]
    nlinarith

/-- The actual cylinder retraction, valid for every real normed vector space. -/
def ballCylinderRetraction : C(I × ClosedUnitBall E, BallCylinderBoundary E) :=
  ⟨fun z => ⟨(cylinderTime z, cylinderPoint z), cylinderTime_or_point_boundary z⟩,
    (cylinderTime_continuous.prodMk cylinderPoint_continuous).subtype_mk _⟩

omit [NormedSpace ℝ E] in
theorem cylinderScale_eq_one (z : I × ClosedUnitBall E)
    (hz : z.1 = 0 ∨ ‖z.2.val‖ = 1) : cylinderScale z = 1 := by
  have hden : cylinderDenominator z = 2 := by
    apply le_antisymm (cylinderDenominator_le_two z)
    rcases hz with ht | hx
    · have h : 2 - (z.1 : ℝ) ≤ cylinderDenominator z := le_max_left ..
      simp_all
    · have h : 2 * ‖z.2.val‖ ≤ cylinderDenominator z := le_max_right ..
      simp_all
  simp_all [cylinderScale]

theorem ballCylinderRetraction_fixed (z : BallCylinderBoundary E) :
    ballCylinderRetraction z.val = z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change 2 - cylinderScale z.val * (2 - z.val.1) = z.val.1
    rw [cylinderScale_eq_one z.val z.property]
    ring
  · apply Subtype.ext
    change cylinderScale z.val • z.val.2.val = z.val.2.val
    rw [cylinderScale_eq_one z.val z.property, one_smul]

variable {Z : Type v} [TopologicalSpace Z]

def ballBoundaryPastingFun (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z)) (z : BallCylinderBoundary E) :=
  if ht : z.val.1 = 0 then f z.val.2
  else H (z.val.1, ⟨z.val.2.val, z.property.resolve_left ht⟩)

section

omit [NormedSpace ℝ E]

theorem ballBoundaryPastingFun_bottom (f : C(ClosedUnitBall E, Z))
    H z (hz : z.val.1 = 0) :
    ballBoundaryPastingFun f H z = f z.val.2 := by
  simp_all [ballBoundaryPastingFun]

theorem ballBoundaryPastingFun_side (f : C(ClosedUnitBall E, Z))
    H
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x))
    z hz :
    ballBoundaryPastingFun f H z = H (z.val.1, ⟨z.val.2.val, hz⟩) := by
  by_cases ht : z.val.1 = 0
  · rw [ballBoundaryPastingFun_bottom f H z ht, ht, h₀]
    rfl
  · simp_all [ballBoundaryPastingFun]

end

/-- The supplied disk map and its boundary homotopy paste continuously on
the closed bottom and side of the cylinder. -/
def ballBoundaryPasting (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x)) :
    C(BallCylinderBoundary E, Z) where
  toFun := ballBoundaryPastingFun f H
  continuous_toFun := by
    let B : Set (BallCylinderBoundary E) := {z | z.val.1 = 0}
    let S : Set (BallCylinderBoundary E) := {z | ‖z.val.2.val‖ = 1}
    have hB : IsClosed B := isClosed_eq (by fun_prop) continuous_const
    have hS : IsClosed S := isClosed_eq (by fun_prop) continuous_const
    have hcover : B ∪ S = Set.univ := by
      apply Set.eq_univ_of_forall
      exact fun z => z.property
    have hf : ContinuousOn (ballBoundaryPastingFun f H) B := by
      apply (f.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      intro z hz
      exact ballBoundaryPastingFun_bottom f H z hz
    have hh : ContinuousOn (ballBoundaryPastingFun f H) S := by
      rw [continuousOn_iff_continuous_domRestrict]
      let k : C(S, I × UnitBoundary E) := {
        toFun := fun z => (z.val.val.1, ⟨z.val.val.2.val, z.property⟩)
        continuous_toFun := by fun_prop }
      have he : S.domRestrict (ballBoundaryPastingFun f H) = H ∘ k := by
        funext z
        exact ballBoundaryPastingFun_side f H h₀ z.val z.property
      rw [he]
      exact H.continuous.comp k.continuous
    rw [← continuousOn_univ, ← hcover]
    exact hf.union_of_isClosed hh hB hS

/-- Explicit homotopy extension across a closed disk. -/
def ballHomotopyExtension (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x)) :=
  (ballBoundaryPasting f H h₀).comp ballCylinderRetraction

@[simp] theorem ballHomotopyExtension_zero (f : C(ClosedUnitBall E, Z))
    H
    h₀ x :
    ballHomotopyExtension f H h₀ (0, x) = f x := by
  change ballBoundaryPasting f H h₀ (ballCylinderRetraction (0, x)) = f x
  rw [ballCylinderRetraction_fixed (⟨(0, x), Or.inl rfl⟩ : BallCylinderBoundary E)]
  exact ballBoundaryPastingFun_bottom f H _ rfl

@[simp] theorem ballHomotopyExtension_boundary (f : C(ClosedUnitBall E, Z))
    H
    h₀
    t x :
    ballHomotopyExtension f H h₀ (t, unitBoundaryInclusion E x) = H (t, x) := by
  change ballBoundaryPasting f H h₀
    (ballCylinderRetraction (t, unitBoundaryInclusion E x)) = H (t, x)
  rw [ballCylinderRetraction_fixed
    (⟨(t, unitBoundaryInclusion E x), Or.inr x.property⟩ : BallCylinderBoundary E)]
  exact ballBoundaryPastingFun_side f H h₀ _ x.property

end

section

open scoped Topology unitInterval

/-! Affine coordinates identify the actual sup-norm disk boundary with
the square boundary, and the one-dimensional disk with the unit interval. -/

theorem norm_coordinate_bounds {n : ℕ} (x : Fin n → ℝ)
    (hx : ‖x‖ ≤ 1) i : -1 ≤ x i ∧ x i ≤ 1 := by
  have hi := (Real.norm_eq_abs (x i)) ▸ (norm_le_pi_norm x i).trans hx
  exact abs_le.mp hi

theorem norm_one_coordinate {n : ℕ} (x : Fin n → ℝ) (hx : ‖x‖ = 1) :
    ∃ i, x i = 1 ∨ x i = -1 := by
  by_contra! h
  have hl : ‖x‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i => by
    have hu := (norm_le_pi_norm x i).trans hx.le
    grind [Real.norm_eq_abs]
  simp_all

def unitBoundarySquareHomeomorph : UnitBoundary (Fin 2 → ℝ) ≃ₜ SquareBoundary where
  toFun x := ⟨fun i => ⟨(x.val i + 1) / 2, by
      have hi := norm_coordinate_bounds x.val x.property.le i
      constructor <;> linarith⟩, by
    obtain ⟨i, hi | hi⟩ := norm_one_coordinate x.val x.property
    · exact ⟨i, Or.inr (Subtype.ext (by simp [hi]))⟩
    · exact ⟨i, Or.inl (Subtype.ext (by simp [hi]))⟩⟩
  invFun x := ⟨fun i => 2 * (x.val i) - 1, by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      grind [Real.norm_eq_abs]
    · obtain ⟨i, hi | hi⟩ := x.property
      · have h := norm_le_pi_norm (fun j => 2 * (x.val j : ℝ) - 1) i
        simp_all
      · have h := norm_le_pi_norm (fun j => 2 * (x.val j : ℝ) - 1) i
        norm_num only [hi, Set.Icc.coe_one, mul_one, show 2 - 1 = 1 by norm_num,
          norm_one] at h
        exact h⟩
  left_inv x := by
    ring
  right_inv x := by
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_const.mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))).sub
        continuous_const

def oneBallIntervalHomeomorph : ClosedUnitBall (Fin 1 → ℝ) ≃ₜ I where
  toFun x := ⟨(x.val 0 + 1) / 2, by
    have hi := norm_coordinate_bounds x.val x.property 0
    constructor <;> linarith⟩
  invFun t := ⟨fun _ => 2 * t - 1, by
    rw [pi_norm_const, Real.norm_eq_abs]
    grind⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim ..
    subst i
    dsimp
    ring
  right_inv t := by
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

def oneBoundaryPoint (b : Bool) : UnitBoundary (Fin 1 → ℝ) :=
  ⟨fun _ => if b then 1 else -1, by cases b <;> simp [pi_norm_const]⟩

theorem oneBoundary_eq a :
    a = oneBoundaryPoint false ∨ a = oneBoundaryPoint true := by
  obtain ⟨i, hi | hi⟩ := norm_one_coordinate a.val a.property
  · apply Or.inr
    apply Subtype.ext
    funext j
    have hj : j = i := Subsingleton.elim ..
    simp_all [oneBoundaryPoint]
  · apply Or.inl
    apply Subtype.ext
    funext j
    have hj : j = i := Subsingleton.elim ..
    simp_all [oneBoundaryPoint]

@[simp] theorem oneBallIntervalHomeomorph_boundary b :
    oneBallIntervalHomeomorph (unitBoundaryInclusion _ (oneBoundaryPoint b)) =
      boolEndpoint b := by
  apply Subtype.ext
  cases b <;> norm_num [oneBallIntervalHomeomorph, unitBoundaryInclusion,
    oneBoundaryPoint, boolEndpoint]

end

section

open Set Topology TopologicalSpace
variable {A X D : Type u}

/-! An explicit attachment space retaining every point of its base. -/

/-- The old points and the interior points are distinct summands. The base
map is retained in the type because it determines the attachment topology. -/
def Space (_r : A → X) (i : A → D) :=
  X ⊕ {d : D // d ∉ Set.range i}

def old (r : A → X) (i : A → D) : X → Space r i := Sum.inl

def cell (r : A → X) (i : A → D) (d : D) : Space r i :=
  if h : d ∈ Set.range i then Sum.inl (r (Classical.choose h))
  else Sum.inr ⟨d, h⟩

def quotientMap (r : A → X) (i : A → D) :=
  Sum.elim (old r i) (cell r i)

/-- The genuinely added interior points. -/
def fresh (r : A → X) i : {d : D // d ∉ Set.range i} → Space r i :=
  Sum.inr

theorem old_injective (r : A → X) (i : A → D) : Function.Injective (old r i) :=
  Sum.inl_injective

@[simp] theorem cell_of_not_mem (r : A → X) i (d : D)
    hd : cell r i d = Sum.inr ⟨d, hd⟩ := by
  simp_all [cell]

theorem cell_boundary (r : A → X) (i : A → D) (hi : Function.Injective i) a :
    cell r i (i a) = old r i (r a) := by
  have h : i a ∈ Set.range i := ⟨a, rfl⟩
  simp only [cell, old]
  grind

theorem quotientMap_surjective (r : A → X) (i : A → D) :
    Function.Surjective (quotientMap r i) := by
  rintro (x | d)
  · exact ⟨Sum.inl x, rfl⟩
  · exact ⟨Sum.inr d.val, cell_of_not_mem r i d.val d.property⟩

variable [TopologicalSpace X] [TopologicalSpace D]

/-- The topology is exactly the quotient topology for adjoining the disks
along their boundaries; it is not the disjoint-sum topology on `Space`. -/
instance topology (r : A → X) (i : A → D) : TopologicalSpace (Space r i) :=
  TopologicalSpace.coinduced (quotientMap r i) inferInstance

theorem quotientMap_continuous (r : A → X) (i : A → D) :
    Continuous (quotientMap r i) := continuous_coinduced_rng

theorem old_continuous (r : A → X) (i : A → D) : Continuous (old r i) :=
  (quotientMap_continuous r i).comp continuous_inl

theorem cell_continuous (r : A → X) (i : A → D) : Continuous (cell r i) :=
  (quotientMap_continuous r i).comp continuous_inr

theorem fresh_continuous (r : A → X) (i : A → D) : Continuous (fresh r i) := by
  have he : fresh r i = cell r i ∘ Subtype.val := by
    aesop
  rw [he]
  exact (cell_continuous r i).comp continuous_subtype_val

section

omit [TopologicalSpace X] [TopologicalSpace D]

theorem old_preimage_fresh_image (r : A → X) (i : A → D)
    S :
    (old r i) ⁻¹' ((fresh r i) '' S) = ∅ := by
  ext x
  constructor
  · rintro ⟨d, _, he⟩
    exact Sum.inr_ne_inl he
  · exact False.elim

theorem cell_preimage_fresh_image (r : A → X) (i : A → D)
    S :
    (cell r i) ⁻¹' ((fresh r i) '' S) = Subtype.val '' S := by
  ext d
  constructor
  · rintro ⟨v, hv, he⟩
    by_cases hd : d ∈ Set.range i
    · have he' : Sum.inr v = Sum.inl (r (Classical.choose hd)) := by
        simp only [fresh, cell] at he
        rw [dite_eq_left] at he
        exact he
      exact (Sum.inr_ne_inl he').elim
    · have hvd : v = ⟨d, hd⟩ := by
        apply Sum.inr_injective
        simp only [fresh, cell] at he
        rw [dite_eq_right] at he
        exact he
      exact ⟨v, hv, congrArg Subtype.val hvd⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (cell_of_not_mem r i v.val v.property).symm⟩

end

/-- The new interiors have their original topology and form an open subset
of the attachment whenever the boundary is closed. -/
theorem fresh_isOpenEmbedding (r : A → X) (i : A → D)
    (hi : IsClosed (Set.range i)) : IsOpenEmbedding (fresh r i) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (fresh_continuous r i) Sum.inr_injective
  intro S hS
  apply isOpen_coinduced.mpr
  apply isOpen_sum_iff.mpr
  constructor
  · erw [old_preimage_fresh_image]
    exact isOpen_empty
  · erw [cell_preimage_fresh_image]
    exact hi.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ hS

omit [TopologicalSpace X] [TopologicalSpace D] in
theorem old_fresh_disjoint (r : A → X) (i : A → D) :
    Disjoint (Set.range (old r i)) (Set.range (fresh r i)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨d, hd⟩
  exact Sum.inr_ne_inl hd

variable {Z : Type u} [TopologicalSpace Z]

def descFun (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z)) :
    Space r i → Z := Sum.elim f fun d => g d.val

theorem descFun_cell (r : A → X) i f (g : C(D, Z))
    (h : ∀ a, f (r a) = g (i a)) d : descFun r i f g (cell r i d) = g d := by
  simp only [cell, descFun]
  grind

/-- The actual continuous pushout map determined by compatible maps on the
base and the disks. -/
def desc r (i : A → D) (f : C(X, Z)) (g : C(D, Z))
    (h : ∀ a, f (r a) = g (i a)) : C(Space r i, Z) where
  toFun := descFun r i f g
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    have he : descFun r i f g ∘ quotientMap r i = Sum.elim f g := by
      funext z
      cases z with
      | inl x => rfl
      | inr d => exact descFun_cell r i f g h d
    rw [he]
    exact f.continuous.sumElim g.continuous

@[simp] theorem desc_old r (i : A → D) f (g : C(D, Z))
    h (x : X) : desc r i f g h (old r i x) = f x := rfl

@[simp] theorem desc_cell (r : A → X) i f (g : C(D, Z))
    h d : desc r i f g h (cell r i d) = g d :=
  descFun_cell r i f g h d

theorem hom_ext (r : A → X) (i : A → D) {f g : C(Space r i, Z)}
    (hOld : ∀ x, f (old r i x) = g (old r i x))
    (hCell : ∀ d, f (cell r i d) = g (cell r i d)) : f = g := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨z, rfl⟩ := quotientMap_surjective r i z
  cases z with
  | inl x => exact hOld x
  | inr d => exact hCell d

variable [TopologicalSpace A]

omit [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace D] in
/-- Pulling an old subset back to the disks gives exactly its attached
boundary points. No old point is identified with another old point. -/
theorem cell_preimage_old_image r (i : A → D)
    (hi : Function.Injective i) (S : Set X) :
    (cell r i) ⁻¹' ((old r i) '' S) = i '' (r ⁻¹' S) := by
  ext d
  constructor
  · rintro ⟨x, hx, he⟩
    by_cases hd : d ∈ Set.range i
    · refine ⟨Classical.choose hd, ?_, Classical.choose_spec hd⟩
      have hr : x = r (Classical.choose hd) := by
        apply Sum.inl_injective
        simp only [old, cell] at he
        rw [dite_eq_left] at he
        exact he
      change r (Classical.choose hd) ∈ S
      rwa [← hr]
    · have he' := he
      rw [cell_of_not_mem r i d hd] at he'
      exact (Sum.inl_ne_inr he').elim
  · rintro ⟨a, ha, rfl⟩
    exact ⟨r a, ha, (cell_boundary r i hi a).symm⟩

/-- The literal original space embeds as a closed subspace of the actual
attachment, provided the boundary inclusion is a closed embedding. -/
theorem old_isClosedEmbedding (r : A → X) (i : A → D)
    (hr : Continuous r) (hi : IsClosedEmbedding i) : IsClosedEmbedding (old r i) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (old_continuous r i) (old_injective r i)
  intro S hS
  apply isClosed_coinduced.mpr
  apply isClosed_sum_iff.mpr
  constructor
  · erw [Set.preimage_image_eq S (old_injective r i)]
    exact hS
  · erw [cell_preimage_old_image r i hi.injective]
    exact hi.isClosedMap _ (hS.preimage hr)

end

open Set Topology
variable (J E : Type u) [NormedAddCommGroup E]

/-! Characteristic maps for an arbitrary family of genuine disks attached
to a literal old space. -/

abbrev DiskFamily := Σ _ : J, ClosedUnitBall E

abbrev BoundaryFamily := Σ _ : J, UnitBoundary E

def boundaryFamilyInclusion : BoundaryFamily J E → DiskFamily J E :=
  fun a => ⟨a.1, unitBoundaryInclusion E a.2⟩

theorem boundaryFamilyInclusion_range d :
    d ∈ Set.range (boundaryFamilyInclusion J E) ↔ ‖d.2.val‖ = 1 := by
  constructor
  · rintro ⟨⟨j, a⟩, rfl⟩
    exact a.property
  · intro hd <;> exact ⟨⟨d.1, ⟨d.2.val, hd⟩⟩, by cases d; rfl⟩

theorem boundaryFamilyInclusion_isClosedEmbedding :
    IsClosedEmbedding (boundaryFamilyInclusion J E) := by
  constructor
  · change IsEmbedding (Sigma.map (β₂ := fun _ : J => ClosedUnitBall E) id
      fun _ : J => unitBoundaryInclusion E)
    apply (isEmbedding_sigmaMap Function.injective_id).mpr
    intro j
    exact IsEmbedding.inclusion fun _ h => h.le
  · apply isClosed_sigma_iff.mpr
    intro j
    have he : (Sigma.mk j) ⁻¹' Set.range (boundaryFamilyInclusion J E) =
        {x : ClosedUnitBall E | ‖x.val‖ = 1} := by
      ext x
      exact boundaryFamilyInclusion_range J E ⟨j, x⟩
    rw [he]
    exact isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

variable {J E} {X : Type u} [TopologicalSpace X] (r : BoundaryFamily J E → X) (x₀ : X)

abbrev DiskAttachment := Space r (boundaryFamilyInclusion J E)

/-- A total characteristic function; only its values on the closed ball
are used. Outside the disk it takes the chosen old value. -/
def diskCharacteristicFun j x :=
  if hx : ‖x‖ ≤ 1 then cell r (boundaryFamilyInclusion J E) ⟨j, ⟨x, hx⟩⟩
  else old r (boundaryFamilyInclusion J E) x₀

omit [TopologicalSpace X] in
theorem diskCharacteristicFun_closed j x hx :
    diskCharacteristicFun r x₀ j x =
      cell r (boundaryFamilyInclusion J E) ⟨j, ⟨x, hx⟩⟩ := by
  simp only [diskCharacteristicFun, dif_pos hx]

def interiorDiskPoint (j : J) (x : {x : E // ‖x‖ < 1}) :
    {d : DiskFamily J E // d ∉ Set.range (boundaryFamilyInclusion J E)} :=
  ⟨⟨j, ⟨x.val, x.property.le⟩⟩, fun h =>
    (ne_of_lt x.property) ((boundaryFamilyInclusion_range J E _).mp h)⟩

theorem interiorDiskPoint_isEmbedding (j : J) : IsEmbedding (interiorDiskPoint (E := E) j) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact IsEmbedding.sigmaMk.comp (IsEmbedding.inclusion fun x (h : ‖x‖ < 1) => le_of_lt h)

theorem interiorDiskPoint_isOpenEmbedding (j : J) :
    IsOpenEmbedding (interiorDiskPoint (E := E) j) := by
  apply IsOpenEmbedding.of_comp (interiorDiskPoint j)
    (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.sigmaMk.comp (IsOpenEmbedding.inclusion (fun x (h : ‖x‖ < 1) => le_of_lt h) (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const))

omit [TopologicalSpace X] in
theorem diskCharacteristicFun_interior j x :
    diskCharacteristicFun r x₀ j x.val =
      fresh r (boundaryFamilyInclusion J E) (interiorDiskPoint j x) := by
  rw [diskCharacteristicFun_closed]
  exact cell_of_not_mem r _ _ (interiorDiskPoint j x).property

theorem diskCharacteristicFun_restrict_isEmbedding j :
    IsEmbedding fun x : {x : E // ‖x‖ < 1} => diskCharacteristicFun r x₀ j x.val := by
  have he : (fun x : {x : E // ‖x‖ < 1} => diskCharacteristicFun r x₀ j x.val) =
      fresh r (boundaryFamilyInclusion J E) ∘ interiorDiskPoint j := by
    funext x
    exact diskCharacteristicFun_interior r x₀ j x
  rw [he]
  exact (fresh_isOpenEmbedding r (boundaryFamilyInclusion J E)
    (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range).isEmbedding.comp
      (interiorDiskPoint_isEmbedding j)

theorem diskCharacteristicFun_injOn j :
    Set.InjOn (diskCharacteristicFun r x₀ j) {x : E | ‖x‖ < 1} := fun x hx y hy hxy => congrArg Subtype.val
    ((diskCharacteristicFun_restrict_isEmbedding r x₀ j).injective
      (show diskCharacteristicFun r x₀ j (⟨x, hx⟩ : {x : E // ‖x‖ < 1}).val =
        diskCharacteristicFun r x₀ j (⟨y, hy⟩ : {x : E // ‖x‖ < 1}).val from hxy))

/-- The partial equivalence required by the classical CW definition. -/
def diskCharacteristic j :=
  (diskCharacteristicFun_injOn r x₀ j).toPartialEquiv
    (diskCharacteristicFun r x₀ j) {x : E | ‖x‖ < 1}

theorem diskCharacteristic_source j :
    (diskCharacteristic r x₀ j).source = Metric.ball 0 1 := by
  aesop

theorem diskCharacteristic_continuousOn j :
    ContinuousOn (diskCharacteristic r x₀ j) (Metric.closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous fun x : Metric.closedBall 0 1 => diskCharacteristic r x₀ j x.val
  have he : (fun x : Metric.closedBall 0 1 => diskCharacteristic r x₀ j x.val) =
      fun x : Metric.closedBall 0 1 =>
        cell r (boundaryFamilyInclusion J E)
          ⟨j, ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩⟩ := by
    funext x
    exact diskCharacteristicFun_closed r x₀ j x.val
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property)
  rw [he]
  exact (cell_continuous r (boundaryFamilyInclusion J E)).comp
    (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))

theorem diskCharacteristic_continuousOn_symm j :
    ContinuousOn (diskCharacteristic r x₀ j).symm (diskCharacteristic r x₀ j).target := by
  have ht : (diskCharacteristic r x₀ j).target =
      (fun x : {x : E // ‖x‖ < 1} => diskCharacteristicFun r x₀ j x.val) '' Set.univ := by
    aesop
  rw [ht]
  apply (diskCharacteristicFun_restrict_isEmbedding r x₀ j).isInducing.continuousOn_image_iff.mpr
  have he : (diskCharacteristic r x₀ j).symm ∘
      (fun x : {x : E // ‖x‖ < 1} => diskCharacteristicFun r x₀ j x.val) =
      Subtype.val := by
    funext x
    exact (diskCharacteristic r x₀ j).left_inv x.property
  rw [he]
  exact continuous_subtype_val.continuousOn

theorem diskCharacteristic_boundary j x hx :
    diskCharacteristic r x₀ j x =
      old r (boundaryFamilyInclusion J E) (r ⟨j, ⟨x, hx⟩⟩) := by
  rw [show diskCharacteristic r x₀ j x =
      cell r (boundaryFamilyInclusion J E) ⟨j, ⟨x, hx.le⟩⟩ from
        diskCharacteristicFun_closed r x₀ j x hx.le]
  exact cell_boundary r (boundaryFamilyInclusion J E)
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective ⟨j, ⟨x, hx⟩⟩

theorem diskCharacteristic_openCell j :
    diskCharacteristic r x₀ j '' Metric.ball 0 1 =
      Set.range (fresh r (boundaryFamilyInclusion J E) ∘ interiorDiskPoint j) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact ⟨⟨x, hx'⟩, (diskCharacteristicFun_interior r x₀ j ⟨x, hx'⟩).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x.val, ?_, diskCharacteristicFun_interior r x₀ j x⟩
    simpa only [Metric.mem_ball, dist_zero_right] using x.property

theorem diskCharacteristic_closedCell j :
    diskCharacteristic r x₀ j '' Metric.closedBall 0 1 =
      Set.range fun x : ClosedUnitBall E => cell r (boundaryFamilyInclusion J E) ⟨j, x⟩ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    exact ⟨⟨x, hx'⟩, (diskCharacteristicFun_closed r x₀ j x hx').symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x.val, ?_, diskCharacteristicFun_closed r x₀ j x.val x.property⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.property

theorem diskCharacteristic_disjoint_old j :
    Disjoint (diskCharacteristic r x₀ j '' Metric.ball 0 1)
      (Set.range (old r (boundaryFamilyInclusion J E))) := by
  rw [diskCharacteristic_openCell]
  apply (old_fresh_disjoint r (boundaryFamilyInclusion J E)).symm.mono_left
  grind

theorem diskCharacteristic_disjoint {j k : J} (hjk : j ≠ k) :
    Disjoint (diskCharacteristic r x₀ j '' Metric.ball 0 1)
      (diskCharacteristic r x₀ k '' Metric.ball 0 1) := by
  rw [diskCharacteristic_openCell, diskCharacteristic_openCell]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hd := Sum.inr_injective hy
  exact hjk (congrArg (fun d => d.val.1) hd).symm

/-- The weak topology is exactly the topology of the old part and the
individual attached closed disks, including infinitely many disks. -/
theorem diskAttachment_isClosed S
    (hOld : IsClosed ((old r (boundaryFamilyInclusion J E)) ⁻¹' S))
    (hDisk : ∀ j, IsClosed ((fun x : ClosedUnitBall E =>
      cell r (boundaryFamilyInclusion J E) ⟨j, x⟩) ⁻¹' S)) : IsClosed S := by
  apply isClosed_coinduced.mpr
  apply isClosed_sum_iff.mpr
  refine ⟨hOld, ?_⟩
  exact isClosed_sigma_iff.mpr hDisk

end FiniteChains.RelativeAttachment

namespace FiniteChains.ClassicalSkeletonAttachment

open Set Topology Metric
open RelativeAttachment
variable {X : Type} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-! The original cells identify consecutive classical CW skeleta with an
actual disk attachment. Cell families may be infinite, and the statement
also includes dimension zero. The topology is proved from the CW weak
topology and compactness of each individual characteristic disk. -/

abbrev SkeletonCarrier (n : ℕ) :=
  {x : X // x ∈ CWComplex.skeletonLT C n}

/-- The literal inclusion of consecutive original skeleta. -/
def skeletonInclusion n : C(SkeletonCarrier C n, SkeletonCarrier C (n + 1)) where
  toFun x := ⟨x.val, CWComplex.skeletonLT_mono
    (by exact_mod_cast Nat.le_succ n) x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The original characteristic map restricted to its genuine closed disk. -/
def characteristicDisk n (j : RelCWComplex.cell C n) :
    C(ClosedUnitBall (Fin n → ℝ), X) where
  toFun x := RelCWComplex.map n j x.val
  continuous_toFun := (RelCWComplex.continuousOn n j).comp_continuous
    continuous_subtype_val fun x => by
      simpa using x.property

def characteristicDiskFamily n :
    C(DiskFamily (RelCWComplex.cell C n) (Fin n → ℝ), X) where
  toFun d := characteristicDisk C n d.1 d.2
  continuous_toFun := continuous_sigma fun j => (characteristicDisk C n j).continuous

/-- The attaching map is exactly the restriction of the original CW maps. -/
def skeletonAttachingMap n :
    C(BoundaryFamily (RelCWComplex.cell C n) (Fin n → ℝ), SkeletonCarrier C n) where
  toFun a := ⟨RelCWComplex.map n a.1 a.2.val,
    CWComplex.cellFrontier_subset_skeletonLT n a.1
      ⟨a.2.val, by aesop, rfl⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (characteristicDiskFamily C n).continuous.comp
      (boundaryFamilyInclusion_isClosedEmbedding (RelCWComplex.cell C n) (Fin n → ℝ)).continuous

/-- Evaluation of the literal attachment into the original ambient CW space. -/
def skeletonAttachmentOrigin n :=
  desc (skeletonAttachingMap C n)
    (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ))
    ⟨Subtype.val, continuous_subtype_val⟩ (characteristicDiskFamily C n) fun _ => rfl

@[simp] theorem skeletonAttachmentOrigin_cell n
    j x :
    skeletonAttachmentOrigin C n
      (cell (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩) =
      RelCWComplex.map n j x.val := desc_cell ..

section

omit [T2Space X]

theorem disk_interior_norm n
    d
    (hd : d ∉ range (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ))) :
    ‖d.2.val‖ < 1 :=
  lt_of_le_of_ne d.2.property fun h => hd
    ((boundaryFamilyInclusion_range (RelCWComplex.cell C n) (Fin n → ℝ) d).mpr h)

theorem characteristic_mem_open n (j : RelCWComplex.cell C n)
    x (hx : ‖x‖ < 1) :
    RelCWComplex.map n j x ∈ CWComplex.openCell n j :=
  ⟨x, by simpa, rfl⟩

end

/-- No new interior point is identified with an old point, or with a
different original open cell. -/
theorem skeletonAttachmentOrigin_injective n :
    Function.Injective (skeletonAttachmentOrigin C n) := by
  rintro (x | ⟨⟨j, x⟩, hx⟩) (y | ⟨⟨k, y⟩, hy⟩) h
  · apply congrArg Sum.inl
    exact Subtype.ext h
  · change x.val = RelCWComplex.map n k y.val at h
    have hyopen := characteristic_mem_open C n k y.val
      (disk_interior_norm C n ⟨k, y⟩ hy)
    have hopen : x.val ∈ CWComplex.openCell n k := by rw [h]; exact hyopen
    exact False.elim (Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell
        (show (n : ℕ∞) ≤ n from le_rfl)) x.property hopen)
  · change RelCWComplex.map n j x.val = y.val at h
    have hxopen := characteristic_mem_open C n j x.val
      (disk_interior_norm C n ⟨j, x⟩ hx)
    have hopen : y.val ∈ CWComplex.openCell n j := by rw [← h]; exact hxopen
    exact False.elim (Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell
        (show (n : ℕ∞) ≤ n from le_rfl)) y.property hopen)
  · change RelCWComplex.map n j x.val = RelCWComplex.map n k y.val at h
    have hxlt := disk_interior_norm C n ⟨j, x⟩ hx
    have hylt := disk_interior_norm C n ⟨k, y⟩ hy
    have hxopen := characteristic_mem_open C n j x.val hxlt
    have hyopen : RelCWComplex.map n j x.val ∈ CWComplex.openCell n k := by
      rw [h]
      exact characteristic_mem_open C n k y.val hylt
    have hlabels :=
      RelCWComplex.eq_of_not_disjoint_openCell fun hd => Set.disjoint_left.mp hd hxopen hyopen
    have hjk := eq_of_heq (Sigma.mk.inj_iff.mp hlabels).2
    subst k
    have hxy := (RelCWComplex.map n j).injOn
      (by rw [RelCWComplex.source_eq]; simpa only [Metric.mem_ball, dist_zero_right] using hxlt)
      (by rw [RelCWComplex.source_eq]; simpa only [Metric.mem_ball, dist_zero_right] using hylt) h
    apply congrArg Sum.inr
    apply Subtype.ext
    change (⟨j, x⟩ : DiskFamily (RelCWComplex.cell C n) (Fin n → ℝ)) = ⟨j, y⟩
    exact congrArg (Sigma.mk j) (Subtype.ext hxy)

theorem skeletonAttachmentOrigin_mem (n : ℕ)
    z :
    skeletonAttachmentOrigin C n z ∈ CWComplex.skeletonLT C (n + 1) := by
  obtain ⟨w, rfl⟩ := quotientMap_surjective (skeletonAttachingMap C n)
    (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) z
  cases w with
  | inl x =>
    exact CWComplex.skeletonLT_mono
      (show (n : ℕ∞) ≤ n + 1 from le_self_add) x.property
  | inr d =>
    rw [show quotientMap (skeletonAttachingMap C n)
      (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) (Sum.inr d) =
      cell (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) d from rfl]
    rcases d with ⟨j, x⟩
    rw [skeletonAttachmentOrigin_cell]
    exact CWComplex.closedCell_subset_skeletonLT n j
      ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property, rfl⟩

/-- The evaluation with codomain the next skeleton. -/
def skeletonAttachmentMap n :
    C(DiskAttachment (skeletonAttachingMap C n), SkeletonCarrier C (n + 1)) := by
  have hm : ∀ z, skeletonAttachmentOrigin C n z ∈
      CWComplex.skeletonLT C (n + 1 : ℕ) := fun z => skeletonAttachmentOrigin_mem C n z
  exact ⟨fun z => ⟨skeletonAttachmentOrigin C n z, hm z⟩,
    (skeletonAttachmentOrigin C n).continuous.subtype_mk hm⟩

theorem skeletonAttachmentMap_surjective n :
    Function.Surjective (skeletonAttachmentMap C n) := by
  intro x
  have hx : x.val ∈ (CWComplex.skeletonLT C n : Set X) ∪
      ⋃ j : RelCWComplex.cell C n, CWComplex.closedCell n j := by
    rw [CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
    exact show x.val ∈ (CWComplex.skeletonLT C (n + 1) : Set X) from x.property
  rcases hx with hx | hx
  · refine ⟨old (skeletonAttachingMap C n)
      (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨x.val, hx⟩, ?_⟩
    exact Subtype.ext rfl
  · obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, hyx⟩ := hx
    let d : ClosedUnitBall (Fin n → ℝ) :=
      ⟨y, by simpa only [Metric.mem_closedBall, dist_zero_right] using hy⟩
    refine ⟨cell (skeletonAttachingMap C n)
      (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, d⟩, ?_⟩
    apply Subtype.ext
    exact (skeletonAttachmentOrigin_cell C n j d).trans hyx

theorem origin_image_inter_lower_cell n m (hmn : m < n)
    (j : RelCWComplex.cell C m) A :
    skeletonAttachmentOrigin C n '' A ∩ CWComplex.closedCell m j =
      (Subtype.val '' ((old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ))) ⁻¹' A)) ∩
        CWComplex.closedCell m j := by
  have hcell : CWComplex.closedCell m j ⊆ CWComplex.skeletonLT C (n : ℕ∞) :=
    (CWComplex.closedCell_subset_skeletonLT m j).trans
      (CWComplex.skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hmn))
  ext x
  constructor
  · rintro ⟨⟨z, hz, hzx⟩, hx⟩
    let b : SkeletonCarrier C n := ⟨x, hcell hx⟩
    have hzb : z = old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) b :=
      skeletonAttachmentOrigin_injective C n hzx
    refine ⟨⟨b, ?_, rfl⟩, hx⟩
    change old _ _ b ∈ A
    rw [← hzb]
    exact hz
  · rintro ⟨⟨b, hb, rfl⟩, hx⟩
    exact ⟨⟨old _ _ b, hb, rfl⟩, hx⟩

theorem origin_image_inter_top_cell n j
    A :
    skeletonAttachmentOrigin C n '' A ∩ CWComplex.closedCell n j =
      characteristicDisk C n j '' ((fun x : ClosedUnitBall (Fin n → ℝ) =>
        cell (skeletonAttachingMap C n)
          (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩) ⁻¹' A) := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, hzx⟩, ⟨y, hy, hyx⟩⟩
    let d : ClosedUnitBall (Fin n → ℝ) :=
      ⟨y, by simpa only [Metric.mem_closedBall, dist_zero_right] using hy⟩
    have hdz :=
      skeletonAttachmentOrigin_injective C n
        ((skeletonAttachmentOrigin_cell C n j d).trans (hyx.trans hzx.symm))
    refine ⟨d, ?_, hyx⟩
    change cell _ _ ⟨j, d⟩ ∈ A
    rw [hdz]
    exact hz
  · rintro ⟨d, hd, hdx⟩
    exact ⟨⟨cell _ _ ⟨j, d⟩, hd, (skeletonAttachmentOrigin_cell C n j d).trans hdx⟩,
      ⟨d.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using d.property, hdx⟩⟩

/-- Weak topology is checked cell by cell; no compactness of the family
or finiteness of either skeleton is used. -/
theorem skeletonAttachmentOrigin_isClosedMap n :
    IsClosedMap (skeletonAttachmentOrigin C n) := by
  intro A hA
  have hupper : skeletonAttachmentOrigin C n '' A ⊆ CWComplex.skeletonLT C (n + 1) := by
    rintro _ ⟨z, _, rfl⟩
    exact skeletonAttachmentOrigin_mem C n z
  apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
    (hupper.trans (CWComplex.skeletonLT C (n + 1)).subset_complex)
  intro m _hm j
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · right
    rw [origin_image_inter_lower_cell C n m hmn j A]
    apply IsClosed.inter _ CWComplex.isClosed_closedCell
    exact (CWComplex.skeletonLT C n).closed.isClosedMap_subtype_val _
      (hA.preimage (old_continuous ..))
  · right
    subst m
    rw [origin_image_inter_top_cell]
    letI : CompactSpace (ClosedUnitBall (Fin n → ℝ)) :=
      isCompact_iff_compactSpace.mp (by
        convert isCompact_closedBall (0 : Fin n → ℝ) 1 using 1
        ext x
        simp only [Metric.mem_closedBall, dist_zero_right]
        rfl)
    have hc : IsClosed ((fun x : ClosedUnitBall (Fin n → ℝ) =>
        cell (skeletonAttachingMap C n)
          (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩) ⁻¹' A) :=
      hA.preimage ((cell_continuous ..).comp continuous_sigmaMk)
    exact (hc.isCompact.image (characteristicDisk C n j).continuous).isClosed
  · left
    exact (CWComplex.disjoint_skeletonLT_openCell
      (show (n : ℕ∞) + 1 ≤ m by exact_mod_cast Nat.succ_le_of_lt hnm)).mono_left hupper

theorem skeletonAttachmentMap_isClosedMap n :
    IsClosedMap (skeletonAttachmentMap C n) := by
  intro A hA
  have he : skeletonAttachmentMap C n '' A =
      Subtype.val ⁻¹' (skeletonAttachmentOrigin C n '' A) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, hz, Subtype.ext hzx⟩
  rw [he]
  exact (skeletonAttachmentOrigin_isClosedMap C n A hA).preimage continuous_subtype_val

/-- The actual attachment is homeomorphic to the next original skeleton. -/
def skeletonAttachmentHomeomorph n :=
  (Equiv.ofBijective (skeletonAttachmentMap C n)
    ⟨fun _ _ h => skeletonAttachmentOrigin_injective C n (congrArg Subtype.val h),
      skeletonAttachmentMap_surjective C n⟩).toHomeomorphOfContinuousClosed
    (skeletonAttachmentMap C n).continuous (skeletonAttachmentMap_isClosedMap C n)

/-- The same identification in the skeleton-to-attachment direction. -/
def skeletonAsDiskAttachment n :=
  (skeletonAttachmentHomeomorph C n).symm

@[simp] theorem skeletonAttachmentHomeomorph_old_eq n x :
    skeletonAttachmentHomeomorph C n
      (old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) x) =
      skeletonInclusion C n x := rfl

@[simp] theorem skeletonAsDiskAttachment_inclusion n x :
    skeletonAsDiskAttachment C n (skeletonInclusion C n x) =
      old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) x := by
  rw [← skeletonAttachmentHomeomorph_old_eq]
  exact (skeletonAttachmentHomeomorph C n).symm_apply_apply _

@[simp] theorem skeletonAttachmentHomeomorph_cell n
    j x :
    (skeletonAttachmentHomeomorph C n
      (cell (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩)).val =
      RelCWComplex.map n j x.val := skeletonAttachmentOrigin_cell C n j x

end FiniteChains.ClassicalSkeletonAttachment

namespace FiniteChains.RelativeAttachment

open Set Topology
variable {J E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-! Explicit Hausdorff separation for arbitrary families of attached normed
disks. -/

def annulusBoundary c (hc : 0 ≤ c)
    (x : {x : ClosedUnitBall E // c < ‖x.val‖}) : UnitBoundary E :=
  ⟨‖x.val.val‖⁻¹ • x.val.val, by
    grind [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]⟩

theorem annulusBoundary_continuous c hc :
    Continuous (annulusBoundary (E := E) c hc) := by
  apply Continuous.subtype_mk
  apply Continuous.smul
  · exact (continuous_norm.comp
      (continuous_subtype_val.comp continuous_subtype_val)).inv₀
        fun x => ne_of_gt (lt_of_le_of_lt hc x.property)
  · exact continuous_subtype_val.comp continuous_subtype_val

/-- An open set of the old space together with its radial collar of width
`1-c` in every attached disk. -/
def oldCollar (r : BoundaryFamily J E → X) (c : ℝ) (hc : 0 ≤ c) (U : Set X) :
    Set (DiskAttachment r) :=
  fun z => match z with
    | Sum.inl x => x ∈ U
    | Sum.inr d => ∃ h : c < ‖d.val.2.val‖,
        r ⟨d.val.1, annulusBoundary c hc ⟨d.val.2, h⟩⟩ ∈ U

section

omit [TopologicalSpace X]

@[simp] theorem old_mem_oldCollar r
    c hc U (x : X) :
    old r (boundaryFamilyInclusion J E) x ∈ oldCollar r c hc U ↔ x ∈ U := Iff.rfl

theorem cell_mem_oldCollar r
    c hc (hcone : c < 1) (U : Set X)
    j x :
    cell r (boundaryFamilyInclusion J E) ⟨j, x⟩ ∈ oldCollar r c hc U ↔
      ∃ h : c < ‖x.val‖, r ⟨j, annulusBoundary c hc ⟨x, h⟩⟩ ∈ U := by
  by_cases hx : ‖x.val‖ = 1
  · let a : UnitBoundary E := ⟨x.val, hx⟩
    have hx' : c < ‖x.val‖ := by simpa only [hx] using hcone
    have hb : cell r (boundaryFamilyInclusion J E) ⟨j, x⟩ =
        old r (boundaryFamilyInclusion J E) (r ⟨j, a⟩) :=
      cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective ⟨j, a⟩
    rw [hb, old_mem_oldCollar]
    have he h : annulusBoundary c hc ⟨x, h⟩ = a := by
      apply Subtype.ext
      simp only [annulusBoundary, hx, inv_one, one_smul, a]
    constructor
    · intro ha
      exact ⟨hx', by simpa only [he] using ha⟩
    · rintro ⟨h, ha⟩
      simpa only [he] using ha
  · have hx' : (⟨j, x⟩ : DiskFamily J E) ∉ Set.range (boundaryFamilyInclusion J E) :=
      fun h => hx ((boundaryFamilyInclusion_range J E _).mp h)
    rw [cell_of_not_mem r _ _ hx']
    rfl

end

theorem oldCollar_isOpen (r : BoundaryFamily J E → X) (hr : Continuous r)
    c hc (hcone : c < 1) U (hU : IsOpen U) :
    IsOpen (oldCollar r c hc U) := by
  apply isOpen_coinduced.mpr
  apply isOpen_sum_iff.mpr
  refine ⟨hU, ?_⟩
  apply isOpen_sigma_iff.mpr
  intro j
  let A : Set (ClosedUnitBall E) := {x | c < ‖x.val‖}
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  have he : (fun x : ClosedUnitBall E => cell r (boundaryFamilyInclusion J E) ⟨j, x⟩) ⁻¹'
      oldCollar r c hc U =
      Subtype.val '' ((fun x : A => r ⟨j, annulusBoundary c hc x⟩) ⁻¹' U) := by
    ext x
    rw [Set.mem_preimage, cell_mem_oldCollar r c hc hcone U j x]
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨⟨x, h⟩, hh, rfl⟩
    · rintro ⟨x', hx', rfl⟩
      exact ⟨x'.property, hx'⟩
  erw [he]
  apply hA.isOpenEmbedding_subtypeVal.isOpenMap
  exact hU.preimage (hr.comp (continuous_sigmaMk.comp (annulusBoundary_continuous c hc)))

omit [TopologicalSpace X] in
theorem oldCollar_disjoint (r : BoundaryFamily J E → X) c hc
    {U V : Set X} (hUV : Disjoint U V) :
    Disjoint (oldCollar r c hc U) (oldCollar r c hc V) := by
  apply Set.disjoint_left.mpr
  rintro (x | d) hx hy
  · exact Set.disjoint_left.mp hUV hx hy
  · obtain ⟨h, hh⟩ := hx
    obtain ⟨h', hh'⟩ := hy
    exact Set.disjoint_left.mp hUV hh hh'

theorem separate_old_fresh r (hr : Continuous r)
    (x : X) d :
    ∃ U V : Set (DiskAttachment r), IsOpen U ∧ IsOpen V ∧
      old r (boundaryFamilyInclusion J E) x ∈ U ∧
      fresh r (boundaryFamilyInclusion J E) d ∈ V ∧ Disjoint U V := by
  have hdlt :=
    lt_of_le_of_ne d.val.2.property
      fun h => d.property ((boundaryFamilyInclusion_range J E _).mpr h)
  let c := (‖d.val.2.val‖ + 1) / 2
  have hc : 0 ≤ c := by positivity
  have hcone : c < 1 := by dsimp [c]; linarith
  have hdc : ‖d.val.2.val‖ < c := by dsimp [c]; linarith
  let V : Set {d : DiskFamily J E // d ∉ Set.range (boundaryFamilyInclusion J E)} :=
    {d | ‖d.val.2.val‖ < c}
  have hV : IsOpen V := by
    have hn : Continuous fun d : DiskFamily J E => ‖d.2.val‖ := by
      apply continuous_sigma
      intro j
      exact continuous_norm.comp continuous_subtype_val
    exact isOpen_lt (hn.comp continuous_subtype_val) continuous_const
  refine ⟨oldCollar r c hc Set.univ,
    fresh r (boundaryFamilyInclusion J E) '' V,
    oldCollar_isOpen r hr c hc hcone Set.univ isOpen_univ,
    (fresh_isOpenEmbedding r _
      (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range).isOpenMap _ hV,
    trivial, ⟨d, hdc, rfl⟩, ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ hU ⟨d', hd', rfl⟩
  obtain ⟨h, _⟩ := hU
  exact (not_lt_of_ge h.le) hd'

/-- Adjoining any family of genuine normed disks to a Hausdorff space along
continuous boundary maps preserves Hausdorffness. -/
theorem diskAttachment_t2Space [T2Space X]
    (r : BoundaryFamily J E → X) (hr : Continuous r) : T2Space (DiskAttachment r) where
  t2 := by
    rintro (x | d) (y | e) hne
    · have hxy := fun h => hne (congrArg Sum.inl h)
      obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hxy
      exact ⟨oldCollar r 0 le_rfl U, oldCollar r 0 le_rfl V,
        oldCollar_isOpen r hr 0 le_rfl zero_lt_one U hU,
        oldCollar_isOpen r hr 0 le_rfl zero_lt_one V hV,
        hx, hy, oldCollar_disjoint r 0 le_rfl hUV⟩
    · exact separate_old_fresh r hr x e
    · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := separate_old_fresh r hr y d
      exact ⟨V, U, hV, hU, hy, hx, hUV.symm⟩
    · have hde := fun h => hne (congrArg Sum.inr h)
      obtain ⟨U, V, hU, hV, hd, he, hUV⟩ := t2_separation hde
      have hf := fresh_isOpenEmbedding r (boundaryFamilyInclusion J E)
        (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range
      refine ⟨fresh r _ '' U, fresh r _ '' V, hf.isOpenMap _ hU, hf.isOpenMap _ hV,
        ⟨d, hd, rfl⟩, ⟨e, he, rfl⟩, ?_⟩
      apply Set.disjoint_left.mpr
      rintro _ ⟨d', hd', rfl⟩ ⟨e', he', heq⟩
      have heq' := hf.injective heq
      subst e'
      exact Set.disjoint_left.mp hUV hd' he'

end FiniteChains.RelativeAttachment

namespace Homeomorph

/-! The bundled continuous map underlying a homeomorphism. -/

abbrev toContinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

end Homeomorph

namespace FiniteChains.RelativeAttachment

section
variable {J K E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [TopologicalSpace Y] (r : C(BoundaryFamily J E, X)) (s : C(BoundaryFamily K E, Y)) (f : C(X, Y))
  (i : J → K) (h : ∀ j a, f (r ⟨j, a⟩) = s ⟨i j, a⟩)

/-! Actual maps of disk attachments induced by a base map and a map of
disk labels. -/

def diskFamilyMap :=
  desc r (boundaryFamilyInclusion J E)
    ((⟨old s (boundaryFamilyInclusion K E), old_continuous ..⟩ : C(Y, DiskAttachment s)).comp f)
    ⟨fun d => cell s (boundaryFamilyInclusion K E) ⟨i d.1, d.2⟩,
      (cell_continuous ..).comp (continuous_sigma fun j =>
        continuous_sigmaMk (σ := fun _ : K => ClosedUnitBall E) (i := i j))⟩
    fun a => by
      change old s (boundaryFamilyInclusion K E) (f (r a)) =
        cell s (boundaryFamilyInclusion K E) ⟨i a.1, unitBoundaryInclusion E a.2⟩
      rw [h]
      exact (cell_boundary s _ (boundaryFamilyInclusion_isClosedEmbedding K E).injective
        ⟨i a.1, a.2⟩).symm

omit [NormedSpace ℝ E]

@[simp] theorem diskFamilyMap_old x :
    diskFamilyMap r s f i h (old r (boundaryFamilyInclusion J E) x) =
      old s (boundaryFamilyInclusion K E) (f x) := rfl

@[simp] theorem diskFamilyMap_cell j x :
    diskFamilyMap r s f i h (cell r (boundaryFamilyInclusion J E) ⟨j, x⟩) =
      cell s (boundaryFamilyInclusion K E) ⟨i j, x⟩ := by
  unfold diskFamilyMap
  rw [desc_cell]
  rfl

end

section

open scoped unitInterval
open Set Topology
variable {X : Type} [TopologicalSpace X]

/-! Elementary simple-arc gluing and an explicit homeomorphism from the
actual normed-circle boundary onto a once-traversed Hausdorff simple loop. -/

theorem path_trans_injective {a b c : X} (p : Path a b) (q : Path b c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ s t : I, p s = q t → p s = b) : Function.Injective (p.trans q) := by
  intro s t h
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_pos ht] at h
    have hv := congrArg (fun z : I => (z : ℝ)) (hp h)
    apply Subtype.ext
    dsimp at hv
    linarith
  · rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_neg ht] at h
    have hb := hmeet _ _ h
    have hv := congrArg (fun z : I => z) (hp (hb.trans p.target.symm))
    have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.symm.trans hb).trans q.source.symm))
    apply Subtype.ext
    dsimp at hv hw
    linarith
  · rw [Path.trans_apply, Path.trans_apply, dif_neg hs, dif_pos ht] at h
    have hb := hmeet _ _ h.symm
    have hv := congrArg (fun z : I => z) (hp (hb.trans p.target.symm))
    have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.trans hb).trans q.source.symm))
    apply Subtype.ext
    dsimp at hv hw
    linarith
  · rw [Path.trans_apply, Path.trans_apply, dif_neg hs, dif_neg ht] at h
    have hv := congrArg (fun z : I => (z : ℝ)) (hq h)
    apply Subtype.ext
    dsimp at hv
    linarith

/-- Two arcs meeting only at their endpoints form a loop with exactly the
expected endpoint identification. -/
theorem path_trans_loop_fiber {a b : X} (p : Path a b) (q : Path b a)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ s t : I, p s = q t → p s = a ∨ p s = b)
    {s t : I} (h : (p.trans q) s = (p.trans q) t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_pos ht] at h
    have hv := congrArg (fun z : I => (z : ℝ)) (hp h)
    exact Or.inl (Subtype.ext (by dsimp at hv; linarith))
  · rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_neg ht] at h
    rcases hmeet _ _ h with ha | hb
    · have hv := congrArg (fun z : I => (z : ℝ)) (hp (ha.trans p.source.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.symm.trans ha).trans q.target.symm))
      exact Or.inr (Or.inl ⟨Subtype.ext (by change (s : ℝ) = 0; dsimp at hv; linarith),
        Subtype.ext (by change (t : ℝ) = 1; dsimp at hw; linarith)⟩)
    · have hv := congrArg (fun z : I => (z : ℝ)) (hp (hb.trans p.target.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.symm.trans hb).trans q.source.symm))
      exact Or.inl (Subtype.ext (by dsimp at hv hw; linarith))
  · rw [Path.trans_apply, Path.trans_apply, dif_neg hs, dif_pos ht] at h
    rcases hmeet _ _ h.symm with ha | hb
    · have hv := congrArg (fun z : I => (z : ℝ)) (hp (ha.trans p.source.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.trans ha).trans q.target.symm))
      exact Or.inr (Or.inr ⟨Subtype.ext (by change (s : ℝ) = 1; dsimp at hw; linarith),
        Subtype.ext (by change (t : ℝ) = 0; dsimp at hv; linarith)⟩)
    · have hv := congrArg (fun z : I => (z : ℝ)) (hp (hb.trans p.target.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.trans hb).trans q.source.symm))
      exact Or.inl (Subtype.ext (by dsimp at hv hw; linarith))
  · rw [Path.trans_apply, Path.trans_apply, dif_neg hs, dif_neg ht] at h
    have hv := congrArg (fun z : I => (z : ℝ)) (hq h)
    exact Or.inl (Subtype.ext (by dsimp at hv; linarith))

theorem squareLoopDesc_bijective {a : X} (p : Path a a)
    (hsur : Function.Surjective p)
    (hfiber : ∀ s t : I, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    Function.Bijective (squareLoopDesc p) := by
  constructor
  · intro x y h
    obtain ⟨s, rfl⟩ := squareBoundaryTraversal_surjective x
    obtain ⟨t, rfl⟩ := squareBoundaryTraversal_surjective y
    rw [squareLoopDesc_traversal, squareLoopDesc_traversal] at h
    rcases hfiber s t h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact squareBoundaryTraversal.source.trans squareBoundaryTraversal.target.symm
    · exact squareBoundaryTraversal.target.trans squareBoundaryTraversal.source.symm
  · intro x
    obtain ⟨t, rfl⟩ := hsur x
    exact ⟨squareBoundaryTraversal t, squareLoopDesc_traversal p t⟩

def simpleLoopSquareHomeomorph [T2Space X] {a : X} (p : Path a a)
    (hsur : Function.Surjective p)
    (hfiber : ∀ s t : I, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    SquareBoundary ≃ₜ X := by
  letI : CompactSpace SquareBoundary := ⟨by
    simpa only [Set.range_eq_univ.mpr squareBoundaryTraversal_surjective] using
      (isCompact_range squareBoundaryTraversal.continuous)⟩
  exact Continuous.homeoOfEquivCompactToT2 (f :=
    Equiv.ofBijective (squareLoopDesc p) (squareLoopDesc_bijective p hsur hfiber))
    (squareLoopDesc p).continuous

def simpleLoopBoundaryHomeomorph [T2Space X] {a : X} (p : Path a a)
    hsur
    hfiber :=
  unitBoundarySquareHomeomorph.trans (simpleLoopSquareHomeomorph p hsur hfiber)

@[simp] theorem simpleLoopSquareHomeomorph_traversal [T2Space X] {a : X} (p : Path a a)
    hsur
    hfiber t :
    simpleLoopSquareHomeomorph p hsur hfiber (squareBoundaryTraversal t) = p t :=
  squareLoopDesc_traversal p t

end

section

open scoped Topology

section
variable {A A' P P' D D' : Type u} [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace D]
  [TopologicalSpace D'] (r : A → P) (i : A → D) (r' : A' → P') (i' : A' → D') (eA : A ≃ A')
  (eP : P ≃ₜ P') (eD : D ≃ₜ D') (hr : ∀ a, eP (r a) = r' (eA a)) (hi : ∀ a, eD (i a) = i' (eA a))
  (hi' : Function.Injective i')

/-! An isomorphism of actual attaching diagrams gives an actual
homeomorphism of their attachment spaces. Both old and cell maps are
specified exactly, which is needed for the later relative construction. -/

def attachmentDiagramMap :=
  desc r i
    ((⟨old r' i', old_continuous r' i'⟩ : C(P', Space r' i')).comp eP.toContinuousMap)
    ((⟨cell r' i', cell_continuous r' i'⟩ : C(D', Space r' i')).comp eD.toContinuousMap)
    fun a => by
      simp_all [cell_boundary]

@[simp] theorem attachmentDiagramMap_old p :
    attachmentDiagramMap r i r' i' eA eP eD hr hi hi' (old r i p) =
      old r' i' (eP p) := rfl

@[simp] theorem attachmentDiagramMap_cell d :
    attachmentDiagramMap r i r' i' eA eP eD hr hi hi' (cell r i d) =
      cell r' i' (eD d) := desc_cell ..

include hr in
theorem attachmentDiagram_inverse_old a' :
    eP.symm (r' a') = r (eA.symm a') := by
  apply eP.injective
  simp_all

include hi in
theorem attachmentDiagram_inverse_boundary a' :
    eD.symm (i' a') = i (eA.symm a') := by
  apply eD.injective
  simp_all

def attachmentDiagramHomeomorph (hi₀ : Function.Injective i) : Space r i ≃ₜ Space r' i' where
  toFun := attachmentDiagramMap r i r' i' eA eP eD hr hi hi'
  invFun := attachmentDiagramMap r' i' r i eA.symm eP.symm eD.symm
    (attachmentDiagram_inverse_old r r' eA eP hr)
    (attachmentDiagram_inverse_boundary i i' eA eD hi) hi₀
  left_inv z := by
    obtain ⟨z, rfl⟩ := quotientMap_surjective r i z
    cases z with
    | inl p =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (old r i p)) = old r i p
        simp
    | inr d =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (cell r i d)) = cell r i d
        simp
  right_inv z := by
    obtain ⟨z, rfl⟩ := quotientMap_surjective r' i' z
    cases z with
    | inl p =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (old r' i' p)) = old r' i' p
        simp
    | inr d =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (cell r' i' d)) = cell r' i' d
        simp
  continuous_toFun := (attachmentDiagramMap r i r' i' eA eP eD hr hi hi').continuous
  continuous_invFun := (attachmentDiagramMap r' i' r i eA.symm eP.symm eD.symm
    (attachmentDiagram_inverse_old r r' eA eP hr)
    (attachmentDiagram_inverse_boundary i i' eA eD hi) hi₀).continuous

@[simp] theorem attachmentDiagramHomeomorph_old hi₀ p :
    attachmentDiagramHomeomorph r i r' i' eA eP eD hr hi hi' hi₀ (old r i p) =
      old r' i' (eP p) := rfl

@[simp] theorem attachmentDiagramHomeomorph_cell hi₀ d :
    attachmentDiagramHomeomorph r i r' i' eA eP eD hr hi hi' hi₀ (cell r i d) =
      cell r' i' (eD d) := attachmentDiagramMap_cell r i r' i' eA eP eD hr hi hi' d

/-- Change each member of a topological sum by a specified homeomorphism. -/
def sigmaFiberHomeomorph {J : Type u} {X Y : J → Type u}
    [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]
    (e : ∀ j, X j ≃ₜ Y j) : (Σ j, X j) ≃ₜ (Σ j, Y j) where
  toFun z := ⟨z.1, e z.1 z.2⟩
  invFun z := ⟨z.1, (e z.1).symm z.2⟩
  left_inv := by rintro ⟨j, x⟩ <;> simp_all
  right_inv := by rintro ⟨j, x⟩ <;> simp_all
  continuous_toFun := continuous_sigma fun j => continuous_sigmaMk.comp (e j).continuous
  continuous_invFun := continuous_sigma fun j => continuous_sigmaMk.comp (e j).symm.continuous

end

variable {J K X E : Type u} [TopologicalSpace X] [NormedAddCommGroup E]

/-! Relabel a family of actual disks without changing its parameters.
The base points and individual characteristic-disk points are retained
by explicit formulas. -/

def sigmaLabelHomeomorph {Y : Type u} [TopologicalSpace Y] (e : J ≃ K) :
    (Σ _ : J, Y) ≃ₜ (Σ _ : K, Y) where
  toFun z := ⟨e z.1, z.2⟩
  invFun z := ⟨e.symm z.1, z.2⟩
  left_inv := by grind
  right_inv := by grind
  continuous_toFun := continuous_sigma fun j =>
    continuous_sigmaMk (σ := fun _ : K => Y) (i := e j)
  continuous_invFun := continuous_sigma fun k =>
    continuous_sigmaMk (σ := fun _ : J => Y) (i := e.symm k)

def reindexedDiskAttaching (r : C(BoundaryFamily J E, X)) (e : J ≃ K) := r.comp (sigmaLabelHomeomorph e).symm.toContinuousMap

def diskAttachmentReindexHomeomorph (r : C(BoundaryFamily J E, X)) e :=
  attachmentDiagramHomeomorph r (boundaryFamilyInclusion J E)
    (reindexedDiskAttaching r e) (boundaryFamilyInclusion K E)
    (sigmaLabelHomeomorph e).toEquiv
    (Homeomorph.refl X) (sigmaLabelHomeomorph e)
    (fun a => by
      change r a = r ((sigmaLabelHomeomorph e).symm (sigmaLabelHomeomorph e a))
      rw [Homeomorph.symm_apply_apply])
    (fun _ => rfl)
    (boundaryFamilyInclusion_isClosedEmbedding K E).injective
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective

@[simp] theorem diskAttachmentReindexHomeomorph_old
    r e (x : X) :
    diskAttachmentReindexHomeomorph r e (old r (boundaryFamilyInclusion J E) x) =
      old (reindexedDiskAttaching r e) (boundaryFamilyInclusion K E) x := rfl

@[simp] theorem diskAttachmentReindexHomeomorph_cell
    (r : C(BoundaryFamily J E, X)) e d :
    diskAttachmentReindexHomeomorph r e (cell r (boundaryFamilyInclusion J E) d) =
      cell (reindexedDiskAttaching r e) (boundaryFamilyInclusion K E) ⟨e d.1, d.2⟩ :=
  attachmentDiagramHomeomorph_cell ..

end

section

open scoped unitInterval Topology

section
variable {A D X : Type u} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace X]

/-! Homotopy extension for the literal old subspace of an attachment.
Currying in the compact time coordinate proves joint continuity on the
quotient attachment even when infinitely many cells are adjoined. -/

/-- The ordinary homotopy extension property, retaining both equations as
equalities of actual continuous maps. -/
def HasHomotopyExtension (i : A → D) :=
  ∀ (Z : Type u) [TopologicalSpace Z] (f : C(D, Z)) (H : C(I × A, Z)),
    (∀ a, H (0, a) = f (i a)) →
    ∃ G : C(I × D, Z), (∀ d, G (0, d) = f d) ∧
      ∀ t a, G (t, i a) = H (t, a)

theorem HasHomotopyExtension.homeomorph {A' D' : Type u}
    [TopologicalSpace A'] [TopologicalSpace D'] {i : A → D}
    (h : HasHomotopyExtension i) (e : A ≃ₜ A') (d : D ≃ₜ D')
    j (hsq : ∀ a, j (e a) = d (i a)) : HasHomotopyExtension j := by
  intro Z _ f H h₀
  let f' := f.comp d.toContinuousMap
  let H' : C(I × A, Z) := H.comp
    ⟨fun ta => (ta.1, e ta.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  have h'₀ : ∀ a, H' (0, a) = f' (i a) := by
    intro a
    change H (0, e a) = f (d (i a))
    rw [h₀, hsq]
  obtain ⟨G, hG₀, hGA⟩ := h Z f' H' h'₀
  refine ⟨G.comp ⟨fun td => (td.1, d.symm td.2),
    continuous_fst.prodMk (d.symm.continuous.comp continuous_snd)⟩, ?_, ?_⟩
  · intro z
    erw [hG₀]
    exact congrArg f (d.apply_symm_apply z)
  · intro t a
    have hs : d.symm (j a) = i (e.symm a) := by
      apply d.injective
      rw [d.apply_symm_apply, ← hsq, e.apply_symm_apply]
    change G (t, d.symm (j a)) = H (t, a)
    rw [hs, hGA]
    exact congrArg (fun b => H (t, b)) (e.apply_symm_apply a)

/-- The boundary of a real normed unit ball has homotopy extension by the
explicit radial cylinder retraction. -/
theorem unitBoundary_hasHomotopyExtension E
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasHomotopyExtension (unitBoundaryInclusion E) := fun Z _ f H h₀ => ⟨ballHomotopyExtension f H h₀,
    ballHomotopyExtension_zero f H h₀, ballHomotopyExtension_boundary f H h₀⟩

end

variable {A D P K Z : Type u} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace P]
  [TopologicalSpace K] [TopologicalSpace Z]

/-! Actual maps under change of the base of a cell attachment. The first
homotopy inverse is constructed from disk homotopy extension. This file does
not assume that the induced map on attachments is an equivalence. -/

def attachmentBaseMap a (i : A → D) hi
    (e : C(P, K)) :=
  desc a i ((⟨old (e ∘ a) i, old_continuous (e ∘ a) i⟩ : C(K, Space (e ∘ a) i)).comp e)
    ⟨cell (e ∘ a) i, cell_continuous (e ∘ a) i⟩
    fun b => (cell_boundary (e ∘ a) i hi b).symm

section

omit [TopologicalSpace A]

@[simp] theorem attachmentBaseMap_cell a (i : A → D)
    hi (e : C(P, K)) d :
    attachmentBaseMap a i hi e (cell a i d) = cell (e ∘ a) i d := by
  simp [attachmentBaseMap, desc_cell]

theorem attachmentBaseMap_comp {Q : Type u} [TopologicalSpace Q]
    (a : A → P) (i : A → D) (hi : Function.Injective i)
    (e : C(P, K)) (g : C(K, Q)) :
    (attachmentBaseMap (e ∘ a) i hi g).comp (attachmentBaseMap a i hi e) =
      attachmentBaseMap a i hi (g.comp e) := by
  apply hom_ext a i
  · intro p
    rfl
  · intro d
    simp only [ContinuousMap.comp_apply, attachmentBaseMap_cell]
    exact (attachmentBaseMap_cell a i hi (g.comp e) d).symm

end

/-- A jointly continuous pasting on the attachment. The target is curried
in the compact time coordinate, so the base need not be locally compact. -/
def attachmentHomotopyPasting (a : A → P) (i : A → D)
    (H : C(I × P, Z)) (G : C(I × D, Z))
    (h : ∀ t b, H (t, a b) = G (t, i b)) :=
  (desc a i (H.comp ⟨Prod.swap, continuous_swap⟩).curry
    (G.comp ⟨Prod.swap, continuous_swap⟩).curry
    fun b => ContinuousMap.ext (fun t => h t b)).uncurry.comp
      ⟨Prod.swap, continuous_swap⟩

omit [TopologicalSpace A] in
@[simp] theorem attachmentHomotopyPasting_cell (a : A → P) i
    H (G : C(I × D, Z))
    h t d :
    attachmentHomotopyPasting a i H G h (t, cell a i d) = G (t, d) := by
  simp [attachmentHomotopyPasting]

end

open Topology

section

open scoped unitInterval Topology
variable {A X D : Type u} [TopologicalSpace X] [TopologicalSpace D]

/-! Attaching a contractible pointed space at one old point preserves
the homotopy type by an explicit contraction. This is the geometric
ingredient for adding a dummy generator together with its killing disk. -/

theorem attachmentQuotientMap_isQuotientMap (r : A → X) (i : A → D) :
    IsQuotientMap (quotientMap r i) :=
  ⟨⟨rfl⟩, quotientMap_surjective r i⟩

section

omit [TopologicalSpace X] [TopologicalSpace D]

/-- Injectivity of the attaching map keeps the entire disk embedded,
including its boundary. -/
theorem attachmentCell_injective (r : A → X) (i : A → D) (hr : Function.Injective r) :
    Function.Injective (cell r i) := by
  intro d e h
  grind [cell]

theorem attachmentCell_mem_old_iff (r : A → X) i (d : D) :
    cell r i d ∈ Set.range (old r i) ↔ d ∈ Set.range i := by
  by_cases hd : d ∈ Set.range i
  · simp only [cell, dif_pos hd]
    exact iff_of_true ⟨r (Classical.choose hd), rfl⟩ hd
  · constructor
    · rintro ⟨x, hx⟩
      rw [cell_of_not_mem r i d hd] at hx
      exact (Sum.inl_ne_inr hx).elim
    · exact fun h => (hd h).elim

end

abbrev PointAttachment (x : X) (d : D) :=
  Space (fun _ : PUnit => x) fun _ : PUnit => d

def pointOld (x : X) (d : D) : C(X, PointAttachment x d) :=
  ⟨old (fun _ : PUnit => x) fun _ : PUnit => d, old_continuous ..⟩

def pointCell (x : X) (d : D) : C(D, PointAttachment x d) :=
  ⟨cell (fun _ : PUnit => x) fun _ : PUnit => d, cell_continuous ..⟩

theorem pointCell_injective (x : X) (d : D) : Function.Injective (pointCell x d) :=
  attachmentCell_injective (fun _ : PUnit => x) (fun _ : PUnit => d)
    fun _ _ _ => Subsingleton.elim _ _

@[simp] theorem pointCell_mark (x : X) (d : D) : pointCell x d d = pointOld x d x :=
  cell_boundary (fun _ : PUnit => x) (fun _ : PUnit => d)
    (fun _ _ _ => Subsingleton.elim ..) PUnit.unit

theorem pointCell_mem_old_iff (x : X) (d c : D) :
    pointCell x d c ∈ Set.range (pointOld x d) ↔ c = d := by
  change cell (fun _ : PUnit => x) (fun _ : PUnit => d) c ∈
    Set.range (old (fun _ : PUnit => x) fun _ : PUnit => d) ↔ c = d
  grind [attachmentCell_mem_old_iff]

def pointProjection x d :=
  desc (fun _ : PUnit => x) (fun _ : PUnit => d)
    (ContinuousMap.id X) (ContinuousMap.const D x) fun _ => rfl

@[simp] theorem pointProjection_cell (x : X) (d c : D) :
    pointProjection x d (pointCell x d c) = x := desc_cell ..

def pointAttachmentContraction (x : X) d
    (H : (ContinuousMap.const D d).Homotopy (ContinuousMap.id D))
    (hfix : ∀ t, H (t, d) = d) :
    ((pointOld x d).comp (pointProjection x d)).Homotopy (ContinuousMap.id (PointAttachment x d)) := by
  let F : C(I × X, PointAttachment x d) := (pointOld x d).comp ⟨Prod.snd, continuous_snd⟩
  let G := (pointCell x d).comp H.toContinuousMap
  have hbd : ∀ t (a : PUnit), F (t, x) = G (t, d) := by
    intro t _a
    change pointOld x d x = pointCell x d (H (t, d))
    rw [hfix, pointCell_mark]
  let L := attachmentHomotopyPasting (fun _ : PUnit => x) (fun _ : PUnit => d) F G hbd
  refine { toContinuousMap := L, map_zero_left := ?_, map_one_left := ?_ }
  · intro z
    obtain ⟨z, rfl⟩ := quotientMap_surjective (fun _ : PUnit => x) (fun _ : PUnit => d) z
    cases z with
    | inl y => rfl
    | inr c =>
        change attachmentHomotopyPasting _ _ F G hbd (0, cell _ _ c) =
          pointOld x d (pointProjection x d (pointCell x d c))
        rw [attachmentHomotopyPasting_cell, pointProjection_cell]
        change pointCell x d (H (0, c)) = pointOld x d x
        exact (congrArg (pointCell x d) (H.apply_zero c)).trans (pointCell_mark x d)
  · intro z
    obtain ⟨z, rfl⟩ := quotientMap_surjective (fun _ : PUnit => x) (fun _ : PUnit => d) z
    cases z with
    | inl y => rfl
    | inr c =>
        change attachmentHomotopyPasting _ _ F G hbd (1, cell _ _ c) = pointCell x d c
        rw [attachmentHomotopyPasting_cell]
        change pointCell x d (H (1, c)) = pointCell x d c
        exact congrArg (pointCell x d) (H.apply_one c)

def pointAttachmentOldHomotopyEquiv (x : X) d
    (H : (ContinuousMap.const D d).Homotopy (ContinuousMap.id D))
    (hfix : ∀ t, H (t, d) = d) : ContinuousMap.HomotopyEquiv X (PointAttachment x d) where
  toFun := pointOld x d
  invFun := pointProjection x d
  left_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id X)⟩
  right_inv := ⟨pointAttachmentContraction x d H hfix⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def closedBallFromPointHomotopy d :
    (ContinuousMap.const (ClosedUnitBall E) d).Homotopy (ContinuousMap.id (ClosedUnitBall E)) where
  toFun tx := ⟨(1 - (tx.1 : ℝ)) • d.val + (tx.1 : ℝ) • tx.2.val, by
    calc
      ‖(1 - (tx.1 : ℝ)) • d.val + (tx.1 : ℝ) • tx.2.val‖ ≤
          ‖(1 - (tx.1 : ℝ)) • d.val‖ + ‖(tx.1 : ℝ) • tx.2.val‖ := norm_add_le _ _
      _ = (1 - (tx.1 : ℝ)) * ‖d.val‖ + tx.1 * ‖tx.2.val‖ := by
        grind [norm_smul, Real.norm_of_nonneg]
      _ ≤ (1 - tx.1) * 1 + tx.1 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left d.property (sub_nonneg.mpr tx.1.property.2))
          (mul_le_mul_of_nonneg_left tx.2.property tx.1.property.1)
      _ = 1 := by ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)

theorem closedBallFromPointHomotopy_fixed (d : ClosedUnitBall E) t :
    closedBallFromPointHomotopy d (t, d) = d := by
  apply Subtype.ext
  change (1 - (t : ℝ)) • d.val + (t : ℝ) • d.val = d.val
  rw [← add_smul, sub_add_cancel, one_smul]

def pointBallAttachmentHomotopyEquiv (x : X) (d : ClosedUnitBall E) :=
  pointAttachmentOldHomotopyEquiv x d (closedBallFromPointHomotopy d)
    (closedBallFromPointHomotopy_fixed d)

end

section
variable {A B D Y : Type u} [TopologicalSpace B] [TopologicalSpace D] [TopologicalSpace Y]
  (r : A → B) (i : A → D) (f : C(B, Y)) (g : C(D, Y)) (hbd : ∀ a, f (r a) = g (i a))
  (hf : Function.Injective f) (hsep : ∀ d, g d ∈ Set.range f ↔ d ∈ Set.range i)
  (hnew : ∀ d e, d ∉ Set.range i → e ∉ Set.range i → g d = g e → d = e)
  (hq : IsQuotientMap (Sum.elim f g))

/-! Identify the explicit attachment with an actual quotient covered by
an old piece and disk pieces. Boundary identifications and separation of
the new interiors are sufficient; closedness of an infinite union is
never assumed. -/

def attachmentQuotientHomeomorph : Space r i ≃ₜ Y := by
  let F := desc r i f g hbd
  have hcomp : F ∘ quotientMap r i = Sum.elim f g := by
    funext z
    rcases z with b | d
    · exact desc_old r i f g hbd b
    · exact desc_cell r i f g hbd d
  have hFq := IsQuotientMap.of_comp
    (quotientMap_continuous r i) F.continuous (hcomp.symm ▸ hq)
  have hFi : Function.Injective F := by
    rintro (b | d) (c | e) he
    · exact congrArg Sum.inl (hf he)
    · have hd : g e.val ∈ Set.range f := ⟨b, he⟩
      exact (e.property ((hsep e.val).mp hd)).elim
    · have hd : g d.val ∈ Set.range f := ⟨c, he.symm⟩
      exact (d.property ((hsep d.val).mp hd)).elim
    · exact congrArg Sum.inr (Subtype.ext (hnew d.val e.val d.property e.property he))
  let E := Equiv.ofBijective F ⟨hFi, hFq.surjective⟩
  refine { E with continuous_toFun := F.continuous, continuous_invFun := ?_ }
  apply hFq.continuous_iff.mpr
  change Continuous (E.symm ∘ F)
  have he : E.symm ∘ F = id := funext E.symm_apply_apply
  rw [he]
  exact continuous_id

@[simp] theorem attachmentQuotientHomeomorph_old b :
    attachmentQuotientHomeomorph r i f g hbd hf hsep hnew hq (old r i b) = f b :=
  desc_old r i f g hbd b

@[simp] theorem attachmentQuotientHomeomorph_cell d :
    attachmentQuotientHomeomorph r i f g hbd hf hsep hnew hq (cell r i d) = g d :=
  desc_cell r i f g hbd d

end

open scoped Topology
variable {A D P K X : Type u} [TopologicalSpace D] [TopologicalSpace P] [TopologicalSpace K]
  [TopologicalSpace X]

/-! Changing the single old point of a pointed attachment to an
arbitrary space is the actual pushout at that point. This identifies a
literal one-cell loop with its pointed circle, without a classification
or homotopy-type premise. -/

theorem attachmentBaseMap_injective r (i : A → D) hi
    (e : C(P, K)) (he : Function.Injective e) :
    Function.Injective (attachmentBaseMap r i hi e) := by
  rintro (p | d) (q | u) h
  · exact congrArg Sum.inl (he (Sum.inl.inj h))
  · change Sum.inl (e p) = cell (e ∘ r) i u.val at h
    grind [cell_of_not_mem]
  · change cell (e ∘ r) i d.val = Sum.inl (e q) at h
    grind [cell_of_not_mem]
  · change cell (e ∘ r) i d.val = cell (e ∘ r) i u.val at h
    grind [cell_of_not_mem]

abbrev SingletonAttachment (i : A → D) := Space (fun _ : A => PUnit.unit) i

def singletonAttachmentPoint (i : A → D) :=
  old (fun _ : A => PUnit.unit) i PUnit.unit

def singletonAttachmentInto (x : X) (i : A → D) (hi : Function.Injective i) : C(SingletonAttachment i, Space (fun _ : A => x) i) :=
  attachmentBaseMap (fun _ : A => PUnit.unit) i hi (ContinuousMap.const PUnit x)

theorem singletonAttachmentInto_injective (x : X) (i : A → D) hi :
    Function.Injective (singletonAttachmentInto x i hi) :=
  attachmentBaseMap_injective _ _ hi _ fun _ _ _ => Subsingleton.elim _ _

@[simp] theorem singletonAttachmentInto_cell (x : X) i hi (d : D) :
    singletonAttachmentInto x i hi (cell (fun _ : A => PUnit.unit) i d) =
      cell (fun _ : A => x) i d := attachmentBaseMap_cell ..

theorem singletonAttachmentInto_mem_old_iff (x : X) (i : A → D) hi
    z :
    singletonAttachmentInto x i hi z ∈ Set.range (old (fun _ : A => x) i) ↔
      z = singletonAttachmentPoint i := by
  rcases z with p | d
  · tauto
  · constructor
    · rintro ⟨y, hy⟩
      change Sum.inl y = cell (fun _ : A => x) i d.val at hy
      grind [cell_of_not_mem]
    · intro hz
      exact (Sum.inr_ne_inl hz).elim

theorem singletonAttachment_piece_isQuotientMap (x : X) (i : A → D) hi :
    IsQuotientMap (Sum.elim (old (fun _ : A => x) i) (singletonAttachmentInto x i hi)) := by
  let F : C(X ⊕ D, X ⊕ SingletonAttachment i) :=
    ⟨Sum.elim Sum.inl fun d => Sum.inr (cell (fun _ : A => PUnit.unit) i d),
      continuous_inl.sumElim (continuous_inr.comp (cell_continuous ..))⟩
  let Q : C(X ⊕ SingletonAttachment i, Space (fun _ : A => x) i) :=
    ⟨Sum.elim (old (fun _ : A => x) i) (singletonAttachmentInto x i hi),
      (old_continuous ..).sumElim (singletonAttachmentInto x i hi).continuous⟩
  have hf : Q ∘ F = quotientMap (fun _ : A => x) i := by
    aesop
  apply IsQuotientMap.of_comp F.continuous Q.continuous
  rw [hf]
  exact attachmentQuotientMap_isQuotientMap ..

def pointAttachmentBaseChangeHomeomorph (x : X) (i : A → D) hi :=
  attachmentQuotientHomeomorph (fun _ : PUnit => x) (fun _ : PUnit => singletonAttachmentPoint i)
    ⟨old (fun _ : A => x) i, old_continuous ..⟩ (singletonAttachmentInto x i hi)
    (fun _ => rfl) (old_injective ..)
    (fun z => by
      simp [singletonAttachmentInto_mem_old_iff x i hi])
    (fun _ _ _ _ h => singletonAttachmentInto_injective x i hi h)
    (singletonAttachment_piece_isQuotientMap x i hi)

@[simp] theorem pointAttachmentBaseChangeHomeomorph_old
    x (i : A → D) hi (y : X) :
    pointAttachmentBaseChangeHomeomorph x i hi (pointOld x (singletonAttachmentPoint i) y) =
      old (fun _ : A => x) i y := attachmentQuotientHomeomorph_old ..

@[simp] theorem pointAttachmentBaseChangeHomeomorph_cell
    (x : X) (i : A → D) hi y :
    pointAttachmentBaseChangeHomeomorph x i hi (pointCell x (singletonAttachmentPoint i) y) =
      singletonAttachmentInto x i hi y := attachmentQuotientHomeomorph_cell ..

def sigmaSingletonHomeomorph (Y : Type u) [TopologicalSpace Y] :
    (Σ _ : PUnit, Y) ≃ₜ Y where
  toFun z := z.2
  invFun y := ⟨PUnit.unit, y⟩
  left_inv := by grind
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ => continuous_id
  continuous_invFun := continuous_sigmaMk (σ := fun _ : PUnit.{u + 1} => Y)

variable {E : Type u} [NormedAddCommGroup E]

def singletonDiskAttaching (r : C(UnitBoundary E, X)) :=
  r.comp (sigmaSingletonHomeomorph (UnitBoundary E)).toContinuousMap

def singletonDiskAttachmentHomeomorph r :=
  attachmentDiagramHomeomorph (singletonDiskAttaching r) (boundaryFamilyInclusion PUnit E)
    r (unitBoundaryInclusion E) (sigmaSingletonHomeomorph (UnitBoundary E)).toEquiv
    (Homeomorph.refl X) (sigmaSingletonHomeomorph (ClosedUnitBall E))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnitBall E => z.val) h))
    (boundaryFamilyInclusion_isClosedEmbedding PUnit E).injective

@[simp] theorem singletonDiskAttachmentHomeomorph_old r (x : X) :
    singletonDiskAttachmentHomeomorph r (old (singletonDiskAttaching r) (boundaryFamilyInclusion PUnit E) x) =
      old r (unitBoundaryInclusion E) x := rfl

end FiniteChains.RelativeAttachment
