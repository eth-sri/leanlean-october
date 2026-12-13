module

public import PottsDiscontinuity.FK.BoxComparison

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Namespaces/imports adapted to the shared FK library. -/

namespace PottsDiscontinuity.FK.Medial

/-- The two axes of a normalized unit lattice bond. -/
inductive LatticeAxis
  | horizontal
  | vertical
  deriving DecidableEq

/-- A unit bond, based at its left endpoint if horizontal or lower endpoint if vertical. -/
structure LatticeBond where
  base : LatticeVertex
  axis : LatticeAxis
  deriving DecidableEq

namespace LatticeBond

open LatticeAxis

def source (e : LatticeBond) : LatticeVertex := e.base

def target (e : LatticeBond) : LatticeVertex :=
  match e.axis with
  | horizontal => (e.base.1 + 1, e.base.2)
  | vertical => (e.base.1, e.base.2 + 1)

theorem adjacent (e : LatticeBond) : squareLattice.Adj e.source e.target := by
  grind [source, target, squareLattice_adj_iff]

/-- The actual unoriented edge of the original square lattice. -/
def toSym2 (e : LatticeBond) : Sym2 LatticeVertex := s(e.source, e.target)

theorem toSym2_mem_edgeSet (e : LatticeBond) : e.toSym2 ∈ squareLattice.edgeSet :=
  squareLattice.mem_edgeSet.mpr e.adjacent

theorem toSym2_injective : Function.Injective toSym2 := by
  rintro ⟨⟨x, y⟩, ax⟩ ⟨⟨z, w⟩, az⟩ h
  cases ax <;> cases az <;>
    simp only [toSym2, source, target, Sym2.eq_iff, Prod.mk.injEq] at h
  all_goals rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all
  all_goals omega

/-- Every actual nearest-neighbor edge has a normalized bond representative. -/
theorem exists_of_adj {u v : LatticeVertex} (h : squareLattice.Adj u v) :
    ∃ e : LatticeBond, e.toSym2 = s(u, v) := by
  rcases u with ⟨x, y⟩
  rcases v with ⟨z, w⟩
  simp [squareLattice_adj_iff] at h
  rcases h with ⟨h | h, rfl⟩ | ⟨rfl, h | h⟩
  · subst z
    exact ⟨⟨(x, y), horizontal⟩, rfl⟩
  · subst x
    exact ⟨⟨(z, y), horizontal⟩, Sym2.eq_swap⟩
  · subst w
    exact ⟨⟨(x, y), vertical⟩, rfl⟩
  · subst y
    exact ⟨⟨(x, w), vertical⟩, Sym2.eq_swap⟩

/-- Lower-left corner of an adjacent unit cell. For horizontal bonds `false`
means below and `true` above; for vertical bonds `false` means left and `true` right. -/
def faceBase (e : LatticeBond) (side : Bool) : LatticeVertex :=
  match e.axis, side with
  | horizontal, false => (e.base.1, e.base.2 - 1)
  | horizontal, true => e.base
  | vertical, false => (e.base.1 - 1, e.base.2)
  | vertical, true => e.base

end LatticeBond

/-- The square-lattice edge underlying a normalized actual lattice bond. -/
def latticeBondEdge (b : LatticeBond) : squareLattice.edgeSet :=
  ⟨b.toSym2, b.toSym2_mem_edgeSet⟩

/-- Read the actual original-edge state at a bond, without introducing a second
configuration carrier. -/
def latticeConfigurationBondState (ω : LatticeConfiguration) (b : LatticeBond) : Bool :=
  ω (latticeBondEdge b)

/-- The literal open primal graph read from the existing unordered edge-state
carrier. -/
def wholePlaneOpenPrimalGraph (ω : LatticeConfiguration) : SimpleGraph LatticeVertex where
  Adj u v := ∃ h : squareLattice.Adj u v,
    ω ⟨s(u, v), squareLattice.mem_edgeSet.mpr h⟩ = true
  symm := ⟨by
    intro u v h
    rcases h with ⟨h, hopen⟩
    refine ⟨h.symm, ?_⟩
    have hedge : (⟨s(v, u), squareLattice.mem_edgeSet.mpr h.symm⟩ : squareLattice.edgeSet) =
        ⟨s(u, v), squareLattice.mem_edgeSet.mpr h⟩ := by
      apply Subtype.ext
      exact Sym2.eq_swap
    rw [hedge]
    exact hopen⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h, _⟩
    exact squareLattice.loopless.irrefl u h⟩

theorem wholePlaneOpenPrimalGraph_adj_bond (ω : LatticeConfiguration) (b : LatticeBond) :
    (wholePlaneOpenPrimalGraph ω).Adj b.source b.target ↔
      latticeConfigurationBondState ω b = true := by
  constructor
  · rintro ⟨_, h⟩
    assumption
  · intro h
    exact ⟨b.adjacent, h⟩

/-- The normalized dual bond crossing a primal bond, with lower/left endpoint
as its base. -/
def dualBondOfPrimal (b : LatticeBond) : LatticeBond :=
  match b.axis with
  | .horizontal => ⟨(b.base.1, b.base.2 - 1), .vertical⟩
  | .vertical => ⟨(b.base.1 - 1, b.base.2), .horizontal⟩

/-- The primal bond crossing a normalized dual bond. This is the shifted
inverse of `dualBondOfPrimal`. -/
def primalBondOfDual (d : LatticeBond) : LatticeBond :=
  match d.axis with
  | .horizontal => ⟨(d.base.1 + 1, d.base.2), .vertical⟩
  | .vertical => ⟨(d.base.1, d.base.2 + 1), .horizontal⟩

@[simp] theorem primalBondOfDual_dualBondOfPrimal (b : LatticeBond) :
    primalBondOfDual (dualBondOfPrimal b) = b := by
  rcases b with ⟨⟨x,y⟩, ax⟩
  cases ax <;> simp [dualBondOfPrimal, primalBondOfDual]

@[simp] theorem dualBondOfPrimal_primalBondOfDual (d : LatticeBond) :
    dualBondOfPrimal (primalBondOfDual d) = d := by
  rcases d with ⟨⟨x,y⟩, ax⟩
  cases ax <;> simp [dualBondOfPrimal, primalBondOfDual]

@[simp] theorem dualBondOfPrimal_source (b : LatticeBond) :
    (dualBondOfPrimal b).source = b.faceBase false := by
  rcases b with ⟨⟨x,y⟩, ax⟩
  cases ax <;> rfl

@[simp] theorem dualBondOfPrimal_target (b : LatticeBond) :
    (dualBondOfPrimal b).target = b.faceBase true := by
  rcases b with ⟨⟨x,y⟩, ax⟩
  cases ax <;> simp [dualBondOfPrimal, LatticeBond.target, LatticeBond.faceBase]

def wholePlaneBondEdgeEquiv : LatticeBond ≃ squareLattice.edgeSet :=
  Equiv.ofBijective latticeBondEdge ⟨fun _ _ h => LatticeBond.toSym2_injective (congrArg Subtype.val h),by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨b,hb⟩ := LatticeBond.exists_of_adj (squareLattice.mem_edgeSet.mp he)
      exact ⟨b,Subtype.ext hb⟩⟩

def wholePlaneDualCrossingEdgeEquiv : squareLattice.edgeSet ≃ squareLattice.edgeSet where
  toFun e := wholePlaneBondEdgeEquiv (primalBondOfDual (wholePlaneBondEdgeEquiv.symm e))
  invFun e := wholePlaneBondEdgeEquiv (dualBondOfPrimal (wholePlaneBondEdgeEquiv.symm e))
  left_inv e := by
    simp [Equiv.symm_apply_apply, dualBondOfPrimal_primalBondOfDual,
      Equiv.apply_symm_apply]
  right_inv e := by
    simp [Equiv.symm_apply_apply, primalBondOfDual_dualBondOfPrimal,
      Equiv.apply_symm_apply]

def boolComplementEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

def boolComplementHomeomorph : Bool ≃ₜ Bool where
  toEquiv := boolComplementEquiv
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The actual edge-state dual transform: each dual edge receives the
complement of its crossing primal edge state. -/
def wholePlaneDualConfigurationHomeomorph :
    LatticeConfiguration ≃ₜ LatticeConfiguration := 
  (Homeomorph.piCongrLeft
    wholePlaneDualCrossingEdgeEquiv.symm).trans
    (Homeomorph.piCongrRight fun _ : squareLattice.edgeSet => boolComplementHomeomorph)

@[simp] theorem wholePlaneDualConfigurationHomeomorph_apply
    (ω : LatticeConfiguration) (e : squareLattice.edgeSet) :
    wholePlaneDualConfigurationHomeomorph ω e =
      Bool.not (ω (wholePlaneDualCrossingEdgeEquiv e)) := by
  simp [wholePlaneDualConfigurationHomeomorph, boolComplementHomeomorph,
    boolComplementEquiv, Homeomorph.piCongrLeft, Homeomorph.piCongrRight,
    Equiv.piCongrLeft, Equiv.piCongrRight]

@[simp] theorem wholePlaneDualConfigurationHomeomorph_bondState
    (ω : LatticeConfiguration) (d : LatticeBond) :
    latticeConfigurationBondState (wholePlaneDualConfigurationHomeomorph ω) d =
      Bool.not (latticeConfigurationBondState ω (primalBondOfDual d)) := by
  change wholePlaneDualConfigurationHomeomorph ω (latticeBondEdge d) =
    Bool.not (ω (latticeBondEdge (primalBondOfDual d)))
  rw [wholePlaneDualConfigurationHomeomorph_apply]
  have hidx : wholePlaneDualCrossingEdgeEquiv (latticeBondEdge d) =
      latticeBondEdge (primalBondOfDual d) := by
    unfold wholePlaneDualCrossingEdgeEquiv
    change wholePlaneBondEdgeEquiv (primalBondOfDual
      (wholePlaneBondEdgeEquiv.symm (wholePlaneBondEdgeEquiv d))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hidx]

end PottsDiscontinuity.FK.Medial
