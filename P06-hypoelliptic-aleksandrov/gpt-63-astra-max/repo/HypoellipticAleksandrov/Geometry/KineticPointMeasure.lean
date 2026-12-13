module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Isometry
public import PDEFoundation.Ambient.Basis

/-!
# Kinetic spacetime points

This module gives an explicit carrier for kinetic spacetime. Its fields make
the time, position, and velocity coordinate order visible in every theorem
surface.

## Main definitions

* `KineticPoint d` is a kinetic spacetime point with time, position, and
  velocity coordinates.
* `KineticPoint.homeomorphProd d` identifies this explicit carrier with
  `ℝ × (PDE.Vec d × PDE.Vec d)` for standard topology infrastructure.

## Implementation note

The transported product metric supplies only the ordinary topology and
uniformity used by sets, continuity, and compactness. It is not the
manuscript's Euclidean kinetic geometry; Euclidean norms and balls must use
the explicit `PDEFoundation` API.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov

/-- A point of kinetic spacetime in dimension `d`. -/
@[ext]
structure KineticPoint (d : ℕ) where
  /-- Time coordinate. -/
  time : ℝ
  /-- Position coordinate. -/
  position : PDE.Vec d
  /-- Velocity coordinate. -/
  velocity : PDE.Vec d

/-- The explicit coordinate equivalence with the standard nested product carrier. -/
def KineticPoint.equivProd (d : ℕ) :
    KineticPoint d ≃ ℝ × (PDE.Vec d × PDE.Vec d) where
  toFun z := (z.time, (z.position, z.velocity))
  invFun z := ⟨z.1, z.2.1, z.2.2⟩
  left_inv z := by
    ext <;> rfl
  right_inv z := by
    rcases z with ⟨t, x, v⟩
    rfl

/-- The standard product metric transported to the explicit coordinate carrier.

This is only topology and uniformity infrastructure, not manuscript round
Euclidean geometry. -/
instance (d : ℕ) : MetricSpace (KineticPoint d) :=
  MetricSpace.induced (KineticPoint.equivProd d)
    (KineticPoint.equivProd d).injective inferInstance

section
variable (d : ℕ)

/-- The coordinate equivalence is an isometry for the transported standard product metric. -/
def KineticPoint.isometryEquivProd :
    KineticPoint d ≃ᵢ ℝ × (PDE.Vec d × PDE.Vec d) where
  toEquiv := KineticPoint.equivProd d
  isometry_toFun :=
    MetricSpace.isometry_induced (KineticPoint.equivProd d)
      (KineticPoint.equivProd d).injective

/-- The explicit coordinate homeomorphism with the standard nested product carrier. -/
def KineticPoint.homeomorphProd :
    KineticPoint d ≃ₜ ℝ × (PDE.Vec d × PDE.Vec d) :=
  (KineticPoint.isometryEquivProd d).toHomeomorph

end

section
variable {d : ℕ}

/-- The time projection is continuous for the standard product topology. -/
theorem continuous_time : Continuous (@KineticPoint.time d) :=
  continuous_fst.comp (KineticPoint.homeomorphProd d).continuous

/-- The position projection is continuous for the standard product topology. -/
theorem continuous_position : Continuous (@KineticPoint.position d) :=
  continuous_snd.fst.comp (KineticPoint.homeomorphProd d).continuous

/-- The velocity projection is continuous for the standard product topology. -/
theorem continuous_velocity : Continuous (@KineticPoint.velocity d) :=
  continuous_snd.snd.comp (KineticPoint.homeomorphProd d).continuous

end

/-- Assemble a continuous kinetic point from continuous coordinate functions. -/
theorem KineticPoint.continuous_mk
    {α} [TopologicalSpace α] {d}
    {t} {x v : α → PDE.Vec d}
    (ht : Continuous t) (hx : Continuous x) (hv : Continuous v) :
    Continuous (fun a => KineticPoint.mk (t a) (x a) (v a)) :=
  (KineticPoint.homeomorphProd d).symm.continuous.comp (ht.prodMk (hx.prodMk hv))

open MeasureTheory

/-!
# Lebesgue measure on kinetic points

The coordinate equivalence identifies kinetic volume with product Lebesgue
measure in the literal order (t,x,v), without any normalization factor.
-/

/-- Borel measurable sets for the coordinate product topology on kinetic points. -/
instance KineticPoint.instMeasurableSpace (d : ℕ) :
    MeasurableSpace (KineticPoint d) := borel (KineticPoint d)

/-- The measurable structure on kinetic points is the Borel structure. -/
instance KineticPoint.instBorelSpace (d : ℕ) : BorelSpace (KineticPoint d) :=
  ⟨rfl⟩

/-- Product Lebesgue measure transported to kinetic points in the order (t,x,v). -/
instance KineticPoint.instMeasureSpace (d : ℕ) : MeasureSpace (KineticPoint d) where
  volume := Measure.map (KineticPoint.equivProd d).symm
    (volume : Measure (ℝ × (PDE.Vec d × PDE.Vec d)))

/-- The kinetic coordinate equivalence is Borel measurable. -/
theorem KineticPoint.measurable_equivProd d :
    Measurable (KineticPoint.equivProd d) :=
  (KineticPoint.homeomorphProd d).continuous.measurable

/-- The inverse coordinate equivalence is Borel measurable. -/
theorem KineticPoint.measurable_equivProd_symm d :
    Measurable (KineticPoint.equivProd d).symm :=
  (KineticPoint.homeomorphProd d).symm.continuous.measurable

/-- Kinetic volume is exactly product Lebesgue volume in coordinate space. -/
theorem KineticPoint.measurePreserving_equivProd d :
    MeasurePreserving (KineticPoint.equivProd d) volume volume := by
  refine ⟨KineticPoint.measurable_equivProd d, ?_⟩
  change Measure.map (KineticPoint.equivProd d)
    (Measure.map (KineticPoint.equivProd d).symm volume) = volume
  rw [Measure.map_map (KineticPoint.measurable_equivProd d)
    (KineticPoint.measurable_equivProd_symm d)]
  simp

end HypoellipticAleksandrov
