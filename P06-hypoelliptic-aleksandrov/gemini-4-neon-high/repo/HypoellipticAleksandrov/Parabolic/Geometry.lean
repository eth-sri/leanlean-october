module

public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Geometry.EuclideanBall.Basic
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Parabolic time--velocity geometry

This module fixes the explicit Euclidean time--velocity cylinders and their
forward parabolic boundary. The terminal open-ball face is deliberately not a
boundary component.
-/

@[expose] public section

namespace HypoellipticAleksandrov.Parabolic
open PDE Set

/-- Time--velocity points in dimension `d`. -/
abbrev TimeVelocity (d : ℕ) := ℝ × Vec d

section
variable {d : ℕ}

/-- The analytic interior `(0, T) × B₁(y₀)` of a parabolic cylinder. -/
def parabolicInterior (T : ℝ) (y₀ : Vec d) : Set (TimeVelocity d) :=
  Ioo 0 T ×ˢ euclideanBall y₀ 1

/-- The compact closure `[0, T] × \overline{B₁(y₀)}` of a parabolic cylinder. -/
def closedParabolicCylinder (T : ℝ) (y₀ : Vec d) :
    Set (TimeVelocity d) :=
  Icc 0 T ×ˢ euclideanClosedBall y₀ 1

/-- The initial boundary face `{0} × \overline{B₁(y₀)}`. -/
def initialParabolicBoundary (y₀ : Vec d) : Set (TimeVelocity d) :=
  ({0} : Set ℝ) ×ˢ euclideanClosedBall y₀ 1

/-- The lateral boundary face `[0, T] × ∂B₁(y₀)`. -/
def lateralParabolicBoundary (T : ℝ) (y₀ : Vec d) :
    Set (TimeVelocity d) :=
  Icc 0 T ×ˢ euclideanSphere y₀ 1

/-- The forward parabolic boundary: precisely its initial and lateral faces. -/
def forwardParabolicBoundary (T : ℝ) (y₀ : Vec d) :
    Set (TimeVelocity d) :=
  initialParabolicBoundary y₀ ∪ lateralParabolicBoundary T y₀

/-- Membership in the analytic parabolic interior. -/
@[simp] theorem mem_parabolicInterior_iff {T t : ℝ} {y₀ v : Vec d} :
    (t, v) ∈ parabolicInterior T y₀ ↔
      0 < t ∧ t < T ∧ v ∈ euclideanBall y₀ 1 := by
  constructor
  · rintro ⟨⟨hzero, hT⟩, hv⟩
    exact ⟨hzero, hT, hv⟩
  · rintro ⟨hzero, hT, hv⟩
    exact ⟨⟨hzero, hT⟩, hv⟩

/-- Membership in the closed parabolic cylinder. -/
@[simp] theorem mem_closedParabolicCylinder_iff {T t : ℝ} {y₀ v : Vec d} :
    (t, v) ∈ closedParabolicCylinder T y₀ ↔
      0 ≤ t ∧ t ≤ T ∧ v ∈ euclideanClosedBall y₀ 1 := by
  constructor
  · rintro ⟨⟨hzero, hT⟩, hv⟩
    exact ⟨hzero, hT, hv⟩
  · rintro ⟨hzero, hT, hv⟩
    exact ⟨⟨hzero, hT⟩, hv⟩

/-- Membership in the initial parabolic boundary face. -/
@[simp] theorem mem_initialParabolicBoundary_iff {t : ℝ} {y₀ v : Vec d} :
    (t, v) ∈ initialParabolicBoundary y₀ ↔
      t = 0 ∧ v ∈ euclideanClosedBall y₀ 1 := by
  simp [initialParabolicBoundary]

/-- Membership in the lateral parabolic boundary face. -/
@[simp] theorem mem_lateralParabolicBoundary_iff {T t : ℝ} {y₀ v : Vec d} :
    (t, v) ∈ lateralParabolicBoundary T y₀ ↔
      0 ≤ t ∧ t ≤ T ∧ v ∈ euclideanSphere y₀ 1 := by
  constructor
  · rintro ⟨⟨hzero, hT⟩, hv⟩
    exact ⟨hzero, hT, hv⟩
  · rintro ⟨hzero, hT, hv⟩
    exact ⟨⟨hzero, hT⟩, hv⟩

/-- Membership in the forward parabolic boundary. -/
@[simp] theorem mem_forwardParabolicBoundary_iff {T t : ℝ} {y₀ v : Vec d} :
    (t, v) ∈ forwardParabolicBoundary T y₀ ↔
      (t = 0 ∧ v ∈ euclideanClosedBall y₀ 1) ∨
        (0 ≤ t ∧ t ≤ T ∧ v ∈ euclideanSphere y₀ 1) := by
  simp [forwardParabolicBoundary]

/-- The analytic parabolic interior is measurable. -/
theorem measurableSet_parabolicInterior (T : ℝ) (y₀ : Vec d) :
    MeasurableSet (parabolicInterior T y₀) :=
  measurableSet_Ioo.prod (measurableSet_euclideanBall y₀ 1)

/-- The closed parabolic cylinder is compact. -/
theorem isCompact_closedParabolicCylinder (T : ℝ) (y₀ : Vec d) :
    IsCompact (closedParabolicCylinder T y₀) :=
  isCompact_Icc.prod (isCompact_euclideanClosedBall y₀ (by norm_num))

/-- The analytic interior is contained in the closed parabolic cylinder. -/
theorem parabolicInterior_subset_closedParabolicCylinder (T : ℝ)
    (y₀ : Vec d) :
    parabolicInterior T y₀ ⊆ closedParabolicCylinder T y₀ := by
  intro p hp
  rcases mem_parabolicInterior_iff.mp hp with ⟨hzero, hT, hv⟩
  exact mem_closedParabolicCylinder_iff.mpr
    ⟨hzero.le, hT.le, euclideanBall_subset_euclideanClosedBall y₀ 1 hv⟩

end

end HypoellipticAleksandrov.Parabolic
