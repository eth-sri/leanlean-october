module

public import HypoellipticAleksandrov.Measure.VaryingCenterIntervalUnion
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Coordinate geometry for the parabolic Harnack argument

The Krylov--Safonov boxes in this file use coordinate cubes.  In particular,
they are not the metric balls inherited by `PDE.Vec d`.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open MeasureTheory Set
open scoped ENNReal

section
variable {d : ℕ}

/-- The open coordinate cube of radius `r` about `v₀`. -/
def velocityCube (v₀ : PDE.Vec d) (r : ℝ) : Set (PDE.Vec d) :=
  {v | ∀ i : Fin d, |v i - v₀ i| < r}

/-- The closed coordinate cube of radius `r` about `v₀`. -/
def velocityClosedCube (v₀ : PDE.Vec d) (r : ℝ) : Set (PDE.Vec d) :=
  {v | ∀ i : Fin d, |v i - v₀ i| ≤ r}

/-- The forward parabolic coordinate box of height `vartheta * r^2`. -/
def parabolicBox (vartheta r t₀ : ℝ) (v₀ : PDE.Vec d) :
    Set (TimeVelocity d) :=
  Ioo t₀ (t₀ + vartheta * r ^ 2) ×ˢ velocityCube v₀ r

/-- The compact closed counterpart of `parabolicBox`. -/
def parabolicClosedBox (vartheta r t₀ : ℝ) (v₀ : PDE.Vec d) :
    Set (TimeVelocity d) :=
  Icc t₀ (t₀ + vartheta * r ^ 2) ×ˢ velocityClosedCube v₀ r

/-- The affine map implementing parabolic translation and scaling. -/
def parabolicAffine (t₀ : ℝ) (v₀ : PDE.Vec d) (r : ℝ) :
    TimeVelocity d → TimeVelocity d :=
  fun z => (t₀ + r ^ 2 * z.1, v₀ + r • z.2)

@[simp] theorem mem_velocityCube_iff {v v₀} {r} :
    v ∈ velocityCube v₀ r ↔ ∀ i : Fin d, |v i - v₀ i| < r :=
  Iff.rfl

@[simp] theorem mem_velocityClosedCube_iff {v v₀} {r} :
    v ∈ velocityClosedCube v₀ r ↔ ∀ i : Fin d, |v i - v₀ i| ≤ r :=
  Iff.rfl

section
variable {vartheta r t₀ t : ℝ} {v₀ v : PDE.Vec d}

@[simp] theorem mem_parabolicBox_iff :
    (t, v) ∈ parabolicBox vartheta r t₀ v₀ ↔
      t₀ < t ∧ t < t₀ + vartheta * r ^ 2 ∧ v ∈ velocityCube v₀ r := by
  constructor
  · rintro ⟨⟨ht₀, ht⟩, hv⟩
    exact ⟨ht₀, ht, hv⟩
  · rintro ⟨ht₀, ht, hv⟩
    exact ⟨⟨ht₀, ht⟩, hv⟩

@[simp] theorem mem_parabolicClosedBox_iff :
    (t, v) ∈ parabolicClosedBox vartheta r t₀ v₀ ↔
      t₀ ≤ t ∧ t ≤ t₀ + vartheta * r ^ 2 ∧ v ∈ velocityClosedCube v₀ r := by
  constructor
  · rintro ⟨⟨ht₀, ht⟩, hv⟩
    exact ⟨ht₀, ht, hv⟩
  · rintro ⟨ht₀, ht, hv⟩
    exact ⟨⟨ht₀, ht⟩, hv⟩

end

section
variable (v₀ : PDE.Vec d)

/-- The coordinate presentation of an open cube as a finite product of intervals. -/
theorem velocityCube_eq_pi r :
    velocityCube v₀ r =
      Set.univ.pi fun i => Ioo (v₀ i - r) (v₀ i + r) := by
  ext v
  constructor
  · intro hv i _
    rw [mem_Ioo]
    rcases abs_lt.mp (hv i) with ⟨hleft, hright⟩
    constructor <;> linarith
  · intro hv i
    rcases hv i trivial with ⟨hleft, hright⟩
    exact abs_lt.mpr (by constructor <;> linarith)

/-- The coordinate presentation of a closed cube as a finite product of intervals. -/
theorem velocityClosedCube_eq_pi r :
    velocityClosedCube v₀ r =
      Set.univ.pi fun i => Icc (v₀ i - r) (v₀ i + r) := by
  ext v
  constructor
  · intro hv i _
    rw [mem_Icc]
    rcases abs_le.mp (hv i) with ⟨hleft, hright⟩
    constructor <;> linarith
  · intro hv i
    rcases hv i trivial with ⟨hleft, hright⟩
    exact abs_le.mpr (by constructor <;> linarith)

end

/-- A positive-radius forward coordinate box has the expected literal closed-box closure. -/
theorem closure_parabolicBox_of_pos {vartheta r t0}
    {v0 : PDE.Vec d} (hvartheta : 0 < vartheta) (hr : 0 < r) :
    closure (parabolicBox vartheta r t0 v0) =
      parabolicClosedBox vartheta r t0 v0 := by
  unfold parabolicBox parabolicClosedBox
  rw [closure_prod_eq,
    closure_Ioo (by nlinarith [mul_pos hvartheta (sq_pos_of_pos hr)])]
  congr 1
  rw [velocityCube_eq_pi, closure_pi_set, velocityClosedCube_eq_pi]
  exact Set.pi_congr rfl fun i _ => closure_Ioo (by nlinarith [hr])

section
variable (v₀ : PDE.Vec d)

/-- Open coordinate cubes are open in the native finite-product topology. -/
theorem isOpen_velocityCube r :
    IsOpen (velocityCube v₀ r) := by
  rw [velocityCube_eq_pi]
  have hpi : Set.univ.pi (fun i => Ioo (v₀ i - r) (v₀ i + r)) =
      ⋂ i ∈ (Finset.univ : Finset (Fin d)),
        (· i) ⁻¹' Ioo (v₀ i - r) (v₀ i + r) := by
    ext v
    simp
  rw [hpi]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_Ioo.preimage (continuous_apply i)

/-- Open coordinate cubes are measurable. -/
theorem measurableSet_velocityCube r :
    MeasurableSet (velocityCube v₀ r) :=
  (isOpen_velocityCube v₀ r).measurableSet

/-- Closed coordinate cubes are compact. -/
theorem isCompact_velocityClosedCube r :
    IsCompact (velocityClosedCube v₀ r) := by
  rw [velocityClosedCube_eq_pi]
  exact isCompact_univ_pi fun i => isCompact_Icc

end

section
variable (vartheta r t₀ : ℝ) (v₀ : PDE.Vec d)

/-- Forward coordinate boxes are open. -/
theorem isOpen_parabolicBox :
    IsOpen (parabolicBox vartheta r t₀ v₀) :=
  isOpen_Ioo.prod (isOpen_velocityCube v₀ r)

/-- Forward coordinate boxes are measurable. -/
theorem measurableSet_parabolicBox :
    MeasurableSet (parabolicBox vartheta r t₀ v₀) :=
  measurableSet_Ioo.prod (measurableSet_velocityCube v₀ r)

/-- Closed coordinate boxes are compact. -/
theorem isCompact_parabolicClosedBox :
    IsCompact (parabolicClosedBox vartheta r t₀ v₀) :=
  isCompact_Icc.prod (isCompact_velocityClosedCube v₀ r)

end

/-- The open cube has the coordinate volume `(2 * r)^d` for nonnegative radii. -/
theorem volume_velocityCube_toReal {v₀ : PDE.Vec d} {r} (hr : 0 ≤ r) :
    (volume (velocityCube v₀ r)).toReal = (2 * r) ^ d := by
  rw [velocityCube_eq_pi, Real.volume_pi_Ioo_toReal]
  · simp [Finset.prod_const, two_mul]
  · intro i
    linarith

end

section
variable {d : ℕ}

section
variable {vartheta r t₀ : ℝ} {v₀ : PDE.Vec d} (hvartheta : 0 ≤ vartheta) (hr : 0 ≤ r)
include hvartheta hr

/-- Product volume of a forward coordinate box. -/
theorem volume_parabolicBox_toReal :
    (volume (parabolicBox vartheta r t₀ v₀)).toReal =
      (vartheta * r ^ 2) * (2 * r) ^ d := by
  rw [parabolicBox, Measure.volume_eq_prod]
  rw [MeasureTheory.Measure.prod_prod]
  rw [ENNReal.toReal_mul]
  rw [(show (volume (Ioo t₀ (t₀ + vartheta * r ^ 2))).toReal = vartheta * r ^ 2 from by
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal]
      · ring
      · nlinarith [mul_nonneg hvartheta (sq_nonneg r)]),
    volume_velocityCube_toReal hr]

/-- The forward-box volume displays the parabolic scaling factor `r^(d + 2)`. -/
theorem volume_parabolicBox_toReal_eq_parabolicScaling :
    (volume (parabolicBox vartheta r t₀ v₀)).toReal =
      (vartheta * 2 ^ d) * r ^ (d + 2) := by
  rw [volume_parabolicBox_toReal hvartheta hr]
  ring

end

/-- A round Euclidean ball is contained in the coordinate cube of the same radius. -/
theorem euclideanBall_subset_velocityCube {v₀ : PDE.Vec d} {r}
    (hr : 0 < r) :
    PDE.euclideanBall v₀ r ⊆ velocityCube v₀ r := fun v hv i => abs_lt_of_sq_lt_sq ((PDE.sq_apply_le_vecNormSq (v - v₀) i).trans_lt hv) hr.le

/-- The affine scaling map pulls a translated box back to the reference box. -/
theorem mem_parabolicAffine_preimage_parabolicBox_iff
    {vartheta r t₀ t} {v₀ v : PDE.Vec d} (hr : 0 < r) :
    parabolicAffine t₀ v₀ r (t, v) ∈ parabolicBox vartheta r t₀ v₀ ↔
      (t, v) ∈ parabolicBox vartheta 1 0 0 := by
  have hrsq := sq_pos_of_pos hr
  have hspace : v₀ + r • v ∈ velocityCube v₀ r ↔
      v ∈ velocityCube 0 1 := by
    constructor
    · intro hv i
      have hi := hv i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr] at hi
      exact lt_of_mul_lt_mul_left (by simpa using hi) hr.le
    · intro hv i
      have hi := hv i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
      simpa using mul_lt_mul_of_pos_left hi hr
  rw [mem_parabolicBox_iff, mem_parabolicBox_iff]
  simp only [parabolicAffine]
  norm_num only [zero_add, one_pow]
  rw [hspace]
  constructor <;> rintro ⟨hleft, hright, hv⟩ <;>
    refine ⟨?_, ?_, hv⟩ <;> nlinarith

/-- The affine map sends every reference-box point into its translated box. -/
theorem mapsTo_parabolicAffine_parabolicBox {vartheta r t₀}
    {v₀ : PDE.Vec d} (hr : 0 < r) :
    Set.MapsTo (parabolicAffine t₀ v₀ r) (parabolicBox vartheta 1 0 0)
      (parabolicBox vartheta r t₀ v₀) := fun z hz => (mem_parabolicAffine_preimage_parabolicBox_iff hr).mpr hz

/-- Parabolic affine scaling is injective for positive radii. -/
theorem parabolicAffine_injective {t₀ r} {v₀ : PDE.Vec d}
    (hr : 0 < r) : Function.Injective (parabolicAffine t₀ v₀ r) := by
  intro z w hzw
  have hrsq := sq_pos_of_pos hr
  refine Prod.ext ?_ (by
    ext i
    have hi := congrFun (congrArg Prod.snd hzw) i
    dsimp [parabolicAffine] at hi
    nlinarith)
  have := congrArg Prod.fst hzw
  dsimp [parabolicAffine] at this
  nlinarith

end

/-!
# Fixed finite-chain geometry for parabolic Harnack

This module contains only the geometry of the square-root-free finite chain
from `(1, 0)` to `(4, z)`.  The velocity work boxes remain coordinate cubes,
while their containment is proved in the explicit Euclidean ball geometry.
-/

/-- A closed coordinate cube controls the explicit squared Euclidean distance. -/
theorem vecNormSq_sub_le_natCast_mul_sq_of_mem_velocityClosedCube
    {d} {v v0 : PDE.Vec d} {r}
    (hv : v ∈ velocityClosedCube v0 r) :
    PDE.vecNormSq (v - v0) ≤ d * r ^ 2 := by
  rw [PDE.vecNormSq_eq_sum_sq]
  calc
    ∑ i, (v - v0) i ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := by
      apply Finset.sum_le_sum
      intro i _hi
      simpa using
        (sq_le_sq₀ (abs_nonneg (v i - v0 i)) (le_trans (abs_nonneg (v i - v0 i)) (hv i))).mpr (hv i)
    _ = d * r ^ 2 := by simp

end HypoellipticAleksandrov.Parabolic
