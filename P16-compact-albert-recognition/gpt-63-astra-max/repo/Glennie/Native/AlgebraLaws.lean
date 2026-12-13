/- Native coordinate proofs. No Jordan or octonion laws are assumed. -/
module

public import Glennie.Native
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Glennie
noncomputable section

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

attribute [jordan_coord] jordan_d0 jordan_d1 jordan_d2 jordan_o01 jordan_o02 jordan_o12
attribute [oct_coord] octDot_coordinates octMul octConj octNormSq Quaternion.normSq_def'

theorem octMul_self_conj (x : Octonion) :
    octMul x (octConj x) = octScalar (octNormSq x) := by
  simp [octMul,octConj,octNormSq,octScalar,Quaternion.self_mul_star,Quaternion.star_mul_self]

theorem octMul_conj_self (x : Octonion) :
    octMul (octConj x) x = octScalar (octNormSq x) := by
  simpa [octConj,octNormSq] using octMul_self_conj (octConj x)

theorem octScalar_smul (r s : ℝ) : r • octScalar s = octScalar (r*s) := by oct_ring

theorem octNormSq_mul (x y : Octonion) :
    octNormSq (octMul x y) = octNormSq x * octNormSq y := by oct_ring

theorem octMul_right_alternative (x y : Octonion) :
    octMul (octMul x y) y = octMul x (octMul y y) := by oct_ring

set_option maxHeartbeats 8000000 in
theorem octMul_moufang (x y z : Octonion) :
    octMul (octMul x y) (octMul z x) = octMul (octMul x (octMul y z)) x := by oct_ring

theorem jordan_add_left (x y z : Albert) : jordan (x+y) z = jordan x z + jordan y z := by
  ext <;> simp [jordan_coord,oct_coord,smul_eq_mul] <;> ring

theorem jordan_add_right (x y z : Albert) : jordan x (y+z) = jordan x y + jordan x z := by
  rw [jordan_comm, jordan_add_left, jordan_comm y x, jordan_comm z x]

theorem jordan_smul_left (r : ℝ) (x y : Albert) :
    jordan (r • x) y = r • jordan x y := by
  ext <;> simp [jordan_coord,oct_coord,smul_eq_mul] <;> ring

theorem jordan_smul_right (r : ℝ) (x y : Albert) :
    jordan x (r • y) = r • jordan x y := by
  rw [jordan_comm, jordan_smul_left, jordan_comm]

@[simp] theorem jordan_neg_left (x y : Albert) : jordan (-x) y = -jordan x y := by
  simpa using jordan_smul_left (-1 : ℝ) x y

@[simp] theorem jordan_neg_right (x y : Albert) : jordan x (-y) = -jordan x y := by
  simpa using jordan_smul_right (-1 : ℝ) x y

theorem jordan_sub_left (x y z : Albert) : jordan (x-y) z = jordan x z-jordan y z := by
  simp [sub_eq_add_neg, jordan_add_left]

theorem jordan_sub_right (x y z : Albert) : jordan x (y-z) = jordan x y-jordan x z := by
  simp [sub_eq_add_neg, jordan_add_right]

@[simp] theorem jordan_unit_left (x : Albert) : jordan 1 x = x := by
  apply Albert.ext
  all_goals norm_num [jordan_coord, unit, oct_coord, smul_eq_mul,
    Prod.mk_zero_zero, smul_smul]

@[simp] theorem jordan_unit_right (x : Albert) : jordan x 1 = x := by
  rw [jordan_comm, jordan_unit_left]

@[simp] theorem jordan_zero_left (x : Albert) : jordan 0 x = 0 := by
  simpa using jordan_smul_left (0 : ℝ) x x

@[simp] theorem jordan_zero_right (x : Albert) : jordan x 0 = 0 := by
  rw [jordan_comm, jordan_zero_left]

theorem inner_add_left (x y z : Albert) : inner (x+y) z = inner x z+inner y z := by
  simp [inner_coordinates, octDot_coordinates]
  ring

theorem inner_add_right (x y z : Albert) : inner x (y+z) = inner x y+inner x z := by
  rw [inner_comm, inner_add_left, inner_comm x y, inner_comm x z]

theorem inner_smul_left (r : ℝ) (x y : Albert) : inner (r • x) y = r * inner x y := by
  simp [inner_coordinates, octDot_coordinates, smul_eq_mul]
  ring

theorem inner_smul_right (r : ℝ) (x y : Albert) : inner x (r • y) = r * inner x y := by
  rw [inner_comm, inner_smul_left, inner_comm x y]

@[simp] theorem inner_neg_left (x y : Albert) : inner (-x) y = -inner x y := by
  simpa using inner_smul_left (-1 : ℝ) x y

@[simp] theorem inner_neg_right (x y : Albert) : inner x (-y) = -inner x y := by
  simpa using inner_smul_right (-1 : ℝ) x y

theorem inner_sub_left (x y z : Albert) : inner (x-y) z = inner x z-inner y z := by
  simp [sub_eq_add_neg, inner_add_left]

theorem inner_sub_right (x y z : Albert) : inner x (y-z) = inner x y-inner x z := by
  simp [sub_eq_add_neg, inner_add_right]

theorem inner_jordan_associative (x y z : Albert) :
    inner (jordan x y) z = inner x (jordan y z) := by
  simp [inner_coordinates, jordan_coord, oct_coord, smul_eq_mul]
  ring

def jordanLinear : Albert →ₗ[ℝ] Albert →ₗ[ℝ] Albert :=
  LinearMap.mk₂ ℝ jordan jordan_add_left jordan_smul_left jordan_add_right jordan_smul_right

@[simp] theorem inner_unit_right (x : Albert) : inner x 1 = trace x := by simp [inner]

/-- The cross term in the quadratic base variable of U. -/
def crossU (x y z : Albert) : Albert :=
  (2 : ℝ) • (jordan x (jordan y z) + jordan y (jordan x z) -
    jordan (jordan x y) z)

theorem phi_swap_first_two (x y z : Albert) : phi y x z = -phi x y z := by
  rw [phi, phi, jordan_comm y x, inner_sub_left, inner_sub_left]
  ring

namespace Compact.OperationalPhi
theorem jordan_pairing_selfadjoint (x a b : Albert) :
    inner a (jordan x b) = inner (jordan x a) b := by
  rw [← inner_jordan_associative, jordan_comm a x]

/-- Self-adjointness is derived from the native associative pairing. -/
theorem U_pairing_selfadjoint (x a b : Albert) :
    inner a (U x b) = inner (U x a) b := by
  simp only [U, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, jordan_pairing_selfadjoint]

end Compact.OperationalPhi

namespace Frame
variable {p : Fin 3 → Albert} (h : Frame p)
include h

theorem encoder_trace : trace (encoder p) = 0 := by simp [encoder,h.trace_one]

theorem square : jordan (encoder p) (encoder p) = p 2 + p 0 := by
  simp [encoder,jordan_sub_left,jordan_sub_right,h.idempotent,
    h.orthogonal 2 0 (by decide), h.orthogonal 0 2 (by decide)]

theorem encoder_norm : inner (encoder p) (encoder p) = 2 := by
  norm_num [inner, h.square, h.trace_one]

theorem cubic : inner (encoder p) (jordan (encoder p) (encoder p)) = 0 := by
  rw [h.square]
  simp [inner,encoder,jordan_sub_left,jordan_add_right,h.idempotent,h.trace_one,
    show trace (-p 0) = -trace (p 0) from map_neg nativeTraceLinear (p 0),
    h.orthogonal 2 0 (by decide),h.orthogonal 0 2 (by decide)]
end Frame

theorem ledger_cyclic (p q r : Fin 3 → Albert) (i j k : Fin 3) :
    ledger p q r i j k = ledger q r p j k i :=
  (inner_jordan_associative _ _ _).trans (inner_comm _ _)

theorem pair_sum {q : Fin 3 → Albert} (hq : q 0 + q 1 + q 2 = 1) (x) :
    inner x (q 0) + inner x (q 1) + inner x (q 2) = trace x := by
  rw [← inner_add_right, ← inner_add_right, hq, inner, jordan_unit_right]

end
end Glennie
