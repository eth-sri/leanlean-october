module

public import Chazelle.Auto
public import Chazelle.Core.GranBD

/-!
# WP-F, part 18: the cost of granularity enforcement

The cost of the whole procedure is `κ D (K (⌈log₂ K⌉ + 1) + 1)` (`cost_total`): the
initialisation is linear in `K` (`A ≤ 2 K` arcs, `R = K + 1` regions) up to `K` binary searches
over the arcs, the worklist makes `O(D K)` steps of cost `O(D)`, and the construction and
decomposition of the result cost `O_D(K log K)`.
-/

namespace Chazelle.Core.Gran

@[expose] public section

variable {K A R D κB κD x y ℓ : ℕ}

/-- The cost of the main path (initialisation, worklist, output). -/
def costMain (K A R D : ℕ) : ℕ :=
  costInit K A R D + ((60 * D + 402) * (K + (D + 1) * K) + 2) + (21 * K + 7)

/-- The constant of the procedure. -/
def κGran (κB κD D : ℕ) : ℕ := 500000 * (D + 2) ^ 2 + κB + κD * (D + 1)

attribute [grind =] costMain κGran

section
variable (hA : A ≤ 2 * K)
include hA

theorem clog_two_le : Nat.clog 2 A ≤ Nat.clog 2 K + 1 := by
  apply Nat.clog_le_of_le_pow
  have := Nat.le_pow_clog (by norm_num : 1 < 2) K
  omega

theorem costInit_le (hR : R = K + 1) :
    costInit K A R D ≤ 100000 * (D * K + D + K + 1) + 10880 * (K * (Nat.clog 2 A + 1)) := by
  unfold costInit costA NFLoc.locCost
  rw [dmOf_oEnd]
  simp only [dmOf, Dm.cap]
  subst hR
  grind

end

theorem room_le (K A R D : ℕ) :
    (dmOf K A R D 0).oEnd + K * (2 * NFLoc.locCost 5100 A + 30) ≤ costInit K A R D := by
  grind

theorem costBD_mono (h : x ≤ y) : costBD κB κD D x ≤ costBD κB κD D y := by
  unfold costBD
  gcongr

theorem cost_total (hA : A ≤ 2 * K) (hR : R = K + 1) (hℓ : ℓ ≤ K) :
    4 + costMain K A R D + costBD κB κD D ℓ ≤
      κGran κB κD D * (K * (Nat.clog 2 K + 1) + 1) := by
  set X := K * (Nat.clog 2 K + 1) + 1 with hX
  have hY : K * (Nat.clog 2 A + 1) ≤ 2 * X := by
    have := clog_two_le hA
    have : K * (Nat.clog 2 A + 1) ≤ K * (Nat.clog 2 K + 2) := auto Nat.mul_le_mul_left
    grind
  have hℓX : ℓ * (Nat.clog 2 ℓ + 1) + 1 ≤ X := by
    have := Nat.mul_le_mul hℓ (Nat.add_le_add_right (Nat.clog_mono_right 2 hℓ) 1)
    omega
  have hI := costInit_le (D := D) hA hR
  have hB : costBD κB κD D ℓ ≤ 7 + (κB + κD * (D + 1)) * X := by
    unfold costBD
    have := Nat.mul_le_mul_left κB hℓX
    have := Nat.mul_le_mul_left (κD * (D + 1)) hℓX
    nlinarith
  unfold costMain κGran
  grind
