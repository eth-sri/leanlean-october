module

public import OAI.NumberTheory.DirichletL.GaussSum.RamifiedTracePhase

@[expose] public noncomputable section

namespace OAI
open MulChar
open scoped Topology
open Finset
open scoped Classical

namespace ShortDraftLatticeCount

def q (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

theorem coordinate_squares (a b D : ℤ) (hD : 0 ≤ D)
    (h : a ^ 2 - a * b + b ^ 2 ≤ D) :
    a ^ 2 ≤ 2 * D ∧ b ^ 2 ≤ 2 * D := by
  constructor <;> nlinarith [sq_nonneg (a - 2 * b), sq_nonneg (2 * a - b)]

section
variable (S : Finset (ℤ × ℤ))

theorem finite_lattice_count (D R : ℕ)
    (hR : 2 * D < R ^ 2)
    (hS : ∀ x ∈ S, q x ≤ D) :
    S.card ≤ (2 * R + 1) ^ 2 := by
  let I := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hbox : S ⊆ I.product I := by
    intro x hx
    rcases x with ⟨a, b⟩
    obtain ⟨ha, hb⟩ := coordinate_squares a b D (by positivity) <| hS (a, b) hx
    have hR' : 2 * (D : ℤ) < (R : ℤ) ^ 2 := by exact_mod_cast hR
    have hRnonneg : (0 : ℤ) ≤ R := by positivity
    apply Finset.mem_product.mpr
    constructor <;> simp only [I, Finset.mem_Icc] <;> constructor <;>
      nlinarith [sq_nonneg (a - R),
      sq_nonneg (a + R), sq_nonneg (b - R), sq_nonneg (b + R)]
  have hI : I.card = 2 * R + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    rw [sub_neg_eq_add, show (R : ℤ) + 1 + (R : ℤ) = ((R + 1 + R : ℕ) : ℤ) by
      push_cast
      ring, Int.toNat_natCast]
    ring
  exact le_of_le_of_eq (Finset.card_le_card hbox) <| Eq.trans (Finset.card_product _ _) <| by rw [hI]; ring

theorem finite_lattice_count_linear (D : ℕ)
    (hS : ∀ x ∈ S, q x ≤ D) :
    S.card ≤ 64 * (D + 1) := by
  have hcount := finite_lattice_count S D (Nat.sqrt (2 * D) + 1) (by
    exact Nat.lt_succ_sqrt' _) hS
  have hsquare : (Nat.sqrt <| 2 * D) ^ 2 ≤ 2 * D := Nat.sqrt_le' _
  have hroot : Nat.sqrt (2 * D) ≤ 2 * D := Nat.sqrt_le_self _
  nlinarith

end

theorem actual_eisenstein_count
    (S : Finset ActualEisensteinCoordinates.O) (D : ℕ)
    (hS : ∀ x ∈ S, q (ActualEisensteinCoordinates.coords x) ≤ D) :
    S.card ≤ 64 * (D + 1) := by
  have hinj : Function.Injective ActualEisensteinCoordinates.coords := by
    intro x y hxy
    exact Eq.trans (ActualEisensteinCoordinates.eval_coords x).symm <| Eq.trans (by rw [hxy]) <| ActualEisensteinCoordinates.eval_coords y
  exact le_of_eq_of_le (Finset.card_image_of_injective S hinj).symm <| finite_lattice_count_linear _ D <| by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact hS x hx

end ShortDraftLatticeCount

namespace ActualEisensteinCubic

theorem A3_cubicChar_neg_one
    (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P) :
    cubicChar P hgood (-1 : O ⧸ P) = 1 := by
  let χ := cubicChar P hgood
  have hcube : χ (-1 : O ⧸ P) ^ 3 = 1 := by
    rw [← χ.pow_apply' <| by decide, cubicChar_pow_three P hgood]
    exact MulChar.one_apply isUnit_neg_one
  have hminus : (-1 : O ⧸ P) ^ 3 = -1 := by ring
  grind

end ActualEisensteinCubic

namespace ShortDraftLatticeCount
open ActualEisensteinCoordinates

theorem coords_eval (a b : ℤ) :
    coords (eval a b) = (a, b) := by
  have h := unique_coordinates <| eval_coords <| eval a b
  exact Prod.ext h.1 h.2

theorem qO_mul (x y : O) :
    q (coords <| x * y) = q (coords x) * q (coords y) := by
  have hxy : x * y = eval
      ((coords x).1 * (coords y).1 - (coords x).2 * (coords y).2)
      ((coords x).1 * (coords y).2 + (coords x).2 * (coords y).1 -
        (coords x).2 * (coords y).2) := Eq.trans (by rw [eval_coords, eval_coords])
      <| eval_mul _ _ _ _
  rw [hxy, coords_eval]
  apply ShortDraft.eisenstein_norm_mul

theorem qO_nonneg (x : O) : 0 ≤ q (coords x) := by
  apply ShortDraft.eisenstein_norm_nonneg

def qNat (x : O) : ℕ := q (coords x) |>.toNat

theorem qNat_mul (x y : O) : qNat (x * y) = qNat x * qNat y := by
  unfold qNat
  rw [qO_mul]
  exact Int.toNat_mul (qO_nonneg x) <| qO_nonneg y

end ShortDraftLatticeCount

end OAI
