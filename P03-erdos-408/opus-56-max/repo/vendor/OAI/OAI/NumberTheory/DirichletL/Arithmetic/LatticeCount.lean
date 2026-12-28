module

public import OAI.NumberTheory.DirichletL.GaussSum.RamifiedTracePhase

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex

namespace ShortDraftLatticeCount

def q (x : ℤ × ℤ)  := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

theorem coordinate_squares (a b D : ℤ) (hD : 0 ≤ D)
    (h : a ^ 2 - a * b + b ^ 2 ≤ D) :
    a ^ 2 ≤ 2 * D ∧ b ^ 2 ≤ 2 * D := by
  constructor <;> nlinarith [sq_nonneg (a - 2 * b), sq_nonneg (2 * a - b)]

theorem finite_lattice_count (S : Finset (ℤ × ℤ)) (D R : ℕ)
    (hR : 2 * D < R ^ 2)
    (hS : ∀ x ∈ S, q x ≤ D) :
    S.card ≤ (2 * R + 1) ^ 2 := by
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hI : I.card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  calc
    S.card ≤ _ := Finset.card_le_card (show S ⊆ I.product I by
        intro x hx
        rcases x with ⟨a, b⟩
        obtain ⟨ha, hb⟩ := coordinate_squares a b D (by positivity) (hS (a, b) hx)
        apply Finset.mem_product.mpr
        constructor <;> simp only [I, Finset.mem_Icc] <;> constructor <;>
          nlinarith [sq_nonneg (a - R),
          sq_nonneg (a + R), sq_nonneg (b - R), sq_nonneg (b + R)])
    _ = _ := Finset.card_product _ _
    _ = _ := by grind

theorem actual_eisenstein_count
    (S : Finset ActualEisensteinCoordinates.O) (D : ℕ)
    (hS : ∀ x ∈ S, q (ActualEisensteinCoordinates.coords x) ≤ D) :
    S.card ≤ 64 * (D + 1) := by
  calc
    S.card = _ := (Finset.card_image_of_injective S (show Function.Injective ActualEisensteinCoordinates.coords by
        intro x y hxy
        calc
          x = _ :=
            (ActualEisensteinCoordinates.eval_coords x).symm
          _ = _ := by grind
          _ = y := ActualEisensteinCoordinates.eval_coords y)).symm
    _ ≤ _ := by
        have hcount := finite_lattice_count (Finset.image OAI.ActualEisensteinCoordinates.coords S) D _ (by exact Nat.lt_succ_sqrt' _) (by grind)
        have hsquare : Nat.sqrt (2 * D) ^ 2 ≤ 2 * D := Nat.sqrt_le' _
        nlinarith

end ShortDraftLatticeCount

namespace ActualEisensteinCubic

theorem A3_cubicChar_neg_one
    (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P) :
    cubicChar P hgood (-1) = 1 := by
  let χ := cubicChar P hgood
  calc
    χ _ = χ ((-1) ^ 3) := by ring
    _ = _ := by rw [map_pow]
    _ = 1 := by
        rw [← χ.pow_apply' (by decide), cubicChar_pow_three P hgood]
        exact MulChar.one_apply isUnit_neg_one

end ActualEisensteinCubic

namespace ShortDraftLatticeCount

open ActualEisensteinCoordinates

theorem coords_eval (a b) :
    coords (eval a b) = (a, b) := by
  have h := unique_coordinates (eval_coords (eval a b))
  grind

variable (x : O)

theorem qO_mul (y) :
    q (coords (x * y)) = q (coords x) * q (coords y) := by
  rw [show x * y = eval ((coords x).1 * (coords y).1 - (coords x).2 * (coords y).2) ((coords x).1 * (coords y).2 + (coords x).2 * (coords y).1 - (coords x).2 * (coords y).2) by
      calc
        _ = _ := by rw [eval_coords, eval_coords]
        _ = _ := eval_mul _ _ _ _, coords_eval]
  exact ShortDraft.eisenstein_norm_mul (coords x) (coords y)

theorem qO_nonneg : 0 ≤ q (coords x) := ShortDraft.eisenstein_norm_nonneg (coords x)

def qNat  := (q (coords x)).toNat

theorem qNat_mul (y) : qNat (x * y) = qNat x * qNat y := by
  unfold qNat
  rw [qO_mul]
  exact Int.toNat_mul (qO_nonneg x) (qO_nonneg y)
