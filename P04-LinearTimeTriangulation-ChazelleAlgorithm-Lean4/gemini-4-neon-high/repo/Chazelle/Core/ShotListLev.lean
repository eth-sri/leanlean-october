module

public import Chazelle.Core.ShotListRun
public import Chazelle.Core.SpecMerge

/-!
# Shooting at a list of arcs with holes, part 7: the cutting recursion

`levF sh R f ℓ` cuts the arc of level `ℓ` by the hole `ℓ` (if present) and runs level `ℓ + 1` on
each piece; level `3` (`f = 0`) is the leaf.  The pieces reached are `levLeaves` (the program's
recursion, read in the registers), and `lev_exec` proves by induction on `f` that the running
minimum extends to their union (`pcSet`).
-/

namespace Chazelle.Core

namespace ShotList

open Machine Machine.Stmt Programs SignK SweepPrim
open Chazelle.Chain (sideInArc)

@[expose] public section

/-! ## The program -/

/-- Move the second piece of level `ℓ` into the arc registers of level `ℓ + 1`. -/
def copy2List (R ℓ : ℕ) : List (ℕ × ℕ) := [(rL R ℓ + 10, rL R ℓ + 4), (rL R ℓ + 11, rL R ℓ + 5),
  (rL R ℓ + 12, rL R ℓ + 6), (rL R ℓ + 13, rL R ℓ + 7)]

/-! ## The pieces -/

/-- The points of a list of pieces. -/
def pcSet (M : Model) (Q : Polygon) (L : List (WPos × WPos)) : Set Point :=
  ⋃ p ∈ L, M.arcSet (M.key Q p.1) (M.key Q p.2)

theorem pcSet_nil (M : Model) (Q : Polygon) : pcSet M Q [] = ∅ := by simp [pcSet]

theorem pcSet_single (M : Model) (Q : Polygon) (p : WPos × WPos) :
    pcSet M Q [p] = M.arcSet (M.key Q p.1) (M.key Q p.2) := by simp [pcSet]

theorem pcSet_append (M : Model) (Q : Polygon) (L L' : List (WPos × WPos)) :
    pcSet M Q (L ++ L') = pcSet M Q L ∪ pcSet M Q L' := by
  ext x; simp [pcSet, or_and_right, exists_or]

/-- **The pieces reached by the recursion** from level `ℓ` (`f` levels), with the holes read in
the registers of `c`. -/
noncomputable def levLeaves (M : Model) (Q : Polygon) (c : Config) (R : ℕ) :
    ℕ → ℕ → WPos × WPos → List (WPos × WPos)
  | 0, _, q => [q]
  | f + 1, ℓ, q => (levPieces M Q (c.nreg (R + 30 + ℓ) < c.nreg (R + 9)) q.1 q.2
      (c.nreg (R + 10 + 2 * ℓ)) (c.nreg (R + 11 + 2 * ℓ))).flatMap (levLeaves M Q c R f (ℓ + 1))

/-- `levLeaves` reads only the hole registers and the level constants. -/
theorem levLeaves_congr (M : Model) (Q : Polygon) {c c' : Config} {R : ℕ}
    (h : ∀ i, (9 ≤ i ∧ i ≤ 15) ∨ (30 ≤ i ∧ i ≤ 33) → c'.nreg (R + i) = c.nreg (R + i)) :
    ∀ f ℓ, f + ℓ ≤ 3 → ∀ q, levLeaves M Q c' R f ℓ q = levLeaves M Q c R f ℓ q
  | 0, _, _, _ => rfl
  | f + 1, ℓ, hf, q => by
    simp only [levLeaves]
    have e1 : c'.nreg (R + 30 + ℓ) = c.nreg (R + 30 + ℓ) := by
      rw [show R + 30 + ℓ = R + (30 + ℓ) by omega]; exact h _ (Or.inr (by omega))
    have e2 := h 9 (Or.inl (by omega))
    have e3 : c'.nreg (R + 10 + 2 * ℓ) = c.nreg (R + 10 + 2 * ℓ) :=
      by rw [show R + 10 + 2 * ℓ = R + (10 + 2 * ℓ) by omega]; exact h _ (Or.inl (by omega))
    have e4 : c'.nreg (R + 11 + 2 * ℓ) = c.nreg (R + 11 + 2 * ℓ) :=
      by rw [show R + 11 + 2 * ℓ = R + (11 + 2 * ℓ) by omega]; exact h _ (Or.inl (by omega))
    simp [e1, e2, e3, e4]
    congr 1
    funext p
    exact levLeaves_congr M Q h f (ℓ + 1) (by omega) p

/-! ## Pieces with good ends -/

/-- **A piece with good ends**: normalised, in range, and each a vertex or an inner point. -/
def PieceOK (M : Model) (Q : Polygon) (n : ℕ) (p : WPos × WPos) : Prop :=
  NormPos M Q n p.1 ∧ NormPos M Q n p.2 ∧ p.1.edge < M.W.n ∧ p.2.edge < M.W.n ∧
    (p.1.hgt = 0 ∨ M.InnerPt (M.pos Q p.1)) ∧ (p.2.hgt = 0 ∨ M.InnerPt (M.pos Q p.2))

/-- The ends of a piece of `levPieces` are ends of the arc or hole vertices. -/
theorem levPieces_ends {M : Model} {Q : Polygon} {hp : Prop} [Decidable hp] {a b : WPos}
    {x y : ℕ} {p : WPos × WPos} (h : p ∈ levPieces M Q hp a b x y) :
    (p.1 = a ∨ p.1 = b ∨ p.1 = ⟨x, 0⟩ ∨ p.1 = ⟨y, 0⟩) ∧
      (p.2 = a ∨ p.2 = b ∨ p.2 = ⟨x, 0⟩ ∨ p.2 = ⟨y, 0⟩) := by
  unfold levPieces at h
  split_ifs at h
  · obtain ⟨u, v⟩ := p
    rcases cut1_cases (M.key Q) a b ⟨x, 0⟩ ⟨y, 0⟩ h with
      ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ |
      ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, -, rfl, rfl⟩ | ⟨-, -, -, rfl, rfl⟩ <;> simp
  · simp_all

/-- **Good ends are preserved by cutting.** -/
theorem pieceOK_levPieces {M : Model} {Q : Polygon} {n : ℕ} {hp : Prop} [Decidable hp]
    {a b : WPos} {x y : ℕ} (hab : PieceOK M Q n (a, b)) (hx : x < M.W.n) (hy : y < M.W.n)
    {p : WPos × WPos} (h : p ∈ levPieces M Q hp a b x y) : PieceOK M Q n p := by
  obtain ⟨na, nb, ea, eb, ia, ib⟩ := hab
  have good : ∀ u : WPos, (u = a ∨ u = b ∨ u = ⟨x, 0⟩ ∨ u = ⟨y, 0⟩) →
      NormPos M Q n u ∧ u.edge < M.W.n ∧ (u.hgt = 0 ∨ M.InnerPt (M.pos Q u)) := by
    rintro u (rfl | rfl | rfl | rfl)
    · simp_all
    · simp_all
    · exact ⟨normPos_vtx M Q n x, hx, Or.inl rfl⟩
    · exact ⟨normPos_vtx M Q n y, hy, Or.inl rfl⟩
  obtain ⟨h1, h2⟩ := levPieces_ends h
  obtain ⟨g1, g1e, g1i⟩ := good _ h1
  obtain ⟨g2, g2e, g2i⟩ := good _ h2
  exact ⟨g1, g2, g1e, g2e, g1i, g2i⟩

/-! ## The recursion on the RAM -/

/-- The registers of the caller's block written from level `ℓ` on. -/
def WrLev (R ℓ : ℕ) (r : ℕ) : Prop := (R + 20 ≤ r ∧ r < R + 28) ∨ (rL R ℓ + 4 ≤ r ∧ r < R + 300)

theorem rL_succ (R ℓ : ℕ) : rL R (ℓ + 1) = rL R ℓ + 10 := by unfold rL; ring

end

end ShotList

end Chazelle.Core
