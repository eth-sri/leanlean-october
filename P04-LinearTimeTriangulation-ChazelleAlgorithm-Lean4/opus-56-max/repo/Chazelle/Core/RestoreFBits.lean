module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFEnd

/-!
# WP-E, the search on the RAM (`FindOK`), part 11: bit logic

Bits in registers (`BitIs`): `side3 r i j k` (`r := if [i] then [j] ∧ [k] else [j] ∨ [k]`, the
cyclic interval test from three comparisons), `eqor r i j` (`r := [r] ∨ (¬[i] ∧ ¬[j])`, adding
the equality case), `xnorR r i j` (`r := ([i] ↔ [j])`), `andR r i j` (`r := [i] ∧ [j]`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim
open Chazelle.Chain (sideInArc)

variable {B : Finset ℕ} {r i j k : ℕ} {p q s : Prop}

variable {E : FEnv} {c₀ c : Config}

theorem sideInArc_iff' (a b x : ℝ) :
    sideInArc a b x ↔ (a < b ∧ (a < x ∧ x < b)) ∨ (¬ a < b ∧ (a < x ∨ x < b)) := by
  grind [sideInArc]

/-- `r := if [i] then [j] ∧ [k] else [j] ∨ [k]`. -/
def side3 (r i j k : ℕ) : Stmt :=
  Stmt.block [.constN r 0] ;;
    .ifLtN 81011 i (.ifLtN 81011 j (.ifLtN 81011 k (Stmt.block [.constN r 1]) .skip) .skip)
      (.ifLtN 81011 j (Stmt.block [.constN r 1])
        (.ifLtN 81011 k (Stmt.block [.constN r 1]) .skip))

/-- A bit routine's frame. -/
def BitFr (r : ℕ) (c c' : Config) : Prop := ∀ q, q ≠ r → c'.nreg q = c.nreg q

theorem k0_of (hE : FGood E c₀) (hI : FInv E.W c₀ c) : c.nreg 81011 = 0 := by
  rw [auto hI.hin, hE.k0]

set_option hygiene false

local macro "refine_seq_4" : tactic => `(tactic| (
    refine (FRS.seq (K₂ := 5) (setR_fs hB hI hr (Nat.zero_le _)) fun c₁ hI₁ _ ⟨v₁, f₁⟩ => ?_).mono
      (by omega) fun _ h => h
    have k0 := k0_of hE hI₁
    have bi : BitIs c₁ i p := auto hi.of_eq
    have bj : BitIs c₁ j q := auto hj.of_eq
    have b1 : ∀ {x : ℕ} {P : Prop}, BitIs c₁ x P → (c₁.nreg 81011 < c₁.nreg x ↔ P) :=
      by grind [BitIs]))

local macro "by_cases_a2" : tactic => `(tactic| (
    by_cases a2 : c₁.nreg 81011 < c₁.nreg j))

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c) (hr : SReg r)
include hE hB hI hr

theorem side3_fs
    (hri : r ≠ i) (hrj : r ≠ j) (hrk : r ≠ k) (_hr11 : r ≠ 81011)
 (hi : BitIs c i p) (hj : BitIs c j q) (hk : BitIs c k s) :
    FRS B E.P E.W c₀ (side3 r i j k) c 8 (fun c' =>
      BitIs c' r ((p ∧ (q ∧ s)) ∨ (¬ p ∧ (q ∨ s))) ∧ BitFr r c c') := by
  refine (FRS.seq (K₂ := 7) (setR_fs hB hI hr (Nat.zero_le _)) fun c₁ hI₁ _ ⟨v₁, f₁⟩ => ?_).mono
    (by omega) fun _ h => h
  have k0 := k0_of hE hI₁
  have bi : BitIs c₁ i p := auto hi.of_eq
  have bj : BitIs c₁ j q := auto hj.of_eq
  have bk : BitIs c₁ k s := auto hk.of_eq
  have nil : ¬ ((p ∧ (q ∧ s)) ∨ (¬ p ∧ (q ∨ s))) →
      FRS B E.P E.W c₀ .skip c₁ 0 (fun c' => BitIs c' r ((p ∧ (q ∧ s)) ∨ (¬ p ∧ (q ∨ s))) ∧
        BitFr r c c') := fun hn => FRS.skip hI₁ ⟨BitIs.const_zero v₁ hn, f₁⟩
  have one : ((p ∧ (q ∧ s)) ∨ (¬ p ∧ (q ∨ s))) →
      FRS B E.P E.W c₀ (Stmt.block [.constN r 1]) c₁ 1 (fun c' =>
        BitIs c' r ((p ∧ (q ∧ s)) ∨ (¬ p ∧ (q ∨ s))) ∧ BitFr r c c') := fun hy =>
    (setR_fs hB hI₁ hr (by have := hE.hWh; grind)).mono le_rfl (by grind [BitIs, BitFr])
  have b1 : ∀ {x : ℕ} {P : Prop}, BitIs c₁ x P → (c₁.nreg 81011 < c₁.nreg x ↔ P) :=
    by grind [BitIs]
  by_cases a1 : c₁.nreg 81011 < c₁.nreg i
  · have hp := (b1 bi).1 a1
    refine_ifT_2
    by_cases_a2
    · refine (FRS.ifT a2 ?_).mono (K := 5) (by omega) fun _ h => h
      by_cases a3 : c₁.nreg 81011 < c₁.nreg k
      · exact auto (FRS.ifT a3 (one (Or.inl ⟨hp, (b1 bj).1 a2, (b1 bk).1 a3⟩))).mono
      · exact auto (FRS.ifF a3 (nil fun h => by
          rcases h with h | h
          · exact a3 ((b1 bk).2 h.2.2)
          · exact h.1 hp)).mono
    · exact auto (FRS.ifF a2 (nil fun h => by
        rcases h with h | h
        · exact a2 ((b1 bj).2 h.2.1)
        · exact h.1 hp)).mono
  · have hp : ¬ p := by grind
    refine_ifF_2
    by_cases_a2
    · exact auto (FRS.ifT a2 (one (Or.inr ⟨hp, Or.inl ((b1 bj).1 a2)⟩))).mono _
        fun _ h => h
    refine_ifF_5
    by_cases a3 : c₁.nreg 81011 < c₁.nreg k
    · exact auto (FRS.ifT a3 (one (Or.inr ⟨hp, Or.inr ((b1 bk).1 a3)⟩))).mono
    · exact auto (FRS.ifF a3 (nil fun h => by
        rcases h with h | ⟨-, h | h⟩
        · exact hp h.1
        · exact a2 ((b1 bj).2 h)
        · exact a3 ((b1 bk).2 h))).mono

/-- `r := [r] ∨ (¬[i] ∧ ¬[j])`. -/
def eqor (r i j : ℕ) : Stmt := .ifLtN 81011 i .skip (.ifLtN 81011 j .skip (Stmt.block [.constN r 1]))

theorem eqor_fs
    (hrr : BitIs c r s) (hi : BitIs c i p)
    (hj : BitIs c j q) :
    FRS B E.P E.W c₀ (eqor r i j) c 5 (fun c' => BitIs c' r (s ∨ (¬ p ∧ ¬ q)) ∧ BitFr r c c') := by
  have k0 := k0_of hE hI
  have b1 : ∀ {x : ℕ} {P : Prop}, BitIs c x P → (c.nreg 81011 < c.nreg x ↔ P) :=
    by grind [BitIs]
  by_cases a1 : c.nreg 81011 < c.nreg i
  · exact auto (FRS.ifT a1 (FRS.skip (K := 0) hI ⟨hrr.congr ⟨Or.inl, fun h => h.resolve_right
      fun h' => h'.1 ((b1 hi).1 a1)⟩, fun _ _ => rfl⟩)).mono _ fun _ h => h
  refine_ifF_2
  by_cases a2 : c.nreg 81011 < c.nreg j
  · exact auto (FRS.ifT a2 (FRS.skip (K := 0) hI ⟨hrr.congr ⟨Or.inl, fun h => h.resolve_right
      fun h' => h'.2 ((b1 hj).1 a2)⟩, fun _ _ => rfl⟩)).mono _ fun _ h => h
  · exact auto (FRS.ifF a2 ((setR_fs hB hI hr (by have := hE.hWh; grind)).mono le_rfl fun c' ⟨v, f⟩ =>
      ⟨BitIs.const_one v (Or.inr ⟨fun h => a1 ((b1 hi).2 h), fun h => a2 ((b1 hj).2 h)⟩), f⟩)).mono
      _ fun _ h => h

/-- `r := ([i] ↔ [j])`. -/
def xnorR (r i j : ℕ) : Stmt :=
  Stmt.block [.constN r 0] ;;
    .ifLtN 81011 i (.ifLtN 81011 j (Stmt.block [.constN r 1]) .skip)
      (.ifLtN 81011 j .skip (Stmt.block [.constN r 1]))

theorem xnorR_fs
    (hri : r ≠ i) (hrj : r ≠ j) (hi : BitIs c i p)
    (hj : BitIs c j q) :
    FRS B E.P E.W c₀ (xnorR r i j) c 6 (fun c' => BitIs c' r (p ↔ q) ∧ BitFr r c c') := by
  refine_seq_4
  have one : (p ↔ q) → FRS B E.P E.W c₀ (Stmt.block [.constN r 1]) c₁ 1 (fun c' =>
      BitIs c' r (p ↔ q) ∧ BitFr r c c') := fun hy =>
    (setR_fs hB hI₁ hr (by have := hE.hWh; grind)).mono le_rfl (by grind [BitIs, BitFr])
  have nil : ¬ (p ↔ q) → FRS B E.P E.W c₀ .skip c₁ 0 (fun c' => BitIs c' r (p ↔ q) ∧
      BitFr r c c') := fun hn => FRS.skip hI₁ ⟨BitIs.const_zero v₁ hn, f₁⟩
  by_cases a1 : c₁.nreg 81011 < c₁.nreg i
  · have hp := (b1 bi).1 a1
    refine_ifT_2
    by_cases_a2
    · exact auto (FRS.ifT a2 (one ⟨fun _ => (b1 bj).1 a2, fun _ => hp⟩)).mono
    · exact auto (FRS.ifF a2 (nil fun h => a2 ((b1 bj).2 (h.1 hp)))).mono
  · have hp : ¬ p := by grind
    refine_ifF_2
    by_cases_a2
    · exact auto (FRS.ifT a2 (nil fun h => hp (h.2 ((b1 bj).1 a2)))).mono
    · exact auto (FRS.ifF a2 (one ⟨fun h => absurd h hp, fun h => absurd ((b1 bj).2 h) a2⟩)).mono

/-- `r := [i] ∧ [j]`. -/
def andR (r i j : ℕ) : Stmt :=
  Stmt.block [.constN r 0] ;;
    .ifLtN 81011 i (.ifLtN 81011 j (Stmt.block [.constN r 1]) .skip) .skip

theorem andR_fs
    (hri : r ≠ i) (hrj : r ≠ j) (hi : BitIs c i p)
    (hj : BitIs c j q) :
    FRS B E.P E.W c₀ (andR r i j) c 6 (fun c' => BitIs c' r (p ∧ q) ∧ BitFr r c c') := by
  refine_seq_4
  have nil : ¬ (p ∧ q) → FRS B E.P E.W c₀ .skip c₁ 0 (fun c' => BitIs c' r (p ∧ q) ∧
      BitFr r c c') := fun hn => FRS.skip hI₁ ⟨BitIs.const_zero v₁ hn, f₁⟩
  by_cases a1 : c₁.nreg 81011 < c₁.nreg i
  · refine_ifT_2
    by_cases_a2
    · exact (FRS.ifT a2 ((setR_fs hB hI₁ hr (by have := hE.hWh; grind)).mono le_rfl fun c' ⟨v, f⟩ =>
        ⟨BitIs.const_one v ⟨(b1 bi).1 a1, (b1 bj).1 a2⟩, fun x hx => (f x hx).trans
          (f₁ x hx)⟩)).mono (by omega) fun _ h => h
    · exact auto (FRS.ifF a2 (nil fun h => a2 ((b1 bj).2 h.2))).mono
  · exact auto (FRS.ifF a1 (nil fun h => a1 ((b1 bi).2 h.1))).mono
