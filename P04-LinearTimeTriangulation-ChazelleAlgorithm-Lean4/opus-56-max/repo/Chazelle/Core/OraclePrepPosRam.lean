module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepMirror

/-!
# Lemma 3.6 (WP-H), preprocessing part 5: the analysis of a walk position on the RAM

`posA` analyses the walk position `⟨w, hc⟩` in registers `110100`, `110101`: the index of the walk
vertex `w` (`110102`), the normalised height code (`110103`), the flag of `InI` (`110104`) and the
mirrored position (`110105`, `110106`), in natural arithmetic (`vaN`, `nzN`, `inT`, `mirN`, which
are `vaIdx`, `nz`, `inTest`, `mirPos` of `OraclePrepMirror`).  `posInit` computes the constants
`6 + rT`, `11 + rT`, `12 + rT`, `11 + rT + 2 m`, `12 + rT + 2 m` it uses.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK
open Chazelle.Chain (sideE)
open OracleQ

@[expose] public section

/-! ## The functions computed -/

variable {n s m S R W r nr va : ℕ} {c c' : Config} {P : Polygon}

/-- The walk vertex index. -/
def vaN (s m S n w : ℕ) : ℕ := (s + sideE m ((S + (w - 6)) % (2 * m))) % n

/-- The normalised height code. -/
def nzN (va hc : ℕ) : ℕ := if hc = 0 ∨ hc = va + 1 then 0 else hc

/-- The test of the open halves of the tour range. -/
def inT (R m z w : ℕ) : Prop :=
  if z = 0 then (6 < w ∧ w < 6 + R) ∨ (6 + R < w ∧ w < 2 * m + 6) else 6 ≤ w ∧ w < 2 * m + 6

attribute [grind =] vaN nzN inT

instance (R m z w : ℕ) : Decidable (inT R m z w) := by unfold inT; infer_instance

/-- The mirrored position. -/
def mirN (R m z w hc : ℕ) : ℕ × ℕ :=
  if z = 0 then ((if w ≤ 6 + R then 12 + R else 12 + R + 2 * m) - w, 0)
  else ((if w < 6 + R then 11 + R else 11 + R + 2 * m) - w, hc)

section
variable (C : Chain) (w hc : ℕ)

theorem nzN_eq :
    nzN (vaN C.s C.m (C.sideS C.sideBeta) C.P.n w) hc = nz C w hc := rfl

theorem mirN_eq :
    mirN (rT C) C.m (nz C w hc) w hc = ((mirPos C w hc).edge, (mirPos C w hc).hgt) := by
  unfold mirN mirPos mirW0 mirW1; grind

end

/-! ## The constants -/

/-- The constant registers read by `posA`. -/
structure PosK (n s m S R : ℕ) (c : Config) : Prop where
  rn : c.nreg 120010 = n
  one : c.nreg 120011 = 1
  zero : c.nreg 120012 = 0
  rs : c.nreg 120015 = s
  rm : c.nreg 120016 = m
  twoM : c.nreg 120019 = 2 * m
  rS : c.nreg 120021 = S
  six : c.nreg 120028 = 6
  tEnd : c.nreg 120029 = 2 * m + 6
  k0 : c.nreg 110050 = 6 + R
  k1 : c.nreg 110051 = 11 + R
  k2 : c.nreg 110052 = 12 + R
  k3 : c.nreg 110053 = 11 + R + 2 * m
  k4 : c.nreg 110054 = 12 + R + 2 * m

theorem PosK.congr (h : PosK n s m S R c)
    (hr : agreesOn r c' c, (120010 ≤ r ∧ r ≤ 120029) ∨ (110050 ≤ r ∧ r ≤ 110054)) :
    PosK n s m S R c' :=
  ⟨(hr _ (by omega)).trans h.rn, (hr _ (by omega)).trans h.one, (hr _ (by omega)).trans h.zero,
    (hr _ (by omega)).trans h.rs, (hr _ (by omega)).trans h.rm, (hr _ (by omega)).trans h.twoM,
    (hr _ (by omega)).trans h.rS, (hr _ (by omega)).trans h.six, (hr _ (by omega)).trans h.tEnd,
    (hr _ (by omega)).trans h.k0, (hr _ (by omega)).trans h.k1, (hr _ (by omega)).trans h.k2,
    (hr _ (by omega)).trans h.k3, (hr _ (by omega)).trans h.k4⟩

/-- A conditional subtraction. -/
def redS (r nr : ℕ) : Stmt := .ifLtN r nr .skip (.instr (.subN r r nr))

theorem redS_exec (_hr : r ≠ nr) (c : Config)
    (hw : WordsBounded W c) :
    runs P W (redS r nr) c 3 c',
      c'.nreg r = (if c.nreg r < c.nreg nr then c.nreg r else c.nreg r - c.nreg nr) ∧
      FrameB (fun x => decide (x = r)) c c' := by
  unfold redS
  by_cases h : c.nreg r < c.nreg nr
  · exact ⟨c, 1, .ifLtN_true h (.skip hw), by omega, by grind, FrameB.refl _ _⟩
  · have e := Exec.ifLtN_false (P := P) (t := .skip) h
      (Exec.subN hw r r nr)
    refine ⟨_, _, e, by omega, by rw [ite_eq_right h]; config_simp, ?_⟩
    exact exec_frameB e (by simp [wr, wrOK])

/-- **The constants of `posA`**: `R = (4 m - 2 S) mod 2 m` and its shifts. -/
def posInit : Stmt :=
  block [.addN 110059 120019 120019, .subN 110059 110059 120021, .subN 110059 110059 120021] ;;
    redS 110059 120019 ;; redS 110059 120019 ;;
      block [.constN 110055 6, .constN 110056 11, .constN 110057 12,
        .addN 110050 110059 110055, .addN 110051 110059 110056, .addN 110052 110059 110057,
        .addN 110053 110051 120019, .addN 110054 110052 120019]

/-- The registers written by `posInit`. -/
def BPI (r : ℕ) : Bool := decide (110050 ≤ r ∧ r ≤ 110059)

attribute [grind =] BPI

theorem posInit_exec (hw : WordsBounded W c)
    (h2m : c.nreg 120019 = 2 * m) (hS : c.nreg 120021 = S)
    (hSm : S ≤ 2 * m) (h1 : 1 ≤ m) (hW : 4 * m + 20 ≤ W) :
    runs P W posInit c 30 c', FrameB BPI c c' ∧
      c'.nreg 110050 = 6 + (4 * m - 2 * S) % (2 * m) ∧
      c'.nreg 110051 = 11 + (4 * m - 2 * S) % (2 * m) ∧
      c'.nreg 110052 = 12 + (4 * m - 2 * S) % (2 * m) ∧
      c'.nreg 110053 = 11 + (4 * m - 2 * S) % (2 * m) + 2 * m ∧
      c'.nreg 110054 = 12 + (4 * m - 2 * S) % (2 * m) + 2 * m := by
  obtain ⟨c₁, k₁, e₁, hk₁, v₁, r₁⟩ : runsEq P W (block [.addN 110059 120019 120019,
      .subN 110059 110059 120021, .subN 110059 110059 120021]) c 3 c₁,
    c₁.nreg 110059 = 4 * m - 2 * S ∧ keeps c₁ c [110059] := by
    exec_block
    all_goals grind
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, f₂⟩ := auto redS_exec (P := P) (r := 110059) (nr := 120019) _ c₁
    e₁.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, v₃, f₃⟩ := auto redS_exec (P := P) (r := 110059) (nr := 120019) _ c₂
    e₂.wb_right
  have g2 : c₂.nreg 120019 = 2 * m := by grind
  have hR : c₃.nreg 110059 = (4 * m - 2 * S) % (2 * m) := by
    rwd [v₃, v₂, v₁, g2, r₁, h2m]
    have := auto mod_le_two (x := 4 * m - 2 * S) (M := 2 * m)
    grind
  have w₃ := e₃.wb_right
  obtain ⟨c₄, k₄, e₄, hk₄, v₄⟩ : runsEq P W (block [.constN 110055 6, .constN 110056 11,
      .constN 110057 12, .addN 110050 110059 110055, .addN 110051 110059 110056,
      .addN 110052 110059 110057, .addN 110053 110051 120019, .addN 110054 110052 120019]) c₃ 8 c₄,
    c₄.nreg = upd (upd (upd (upd (upd (upd (upd (upd c₃.nreg 110055 6) 110056 11)
        110057 12) 110050 (c₃.nreg 110059 + 6)) 110051 (c₃.nreg 110059 + 11)) 110052
        (c₃.nreg 110059 + 12)) 110053 (c₃.nreg 110059 + 11 + 2 * m)) 110054
        (c₃.nreg 110059 + 12 + 2 * m) := by
    exec_block <;> grind
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have f₄ := auto exec_frameB e₄ (B := BPI)
    exact (auto exec_frameB e₁ (B := BPI)).trans (auto (FrameB.mono f₂ (by grind)).trans)
  all_goals rw [v₄]; grind

/-! ## The analysis -/

/-- The walk vertex index into `110102`. -/
def vaS : Stmt :=
  block [.subN 110107 110100 120028, .addN 110107 110107 120021] ;;
    redS 110107 120019 ;; redS 110107 120019 ;;
      .ifLtN 120016 110107 (.instr (.subN 110107 120019 110107)) .skip ;;
        .instr (.addN 110102 120015 110107) ;; redS 110102 120010

/-- The normalised code into `110103`. -/
def nzS : Stmt :=
  .instr (.addN 110108 110102 120011) ;;
    .ifLtN 120012 110101
      (ifEq 110101 110108 (.instr (.constN 110103 0)) (.instr (.copyN 110103 110101)))
      (.instr (.constN 110103 0))

/-- The flag of the open halves into `110104`. -/
def flagS : Stmt :=
  .ifLtN 120012 110103
    (.ifLtN 110100 120028 (.instr (.constN 110104 0))
      (.ifLtN 110100 120029 (.instr (.constN 110104 1)) (.instr (.constN 110104 0))))
    (.ifLtN 120028 110100
      (.ifLtN 110100 110050 (.instr (.constN 110104 1))
        (.ifLtN 110050 110100
          (.ifLtN 110100 120029 (.instr (.constN 110104 1)) (.instr (.constN 110104 0)))
          (.instr (.constN 110104 0))))
      (.instr (.constN 110104 0)))

/-- The mirrored position into `110105`, `110106`. -/
def mirS : Stmt :=
  .ifLtN 120012 110103
    (.ifLtN 110100 110050 (.instr (.subN 110105 110051 110100))
        (.instr (.subN 110105 110053 110100)) ;;
      .instr (.copyN 110106 110101))
    (.ifLtN 110050 110100 (.instr (.subN 110105 110054 110100))
        (.instr (.subN 110105 110052 110100)) ;;
      .instr (.constN 110106 0))

/-- **The analysis of the walk position in `110100`, `110101`.** -/
def posA : Stmt :=
  .ifLtN 120029 110100 (block [.constN 110103 0, .constN 110104 0])
    (vaS ;; nzS ;; flagS ;; mirS)

/-- The registers written by `posA`. -/
def BPA (r : ℕ) : Bool := decide (110102 ≤ r ∧ r ≤ 110108)

attribute [grind =] BPA

theorem wr_posA : wr BPA posA = true := by decide

theorem sideE_eq_ite (m j : ℕ) : sideE m j = if m < j then 2 * m - j else j := by
  grind

set_option hygiene false

local macro "refine_ite_eq_right" : tactic => `(tactic| (
    refine ⟨by omega, ?_⟩; config_simp; rwd [ite_eq_right]))

local macro "obtain_w" : tactic => `(tactic| (
    obtain ⟨w, hwd⟩ : ∃ w, c.nreg 110100 = w := by grind))

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk', hv⟩ := H
    exact ⟨c', k, ex, hk', exec_frameB ex (by decide), hv⟩))

local macro "refine_ex" : tactic => `(tactic| (
    refine ⟨_, _, ex, by omega, auto exec_frameB, ?_⟩))

section
variable (hw : WordsBounded W c) (hk : PosK n s m S R c)
include hw hk

theorem vaS_exec
    (h1 : 1 ≤ m) (hmn : m < n) (hsn : s < n) (hS : S ≤ 2 * m)
    (hw7 : c.nreg 110100 ≤ 2 * m + 6) (hW : 4 * n + 20 ≤ W) :
    runs P W vaS c 20 c', FrameB (fun r => decide (r = 110102 ∨ r = 110107)) c c' ∧
      c'.nreg 110102 = vaN s m S n (c.nreg 110100) := by
  obtain_w
  rw [hwd] at hw7 ⊢
  obtain ⟨c₁, k₁, e₁, hk₁, v₁, r₁⟩ : runsEq P W (block [.subN 110107 110100 120028, .addN 110107 110107 120021]) c 2 c₁,
    c₁.nreg 110107 = S + (w - 6) ∧ keeps c₁ c [110107] := by
    exec_block
    all_goals grind [PosK.rS, PosK.six]
  have hk₁ : PosK n s m S R c₁ := auto hk.congr
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, f₂⟩ := auto redS_exec (P := P) (r := 110107) (nr := 120019) _
    c₁ e₁.wb_right
  have hk₂' : PosK n s m S R c₂ := auto hk₁.congr
  obtain ⟨c₃, k₃, e₃, hk₃, v₃, f₃⟩ := auto redS_exec (P := P) (r := 110107) (nr := 120019) _
    c₂ e₂.wb_right
  have hk₃' : PosK n s m S R c₃ := auto hk₂'.congr
  have hx : c₃.nreg 110107 = (S + (w - 6)) % (2 * m) := by
    rw [v₃, v₂, v₁, hk₂'.twoM, hk₁.twoM]
    have := auto mod_le_two (x := S + (w - 6)) (M := 2 * m)
    grind
  have hxl : (S + (w - 6)) % (2 * m) < 2 * m := auto Nat.mod_lt
  obtain ⟨x, hxd⟩ : ∃ x, (S + (w - 6)) % (2 * m) = x := by grind
  rw [hxd] at hx hxl
  obtain ⟨c₄, k₄, e₄, hk₄, v₄, f₄⟩ : runs P W (.ifLtN 120016 110107 (.instr (.subN 110107 120019 110107)) .skip) c₃ 3 c₄,
    c₄.nreg 110107 = sideE m x ∧ FrameB (fun r => decide (r = 110107)) c₃ c₄ := by
    rw [sideE_eq_ite]
    by_cases h : m < x
    · refine ⟨_, _, Exec.ifLtN_true (P := P) (e := .skip) (show c₃.nreg 120016 < c₃.nreg 110107 by grind [PosK.rm]) (Exec.subN e₃.wb_right 110107 120019 110107), by omega, ?_, by grind⟩
      grind [PosK.twoM]
    · have e := Exec.ifLtN_false (P := P) (t := .instr (.subN 110107 120019 110107)) (show ¬ c₃.nreg 120016 < c₃.nreg 110107 by grind [PosK.rm]) (.skip e₃.wb_right)
      exact by grind
  have hk₄' : PosK n s m S R c₄ := auto hk₃'.congr
  obtain ⟨c₅, e₅, v₅, r₅, -⟩ := add_exec (P := P) e₄.wb_right 110102 120015 110107
    (by grind [PosK.rs])
  rw [hk₄'.rs, v₄] at v₅
  obtain ⟨c₆, k₆, e₆, hk₆, v₆, f₆⟩ := auto redS_exec (P := P) (r := 110102) (nr := 120010) _
    c₅ e₅.wb_right
  have ex : Exec P W vaS c c₆ _ := e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆
  refine ⟨c₆, _, ex, by omega, auto exec_frameB, ?_⟩
  rw [v₆, v₅, (hk₄'.congr (by grind)).rn]
  show _ = (s + sideE m ((S + (w - 6)) % (2 * m))) % n
  rw [hxd]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
  · rw_auto_3

theorem nzS_exec
    (hva : c.nreg 110102 = va) (hvn : va < n) (hW : n + 1 ≤ W) :
    runs P W nzS c 10 c', FrameB (fun r => decide (r = 110103 ∨ r = 110108)) c c' ∧
      c'.nreg 110103 = nzN va (c.nreg 110101) := by
  obtain ⟨c₁, e₁, v₁, r₁, -⟩ := add_exec (P := P) hw 110108 110102 120011
    (by grind [PosK.one])
  rw [hva, hk.one] at v₁
  have w₁ := e₁.wb_right
  have hh : c₁.nreg 110101 = c.nreg 110101 := by grind
  obtain ⟨hc, hcd⟩ : ∃ hc, c.nreg 110101 = hc := by grind
  rw [hcd] at hh ⊢
  unfold nzS nzN
  by_cases h0 : hc = 0
  · have ht : ¬ c₁.nreg 120012 < c₁.nreg 110101 := by omega
    have e := Exec.ifLtN_false (P := P) (t := ifEq 110101 110108 (.instr (.constN 110103 0))
      (.instr (.copyN 110103 110101))) ht
      (Exec.constN w₁ 110103 0 (Nat.zero_le _))
    have ex := Exec.seq e₁ e
    refine_ex
    rw [ite_eq_left (Or.inl h0)]; config_simp
  · have hpos : c₁.nreg 120012 < c₁.nreg 110101 := by grind [PosK.zero]
    by_cases hv : hc = va + 1
    · have ex := Exec.seq e₁ (Exec.ifLtN_true (P := P) (t := ifEq 110101 110108 (.instr (.constN 110103 0))
          (.instr (.copyN 110103 110101))) (e := .instr (.constN 110103 0)) hpos
          (auto ifEq_eq_exec _ (Exec.constN w₁ 110103 0 (Nat.zero_le _))))
      refine_ex
      rw [ite_eq_left (Or.inr hv)]; config_simp
    · have hq : c₁.nreg 110101 ≠ c₁.nreg 110108 := by omega
      obtain ⟨k', e', hk'⟩ := ifEq_ne_exec (P := P) (S := .instr (.constN 110103 0))
        hq (Exec.copyN w₁ 110103 110101)
      have ex := Exec.seq e₁ (Exec.ifLtN_true (e := .instr (.constN 110103 0)) hpos e')
      refine_ex
      rwd [ite_eq_right]; exact hh

theorem flagS_exec
    (hW : 1 ≤ W) :
    runs P W flagS c 12 c', FrameB (fun r => decide (r = 110104)) c c' ∧
      c'.nreg 110104 = if inT R m (c.nreg 110103) (c.nreg 110100) then 1 else 0 := by
  obtain ⟨z, hz⟩ : ∃ z, c.nreg 110103 = z := by grind
  obtain_w
  rw [hz, hwd]
  suffices H : ∃ c' k, Exec P W flagS c c' k ∧ k ≤ 12 ∧
      c'.nreg 110104 = if inT R m z w then 1 else 0 by
    obtain_c_11
  have c0 := Exec.constN (P := P) hw 110104 0 (Nat.zero_le _)
  have c1 := Exec.constN (P := P) hw 110104 1 hW
  unfold flagS inT
  by_cases h0 : z = 0
  · simp only [h0, ite_true]
    refine spec_ifLtN_false (by omega) ?_
    by_cases a1 : 6 < w
    · refine spec_ifLtN_true (by grind [PosK.six]) ?_
      by_cases a2 : w < 6 + R
      · refine spec_ifLtN_true (by grind [PosK.k0]) ⟨_, _, c1, ?_⟩
        refine ⟨by omega, ?_⟩; config_simp; rw [ite_eq_left (Or.inl ⟨a1, a2⟩)]
      · refine spec_ifLtN_false (by grind [PosK.k0]) ?_
        by_cases a3 : 6 + R < w
        · refine spec_ifLtN_true (by grind [PosK.k0]) ?_
          by_cases a4 : w < 2 * m + 6
          · refine spec_ifLtN_true (by grind [PosK.tEnd]) ⟨_, _, c1, ?_⟩
            refine ⟨by omega, ?_⟩; config_simp; rw [ite_eq_left (Or.inr ⟨a3, a4⟩)]
          · refine spec_ifLtN_false (by grind [PosK.tEnd]) ⟨_, _, c0, ?_⟩
            refine_ite_eq_right
        · refine spec_ifLtN_false (by grind [PosK.k0]) ⟨_, _, c0, ?_⟩
          refine_ite_eq_right
    · refine spec_ifLtN_false (by grind [PosK.six]) ⟨_, _, c0, ?_⟩
      refine_ite_eq_right
  · simp only [h0, ite_false]
    refine spec_ifLtN_true (by grind [PosK.zero]) ?_
    by_cases a1 : w < 6
    · refine spec_ifLtN_true (by grind [PosK.six]) ⟨_, _, c0, ?_⟩
      refine_ite_eq_right
    · refine spec_ifLtN_false (by grind [PosK.six]) ?_
      by_cases a2 : w < 2 * m + 6
      · refine spec_ifLtN_true (by grind [PosK.tEnd]) ⟨_, _, c1, ?_⟩
        refine ⟨by omega, ?_⟩; config_simp; rw [ite_eq_left ⟨by omega, a2⟩]
      · refine spec_ifLtN_false (by grind [PosK.tEnd]) ⟨_, _, c0, ?_⟩
        refine_ite_eq_right

theorem mirS_exec :
    runs P W mirS c 8 c', FrameB (fun r => decide (r = 110105 ∨ r = 110106)) c c' ∧
      (c'.nreg 110105, c'.nreg 110106) =
        mirN R m (c.nreg 110103) (c.nreg 110100) (c.nreg 110101) := by
  obtain ⟨z, hz⟩ : ∃ z, c.nreg 110103 = z := by grind
  obtain_w
  obtain ⟨hc, hcd⟩ : ∃ hc, c.nreg 110101 = hc := by grind
  rw [hz, hwd, hcd]
  suffices H : ∃ c' k, Exec P W mirS c c' k ∧ k ≤ 8 ∧
      (c'.nreg 110105, c'.nreg 110106) = mirN R m z w hc by
    obtain_c_11
  unfold mirS mirN
  by_cases h0 : z = 0
  · rw [ite_eq_left h0]
    refine spec_ifLtN_false (by omega) ?_
    by_cases a : 6 + R < w
    · have e1 := Exec.subN (P := P) hw 110105 110054 110100
      refine ⟨_, _, .ifLtN_true (by grind [PosK.k0]) e1 ;; Exec.constN (P := P) e1.wb_right 110106 0 (Nat.zero_le _), by omega, ?_⟩
      grind [PosK.k4]
    · have e1 := Exec.subN (P := P) hw 110105 110052 110100
      refine ⟨_, _, .ifLtN_false (by grind [PosK.k0]) e1 ;; Exec.constN (P := P) e1.wb_right 110106 0 (Nat.zero_le _), by omega, ?_⟩
      grind [PosK.k2]
  · rw [ite_eq_right h0]
    refine spec_ifLtN_true (by grind [PosK.zero]) ?_
    by_cases a : w < 6 + R
    · have e1 := Exec.subN (P := P) hw 110105 110051 110100
      refine ⟨_, _, .ifLtN_true (by grind [PosK.k0]) e1 ;; Exec.copyN (P := P) e1.wb_right 110106 110101, by omega, ?_⟩
      grind [PosK.k1]
    · have e1 := Exec.subN (P := P) hw 110105 110053 110100
      refine ⟨_, _, .ifLtN_false (by grind [PosK.k0]) e1 ;; Exec.copyN (P := P) e1.wb_right 110106 110101, by omega, ?_⟩
      grind [PosK.k3]

/-- **The analysis of a walk position.** -/
theorem posA_exec
    (h1 : 1 ≤ m) (hmn : m < n) (hsn : s < n) (hS : S ≤ 2 * m)
    (hR : R < 2 * m) (hW : 4 * n + 20 ≤ W) :
    runs P W posA c 60 c', FrameB BPA c c' ∧
      c'.nreg 110104 = (if inT R m (c'.nreg 110103) (c.nreg 110100) then 1 else 0) ∧
      (c.nreg 110100 ≤ 2 * m + 6 →
        c'.nreg 110102 = vaN s m S n (c.nreg 110100) ∧
        c'.nreg 110103 = nzN (vaN s m S n (c.nreg 110100)) (c.nreg 110101) ∧
        (c'.nreg 110105, c'.nreg 110106) =
          mirN R m (c'.nreg 110103) (c.nreg 110100) (c.nreg 110101)) := by
  obtain_w
  rw [hwd]
  unfold posA
  by_cases hout : 2 * m + 6 < w
  · obtain ⟨c', k, ex, hk'⟩ : runsEq P W (block [.constN 110103 0, .constN 110104 0]) c 2 c',
    c'.nreg 110103 = 0 ∧ c'.nreg 110104 = 0 := by
      exec_block
      all_goals grind
    have ex' := Exec.ifLtN_true (e := vaS ;; nzS ;; flagS ;; mirS) (show c.nreg 120029 < c.nreg 110100 by grind [PosK.tEnd]) ex
    refine ⟨c', _, ex', by omega, exec_frameB ex' wr_posA, ?_, by omega⟩
    grind
  · obtain ⟨c₁, k₁, e₁, hk₁, f₁, v₁⟩ := auto vaS_exec (P := P)
    have K₁ : PosK n s m S R c₁ := auto hk.congr
    have hva : vaN s m S n w < n := auto Nat.mod_lt
    rw [hwd] at v₁
    obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto nzS_exec (P := P) e₁.wb_right
    have K₂ : PosK n s m S R c₂ := auto K₁.congr
    obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto flagS_exec (P := P) e₂.wb_right
    obtain ⟨c₄, k₄, e₄, hk₄⟩ := mirS_exec (P := P) e₃.wb_right (auto K₂.congr)
    have ex' := Exec.ifLtN_false (t := block [.constN 110103 0, .constN 110104 0])
      (show ¬ c.nreg 120029 < c.nreg 110100 by grind [PosK.tEnd]) (e₁ ;; e₂ ;; e₃ ;; e₄)
    -- register bookkeeping
    refine ⟨c₄, _, ex', by omega, exec_frameB ex' wr_posA, ?_, fun _ => ⟨?_, by
        grind, ?_⟩⟩
    all_goals grind
