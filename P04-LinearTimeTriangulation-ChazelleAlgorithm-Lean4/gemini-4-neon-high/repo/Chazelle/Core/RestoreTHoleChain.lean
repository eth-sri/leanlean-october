module

public import Chazelle.Core.RestoreTHoleRam

/-!
# WP-E, the candidate test on the RAM: the holes of a chain model

`(chainHG bIn bOut)` computes the holes of the candidate `x = (e, h)` (registers `(bIn + 5)`, `(bIn + 6)`) in a chain
model from the chain descriptor at `(bIn + 20)` (`C.m`, the top index, the orientation bit), into
`(bOut + 9) … (bOut + 15)`:

* inside a tour edge (`h > 0`): the edge `e` and its twin `tourTwin C (e - 6) + 6`;
* at a tour vertex (`h = 0`) of the chain vertex `k`: the vertex holes of the candidates
  `candIdx k + 6`, `candIdx (2m - k) + 6`, and of `2m + 6` if `k` is the top.
-/

namespace Chazelle.Core

namespace Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim SignK
open Chazelle.Chain (sideE)

variable {P : Polygon} {W : ℕ} {c : Config}

local macro "nm" : tactic =>
  `(tactic| (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]; try omega))
local macro "subL" : tactic =>
  `(tactic| (intro r hr; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega))

/-- The descriptor words and the tour step `i = e - 6`. -/
def chainPreG (bIn : ℕ) : Stmt := block [.constN (bIn + 96) 2, .addN (bIn + 95) (bIn + 20) (bIn + 96), .loadN (bIn + 97) (bIn + 95),
  .addN (bIn + 95) (bIn + 95) (bIn + 23), .loadN (bIn + 98) (bIn + 95), .addN (bIn + 95) (bIn + 95) (bIn + 23), .loadN (bIn + 99) (bIn + 95),
  .addN (bIn + 100) (bIn + 97) (bIn + 97), .constN (bIn + 101) 7, .addN (bIn + 90) (bIn + 100) (bIn + 101), .constN (bIn + 103) 6,
  .subN (bIn + 104) (bIn + 5) (bIn + 103)]

/-- The start `S` of the tour (`sideS`). -/
def sSG (bIn : ℕ) : Stmt := .ifLtN (bIn + 99) (bIn + 23) (.instr (.subN (bIn + 102) (bIn + 100) (bIn + 98)))
  (.ifLtN (bIn + 23) (bIn + 99) (.instr (.subN (bIn + 102) (bIn + 100) (bIn + 98))) (.instr (.copyN (bIn + 102) (bIn + 98))))

/-- The tour position `j = (S + i) mod 2m` (without sums above `2m`). -/
def jSG (bIn : ℕ) : Stmt := .seq (.instr (.subN (bIn + 105) (bIn + 100) (bIn + 102)))
  (.ifLtN (bIn + 104) (bIn + 105) (.instr (.addN (bIn + 106) (bIn + 102) (bIn + 104)))
    (.seq (.instr (.subN (bIn + 106) (bIn + 104) (bIn + 105))) (condSub (bIn + 106) (bIn + 106) (bIn + 100))))

/-- The holes of a point inside a tour edge. -/
def edgeHG (bIn bOut : ℕ) : Stmt := .seq (.instr (.subN (bIn + 107) (bIn + 100) (bIn + 23))) (.seq (.instr (.subN (bIn + 107) (bIn + 107) (bIn + 106)))
  (.seq (candS (bIn + 108) (bIn + 107) (bIn + 102) (bIn + 100)) (.seq (.instr (.constN (bOut + 9) 2))
    (.seq (.instr (.copyN (bOut + 10) (bIn + 5))) (.seq (.instr (.addN (bOut + 11) (bIn + 5) (bIn + 23)))
      (.seq (.instr (.addN (bOut + 12) (bIn + 108) (bIn + 103))) (.instr (.addN (bOut + 13) (bOut + 12) (bIn + 23)))))))))

/-- The third hole, at the last tour vertex, for the top. -/
def topHG (bIn bOut : ℕ) : Stmt := .ifLtN (bIn + 109) (bIn + 98) .skip (.ifLtN (bIn + 98) (bIn + 109) .skip
  (.seq (.instr (.constN (bOut + 9) 3)) (.seq (.instr (.addN (bOut + 14) (bIn + 100) (bIn + 101)))
    (.seq (.instr (.subN (bOut + 14) (bOut + 14) (bIn + 96))) (.instr (.constN (bOut + 15) 0))))))

/-- The holes of a chain vertex. -/
def vtxHG (bIn bOut : ℕ) : Stmt :=
  .seq (.ifLtN (bIn + 97) (bIn + 106) (.instr (.subN (bIn + 109) (bIn + 100) (bIn + 106))) (.instr (.copyN (bIn + 109) (bIn + 106))))
  (.seq (candS (bIn + 110) (bIn + 109) (bIn + 102) (bIn + 100)) (.seq (.instr (.subN (bIn + 111) (bIn + 100) (bIn + 109)))
  (.seq (candS (bIn + 112) (bIn + 111) (bIn + 102) (bIn + 100)) (.seq (.instr (.addN (bIn + 113) (bIn + 110) (bIn + 103)))
  (.seq (.instr (.addN (bIn + 114) (bIn + 112) (bIn + 103))) (.seq (.instr (.constN (bOut + 9) 2))
  (.seq (.instr (.subN (bOut + 10) (bIn + 113) (bIn + 23))) (.seq (.instr (.addN (bOut + 11) (bIn + 113) (bIn + 23)))
  (.seq (nxtS (bOut + 11) (bIn + 90)) (.seq (.instr (.subN (bOut + 12) (bIn + 114) (bIn + 23)))
  (.seq (.instr (.addN (bOut + 13) (bIn + 114) (bIn + 23))) (.seq (nxtS (bOut + 13) (bIn + 90)) (topHG bIn bOut)))))))))))))

/-- **The holes of the candidate in a chain model.** -/
def chainHG (bIn bOut : ℕ) : Stmt := .seq (chainPreG bIn) (.seq (sSG bIn) (.seq (jSG bIn) (.ifLtN (bIn + 22) (bIn + 6) (edgeHG bIn bOut) (vtxHG bIn bOut))))

/-- The scratch registers of `(chainHG bIn bOut)`. -/
def chainHLG (bIn bOut : ℕ) : List ℕ := [(bIn + 90), (bIn + 95), (bIn + 96), (bIn + 97), (bIn + 98), (bIn + 99), (bIn + 100), (bIn + 101), (bIn + 102), (bIn + 103),
  (bIn + 104), (bIn + 105), (bIn + 106), (bIn + 107), (bIn + 108), (bIn + 109), (bIn + 110), (bIn + 111), (bIn + 112), (bIn + 113), (bIn + 114), (bOut + 9), (bOut + 10),
  (bOut + 11), (bOut + 12), (bOut + 13), (bOut + 14), (bOut + 15)]

/-- The start of the tour from the descriptor words. -/
def sOf (m top bit : ℕ) : ℕ := if bit = 1 then top else 2 * m - top

theorem chainPreG_exec (bIn bOut : ℕ) (hw : WordsBounded W c) {B m top bit : ℕ} (hB : c.nreg (bIn + 20) = B)
    (h23 : c.nreg (bIn + 23) = 1) (hm : c.nmem (B + 2) = m) (ht : c.nmem (B + 3) = top)
    (hb : c.nmem (B + 4) = bit) (hBW : B + 4 ≤ W) (hmW : 2 * m + 7 ≤ W) :
    ∃ c', ∃ k ≤ 12, Exec P W (chainPreG bIn) c c' k ∧ c'.nreg (bIn + 97) = m ∧ c'.nreg (bIn + 98) = top ∧
      c'.nreg (bIn + 99) = bit ∧ c'.nreg (bIn + 100) = 2 * m ∧ c'.nreg (bIn + 101) = 7 ∧
      c'.nreg (bIn + 90) = 2 * m + 7 ∧ c'.nreg (bIn + 96) = 2 ∧ c'.nreg (bIn + 103) = 6 ∧
      c'.nreg (bIn + 104) = c.nreg (bIn + 5) - 6 ∧ Out c c' (chainHLG bIn bOut) := by
  unfold chainPreG
  have hB' := hB
  obtain ⟨c', k, ex, hk, q97, q98, q99, q100, q101, q90, q96, q103, q104, hr, rr, mm, rm, oo⟩ :
      ∃ c' k, Exec P W (block [.constN (bIn + 96) 2, .addN (bIn + 95) (bIn + 20) (bIn + 96), .loadN (bIn + 97) (bIn + 95),
        .addN (bIn + 95) (bIn + 95) (bIn + 23), .loadN (bIn + 98) (bIn + 95), .addN (bIn + 95) (bIn + 95) (bIn + 23),
        .loadN (bIn + 99) (bIn + 95), .addN (bIn + 100) (bIn + 97) (bIn + 97), .constN (bIn + 101) 7,
        .addN (bIn + 90) (bIn + 100) (bIn + 101), .constN (bIn + 103) 6, .subN (bIn + 104) (bIn + 5) (bIn + 103)]) c c' k ∧ k = 12 ∧
        c'.nreg (bIn + 97) = m ∧ c'.nreg (bIn + 98) = top ∧ c'.nreg (bIn + 99) = bit ∧
        c'.nreg (bIn + 100) = 2 * m ∧ c'.nreg (bIn + 101) = 7 ∧ c'.nreg (bIn + 90) = 2 * m + 7 ∧
        c'.nreg (bIn + 96) = 2 ∧ c'.nreg (bIn + 103) = 6 ∧ c'.nreg (bIn + 104) = c.nreg (bIn + 5) - 6 ∧
        (∀ r, r ∉ (chainHLG bIn bOut) → c'.nreg r = c.nreg r) ∧ c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧
        c'.rmem = c.rmem ∧ c'.output = c.output := by
    exec_block
    all_goals try (simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, hB', h23]; omega)
    all_goals try omega
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    · simp_all
    · simp_all
    · simp_all
    · grind
    · simp_all
    · grind
    · simp_all
    · simp_all
    · simp_all
    · simp [chainHLG] at hr
      simp (disch := omega) only [Machine.upd_other]
  exact ⟨c', k, by omega, ex, q97, q98, q99, q100, q101, q90, q96, q103, q104,
    ⟨hr, rr, mm, rm, oo⟩⟩

theorem sSG_exec (bIn : ℕ) (hw : WordsBounded W c) {m top bit : ℕ} (h99 : c.nreg (bIn + 99) = bit)
    (h100 : c.nreg (bIn + 100) = 2 * m) (h98 : c.nreg (bIn + 98) = top) (h23 : c.nreg (bIn + 23) = 1) :
    ∃ c', ∃ k ≤ 5, Exec P W (sSG bIn) c c' k ∧ c'.nreg (bIn + 102) = sOf m top bit ∧ Out c c' [(bIn + 102)] := by
  unfold sSG sOf
  by_cases g1 : c.nreg (bIn + 99) < c.nreg (bIn + 23)
  · obtain ⟨c', e, v, o⟩ := out_instr (Exec.subN hw (bIn + 102) (bIn + 100) (bIn + 98))
    refine ⟨c', _, by omega, .ifLtN_true g1 e, ?_, o⟩
    rw [v, h100, h98, ite_eq_right (by omega)]
  by_cases g2 : c.nreg (bIn + 23) < c.nreg (bIn + 99)
  · obtain ⟨c', e, v, o⟩ := out_instr (Exec.subN hw (bIn + 102) (bIn + 100) (bIn + 98))
    refine ⟨c', _, by omega, .ifLtN_false g1 (.ifLtN_true g2 e), ?_, o⟩
    rw [v, h100, h98, ite_eq_right (by omega)]
  · obtain ⟨c', e, v, o⟩ := out_instr (Exec.copyN hw (bIn + 102) (bIn + 98))
    refine ⟨c', _, by omega, .ifLtN_false g1 (.ifLtN_false g2 e), ?_, o⟩
    rw [v, h98, ite_eq_left (by omega)]

theorem jSG_exec (bIn : ℕ) (hw : WordsBounded W c) {m S i : ℕ} (_hm : 0 < m) (h102 : c.nreg (bIn + 102) = S)
    (h104 : c.nreg (bIn + 104) = i) (h100 : c.nreg (bIn + 100) = 2 * m) (hS : S ≤ 2 * m) (hi : i ≤ 2 * m)
    (hW : 2 * m ≤ W) :
    ∃ c', ∃ k ≤ 8, Exec P W (jSG bIn) c c' k ∧ c'.nreg (bIn + 106) = (S + i) % (2 * m) ∧
      Out c c' [(bIn + 105), (bIn + 106)] := by
  obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (Exec.subN hw (bIn + 105) (bIn + 100) (bIn + 102))
  have g : ∀ r, r ≠ (bIn + 105) → c₁.nreg r = c.nreg r := fun r hr => o₁.1 r (by grind)
  have u : c₁.nreg (bIn + 105) = 2 * m - S := by omega
  by_cases hlt : c₁.nreg (bIn + 104) < c₁.nreg (bIn + 105)
  all_goals (rw [g _ (by omega), h104, u] at hlt)
  · obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (Exec.addN e₁.wb_right (bIn + 106) (bIn + 102) (bIn + 104)
      (by rw [g _ (by omega), g _ (by omega), h102, h104]; omega))
    refine ⟨c₂, _, by omega, .seq e₁ (.ifLtN_true (by rw [g _ (by omega), h104, u]; exact hlt) e₂),
      ?_, (o₁.trans o₂).mono (by subL)⟩
    rw [v₂, g _ (by omega), g _ (by omega), h102, h104, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (Exec.subN e₁.wb_right (bIn + 106) (bIn + 104) (bIn + 105))
    obtain ⟨c₃, k₃, hk₃, e₃, v₃, o₃⟩ := condSub_exec e₂.wb_right (bIn + 106) (bIn + 106) (bIn + 100)
    refine ⟨c₃, _, by omega, .seq e₁ (.ifLtN_false (by rw [g _ (by omega), h104, u]; exact hlt)
      (.seq e₂ e₃)), ?_, ((o₁.trans o₂).trans o₃).mono (by subL)⟩
    have w6 : c₂.nreg (bIn + 106) = S + i - 2 * m := by grind
    have w100 : c₂.nreg (bIn + 100) = 2 * m := by rw [o₂.1 _ (by nm), g _ (by omega), h100]
    rw [v₃, w6, w100]
    by_cases h2 : S + i - 2 * m < 2 * m
    · rw [ite_eq_left h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
    · rw [ite_eq_right h2, show S + i = 2 * m + 2 * m by omega, Nat.add_mod_right, Nat.mod_self]
      omega

theorem edgeHG_exec (bIn bOut : ℕ) (hd : bIn + 120 ≤ bOut ∨ bOut + 20 ≤ bIn) (hw : WordsBounded W c) {m S j e : ℕ} (h100 : c.nreg (bIn + 100) = 2 * m)
    (h106 : c.nreg (bIn + 106) = j) (h102 : c.nreg (bIn + 102) = S) (h103 : c.nreg (bIn + 103) = 6)
    (h23 : c.nreg (bIn + 23) = 1) (h05 : c.nreg (bIn + 5) = e) (hj : j < 2 * m) (hS : S ≤ 2 * m)
    (heW : e + 1 ≤ W) (hmW : 2 * m + 7 ≤ W) :
    ∃ c', ∃ k ≤ 12, Exec P W (edgeHG bIn bOut) c c' k ∧ c'.nreg (bOut + 9) = 2 ∧ c'.nreg (bOut + 10) = e ∧
      c'.nreg (bOut + 11) = e + 1 ∧ c'.nreg (bOut + 12) = candIdx m S (2 * m - 1 - j) + 6 ∧
      c'.nreg (bOut + 13) = candIdx m S (2 * m - 1 - j) + 7 ∧
      Out c c' [(bIn + 107), (bIn + 108), (bOut + 9), (bOut + 10), (bOut + 11), (bOut + 12), (bOut + 13)] := by
  obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.subN hw (bIn + 107) (bIn + 100) (bIn + 23))
  obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.subN e₁.wb_right (bIn + 107) (bIn + 107) (bIn + 106))
  have g : ∀ r, r ≠ (bIn + 107) → c₂.nreg r = c.nreg r := fun r hr => by
    rw [o₂.1 r (by grind), o₁.1 r (by grind)]
  have q107 : c₂.nreg (bIn + 107) = 2 * m - 1 - j := by
    rw [v₂, v₁, o₁.1 _ (by nm), h100, h23, h106]
  obtain ⟨c₃, k₃, hk₃, e₃, v₃, o₃⟩ := candS_exec (P := P) e₂.wb_right (dst := (bIn + 108)) (jr := (bIn + 107))
    (sr := (bIn + 102)) (mr := (bIn + 100)) (by omega) (by omega) (by omega) q107
    (by rw [g _ (by omega), h102]) (by rw [g _ (by omega), h100]) hS (by omega) (by omega)
  have g3 : ∀ r, r ≠ (bIn + 107) → r ≠ (bIn + 108) → c₃.nreg r = c.nreg r := fun r h1 h2 => by
    rw [o₃.1 r (by grind), g r h1]
  obtain ⟨c₄, e₄, v₄, o₄⟩ := out_instr (P := P) (Exec.constN e₃.wb_right (bOut + 9) 2 (by omega))
  obtain ⟨c₅, e₅, v₅, o₅⟩ := out_instr (P := P) (Exec.copyN e₄.wb_right (bOut + 10) (bIn + 5))
  obtain ⟨c₆, e₆, v₆, o₆⟩ := out_instr (P := P) (Exec.addN e₅.wb_right (bOut + 11) (bIn + 5) (bIn + 23)
    (by rw [o₅.1 _ (by nm), o₄.1 _ (by nm), o₅.1 _ (by nm), o₄.1 _ (by nm),
      g3 _ (by omega) (by omega), g3 _ (by omega) (by omega), h05, h23]; exact heW))
  have c1 : ∀ r, r ≠ (bOut + 9) → r ≠ (bOut + 10) → r ≠ (bOut + 11) → c₆.nreg r = c₃.nreg r := fun r a b d => by
    rw [o₆.1 r (by simp [d]), o₅.1 r (by simp [b]), o₄.1 r (by simp [a])]
  have hc : candIdx m S (2 * m - 1 - j) ≤ 2 * m := by grind [candIdx]
  have a108 : c₆.nreg (bIn + 108) = candIdx m S (2 * m - 1 - j) := by grind
  have a103 : c₆.nreg (bIn + 103) = 6 := by grind
  have a23 : c₆.nreg (bIn + 23) = 1 := by grind
  obtain ⟨c₇, e₇, v₇, o₇⟩ := out_instr (P := P) (Exec.addN e₆.wb_right (bOut + 12) (bIn + 108) (bIn + 103)
    (by omega))
  have b12 : c₇.nreg (bOut + 12) = candIdx m S (2 * m - 1 - j) + 6 := by omega
  have b23 : c₇.nreg (bIn + 23) = 1 := by rw [o₇.1 _ (by nm), a23]
  obtain ⟨c₈, e₈, v₈, o₈⟩ := out_instr (P := P) (Exec.addN e₇.wb_right (bOut + 13) (bOut + 12) (bIn + 23)
    (by omega))
  have ex : Exec P W (edgeHG bIn bOut) c c₈ _ :=
    .seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ (.seq e₅ (.seq e₆ (.seq e₇ e₈))))))
  have a05 : c₄.nreg (bIn + 5) = e := by rw [o₄.1 _ (by nm), g3 _ (by omega) (by omega), h05]
  have a23' : c₅.nreg (bIn + 23) = 1 := by rw [o₅.1 _ (by nm), o₄.1 _ (by nm),
    g3 _ (by omega) (by omega), h23]
  have a05' : c₅.nreg (bIn + 5) = e := by rw [o₅.1 _ (by nm), a05]
  refine ⟨c₈, _, by omega, ex, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o₈.1 _ (by nm), o₇.1 _ (by nm), o₆.1 _ (by nm), o₅.1 _ (by nm), v₄]
  · rw [o₈.1 _ (by nm), o₇.1 _ (by nm), o₆.1 _ (by nm), v₅, a05]
  · rw [o₈.1 _ (by nm), o₇.1 _ (by nm), v₆, a05', a23']
  · rw [o₈.1 _ (by nm), b12]
  · omega
  · exact (((((((o₁.trans o₂).trans o₃).trans o₄).trans o₅).trans o₆).trans o₇).trans o₈).mono
      (by intro r hr; simp at hr
          simp; omega)

theorem candIdx_le {m S j : ℕ} (hS : S ≤ 2 * m) (hj : j ≤ 2 * m) : candIdx m S j ≤ 2 * m := by grind [candIdx]

set_option maxHeartbeats 400000 in
theorem vtxHG_exec (bIn bOut : ℕ) (hd : bIn + 120 ≤ bOut ∨ bOut + 20 ≤ bIn) (hw : WordsBounded W c) {m top S j : ℕ} (h97 : c.nreg (bIn + 97) = m)
    (h98 : c.nreg (bIn + 98) = top) (h100 : c.nreg (bIn + 100) = 2 * m) (h101 : c.nreg (bIn + 101) = 7)
    (h96 : c.nreg (bIn + 96) = 2) (h90 : c.nreg (bIn + 90) = 2 * m + 7) (h103 : c.nreg (bIn + 103) = 6)
    (h102 : c.nreg (bIn + 102) = S) (h106 : c.nreg (bIn + 106) = j) (h23 : c.nreg (bIn + 23) = 1)
    (hS : S ≤ 2 * m) (hj : j < 2 * m) (hmW : 2 * m + 7 ≤ W) :
    ∃ c', ∃ k ≤ 60, Exec P W (vtxHG bIn bOut) c c' k ∧
      c'.nreg (bOut + 9) = (if sideE m j = top then 3 else 2) ∧
      c'.nreg (bOut + 10) = candIdx m S (sideE m j) + 5 ∧
      c'.nreg (bOut + 11) = (candIdx m S (sideE m j) + 7) % (2 * m + 7) ∧
      c'.nreg (bOut + 12) = candIdx m S (2 * m - sideE m j) + 5 ∧
      c'.nreg (bOut + 13) = (candIdx m S (2 * m - sideE m j) + 7) % (2 * m + 7) ∧
      (sideE m j = top → c'.nreg (bOut + 14) = 2 * m + 5 ∧ c'.nreg (bOut + 15) = 0) ∧
      Out c c' (chainHLG bIn bOut) := by
  set k := sideE m j with hkd
  have hkm : k ≤ m := by grind [sideE]
  obtain ⟨c₁, k₁, hk₁, e₁, v₁, o₁⟩ : ∃ c₁, ∃ k₁ ≤ 3, Exec P W (.ifLtN (bIn + 97) (bIn + 106)
      (.instr (.subN (bIn + 109) (bIn + 100) (bIn + 106))) (.instr (.copyN (bIn + 109) (bIn + 106)))) c c₁ k₁ ∧
      c₁.nreg (bIn + 109) = k ∧ Out c c₁ [(bIn + 109)] := by
    by_cases g : c.nreg (bIn + 97) < c.nreg (bIn + 106)
    · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.subN hw (bIn + 109) (bIn + 100) (bIn + 106))
      refine ⟨c', _, by omega, .ifLtN_true g e, ?_, o⟩
      rw [v, h100, h106]; rw [h97, h106] at g
      rw [hkd]; unfold sideE; rw [ite_eq_right (by omega)]
    · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.copyN hw (bIn + 109) (bIn + 106))
      refine ⟨c', _, by omega, .ifLtN_false g e, ?_, o⟩
      rw [v, h106]; rw [h97, h106] at g
      rw [hkd]; unfold sideE; rw [ite_eq_left (by omega)]
  have i1 : ∀ r, r ≠ (bIn + 109) → c₁.nreg r = c.nreg r := fun r hr => o₁.1 r (by grind)
  obtain ⟨c₂, k₂, hk₂, e₂, v₂, o₂⟩ := candS_exec (P := P) e₁.wb_right (dst := (bIn + 110))
    (jr := (bIn + 109)) (sr := (bIn + 102)) (mr := (bIn + 100)) (by omega) (by omega) (by omega) v₁
    (by rw [i1 _ (by omega), h102]) (by rw [i1 _ (by omega), h100]) hS (by omega) (by omega)
  have o12 := o₁.trans o₂
  obtain ⟨c₃, e₃, v₃, o₃⟩ := out_instr (P := P) (Exec.subN e₂.wb_right (bIn + 111) (bIn + 100) (bIn + 109))
  have q111 : c₃.nreg (bIn + 111) = 2 * m - k := by
    rw [v₃, o12.1 _ (by nm), h100, o₂.1 _ (by nm), v₁]
  have o13 := o12.trans o₃
  obtain ⟨c₄, k₄, hk₄, e₄, v₄, o₄⟩ := candS_exec (P := P) e₃.wb_right (dst := (bIn + 112))
    (jr := (bIn + 111)) (sr := (bIn + 102)) (mr := (bIn + 100)) (by omega) (by omega) (by omega) q111
    (by rw [o13.1 _ (by nm), h102]) (by rw [o13.1 _ (by nm), h100]) hS (by omega) (by omega)
  have o14 := o13.trans o₄
  have c1le := candIdx_le (m := m) (j := k) hS (by omega)
  have c2le := candIdx_le (m := m) (j := 2 * m - k) hS (by omega)
  have a110 : c₄.nreg (bIn + 110) = candIdx m S k := by rw [o₄.1 _ (by nm), o₃.1 _ (by nm), v₂]
  obtain ⟨c₅, e₅, v₅, o₅⟩ := out_instr (P := P) (Exec.addN e₄.wb_right (bIn + 113) (bIn + 110) (bIn + 103)
    (by rw [a110, o14.1 _ (by nm), h103]; omega))
  have o15 := o14.trans o₅
  have a112 : c₅.nreg (bIn + 112) = candIdx m S (2 * m - k) := by rw [o₅.1 _ (by nm), v₄]
  obtain ⟨c₆, e₆, v₆, o₆⟩ := out_instr (P := P) (Exec.addN e₅.wb_right (bIn + 114) (bIn + 112) (bIn + 103)
    (by rw [a112, o15.1 _ (by nm), h103]; omega))
  have o16 := o15.trans o₆
  have q113 : c₆.nreg (bIn + 113) = candIdx m S k + 6 := by
    rw [o₆.1 _ (by nm), v₅, a110, o14.1 _ (by nm), h103]
  have q114 : c₆.nreg (bIn + 114) = candIdx m S (2 * m - k) + 6 := by
    rw [v₆, a112, o15.1 _ (by nm), h103]
  obtain ⟨c₇, e₇, v₇, o₇⟩ := out_instr (P := P) (Exec.constN e₆.wb_right (bOut + 9) 2 (by omega))
  obtain ⟨c₈, e₈, v₈, o₈⟩ := out_instr (P := P) (Exec.subN e₇.wb_right (bOut + 10) (bIn + 113) (bIn + 23))
  have o18 := (o16.trans o₇).trans o₈
  obtain ⟨c₉, e₉, v₉, o₉⟩ := out_instr (P := P) (Exec.addN e₈.wb_right (bOut + 11) (bIn + 113) (bIn + 23)
    (by rw [o₈.1 _ (by nm), o₇.1 _ (by nm), q113, o18.1 _ (by nm), h23]; omega))
  obtain ⟨c₁₀, k₁₀, hk₁₀, e₁₀, v₁₀, o₁₀⟩ := nxtS_exec (P := P) e₉.wb_right (bOut + 11) (bIn + 90)
  have o110 := (o18.trans o₉).trans o₁₀
  have o18' : Out c c₈ [bIn + 109, bIn + 110, bIn + 111, bIn + 112, bIn + 113, bIn + 114, bOut + 9, bOut + 10] :=
    o18.mono (by simp)
  have o110' : Out c c₁₀ [bIn + 109, bIn + 110, bIn + 111, bIn + 112, bIn + 113, bIn + 114, bOut + 9, bOut + 10, bOut + 11] :=
    o110.mono (by simp)
  have g23 : ∀ {cc : Config} {L : List ℕ}, Out c cc L → (bIn + 23) ∉ L → cc.nreg (bIn + 23) = 1 :=
    fun o h => by rw [o.1 _ h, h23]
  obtain ⟨c₁₁, e₁₁, v₁₁, o₁₁⟩ := out_instr (P := P) (Exec.subN e₁₀.wb_right (bOut + 12) (bIn + 114) (bIn + 23))
  obtain ⟨c₁₂, e₁₂, v₁₂, o₁₂⟩ := out_instr (P := P) (Exec.addN e₁₁.wb_right (bOut + 13) (bIn + 114) (bIn + 23)
    (by rw [o₁₁.1 _ (by nm), o₁₀.1 _ (by nm), o₉.1 _ (by nm), o₈.1 _ (by nm),
      o₇.1 _ (by nm), q114, g23 (o110'.trans o₁₁) (by nm)]; omega))
  obtain ⟨c₁₃, k₁₃, hk₁₃, e₁₃, v₁₃, o₁₃⟩ := nxtS_exec (P := P) e₁₂.wb_right (bOut + 13) (bIn + 90)
  have o113 := ((o110'.trans o₁₁).trans o₁₂).trans o₁₃
  have g114 : c₁₀.nreg (bIn + 114) = candIdx m S (2 * m - k) + 6 := by
    rw [o₁₀.1 _ (by nm), o₉.1 _ (by nm), o₈.1 _ (by nm), o₇.1 _ (by nm), q114]
  have a9_11 : c₉.nreg (bOut + 11) = candIdx m S k + 7 := by
    rw [v₉, o₈.1 _ (by nm), o₇.1 _ (by nm), q113, g23 o18' (by nm)]
  have a9_90 : c₉.nreg (bIn + 90) = 2 * m + 7 := by rw [(o18'.trans o₉).1 _ (by nm), h90]
  have a12_13 : c₁₂.nreg (bOut + 13) = candIdx m S (2 * m - k) + 7 := by
    rw [v₁₂, o₁₁.1 _ (by nm), g114, g23 (o110'.trans o₁₁) (by nm)]
  have a12_90 : c₁₂.nreg (bIn + 90) = 2 * m + 7 := by
    rw [((o110'.trans o₁₁).trans o₁₂).1 _ (by nm), h90]
  have w10 : c₁₃.nreg (bOut + 10) = candIdx m S k + 5 := by
    rw [o₁₃.1 _ (by nm), o₁₂.1 _ (by nm), o₁₁.1 _ (by nm), o₁₀.1 _ (by nm),
      o₉.1 _ (by nm), v₈, o₇.1 _ (by nm), q113, g23 (o16.trans o₇) (by nm)]; omega
  have w11 : c₁₃.nreg (bOut + 11) = (candIdx m S k + 7) % (2 * m + 7) := by
    rw [o₁₃.1 _ (by nm), o₁₂.1 _ (by nm), o₁₁.1 _ (by nm), v₁₀, a9_11, a9_90,
      show candIdx m S k + 7 = candIdx m S k + 6 + 1 by ring]
    exact wrap_succ (by omega)
  have w12 : c₁₃.nreg (bOut + 12) = candIdx m S (2 * m - k) + 5 := by
    rw [o₁₃.1 _ (by nm), o₁₂.1 _ (by nm), v₁₁, g114, g23 o110' (by nm)]; omega
  have w13 : c₁₃.nreg (bOut + 13) = (candIdx m S (2 * m - k) + 7) % (2 * m + 7) := by
    rw [v₁₃, a12_13, a12_90, show candIdx m S (2 * m - k) + 7 = candIdx m S (2 * m - k) + 6 + 1
      by ring]
    exact wrap_succ (by omega)
  have w09 : c₁₃.nreg (bOut + 9) = 2 := by
    rw [o₁₃.1 _ (by nm), o₁₂.1 _ (by nm), o₁₁.1 _ (by nm), o₁₀.1 _ (by nm),
      o₉.1 _ (by nm), o₈.1 _ (by nm), v₇]
  -- the third hole
  have o113' : Out c c₁₃ (chainHLG bIn bOut) := o113.mono (by
    intro r hr; simp at hr
    simp [chainHLG]; omega)
  have keep13 : ∀ k, k ≤ 106 → c₁₃.nreg (bIn + k) = c.nreg (bIn + k) := fun k hk =>
    o113.1 _ (by simp; omega)
  have b109 : c₁₃.nreg (bIn + 109) = k := by
    rw [(o₂.trans (((((((((((o₃.trans o₄).trans o₅).trans o₆).trans o₇).trans o₈).trans o₉).trans
      o₁₀).trans o₁₁).trans o₁₂).trans o₁₃))).1 _
      (by simp; omega), v₁]
  have b98 : c₁₃.nreg (bIn + 98) = top := by rw [keep13 98 (by omega), h98]
  have hW13 := e₁₃.wb_right
  have b100 : c₁₃.nreg (bIn + 100) = 2 * m := by rw [keep13 100 (by omega), h100]
  have b101 : c₁₃.nreg (bIn + 101) = 7 := by rw [keep13 101 (by omega), h101]
  have b96 : c₁₃.nreg (bIn + 96) = 2 := by rw [keep13 96 (by omega), h96]
  obtain ⟨cT, kT, hkT, eT, t09, t1415, oT⟩ : ∃ cT, ∃ kT ≤ 8, Exec P W (topHG bIn bOut) c₁₃ cT kT ∧
      cT.nreg (bOut + 9) = (if k = top then 3 else 2) ∧
      (k = top → cT.nreg (bOut + 14) = 2 * m + 5 ∧ cT.nreg (bOut + 15) = 0) ∧
      Out c₁₃ cT [(bOut + 9), (bOut + 14), (bOut + 15)] := by
    unfold topHG
    by_cases g1 : c₁₃.nreg (bIn + 109) < c₁₃.nreg (bIn + 98)
    · refine ⟨c₁₃, _, by omega, .ifLtN_true g1 (.skip hW13), ?_, fun h => ?_, Out.refl _ _⟩
      · rw [w09, ite_eq_right (by omega)]
      · rw [b109, b98] at g1; omega
    by_cases g2 : c₁₃.nreg (bIn + 98) < c₁₃.nreg (bIn + 109)
    · refine ⟨c₁₃, _, by omega, .ifLtN_false g1 (.ifLtN_true g2 (.skip hW13)), ?_,
        fun h => ?_, Out.refl _ _⟩
      · rw [w09, ite_eq_right (by omega)]
      · rw [b109, b98] at g2; omega
    have hkt : k = top := by rw [b109, b98] at g1 g2; omega
    obtain ⟨d₁, f₁, u₁, p₁⟩ := out_instr (Exec.constN hW13 (bOut + 9) 3 (by omega))
    obtain ⟨d₂, f₂, u₂, p₂⟩ := out_instr (Exec.addN f₁.wb_right (bOut + 14) (bIn + 100) (bIn + 101)
      (by rw [p₁.1 _ (by nm), p₁.1 _ (by nm), b100, b101]; omega))
    obtain ⟨d₃, f₃, u₃, p₃⟩ := out_instr (P := P) (Exec.subN f₂.wb_right (bOut + 14) (bOut + 14) (bIn + 96))
    obtain ⟨d₄, f₄, u₄, p₄⟩ := out_instr (P := P) (Exec.constN f₃.wb_right (bOut + 15) 0 (Nat.zero_le _))
    refine ⟨d₄, _, by omega, .ifLtN_false g1 (.ifLtN_false g2 (.seq f₁ (.seq f₂ (.seq f₃ f₄)))),
      ?_, fun _ => ⟨?_, ?_⟩, (((p₁.trans p₂).trans p₃).trans p₄).mono (by subL)⟩
    · rw [p₄.1 _ (by nm), p₃.1 _ (by nm), p₂.1 _ (by nm), u₁, ite_eq_left hkt]
    · rw [p₄.1 _ (by nm), u₃, u₂, p₂.1 _ (by nm), p₁.1 _ (by nm), p₁.1 _ (by nm),
        b100, b101, p₁.1 _ (by nm), b96]; omega
    · rw [u₄]
  have ex : Exec P W (vtxHG bIn bOut) c cT _ :=
    .seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ (.seq e₅ (.seq e₆ (.seq e₇ (.seq e₈ (.seq e₉
      (.seq e₁₀ (.seq e₁₁ (.seq e₁₂ (.seq e₁₃ eT))))))))))))
  refine ⟨cT, _, by omega, ex, t09, ?_, ?_, ?_, ?_, t1415, (o113'.trans oT).mono (by intro r hr; simp [chainHLG] at hr ⊢; omega)⟩
  · rw [oT.1 _ (by nm), w10]
  · rw [oT.1 _ (by nm), w11]
  · rw [oT.1 _ (by nm), w12]
  · rw [oT.1 _ (by nm), w13]


abbrev chainPre := chainPreG 83000
abbrev sS := sSG 83000
abbrev jS := jSG 83000
abbrev edgeH := edgeHG 83000 84000
abbrev topH := topHG 83000 84000
abbrev vtxH := vtxHG 83000 84000
abbrev chainH := chainHG 83000 84000
def chainHL : List ℕ := [83090, 83095, 83096, 83097, 83098, 83099, 83100, 83101, 83102, 83103,
  83104, 83105, 83106, 83107, 83108, 83109, 83110, 83111, 83112, 83113, 83114, 84009, 84010,
  84011, 84012, 84013, 84014, 84015]
abbrev chainPre_exec := @chainPreG_exec P W c 83000 84000
abbrev sS_exec := @sSG_exec P W c 83000
abbrev jS_exec := @jSG_exec P W c 83000
abbrev edgeH_exec := @edgeHG_exec P W c 83000 84000 (Or.inl (by decide))
abbrev vtxH_exec := @vtxHG_exec P W c 83000 84000 (Or.inl (by decide))

end

end Restore

end Chazelle.Core
