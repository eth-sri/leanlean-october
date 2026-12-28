module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoHoleRam

/-!
# The sweep RAM (WP-D), answers: the holes of a chain model (copied from WP-E, renumbered)

`chainH` computes the holes of the candidate `x = (e, h)` (registers `243005`, `243006`) in a chain
model from the chain descriptor at `243020` (`C.m`, the top index, the orientation bit), into
`241309 … 241315`:

* inside a tour edge (`h > 0`): the edge `e` and its twin `tourTwin C (e - 6) + 6`;
* at a tour vertex (`h = 0`) of the chain vertex `k`: the vertex holes of the candidates
  `candIdx k + 6`, `candIdx (2m - k) + 6`, and of `2m + 6` if `k` is the top.
-/

namespace Chazelle.Core.SweepIo

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim
open Chazelle.Chain (sideE)

variable {B m top bit S i j e : ℕ}

variable {P : Polygon} {W : ℕ} {c : Config}

/-- The descriptor words and the tour step `i = e - 6`. -/
def chainPre : Stmt := block [.constN 243096 2, .addN 243095 243020 243096, .loadN 243097 243095,
  .addN 243095 243095 243023, .loadN 243098 243095, .addN 243095 243095 243023, .loadN 243099 243095,
  .addN 243100 243097 243097, .constN 243101 7, .addN 243090 243100 243101, .constN 243103 6,
  .subN 243104 243005 243103]

/-- The start `S` of the tour (`sideS`). -/
def sS : Stmt := .ifLtN 243099 243023 (.instr (.subN 243102 243100 243098))
  (.ifLtN 243023 243099 (.instr (.subN 243102 243100 243098)) (.instr (.copyN 243102 243098)))

/-- The tour position `j = (S + i) mod 2m` (without sums above `2m`). -/
def jS : Stmt := .instr (.subN 243105 243100 243102) ;;
  .ifLtN 243104 243105 (.instr (.addN 243106 243102 243104))
    (.instr (.subN 243106 243104 243105) ;; condSub 243106 243106 243100)

/-- The holes of a point inside a tour edge. -/
def edgeH : Stmt := .instr (.subN 243107 243100 243023) ;; .instr (.subN 243107 243107 243106) ;;
  candS 243108 243107 243102 243100 ;; .instr (.constN 241309 2) ;;
    .instr (.copyN 241310 243005) ;; .instr (.addN 241311 243005 243023) ;;
      .instr (.addN 241312 243108 243103) ;; .instr (.addN 241313 241312 243023)

/-- The third hole, at the last tour vertex, for the top. -/
def topH : Stmt := .ifLtN 243109 243098 .skip (.ifLtN 243098 243109 .skip
  (.instr (.constN 241309 3) ;; .instr (.addN 241314 243100 243101) ;;
    .instr (.subN 241314 241314 243096) ;; .instr (.constN 241315 0)))

/-- The holes of a chain vertex. -/
def vtxH : Stmt :=
  .ifLtN 243097 243106 (.instr (.subN 243109 243100 243106)) (.instr (.copyN 243109 243106)) ;;
  candS 243110 243109 243102 243100 ;; .instr (.subN 243111 243100 243109) ;;
  candS 243112 243111 243102 243100 ;; .instr (.addN 243113 243110 243103) ;;
  .instr (.addN 243114 243112 243103) ;; .instr (.constN 241309 2) ;;
  .instr (.subN 241310 243113 243023) ;; .instr (.addN 241311 243113 243023) ;;
  nxtS 241311 243090 ;; .instr (.subN 241312 243114 243023) ;;
  .instr (.addN 241313 243114 243023) ;; nxtS 241313 243090 ;; topH

/-- **The holes of the candidate in a chain model.** -/
def chainH : Stmt := chainPre ;; sS ;; jS ;; .ifLtN 243022 243006 edgeH vtxH

/-- The scratch registers of `chainH`. -/
def chainHL : List ℕ := [243090, 243095, 243096, 243097, 243098, 243099, 243100, 243101, 243102, 243103,
  243104, 243105, 243106, 243107, 243108, 243109, 243110, 243111, 243112, 243113, 243114, 241309, 241310,
  241311, 241312, 241313, 241314, 241315]

/-- The start of the tour from the descriptor words. -/
def sOf (m top bit : ℕ) : ℕ := if bit = 1 then top else 2 * m - top

attribute [grind =] sOf

section
variable (hw : WordsBounded W c)
include hw

theorem chainPre_exec (hB : c.nreg 243020 = B)
    (h23 : c.nreg 243023 = 1) (hm : c.nmem (B + 2) = m) (ht : c.nmem (B + 3) = top)
    (hb : c.nmem (B + 4) = bit) (hBW : B + 4 ≤ W) (hmW : 2 * m + 7 ≤ W) :
    ∃ c', ∃ k ≤ 12, Exec P W chainPre c c' k ∧ c'.nreg 243097 = m ∧ c'.nreg 243098 = top ∧
      c'.nreg 243099 = bit ∧ c'.nreg 243100 = 2 * m ∧ c'.nreg 243101 = 7 ∧
      c'.nreg 243090 = 2 * m + 7 ∧ c'.nreg 243096 = 2 ∧ c'.nreg 243103 = 6 ∧
      c'.nreg 243104 = c.nreg 243005 - 6 ∧ Out c c' chainHL := by
  unfold chainPre
  have hB' := hB
  obtain ⟨c'⟩ :
      runsEq P W (block [.constN 243096 2, .addN 243095 243020 243096, .loadN 243097 243095,
        .addN 243095 243095 243023, .loadN 243098 243095, .addN 243095 243095 243023,
        .loadN 243099 243095, .addN 243100 243097 243097, .constN 243101 7,
        .addN 243090 243100 243101, .constN 243103 6, .subN 243104 243005 243103]) c 12 c',
        c'.nreg 243097 = m ∧ c'.nreg 243098 = top ∧ c'.nreg 243099 = bit ∧
        c'.nreg 243100 = 2 * m ∧ c'.nreg 243101 = 7 ∧ c'.nreg 243090 = 2 * m + 7 ∧
        c'.nreg 243096 = 2 ∧ c'.nreg 243103 = 6 ∧ c'.nreg 243104 = c.nreg 243005 - 6 ∧
        (agreesOn r c' c, r ∉ chainHL) ∧ c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧
        c'.rmem = c.rmem ∧ c'.output = c.output := by
    exec_block_disch
    · simp_disch_5
    · grind
    · grind
    · grind
    · simp_disch_2
    · grind
    · simp_disch_2
    · grind
    · grind
    · simp only [chainHL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp_disch
  grind [Out]

theorem sS_exec (h99 : c.nreg 243099 = bit)
    (h100 : c.nreg 243100 = 2 * m) (h98 : c.nreg 243098 = top) (h23 : c.nreg 243023 = 1) :
    ∃ c', ∃ k ≤ 5, Exec P W sS c c' k ∧ c'.nreg 243102 = sOf m top bit ∧ Out c c' [243102] := by
  unfold sS sOf
  by_cases g1 : c.nreg 243099 < c.nreg 243023
  · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.subN hw 243102 243100 243098)
    refine ⟨c', _, by omega, .ifLtN_true g1 e, ?_, o⟩
    grind
  by_cases g2 : c.nreg 243023 < c.nreg 243099
  · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.subN hw 243102 243100 243098)
    refine ⟨c', _, by omega, .ifLtN_false g1 (.ifLtN_true g2 e), ?_, o⟩
    grind
  · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.copyN hw 243102 243098)
    refine ⟨c', _, by omega, .ifLtN_false g1 (.ifLtN_false g2 e), ?_, o⟩
    grind

theorem jS_exec (_hm : 0 < m) (h102 : c.nreg 243102 = S)
    (h104 : c.nreg 243104 = i) (h100 : c.nreg 243100 = 2 * m) (hS : S ≤ 2 * m) (hi : i ≤ 2 * m)
    (hW : 2 * m ≤ W) :
    ∃ c', ∃ k ≤ 8, Exec P W jS c c' k ∧ c'.nreg 243106 = (S + i) % (2 * m) ∧
      Out c c' [243105, 243106] := by
  obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.subN hw 243105 243100 243102)
  have g : keeps c₁ c [243105] := fun r hr => o₁.1 r (by grind)
  have u : c₁.nreg 243105 = 2 * m - S := by omega
  by_cases hlt : c₁.nreg 243104 < c₁.nreg 243105
  · rwd [g, h104, u] at hlt
    obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.addN e₁.wb_right 243106 243102 243104
      (by grind))
    refine_c₂
  · rwd [g, h104, u] at hlt
    obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.subN e₁.wb_right 243106 243104 243105)
    obtain ⟨c₃, k₃, hk₃, e₃, v₃, o₃⟩ := condSub_exec (P := P) e₂.wb_right 243106 243106 243100
    refine_c₃
    rw [v₃, show c₂.nreg 243106 = S + i - 2 * m by
        grind, show c₂.nreg 243100 = 2 * m by rwd [o₂.1, g, h100]]
    by_cases h2 : S + i - 2 * m < 2 * m
    · rwd [ite_eq_left h2, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt h2]
    · rw [ite_eq_right h2, show S + i = 2 * m + 2 * m by omega, Nat.add_mod_right, Nat.mod_self]
      omega

theorem edgeH_exec (h100 : c.nreg 243100 = 2 * m)
    (h106 : c.nreg 243106 = j) (h102 : c.nreg 243102 = S) (h103 : c.nreg 243103 = 6)
    (h23 : c.nreg 243023 = 1) (h05 : c.nreg 243005 = e) (hj : j < 2 * m) (hS : S ≤ 2 * m)
    (heW : e + 1 ≤ W) (hmW : 2 * m + 7 ≤ W) :
    ∃ c', ∃ k ≤ 12, Exec P W edgeH c c' k ∧ c'.nreg 241309 = 2 ∧ c'.nreg 241310 = e ∧
      c'.nreg 241311 = e + 1 ∧ c'.nreg 241312 = candIdx m S (2 * m - 1 - j) + 6 ∧
      c'.nreg 241313 = candIdx m S (2 * m - 1 - j) + 7 ∧
      Out c c' [243107, 243108, 241309, 241310, 241311, 241312, 241313] := by
  obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.subN hw 243107 243100 243023)
  obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.subN e₁.wb_right 243107 243107 243106)
  have g : keeps c₂ c [243107] := fun r hr => by
    rw [auto o₂.1 r, auto o₁.1 r]
  obtain ⟨c₃, k₃, hk₃, e₃, v₃, o₃⟩ := auto candS_exec (P := P) e₂.wb_right (dst := 243108)
    (sr := 243102) (mr := 243100) _ _ _ (show c₂.nreg 243107 = 2 * m - 1 - j by
      rwd [v₂, v₁, o₁.1, h100, h23, h106])
    _ _ hS
  have g3 : keeps c₃ c [243107, 243108] := fun r h1 h2 => by
    rw [auto o₃.1 r, g r h1]
  obtain ⟨c₄, e₄, v₄, o₄⟩ := out_instr (P := P) (auto Exec.constN e₃.wb_right 241309 2)
  obtain ⟨c₅, e₅, v₅, o₅⟩ := out_instr (P := P) (Exec.copyN e₄.wb_right 241310 243005)
  obtain ⟨c₆, e₆, v₆, o₆⟩ := out_instr (P := P) (Exec.addN e₅.wb_right 241311 243005 243023
    (by rw [o₅.1 _ (by simp), o₄.1 _ (by simp), o₅.1 _ (by simp), o₄.1 _ (by simp),
      auto g3, auto g3, h05, h23]; omega))
  have c1 : keeps c₆ c₃ [241309, 241310, 241311] := fun r a b d => by
    rw [auto o₆.1 r, auto o₅.1 r, auto o₄.1 r]
  obtain ⟨c₇, e₇, v₇, o₇⟩ := out_instr (P := P) (auto Exec.addN e₆.wb_right 241312 243108 243103)
  have b23 : c₇.nreg 243023 = 1 := by rwd [o₇.1, show c₆.nreg 243023 = 1 by grind]
  obtain ⟨c₈, e₈, v₈⟩ := out_instr (P := P) (auto Exec.addN e₇.wb_right 241313 241312 243023)
  have_ex_2

end

theorem candIdx_le (hS : S ≤ 2 * m) (hj : j ≤ 2 * m) : candIdx m S j ≤ 2 * m := by
  grind

theorem vtxH_exec (hw : WordsBounded W c) (h97 : c.nreg 243097 = m)
    (h98 : c.nreg 243098 = top) (h100 : c.nreg 243100 = 2 * m) (h101 : c.nreg 243101 = 7)
    (h96 : c.nreg 243096 = 2) (h90 : c.nreg 243090 = 2 * m + 7) (h103 : c.nreg 243103 = 6)
    (h102 : c.nreg 243102 = S) (h106 : c.nreg 243106 = j) (h23 : c.nreg 243023 = 1)
    (hS : S ≤ 2 * m) (hj : j < 2 * m) (hmW : 2 * m + 7 ≤ W) :
    ∃ c', ∃ k ≤ 60, Exec P W vtxH c c' k ∧
      c'.nreg 241309 = (if sideE m j = top then 3 else 2) ∧
      c'.nreg 241310 = candIdx m S (sideE m j) + 5 ∧
      c'.nreg 241311 = (candIdx m S (sideE m j) + 7) % (2 * m + 7) ∧
      c'.nreg 241312 = candIdx m S (2 * m - sideE m j) + 5 ∧
      c'.nreg 241313 = (candIdx m S (2 * m - sideE m j) + 7) % (2 * m + 7) ∧
      (sideE m j = top → c'.nreg 241314 = 2 * m + 5 ∧ c'.nreg 241315 = 0) ∧
      Out c c' chainHL := by
  set k := sideE m j with hkd
  have hkm : k ≤ m := by grind
  -- the chain vertex
  obtain ⟨c₁, k₁, hk₁, e₁, v₁, o₁⟩ : ∃ c₁, ∃ k₁ ≤ 3, Exec P W (.ifLtN 243097 243106
      (.instr (.subN 243109 243100 243106)) (.instr (.copyN 243109 243106))) c c₁ k₁ ∧
      c₁.nreg 243109 = k ∧ Out c c₁ [243109] := by
    by_cases g : c.nreg 243097 < c.nreg 243106
    · obtain ⟨c', e, v, o⟩ := out_instr (Exec.subN hw 243109 243100 243106)
      refine ⟨c', _, by omega, .ifLtN_true g e, ?_, o⟩
      grind
    · obtain ⟨c', e, v, o⟩ := out_instr (Exec.copyN hw 243109 243106)
      refine ⟨c', _, by omega, .ifLtN_false g e, ?_, o⟩
      grind
  have i1 : keeps c₁ c [243109] := fun r hr => o₁.1 r (by grind)
  obtain ⟨c₂, k₂, hk₂, e₂, v₂, o₂⟩ := candS_exec (P := P) e₁.wb_right (dst := 243110) (sr := 243102) (mr := 243100) (by omega) (by omega) (by omega) v₁
    (by grind) (by grind) hS (by omega) (by omega)
  have o12 := o₁.trans o₂
  obtain ⟨c₃, e₃, v₃, o₃⟩ := out_instr (P := P) (Exec.subN e₂.wb_right 243111 243100 243109)
  have o13 := o12.trans o₃
  obtain ⟨c₄, k₄, hk₄, e₄, v₄, o₄⟩ := candS_exec (P := P) e₃.wb_right (dst := 243112) (sr := 243102) (mr := 243100) (by omega) (by omega) (by omega) (show c₃.nreg 243111 = 2 * m - k by
      rwd [v₃, o12.1, h100, o₂.1, v₁])
    (by rwd [o13.1, h102]) (by rwd [o13.1, h100]) hS (by omega) (by omega)
  have_o14
  have a110 : c₄.nreg 243110 = candIdx m S k := by rwd [o₄.1, o₃.1, v₂]
  obtain ⟨c₅, e₅, v₅, o₅⟩ := out_instr (P := P) (Exec.addN e₄.wb_right 243113 243110 243103
    (by rw [a110, o14.1 _ (by simp), h103]; omega))
  have o15 := o14.trans o₅
  have a112 : c₅.nreg 243112 = candIdx m S (2 * m - k) := by rwd [o₅.1, v₄]
  obtain ⟨c₆, e₆, v₆, o₆⟩ := out_instr (P := P) (Exec.addN e₅.wb_right 243114 243112 243103
    (by rw [a112, o15.1 _ (by simp), h103]; omega))
  have o16 := o15.trans o₆
  have q113 : c₆.nreg 243113 = candIdx m S k + 6 := by
    rwd [o₆.1, v₅, a110, o14.1, h103]
  have q114 : c₆.nreg 243114 = candIdx m S (2 * m - k) + 6 := by
    rwd [v₆, a112, o15.1, h103]
  obtain ⟨c₇, e₇, v₇, o₇⟩ := out_instr (P := P) (Exec.constN e₆.wb_right 241309 2 (by omega))
  obtain ⟨c₈, e₈, v₈, o₈⟩ := out_instr (P := P) (Exec.subN e₇.wb_right 241310 243113 243023)
  have o18 := (o16.trans o₇).trans o₈
  obtain ⟨c₉, e₉, v₉, o₉⟩ := out_instr (P := P) (Exec.addN e₈.wb_right 241311 243113 243023
    (by rw [o₈.1 _ (by simp), o₇.1 _ (by simp), q113, o18.1 _ (by simp), h23]; omega))
  obtain ⟨c₁₀, k₁₀, hk₁₀, e₁₀, v₁₀, o₁₀⟩ := nxtS_exec (P := P) e₉.wb_right 241311 243090
  have o110 := (o18.trans o₉).trans o₁₀
  have g113 : c₉.nreg 243113 = candIdx m S k + 6 := by
    rwd [o₉.1, o₈.1, o₇.1, q113]
  have g23 : ∀ {cc : Config} {L : List ℕ}, Out c cc L → 243023 ∉ L → cc.nreg 243023 = 1 :=
    fun o h => by rw [o.1 _ h, h23]
  obtain ⟨c₁₁, e₁₁, v₁₁, o₁₁⟩ := out_instr (P := P) (Exec.subN e₁₀.wb_right 241312 243114 243023)
  obtain ⟨c₁₂, e₁₂, v₁₂, o₁₂⟩ := out_instr (P := P) (Exec.addN e₁₁.wb_right 241313 243114 243023
    (by rw [o₁₁.1 _ (by simp), o₁₀.1 _ (by simp), o₉.1 _ (by simp), o₈.1 _ (by simp),
      o₇.1 _ (by simp), q114, g23 (o110.trans o₁₁) (by simp)]; omega))
  obtain ⟨c₁₃, k₁₃, hk₁₃, e₁₃, v₁₃, o₁₃⟩ := nxtS_exec (P := P) e₁₂.wb_right 241313 243090
  have o113 := ((o110.trans o₁₁).trans o₁₂).trans o₁₃
  have g114 : c₁₀.nreg 243114 = candIdx m S (2 * m - k) + 6 := by
    rwd [o₁₀.1, o₉.1, o₈.1, o₇.1, q114]
  -- the values of the two vertex holes
  have w09 : c₁₃.nreg 241309 = 2 := by
    rwd [o₁₃.1, o₁₂.1, o₁₁.1, o₁₀.1,
      o₉.1, o₈.1, v₇]
  -- the third hole
  have b109 : c₁₃.nreg 243109 = k := by
    rw_trans
  have b98 : c₁₃.nreg 243098 = top := by rwd [o113.1, h98]
  have hW13 := e₁₃.wb_right
  have b100 : c₁₃.nreg 243100 = 2 * m := by rwd [o113.1, h100]
  have b101 : c₁₃.nreg 243101 = 7 := by rwd [o113.1, h101]
  obtain ⟨cT, kT, hkT, eT, t09, t1415, oT⟩ : ∃ cT, ∃ kT ≤ 8, Exec P W topH c₁₃ cT kT ∧
      cT.nreg 241309 = (if k = top then 3 else 2) ∧
      (k = top → cT.nreg 241314 = 2 * m + 5 ∧ cT.nreg 241315 = 0) ∧
      Out c₁₃ cT [241309, 241314, 241315] := by
    unfold topH
    by_cases g1 : c₁₃.nreg 243109 < c₁₃.nreg 243098
    · refine ⟨c₁₃, _, by omega, .ifLtN_true g1 (.skip hW13), ?_, fun h => ?_, Out.refl _ _⟩
      · rwd [w09, ite_eq_right]
      omega
    by_cases g2 : c₁₃.nreg 243098 < c₁₃.nreg 243109
    · refine ⟨c₁₃, _, by omega, .ifLtN_false g1 (.ifLtN_true g2 (.skip hW13)), ?_,
        fun h => ?_, Out.refl _ _⟩
      · rwd [w09, ite_eq_right]
      omega
    obtain ⟨d₁, f₁, u₁, p₁⟩ := out_instr (Exec.constN hW13 241309 3 (by omega))
    obtain ⟨d₂, f₂, u₂, p₂⟩ := out_instr (Exec.addN f₁.wb_right 241314 243100 243101
      (by rw [p₁.1 _ (by simp), p₁.1 _ (by simp), b100, b101]; omega))
    obtain ⟨d₃, f₃, u₃, p₃⟩ := out_instr (Exec.subN f₂.wb_right 241314 241314 243096)
    obtain ⟨d₄, f₄, u₄, p₄⟩ := out_instr (Exec.constN f₃.wb_right 241315 0 (Nat.zero_le _))
    refine_d₄
    · rwd [p₄.1, p₃.1, p₂.1, u₁, auto ite_eq_left]
    · rw [p₄.1 _ (by simp), u₃, u₂, p₂.1 _ (by simp), p₁.1 _ (by simp), p₁.1 _ (by simp),
        b100, b101, p₁.1 _ (by simp), show c₁₃.nreg 243096 = 2 by rwd [o113.1, h96]]; omega
    omega
  have_ex
  · rwd [oT.1, show c₁₃.nreg 241310 = candIdx m S k + 5 by
        rw [o₁₃.1 _ (by simp), o₁₂.1 _ (by simp), o₁₁.1 _ (by simp), o₁₀.1 _ (by simp),
          o₉.1 _ (by simp), v₈, o₇.1 _ (by simp), q113, g23 (o16.trans o₇) (by simp)]; omega]
  · rwd [oT.1, show c₁₃.nreg 241311 = (candIdx m S k + 7) % (2 * m + 7) by
        rwd [o₁₃.1, o₁₂.1, o₁₁.1, v₁₀, show c₉.nreg 241311 = candIdx m S k + 7 by
            rwd [v₉, o₈.1, o₇.1, q113, g23], show c₉.nreg 243090 = 2 * m + 7 by rw [(o18.trans o₉).1 _ (by simp), h90],
          show candIdx m S k + 7 = candIdx m S k + 6 + 1 by ring]
        exact auto wrap_succ]
  · rwd [oT.1, show c₁₃.nreg 241312 = candIdx m S (2 * m - k) + 5 by
        rw [o₁₃.1 _ (by simp), o₁₂.1 _ (by simp), v₁₁, g114, g23 o110 (by simp)]; omega]
  · rwd [oT.1, show c₁₃.nreg 241313 = (candIdx m S (2 * m - k) + 7) % (2 * m + 7) by
        rw [v₁₃, show c₁₂.nreg 241313 = candIdx m S (2 * m - k) + 7 by
            rwd [v₁₂, o₁₁.1, g114, g23 (o110.trans o₁₁) (by simp)], show c₁₂.nreg 243090 = 2 * m + 7 by
            rw [((o110.trans o₁₁).trans o₁₂).1 _ (by simp), h90], show candIdx m S (2 * m - k) + 7 = candIdx m S (2 * m - k) + 6 + 1
          by ring]
        exact auto wrap_succ]
  · intro_r_3
