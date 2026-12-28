module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTHoleRam

/-!
# WP-E, the candidate test on the RAM: the holes of a chain model

`chainH` computes the holes of the candidate `x = (e, h)` (registers `83005`, `83006`) in a chain
model from the chain descriptor at `83020` (`C.m`, the top index, the orientation bit), into
`84009 … 84015`:

* inside a tour edge (`h > 0`): the edge `e` and its twin `tourTwin C (e - 6) + 6`;
* at a tour vertex (`h = 0`) of the chain vertex `k`: the vertex holes of the candidates
  `candIdx k + 6`, `candIdx (2m - k) + 6`, and of `2m + 6` if `k` is the top.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim
open Chazelle.Chain (sideE)

variable {B m top bit S i j e : ℕ}

variable {P : Polygon} {W : ℕ} {c : Config}

/-- The descriptor words and the tour step `i = e - 6`. -/
def chainPre : Stmt := block [.constN 83096 2, .addN 83095 83020 83096, .loadN 83097 83095,
  .addN 83095 83095 83023, .loadN 83098 83095, .addN 83095 83095 83023, .loadN 83099 83095,
  .addN 83100 83097 83097, .constN 83101 7, .addN 83090 83100 83101, .constN 83103 6,
  .subN 83104 83005 83103]

/-- The start `S` of the tour (`sideS`). -/
def sS : Stmt := .ifLtN 83099 83023 (.instr (.subN 83102 83100 83098))
  (.ifLtN 83023 83099 (.instr (.subN 83102 83100 83098)) (.instr (.copyN 83102 83098)))

/-- The tour position `j = (S + i) mod 2m` (without sums above `2m`). -/
def jS : Stmt := .instr (.subN 83105 83100 83102) ;;
  .ifLtN 83104 83105 (.instr (.addN 83106 83102 83104))
    (.instr (.subN 83106 83104 83105) ;; condSub 83106 83106 83100)

/-- The holes of a point inside a tour edge. -/
def edgeH : Stmt := .instr (.subN 83107 83100 83023) ;; .instr (.subN 83107 83107 83106) ;;
  candS 83108 83107 83102 83100 ;; .instr (.constN 84009 2) ;;
    .instr (.copyN 84010 83005) ;; .instr (.addN 84011 83005 83023) ;;
      .instr (.addN 84012 83108 83103) ;; .instr (.addN 84013 84012 83023)

/-- The third hole, at the last tour vertex, for the top. -/
def topH : Stmt := .ifLtN 83109 83098 .skip (.ifLtN 83098 83109 .skip
  (.instr (.constN 84009 3) ;; .instr (.addN 84014 83100 83101) ;;
    .instr (.subN 84014 84014 83096) ;; .instr (.constN 84015 0)))

/-- The holes of a chain vertex. -/
def vtxH : Stmt :=
  .ifLtN 83097 83106 (.instr (.subN 83109 83100 83106)) (.instr (.copyN 83109 83106)) ;;
  candS 83110 83109 83102 83100 ;; .instr (.subN 83111 83100 83109) ;;
  candS 83112 83111 83102 83100 ;; .instr (.addN 83113 83110 83103) ;;
  .instr (.addN 83114 83112 83103) ;; .instr (.constN 84009 2) ;;
  .instr (.subN 84010 83113 83023) ;; .instr (.addN 84011 83113 83023) ;;
  nxtS 84011 83090 ;; .instr (.subN 84012 83114 83023) ;;
  .instr (.addN 84013 83114 83023) ;; nxtS 84013 83090 ;; topH

/-- **The holes of the candidate in a chain model.** -/
def chainH : Stmt := chainPre ;; sS ;; jS ;; .ifLtN 83022 83006 edgeH vtxH

/-- The scratch registers of `chainH`. -/
def chainHL : List ℕ := [83090, 83095, 83096, 83097, 83098, 83099, 83100, 83101, 83102, 83103,
  83104, 83105, 83106, 83107, 83108, 83109, 83110, 83111, 83112, 83113, 83114, 84009, 84010,
  84011, 84012, 84013, 84014, 84015]

/-- The start of the tour from the descriptor words. -/
def sOf (m top bit : ℕ) : ℕ := if bit = 1 then top else 2 * m - top

attribute [grind =] sOf

section
variable (hw : WordsBounded W c)
include hw

theorem chainPre_exec (hB : c.nreg 83020 = B)
    (h23 : c.nreg 83023 = 1) (hm : c.nmem (B + 2) = m) (ht : c.nmem (B + 3) = top)
    (hb : c.nmem (B + 4) = bit) (hBW : B + 4 ≤ W) (hmW : 2 * m + 7 ≤ W) :
    ∃ c', ∃ k ≤ 12, Exec P W chainPre c c' k ∧ c'.nreg 83097 = m ∧ c'.nreg 83098 = top ∧
      c'.nreg 83099 = bit ∧ c'.nreg 83100 = 2 * m ∧ c'.nreg 83101 = 7 ∧
      c'.nreg 83090 = 2 * m + 7 ∧ c'.nreg 83096 = 2 ∧ c'.nreg 83103 = 6 ∧
      c'.nreg 83104 = c.nreg 83005 - 6 ∧ Out c c' chainHL := by
  unfold chainPre
  have hB' := hB
  obtain ⟨c'⟩ :
      runsEq P W (block [.constN 83096 2, .addN 83095 83020 83096, .loadN 83097 83095,
        .addN 83095 83095 83023, .loadN 83098 83095, .addN 83095 83095 83023,
        .loadN 83099 83095, .addN 83100 83097 83097, .constN 83101 7,
        .addN 83090 83100 83101, .constN 83103 6, .subN 83104 83005 83103]) c 12 c',
        c'.nreg 83097 = m ∧ c'.nreg 83098 = top ∧ c'.nreg 83099 = bit ∧
        c'.nreg 83100 = 2 * m ∧ c'.nreg 83101 = 7 ∧ c'.nreg 83090 = 2 * m + 7 ∧
        c'.nreg 83096 = 2 ∧ c'.nreg 83103 = 6 ∧ c'.nreg 83104 = c.nreg 83005 - 6 ∧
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

theorem sS_exec (h99 : c.nreg 83099 = bit)
    (h100 : c.nreg 83100 = 2 * m) (h98 : c.nreg 83098 = top) (h23 : c.nreg 83023 = 1) :
    ∃ c', ∃ k ≤ 5, Exec P W sS c c' k ∧ c'.nreg 83102 = sOf m top bit ∧ Out c c' [83102] := by
  unfold sS sOf
  by_cases g1 : c.nreg 83099 < c.nreg 83023
  · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.subN hw 83102 83100 83098)
    refine ⟨c', _, by omega, .ifLtN_true g1 e, ?_, o⟩
    grind
  by_cases g2 : c.nreg 83023 < c.nreg 83099
  · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.subN hw 83102 83100 83098)
    refine ⟨c', _, by omega, .ifLtN_false g1 (.ifLtN_true g2 e), ?_, o⟩
    grind
  · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.copyN hw 83102 83098)
    refine ⟨c', _, by omega, .ifLtN_false g1 (.ifLtN_false g2 e), ?_, o⟩
    grind

theorem jS_exec (_hm : 0 < m) (h102 : c.nreg 83102 = S)
    (h104 : c.nreg 83104 = i) (h100 : c.nreg 83100 = 2 * m) (hS : S ≤ 2 * m) (hi : i ≤ 2 * m)
    (hW : 2 * m ≤ W) :
    ∃ c', ∃ k ≤ 8, Exec P W jS c c' k ∧ c'.nreg 83106 = (S + i) % (2 * m) ∧
      Out c c' [83105, 83106] := by
  obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.subN hw 83105 83100 83102)
  have g : keeps c₁ c [83105] := fun r hr => o₁.1 r (by grind)
  have u : c₁.nreg 83105 = 2 * m - S := by omega
  by_cases hlt : c₁.nreg 83104 < c₁.nreg 83105
  · rwd [g, h104, u] at hlt
    obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.addN e₁.wb_right 83106 83102 83104
      (by grind))
    refine_c₂
  · rwd [g, h104, u] at hlt
    obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.subN e₁.wb_right 83106 83104 83105)
    obtain ⟨c₃, k₃, hk₃, e₃, v₃, o₃⟩ := condSub_exec (P := P) e₂.wb_right 83106 83106 83100
    refine_c₃
    rw [v₃, show c₂.nreg 83106 = S + i - 2 * m by
        grind, show c₂.nreg 83100 = 2 * m by rwd [o₂.1, g, h100]]
    by_cases h2 : S + i - 2 * m < 2 * m
    · rwd [ite_eq_left h2, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt h2]
    · rw [ite_eq_right h2, show S + i = 2 * m + 2 * m by omega, Nat.add_mod_right, Nat.mod_self]
      omega

theorem edgeH_exec (h100 : c.nreg 83100 = 2 * m)
    (h106 : c.nreg 83106 = j) (h102 : c.nreg 83102 = S) (h103 : c.nreg 83103 = 6)
    (h23 : c.nreg 83023 = 1) (h05 : c.nreg 83005 = e) (hj : j < 2 * m) (hS : S ≤ 2 * m)
    (heW : e + 1 ≤ W) (hmW : 2 * m + 7 ≤ W) :
    ∃ c', ∃ k ≤ 12, Exec P W edgeH c c' k ∧ c'.nreg 84009 = 2 ∧ c'.nreg 84010 = e ∧
      c'.nreg 84011 = e + 1 ∧ c'.nreg 84012 = candIdx m S (2 * m - 1 - j) + 6 ∧
      c'.nreg 84013 = candIdx m S (2 * m - 1 - j) + 7 ∧
      Out c c' [83107, 83108, 84009, 84010, 84011, 84012, 84013] := by
  obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.subN hw 83107 83100 83023)
  obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.subN e₁.wb_right 83107 83107 83106)
  have g : keeps c₂ c [83107] := fun r hr => by
    rw [auto o₂.1 r, auto o₁.1 r]
  obtain ⟨c₃, k₃, hk₃, e₃, v₃, o₃⟩ := auto candS_exec (P := P) e₂.wb_right (dst := 83108) (jr := 83107)
    (sr := 83102) (mr := 83100) _ _ _ (by rwd [v₂, v₁, o₁.1, h100, h23, h106])
    _ _ hS
  have g3 : keeps c₃ c [83107, 83108] := fun r h1 h2 => by
    rw [auto o₃.1 r, g r h1]
  obtain ⟨c₄, e₄, v₄, o₄⟩ := out_instr (P := P) (auto Exec.constN e₃.wb_right 84009 2)
  obtain ⟨c₅, e₅, v₅, o₅⟩ := out_instr (P := P) (Exec.copyN e₄.wb_right 84010 83005)
  obtain ⟨c₆, e₆, v₆, o₆⟩ := out_instr (P := P) (Exec.addN e₅.wb_right 84011 83005 83023
    (by rw [o₅.1 _ (by simp), o₄.1 _ (by simp), o₅.1 _ (by simp), o₄.1 _ (by simp),
      auto g3, auto g3, h05, h23]; omega))
  have c1 : keeps c₆ c₃ [84009, 84010, 84011] := fun r a b d => by
    rw [auto o₆.1 r, auto o₅.1 r, auto o₄.1 r]
  obtain ⟨c₇, e₇, v₇, o₇⟩ := out_instr (P := P) (auto Exec.addN e₆.wb_right 84012 83108 83103)
  have b23 : c₇.nreg 83023 = 1 := by rwd [o₇.1, show c₆.nreg 83023 = 1 by grind]
  obtain ⟨c₈, e₈, v₈⟩ := out_instr (P := P) (auto Exec.addN e₇.wb_right 84013 84012 83023)
  have_ex_2

end

theorem candIdx_le (hS : S ≤ 2 * m) (hj : j ≤ 2 * m) : candIdx m S j ≤ 2 * m := by
  grind

theorem vtxH_exec (hw : WordsBounded W c) (h97 : c.nreg 83097 = m)
    (h98 : c.nreg 83098 = top) (h100 : c.nreg 83100 = 2 * m) (h101 : c.nreg 83101 = 7)
    (h96 : c.nreg 83096 = 2) (h90 : c.nreg 83090 = 2 * m + 7) (h103 : c.nreg 83103 = 6)
    (h102 : c.nreg 83102 = S) (h106 : c.nreg 83106 = j) (h23 : c.nreg 83023 = 1)
    (hS : S ≤ 2 * m) (hj : j < 2 * m) (hmW : 2 * m + 7 ≤ W) :
    ∃ c', ∃ k ≤ 60, Exec P W vtxH c c' k ∧
      c'.nreg 84009 = (if sideE m j = top then 3 else 2) ∧
      c'.nreg 84010 = candIdx m S (sideE m j) + 5 ∧
      c'.nreg 84011 = (candIdx m S (sideE m j) + 7) % (2 * m + 7) ∧
      c'.nreg 84012 = candIdx m S (2 * m - sideE m j) + 5 ∧
      c'.nreg 84013 = (candIdx m S (2 * m - sideE m j) + 7) % (2 * m + 7) ∧
      (sideE m j = top → c'.nreg 84014 = 2 * m + 5 ∧ c'.nreg 84015 = 0) ∧
      Out c c' chainHL := by
  set k := sideE m j with hkd
  have hkm : k ≤ m := by grind
  -- the chain vertex
  obtain ⟨c₁, k₁, hk₁, e₁, v₁, o₁⟩ : ∃ c₁, ∃ k₁ ≤ 3, Exec P W (.ifLtN 83097 83106
      (.instr (.subN 83109 83100 83106)) (.instr (.copyN 83109 83106))) c c₁ k₁ ∧
      c₁.nreg 83109 = k ∧ Out c c₁ [83109] := by
    by_cases g : c.nreg 83097 < c.nreg 83106
    · obtain ⟨c', e, v, o⟩ := out_instr (Exec.subN hw 83109 83100 83106)
      refine ⟨c', _, by omega, .ifLtN_true g e, ?_, o⟩
      grind
    · obtain ⟨c', e, v, o⟩ := out_instr (Exec.copyN hw 83109 83106)
      refine ⟨c', _, by omega, .ifLtN_false g e, ?_, o⟩
      grind
  have i1 : keeps c₁ c [83109] := fun r hr => o₁.1 r (by grind)
  obtain ⟨c₂, k₂, hk₂, e₂, v₂, o₂⟩ := candS_exec (P := P) e₁.wb_right (dst := 83110) (sr := 83102) (mr := 83100) (by omega) (by omega) (by omega) v₁
    (by grind) (by grind) hS (by omega) (by omega)
  have o12 := o₁.trans o₂
  obtain ⟨c₃, e₃, v₃, o₃⟩ := out_instr (P := P) (Exec.subN e₂.wb_right 83111 83100 83109)
  have o13 := o12.trans o₃
  obtain ⟨c₄, k₄, hk₄, e₄, v₄, o₄⟩ := candS_exec (P := P) e₃.wb_right (dst := 83112)
    (jr := 83111) (sr := 83102) (mr := 83100) (by omega) (by omega) (by omega) (by rwd [v₃, o12.1, h100, o₂.1, v₁])
    (by rwd [o13.1, h102]) (by rwd [o13.1, h100]) hS (by omega) (by omega)
  have_o14
  have a110 : c₄.nreg 83110 = candIdx m S k := by rwd [o₄.1, o₃.1, v₂]
  obtain ⟨c₅, e₅, v₅, o₅⟩ := out_instr (P := P) (Exec.addN e₄.wb_right 83113 83110 83103
    (by rw [a110, o14.1 _ (by simp), h103]; omega))
  have o15 := o14.trans o₅
  have a112 : c₅.nreg 83112 = candIdx m S (2 * m - k) := by rwd [o₅.1, v₄]
  obtain ⟨c₆, e₆, v₆, o₆⟩ := out_instr (P := P) (Exec.addN e₅.wb_right 83114 83112 83103
    (by rw [a112, o15.1 _ (by simp), h103]; omega))
  have o16 := o15.trans o₆
  have q113 : c₆.nreg 83113 = candIdx m S k + 6 := by
    rwd [o₆.1, v₅, a110, o14.1, h103]
  have q114 : c₆.nreg 83114 = candIdx m S (2 * m - k) + 6 := by
    rwd [v₆, a112, o15.1, h103]
  obtain ⟨c₇, e₇, v₇, o₇⟩ := out_instr (P := P) (Exec.constN e₆.wb_right 84009 2 (by omega))
  obtain ⟨c₈, e₈, v₈, o₈⟩ := out_instr (P := P) (Exec.subN e₇.wb_right 84010 83113 83023)
  have o18 := (o16.trans o₇).trans o₈
  obtain ⟨c₉, e₉, v₉, o₉⟩ := out_instr (P := P) (Exec.addN e₈.wb_right 84011 83113 83023
    (by rw [o₈.1 _ (by simp), o₇.1 _ (by simp), q113, o18.1 _ (by simp), h23]; omega))
  obtain ⟨c₁₀, k₁₀, hk₁₀, e₁₀, v₁₀, o₁₀⟩ := nxtS_exec (P := P) e₉.wb_right 84011 83090
  have o110 := (o18.trans o₉).trans o₁₀
  have g113 : c₉.nreg 83113 = candIdx m S k + 6 := by
    rwd [o₉.1, o₈.1, o₇.1, q113]
  have g23 : ∀ {cc : Config} {L : List ℕ}, Out c cc L → 83023 ∉ L → cc.nreg 83023 = 1 :=
    fun o h => by rw [o.1 _ h, h23]
  obtain ⟨c₁₁, e₁₁, v₁₁, o₁₁⟩ := out_instr (P := P) (Exec.subN e₁₀.wb_right 84012 83114 83023)
  obtain ⟨c₁₂, e₁₂, v₁₂, o₁₂⟩ := out_instr (P := P) (Exec.addN e₁₁.wb_right 84013 83114 83023
    (by rw [o₁₁.1 _ (by simp), o₁₀.1 _ (by simp), o₉.1 _ (by simp), o₈.1 _ (by simp),
      o₇.1 _ (by simp), q114, g23 (o110.trans o₁₁) (by simp)]; omega))
  obtain ⟨c₁₃, k₁₃, hk₁₃, e₁₃, v₁₃, o₁₃⟩ := nxtS_exec (P := P) e₁₂.wb_right 84013 83090
  have o113 := ((o110.trans o₁₁).trans o₁₂).trans o₁₃
  have g114 : c₁₀.nreg 83114 = candIdx m S (2 * m - k) + 6 := by
    rwd [o₁₀.1, o₉.1, o₈.1, o₇.1, q114]
  -- the values of the two vertex holes
  have w09 : c₁₃.nreg 84009 = 2 := by
    rwd [o₁₃.1, o₁₂.1, o₁₁.1, o₁₀.1,
      o₉.1, o₈.1, v₇]
  -- the third hole
  have b109 : c₁₃.nreg 83109 = k := by
    rw_trans
  have b98 : c₁₃.nreg 83098 = top := by rwd [o113.1, h98]
  have b100 : c₁₃.nreg 83100 = 2 * m := by rwd [o113.1, h100]
  have b101 : c₁₃.nreg 83101 = 7 := by rwd [o113.1, h101]
  obtain ⟨cT, kT, hkT, eT, t09, t1415, oT⟩ : ∃ cT, ∃ kT ≤ 8, Exec P W topH c₁₃ cT kT ∧
      cT.nreg 84009 = (if k = top then 3 else 2) ∧
      (k = top → cT.nreg 84014 = 2 * m + 5 ∧ cT.nreg 84015 = 0) ∧
      Out c₁₃ cT [84009, 84014, 84015] := by
    unfold topH
    by_cases g1 : c₁₃.nreg 83109 < c₁₃.nreg 83098
    · refine ⟨c₁₃, _, by omega, .ifLtN_true g1 (.skip e₁₃.wb_right), ?_, fun h => ?_, Out.refl _ _⟩
      · rwd [w09, ite_eq_right]
      omega
    by_cases g2 : c₁₃.nreg 83098 < c₁₃.nreg 83109
    · refine ⟨c₁₃, _, by omega, .ifLtN_false g1 (.ifLtN_true g2 (.skip e₁₃.wb_right)), ?_,
        fun h => ?_, Out.refl _ _⟩
      · rwd [w09, ite_eq_right]
      omega
    obtain ⟨d₁, f₁, u₁, p₁⟩ := out_instr (Exec.constN e₁₃.wb_right 84009 3 (by omega))
    obtain ⟨d₂, f₂, u₂, p₂⟩ := out_instr (Exec.addN f₁.wb_right 84014 83100 83101
      (by rw [p₁.1 _ (by simp), p₁.1 _ (by simp), b100, b101]; omega))
    obtain ⟨d₃, f₃, u₃, p₃⟩ := out_instr (Exec.subN f₂.wb_right 84014 84014 83096)
    obtain ⟨d₄, f₄, u₄, p₄⟩ := out_instr (Exec.constN f₃.wb_right 84015 0 (Nat.zero_le _))
    refine_d₄
    · rwd [p₄.1, p₃.1, p₂.1, u₁, ite_eq_left]
    · rw [p₄.1 _ (by simp), u₃, u₂, p₂.1 _ (by simp), p₁.1 _ (by simp), p₁.1 _ (by simp),
        b100, b101, p₁.1 _ (by simp), show c₁₃.nreg 83096 = 2 by rwd [o113.1, h96]]; omega
    omega
  have_ex
  · rwd [oT.1, show c₁₃.nreg 84010 = candIdx m S k + 5 by
        rw [o₁₃.1 _ (by simp), o₁₂.1 _ (by simp), o₁₁.1 _ (by simp), o₁₀.1 _ (by simp),
          o₉.1 _ (by simp), v₈, o₇.1 _ (by simp), q113, g23 (o16.trans o₇) (by simp)]; omega]
  · rwd [oT.1, show c₁₃.nreg 84011 = (candIdx m S k + 7) % (2 * m + 7) by
        rwd [o₁₃.1, o₁₂.1, o₁₁.1, v₁₀, show c₉.nreg 84011 = candIdx m S k + 7 by
            rwd [v₉, o₈.1, o₇.1, q113, g23], show c₉.nreg 83090 = 2 * m + 7 by rw [(o18.trans o₉).1 _ (by simp), h90],
          show candIdx m S k + 7 = candIdx m S k + 6 + 1 by ring]
        exact auto wrap_succ]
  · rwd [oT.1, show c₁₃.nreg 84012 = candIdx m S (2 * m - k) + 5 by
        rw [o₁₃.1 _ (by simp), o₁₂.1 _ (by simp), v₁₁, g114, g23 o110 (by simp)]; omega]
  · rwd [oT.1, show c₁₃.nreg 84013 = (candIdx m S (2 * m - k) + 7) % (2 * m + 7) by
        rw [v₁₃, show c₁₂.nreg 84013 = candIdx m S (2 * m - k) + 7 by
            rwd [v₁₂, o₁₁.1, g114, g23 (o110.trans o₁₁) (by simp)], show c₁₂.nreg 83090 = 2 * m + 7 by
            rw [((o110.trans o₁₁).trans o₁₂).1 _ (by simp), h90], show candIdx m S (2 * m - k) + 7 = candIdx m S (2 * m - k) + 6 + 1
          by ring]
        exact auto wrap_succ]
  · intro_r_3
