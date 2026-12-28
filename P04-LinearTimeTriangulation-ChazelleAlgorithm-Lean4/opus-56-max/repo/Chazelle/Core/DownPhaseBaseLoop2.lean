module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseBaseLoop1

/-!
# Down phase, A1 (RAM, part 3): the event pass

`dLoop2` runs over the `2K` event codes of `E` (at `SE`); code `c` with table word
`v = X[c] = tbl c > 0` is kept and `v - 1 = newCode c` is appended at `SE'`.  After `t` events the
new list holds `dropE li n L (E.take t)` (`mem2`, invariant `Inv2`).
-/

namespace Chazelle.Core.DownBase

open Machine Machine.Stmt Programs

@[expose] public section

variable {li : Bool} {n t SE' SE X : ℕ} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {m₁ m : ℕ → ℕ}
  {c₁ d : Config}

/-- One more event of the renumbered list. -/
theorem dropE_take_succ
    (ht : t < E.length) :
    dropE li n L (E.take (t + 1)) = dropE li n L (E.take t) ++
      if keptC li n L (E.getD t 0) then [newCode li n L (E.getD t 0)] else [] := by
  unfold dropE
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.filter_append,
    List.map_append, show E.getD t 0 = E[t] by
      grind]
  grind

theorem dropE_take_length_le (t : ℕ) :
    (dropE li n L (E.take t)).length ≤ t := by
  grind [dropE]

/-- The memory after `t` events. -/
def mem2 (m₁ : ℕ → ℕ) (li : Bool) (n : ℕ) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (SE' t a : ℕ) :
    ℕ :=
  if SE' ≤ a ∧ a < SE' + (dropE li n L (E.take t)).length then
    (dropE li n L (E.take t)).getD (a - SE') 0
  else m₁ a

theorem mem2_keep
    (hm : ∀ a, m a = mem2 m₁ li n L E SE' t a) (ht : t < E.length)
    (hk : keptC li n L (E.getD t 0) = true) (a : ℕ) :
    (if a = SE' + (dropE li n L (E.take t)).length then newCode li n L (E.getD t 0) else m a) =
      mem2 m₁ li n L E SE' (t + 1) a := by
  grind [mem2, dropE_take_succ]

theorem mem2_skip
    (hm : ∀ a, m a = mem2 m₁ li n L E SE' t a) (ht : t < E.length)
    (hk : keptC li n L (E.getD t 0) = false) (a : ℕ) : m a = mem2 m₁ li n L E SE' (t + 1) a := by
  grind [mem2, dropE_take_succ]

/-- The invariant of the event pass. -/
structure Inv2 (m₁ : ℕ → ℕ) (li : Bool) (n : ℕ) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ)
    (SE X SE' : ℕ) (c₁ d : Config) : Prop where
  t_le : d.nreg 200130 ≤ E.length
  r136 : d.nreg 200136 = E.length
  r131 : d.nreg 200131 = SE + d.nreg 200130
  r134 : d.nreg 200134 = SE' + (dropE li n L (E.take (d.nreg 200130))).length
  r121 : d.nreg 200121 = X
  r100 : d.nreg 200100 = 1
  r101 : d.nreg 200101 = 0
  fr : ∀ r, (r < 200130 ∨ 200135 < r) → d.nreg r = c₁.nreg r
  rr : d.rreg = c₁.rreg
  rm : d.rmem = c₁.rmem
  out : d.output = c₁.output
  mem : ∀ a, d.nmem a = mem2 m₁ li n L E SE' (d.nreg 200130) a

section exec

variable {P : Polygon} {W : ℕ}

section
variable (hE : ∀ t, t < E.length → m₁ (SE + t) = E.getD t 0) (hSE : SE + E.length ≤ SE')
  (hX : ∀ c, c < E.length → m₁ (X + c) = tbl li n L c) (hXS : X + E.length ≤ SE')
  (hEl : E.length = 2 * L.length) (hperm : E.Perm (List.range (2 * L.length)))
  (hW : SE' + E.length + 1 ≤ W) (hw : WordsBounded W d) (hI : Inv2 m₁ li n L E SE X SE' c₁ d)
include hE hSE hX hXS hEl hperm hW hw hI

set_option maxHeartbeats 4000000 in
/-- **One event.** -/
theorem dBody2_exec
    (ht : d.nreg 200130 < d.nreg 200136) :
    ∃ d' k, Exec P W dBody2 d d' k ∧ WordsBounded W d' ∧ Inv2 m₁ li n L E SE X SE' c₁ d' ∧
      d'.nreg 200130 = d.nreg 200130 + 1 ∧ 7 ≤ k ∧ k ≤ 11 := by
  rw [hI.r136] at ht
  set t := d.nreg 200130 with htdef
  set l := dropE li n L (E.take t) with hl
  have hll : l.length ≤ t := dropE_take_length_le t
  set c := E.getD t 0 with hc
  have hcE : c ∈ E := by
    grind
  have hc2 : c < E.length := by grind
  have mSE : d.nmem (SE + t) = c := by
    rw [hI.mem]; grind [mem2]
  have mX : d.nmem (X + c) = tbl li n L c := by
    rw [hI.mem]; grind [mem2]
  -- the load block
  obtain ⟨d₁, k₁, e₁, hk₁, v32, v31, v35, v33, r₁, m₁', rr₁⟩ : runsEq P W (block [.loadN 200132 200131, .addN 200131 200131 200100, .addN 200135 200121 200132,
        .loadN 200133 200135]) d 4 d₁,
    d₁.nreg 200132 = c ∧
      d₁.nreg 200131 = SE + t + 1 ∧ d₁.nreg 200135 = X + c ∧ d₁.nreg 200133 = tbl li n L c ∧
      keeps d₁ d [200131, 200132, 200133, 200135] ∧
      d₁.nmem = d.nmem ∧ sameRest d₁ d := by
    have h131 := hI.r131
    have h100 := hI.r100
    have h121 := hI.r121
    rw [← htdef] at h131
    exec_block
    all_goals grind
  have g1 : agreesOn r d₁ d, (r < 200130 ∨ 200135 < r ∨ r = 200130 ∨ r = 200134) := by grind
  -- the branch
  obtain ⟨d₂, k₂, e₂, hk₂⟩ : ∃ d₂ k₂,
      Exec P W (.ifLtN 200101 200133 (block [.subN 200133 200133 200100, .storeN 200134 200133,
        .addN 200134 200134 200100]) .skip) d₁ d₂ k₂ ∧ 2 ≤ k₂ ∧ k₂ ≤ 4 ∧
      keeps d₂ d₁ [200133, 200134] ∧
      d₂.nreg 200134 = SE' + (dropE li n L (E.take (t + 1))).length ∧
      (∀ a, d₂.nmem a = mem2 m₁ li n L E SE' (t + 1) a) ∧
      sameRest d₂ d₁ := by
    have h101 : d₁.nreg 200101 = 0 := by grind [Inv2.r101]
    have h134 : d₁.nreg 200134 = SE' + l.length := by grind [Inv2.r134]
    have h100 : d₁.nreg 200100 = 1 := by grind [Inv2.r100]
    have hsucc := dropE_take_succ (li := li) (n := n) (L := L) ht
    rw [← hc, ← hl] at hsucc
    cases hk : keptC li n L c
    · have hv : d₁.nreg 200133 = 0 := by grind [tbl]
      have hn : ¬ d₁.nreg 200101 < d₁.nreg 200133 := by omega
      rw [hk] at hsucc
      simp only [Bool.false_eq_true, ite_false, List.append_nil] at hsucc
      refine ⟨d₁, _, .ifLtN_false hn (.skip e₁.wb_right), le_rfl, by omega, by omega,
        by grind, fun a => ?_, rfl, rfl, rfl⟩
      rw [m₁']
      exact mem2_skip hI.mem ht hk a
    · have hv : d₁.nreg 200133 = newCode li n L c + 1 := by grind [tbl]
      have hp : d₁.nreg 200101 < d₁.nreg 200133 := by omega
      rw [hk] at hsucc
      simp only [ite_true] at hsucc
      obtain ⟨d₂, k₂, e₂, hk₂, w134, r₂, mm₂, rr₂, rm₂, o₂⟩ : runsEq P W (block [.subN 200133 200133 200100, .storeN 200134 200133,
            .addN 200134 200134 200100]) d₁ 3 d₂,
        d₂.nreg 200134 = SE' + l.length + 1 ∧
          keeps d₂ d₁ [200133, 200134] ∧
          (∀ a, d₂.nmem a = if a = SE' + l.length then newCode li n L c else d₁.nmem a) ∧
          sameRest d₂ d₁ := by
        have hw₁ := e₁.wb_right
        exec_block
        all_goals grind
      refine ⟨d₂, _, .ifLtN_true hp e₂, by omega, by omega, r₂,
        by grind, fun a => ?_,
        rr₂, rm₂, o₂⟩
      rw [mm₂, m₁']
      exact mem2_keep hI.mem ht hk a
  -- the increment
  have h130 : d₂.nreg 200130 = t := by grind
  have h100 : d₂.nreg 200100 = 1 := by
    grind [Inv2.r100]
  have e₃ := auto Exec.addN (P := P) e₂.wb_right 200130 200130 200100
  set d₃ := { d₂ with nreg := upd d₂.nreg 200130 (d₂.nreg 200130 + d₂.nreg 200100) }
    with hd₃
  have g3 : keeps d₃ d₂ [200130] := by grind
  have v3 : d₃.nreg 200130 = t + 1 := by grind
  have g : agreesOn r d₃ d, (r < 200130 ∨ 200135 < r) := by grind
  refine ⟨d₃, _, e₁ ;; e₂ ;; e₃, e₃.wb_right, ?_, v3, by grind⟩
  refine ⟨by omega, by grind [Inv2.r136], ?_, ?_,
    by grind [Inv2.r121], by grind,
    by grind [Inv2.r101], fun r hr => by grind [Inv2.fr], ?_, ?_, ?_,
    fun a => ?_⟩
  all_goals grind [Inv2.out, Inv2.rm, Inv2.rr]

/-- **The event pass.** -/
theorem dLoop2_exec
    (h0 : d.nreg 200130 = 0) :
    ∃ d' k, Exec P W dLoop2 d d' k ∧ WordsBounded W d' ∧ Inv2 m₁ li n L E SE X SE' c₁ d' ∧
      d'.nreg 200130 = E.length ∧ 7 * E.length ≤ k ∧ k ≤ 13 * E.length + 2 := by
  obtain ⟨d', k, e, ⟨hw', hI'⟩, htest, hk⟩ := auto SortR.whileLtN_potential_lb (P := P) (W := W)
    (fun d => WordsBounded W d ∧ Inv2 m₁ li n L E SE X SE' c₁ d)
    (fun d => 13 * (E.length - d.nreg 200130)) (fun d => 7 * d.nreg 200130) _
    (fun d ⟨hwd, hId⟩ ht => by
      obtain ⟨d', k, e, hw'⟩ :=
        dBody2_exec hE hSE hX hXS hEl hperm hW hwd hId ht
      have := hId.r136
      refine_d
      all_goals omega)
    ⟨hw, hI⟩
  have hi := hI'.t_le
  rw [hI'.r136] at htest
  refine ⟨d', k, e, hw', hI', by omega, ?_, ?_⟩
  all_goals omega
