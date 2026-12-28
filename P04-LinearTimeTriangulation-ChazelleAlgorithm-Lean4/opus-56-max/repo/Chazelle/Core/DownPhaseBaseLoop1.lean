module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseBaseRam

/-!
# Down phase, A1 (RAM, part 2): the chord pass

`dLoop1` runs over the `K` chords of `L` (at `B`): kept triples (`keepX`) are appended at `B'`
(after `i` chords: `keepL` up to `rank i`), and the code table at `X` gets the entries
`newCode + 1` (or `0`) of the codes `2i`, `2i + 1` (`mem1`).  Invariant `Inv1`.
-/

namespace Chazelle.Core.DownBase

open Machine Programs

@[expose] public section

variable {m₀ : ℕ → ℕ} {li : Bool} {n B B' X : ℕ} {L : List (ℕ × ℕ × ℕ)} {c₀ d : Config}

/-- The invariant of the chord pass. -/
structure Inv1 (m₀ : ℕ → ℕ) (li : Bool) (n : ℕ) (L : List (ℕ × ℕ × ℕ)) (B B' X : ℕ)
    (c₀ d : Config) : Prop where
  i_le : d.nreg 200110 ≤ L.length
  rK : d.nreg 200002 = L.length
  r111 : d.nreg 200111 = B + 3 * d.nreg 200110
  r117 : d.nreg 200117 = X + 2 * d.nreg 200110
  r118 : d.nreg 200118 = rankF (keepX li n) L (d.nreg 200110)
  r119 : d.nreg 200119 = B' + 3 * rankF (keepX li n) L (d.nreg 200110)
  r100 : d.nreg 200100 = 1
  r101 : d.nreg 200101 = 0
  r103 : d.nreg 200103 = if li then 1 else 0
  r104 : d.nreg 200104 = n - 1
  fr : ∀ r, (r < 200110 ∨ 200120 < r) → d.nreg r = c₀.nreg r
  rr : d.rreg = c₀.rreg
  rm : d.rmem = c₀.rmem
  out : d.output = c₀.output
  mem : ∀ a, d.nmem a = mem1 m₀ li n L B' X (d.nreg 200110) a

section exec

variable {P : Polygon} {W : ℕ}

section
variable (hL : ChordListAt m₀ B L) (hB : B + 3 * L.length ≤ B') (hX : X = B' + 3 * L.length)
  (hXW : X + 2 * L.length + 2 ≤ W) (hw : WordsBounded W d) (hI : Inv1 m₀ li n L B B' X c₀ d)
include hL hB hX hXW hw hI

set_option maxHeartbeats 4000000 in
/-- **One chord.** -/
theorem dBody1_exec
    (ht : d.nreg 200110 < d.nreg 200002) :
    ∃ d' k, Exec P W dBody1 d d' k ∧ WordsBounded W d' ∧ Inv1 m₀ li n L B B' X c₀ d' ∧
      d'.nreg 200110 = d.nreg 200110 + 1 ∧ 13 ≤ k ∧ k ≤ 45 := by
  rw [hI.rK] at ht
  set i := d.nreg 200110 with hi
  set x := L.getD i (0, 0, 0) with hx
  set j := rankF (keepX li n) L i with hj
  have hle := rankF_le (keepX li n) L i
  obtain ⟨l1, l2, l3⟩ := hL i ht
  have hmL : ∀ q, q < 3 → d.nmem (B + 3 * i + q) = m₀ (B + 3 * i + q) := fun q hq => by
    rw [hI.mem]; grind [mem1]
  obtain ⟨d₁, k₁, e₁, hk₁, v12, v13, v14, v11, v15⟩ :=
    auto dLoad_exec (P := P) d hw hI.r111 hI.r100
  rw [← hi] at v12 v13 v14 v11
  have hm0 := auto hmL 0
  rw [Nat.add_zero] at hm0
  rw [hm0, l1] at v12
  rwd [hmL, l2] at v13
  rwd [hmL, l3] at v14
  -- the two tests
  obtain ⟨d₂, k₂, e₂, hk₂⟩ := auto dTest_exec (P := P) d₁ e₁.wb_right _
    (li := li) (n := n) (p := 200113) _
    (by grind [Inv1.r101])
    (by grind [Inv1.r103])
    (by grind [Inv1.r104])
  obtain ⟨d₃, k₃, e₃, hk₃⟩ := auto dTest_exec (P := P) d₂ e₂.wb_right _
    (li := li) (n := n) (p := 200114) _
    (by grind [Inv1.r101])
    (by grind [Inv1.r103])
    (by grind [Inv1.r104])
  -- registers of `d₃`
  have hflag : d₃.nreg 200115 = if keepX li n x = true then 1 else 0 := by
    grind
  have hm3 : d₃.nmem = d.nmem := by grind
  -- the branch and the increment
  have hB' : B' + 3 * L.length ≤ X := by omega
  obtain ⟨d₄, k₄, e₄, hk₄⟩ : ∃ d₄ k₄,
      Exec P W (.ifLtN 200101 200115 dKeep dDrop) d₃ d₄ k₄ ∧ 5 ≤ k₄ ∧ k₄ ≤ 16 ∧
      keeps d₄ d₃ [200117, 200118, 200119, 200120] ∧
      (∀ a, d₄.nmem a = mem1 m₀ li n L B' X (i + 1) a) ∧
      d₄.nreg 200117 = X + 2 * (i + 1) ∧
      d₄.nreg 200118 = rankF (keepX li n) L (i + 1) ∧
      d₄.nreg 200119 = B' + 3 * rankF (keepX li n) L (i + 1) ∧
      sameRest d₄ d₃ := by
    have h101 : d₃.nreg 200101 = 0 := by
      grind [Inv1.r101]
    have h117 : d₃.nreg 200117 = X + 2 * i := by
      grind [Inv1.r117]
    have h100 : d₃.nreg 200100 = 1 := by
      grind [Inv1.r100]
    have hr := rankF_succ (keepX li n) (0, 0, 0) ht
    cases hk : keepX li n x
    · -- dropped
      rw [hk] at hflag
      simp only [Bool.false_eq_true, ite_false] at hflag
      have hn : ¬ d₃.nreg 200101 < d₃.nreg 200115 := by omega
      obtain ⟨d₄, k₄, e₄, hk₄, w117, r₄, mm₄, rr₄, rm₄, o₄⟩ :=
        dDrop_exec d₃ e₃.wb_right h117 h100 h101 (by omega)
      rw [← hx, hk] at hr
      refine ⟨d₄, _, .ifLtN_false hn e₄, by omega, by omega, by grind,
        fun a => ?_, by omega, ?_, ?_, rr₄, rm₄, o₄⟩
      · rw [mm₄, hm3]
        exact mem1_drop hI.mem ht hB' hk a
      all_goals grind [Inv1.r119, Inv1.r118]
    · -- kept
      rw [hk] at hflag
      simp only [ite_true] at hflag
      have hp : d₃.nreg 200101 < d₃.nreg 200115 := by omega
      obtain ⟨d₄, k₄, e₄, hk₄, w119, w117, w118, r₄, mm₄, rr₄, rm₄, o₄⟩ :=
        dKeep_exec d₃ e₃.wb_right (show d₃.nreg 200119 = B' + 3 * j by
          grind [Inv1.r119]) h117 (show d₃.nreg 200118 = j by
          grind [Inv1.r118]) h100 (by omega) (by omega) (by omega)
      rw [← hx, hk] at hr
      simp only [ite_true] at hr
      refine ⟨d₄, _, .ifLtN_true hp e₄, by omega, by omega, r₄, fun a => ?_,
        by omega, by omega, by omega, rr₄, rm₄, o₄⟩
      rw [mm₄, show d₃.nreg 200112 = x.1 by
          grind, show d₃.nreg 200113 = x.2.1 by
          grind, show d₃.nreg 200114 = x.2.2 by
          grind, hm3]
      exact mem1_keep hI.mem ht hB' hk a
  have h110 : d₄.nreg 200110 = i := by
    grind
  have h100 : d₄.nreg 200100 = 1 := by
    grind [Inv1.r100]
  have e₅ := auto Exec.addN (P := P) e₄.wb_right 200110 200110 200100
  set d₅ := { d₄ with nreg := upd d₄.nreg 200110 (d₄.nreg 200110 + d₄.nreg 200100) }
    with hd₅
  have v5 : d₅.nreg 200110 = i + 1 := by grind
  have g : agreesOn r d₅ d, (r < 200110 ∨ 200120 < r) := by grind
  refine ⟨d₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, e₅.wb_right, ?_, v5, by grind⟩
  refine ⟨by omega, by grind [Inv1.rK], by grind, by grind, ?_, ?_,
    by grind, by grind [Inv1.r101],
    by grind [Inv1.r103], by grind [Inv1.r104],
    fun r hr => by grind [Inv1.fr], ?_, ?_, ?_, fun a => ?_⟩
  all_goals grind [Inv1.out, Inv1.rm, Inv1.rr]

/-- **The chord pass.** -/
theorem dLoop1_exec
    (h0 : d.nreg 200110 = 0) :
    ∃ d' k, Exec P W dLoop1 d d' k ∧ WordsBounded W d' ∧ Inv1 m₀ li n L B B' X c₀ d' ∧
      d'.nreg 200110 = L.length ∧ 13 * L.length ≤ k ∧ k ≤ 47 * L.length + 2 := by
  obtain ⟨d', k, e, ⟨hw', hI'⟩, htest, hk⟩ := auto SortR.whileLtN_potential_lb (P := P) (W := W)
    (fun d => WordsBounded W d ∧ Inv1 m₀ li n L B B' X c₀ d)
    (fun d => 47 * (L.length - d.nreg 200110)) (fun d => 13 * d.nreg 200110) _
    (fun d ⟨hwd, hId⟩ ht => by
      obtain ⟨d', k, e, hw'⟩ := dBody1_exec hL hB hX hXW hwd hId ht
      have := hId.rK
      refine_d
      all_goals omega)
    ⟨hw, hI⟩
  have_hi
