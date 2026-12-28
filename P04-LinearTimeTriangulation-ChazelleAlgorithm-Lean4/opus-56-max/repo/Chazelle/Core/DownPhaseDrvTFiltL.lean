module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvTFilt

/-!
# Down-phase transition (D2), RAM part 4: the loop of the filter pass

Invariant `FInv` of `fLoop` (record index `i` in `190030`): read cursor `CB + 5 i`, write
cursor `B' + 3 rank i`, kept count `rank i`, the constants, the other registers, and the memory
`memT` (the first `rank i` triples of `transL` at `B'`).  `fBody_exec` (one record),
`fLoop_exec` (the pass).
-/

namespace Chazelle.Core.DrvT

open Machine Programs BuildRam
open DownBase (rankF tw)

@[expose] public section

variable {m₀ : ℕ → ℕ} {li : Bool} {n c₀ CB B' : ℕ} {L₀ : List (ℕ × ℕ × ℕ)} {cI d : Config}

/-- **The invariant of the filter pass.** -/
structure FInv (m₀ : ℕ → ℕ) (li : Bool) (n c₀ : ℕ) (L₀ : List (ℕ × ℕ × ℕ)) (CB B' : ℕ)
    (cI d : Config) : Prop where
  i_le : d.nreg 190030 ≤ L₀.length
  rK : d.nreg 190023 = L₀.length
  r31 : d.nreg 190031 = CB + 5 * d.nreg 190030
  r35 : d.nreg 190035 = B' + 3 * rankF (keepT li n c₀) L₀ (d.nreg 190030)
  r36 : d.nreg 190036 = rankF (keepT li n c₀) L₀ (d.nreg 190030)
  r10 : d.nreg 190010 = n - 1
  r14 : d.nreg 190014 = c₀
  r15 : d.nreg 190015 = c₀ + (n - 1)
  r16 : d.nreg 190016 = idxI li n 0
  r17 : d.nreg 190017 = 1
  r18 : d.nreg 190018 = 0
  fr : ∀ r, (r < 190030 ∨ 190039 < r) → d.nreg r = cI.nreg r
  rr : d.rreg = cI.rreg
  rm : d.rmem = cI.rmem
  out : d.output = cI.output
  mem : ∀ a, d.nmem a = memT m₀ li n c₀ L₀ B' (d.nreg 190030) a

/-- The records of the chord area: `(h, lp, rp)` of record `i` at `CB + 5 i`. -/
def RecsT (m : ℕ → ℕ) (CB : ℕ) (L₀ : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ i, i < L₀.length → m (CB + 5 * i) = (L₀.getD i (0, 0, 0)).1 ∧
    m (CB + 5 * i + 1) = (L₀.getD i (0, 0, 0)).2.1 ∧ m (CB + 5 * i + 2) = (L₀.getD i (0, 0, 0)).2.2

section exec

variable {P : Polygon} {W : ℕ}

section
variable (hR : RecsT m₀ CB L₀) (hCB : L₀.length = 0 ∨ CB + 5 * L₀.length ≤ B')
  (hBW : B' + 3 * L₀.length + 3 ≤ W) (hw : WordsBounded W d) (hI : FInv m₀ li n c₀ L₀ CB B' cI d)
include hR hCB hBW hw hI

set_option maxHeartbeats 8000000 in
/-- **One record.** -/
theorem fBody_exec
    (ht : d.nreg 190030 < d.nreg 190023) :
    ∃ d' k, Exec P W fBody d d' k ∧ WordsBounded W d' ∧ FInv m₀ li n c₀ L₀ CB B' cI d' ∧
      d'.nreg 190030 = d.nreg 190030 + 1 ∧ 3 ≤ k ∧ k ≤ 52 := by
  rw [hI.rK] at ht
  have hCB' : CB + 5 * L₀.length ≤ B' := by omega
  set i := d.nreg 190030 with hi
  set x := L₀.getD i (0, 0, 0) with hx
  set j := rankF (keepT li n c₀) L₀ i with hj
  have hle := DownBase.rankF_le (keepT li n c₀) L₀ i
  obtain ⟨l1, l2, l3⟩ := hR i ht
  have hmL : ∀ q, q < 3 → d.nmem (CB + 5 * i + q) = m₀ (CB + 5 * i + q) := fun q hq => by
    rw [hI.mem]; grind [memT]
  clear hCB
  -- load
  obtain ⟨d₁, k₁, e₁, hk₁, v32, v33, v34, v31, v37⟩ :=
    auto fLoad_exec (P := P) d hw hI.r31 hI.r17
  rw [← hi] at v32 v33 v34 v31
  have hm0 := auto hmL 0
  rw [Nat.add_zero] at hm0
  rw [hm0, l1] at v32
  rwd [hmL, l2] at v33
  rwd [hmL, l3] at v34
  obtain ⟨d₂, k₂, e₂, hk₂⟩ := auto fTest_exec (P := P) d₁ e₁.wb_right _
    (li := li) (n := n) (c₀ := c₀) (p := 190033) _ _ _
    (by grind [FInv.r14]) (by grind [FInv.r15])
    (by grind [FInv.r16])
  obtain ⟨d₃, k₃, e₃, hk₃⟩ := auto fTest_exec (P := P) d₂ e₂.wb_right _
    (li := li) (n := n) (c₀ := c₀) (p := 190034) _ _ _
    (by grind [FInv.r14])
    (by grind [FInv.r15])
    (by grind [FInv.r16])
  obtain ⟨d₄, k₄, e₄, hk₄⟩ := auto fMap_exec (P := P) d₃ e₃.wb_right
    (n := n) (c₀ := c₀) (d := 190038) (p := 190033) _ _ _
    _
    (by grind [FInv.r10])
    (by grind [FInv.r14])
    (by grind [FInv.r15])
  obtain ⟨d₅, k₅, e₅, hk₅⟩ := auto fMap_exec (P := P) d₄ e₄.wb_right
    (n := n) (c₀ := c₀) (d := 190039) (p := 190034) _ _ _
    _
    (by grind [FInv.r10])
    (by grind [FInv.r14])
    (by grind [FInv.r15])
  -- registers of `d₅`
  have f5 : d₅.nreg 190037 = if keepT li n c₀ x = true then 1 else 0 := by
    grind
  have hm5 : d₅.nmem = d.nmem := by grind
  -- the branch
  obtain ⟨d₆, k₆, e₆, hk₆⟩ : ∃ d₆ k₆,
      Exec P W (.ifLtN 190018 190037 fKeep .skip) d₅ d₆ k₆ ∧ 1 ≤ k₆ ∧ k₆ ≤ 8 ∧
      keeps d₆ d₅ [190035, 190036] ∧
      (∀ a, d₆.nmem a = memT m₀ li n c₀ L₀ B' (i + 1) a) ∧
      d₆.nreg 190035 = B' + 3 * rankF (keepT li n c₀) L₀ (i + 1) ∧
      d₆.nreg 190036 = rankF (keepT li n c₀) L₀ (i + 1) ∧
      sameRest d₆ d₅ := by
    have h18 : d₅.nreg 190018 = 0 := by
      grind [FInv.r18]
    have h35 : d₅.nreg 190035 = B' + 3 * j := by
      grind [FInv.r35]
    have h36 : d₅.nreg 190036 = j := by
      grind [FInv.r36]
    have h17 : d₅.nreg 190017 = 1 := by
      grind [FInv.r17]
    have hr := DownBase.rankF_succ (keepT li n c₀) (0, 0, 0) ht
    cases hk : keepT li n c₀ x
    · rw [hk] at f5
      simp only [Bool.false_eq_true, ite_false] at f5
      have hn : ¬ d₅.nreg 190018 < d₅.nreg 190037 := by omega
      rw [← hx, hk] at hr
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hr
      refine ⟨d₅, _, .ifLtN_false hn (.skip e₅.wb_right), by omega, by omega,
        by omega, fun a => ?_, by omega, by omega, rfl, rfl, rfl⟩
      rw [hm5, hI.mem a, ← hi]
      exact auto memT_drop ht _ a
    · rw [hk] at f5
      simp only [ite_true] at f5
      have hp : d₅.nreg 190018 < d₅.nreg 190037 := by omega
      have hjK : j + 1 ≤ L₀.length := by
        omega
      obtain ⟨d₆, k₆, e₆', hk₆, w35, w36, r₆, mm₆, rr₆, rm₆, o₆⟩ :=
        fKeep_exec d₅ e₅.wb_right h35 h36 h17 (by omega) (by omega)
      rw_hx
      rw [mm₆, show d₅.nreg 190032 = x.1 by
          grind, show d₅.nreg 190038 = mapE n c₀ x.2.1 by
          grind, show d₅.nreg 190039 = mapE n c₀ x.2.2 by
          grind, hm5]
      have := auto memT_keep (hI.mem) ht
        _ a
      grind [trT]
  -- the increment
  have h30 : d₆.nreg 190030 = i := by
    grind
  have h17' : d₆.nreg 190017 = 1 := by
    grind [FInv.r17]
  have e₇ := auto Exec.addN (P := P) e₆.wb_right 190030 190030 190017
  set d₇ := { d₆ with nreg := upd d₆.nreg 190030 (d₆.nreg 190030 + d₆.nreg 190017) }
    with hd₇
  have v7 : d₇.nreg 190030 = i + 1 := by grind
  have g : agreesOn r d₇ d, (r < 190030 ∨ 190039 < r) := by grind
  refine ⟨d₇, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, e₇.wb_right, ?_, v7, by grind⟩
  refine ⟨by omega, by grind [FInv.rK], by grind, ?_, ?_,
    by grind [FInv.r10], by grind [FInv.r14],
    by grind [FInv.r15], by grind [FInv.r16],
    by grind, by grind [FInv.r18],
    fun r hr => by grind [FInv.fr], ?_, ?_, ?_, fun a => ?_⟩
  all_goals grind [FInv.out, FInv.rm, FInv.rr]

/-- **The filter pass.** -/
theorem fLoop_exec
    (h0 : d.nreg 190030 = 0) :
    ∃ d' k, Exec P W fLoop d d' k ∧ WordsBounded W d' ∧ FInv m₀ li n c₀ L₀ CB B' cI d' ∧
      d'.nreg 190030 = L₀.length ∧ 3 * L₀.length ≤ k ∧ k ≤ 54 * L₀.length + 2 := by
  obtain ⟨d', k, e, ⟨hw', hI'⟩, htest, hk⟩ := auto SortR.whileLtN_potential_lb (P := P) (W := W)
    (fun d => WordsBounded W d ∧ FInv m₀ li n c₀ L₀ CB B' cI d)
    (fun d => 54 * (L₀.length - d.nreg 190030)) (fun d => 3 * d.nreg 190030) _
    (fun d ⟨hwd, hId⟩ ht => by
      obtain ⟨d', k, e, hw'⟩ := fBody_exec hR hCB hBW hwd hId ht
      have := hId.rK
      refine_d
      all_goals omega)
    ⟨hw, hI⟩
  have_hi
