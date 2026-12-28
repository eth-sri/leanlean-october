module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvTFiltL

/-!
# Down-phase transition (D2), RAM part 5: the filter procedure

`filtS = fSetup ; fLoop`: the set-up allocates `6 + 3 K₀` words at the allocator `A`: the
interior model descriptor `[1, bit]` at `D = A` and the output chord list at `B' = A + 6`, reads
the number `K₀` and the chord area `CB` of the normal form of the top chain (handle in
`coreReg 2`); then the pass writes `transL li n c₀ (triplesOf N)` at `B'` (`filtS_exec`).

`nfAt_robust_bound`: a normal form that is robust below `A` has its header and its chord
records below `A`.
-/

namespace Chazelle.Core.DrvT

open Machine Machine.Stmt Programs BuildRam
open DownBase (rankF tw)

@[expose] public section

variable {A B Bn K₀ CB b n c₀ B' : ℕ} {m m' m₀ : ℕ → ℕ} {N : NF} {li : Bool}

/-- **The set-up of the filter.** -/
def fSetup : Stmt := block [.copyN 190021 9999, .constN 190017 1, .constN 190018 0,
  .constN 190041 6, .addN 190022 190021 190041, .loadN 190023 230002, .constN 190042 3,
  .addN 190040 230002 190042, .loadN 190024 190040, .storeN 190021 190017,
  .addN 190040 190021 190017, .storeN 190040 190001, .addN 190043 190023 190023,
  .addN 190043 190043 190023, .addN 9999 190022 190043, .constN 190030 0,
  .copyN 190031 190024, .copyN 190035 190022, .constN 190036 0]

/-- **The filter procedure.** -/
def filtS : Stmt := .seq fSetup fLoop

/-- **A robust normal form lies below the bound**: its header and its chord records. -/
theorem nfAt_robust_bound
    (h : Robust A m fun m' => NFAt m' B N) :
    B + 11 < A ∧ ∀ i, i < N.chords.length → m (B + 3) + 5 * i + 4 < A := by
  have h1 : B + 11 < A := by
    by_contra hc
    push Not at hc
    have := (auto h (Function.update m (B + 11) (N.dec.length + 1))).2.2.2.2.1
    grind
  refine ⟨h1, fun i hi => ?_⟩
  by_contra hc
  push Not at hc
  set a := m (B + 3) + 5 * i + 4 with ha
  have := ((h _ (show ∀ a', a' < A → Function.update m a ((N.chord i).dn + 1) a' = m a' by grind)).2.2.2.2.2.1 i hi).2.2.2.2
  grind

section exec

variable {P : Polygon} {W : ℕ}

theorem fSetup_exec (c : Config) (hw : WordsBounded W c)
    (hA : c.nreg 9999 = A) (hBn : c.nreg 230002 = Bn) (hBnA : Bn + 11 < A)
    (hK : c.nmem Bn = K₀) (hCB : c.nmem (Bn + 3) = CB) (hb : c.nreg 190001 = b)
    (hroom : A + 6 + 3 * K₀ + 10 ≤ W) :
    runsEq P W fSetup c 19 c', c'.nreg 190021 = A ∧ c'.nreg 190022 = A + 6 ∧
      c'.nreg 190023 = K₀ ∧ c'.nreg 190024 = CB ∧ c'.nreg 190017 = 1 ∧ c'.nreg 190018 = 0 ∧
      c'.nreg 9999 = A + 6 + 3 * K₀ ∧ c'.nreg 190030 = 0 ∧ c'.nreg 190031 = CB ∧
      c'.nreg 190035 = A + 6 ∧ c'.nreg 190036 = 0 ∧
      (agreesOn r c' c, (r < 190017 ∨ 190043 < r) → r ≠ 9999) ∧
      (∀ a, c'.nmem a = if a = A + 1 then b else if a = A then 1 else c.nmem a) ∧
      sameRest c' c := by
  exec_block
  all_goals try omega
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, hA, hBn, hK, hCB, hb]; omega)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r a1 a2 => ?_, fun a => ?_, rfl,
    rfl, rfl⟩
  all_goals simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, hA, hBn, hK, hCB, hb]
  all_goals grind

/-- The records of a robust normal form, as triples. -/
theorem recsT_of_nfAt
    (h : Robust A m fun m'' => NFAt m'' B N) (hm : sameBelow A m' m) :
    RecsT m' (m (B + 3)) N.triplesOf := by
  obtain ⟨-, hrec⟩ := nfAt_robust_bound h
  intro i hi
  obtain ⟨e1, e2, e3, -⟩ := h.holds.2.2.2.2.2.1 i (by unfold Core.NF.triplesOf at hi; grind)
  grind [NF.chord, Core.NF.triplesOf]

/-- The list of a full pass, in memory. -/
theorem chordListAt_memT {L₀ : List (ℕ × ℕ × ℕ)}
    (hm : ∀ a, m a = memT m₀ li n c₀ L₀ B' L₀.length a) :
    ChordListAt m B' (transL li n c₀ L₀) := by
  intro j hj
  have hq : ∀ q, q < 3 → m (B' + 3 * j + q) = tw (transL li n c₀ L₀) (3 * j + q) := by
    intro q hq
    rw [hm]; unfold memT; rwd [show rankF (keepT li n c₀) L₀ L₀.length = (transL li n c₀ L₀).length by
                              grind [rankF, transL], ite_eq_left, show B' + 3 * j + q - B' = 3 * j + q by
      omega]
  refine_script
  · have := auto hq 0; rw [Nat.add_zero, Nat.add_zero] at this; rw [this]
    unfold tw; simp
  · rwd [hq]
    unfold tw; rw [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega]; simp
  · rwd [hq]
    unfold tw; rw [show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega]; simp

/-- **The filter procedure.** -/
theorem filtS_exec (c : Config) (hw : WordsBounded W c)
    (hN : Robust (c.nreg ALLOC) c.nmem fun m => NFAt m (c.nreg 230002) N)
    (h01 : c.nreg 190001 = if li then 1 else 0) (h10 : c.nreg 190010 = n - 1)
    (h14 : c.nreg 190014 = c₀) (h15 : c.nreg 190015 = c₀ + (n - 1))
    (h16 : c.nreg 190016 = idxI li n 0)
    (hroom : c.nreg ALLOC + 3 * N.chords.length + 20 ≤ W) :
    ∃ c' k, Exec P W filtS c c' k ∧ 6 + 3 * N.chords.length ≤ k ∧
      k ≤ 54 * N.chords.length + 21 ∧
      c'.nreg 190021 = c.nreg ALLOC ∧ c'.nreg 190022 = c.nreg ALLOC + 6 ∧
      c'.nreg 190036 = (transL li n c₀ N.triplesOf).length ∧
      c'.nreg ALLOC = c.nreg ALLOC + 6 + 3 * N.chords.length ∧
      ChordListAt c'.nmem (c.nreg ALLOC + 6) (transL li n c₀ N.triplesOf) ∧
      c'.nmem (c.nreg ALLOC) = 1 ∧ c'.nmem (c.nreg ALLOC + 1) = (if li then 1 else 0) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, (r < 190017 ∨ 190043 < r) → r ≠ ALLOC) ∧
      sameRest c' c := by
  set A := c.nreg ALLOC with hA
  set Bn := c.nreg 230002 with hBn
  obtain ⟨hBnA, -⟩ := nfAt_robust_bound hN
  set K₀ := N.chords.length with hK₀
  have hlen₀ : N.triplesOf.length = K₀ := by grind [Core.NF.triplesOf]
  obtain ⟨c₁, k₁, e₁, hk₁, v21, v22, v23, v24, v17, v18, v99, v30, v31, v35, v36, g₁, mm₁,
    rr₁, rm₁, o₁⟩ := auto fSetup_exec (P := P) c hw (A := A) (K₀ := K₀)
      (CB := c.nmem (Bn + 3)) rfl rfl hBnA hN.holds.1 rfl
  have hI₁ : FInv c₁.nmem li n c₀ N.triplesOf (c.nmem (Bn + 3)) (A + 6) c₁ c₁ :=
    { i_le := by omega
      rK := by omega
      r31 := by omega
      r35 := by grind [rankF]
      r36 := by grind [rankF]
      r10 := by grind
      r14 := by grind
      r15 := by grind
      r16 := by grind
      r17 := v17
      r18 := v18
      fr := by omega
      rr := rfl
      rm := rfl
      out := rfl
      mem := fun a => by grind [memT, rankF] }
  obtain ⟨c₂, k₂, e₂, hw₂, hI₂, h30, hk₂, hk₂'⟩ := auto fLoop_exec (P := P) (recsT_of_nfAt hN (show ∀ a, a < A → c₁.nmem a = c.nmem a by grind)) (by
      rcases Nat.eq_zero_or_pos N.triplesOf.length with h0 | hpos
      · omega
      · right
        have := auto (nfAt_robust_bound hN).2 (K₀ - 1)
        omega)
    _ e₁.wb_right hI₁ v30
  rw [hlen₀] at hk₂ hk₂' h30
  have g₂ := hI₂.fr
  refine ⟨c₂, k₁ + k₂, .seq e₁ e₂, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hI₂.rr.trans rr₁, hI₂.rm.trans rm₁, hI₂.out.trans o₁⟩
  · grind
  · grind
  · rw [hI₂.r36, h30, ← hlen₀, DownBase.rankF_length]; grind [transL]
  · grind
  · refine chordListAt_memT (m₀ := c₁.nmem) fun a => ?_
    rw [hI₂.mem a, h30, hlen₀]
  · rw [hI₂.mem, h30]; grind [memT]
  · rw [hI₂.mem, h30]; grind [memT]
  · intro a ha
    rw [hI₂.mem, h30]; grind [memT]
  grind
