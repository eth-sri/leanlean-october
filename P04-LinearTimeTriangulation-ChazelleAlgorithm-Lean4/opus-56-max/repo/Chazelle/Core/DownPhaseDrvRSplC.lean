module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRSplB

/-!
# Down-phase driver (RAM side): the splice, part 2 (records, buckets, sorted new codes)

`splB_exec`: `spl2 ; phaseAS ; spl3 ; bktS ; r210050 := 0 ; bsLoop` writes the event records of
`L'` and a `codeLe`-sorted permutation of the new event codes `2K … 2K' - 1` (array at
`r210048`).
-/

namespace Chazelle.Core.DrvR

open Machine Programs SortL BuildRam

@[expose] public section

variable {x a b c r D B' K K₂ A T BB n base : ℕ} {M : Model} {L' : List (ℕ × ℕ × ℕ)}

theorem wrM_spl2 : wrM (fun r => decide (40000 ≤ r ∧ r ≤ 40002)) spl2 = true := by decide

theorem notin_rot (h : x ∉ ({a, b, c} : Finset ℕ)) : x ∉ ({c, a, b} : Finset ℕ) := by
  grind

theorem band4_notin (h : bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ)) :
    r < 40000 ∨ 50000 ≤ r := by
  grind
theorem wrM_spl3 : wrM (fun r => decide (210031 ≤ r ∧ r ≤ 210033)) spl3 = true := by decide

section exec

variable {P : Polygon} {W : ℕ}

/-- **The records of `L'` and the bucket arguments.** -/
theorem splB1_exec (hWn : hostWords P.n ≤ W) (c : Config) (hw : WordsBounded W c)
    (h01 : c.nreg 210001 = D) (h26 : c.nreg 210026 = B') (h25 : c.nreg 210025 = K + K₂)
    (h27 : c.nreg 210027 = 2 * K) (h28 : c.nreg 210028 = 2 * K₂)
    (h23 : c.nreg 210023 = A) (hlen : L'.length = K + K₂)
    (hok : M.ChordTriplesOK P.sheared L') (hCL : ChordListAt c.nmem B' L')
    (hA : c.nreg ALLOC = B' + 3 * (K + K₂))
    (hroom : c.nreg ALLOC + 32 * (K + K₂) + 22 ≤ W) :
    runs P W (spl2 ;; DownNF.phaseAS ;; spl3) c (32 * (K + K₂) + 24) c', WordsBounded W c' ∧
      c'.nreg 40000 = D ∧ c'.nreg 42000 = c.nreg ALLOC ∧ c'.nreg 42001 = 2 * (K + K₂) ∧
      c'.nreg 210031 = 2 * K₂ ∧ c'.nreg 210032 = A ∧ c'.nreg 210033 = 2 * K ∧
      c'.nreg ALLOC = c.nreg ALLOC + 10 * (K + K₂) ∧
      RecsAt c'.nmem (c.nreg ALLOC) L' ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (∀ a, c.nreg ALLOC + 10 * (K + K₂) ≤ a → c'.nmem a = c.nmem a ∨ True) ∧
      (agreesOn r c' c, bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) → (r < 210031 ∨ 210033 < r) →
        r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) → c'.rreg r = c.rreg r) ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output := by
  -- the records' arguments
  obtain ⟨c₁, k₁, e₁, hk₁, v0, v1, v2⟩ : runsEq P W spl2 c 3 c₁,
    c₁.nreg 40000 = D ∧ c₁.nreg 40001 = B' ∧ c₁.nreg 40002 = K + K₂ ∧ c₁.nmem = c.nmem := by
    exec_block
    grind
  have f₁ := exec_frameM e₁ wrM_spl2
  have_hA₁_3
  -- the records
  obtain ⟨c₂, k₂, e₂, hk₂, w₂, F₂, d1, d2, d3, -, -, -, -, hrec, -, hA₂⟩ :=
    auto DownNF.phaseAS_exec hWn c₁ e₁.wb_right hok _ _ v0 v1
      _ rfl
  rw [hA₁'] at hrec hA₂ d2
  rw [hlen] at hA₂ hk₂ d3
  have g₂ : agreesOn r c₂ c, 210000 ≤ r → r < 220000 := by grind
  -- the bucket arguments
  obtain ⟨c₃, k₃, e₃, hk₃, u31, u32, u33, hm₃⟩ : runsEq P W spl3 c₂ 3 c₃,
    c₃.nreg 210031 = 2 * K₂ ∧ c₃.nreg 210032 = A ∧ c₃.nreg 210033 = 2 * K ∧
      c₃.nmem = c₂.nmem := by
    exec_block
    grind
  have f₃ := exec_frameM e₃ wrM_spl3
  have g₃ : agreesOn r c₃ c₂, (r < 210031 ∨ 210033 < r) := by grind
  refine ⟨c₃, k₁ + (k₂ + k₃), e₁ ;; e₂ ;; e₃, by omega, e₃.wb_right,
    by grind, by grind,
    by grind, u31, u32, u33, by grind,
    by grind, fun a ha => ?_, by grind, fun r hr hr' hra => ?_,
    fun r hr => ?_, by grind, ?_⟩
  · grind
  · rw [g₃ r hr', F₂.1 r (notin_rot hr) hra]
    exact auto f₁.1 r
  · rw [auto exec_frameM2 e₃ (BN := fun r => decide (210031 ≤ r ∧ r ≤ 210033)) (BR := fun _ => false)
      _ r rfl, F₂.2.1 r (notin_rot hr)]
    grind
  all_goals grind

/-- The cost of the buckets part. -/
noncomputable def splB2Cost (bk : ℕ → ℕ) (n A : ℕ) : ℕ :=
  21 * (A + 1) + 21 * n + 31 + ∑ b ∈ Finset.range (A + 1), (bsCost bk n b + 2) + 2

/-- **The sorted new codes, from the records.** -/
theorem splB2_exec (hG : P.GoodEnv) (hWn : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c)
    {bk : ℕ → ℕ}
    (h22 : c.nreg 210022 = BB) (h31 : c.nreg 210031 = n) (h32 : c.nreg 210032 = A)
    (h33 : c.nreg 210033 = base) (h40 : c.nreg 40000 = D) (h42 : c.nreg 42000 = T)
    (h42' : c.nreg 42001 = 2 * L'.length)
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem D) (hM : ModelDescAt c.nmem D P.sheared M)
    (hok : M.ChordTriplesOK P.sheared L') (hrec : RecsAt c.nmem T L')
    (hT : T + 8 * L'.length ≤ c.nreg ALLOC) (hcodes : base + n ≤ 2 * L'.length)
    (hBB : BB + n ≤ c.nreg ALLOC)
    (hbkd : ∀ q, q < n → c.nmem (BB + q) = bk q) (hbk : ∀ q, q < n → bk q ≤ A)
    (hmono : ∀ q q', q < n → q' < n → bk q < bk q' →
      M.codeLe P.sheared L' (base + q) (base + q'))
    (hroom : c.nreg ALLOC + splB2Cost bk n A + 1 ≤ W) :
    runs P W (bktS ;; .instr (.constN 210050 0) ;; bsLoop) c (splB2Cost bk n A) c',
      WordsBounded W c' ∧
      c'.nreg 210048 = c.nreg ALLOC + (A + 1) + (A + 1) ∧
      (seg c'.nmem (c'.nreg 210048) n).Perm ((List.range n).map (base + ·)) ∧
      (seg c'.nmem (c'.nreg 210048) n).Pairwise (M.codeLe P.sheared L') ∧
      c'.nreg 210048 + n ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + splB2Cost bk n A ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      c'.nreg 40000 = D ∧ c'.nreg 42000 = T ∧ c'.nreg 42001 = 2 * L'.length ∧
      c'.nreg 210034 = 1 ∧
      (agreesOn r c' c, bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) → (r < 210034 ∨ 210059 < r) →
        r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) → (r < 210034 ∨ 210059 < r) →
        c'.rreg r = c.rreg r) ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output := by
  set A₂ := c.nreg ALLOC with hA₂
  obtain ⟨c₄, k₄, e₄, hk₄, b36, b37, b48, bA, b34, b39, bseg, bst, bcn, blow, bfr, brr', brm, bout⟩ :=
    auto bktS_exec (P := P) c hw h22 h31 h32 h33
      hBB hbkd hbk (by unfold splB2Cost at hroom; omega)
  have e₅ := Exec.constN (P := P) e₄.wb_right 210050 0 (Nat.zero_le _)
  set c₅ := { c₄ with nreg := upd c₄.nreg 210050 0 } with hc₅
  have g₅ : keeps c₅ c₄ [210050] := by grind
  have Ebs : BsEnv P W c₅.nmem bk n A base A₂ (A₂ + (A + 1)) (A₂ + (A + 1) + (A + 1)) D T M L' :=
    { good := hG, hw := hWn, bkA := hbk, hS := rfl, hR := rfl,
      cnt := by omega, st := by omega,
      wf := (auto desc_agree).2,
      desc := (auto desc_agree).1,
      ok := hok,
      recs := fun q hq => by
        obtain ⟨r1⟩ := hrec q hq
        grind
      hT := hT, codes := hcodes }
  have Ibs : BsI P W c₅ c₅.nmem bk n A base A₂ (A₂ + (A + 1)) (A₂ + (A + 1) + (A + 1)) D T M L'
      0 c₅ :=
    { wb := e₅.wb_right, r34 := by grind, r36 := by grind,
      r37 := by grind, r39 := by grind,
      r48 := by grind, r50 := by grind,
      r40 := by grind,
      r42 := by grind,
      r42' := by grind,
      alloc := by grind,
      low := by omega, done := by omega,
      todo := fun b _ hb => auto seg_bkt,
      fr := by omega, r43 := by omega, rr := by grind,
      rm := by grind, out := rfl }
  have hle : ∑ b ∈ Finset.range (A + 1), bsCost bk n b ≤
      ∑ b ∈ Finset.range (A + 1), (bsCost bk n b + 2) :=
    auto Finset.sum_le_sum
  obtain ⟨c₆, k₆, e₆, I₆, hk₆⟩ := bsLoop_exec Ebs Ibs (by rwd [g₅, bA]; unfold splB2Cost at hroom; omega)
  obtain ⟨hperm⟩ := auto bs_result
  have hc5A : c₅.nreg ALLOC = A₂ + (A + 1) + (A + 1) + n := by grind
  refine ⟨c₆, k₄ + (1 + k₆), e₄ ;; e₅ ;; e₆, by unfold splB2Cost; omega, I₆.wb,
    I₆.r48, by rw [I₆.r48]; omega, by rw [I₆.r48]; omega,
    by rw [I₆.r48]; have := I₆.alloc; omega, by unfold splB2Cost; omega,
    fun a ha => by rwd [I₆.low, (show ∀ a, a < A₂ → c₅.nmem a = c.nmem a by omega) a ha], I₆.r40, I₆.r42, I₆.r42', I₆.r34,
    fun r hr hr' hra => ?_, fun r hr hr' => ?_, fun a ha => ?_, ?_⟩
  · rw [auto I₆.fr r, auto g₅ r, auto bfr r]
  · rw [auto I₆.rr r, show c₅.rreg = c₄.rreg from rfl, brr']
  · rwd [I₆.rm, show c₅.rmem = c₄.rmem from rfl, brm]
  · rw [I₆.out, show c₅.output = c₄.output from rfl, bout]
