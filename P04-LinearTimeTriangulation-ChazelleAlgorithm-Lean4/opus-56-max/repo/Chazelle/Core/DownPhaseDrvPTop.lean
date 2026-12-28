module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleTop

/-!
# Down-phase pieces (D4), part 1: the grade-table cover with a light environment

A port of the grade-table cover of the interior oracles (`IOrc.topLoop`, file `DownPhaseOracleTop`) to
a light static environment `TEnv` (the grade table of the up-phase data robust below `A₀`, the
memory below `A₀` unchanged, the registers `170011 = 1`, `170012 = 0`, `170016`, `170017` the
row and halving tables), without the adapter's other registers.  The programs are those of
`IOrc` (registers `170046 … 170069` of band `17`, and the sign kernel); only the proofs are
redone (`topLoop_exec`).
-/

namespace Chazelle.Core.DrvP

open Machine Machine.Stmt Programs

@[expose] public section

variable {x y : ℕ} {G : ℕ → Prop}

/-- The static data of the cover: the entry allocator, the entry memory, the context handle. -/
structure TSt where
  /-- The entry allocator. -/
  A₀ : ℕ
  /-- The entry memory. -/
  m₀ : ℕ → ℕ
  /-- The handle of the up-phase data. -/
  h : ℕ

/-- **The light static environment** of the cover. -/
structure TEnv (P : Polygon) (W : ℕ) (O : OracleIface) (s : TSt) (c : Config) : Prop where
  good : P.GoodEnv
  hW : hostWords P.n ≤ W
  r11 : c.nreg 170011 = 1
  r12 : c.nreg 170012 = 0
  r16 : c.nreg 170016 = s.m₀ (s.h + 2)
  r17 : c.nreg 170017 = s.m₀ (s.h + 3)
  mem : ∀ a, a < s.A₀ → c.nmem a = s.m₀ a
  alloc : s.A₀ ≤ c.nreg ALLOC
  grade : Robust s.A₀ s.m₀ fun m => GradeRaw O P m s.h s.A₀

namespace TEnv

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : TSt} {c c' : Config}

section
variable (h : TEnv P W O s c)
include h

theorem keep (hr : agreesOn r c' c, 170000 ≤ r → r < 170030)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (ha : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    TEnv P W O s c' := by
  have hal := h.alloc
  exact ⟨h.good, h.hW, (hr _ (by omega) (by omega)).trans h.r11,
    (hr _ (by omega) (by omega)).trans h.r12, (hr _ (by omega) (by omega)).trans h.r16,
    (hr _ (by omega) (by omega)).trans h.r17, fun a ha' => (auto hm a).trans (h.mem a ha'),
    by omega, h.grade⟩

theorem nW : P.n + 3 ≤ W := by have := h.hW; grind

end

end TEnv

/-! ## The steps -/

section steps

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : TSt}

/-- **The parity of `q_l`.** -/
theorem parL_exec (c : Config) (hw : WordsBounded W c) (hS : TEnv P W O s c)
    (hq : c.nreg 170050 ≤ P.n) :
    runsEq P W IOrc.parL c 4 c', c'.nreg 170058 = c.nreg 170050 % 2 ∧
      keeps c' c [170056, 170057, 170058] ∧ c'.nmem = c.nmem := by
  have hlow := ShootCut.grade_low hS.grade
  have hhalf := (hS.grade.holds).2.2.1 (c.nreg 170050) hq
  have hm : c.nmem (s.m₀ (s.h + 3) + c.nreg 170050) = c.nreg 170050 / 2 := by
    grind [TEnv.mem]
  exec_block
  · rw [hS.r17]; have := hS.alloc; have := hw.1 ALLOC
    grind
  grind [TEnv.r17]

/-- **The parity of `q_r`.** -/
theorem parR_exec (c : Config) (hw : WordsBounded W c) (hS : TEnv P W O s c)
    (hq : c.nreg 170051 ≤ P.n) :
    runsEq P W IOrc.parR c 4 c', c'.nreg 170058 = c.nreg 170051 % 2 ∧
      keeps c' c [170056, 170057, 170058] ∧ c'.nmem = c.nmem := by
  have hlow := ShootCut.grade_low hS.grade
  have hhalf := (hS.grade.holds).2.2.1 (c.nreg 170051) hq
  have hm : c.nmem (s.m₀ (s.h + 3) + c.nreg 170051) = c.nreg 170051 / 2 := by
    grind [TEnv.mem]
  exec_block
  · rw [hS.r17]; have := hS.alloc; have := hw.1 ALLOC
    grind
  grind [TEnv.r17]

set_option hygiene false

local macro "refine_spec_ifLtN_false_5" : tactic => `(tactic| (
    refine spec_ifLtN_false hg ?_
    have hg1 : 1 ≤ c.nreg 170052 := by grind [TEnv.r11]
    obtain ⟨hgΛ, hb⟩ := hblk hg1
    obtain ⟨a2, ar, ae, ad, hTb, -⟩ := IOrc.block_top hS.grade hgΛ hb
    have m1 :=
      hS.mem _ ar))

local macro "all_goals_auto" : tactic => `(tactic| (
    all_goals try rw [auto k2' 170050]
    all_goals try rw [auto k2' 170051]
    all_goals try rw [auto k2' 170052]
    all_goals try rw [auto k2' 170053]
    all_goals try rw [auto k2' 170054]
    all_goals try rw [auto k2' 170055]))

local macro "have_hloHi" : tactic => `(tactic| (
    have hloHi : c.nreg 170054 + c.nreg 170053 ≤ c.nreg 170055 := by
      rw [hlo, hhi]
      have : (c.nreg 170050 + 1) * c.nreg 170053 ≤ c.nreg 170051 * c.nreg 170053 :=
        auto Nat.mul_le_mul_right
      grind))

/-- **The left candidate**: the end vertex `lo + 1` of an edge (`g = 0`), else the top of the
block `(g, q_l)` from the grade table. -/
theorem candL_exec (c : Config) (hw : WordsBounded W c) (hS : TEnv P W O s c)
    (hblk : 1 ≤ c.nreg 170052 → c.nreg 170052 < s.m₀ s.h ∧
      (c.nreg 170050 + 1) * 2 ^ c.nreg 170052 ≤ P.n - 1)
    (hlo : c.nreg 170054 + 2 ^ c.nreg 170052 ≤ P.n) :
    runs P W IOrc.candL c 12 c',
      c'.nreg 170059 = (if c.nreg 170052 = 0 then c.nreg 170054 + 1 else
        c.nreg 170054 + IOrc.blkT s.m₀ s.h (c.nreg 170052) (c.nreg 170050)) ∧
      keeps c' c [170056, 170059, 170067] ∧ c'.nmem = c.nmem := by
  have hW := hS.hW
  have_hA_2
  unfold IOrc.candL
  by_cases hg : c.nreg 170052 < c.nreg 170011
  · refine spec_ifLtN_true hg ?_
    exec_block
    all_goals grind [TEnv.r11]
  · refine_spec_ifLtN_false_5
    have m2 : c.nmem (s.m₀ (s.m₀ (s.h + 2) + c.nreg 170052) + 3 * c.nreg 170050) =
        IOrc.blkD s.m₀ s.h (c.nreg 170052) (c.nreg 170050) := hS.mem _ ae
    have m3 : c.nmem (IOrc.blkD s.m₀ s.h (c.nreg 170052) (c.nreg 170050) + 3) =
        IOrc.blkT s.m₀ s.h (c.nreg 170052) (c.nreg 170050) := hS.mem _ ad
    have hTb' : IOrc.blkT s.m₀ s.h (c.nreg 170052) (c.nreg 170050) ≤ 2 ^ c.nreg 170052 := hTb
    exec_block
    all_goals first | omega | skip
    all_goals grind [TEnv.r16]
    all_goals grind [TEnv.r16]

/-- **The right candidate**: the start vertex `hi` of an edge (`g = 0`), else the top of the
block `(g, q_r)` (after the decrement). -/
theorem candR_exec (c : Config) (hw : WordsBounded W c) (hS : TEnv P W O s c)
    (hblk : 1 ≤ c.nreg 170052 → c.nreg 170052 < s.m₀ s.h ∧
      (c.nreg 170051 + 1) * 2 ^ c.nreg 170052 ≤ P.n - 1)
    (hhi : c.nreg 170055 + 2 ^ c.nreg 170052 ≤ P.n) :
    runs P W IOrc.candR c 12 c', c'.nreg 170059 = (if c.nreg 170052 = 0 then c.nreg 170055 else
        c.nreg 170055 + IOrc.blkT s.m₀ s.h (c.nreg 170052) (c.nreg 170051)) ∧
      keeps c' c [170056, 170059, 170067] ∧ c'.nmem = c.nmem := by
  have hW := hS.hW
  have_hA_2
  unfold IOrc.candR
  by_cases hg : c.nreg 170052 < c.nreg 170011
  · refine spec_ifLtN_true hg ?_
    exec_block
    grind [TEnv.r11]
  · refine_spec_ifLtN_false_5
    have m2 : c.nmem (s.m₀ (s.m₀ (s.h + 2) + c.nreg 170052) + 3 * c.nreg 170051) =
        IOrc.blkD s.m₀ s.h (c.nreg 170052) (c.nreg 170051) := hS.mem _ ae
    have m3 : c.nmem (IOrc.blkD s.m₀ s.h (c.nreg 170052) (c.nreg 170051) + 3) =
        IOrc.blkT s.m₀ s.h (c.nreg 170052) (c.nreg 170051) := hS.mem _ ad
    have hTb' : IOrc.blkT s.m₀ s.h (c.nreg 170052) (c.nreg 170051) ≤ 2 ^ c.nreg 170052 := hTb
    exec_block
    all_goals first | omega | skip
    all_goals grind [TEnv.r16]
    all_goals grind [TEnv.r16]

/-- **The running maximum.** -/
theorem cmpUpd_exec (c : Config) (hw : WordsBounded W c) (hS : TEnv P W O s c)
    (hv : c.nreg 170046 < P.n) (hc : c.nreg 170059 < P.n) :
    runs P W IOrc.cmpUpd c 250 c',
      c'.nreg 170046 = (if IOrc.Y P (c.nreg 170046) < IOrc.Y P (c.nreg 170059) then c.nreg 170059
        else c.nreg 170046) ∧
      (agreesOn r c' c, r ≠ 170046 → (r < 170060 ∨ 170067 ≤ r) → (r < 10000 ∨ 10500 ≤ r)) ∧ c'.nmem = c.nmem := by
  obtain ⟨c₁, k₁, e₁, hk₁, h60, h61, h63, h64, r₁⟩ : runsEq P W (block [.constN 170060 0, .copyN 170061 170046, .constN 170063 0, .copyN 170064 170059]) c 4 c₁,
    c₁.nreg 170060 = 0 ∧ c₁.nreg 170061 = c.nreg 170046 ∧
      c₁.nreg 170063 = 0 ∧ c₁.nreg 170064 = c.nreg 170059 ∧
      keeps c₁ c [170060, 170061, 170063, 170064] ∧
      c₁.nmem = c.nmem := by
    exec_block
    all_goals grind
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, b₂, t₂⟩ := auto SweepPrim.kbit_exec hS.good hS.nW c₁ e₁.wb_right (op := 1) (dst := 170066) _
    _ _ _ _ (sa := .vtx (c.nreg 170046))
    (sb := .vtx (c.nreg 170059)) (sd := .vtx (c.nreg 170046)) hv hc hv ⟨h60, h61⟩ ⟨h63, h64⟩ ⟨h60, h61⟩
  simp only [SignTest, SymPt.eval] at t₂
  have_hfr
  have c12 : c₂.nreg 170012 = 0 := by grind [TEnv.r12]
  by_cases hb : c₂.nreg 170012 < c₂.nreg 170066
  · refine ⟨_, _, e₁ ;; e₂ ;; .ifLtN_true hb (IOrc.exec_copyN_upd e₂.wb_right 170046 170059), by omega, ?_, by grind, ?_⟩
    all_goals grind
  · refine ⟨_, _, e₁ ;; e₂ ;; .ifLtN_false hb (.skip e₂.wb_right), by omega, ?_,
      by omega, ?_⟩
    all_goals grind

/-! ## The invariant of the cover -/

/-- **The invariant of the cover of `[x, y]`**: the grade registers, the covered ranges `[x, lo]`
and `[hi, y]` below the running maximum, which is a good vertex. -/
structure TopI (P : Polygon) (W : ℕ) (O : OracleIface) (s : TSt) (x y : ℕ) (G : ℕ → Prop)
    (c : Config) : Prop where
  env : TEnv P W O s c
  pw : c.nreg 170053 = 2 ^ c.nreg 170052
  lo : c.nreg 170054 = c.nreg 170050 * c.nreg 170053
  hi : c.nreg 170055 = c.nreg 170051 * c.nreg 170053
  xlo : x ≤ c.nreg 170054
  qq : c.nreg 170050 ≤ c.nreg 170051
  hiy : c.nreg 170055 ≤ y
  yn : y ≤ P.n - 1
  cap : y - x ≤ 2 ^ (s.m₀ s.h - 1)
  vbG : G (c.nreg 170046)
  vbn : c.nreg 170046 < P.n
  cov : ∀ v, (x ≤ v ∧ v ≤ c.nreg 170054) ∨ (c.nreg 170055 ≤ v ∧ v ≤ y) →
    IOrc.Y P v ≤ IOrc.Y P (c.nreg 170046)
  good : ∀ v, x ≤ v → v ≤ y → G v

theorem TopI.keep {x y : ℕ} {G : ℕ → Prop} {c c' : Config} (hI : TopI P W O s x y G c)
    (hk : agreesOn r c' c, (170000 ≤ r ∧ r < 170030) ∨ (170046 ≤ r ∧ r < 170056))
    (hm : c'.nmem = c.nmem) (hA : c'.nreg ALLOC = c.nreg ALLOC) : TopI P W O s x y G c' := by
  have k : agreesOn r c' c, 170046 ≤ r → r < 170056 := by grind
  refine ⟨auto hI.env.keep, ?_, ?_, ?_, ?_, ?_, ?_, hI.yn, hI.cap, ?_, ?_, ?_, hI.good⟩
  all_goals simp only [k 170046 (by norm_num) (by norm_num), k 170050 (by norm_num) (by norm_num), k 170051 (by norm_num) (by norm_num), k 170052 (by norm_num) (by norm_num), k 170053 (by norm_num) (by norm_num), k 170054 (by norm_num) (by norm_num), k 170055 (by norm_num) (by norm_num)]
  · exact hI.pw
  · exact hI.lo
  · exact hI.hi
  · exact hI.xlo
  · exact hI.qq
  · exact hI.hiy
  · exact hI.vbG
  · exact hI.vbn
  · exact hI.cov

/-- **The left block of a grade.** -/
theorem stepL_exec (c : Config) (hw : WordsBounded W c)
    (hI : TopI P W O s x y G c) (hpar : c.nreg 170058 = c.nreg 170050 % 2)
    (hlt : c.nreg 170050 < c.nreg 170051) :
    runs P W IOrc.stepL c 280 c', TopI P W O s x y G c' ∧
      c'.nreg 170050 = c.nreg 170050 + c.nreg 170050 % 2 ∧ c'.nreg 170051 = c.nreg 170051 ∧
      c'.nreg 170052 = c.nreg 170052 ∧
      (agreesOn r c' c, (r < 170046 ∨ 170070 ≤ r) → (r < 10000 ∨ 10500 ≤ r)) ∧
      IOrc.Y P (c.nreg 170046) ≤ IOrc.Y P (c'.nreg 170046) ∧ c'.nmem = c.nmem := by
  have hS := hI.env
  have_hpw
  have hprod : (c.nreg 170050 + 1) * 2 ^ c.nreg 170052 = c.nreg 170054 + c.nreg 170053 := by
    grind
  have_hloHi
  have_hxlo
  have hqlo : c.nreg 170050 ≤ c.nreg 170054 := by
    rw [hlo, hpw]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hblk : 1 ≤ c.nreg 170052 → c.nreg 170052 < s.m₀ s.h ∧
      (c.nreg 170050 + 1) * 2 ^ c.nreg 170052 ≤ P.n - 1 := fun hg1 =>
    ⟨auto IOrc.pow_le_of_cap hg1 _ hI.cap, by omega⟩
  unfold IOrc.stepL
  by_cases hodd : c.nreg 170012 < c.nreg 170058
  · refine spec_ifLtN_true hodd ?_
    have h1 : c.nreg 170050 % 2 = 1 := by omega
    -- the candidate
    obtain ⟨c₁, k₁, e₁, hk₁, v59, r₁, m₁⟩ := auto candL_exec c
    have hcand : c₁.nreg 170059 < P.n ∧ x ≤ c₁.nreg 170059 ∧ c₁.nreg 170059 ≤ y := by
      rw [v59]
      split_ifs with hg0
      · omega
      · obtain ⟨hgΛ, hb⟩ := auto hblk
        have hT := (IOrc.block_top hS.grade hgΛ hb).2.2.2.2.1
        grind [IOrc.blkT]
    -- every vertex of the block is below the candidate
    have hblkv : ∀ v, c.nreg 170054 < v → v ≤ c.nreg 170054 + c.nreg 170053 →
        IOrc.Y P v ≤ IOrc.Y P (c₁.nreg 170059) := by
      intro_v
      · grind
      · obtain ⟨hgΛ, hb⟩ := auto hblk
        have hT := auto (IOrc.block_top hS.grade hgΛ hb).2.2.2.2.2 (v - c.nreg 170054)
        grind [IOrc.blkT]
    have S₁ : TEnv P W O s c₁ := by grind [TEnv.keep]
    have v46 : c₁.nreg 170046 = c.nreg 170046 := by grind
    obtain_c₂_2
    have k2 : agreesOn r c₂ c, (r < 170046 ∨ 170070 ≤ r) → (r < 10000 ∨ 10500 ≤ r) := fun r h1 h2 => by
      rwd [r₂, r₁]
    have k2' : agreesOn r c₂ c, 170050 ≤ r → r < 170056 := by grind
    have S₂ : TEnv P W O s c₂ := auto S₁.keep
    have w₂ := e₂.wb_right
    have hmx := IOrc.Y_max_le (P := P) (a := c.nreg 170046) (b := c₁.nreg 170059)
    rw [← v46, ← v46'] at hmx
    refine spec_seq ⟨c₁, k₁, e₁, spec_seq ⟨c₂, k₂, e₂, ?_⟩⟩
    have hW := hS.hW
    exec_block
    · grind [TEnv.r11]
    · grind
    refine ⟨by omega, ⟨auto S₂.keep, ?_, ?_, ?_, ?_, ?_, ?_, hI.yn, hI.cap, ?_, ?_, ?_,
        hI.good⟩, ?_, ?_, ?_, fun r h1 h2 => ?_, ?_, m₂.trans m₁⟩
    all_goals config_simp
    all_goals try rw [S₂.r11]
    all_goals_auto
    · omega
    · grind
    · omega
    · omega
    · omega
    · omega
    · grind [TopI.vbG, TopI.good]
    · rw [v46']; split_ifs
      · omega
      · rw [v46]; exact hI.vbn
    · intro v hv
      by_cases hv1 : v ≤ c.nreg 170054
      · exact (auto hI.cov v).trans (v46 ▸ hmx.1)
      by_cases hv2 : c.nreg 170055 ≤ v
      · exact (auto hI.cov v).trans (v46 ▸ hmx.1)
      grind
    · omega
    · grind
    grind
  · refine spec_ifLtN_false hodd ?_
    have h0 : c.nreg 170050 % 2 = 0 := by grind [TEnv.r12]
    refine auto spec_skip

/-- **The right block of a grade.** -/
theorem stepR_exec (c : Config) (hw : WordsBounded W c)
    (hI : TopI P W O s x y G c) (hpar : c.nreg 170058 = c.nreg 170051 % 2)
    (hlt : c.nreg 170051 % 2 = 1 → c.nreg 170050 < c.nreg 170051) :
    runs P W IOrc.stepR c 280 c', TopI P W O s x y G c' ∧
      c'.nreg 170051 = c.nreg 170051 - c.nreg 170051 % 2 ∧ c'.nreg 170050 = c.nreg 170050 ∧
      c'.nreg 170052 = c.nreg 170052 ∧
      (agreesOn r c' c, (r < 170046 ∨ 170070 ≤ r) → (r < 10000 ∨ 10500 ≤ r)) ∧
      IOrc.Y P (c.nreg 170046) ≤ IOrc.Y P (c'.nreg 170046) ∧ c'.nmem = c.nmem := by
  have hS := hI.env
  have_hpw
  have_hxlo
  unfold IOrc.stepR
  by_cases hodd : c.nreg 170012 < c.nreg 170058
  · refine spec_ifLtN_true hodd ?_
    have h1 : c.nreg 170051 % 2 = 1 := by omega
    have hlt' := hlt h1
    have hprod : c.nreg 170051 * c.nreg 170053 = (c.nreg 170051 - 1) * c.nreg 170053 +
        c.nreg 170053 := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : c.nreg 170053 ≤ c.nreg 170051 * c.nreg 170053 :=
        auto Nat.le_mul_of_pos_left
      omega
    have_hloHi
    refine spec_seq ?_
    exec_block
    -- the configuration after the decrement
    set c₀ := IOrc.decCfg c with hc₀
    have k0 : keeps c₀ c [170051, 170055] := fun r a b => by
      rw [hc₀]; simp [IOrc.decCfg, upd, a, b]
    have c51 : c₀.nreg 170051 = c.nreg 170051 - 1 := by rw [hc₀]; simp only [IOrc.decCfg]; grind [TEnv.r11]
    have c55 : c₀.nreg 170055 = c.nreg 170055 - c.nreg 170053 := by rw [hc₀]; simp only [IOrc.decCfg]; config_simp
    have S₀ : TEnv P W O s c₀ := auto hS.keep _
      fun a _ => rfl
    have hblk : 1 ≤ c₀.nreg 170052 → c₀.nreg 170052 < s.m₀ s.h ∧
        (c₀.nreg 170051 + 1) * 2 ^ c₀.nreg 170052 ≤ P.n - 1 := fun hg1 => by
      rwd [k0] at hg1 ⊢
      refine ⟨auto IOrc.pow_le_of_cap hg1 _ hI.cap, ?_⟩
      grind
    obtain ⟨c₁, k₁, e₁, hk₁, v59, r₁, m₁⟩ := auto candR_exec c₀ (‹_›)
    rwd [c55, k0, c51] at v59
    have hcand : c₁.nreg 170059 < P.n ∧ x ≤ c₁.nreg 170059 ∧ c₁.nreg 170059 ≤ y := by
      rw [v59]
      split_ifs with hg0
      · omega
      · obtain ⟨hgΛ, hb⟩ := auto hblk
        rw [auto k0 170052] at hgΛ hb; rw [c51] at hb
        have hT := (IOrc.block_top hS.grade hgΛ hb).2.2.2.2.1
        grind [IOrc.blkT]
    have hblkv : ∀ v, c.nreg 170055 - c.nreg 170053 ≤ v → v < c.nreg 170055 →
        IOrc.Y P v ≤ IOrc.Y P (c₁.nreg 170059) := by
      intro_v
      · grind
      · obtain ⟨hgΛ, hb⟩ := auto hblk
        rw [auto k0 170052] at hgΛ hb; rw [c51] at hb
        have hT := auto (IOrc.block_top hS.grade hgΛ hb).2.2.2.2.2 (v - (c.nreg 170055 - c.nreg 170053))
        grind [IOrc.blkT]
    have S₁ : TEnv P W O s c₁ := auto S₀.keep
    have v46 : c₁.nreg 170046 = c.nreg 170046 := by
      grind
    obtain_c₂_2
    have hmx := IOrc.Y_max_le (P := P) (a := c.nreg 170046) (b := c₁.nreg 170059)
    rw [← v46, ← v46', v46] at hmx
    have k2' : agreesOn r c₂ c₀, 170050 ≤ r → r < 170056 := by grind
    refine ⟨c₂, k₁ + k₂, e₁ ;; e₂, by omega, ⟨auto S₁.keep _ _ (by rwd [r₂]), ?_, ?_, ?_, ?_, ?_, ?_, hI.yn, hI.cap, ?_,
        ?_, ?_, hI.good⟩, ?_, ?_, ?_, fun r h1 h2 => ?_, ?_, m₂.trans m₁⟩
    all_goals_auto
    all_goals try rw [c51]
    all_goals try rw [c55]
    all_goals try rw [auto k0 170050]
    all_goals try rw [auto k0 170052]
    all_goals try rw [auto k0 170053]
    all_goals try rw [auto k0 170054]
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · grind [TopI.vbG, TopI.good]
    · rw [v46']; split_ifs
      · omega
      · rw [v46]; exact hI.vbn
    · intro v hv
      by_cases hv1 : v ≤ c.nreg 170054
      · exact (auto hI.cov v).trans hmx.1
      by_cases hv2 : c.nreg 170055 ≤ v
      · exact (auto hI.cov v).trans hmx.1
      grind
    all_goals grind
  · refine spec_ifLtN_false hodd ?_
    have h0 : c.nreg 170051 % 2 = 0 := by grind [TEnv.r12]
    refine auto spec_skip

/-- **The next grade**: IOrc.halve `q_l`, `q_r` (both even), double `2^g`. -/
theorem halve_exec (c : Config) (hw : WordsBounded W c)
    (hI : TopI P W O s x y G c) (hl : c.nreg 170050 % 2 = 0) (hr : c.nreg 170051 % 2 = 0)
    (hpn : c.nreg 170053 ≤ P.n) :
    runsEq P W IOrc.halve c 6 c', TopI P W O s x y G c' ∧
      c'.nreg 170050 = c.nreg 170050 / 2 ∧ c'.nreg 170051 = c.nreg 170051 / 2 ∧
      (agreesOn r c' c, (r < 170046 ∨ 170070 ≤ r)) ∧
      c'.nreg 170046 = c.nreg 170046 ∧ c'.nmem = c.nmem := by
  have hS := hI.env
  have hlow := ShootCut.grade_low hS.grade
  have hpw := hI.pw
  have hqhi : c.nreg 170051 ≤ c.nreg 170055 := by rw [hI.hi]; exact auto Nat.le_mul_of_pos_right
  have_hxlo
  have hqq := hI.qq
  have hqr : c.nreg 170051 ≤ P.n := by omega
  have h50 : c.nmem (s.m₀ (s.h + 3) + c.nreg 170050) = c.nreg 170050 / 2 := by
    rw [hS.mem _ (auto hlow.2.2)]; exact auto (hS.grade.holds).2.2.1
  have_h51
  have_hW
  have_hA_2
  have b2 := hlow.2.2 _ hqr
  exec_block_r17
  refine ⟨rfl, ⟨auto hS.keep, ?_, ?_, ?_, ?_, ?_, ?_, hI.yn, hI.cap, ?_, ?_, ?_, hI.good⟩,
    ?_, ?_, by grind, ?_, rfl⟩
  all_goals config_simp
  all_goals try rw [hS.r17]
  all_goals try rw [h50]
  all_goals try rw [h51]
  all_goals try rw [hS.r11]
  · rw [hpw, pow_succ]; ring
  · rw [hI.lo]
    obtain ⟨q, hq⟩ : ∃ q, c.nreg 170050 = 2 * q := ⟨c.nreg 170050 / 2, by omega⟩
    rwd [hq, Nat.mul_div_cancel_left]; ring
  · rw [hI.hi]
    obtain ⟨q, hq⟩ : ∃ q, c.nreg 170051 = 2 * q := ⟨c.nreg 170051 / 2, by omega⟩
    rwd [hq, Nat.mul_div_cancel_left]; ring
  · omega
  · omega
  · omega
  · exact hI.vbG
  · exact hI.vbn
  all_goals grind [TopI.cov]

/-- **One grade of the cover.** -/
theorem topBody_exec (c : Config) (hw : WordsBounded W c)
    (hI : TopI P W O s x y G c) (hlt : c.nreg 170050 < c.nreg 170051) :
    runs P W IOrc.topBody c 600 c', TopI P W O s x y G c' ∧
      2 * (c'.nreg 170051 - c'.nreg 170050) ≤ c.nreg 170051 - c.nreg 170050 ∧
      (agreesOn r c' c, (r < 170046 ∨ 170070 ≤ r) → (r < 10000 ∨ 10500 ≤ r)) ∧
      IOrc.Y P (c.nreg 170046) ≤ IOrc.Y P (c'.nreg 170046) ∧ c'.nmem = c.nmem := by
  have hpw := hI.pw
  have hqhi : c.nreg 170051 ≤ c.nreg 170055 := by rw [hI.hi]; exact auto Nat.le_mul_of_pos_right
  have hpn : c.nreg 170053 ≤ P.n := by
    have : (c.nreg 170050 + 1) * c.nreg 170053 ≤ c.nreg 170051 * c.nreg 170053 :=
      auto Nat.mul_le_mul_right
    rw [Nat.add_mul, Nat.one_mul, ← hI.lo, ← hI.hi] at this
    have := hI.hiy; have := hI.yn; omega
  -- `q_l`
  obtain ⟨c₁, k₁, e₁, hk₁, p₁, r₁, m₁⟩ := parL_exec c hw hI.env (by have := hI.hiy; have := hI.yn; omega)
  have_I₁
  obtain ⟨c₂, k₂, e₂, hk₂, I₂, q50, q51, q52, r₂, y₂, m₂⟩ := auto stepL_exec c₁ e₁.wb_right
  -- `q_r`
  obtain_c₃_2
  have f50 : c₃.nreg 170050 = c₂.nreg 170050 := by grind
  have f51 : c₃.nreg 170051 = c₂.nreg 170051 := by grind
  obtain ⟨c₄, k₄, e₄, hk₄, I₄, s51, s50, s52, r₄, y₄, m₄⟩ := auto stepR_exec c₃ e₃.wb_right (auto I₂.keep _
      m₃ ((by grind)))
  obtain ⟨c₅, k₅, e₅, hk₅, I₅, t50⟩ := auto halve_exec c₄ e₄.wb_right I₄
    _
    _
    (by grind [TopI.pw])
  rwd [r₁] at y₂
  rwd [r₃] at y₄
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, I₅, ?_, by grind⟩
  all_goals grind

/-- **The cover of `[x, y]`.**  From `q_l = x ≤ y = q_r` (`y ≤ n - 1`, `y - x` within the cap)
and a running maximum `170046` at least as high as both ends, `IOrc.topLoop` ends with a running
maximum at least as high as every vertex of `[x, y]`, within `602 size (y - x) + 6` steps. -/
theorem topLoop_exec (c : Config) (hw : WordsBounded W c)
    (hS : TEnv P W O s c) (hx : c.nreg 170050 = x) (hy : c.nreg 170051 = y) (hxy : x ≤ y)
    (hyn : y ≤ P.n - 1) (hcap : y - x ≤ 2 ^ (s.m₀ s.h - 1)) (hvG : G (c.nreg 170046))
    (hvn : c.nreg 170046 < P.n) (hvx : IOrc.Y P x ≤ IOrc.Y P (c.nreg 170046))
    (hvy : IOrc.Y P y ≤ IOrc.Y P (c.nreg 170046)) (hgood : ∀ v, x ≤ v → v ≤ y → G v) :
    runs P W IOrc.topLoop c (602 * Nat.log 2 (2 * (y - x)) + 6) c', TEnv P W O s c' ∧
      G (c'.nreg 170046) ∧ c'.nreg 170046 < P.n ∧
      (∀ v, x ≤ v → v ≤ y → IOrc.Y P v ≤ IOrc.Y P (c'.nreg 170046)) ∧
      (agreesOn r c' c, (r < 170046 ∨ 170070 ≤ r) → (r < 10000 ∨ 10500 ≤ r)) ∧
      IOrc.Y P (c.nreg 170046) ≤ IOrc.Y P (c'.nreg 170046) ∧ c'.nmem = c.nmem := by
  obtain ⟨c₀, k₀, e₀, hk₀, I₀, h50, h51, h46, r₀, m₀⟩ : runsEq P W (block [.constN 170052 0, .constN 170053 1, .copyN 170054 170050, .copyN 170055 170051]) c 4 c₀,
    TopI P W O s x y G c₀ ∧ c₀.nreg 170050 = x ∧ c₀.nreg 170051 = y ∧
      c₀.nreg 170046 = c.nreg 170046 ∧
      (agreesOn r c₀ c, (r < 170046 ∨ 170070 ≤ r)) ∧ c₀.nmem = c.nmem := by
    have hn := hS.nW
    exec_block
    all_goals first | omega | skip
    refine ⟨rfl, ⟨auto hS.keep, ?_, ?_, ?_, ?_, ?_, ?_, hyn, hcap, ?_, ?_, ?_, hgood⟩,
      ?_, ?_, ?_, by grind, rfl⟩
    all_goals config_simp
    all_goals try rw [hx]
    all_goals try rw [hy]
    all_goals grind
    all_goals grind
  let I : Config → Prop := fun c' => TopI P W O s x y G c' ∧ WordsBounded W c' ∧
    (agreesOn r c' c, (r < 170046 ∨ 170070 ≤ r) → (r < 10000 ∨ 10500 ≤ r)) ∧
    IOrc.Y P (c.nreg 170046) ≤ IOrc.Y P (c'.nreg 170046) ∧ c'.nmem = c.nmem
  obtain ⟨c', k, e, ⟨I', w', f', y', m'⟩, hex, hk⟩ := auto Exec.whileLtN_potential (W := W) I
    (fun c' => 602 * Nat.log 2 (2 * (c'.nreg 170051 - c'.nreg 170050))) _
    (fun c₁ ⟨I₁, w₁, f₁, y₁, m₁⟩ hlt => by
      obtain ⟨c₂, k₂, e₂, hk₂, I₂, hd, f₂, y₂, m₂⟩ := auto topBody_exec c₁
      refine ⟨c₂, k₂, e₂, ⟨I₂, e₂.wb_right, by grind,
        y₁.trans y₂, m₂.trans m₁⟩, ?_⟩
      have := auto IOrc.log_half_lt
      omega) ⟨I₀, e₀.wb_right, by grind, by grind, m₀⟩
  rw [h50, h51] at hk
  have hq := I'.qq
  refine_c_2
  grind [TopI.hi, TopI.lo]
