module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvRLib
public import Chazelle.Core.DownPhaseDrvRBktM
public import Chazelle.Core.NFBuildMain

/-!
# Down-phase driver (RAM side): the bucket distribution (a counting sort)

`bktS` distributes the `n` new event codes `base + q` (`q < n`) by their buckets
`bk q = m (BB + q) ≤ A` (a counting sort, `O(n + A)` steps).  Registers (band `bDownDrv`):
inputs `210022` (`BB`), `210031` (`n`), `210032` (`A`), `210033` (`base`); constants `210034`
(`1`), `210035` (`0`), `210039` (`A + 1`); the fresh arrays `C = 210036` (`A + 1` counters, at
the entry allocator `A₀`), `S = 210037` (`A + 1` bucket starts), `R = 210048` (`n` codes); the
counter `210038`, the running sum `210044`, scratch `210040 … 210047`.

**`bktS_exec`**: `seg R n = bktList bk n A base` (`DownPhaseDrvRBktM`), `S[b] = bstart b`,
`C[b] = bstart (b + 1)`, memory below `A₀` unchanged, cost `≤ 21 (A + 1) + 21 n + 30`.
-/

namespace Chazelle.Core.DrvR

open Machine Machine.Stmt Programs SortL BuildRam

@[expose] public section

/-! ## The program -/

variable {c₀ d d' : Config} {BB n A base A₀ j Cb x v Sb sv t Rb b : ℕ} {bk m₀ : ℕ → ℕ}

/-- Constants and the allocation of the three arrays. -/
def bkInit : Stmt :=
  block [.constN 210034 1, .constN 210035 0, .copyN 210036 9999, .addN 210039 210032 210034,
    .addN 210037 210036 210039, .addN 210048 210037 210039, .addN 9999 210048 210031,
    .constN 210038 0]

/-- Clear the counters. -/
def bkL1 : Stmt :=
  .whileLtN 210038 210039
    (block [.addN 210040 210036 210038, .storeN 210040 210035, .addN 210038 210038 210034])

/-- Count. -/
def bkL2 : Stmt :=
  .whileLtN 210038 210031
    (block [.addN 210040 210022 210038, .loadN 210041 210040, .addN 210042 210036 210041,
      .loadN 210043 210042, .addN 210043 210043 210034, .storeN 210042 210043,
      .addN 210038 210038 210034])

/-- Prefix sums: `C[b] := S[b] := s`, `s := s + count`. -/
def bkL3 : Stmt :=
  .whileLtN 210038 210039
    (block [.addN 210040 210036 210038, .loadN 210041 210040, .storeN 210040 210044,
      .addN 210042 210037 210038, .storeN 210042 210044, .addN 210044 210044 210041,
      .addN 210038 210038 210034])

/-- Place: `R[C[bk q]] := base + q`, `C[bk q] += 1`. -/
def bkL4 : Stmt :=
  .whileLtN 210038 210031
    (block [.addN 210040 210022 210038, .loadN 210041 210040, .addN 210042 210036 210041,
      .loadN 210043 210042, .addN 210046 210048 210043, .addN 210047 210033 210038,
      .storeN 210046 210047, .addN 210043 210043 210034, .storeN 210042 210043,
      .addN 210038 210038 210034])

/-- **The bucket distribution.** -/
def bktS : Stmt :=
  bkInit ;; bkL1 ;; .instr (.constN 210038 0) ;; bkL2 ;;
    block [.constN 210038 0, .constN 210044 0] ;; bkL3 ;;
      .instr (.constN 210038 0) ;; bkL4

/-- The registers the loop bodies write. -/
def Bbody (r : ℕ) : Bool := decide (r = 210038) || decide (210040 ≤ r ∧ r ≤ 210047)

/-- The registers `bktS` writes. -/
def Bbkt (r : ℕ) : Bool := decide (210034 ≤ r ∧ r ≤ 210048) || decide (r = 9999)

attribute [grind =] Bbody Bbkt

/-! ## The invariants -/

/-- The registers during the loops (relative to the entry configuration `c₀`). -/
structure BkR (c₀ : Config) (BB n A base A₀ : ℕ) (d : Config) : Prop where
  r22 : d.nreg 210022 = BB
  r31 : d.nreg 210031 = n
  r32 : d.nreg 210032 = A
  r33 : d.nreg 210033 = base
  r34 : d.nreg 210034 = 1
  r35 : d.nreg 210035 = 0
  r36 : d.nreg 210036 = A₀
  r37 : d.nreg 210037 = A₀ + (A + 1)
  r39 : d.nreg 210039 = A + 1
  r48 : d.nreg 210048 = A₀ + (A + 1) + (A + 1)
  fr : ∀ r, Bbkt r = false → d.nreg r = c₀.nreg r
  alloc : d.nreg ALLOC = A₀ + (A + 1) + (A + 1) + n
  rr : ∀ r, Bbkt r = false → d.rreg r = c₀.rreg r
  rm : d.rmem = c₀.rmem
  out : d.output = c₀.output

/-- The register facts survive a body (its writes are in `Bbody`). -/
theorem BkR.body (h : BkR c₀ BB n A base A₀ d)
    (hf : FrameM Bbody d d') : BkR c₀ BB n A base A₀ d' := by
  have e := hf.1
  refine ⟨(e _ (by decide)).trans h.r22, (e _ (by decide)).trans h.r31,
    (e _ (by decide)).trans h.r32, (e _ (by decide)).trans h.r33, (e _ (by decide)).trans h.r34,
    (e _ (by decide)).trans h.r35, (e _ (by decide)).trans h.r36, (e _ (by decide)).trans h.r37,
    (e _ (by decide)).trans h.r39, (e _ (by decide)).trans h.r48, fun r hr => ?_,
    (e _ (by decide)).trans h.alloc, fun r hr => ?_, hf.2.2.1.trans h.rm, hf.2.2.2.trans h.out⟩
  all_goals grind [fr, rr]

theorem wrM_L1 : wrM Bbody
    (block [.addN 210040 210036 210038, .storeN 210040 210035, .addN 210038 210038 210034]) =
      true := by decide

theorem wrM_L2 : wrM Bbody
    (block [.addN 210040 210022 210038, .loadN 210041 210040, .addN 210042 210036 210041,
      .loadN 210043 210042, .addN 210043 210043 210034, .storeN 210042 210043,
      .addN 210038 210038 210034]) = true := by decide

theorem wrM_L3 : wrM Bbody
    (block [.addN 210040 210036 210038, .loadN 210041 210040, .storeN 210040 210044,
      .addN 210042 210037 210038, .storeN 210042 210044, .addN 210044 210044 210041,
      .addN 210038 210038 210034]) = true := by decide

theorem wrM_L4 : wrM Bbody
    (block [.addN 210040 210022 210038, .loadN 210041 210040, .addN 210042 210036 210041,
      .loadN 210043 210042, .addN 210046 210048 210043, .addN 210047 210033 210038,
      .storeN 210046 210047, .addN 210043 210043 210034, .storeN 210042 210043,
      .addN 210038 210038 210034]) = true := by decide

/-! ## The bodies -/

section exec

variable {P : Polygon} {W : ℕ}

theorem body1_exec (d : Config) (hw : WordsBounded W d) (h36 : d.nreg 210036 = Cb)
    (h38 : d.nreg 210038 = j) (h34 : d.nreg 210034 = 1) (h35 : d.nreg 210035 = 0)
    (hW : Cb + j + 1 ≤ W) :
    runsEq P W (block [.addN 210040 210036 210038, .storeN 210040 210035,
      .addN 210038 210038 210034]) d 3 d', d'.nreg 210038 = j + 1 ∧
      d'.nmem = upd d.nmem (Cb + j) 0 ∧ FrameM Bbody d d' := by
  obtain ⟨d', k, ex, hk, h1, h2⟩ : runsEq P W (block [.addN 210040 210036 210038,
      .storeN 210040 210035, .addN 210038 210038 210034]) d 3 d',
    d'.nreg 210038 = j + 1 ∧ d'.nmem = upd d.nmem (Cb + j) 0 := by
    exec_block
    all_goals grind
  exact ⟨d', k, ex, hk, h1, h2, exec_frameM ex wrM_L1⟩

theorem body2_exec (d : Config) (hw : WordsBounded W d)
    (h36 : d.nreg 210036 = Cb) (h22 : d.nreg 210022 = BB) (h38 : d.nreg 210038 = j)
    (h34 : d.nreg 210034 = 1) (hx : d.nmem (BB + j) = x) (hv : d.nmem (Cb + x) = v)
    (hW1 : BB + j ≤ W) (hW2 : Cb + x ≤ W) (hW3 : v + 1 ≤ W) (hW4 : j + 1 ≤ W) :
    runsEq P W (block [.addN 210040 210022 210038, .loadN 210041 210040,
      .addN 210042 210036 210041, .loadN 210043 210042, .addN 210043 210043 210034,
      .storeN 210042 210043, .addN 210038 210038 210034]) d 7 d',
      d'.nreg 210038 = j + 1 ∧ d'.nmem = upd d.nmem (Cb + x) (v + 1) ∧ FrameM Bbody d d' := by
  obtain ⟨d', k, ex, hk, h1, h2⟩ : runsEq P W (block [.addN 210040 210022 210038,
      .loadN 210041 210040, .addN 210042 210036 210041, .loadN 210043 210042,
      .addN 210043 210043 210034, .storeN 210042 210043, .addN 210038 210038 210034]) d 7 d',
    d'.nreg 210038 = j + 1 ∧ d'.nmem = upd d.nmem (Cb + x) (v + 1) := by
    exec_block
    all_goals grind
  exact ⟨d', k, ex, hk, h1, h2, exec_frameM ex wrM_L2⟩

theorem body3_exec (d : Config) (hw : WordsBounded W d)
    (h36 : d.nreg 210036 = Cb) (h37 : d.nreg 210037 = Sb) (h38 : d.nreg 210038 = j)
    (h34 : d.nreg 210034 = 1) (h44 : d.nreg 210044 = sv) (ht : d.nmem (Cb + j) = t)
    (hW1 : Cb + j ≤ W) (hW2 : Sb + j ≤ W) (hW3 : sv + t ≤ W) (hW4 : j + 1 ≤ W) :
    runsEq P W (block [.addN 210040 210036 210038, .loadN 210041 210040,
      .storeN 210040 210044, .addN 210042 210037 210038, .storeN 210042 210044,
      .addN 210044 210044 210041, .addN 210038 210038 210034]) d 7 d',
      d'.nreg 210038 = j + 1 ∧ d'.nreg 210044 = sv + t ∧
      d'.nmem = upd (upd d.nmem (Cb + j) sv) (Sb + j) sv ∧ FrameM Bbody d d' := by
  obtain ⟨d', k, ex, hk, h1, h2, h3⟩ : runsEq P W (block [.addN 210040 210036 210038,
      .loadN 210041 210040, .storeN 210040 210044, .addN 210042 210037 210038,
      .storeN 210042 210044, .addN 210044 210044 210041, .addN 210038 210038 210034]) d 7 d',
    d'.nreg 210038 = j + 1 ∧ d'.nreg 210044 = sv + t ∧
      d'.nmem = upd (upd d.nmem (Cb + j) sv) (Sb + j) sv := by
    exec_block
    all_goals grind
  exact ⟨d', k, ex, hk, h1, h2, h3, exec_frameM ex wrM_L3⟩

theorem body4_exec (d : Config) (hw : WordsBounded W d)
    (h36 : d.nreg 210036 = Cb) (h22 : d.nreg 210022 = BB) (h38 : d.nreg 210038 = j)
    (h48 : d.nreg 210048 = Rb) (h33 : d.nreg 210033 = base)
    (h34 : d.nreg 210034 = 1) (hx : d.nmem (BB + j) = x) (hv : d.nmem (Cb + x) = v)
    (hW1 : BB + j ≤ W) (hW2 : Cb + x ≤ W) (hW3 : Rb + v + 1 ≤ W) (hW4 : base + j ≤ W)
    (hW5 : j + 1 ≤ W) :
    runsEq P W (block [.addN 210040 210022 210038, .loadN 210041 210040,
      .addN 210042 210036 210041, .loadN 210043 210042, .addN 210046 210048 210043,
      .addN 210047 210033 210038, .storeN 210046 210047, .addN 210043 210043 210034,
      .storeN 210042 210043, .addN 210038 210038 210034]) d 10 d', d'.nreg 210038 = j + 1 ∧
      d'.nmem = upd (upd d.nmem (Rb + v) (base + j)) (Cb + x) (v + 1) ∧ FrameM Bbody d d' := by
  obtain ⟨d', k, ex, hk, h1, h2⟩ : runsEq P W (block [.addN 210040 210022 210038,
      .loadN 210041 210040, .addN 210042 210036 210041, .loadN 210043 210042,
      .addN 210046 210048 210043, .addN 210047 210033 210038, .storeN 210046 210047,
      .addN 210043 210043 210034, .storeN 210042 210043, .addN 210038 210038 210034]) d 10 d',
    d'.nreg 210038 = j + 1 ∧
      d'.nmem = upd (upd d.nmem (Rb + v) (base + j)) (Cb + x) (v + 1) := by
    exec_block <;> grind
  exact ⟨d', k, ex, hk, h1, h2, exec_frameM ex wrM_L4⟩

/-! ## The memory during the loops -/

/-- After the first `j` iterations of the first loop. -/
def mem1 (m₀ : ℕ → ℕ) (A₀ j a : ℕ) : ℕ := if A₀ ≤ a ∧ a < A₀ + j then 0 else m₀ a

/-- During the second loop. -/
def mem2 (m₀ bk : ℕ → ℕ) (A₀ A j a : ℕ) : ℕ :=
  if A₀ ≤ a ∧ a < A₀ + (A + 1) then bcnt bk j (a - A₀) else m₀ a

/-- During the third loop. -/
def mem3 (m₀ bk : ℕ → ℕ) (n A₀ A j a : ℕ) : ℕ :=
  if A₀ ≤ a ∧ a < A₀ + (A + 1) then
    (if a - A₀ < j then bstart bk n (a - A₀) else bcnt bk n (a - A₀))
  else if A₀ + (A + 1) ≤ a ∧ a < A₀ + (A + 1) + j then bstart bk n (a - (A₀ + (A + 1)))
  else m₀ a

/-- The two arrays during the fourth loop. -/
def memCS (m₀ bk : ℕ → ℕ) (n A₀ A j a : ℕ) : ℕ :=
  if A₀ ≤ a ∧ a < A₀ + (A + 1) then bstart bk n (a - A₀) + bcnt bk j (a - A₀)
  else if A₀ + (A + 1) ≤ a ∧ a < A₀ + (A + 1) + (A + 1) then bstart bk n (a - (A₀ + (A + 1)))
  else m₀ a

theorem bcnt_le (bk : ℕ → ℕ) (q b : ℕ) : bcnt bk q b ≤ q := by
  grind [bfilt, bcnt]

theorem bstart_le (hA : ∀ q, q < n → bk q ≤ A) (hb : b ≤ A + 1) :
    bstart bk n b ≤ n := by
  have := bstart_mono (bk := bk) n hb
  rw [bstart_all hA] at this; omega

/-! ## The loops -/

/-- The loop invariant of the first loop. -/
def I1 (W : ℕ) (c₀ : Config) (BB n A base A₀ : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (d : Config) : Prop :=
  WordsBounded W d ∧ BkR c₀ BB n A base A₀ d ∧ d.nreg 210038 = j ∧ ∀ a, d.nmem a = mem1 m₀ A₀ j a

set_option hygiene false

local macro "exact_d_2" : tactic => `(tactic| (
    exact ⟨d', k, ex, hI, by omega⟩))

local macro "refine_d_2" : tactic => `(tactic| (
    refine ⟨d', k, ex, ⟨ex.wb_right, hR.body hf, h38', fun a => ?_⟩, by omega⟩
    rw [hm', Machine.upd_apply, hm]))

theorem loop1_exec
    (hroom : A₀ + (A + 1) + 1 ≤ W) (h : I1 W c₀ BB n A base A₀ m₀ 0 d) :
    ∃ d' k, Exec P W bkL1 d d' k ∧ I1 W c₀ BB n A base A₀ m₀ (A + 1) d' ∧
      k ≤ 5 * (A + 1) + 2 := by
  obtain ⟨d', k, ex, hI, hk⟩ := forLoop
    (I1 W c₀ BB n A base A₀ m₀) 3 (A + 1)
    (fun j d ⟨hw, hR, h38, _⟩ => ⟨hw, h38, hR.r39⟩)
    (fun j d hj ⟨hw, hR, h38, hm⟩ => by
      obtain ⟨d', k, ex, hk, h38', hm', hf⟩ := auto body1_exec (P := P) d hw hR.r36 h38 hR.r34 hR.r35
      refine_d_2
      grind [mem1]) h (Nat.zero_le _)
  exact_d_2

/-- The loop invariant of the second loop. -/
def I2 (W : ℕ) (c₀ : Config) (BB n A base A₀ : ℕ) (m₀ bk : ℕ → ℕ) (j : ℕ) (d : Config) :
    Prop :=
  WordsBounded W d ∧ BkR c₀ BB n A base A₀ d ∧ d.nreg 210038 = j ∧
    ∀ a, d.nmem a = mem2 m₀ bk A₀ A j a

theorem loop2_exec (hBB : BB + n ≤ A₀)
    (hbkd : ∀ q, q < n → m₀ (BB + q) = bk q)
    (hbk : ∀ q, q < n → bk q ≤ A) (hroom : A₀ + (A + 1) + n + 1 ≤ W)
    (h : I2 W c₀ BB n A base A₀ m₀ bk 0 d) :
    ∃ d' k, Exec P W bkL2 d d' k ∧ I2 W c₀ BB n A base A₀ m₀ bk n d' ∧ k ≤ 9 * n + 2 := by
  obtain ⟨d', k, ex, hI, hk⟩ := forLoop
    (I2 W c₀ BB n A base A₀ m₀ bk) 7 n
    (fun j d ⟨hw, hR, h38, _⟩ => ⟨hw, h38, hR.r31⟩)
    (fun j d hj ⟨hw, hR, h38, hm⟩ => by
      have hvb := bcnt_le bk j (bk j)
      obtain ⟨d', k, ex, hk, h38', hm', hf⟩ := auto body2_exec (P := P) d hw hR.r36 hR.r22 h38 hR.r34
        (by
          grind [mem2]) (show d.nmem (A₀ + bk j) = bcnt bk j (bk j) by
          grind [mem2])
      refine_d_2
      unfold mem2
      by_cases ha : a = A₀ + bk j
      · rw [ite_eq_left ha, auto ite_eq_left, show a - A₀ = bk j by omega, bcnt_succ, ite_eq_left rfl]
      · split_ifs with h1
        · rwd [bcnt_succ, ite_eq_right, Nat.add_zero]
        omega) h (Nat.zero_le _)
  exact_d_2

/-- The loop invariant of the third loop. -/
def I3 (W : ℕ) (c₀ : Config) (BB n A base A₀ : ℕ) (m₀ bk : ℕ → ℕ) (j : ℕ) (d : Config) :
    Prop :=
  WordsBounded W d ∧ BkR c₀ BB n A base A₀ d ∧ d.nreg 210038 = j ∧
    d.nreg 210044 = bstart bk n j ∧ ∀ a, d.nmem a = mem3 m₀ bk n A₀ A j a

theorem loop3_exec
    (hbk : ∀ q, q < n → bk q ≤ A) (hroom : A₀ + (A + 1) + (A + 1) + n + 1 ≤ W)
    (h : I3 W c₀ BB n A base A₀ m₀ bk 0 d) :
    ∃ d' k, Exec P W bkL3 d d' k ∧ I3 W c₀ BB n A base A₀ m₀ bk (A + 1) d' ∧
      k ≤ 9 * (A + 1) + 2 := by
  obtain ⟨d', k, ex, hI, hk⟩ := forLoop
    (I3 W c₀ BB n A base A₀ m₀ bk) 7 (A + 1)
    (fun j d ⟨hw, hR, h38, _⟩ => ⟨hw, h38, hR.r39⟩)
    (fun j d hj ⟨hw, hR, h38, h44, hm⟩ => by
      have hs1 := bstart_le hbk (show j + 1 ≤ A + 1 by omega)
      rw [bstart_succ] at hs1
      obtain ⟨d', k, ex, hk, h38', h44', hm', hf⟩ := auto body3_exec (P := P) d hw hR.r36 hR.r37 h38
        hR.r34 h44 (show d.nmem (A₀ + j) = bcnt bk n j by
          grind [mem3])
      refine ⟨d', k, ex, ⟨ex.wb_right, hR.body hf, h38', by rw [h44', bstart_succ], fun a => ?_⟩,
        by omega⟩
      rw [hm', Machine.upd_apply, Machine.upd_apply, hm]
      grind [mem3]) h (Nat.zero_le _)
  exact_d_2

/-- The loop invariant of the fourth loop. -/
def I4 (W : ℕ) (c₀ : Config) (BB n A base A₀ : ℕ) (m₀ bk : ℕ → ℕ) (j : ℕ) (d : Config) :
    Prop :=
  WordsBounded W d ∧ BkR c₀ BB n A base A₀ d ∧ d.nreg 210038 = j ∧
    (∀ a, a < A₀ + (A + 1) + (A + 1) → d.nmem a = memCS m₀ bk n A₀ A j a) ∧
    ∀ q, q < j → d.nmem (A₀ + (A + 1) + (A + 1) + slot bk n q) = base + q

theorem loop4_exec (hBB : BB + n ≤ A₀)
    (hbkd : ∀ q, q < n → m₀ (BB + q) = bk q)
    (hbk : ∀ q, q < n → bk q ≤ A) (hroom : A₀ + (A + 1) + (A + 1) + n + 1 ≤ W)
    (hbase : base + n ≤ W) (h : I4 W c₀ BB n A base A₀ m₀ bk 0 d) :
    ∃ d' k, Exec P W bkL4 d d' k ∧ I4 W c₀ BB n A base A₀ m₀ bk n d' ∧ k ≤ 12 * n + 2 := by
  obtain ⟨d', k, ex, hI, hk⟩ := forLoop
    (I4 W c₀ BB n A base A₀ m₀ bk) 10 n
    (fun j d ⟨hw, hR, h38, _⟩ => ⟨hw, h38, hR.r31⟩)
    (fun j d hj ⟨hw, hR, h38, hm, hq⟩ => by
      have hsl := slot_lt hj hbk
      obtain ⟨d', k, ex, hk, h38', hm', hf⟩ := auto body4_exec (P := P) d hw hR.r36 hR.r22 h38 hR.r48
        hR.r33 hR.r34 (by
          grind [memCS]) (show d.nmem (A₀ + bk j) = slot bk n j by
          grind [slot, memCS])
      refine ⟨d', k, ex, ⟨ex.wb_right, hR.body hf, h38', fun a ha => ?_, fun q hq' => ?_⟩, by omega⟩
      · rw [hm', Machine.upd_apply, Machine.upd_apply]
        by_cases hb : a = A₀ + bk j
        · rw [ite_eq_left hb]
          unfold memCS
          rw [auto ite_eq_left, show a - A₀ = bk j by omega, bcnt_succ, ite_eq_left rfl]
          unfold slot; omega
        · rwd [ite_eq_right hb, ite_eq_right, hm _ ha]
          unfold memCS
          split_ifs with h1
          all_goals first | rfl | rw [bcnt_succ, auto ite_eq_right, Nat.add_zero]
      · rw [hm', Machine.upd_apply, Machine.upd_apply, auto ite_eq_right]
        by_cases hqj : q = j
        · grind
        · have hne : slot bk n q ≠ slot bk n j := fun h' => hqj (auto slot_inj _ hj h')
          grind) h (Nat.zero_le _)
  exact_d_2

theorem wrM_init : wrM Bbkt bkInit = true := by decide

theorem wrM_reset1 : wrM Bbody (.instr (.constN 210038 0)) = true := by decide

theorem wrM_reset2 : wrM Bbody (block [.constN 210038 0, .constN 210044 0]) = true := by decide

/-- **The bucket distribution.** -/
theorem bktS_exec (c : Config) (hw : WordsBounded W c)
    (h22 : c.nreg 210022 = BB) (h31 : c.nreg 210031 = n) (h32 : c.nreg 210032 = A)
    (h33 : c.nreg 210033 = base) (hBB : BB + n ≤ c.nreg ALLOC)
    (hbkd : ∀ q, q < n → c.nmem (BB + q) = bk q) (hbk : ∀ q, q < n → bk q ≤ A)
    (hroom : c.nreg ALLOC + (A + 1) + (A + 1) + n + 1 ≤ W) (hbase : base + n ≤ W) :
    runs P W bktS c (21 * (A + 1) + 21 * n + 30) c',
      c'.nreg 210036 = c.nreg ALLOC ∧ c'.nreg 210037 = c.nreg ALLOC + (A + 1) ∧
      c'.nreg 210048 = c.nreg ALLOC + (A + 1) + (A + 1) ∧
      c'.nreg ALLOC = c.nreg ALLOC + (A + 1) + (A + 1) + n ∧
      c'.nreg 210034 = 1 ∧ c'.nreg 210039 = A + 1 ∧
      seg c'.nmem (c.nreg ALLOC + (A + 1) + (A + 1)) n = bktList bk n A base ∧
      (∀ b, b ≤ A → c'.nmem (c.nreg ALLOC + (A + 1) + b) = bstart bk n b) ∧
      (∀ b, b ≤ A → c'.nmem (c.nreg ALLOC + b) = bstart bk n (b + 1)) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bbkt r = false) ∧
      sameRest c' c := by
  set A₀ := c.nreg ALLOC with hA₀
  -- the initialisation
  obtain ⟨c₁, k₁, e₁, hk₁, v34, v35, v36, v39, v37, v48, vA, v38, hm₁⟩ : runsEq P W bkInit c 8 c₁,
    c₁.nreg 210034 = 1 ∧ c₁.nreg 210035 = 0 ∧
      c₁.nreg 210036 = A₀ ∧ c₁.nreg 210039 = A + 1 ∧ c₁.nreg 210037 = A₀ + (A + 1) ∧
      c₁.nreg 210048 = A₀ + (A + 1) + (A + 1) ∧ c₁.nreg ALLOC = A₀ + (A + 1) + (A + 1) + n ∧
      c₁.nreg 210038 = 0 ∧ c₁.nmem = c.nmem := by
    exec_block <;> grind
  have f₁ := exec_frameM e₁ wrM_init
  have hR₁ : BkR c BB n A base A₀ c₁ :=
    { r22 := by grind, r31 := by grind,
      r32 := by grind, r33 := by grind,
      r34 := v34, r35 := v35, r36 := v36, r37 := v37, r39 := v39, r48 := v48, fr := f₁.1,
      alloc := vA, rr := f₁.2.1, rm := f₁.2.2.1, out := f₁.2.2.2 }
  obtain ⟨c₂, k₂, e₂, ⟨w₂, hR₂, h38₂, hm₂⟩, hk₂⟩ := auto loop1_exec (P := P) (m₀ := c.nmem)
    _ ⟨e₁.wb_right, hR₁, v38, fun a => by grind [mem1]⟩
  -- reset
  have e₃ := Exec.constN (P := P) w₂ 210038 0 (Nat.zero_le _)
  obtain ⟨c₄, k₄, e₄, ⟨w₄, hR₄, h38₄, hm₄⟩, hk₄⟩ := auto loop2_exec (P := P) _ hbkd hbk _
    ⟨e₃.wb_right, hR₂.body (exec_frameM e₃ wrM_reset1), by simp, fun a => by
      rw [hm₂]; unfold mem1 mem2; split_ifs <;> first | rfl⟩
  -- reset
  obtain ⟨c₅, k₅, e₅, hk₅, v38₅, v44₅, hm₅⟩ : runsEq P W (block [.constN 210038 0, .constN 210044 0]) c₄ 2 c₅,
    c₅.nreg 210038 = 0 ∧ c₅.nreg 210044 = 0 ∧ c₅.nmem = c₄.nmem := by
    exec_block
    all_goals grind
  obtain ⟨c₆, k₆, e₆, ⟨w₆, hR₆, h38₆, h44₆, hm₆⟩, hk₆⟩ := auto loop3_exec (P := P) (m₀ := c.nmem) hbk _
    ⟨e₅.wb_right, hR₄.body (exec_frameM e₅ wrM_reset2), v38₅, by rw [v44₅]; rfl, fun a => by
      rw [hm₅, hm₄]; grind [mem3, mem2]⟩
  -- reset
  have e₇ := Exec.constN (P := P) w₆ 210038 0 (Nat.zero_le _)
  obtain ⟨c₈, k₈, e₈, ⟨w₈, hR₈, h38₈, hm₈, hq₈⟩, hk₈⟩ := auto loop4_exec (P := P) _ hbkd hbk _ hbase
    ⟨e₇.wb_right, hR₆.body (exec_frameM e₇ wrM_reset1), by simp, fun a ha => by
      rw [hm₆]; unfold mem3 memCS
      split_ifs <;> first | rfl | omega, by omega⟩
  refine ⟨c₈, k₁ + (k₂ + (1 + (k₄ + (k₅ + (k₆ + (1 + k₈)))))),
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈, by omega,
    hR₈.r36, hR₈.r37, hR₈.r48, hR₈.alloc, hR₈.r34, hR₈.r39, ?_, fun b hb => ?_, fun b hb => ?_,
    fun a ha => ?_,
    hR₈.fr, ?_, hR₈.rm, hR₈.out⟩
  · exact auto seg_eq_bktList
  · grind [memCS]
  · rwd [hm₈]; unfold memCS
    rwd [ite_eq_left, show c.nreg ALLOC + b - A₀ = b by omega, bstart_succ]
  · grind [memCS]
  · funext r
    exact auto exec_frameM2 (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈)
      (BN := Bbkt) (BR := fun _ => false) _ r rfl
