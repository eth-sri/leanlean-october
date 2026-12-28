module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranInitL4

/-!
# WP-F, init part 10: the ring positions of the chord ends and the counts

For every chord record `i < K`: `nd0 i` and `nd1 i`, the positions of the sequence table whose
start keys are the keys of the two ends of the chord (`posStmt`, a binary search), and the
counts `cnt` of the positions (`ndLoop_exec`).
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## Natural-only statements -/

variable {P : Polygon} {W k i r MD NFH b0 bs BS Cb p h lp rp CB : ℕ} {c c' c₀ : Config}
  {M : Model} {N : NF} {d : Dm}

/-- A natural instruction (no real register, real memory or output effect). -/
def natOK : Instr → Bool
  | .inputSize _ | .constN _ _ | .copyN _ _ | .addN _ _ _ | .subN _ _ _ | .loadN _ _
  | .storeN _ _ => true
  | _ => false

/-- Every instruction of the statement is natural. -/
def natOnly : Stmt → Bool
  | .skip => true
  | .instr i => natOK i
  | .seq s t => natOnly s && natOnly t
  | .ifLtN _ _ t e => natOnly t && natOnly e
  | .ifLtR _ _ t e => natOnly t && natOnly e
  | .whileLtN _ _ b => natOnly b
  | .whileLtR _ _ b => natOnly b

/-- **A natural-only statement** changes no real register, no real memory and no output. -/
theorem exec_natOnly {s : Stmt}
    (h : Exec P W s c c' k) (hs : natOnly s = true) :
    sameRest c' c := by
  induction h with
  | skip _ => grind
  | @instr ins c c' _ he _ _ =>
    simp only [natOnly] at hs
    cases ins <;> simp only [natOK, Bool.false_eq_true] at hs <;>
      grind [Instr.effect] <;>
      grind <;>
      grind
  | seq _ _ ih₁ ih₂ =>
    grind [natOnly]
  | ifLtN_true _ _ ih =>
    grind [natOnly]
  | ifLtN_false _ _ ih =>
    grind [natOnly]
  | ifLtR_true _ _ ih =>
    grind [natOnly]
  | ifLtR_false _ _ ih =>
    grind [natOnly]
  | whileLtN_false _ _ => grind
  | whileLtN_true _ _ _ ih₁ ih₂ =>
    obtain ⟨a1⟩ := ih₁ hs
    grind
  | whileLtR_false _ _ => grind
  | whileLtR_true _ _ _ ih₁ ih₂ =>
    obtain ⟨a1⟩ := ih₁ hs
    grind

/-! ## Counting -/

theorem cntInit_succ (i : ℕ) (f g : ℕ → ℕ) (j : ℕ) :
    cntInit (i + 1) f g j = cntInit i f g j + (if f i = j then 1 else 0) +
      (if g i = j then 1 else 0) := by
  unfold cntInit
  rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
  grind

theorem cntInit_congr {f g f' g' : ℕ → ℕ} (hf : sameBelow i f' f)
    (hg : sameBelow i g' g) (j : ℕ) : cntInit i f' g' j = cntInit i f g j := by
  unfold cntInit
  congr 2
  all_goals grind

/-! ## The program -/

/-- The left end of chord `r70` (`r71 = CB + 5 i`): the query `⟨lp, h + 1⟩`. -/
def ndA : Stmt := block [.copyN 50000 90000, .copyN 50001 90001, .loadN 90090 90071,
  .addN 90091 90090 90019, .addN 90074 90071 90019, .loadN 50002 90074, .copyN 50003 90091]

/-- Store the position `lr 105 - 1` in the array at `r bs` and count it. -/
def ndStore (bs : ℕ) : Stmt := block [.subN 90092 50105 90019, .addN 90072 bs 90070,
  .storeN 90072 90092, .addN 90072 90038 90092, .loadN 90093 90072, .addN 90093 90093 90019,
  .storeN 90072 90093]

/-- The right end: the query `⟨rp, h + 1⟩`. -/
def ndC : Stmt := block [.copyN 50000 90000, .copyN 50001 90001, .addN 90074 90071 90021,
  .loadN 50002 90074, .copyN 50003 90091]

/-- Advance. -/
def ndE : Stmt := block [.addN 90071 90071 90076, .addN 90070 90070 90019]

/-- One chord. -/
def ndBody : Stmt :=
  ndA ;; (posStmt ;; ndStore 90033) ;; ndC ;; (posStmt ;; ndStore 90034) ;; ndE

/-- The chord loop of the positions. -/
def ndLoop : Stmt := block [.constN 90070 0, .copyN 90071 90013, .constN 90076 5] ;;
  .whileLtN 90070 90010 ndBody

/-- Search and store: the position of the key of `x` into `r bs + i`, counted. -/
def srchStore (bs : ℕ) : Stmt := posStmt ;; ndStore bs

theorem band_ne (h : 90000 ≤ r) (h' : r < 100000) :
    bandOf r ∉ ({bLocate, bSign} : Finset ℕ) := by
  grind

theorem srchStore_exec {x : WPos}
 (hw : WordsBounded W c)
    (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hGM : M.GoodModel)
    (hwf : ModelDescWF P b0 c.nmem MD) (hMD : ModelDescAt c.nmem MD P.sheared M)
    (hNW : NFWithin c.nmem NFH b0 N) (hNF : M.IsNF P.sheared N) (hne : (N.F M P.sheared).Nonempty)
    (h50 : c.nreg 50000 = MD) (h51 : c.nreg 50001 = NFH) (h52 : c.nreg 50002 = x.edge)
    (h53 : c.nreg 50003 = x.hgt) (hx : M.ProperPos P.sheared P.n x) (hx1 : x.hgt ≠ 0)
    (hcut : M.IsCut (N.F M P.sheared) (M.key P.sheared x)) (he : x.edge < M.W.n)
    (hbs : bs ≠ 90072 ∧ bs ≠ 90092 ∧ bs ≠ 90093 ∧ bs ≠ 50105 ∧ bs ≠ 90019 ∧ bs ≠ 90070 ∧
      bs ≠ 90038 ∧ 90000 ≤ bs ∧ bs < 100000)
    (hBS : c.nreg bs = BS) (h70 : c.nreg 90070 = i) (h38 : c.nreg 90038 = Cb)
    (h19 : c.nreg 90019 = 1) (hb0 : b0 ≤ c.nreg ALLOC)
    (hdis : ∀ v, v < N.arcs.length → BS + i ≠ Cb + v)
    (hroom : c.nreg ALLOC + NFLoc.locCost 5100 N.arcs.length ≤ W)
    (hBW : BS + i ≤ W) (hCW : Cb + N.arcs.length ≤ c.nreg ALLOC)
    (hcntW : ∀ v, v < N.arcs.length → c.nmem (Cb + v) + 1 ≤ W) :
    ∃ c' k v, Exec P W (srchStore bs) c c' k ∧ k ≤ NFLoc.locCost 5100 N.arcs.length + 7 ∧
      v < N.arcs.length ∧ pk M P.sheared N v = M.key P.sheared x ∧
      (∀ a, a < c.nreg ALLOC → c'.nmem a =
        upd (upd c.nmem (BS + i) v) (Cb + v) (c.nmem (Cb + v) + 1) a) ∧
      (agreesOn r c' c, bandOf r ∉ ({bLocate, bSign} : Finset ℕ) → r ≠ ALLOC → r ≠ 90072 → r ≠ 90092 →
        r ≠ 90093) ∧
      (∀ r, bandOf r ∉ ({bLocate, bSign} : Finset ℕ) → c'.rreg r = c.rreg r) ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k := by
  have hN := hNW.holds
  obtain ⟨hNB⟩ := NFLoc.nfWithin_bounds hNW hNF (by
      obtain ⟨j, hj, -⟩ := auto cut_pk; omega)
  obtain ⟨hDW⟩ := auto NFLoc.locChainWF_of hwf _ hWh
  have hxe : x = ⟨c.nreg 50002, c.nreg 50003⟩ := by rw [h52, h53]
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, t0, tlt, tpk⟩ := auto pos_exec hw
    ⟨hG, by grind, by omega, by grind, M, by grind⟩ hG _ _ hGM
    _ hNF hne _ _
    _ fun j hj => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hpp⟩ := hNF
      have_hQn
      grind
  rw [← hxe] at tpk
  obtain ⟨fr, frr, fm, frm⟩ := F₁
  have w₁ := e₁.wb_right
  obtain ⟨c₂, k₂, e₂, hk₂, q⟩ : runsEq P W (ndStore bs) c₁ 7 c₂,
    (c₂.nmem = upd (upd c₁.nmem (BS + i) (c₁.nreg 50105 - 1)) (Cb + (c₁.nreg 50105 - 1))
        (c₁.nmem (Cb + (c₁.nreg 50105 - 1)) + 1) ∧
        keeps c₂ c₁ [90072, 90092, 90093]) := by
    exec_block
    all_goals grind
  obtain ⟨q1, q2⟩ := q
  have NO := exec_natOnly e₂ (by simp [ndStore, natOnly, natOK, block])
  have a2' : c₂.nreg ALLOC = c₁.nreg ALLOC :=
    by grind
  refine ⟨c₂, _, c₁.nreg 50105 - 1, e₁ ;; e₂, by omega, tlt, tpk, fun a ha => ?_,
    by grind, by grind, by grind, ?_, by omega, ?_⟩
  · rw [q1, auto fm (Cb + (c₁.nreg 50105 - 1))]
    grind
  all_goals grind

/-! ## The query setups -/

theorem ndA_exec (c : Config) (hw : WordsBounded W c)
    (h00 : c.nreg 90000 = MD) (h01 : c.nreg 90001 = NFH) (h71 : c.nreg 90071 = p)
    (h19 : c.nreg 90019 = 1) (hh : c.nmem p = h) (hlp : c.nmem (p + 1) = lp)
    (hb : p + 1 ≤ W) (hhW : h + 1 ≤ W) :
    runsEq P W ndA c 7 c', c'.nreg 50000 = MD ∧ c'.nreg 50001 = NFH ∧
      c'.nreg 50002 = lp ∧ c'.nreg 50003 = h + 1 ∧ c'.nreg 90091 = h + 1 ∧ c'.nmem = c.nmem ∧
      keeps c' c [50000, 50001, 50002, 50003, 90090, 90091, 90074] := by
  exec_block
  all_goals grind

theorem ndC_exec (c : Config) (hw : WordsBounded W c)
    (h00 : c.nreg 90000 = MD) (h01 : c.nreg 90001 = NFH) (h71 : c.nreg 90071 = p)
    (h21 : c.nreg 90021 = 2) (hrp : c.nmem (p + 2) = rp) (hb : p + 2 ≤ W) :
    runsEq P W ndC c 5 c', c'.nreg 50000 = MD ∧ c'.nreg 50001 = NFH ∧
      c'.nreg 50002 = rp ∧ c'.nreg 50003 = c.nreg 90091 ∧ c'.nmem = c.nmem ∧
      keeps c' c [50000, 50001, 50002, 50003, 90074] := by
  exec_block
  all_goals grind

theorem ndE_exec (c : Config) (hw : WordsBounded W c)
    (h71 : c.nreg 90071 = p) (h70 : c.nreg 90070 = i) (h76 : c.nreg 90076 = 5)
    (h19 : c.nreg 90019 = 1) (hb : p + 5 ≤ W) (hi : i + 1 ≤ W) :
    runsEq P W ndE c 2 c', c'.nreg 90071 = p + 5 ∧ c'.nreg 90070 = i + 1 ∧
      c'.nmem = c.nmem ∧ keeps c' c [90070, 90071] := by
  exec_block
  all_goals grind

/-! ## The loop -/

/-- The facts of the environment of the position search loop. -/
structure NdEnv (P : Polygon) (W MD NFH CB : ℕ) (d : Dm) (M : Model) (N : NF) (c₀ : Config) :
    Prop where
  hG : P.GoodEnv
  hWh : hostWords P.n ≤ W
  hGM : M.GoodModel
  hNF : M.IsNF P.sheared N
  hne : (N.F M P.sheared).Nonempty
  hK : d.K = N.nChords
  hA : d.A = N.arcs.length
  bases : Bases c₀ d
  r00 : c₀.nreg 90000 = MD
  r01 : c₀.nreg 90001 = NFH
  r10 : c₀.nreg 90010 = N.nChords
  r13 : c₀.nreg 90013 = CB
  r19 : c₀.nreg 90019 = 1
  r21 : c₀.nreg 90021 = 2
  alloc : c₀.nreg ALLOC = d.b0 + d.oEnd
  wf : ModelDescWF P d.b0 c₀.nmem MD
  desc : ModelDescAt c₀.nmem MD P.sheared M
  nfw : NFWithin c₀.nmem NFH d.b0 N
  chords : ∀ i, i < N.nChords → c₀.nmem (CB + 5 * i) = (N.chord i).h ∧
    c₀.nmem (CB + 5 * i + 1) = (N.chord i).lp ∧ c₀.nmem (CB + 5 * i + 2) = (N.chord i).rp
  cbB : CB + 5 * N.nChords ≤ d.b0
  room : c₀.nreg ALLOC + N.nChords * (2 * NFLoc.locCost 5100 N.arcs.length + 30) ≤ W
  cnt0 : ∀ j, j < N.arcs.length → c₀.nmem (d.b0 + d.oCnt + j) = 0

/-- The invariant of the position search loop. -/
structure NdI (P : Polygon) (W : ℕ) (d : Dm) (M : Model) (N : NF) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  i_le : c.nreg 90070 ≤ N.nChords
  ptr : c.nreg 90071 = c₀.nreg 90013 + 5 * c.nreg 90070
  c76 : c.nreg 90076 = 5
  r9 : ∀ r, 90000 ≤ r → r < 100000 → Binit r = false → c.nreg r = c₀.nreg r
  fr : ∀ r, bandOf r ∉ ({bLocate, bSign, bGran} : Finset ℕ) → r ≠ ALLOC → c.nreg r = c₀.nreg r
  frr : ∀ r, bandOf r ∉ ({bLocate, bSign} : Finset ℕ) → c.rreg r = c₀.rreg r
  frm : ∀ a, a < c₀.nreg ALLOC → c.rmem a = c₀.rmem a
  fro : c.output = c₀.output
  al1 : c₀.nreg ALLOC ≤ c.nreg ALLOC
  al2 : c.nreg ALLOC ≤ c₀.nreg ALLOC +
    c.nreg 90070 * (2 * NFLoc.locCost 5100 N.arcs.length + 30)
  nd0 : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + d.oNd0 + u) < N.arcs.length ∧
    pk M P.sheared N (c.nmem (d.b0 + d.oNd0 + u)) = M.key P.sheared (N.chord u).lpos
  nd1 : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + d.oNd1 + u) < N.arcs.length ∧
    pk M P.sheared N (c.nmem (d.b0 + d.oNd1 + u)) = M.key P.sheared (N.chord u).rpos
  cnt : ∀ j, j < N.arcs.length → c.nmem (d.b0 + d.oCnt + j) =
    cntInit (c.nreg 90070) (fun u => c.nmem (d.b0 + d.oNd0 + u))
      (fun u => c.nmem (d.b0 + d.oNd1 + u)) j
  mem : ∀ a, a < c₀.nreg ALLOC → (a < d.b0 + d.oNd0 ∨ d.b0 + d.oDeg ≤ a) →
    (a < d.b0 + d.oCnt ∨ d.b0 + d.oNxt ≤ a) → c.nmem a = c₀.nmem a

theorem cntInit_le (i : ℕ) (f g : ℕ → ℕ) (j : ℕ) : cntInit i f g j ≤ 2 * i := by
  grind [cntInit]

set_option maxHeartbeats 4000000 in
theorem ndBody_exec
    (hE : NdEnv P W MD NFH CB d M N c₀) (hI : NdI P W d M N c₀ c)
    (ht : c.nreg 90070 < N.nChords) :
    ∃ c' k, Exec P W ndBody c c' k ∧ NdI P W d M N c₀ c' ∧
      k ≤ 2 * NFLoc.locCost 5100 N.arcs.length + 30 ∧ c'.nreg 90070 = c.nreg 90070 + 1 ∧
      c'.nreg ALLOC ≤ c.nreg ALLOC + k := by
  obtain ⟨hw, hle, hp, h76, r9, fr, frr, frm, fro, al1, al2, hnd0, hnd1, hcnt, hm⟩ := hI
  obtain_y1
  have yN0 : d.oNd0 = 3 * d.K := rfl
  have yN1 : d.oNd1 = 4 * d.K := rfl
  have hK := hE.hK
  have hA := hE.hA
  have hal := hE.alloc
  have hcb := hE.cbB
  have hroom := hE.room
  set L := NFLoc.locCost 5100 N.arcs.length with hL
  set K := N.nChords with hKdef
  set A := N.arcs.length with hAdef
  generalize hii : c.nreg 90070 = i at ht hle hp al2 hnd0 hnd1 hcnt
  have hi1 : (i + 1) * (2 * L + 30) ≤ K * (2 * L + 30) := auto Nat.mul_le_mul_right
  have hmi : i * (2 * L + 30) + (2 * L + 30) = (i + 1) * (2 * L + 30) := by ring
  have hK1 : 30 ≤ K * (2 * L + 30) := by
    omega
  have_hQn
  -- memory below `b0`
  have hb0 : sameBelow d.b0 c.nmem c₀.nmem := by grind
  obtain ⟨ch0, ch1, ch2⟩ := hE.chords i ht
  rw [hE.r13] at hp
  have v2 : c.nmem (CB + 5 * i + 2) = (N.chord i).rp := by grind
  have hBc : Bases c d := auto hE.bases.frame
  have c00 : c.nreg 90000 = MD := by grind [NdEnv.r00]
  have c01 : c.nreg 90001 = NFH := by grind [NdEnv.r01]
  have c19 : c.nreg 90019 = 1 := by grind [NdEnv.r19]
  have hhlt : (N.chord i).h < P.n := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hh, -⟩ := hE.hNF
    grind
  have hWP : P.n + 3 ≤ W := by have := hE.hWh; grind
  -- 1. the left query
  obtain ⟨c₁, k₁, e₁, hk₁, a00, a01, a02, a03, a91, am, ar⟩ := auto ndA_exec (P := P) c hw c00 c01 hp
    c19 (show c.nmem (CB + 5 * i) = (N.chord i).h by grind) (show c.nmem (CB + 5 * i + 1) = (N.chord i).lp by grind)
  have g₁ : agreesOn r c₁ c, 90000 ≤ r → r < 100000 → Binit r = false :=
    fun r h1 h2 h3 => auto ar r
  have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC := auto ar
  have hag₁ : sameBelow d.b0 c₁.nmem c₀.nmem := by grind
  obtain ⟨hdesc₁, hwf₁⟩ := desc_agree' hE.wf hE.desc hag₁
  have hi' : i < N.nChords := ht
  have hlp := lpos_proper hE.hNF hi'
  rw [hQn] at hlp
  obtain ⟨c₂, k₂, x0, e₂, hk₂, x0lt, x0pk, M2, R2, RR2, RM2, O2⟩ :=
    auto srchStore_exec e₁.wb_right (bs := 90033) (i := i) hE.hG hE.hWh
    hE.hGM hwf₁ hdesc₁ (hE.nfw.transport hag₁) hE.hNF hE.hne a00 a01 a02 a03 hlp (by simp [CRec.lpos])
    (lkey_cut hE.hNF hi') (attach_l hE.hNF hi').1
    _
    (by rwd [g₁, hBc.bNd0])
    _
    (by rwd [g₁, hBc.bCnt])
    _ _
    _ _ _ _
    (by grind [cntInit_le])
  have g₂ : agreesOn r c₂ c, 90000 ≤ r → r < 100000 → Binit r = false :=
    fun r h1 h2 h3 => by
      rw [auto R2 r (band_ne h1 h2), auto g₁ r]
  have c2_71 : c₂.nreg 90071 = CB + 5 * i := by
    grind
  have c2_70 : c₂.nreg 90070 = i := by
    grind
  have m2b : sameBelow d.b0 c₂.nmem c₀.nmem := fun a ha => by
    rwd [M2, Machine.upd_other, Machine.upd_other,
      hag₁ a ha]
  -- 2. the right query
  obtain ⟨c₃, k₃, e₃, hk₃, b00, b01, b02, b03, bm, br⟩ := auto ndC_exec (P := P) c₂ e₂.wb_right
    (by rwd [g₂, c00])
    (by rwd [g₂, c01]) c2_71
    (by rwd [g₂, show c.nreg 90021 = 2 by grind [NdEnv.r21]])
    (by rwd [m2b, ch2])
  rw [show c₂.nreg 90091 = (N.chord i).h + 1 by
      rw [auto R2 _ (band_ne (by norm_num) (by norm_num)), a91]] at b03
  have hA₃ : c₃.nreg ALLOC = c₂.nreg ALLOC := auto br
  have hag₃ : sameBelow d.b0 c₃.nmem c₀.nmem := fun a ha => by grind
  obtain ⟨hdesc₃, hwf₃⟩ := desc_agree' hE.wf hE.desc hag₃
  have hrp := rpos_proper hE.hNF hi'
  rw [hQn] at hrp
  have g₃ : agreesOn r c₃ c, 90000 ≤ r → r < 100000 → Binit r = false :=
    fun r h1 h2 h3 => by
      rw [auto br r,
        auto g₂ r]
  obtain ⟨c₄, k₄, x1, e₄, hk₄, x1lt, x1pk, M4, R4, RR4, RM4, O4⟩ :=
    auto srchStore_exec e₃.wb_right (bs := 90034) (i := i) hE.hG hE.hWh
    hE.hGM hwf₃ hdesc₃ (hE.nfw.transport hag₃) hE.hNF hE.hne b00 b01 b02 b03 hrp (by simp [CRec.rpos])
    (rkey_cut hE.hNF hi') (attach_r hE.hNF hi').1
    _
    (by rwd [g₃, hBc.bNd1])
    _
    (by rwd [g₃, hBc.bCnt])
    (by rwd [g₃, c19]) _
    _ _ _ _
    fun v hv => by
      rwd [bm, M2, am]
      have hc := hcnt v hv
      have hc' := hcnt x0 x0lt
      have := cntInit_le i (fun u => c.nmem (d.b0 + d.oNd0 + u))
        (fun u => c.nmem (d.b0 + d.oNd1 + u)) v
      have := cntInit_le i (fun u => c.nmem (d.b0 + d.oNd0 + u))
        (fun u => c.nmem (d.b0 + d.oNd1 + u)) x0
      simp only [upd]
      split_ifs <;> omega
  have g₄ : agreesOn r c₄ c, 90000 ≤ r → r < 100000 → Binit r = false :=
    fun r h1 h2 h3 => by
      rw [auto R4 r (band_ne h1 h2) _ (by simp [Binit] at h3; omega)
        (by simp [Binit] at h3; omega) (by simp [Binit] at h3; omega), auto g₃ r]
  have c4_70 : c₄.nreg 90070 = i := by
    grind [band_ne]
  have c4_76 : c₄.nreg 90076 = 5 := by
    grind
  -- 3. advance
  obtain ⟨c₅, k₅, e₅, hk₅, d71, d70, dm, dr⟩ := auto ndE_exec (P := P) c₄ e₄.wb_right (show c₄.nreg 90071 = CB + 5 * i by
      grind [band_ne]) c4_70 c4_76
    (by rwd [g₄, c19])
  -- the memory
  set m1 := upd (upd c.nmem (d.b0 + d.oNd0 + i) x0) (d.b0 + d.oCnt + x0)
    (c.nmem (d.b0 + d.oCnt + x0) + 1) with hm1
  have H2 : sameBelow (c₁.nreg ALLOC) c₂.nmem m1 := fun a ha => by grind
  have M5 : ∀ a, a < c₀.nreg ALLOC → c₅.nmem a =
      upd (upd m1 (d.b0 + d.oNd1 + i) x1) (d.b0 + d.oCnt + x1) (m1 (d.b0 + d.oCnt + x1) + 1) a := by
    intro a ha
    rwd [dm, M4, bm]
    simp only [upd]
    split_ifs
    · grind
    all_goals grind
  have NA := exec_natOnly e₁ (by simp [ndA, natOnly, natOK, block])
  have NC := exec_natOnly e₃ (by simp [ndC, natOnly, natOK, block])
  have NE := exec_natOnly e₅ (by simp [ndE, natOnly, natOK, block])
  have hA₅ : c₅.nreg ALLOC = c₄.nreg ALLOC := auto dr
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅,
    ⟨e₅.wb_right, by omega, by rw [d71, d70, hE.r13]; ring, ?_, fun r h1 h2 h3 => ?_,
      fun r h1 h2 => ?_, fun r h1 => ?_, fun a ha => ?_, ?_, ?_, ?_,
      fun u hu => ?_, fun u hu => ?_, fun j hj => ?_, fun a ha b1 b2 => ?_⟩, ?_,
    by grind⟩
  · rwd [dr, c4_76]
  · rw [auto dr r, auto g₄ r, auto r9 r]
  · have hb9 : ¬ (90000 ≤ r ∧ r < 100000) := by
      intro h; apply h1; simp only [bandOf, bGran, Finset.mem_insert, Finset.mem_singleton]
      omega
    have h15 : bandOf r ∉ ({bLocate, bSign} : Finset ℕ) := by
      intro h; apply h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      omega
    rw [auto dr r, auto R4 r,
      auto br r,
      auto R2 r,
      auto ar r,
      fr r h1 h2]
  · rw [NE.1, RR4 r h1, NC.1, RR2 r h1, NA.1, frr r h1]
  · rwd [NE.2.1, RM4, NC.2.1, RM2, NA.2.1, frm a ha]
  · grind
  · omega
  · rw [d70, ← hL]; omega
  · rw [d70] at hu
    rwd [M5, Machine.upd_other, Machine.upd_other,
      hm1]
    by_cases hui : u = i
    · subst hui
      rwd [Machine.upd_other]; grind
    · rwd [Machine.upd_other, Machine.upd_other]
      exact auto hnd0 u
  · rw [d70] at hu
    rwd [M5, Machine.upd_other]
    by_cases hui : u = i
    · subst hui
      grind
    · rwd [Machine.upd_other, hm1, Machine.upd_other,
        Machine.upd_other]
      exact auto hnd1 u
  · -- the counts
    have fi : c₅.nmem (d.b0 + d.oNd0 + i) = x0 := by
      rwd [M5, Machine.upd_other, Machine.upd_other,
        hm1, Machine.upd_other]; simp
    have gi : c₅.nmem (d.b0 + d.oNd1 + i) = x1 := by
      rwd [M5, Machine.upd_other]; simp
    rwd [d70, cntInit_succ, cntInit_congr (by
        intro u hu
        rwd [M5, Machine.upd_other, Machine.upd_other,
          hm1, Machine.upd_other, Machine.upd_other]) (by
        intro u hu
        rwd [M5, Machine.upd_other, Machine.upd_other,
          hm1, Machine.upd_other, Machine.upd_other]), fi, gi, ← hcnt j hj, M5, hm1]
    by_cases e1 : x1 = j
    · subst e1
      by_cases e0 : x0 = x1
      · subst e0
        simp only [Machine.upd_same, ite_true]
      · simp (disch := omega) only [Machine.upd_same, Machine.upd_other, ite_true, e0, ite_false]
    · by_cases e0 : x0 = j
      · subst e0
        simp (disch := omega) only [Machine.upd_same, Machine.upd_other, ite_true, e1, ite_false]
      · simp (disch := omega) only [Machine.upd_other, e1, e0, ite_false,
          Nat.add_zero]
  · rwd [M5 _ ha, Machine.upd_other, Machine.upd_other, hm1,
      Machine.upd_other, Machine.upd_other]
    grind
  omega

theorem ndLoop_exec
    (hw : WordsBounded W c₀) (hE : NdEnv P W MD NFH CB d M N c₀) (hW5 : 5 ≤ W) :
    ∃ c' k, Exec P W ndLoop c₀ c' k ∧
      k ≤ N.nChords * (2 * NFLoc.locCost 5100 N.arcs.length + 32) + 5 ∧
      NdI P W d M N c₀ c' ∧ c'.nreg 90070 = N.nChords ∧ c'.nreg ALLOC ≤ c₀.nreg ALLOC + k := by
  obtain ⟨c₁, k₁, e₁, hk₁, q, q0⟩ : runsEq P W (block [.constN 90070 0, .copyN 90071 90013,
      .constN 90076 5]) c₀ 3 c₁,
    NdI P W d M N c₀ c₁ ∧ c₁.nreg 90070 = 0 := by
    exec_block
    · omega
    · omega
    · refine ⟨rfl, ⟨by assumption, ?_, ?_, ?_, by grind, by grind,
        by grind, by grind, rfl, ?_, ?_, by grind, by grind,
        fun j hj => ?_, by grind⟩, ?_⟩
      · grind
      · grind
      · config_simp
      · grind
      · grind
      all_goals grind [NdEnv.cnt0, cntInit]
  obtain ⟨c', k, e, I', hx, hk⟩ := SortR.whileLtN_potential_lb
    (a := 90070) (NdI P W d M N c₀)
    (fun c => (N.nChords - c.nreg 90070) * (2 * NFLoc.locCost 5100 N.arcs.length + 32))
    (fun c => c.nreg ALLOC) (fun _ h => h.wb)
    (fun c I ht => by
      have t : c.nreg 90070 < N.nChords := by
        rw [auto I.r9 90010, hE.r10] at ht; omega
      obtain ⟨c', k, e, I', hk, hi, ha⟩ := auto ndBody_exec
      refine ⟨c', k, e, I', ?_, ha⟩
      rw [hi, show N.nChords - c.nreg 90070 = (N.nChords - (c.nreg 90070 + 1)) + 1 by omega, Nat.add_mul, one_mul]
      omega) q
  refine ⟨c', _, e₁ ;; e, ?_, I', by
      rw [auto I'.r9 90010, hE.r10] at hx
      have := I'.i_le; omega, ?_⟩
  · grind
  · have h2 := q.al2
    grind
