module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvPGTop
public import Chazelle.Core.SweepPrimKer

/-!
# Down-phase pieces (D4), part 3: the host count and the top of a short piece by a scan

* `cntS`: the host handle (`218000`) into `NFLoc`'s register `50060`, the number `N` of host
  points into `218012` (`NFLoc.cntStmt`), constants `218020 = 0`, `218021 = 1`,
  `218022 = 65` (`cntS_exec`; it leaves `NFLoc.HostEnv` for the lookups).
* `scanS`: for a piece of `m ≤ 64` edges from the host point `s` (`218001`), a left-to-right
  scan of the host points `s, …, s + m` (one lookup and one height test each) keeping the first
  highest one: `218013 := T`, the least offset of a highest point (`scanS_exec`).

Registers: `218012 … 218046` of band `21`, `NFLoc`'s `50046 … 50076` (band `5`), the sign
kernel (band `1`).
-/

namespace Chazelle.Core.DrvP

open Machine Machine.Stmt Programs SignK WalkKey NFLoc

@[expose] public section

/-! ## Host points -/

variable {H : Host} {n i HB p s m : ℕ} {m₀ : ℕ → ℕ}

/-- The symbolic point of index `i` of the host. -/
def pt (H : Host) (n i : ℕ) : SymPt := (H.pts n).getD i (.vtx 0)

/-- The height of the host point `i`. -/
noncomputable def Yh (P : Polygon) (H : Host) (i : ℕ) : ℝ := ((pt H P.n i).eval P.sheared).2

theorem pt_lt (hwf : HostWF n H) (hn : 0 < n) (hi : i < (H.pts n).length) :
    (pt H n i).Lt n := by
  unfold pt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hostWF_pts hwf hn _ (List.getElem_mem hi)

/-! ## The programs -/

/-- **The host count** and the constants. -/
def cntS : Stmt := block [.copyN 50060 218000] ;; cntStmt ;;
  block [.copyN 218012 50063, .constN 218020 0, .constN 218021 1, .constN 218022 65]

/-- The first point of the piece into the best slot `218040`. -/
def scInit : Stmt := block [.copyN 50071 218001] ;; lookStmt ;;
  block [.copyN 218040 50046, .copyN 218041 50047, .copyN 218042 50048, .constN 218030 0,
    .constN 218031 1, .addN 218032 218002 218021]

/-- The best slot takes the current point. -/
def scTake : Stmt := block [.copyN 218030 218031, .copyN 218040 218043, .copyN 218041 218044,
  .copyN 218042 218045]

/-- One point of the scan. -/
def scBody : Stmt := block [.addN 50071 218001 218031] ;; lookStmt ;;
  block [.copyN 218043 50046, .copyN 218044 50047, .copyN 218045 50048] ;;
  SweepPrim.kbit 218040 218043 218040 1 218046 ;;
  .ifLtN 218020 218046 scTake .skip ;; block [.addN 218031 218031 218021]

/-- **The scan.** -/
def scanS : Stmt :=
  scInit ;; .whileLtN 218031 218032 scBody ;; block [.copyN 218013 218030]

/-- The registers written by the count and the scan. -/
def Bsc (r : ℕ) : Bool := decide (50046 ≤ r ∧ r < 50080) || Bk r || decide (218012 ≤ r ∧ r < 218100)

/-- The registers written by the scan (finer than `Bsc`). -/
def Bscan (r : ℕ) : Bool :=
  Bhost r || Bk r || decide (r = 218013) || decide (218030 ≤ r ∧ r < 218047)

attribute [grind =] Bsc Bscan

theorem wr_cntS : wr Bsc cntS = true := by
  decide

theorem wr_scBody : wr Bsc scBody = true := by
  decide

theorem wr_scanS' : wr Bscan scanS = true := by
  decide

/-! ## The count -/

section exec

variable {P : Polygon} {W : ℕ}

/-- **The host count.** -/
theorem cntS_exec (c : Config) (hw : WordsBounded W c)
    (hH : HostAt c.nmem (c.nreg 218000) H) (haW : c.nreg 218000 + 3 * H.length + 4 ≤ W)
    (hN : (H.pts P.n).length ≤ W) (hW : 65 ≤ W) :
    runs P W cntS c (12 * H.length + 17) c', FrameB Bsc c c' ∧
      c'.nreg 218012 = (H.pts P.n).length ∧ c'.nreg 218020 = 0 ∧ c'.nreg 218021 = 1 ∧
      c'.nreg 218022 = 65 ∧ HostEnv W (c.nreg 218000) H.length c.nmem c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, h60, m₁⟩ : runsEq P W (block [.copyN 50060 218000]) c 1 c₁,
    c₁.nreg 50060 = c.nreg 218000 ∧ c₁.nmem = c.nmem := by
    exec_block
    grind
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, n₂, E₂⟩ := auto cnt_exec (P := P) c₁ e₁.wb_right
    _ h60 haW hN
  have w₂ := e₂.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, v12, v20, v21, v22, E₃⟩ : runsEq P W (block [.copyN 218012 50063, .constN 218020 0, .constN 218021 1, .constN 218022 65]) c₂ 4 c₃,
    c₃.nreg 218012 = (H.pts P.n).length ∧ c₃.nreg 218020 = 0 ∧
      c₃.nreg 218021 = 1 ∧ c₃.nreg 218022 = 65 ∧
      HostEnv W (c.nreg 218000) H.length c.nmem c₃ := by
    exec_block
    all_goals first | omega | skip
    refine ⟨rfl, by grind, by config_simp, by config_simp, by config_simp,
      ⟨‹_›, by grind, by exact E₂.h61, by exact E₂.h67,
        by exact E₂.h68, by exact E₂.h69, ?_⟩⟩
    grind
  exact ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, exec_frameB (e₁ ;; e₂ ;; e₃) wr_cntS, v12, v20, v21, v22, E₃⟩

/-! ## The scan -/

/-- **The invariant of the scan** after the points `s, …, s + k - 1` (`k` in `218031`): the
best offset `218030 < k`, its point in the slot `218040`, at least as high as the points seen
and strictly higher than those before it. -/
structure ScI (P : Polygon) (W : ℕ) (H : Host) (m₀ : ℕ → ℕ) (HB s m : ℕ) (c : Config) : Prop where
  env : HostEnv W HB H.length m₀ c
  r01 : c.nreg 218001 = s
  r20 : c.nreg 218020 = 0
  r21 : c.nreg 218021 = 1
  r32 : c.nreg 218032 = m + 1
  k1 : 1 ≤ c.nreg 218031
  km : c.nreg 218031 ≤ m + 1
  bk : c.nreg 218030 < c.nreg 218031
  slot : c.SymPtIn 218040 (pt H P.n (s + c.nreg 218030))
  le : ∀ j, j < c.nreg 218031 → Yh P H (s + j) ≤ Yh P H (s + c.nreg 218030)
  lt : ∀ j, j < c.nreg 218030 → Yh P H (s + j) < Yh P H (s + c.nreg 218030)

/-- The facts of the scan's environment. -/
structure ScE (P : Polygon) (W : ℕ) (H : Host) (m₀ : ℕ → ℕ) (HB : ℕ) : Prop where
  good : P.GoodEnv
  hW : hostWords P.n ≤ W
  hH : HostAt m₀ HB H
  hwf : HostWF P.n H
  hl : H.length ≤ 64
  haW : HB + 3 * H.length + 4 ≤ W

section
variable (h : ScE P W H m₀ HB)
include h

theorem ScE.nW : P.n + 3 ≤ W := by
  have := h.hW; grind

theorem ScE.npos : 0 < P.n := by
  have := Chazelle.Jordan.simple_three_le h.good.1; omega

theorem ScE.hN :
    (H.pts P.n).length ≤ W := by
  have h1 := Host.pts_length_le h.hwf
  have := h.hW; unfold hostWords at this
  have : H.length * P.n ≤ 64 * P.n := Nat.mul_le_mul_right _ h.hl
  omega

end

section
variable (E : ScE P W H m₀ HB)
include E

/-- **One lookup** of the host point `p` into the slot `50046`. -/
theorem look_pt (c : Config)
    (hE : HostEnv W HB H.length m₀ c) (h71 : c.nreg 50071 = p) (hp : p < (H.pts P.n).length) :
    runs P W lookStmt c 1733 c', FrameB Bhost c c' ∧
      HostEnv W HB H.length m₀ c' ∧ c'.SymPtIn 50046 (pt H P.n p) := by
  obtain ⟨c', k, e, hk, F, E', -, sp⟩ := look_exec c hE h71 E.hH E.hwf
    (by have := E.nW; omega) E.haW E.hN hp
  grind [ScE.hl, pt]

set_option maxHeartbeats 2000000 in
/-- **One point of the scan.** -/
theorem scBody_exec
    (hsm : s + m + 1 ≤ (H.pts P.n).length) (c : Config) (hI : ScI P W H m₀ HB s m c)
    (hlt : c.nreg 218031 < c.nreg 218032) :
    ∃ c' k, Exec P W scBody c c' k ∧ ScI P W H m₀ HB s m c' ∧ k ≤ 1990 ∧
      m + 1 - c'.nreg 218031 < m + 1 - c.nreg 218031 ∧ FrameB Bsc c c' := by
  have hw := hI.env.wb
  have hk := hI.km
  rw [hI.r32] at hlt
  obtain ⟨k, hkdef⟩ : ∃ k, c.nreg 218031 = k := by grind
  obtain ⟨b, hbdef⟩ : ∃ b, c.nreg 218030 = b := by grind
  rw [hkdef] at hk hlt
  -- the address
  obtain ⟨c₁, k₁, e₁, hk₁, v71, r₁, m₁⟩ : runsEq P W (block [.addN 50071 218001 218031]) c 1 c₁,
    c₁.nreg 50071 = s + k ∧ keeps c₁ c [50071] ∧
      c₁.nmem = c.nmem := by
    exec_block
    · rw [hI.r01, hkdef]; have := E.hN; omega
    grind [ScI.r01]
  have E₁ : HostEnv W HB H.length m₀ c₁ := ⟨e₁.wb_right, by rwd [r₁]; exact hI.env.h60,
    by rwd [r₁]; exact hI.env.h61, by rwd [r₁]; exact hI.env.h67,
    by rwd [r₁]; exact hI.env.h68, by rwd [r₁]; exact hI.env.h69,
    by rw [m₁]; exact hI.env.mem⟩
  -- the lookup
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, E₂, s₂⟩ := auto look_pt E c₁
  have w₂ := e₂.wb_right
  have k₂' : agreesOn r c₂ c, 218000 ≤ r := by grind
  -- the copy into the current slot
  obtain ⟨c₃, k₃, e₃, hk₃, s₃, r₃, m₃⟩ : runsEq P W (block [.copyN 218043 50046, .copyN 218044 50047, .copyN 218045 50048]) c₂ 3 c₃,
    c₃.SymPtIn 218043 (pt H P.n (s + k)) ∧
      keeps c₃ c₂ [218043, 218044, 218045] ∧ c₃.nmem = c₂.nmem := by
    exec_block
    refine ⟨rfl, symPtIn_copy s₂ (by config_simp) (by config_simp) (by config_simp),
      fun r h1 h2 h3 => ?_, rfl⟩
    simp only [Config.nreg_mk, upd, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  have w₃ := e₃.wb_right
  have k₃' : agreesOn r c₃ c, 218000 ≤ r → r ≠ 218043 → r ≠ 218044 → r ≠ 218045 :=
    by grind
  have sl := hI.slot
  rw [hbdef] at sl
  have sb₃ : c₃.SymPtIn 218040 (pt H P.n (s + b)) := auto symPtIn_copy
  -- the height test
  have hlb : (pt H P.n (s + b)).Lt P.n := pt_lt E.hwf E.npos (by have := hI.bk; omega)
  have hlk : (pt H P.n (s + k)).Lt P.n := auto pt_lt E.hwf E.npos
  obtain ⟨c₄, k₄, e₄, hk₄, F₄, b₄, t₄⟩ := auto SweepPrim.kbit_exec E.good E.nW c₃ w₃ (op := 1) (dst := 218046) _
    _ _ _ _ hlb hlk hlb sb₃ s₃ sb₃
  simp only [SignTest] at t₄
  have w₄ := e₄.wb_right
  have k₄' : agreesOn r c₄ c₃, 218000 ≤ r → r ≠ 218046 := by grind
  have m₄ : c₄.nmem = m₀ := by rw [F₄.2.2.1, m₃]; exact E₂.mem
  have E₄ : HostEnv W HB H.length m₀ c₄ := by
    have g : agreesOn r c₄ c₂, 50060 ≤ r → r < 50070 := by grind
    exact ⟨w₄, by rwd [g]; exact E₂.h60,
      by rwd [g]; exact E₂.h61,
      by rwd [g]; exact E₂.h67,
      by rwd [g]; exact E₂.h68,
      by rwd [g]; exact E₂.h69, m₄⟩
  have c420 : c₄.nreg 218020 = 0 := by
    grind [ScI.r20]
  have c421 : c₄.nreg 218021 = 1 := by
    grind [ScI.r21]
  have c431 : c₄.nreg 218031 = k := by
    grind
  have c430 : c₄.nreg 218030 = b := by
    grind
  have sk₄ : c₄.SymPtIn 218043 (pt H P.n (s + k)) := auto symPtIn_copy
  have sb₄ : c₄.SymPtIn 218040 (pt H P.n (s + b)) := auto symPtIn_copy
  -- the decision
  obtain ⟨c₅, k₅, e₅, hk₅, b₅, s₅, r₅⟩ : runs P W (.ifLtN 218020 218046 scTake .skip) c₄ 6 c₅,
    c₅.nreg 218030 = (if Yh P H (s + b) < Yh P H (s + k) then k else b) ∧
      c₅.SymPtIn 218040 (pt H P.n (s + (if Yh P H (s + b) < Yh P H (s + k) then k else b))) ∧
      keeps c₅ c₄ [218030, 218040, 218041, 218042] ∧
      c₅.nmem = c₄.nmem := by
    by_cases hc : c₄.nreg 218020 < c₄.nreg 218046
    · have hy : Yh P H (s + b) < Yh P H (s + k) := auto t₄.1
      rw [ite_eq_left hy]
      refine spec_ifLtN_true hc ?_
      exec_block
      refine ⟨by omega, by grind, symPtIn_copy sk₄ (by config_simp)
        (by config_simp) (by config_simp), fun r h1 h2 h3 h4 => ?_, rfl⟩
      simp only [Config.nreg_mk, upd, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    · rw [ite_eq_right fun h => hc (by
          rw [c420]; have := t₄.2 h; omega)]
      exact spec_ifLtN_false hc (auto spec_skip)
  have w₅ := e₅.wb_right
  have k₅' : agreesOn r c₅ c, 218000 ≤ r → r ≠ 218030 → r ≠ 218040 → r ≠ 218041 → r ≠ 218042 →
      r ≠ 218043 → r ≠ 218044 → r ≠ 218045 → r ≠ 218046 :=
    by grind
  -- the next point
  obtain ⟨c₆, k₆, e₆, hk₆, v31, r₆⟩ : runsEq P W (block [.addN 218031 218031 218021]) c₅ 1 c₆,
    c₆.nreg 218031 = k + 1 ∧
      c₆ = { c₅ with nreg := upd c₅.nreg 218031 (k + 1) } := by
    exec_block
    · rw [show c₅.nreg 218031 = k by
          grind, show c₅.nreg 218021 = 1 by
          grind]; have := E.hN; omega
    grind
  have k₆' : agreesOn r c₆ c, 218000 ≤ r → r ≠ 218030 → r ≠ 218031 → r ≠ 218040 → r ≠ 218041 →
      r ≠ 218042 → r ≠ 218043 → r ≠ 218044 → r ≠ 218045 → r ≠ 218046 :=
    fun r h0 h1 h1' h2 h3 h4 h5 h6 h7 h8 => by
      rw [r₆]; grind
  have v30 : c₆.nreg 218030 = (if Yh P H (s + b) < Yh P H (s + k) then k else b) := by
    rw [r₆]; grind
  have hbk := hI.bk
  rw [hkdef, hbdef] at hbk
  have hle := hI.le
  have hlt' := hI.lt
  rw [hkdef, hbdef] at hle
  rw [hbdef] at hlt'
  have kk : agreesOn r c₆ c, 218000 ≤ r → r < 218030 := by grind
  refine ⟨c₆, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, by
      refine ⟨by
          have g : agreesOn r c₆ c₄, 50060 ≤ r → r < 50070 := fun r h1 h2 => by
            rw [r₆]; grind
          exact ⟨e₆.wb_right, by rwd [g]; exact E₄.h60,
            by rwd [g]; exact E₄.h61,
            by rwd [g]; exact E₄.h67,
            by rwd [g]; exact E₄.h68,
            by rwd [g]; exact E₄.h69, by grind⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · grind [ScI.r01]
      · grind
      · grind
      · grind [ScI.r32]
      · omega
      · omega
      · grind
      · rw [v30]
        exact symPtIn_copy s₅ (by rw [r₆]; grind) (by rw [r₆]; grind)
          (by rw [r₆]; grind)
      all_goals grind, by omega, by omega, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆) wr_scBody⟩

/-- **The scan**: `218013 := T ≤ m`, the least offset of a highest point among the host points
`s, …, s + m`. -/
theorem scanS_exec (c : Config)
    (hE : HostEnv W HB H.length m₀ c) (h20 : c.nreg 218020 = 0) (h21 : c.nreg 218021 = 1)
    (hsm : c.nreg 218001 + c.nreg 218002 + 1 ≤ (H.pts P.n).length) :
    runs P W scanS c (1992 * c.nreg 218002 + 1750) c', FrameB Bscan c c' ∧
      HostEnv W HB H.length m₀ c' ∧ c'.nreg 218013 ≤ c.nreg 218002 ∧
      (∀ j, j ≤ c.nreg 218002 →
        Yh P H (c.nreg 218001 + j) ≤ Yh P H (c.nreg 218001 + c'.nreg 218013)) ∧
      (∀ j, j < c'.nreg 218013 →
        Yh P H (c.nreg 218001 + j) < Yh P H (c.nreg 218001 + c'.nreg 218013)) := by
  have hw := hE.wb
  have hWn := E.nW
  obtain_s_6
  rw [hs, hm] at hsm ⊢
  -- the first point
  obtain ⟨c₁, k₁, e₁, hk₁, v71, r₁, m₁⟩ : runsEq P W (block [.copyN 50071 218001]) c 1 c₁,
    c₁.nreg 50071 = s ∧ keeps c₁ c [50071] ∧
      c₁.nmem = c.nmem := by
    exec_block
    grind
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, E₂, s₂⟩ := auto look_pt E c₁ ⟨e₁.wb_right, by rwd [r₁]; exact hE.h60,
      by rwd [r₁]; exact hE.h61, by rwd [r₁]; exact hE.h67,
      by rwd [r₁]; exact hE.h68, by rwd [r₁]; exact hE.h69,
      by rw [m₁]; exact hE.mem⟩
  have w₂ := e₂.wb_right
  have k₂' : agreesOn r c₂ c, 218000 ≤ r := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, I₃⟩ : runsEq P W (block [.copyN 218040 50046, .copyN 218041 50047, .copyN 218042 50048, .constN 218030 0,
        .constN 218031 1, .addN 218032 218002 218021]) c₂ 6 c₃,
    ScI P W H m₀ HB s m c₃ := by
    exec_block
    all_goals first | omega | skip
    · config_simp; rwd [k₂', k₂', hm, h21]; have := E.hN; omega
    refine ⟨rfl, ⟨⟨‹_›, by exact E₂.h60, by exact E₂.h61,
      by exact E₂.h67, by exact E₂.h68, by exact E₂.h69,
      by exact E₂.mem⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals config_simp
    all_goals first
      | omega
      | (rw [k₂' _ (by norm_num)]; first | exact hs | exact h20 | exact h21)
      | (rw [k₂' _ (by norm_num), k₂' _ (by norm_num), hm, h21])
      | (rw [Nat.add_zero]; exact symPtIn_copy s₂ (by config_simp) (by config_simp)
          (by config_simp))
      | grind
      | (intro j hj; omega)
  obtain ⟨c₄, k₄, e₄, I₄, hx₄, hk₄⟩ := Exec.whileLtN_bounded (P := P) (a := 218031)
    (b := 218032) (body := scBody) (ScI P W H m₀ HB s m) (fun d => m + 1 - d.nreg 218031) 1990
    (fun d hd => hd.env.wb) (by grind [scBody_exec]) I₃
  have hk₄' : k₄ ≤ 1992 * m + 2 := by
    grind [ScI.k1]
  have w₄ := e₄.wb_right
  have hx : c₄.nreg 218031 = m + 1 := by have := I₄.km; rw [I₄.r32] at hx₄; omega
  obtain ⟨c₅, k₅, e₅, hk₅, v13, r₅⟩ : runsEq P W (block [.copyN 218013 218030]) c₄ 1 c₅,
    c₅.nreg 218013 = c₄.nreg 218030 ∧
      c₅ = { c₄ with nreg := upd c₄.nreg 218013 (c₄.nreg 218030) } := by
    exec_block
    grind
  have hbk := I₄.bk
  rw [hx] at hbk
  refine ⟨c₅, _, (e₁ ;; e₂ ;; e₃) ;; e₄ ;; e₅, by omega, exec_frameB ((e₁ ;; e₂ ;; e₃) ;; e₄ ;; e₅) wr_scanS', ?_, by omega, fun j hj => ?_,
    fun j hj => ?_⟩
  · have E₄ := I₄.env
    have w₅ := e₅.wb_right
    rw [r₅] at w₅ ⊢
    exact ⟨w₅, by exact E₄.h60, by exact E₄.h61,
      by exact E₄.h67, by exact E₄.h68,
      by exact E₄.h69, E₄.mem⟩
  all_goals grind [ScI.le, ScI.lt]
