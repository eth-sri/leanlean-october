module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvPScan
public import Chazelle.Core.DownPhaseOracleChR2
public import Chazelle.Core.DownPhaseMathJunc

/-!
# Down-phase pieces (D4), part 4: the top and the orientation bit of a host chain

Mathematics: for a chain `C = ⟨H.poly Q, s, m⟩` of a host,

* `hchain_vertex`: its vertices are the evaluated host points `(s + k) mod N`;
* `hchain_topIdx`: the least offset of a highest point (`scanS`) is the top index;
* `hchain_topIdx_leaf`: on a leaf (the points are vertices of `Q`, distinct heights) every
  offset of a highest point (`gTop`) is the top index;
* `sideCcw_up'`, `sideBeta_iff'`: the orientation bit from six sign tests at the top, for any
  chain whose top is not its first vertex — the neighbour after the top may be at the same height
  (host chains have horizontal chord edges), which `Brute.sideCcw_up` excludes;
* `hchain_beta`: the same on the host points.

RAM: `betaS` (`betaS_exec`): `218014 := 0` if `T = 0`, else three host lookups (the points
before, at and after the top, the last one modulo `N`), the six sign tests of `IOrc.testsI`
into `170082 … 170088` and the decision tree `IOrc.logI`.
-/

namespace Chazelle.Core.DrvP

open Machine Machine.Stmt Programs SignK WalkKey NFLoc SweepPrim
open Chazelle.Chain (sideCcw sideCross sideDot)

@[expose] public section

/-! ## The orientation bit of a chain -/

variable {a k T HB src d p s N : ℕ} {m₀ : ℕ → ℕ} {sa sb sd A V B : SymPt}

/-- **The orientation bit from sign tests** at a top vertex `v` above its predecessor `a`, for
any successor `b` (also at the height of `v`). -/
theorem sideCcw_up' {a v b : Point} {h : ℝ} (hh : 0 < h) (ha : a.2 < v.2) :
    sideCcw (b - v) (0, h) (a - v) ↔
      (0 < det a v b ∧ v.1 < b.1 ∧ a.1 < v.1) ∨ (det a v b < 0 ∧ (v.1 < b.1 ∨ a.1 < v.1)) ∨
      (det a v b = 0 ∧ v.2 < b.2 ∧ v.1 < b.1) ∨ (det a v b = 0 ∧ b.2 < v.2) := by
  by_cases hb : b.2 = v.2
  swap
  · exact auto Brute.sideCcw_up
  unfold sideCcw
  rw [Chain.sideCross_corner a v b, show sideCross (b - v) (0, h) = h * (b.1 - v.1) by
      unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub]; ring, show sideCross (0, h) (a - v) = h * (v.1 - a.1) by
      unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub]; ring, show sideDot (b - v) (0, h) = 0 by
      unfold sideDot; simp only [Prod.fst_sub, Prod.snd_sub]; grind, show sideDot (b - v) (a - v) = (b.1 - v.1) * (a.1 - v.1) by
      unfold sideDot; simp only [Prod.fst_sub, Prod.snd_sub]; grind, show det a v b = (b.1 - v.1) * (a.2 - v.2) by
      grind, hb]
  rcases lt_trichotomy b.1 v.1 with h1 | h1 | h1
  · have p1 : 0 < (b.1 - v.1) * (a.2 - v.2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : h * (b.1 - v.1) < 0 := mul_neg_of_pos_of_neg hh (by linarith)
    grind
  · grind
  · have p1 : (b.1 - v.1) * (a.2 - v.2) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p2 : 0 < h * (b.1 - v.1) := mul_pos hh (by linarith)
    grind

/-- **The orientation bit of a chain** whose top is not its first vertex (no distinct heights
needed). -/
theorem sideBeta_iff' (C : Chain) (h0 : 0 < C.topIdx) :
    C.sideBeta = true ↔ IOrc.BetaF (C.vertex (C.topIdx - 1)) C.top (C.vertex (C.topIdx + 1)) := by
  rw [C.sideBeta_eq_true_iff]
  rw [show C.slitTop - C.top = (0, C.radius - C.top.2) by
      unfold Chain.slitTop; ext <;> simp]
  have hT := C.topIdx_le
  rw [sideCcw_up' (by linarith [C.top_snd_lt_radius]) (by
      refine lt_of_le_of_ne (auto C.vertex_snd_le_top) fun e => ?_
      have := auto C.topIdx_min (j := C.topIdx - 1) _ fun i hi => by
        grind [Chain.top, Chain.topIdx]
      omega)]
  grind [IOrc.BetaF]

/-! ## Host chains -/

section hostchain

variable {P : Polygon} {H : Host} {C : Chain}

theorem qof_n (P : Polygon) : P.sheared.n = P.n := shear_n _ _

section
variable (hC : C.P = H.poly P.sheared)
include hC

theorem hchain_n : C.P.n = (H.pts P.n).length := by
  rw [hC, DownMath.host_poly_n, qof_n]

/-- The vertices of a host chain are evaluated host points. -/
theorem hchain_vertex (k : ℕ) :
    C.vertex k = (pt H P.n ((C.s + k) % (H.pts P.n).length)).eval P.sheared := by
  have hn := hchain_n hC
  have hpos := C.n_pos
  show C.P.vtx ((C.s + k) % C.P.n) = _
  rw [hn, hC, DownMath.host_poly_vtx _ _ (by rw [qof_n]; exact auto Nat.mod_lt), qof_n]
  rfl

theorem hchain_vertex_lt
    (hk : C.s + k < (H.pts P.n).length) : C.vertex k = (pt H P.n (C.s + k)).eval P.sheared := by
  rw [hchain_vertex hC, Nat.mod_eq_of_lt hk]

/-- **The top index of a host chain** is the least offset of a highest point. -/
theorem hchain_topIdx (hsm : C.s + C.m < (H.pts P.n).length)
 (hT : T ≤ C.m) (hle : ∀ j, j ≤ C.m → Yh P H (C.s + j) ≤ Yh P H (C.s + T))
    (hlt : ∀ j, j < T → Yh P H (C.s + j) < Yh P H (C.s + T)) : C.topIdx = T := by
  have ev : ∀ j, j ≤ C.m → (C.vertex j).2 = Yh P H (C.s + j) := fun j hj => by
    grind [hchain_vertex_lt, Yh]
  have h1 := auto C.topIdx_min
  by_contra hne
  have h2 := C.vertex_snd_le_top hT
  unfold Chain.top at h2
  have := auto hlt C.topIdx
  grind

/-- **The top index of a leaf** (its points are the vertices `a, …, a + m` of `Q`, of distinct
heights) is every offset of a highest point. -/
theorem hchain_topIdx_leaf (hsm : C.s + C.m < (H.pts P.n).length)
    (hD : P.sheared.DistinctHeights) (han : a + C.m < P.n)
    (hpt : ∀ k, k ≤ C.m → pt H P.n (C.s + k) = .vtx (a + k)) (hT : T ≤ C.m)
    (hle : ∀ j, j ≤ C.m → IOrc.Y P (a + j) ≤ IOrc.Y P (a + T)) : C.topIdx = T := by
  have ev : ∀ j, j ≤ C.m → (C.vertex j).2 = IOrc.Y P (a + j) := fun j hj => by
    grind [hchain_vertex_lt, SymPt.eval]
  have h1 := auto C.topIdx_min
  by_contra hne
  have h2 := C.vertex_snd_le_top hT
  unfold Chain.top at h2
  rw [ev T hT, ev _ C.topIdx_le] at h2
  have_hn
  exact auto hD (a + C.topIdx) (a + T) _ _
    _ (le_antisymm (hle _ C.topIdx_le) h2)

/-- **The orientation bit of a host chain** from the host points before, at and after the top. -/
theorem hchain_beta (hT0 : 0 < C.topIdx)
    (hsT : C.s + C.topIdx < (H.pts P.n).length) :
    C.sideBeta = true ↔ IOrc.BetaF ((pt H P.n (C.s + C.topIdx - 1)).eval P.sheared)
      ((pt H P.n (C.s + C.topIdx)).eval P.sheared)
      ((pt H P.n ((C.s + C.topIdx + 1) % (H.pts P.n).length)).eval P.sheared) := by
  rwd [sideBeta_iff' C hT0, hchain_vertex_lt,
    show C.s + (C.topIdx - 1) = C.s + C.topIdx - 1 by omega]
  unfold Chain.top
  rw [hchain_vertex_lt hC hsT, hchain_vertex hC, ← Nat.add_assoc]

end

end hostchain

/-! ## The program -/

/-- The host point of index `src` into the slot `d`. -/
def lkTo (src d : ℕ) : Stmt := block [.copyN 50071 src] ;;
  lookStmt ;; block [.copyN d 50046, .copyN (d + 1) 50047, .copyN (d + 2) 50048]

/-- The indices of the points before, at and after the top. -/
def nbrS : Stmt :=
  block [.addN 218050 218001 218013, .subN 218051 218050 218021,
    .addN 218052 218050 218021] ;;
    .ifLtN 218052 218012 .skip (block [.constN 218052 0])

/-- The six sign tests (the bits of `IOrc.logI`). -/
def testsS : Stmt :=
  kbit 218053 218056 218059 2 170082 ;; kbit 218053 218056 218059 3 170083 ;;
  kbit 218056 218059 218056 0 170085 ;; kbit 218053 218056 218053 0 170086 ;;
  kbit 218056 218059 218056 1 170087 ;; kbit 218059 218056 218059 1 170088

/-- The orientation bit for a top that is not the first vertex. -/
def bitI : Stmt :=
  nbrS ;; lkTo 218051 218053 ;; lkTo 218050 218056 ;; lkTo 218052 218059 ;;
    testsS ;; block [.constN 170012 0] ;; IOrc.logI ;;
      block [.copyN 218014 170075]

/-- **The orientation bit** into `218014`. -/
def betaS : Stmt := .ifLtN 218020 218013 bitI (block [.constN 218014 0])

/-- The registers `betaS` writes. -/
def Bbit (r : ℕ) : Bool :=
  decide (50046 ≤ r ∧ r < 50080) || Bk r || decide (170000 ≤ r ∧ r < 170100) ||
    decide (r = 218014) || decide (218050 ≤ r ∧ r < 218062)

attribute [grind =] Bbit

theorem wr_betaS : wr Bbit betaS = true := by
  have h : wr Bbit lookStmt = true := auto SweepPrim.wr_mono wr_lookStmt
  have hk : ∀ a b d op dst, 170000 ≤ dst → dst < 170100 → wr Bbit (kbit a b d op dst) = true :=
    fun a b d op dst h1 h2 => auto SweepPrim.wr_mono (SweepPrim.wr_kbit _ _ _ _ _)
  have hl : wr Bbit IOrc.logI = true := by
    decide
  decide

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ}

/-- **A host point into a slot.** -/
theorem lkTo_exec {H : Host} (E : ScE P W H m₀ HB) (c : Config)
    (hE : HostEnv W HB H.length m₀ c) (hsrc : c.nreg src = p)
    (hp : p < (H.pts P.n).length) (hd : 50080 ≤ d) :
    runs P W (lkTo src d) c 1737 c', HostEnv W HB H.length m₀ c' ∧
      c'.SymPtIn d (pt H P.n p) ∧
      (agreesOn r c' c, Bhost r = false → r ≠ d → r ≠ d + 1 → r ≠ d + 2) ∧
      c'.nmem = c.nmem := by
  have hw := hE.wb
  obtain ⟨c₁, k₁, e₁, hk₁, v71, r₁, m₁⟩ : runsEq P W (block [.copyN 50071 src]) c 1 c₁,
    c₁.nreg 50071 = p ∧ keeps c₁ c [50071] ∧
      c₁.nmem = c.nmem := by
    exec_block
    grind
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, E₂, s₂⟩ := look_pt E c₁ ⟨e₁.wb_right, by rwd [r₁]; exact hE.h60,
      by rwd [r₁]; exact hE.h61, by rwd [r₁]; exact hE.h67,
      by rwd [r₁]; exact hE.h68, by rwd [r₁]; exact hE.h69,
      by rw [m₁]; exact hE.mem⟩ v71 hp
  have w₂ := e₂.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, s₃, r₃, m₃⟩ : runsEq P W (block [.copyN d 50046, .copyN (d + 1) 50047, .copyN (d + 2) 50048]) c₂ 3 c₃,
    c₃.SymPtIn d (pt H P.n p) ∧
      (agreesOn r c₃ c₂, r ≠ d → r ≠ d + 1 → r ≠ d + 2) ∧ c₃.nmem = c₂.nmem := by
    exec_block
    refine ⟨rfl, symPtIn_copy s₂ ?_ ?_ ?_, fun r h1 h2 h3 => ?_, rfl⟩
    all_goals grind
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, ⟨e₃.wb_right, ?_, ?_, ?_, ?_, ?_, by rw [m₃]; exact E₂.mem⟩, s₃,
    fun r h0 h1 h2 h3 => ?_, by grind⟩
  all_goals try (rw [auto r₃])
  · exact E₂.h60
  · exact E₂.h61
  · exact E₂.h67
  · exact E₂.h68
  · exact E₂.h69
  · rw [F₂.1 r h0, r₁ r (by rintro rfl; simp [Bhost] at h0)]

/-- The indices of the neighbours of the top. -/
theorem nbrS_exec (c : Config) (hw : WordsBounded W c) (h01 : c.nreg 218001 = s)
    (h13 : c.nreg 218013 = T) (h21 : c.nreg 218021 = 1) (h12 : c.nreg 218012 = N)
    (_hT : 1 ≤ T) (hsT : s + T < N) (hNW : N ≤ W) :
    runs P W nbrS c 6 c', c'.nreg 218050 = s + T ∧
      c'.nreg 218051 = s + T - 1 ∧ c'.nreg 218052 = (s + T + 1) % N ∧
      keeps c' c [218050, 218051, 218052] ∧
      c'.nmem = c.nmem := by
  obtain ⟨c₁, k₁, e₁, hk₁, v50, v51, v52, r₁, m₁⟩ : runsEq P W (block [.addN 218050 218001 218013, .subN 218051 218050 218021, .addN 218052 218050 218021]) c 3 c₁,
    c₁.nreg 218050 = s + T ∧ c₁.nreg 218051 = s + T - 1 ∧
      c₁.nreg 218052 = s + T + 1 ∧
      keeps c₁ c [218050, 218051, 218052] ∧ c₁.nmem = c.nmem := by
    exec_block
    all_goals grind
  have w₁ := e₁.wb_right
  have n₁ : c₁.nreg 218012 = N := by grind
  by_cases hc : c₁.nreg 218052 < c₁.nreg 218012
  · refine spec_seq ⟨c₁, k₁, e₁, spec_ifLtN_true hc (spec_skip w₁ ⟨by omega, v50, v51, ?_, r₁, m₁⟩)⟩
    rwd [v52, Nat.mod_eq_of_lt]
  · refine spec_seq ⟨c₁, k₁, e₁, spec_ifLtN_false hc ?_⟩
    exec_block
    · omega
    refine ⟨by omega, by grind, by grind, ?_, fun r a b d => ?_,
      m₁⟩
    · config_simp
      rw [show s + T + 1 = N by omega, Nat.mod_self]
    · simp only [Config.nreg_mk, upd, ite_eq_right d]; exact auto r₁ r

section
variable (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config) (hw : WordsBounded W c)
include hG hW hw

/-- One kernel bit into a register of band `17`, with its frame. -/
theorem kbit17
    {b op dst : ℕ} (ha : 218000 ≤ a) (hb : 218000 ≤ b) (hd : 218000 ≤ d)
    (hdst1 : 170000 ≤ dst) (hdst2 : dst < 170100) (hop : op ≤ 3)
    (hla : sa.Lt P.n) (hlb : sb.Lt P.n) (hld : sd.Lt P.n) (hsa : c.SymPtIn a sa)
    (hsb : c.SymPtIn b sb) (hsd : c.SymPtIn d sd) :
    runs P W (kbit a b d op dst) c 241 c',
      BitIs c' dst (SignTest op (sa.eval P.sheared) (sb.eval P.sheared) (sd.eval P.sheared)) ∧
      (agreesOn r c' c, (r < 10000 ∨ 10500 ≤ r) → r ≠ dst) ∧ c'.nmem = c.nmem := by
  obtain ⟨c'⟩ := auto kbit_exec hG hW c hw
    (dst := dst) _ _ _ _ hop hla hlb hld hsa hsb hsd
  grind [BitIs]

/-- **The six sign tests** on the slots `218053` (`A`), `218056` (`V`), `218059` (`B`). -/
theorem testsS_exec
    (hA : A.Lt P.n) (hV : V.Lt P.n) (hB : B.Lt P.n) (sA : c.SymPtIn 218053 A)
    (sV : c.SymPtIn 218056 V) (sB : c.SymPtIn 218059 B) :
    runs P W testsS c 1446 c',
      BitIs c' 170082 (0 < det (A.eval P.sheared) (V.eval P.sheared) (B.eval P.sheared)) ∧
      BitIs c' 170083 (det (A.eval P.sheared) (V.eval P.sheared) (B.eval P.sheared) = 0) ∧
      BitIs c' 170085 ((V.eval P.sheared).1 < (B.eval P.sheared).1) ∧
      BitIs c' 170086 ((A.eval P.sheared).1 < (V.eval P.sheared).1) ∧
      BitIs c' 170087 ((V.eval P.sheared).2 < (B.eval P.sheared).2) ∧
      BitIs c' 170088 ((B.eval P.sheared).2 < (V.eval P.sheared).2) ∧
      (agreesOn r c' c, (r < 10000 ∨ 10500 ≤ r) → (r < 170082 ∨ 170089 ≤ r)) ∧
      c'.nmem = c.nmem := by
  -- slots survive every kernel bit
  have keep : ∀ {d d' : Config} {x : ℕ} {sp : SymPt}, d.SymPtIn x sp → 218000 ≤ x →
      (agreesOn r d' d, (r < 10000 ∨ 10500 ≤ r) → (r < 170082 ∨ 170089 ≤ r)) →
      d'.SymPtIn x sp := fun h hx hr => auto symPtIn_copy
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto kbit17 (op := 2) (dst := 170082) hG hW c hw
    _ _ _ _ _ _ hA hV hB
    sA sV sB
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto kbit17 (op := 3) (dst := 170083) hG hW c₁ e₁.wb_right
    _ _ _ _ _ _ hA hV hB
    (auto keep) (auto keep) (auto keep)
  obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto kbit17 (op := 0) (dst := 170085) hG hW c₂ e₂.wb_right
    _ _ _ _ _ _ hV hB hV
    (auto keep) (auto keep) (auto keep)
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := auto kbit17 (op := 0) (dst := 170086) hG hW c₃ e₃.wb_right
    _ _ _ _ _ _ hA hV hA
    (auto keep) (auto keep) (auto keep)
  obtain ⟨c₅, k₅, e₅, hk₅⟩ := auto kbit17 (op := 1) (dst := 170087) hG hW c₄ e₄.wb_right
    _ _ _ _ _ _ hV hB hV
    (auto keep) (auto keep) (auto keep)
  have f₅ : agreesOn r c₅ c, (r < 10000 ∨ 10500 ≤ r) → (r < 170082 ∨ 170089 ≤ r) :=
    by grind
  obtain ⟨c₆, k₆, e₆, hk₆⟩ := auto kbit17 (op := 1) (dst := 170088) hG hW c₅ e₅.wb_right
    _ _ _ _ _ _ hB hV hB
    (auto keep) (auto keep) (auto keep)
  have ex : Exec P W testsS c c₆ (k₁ + (k₂ + (k₃ + (k₄ + (k₅ + k₆))))) :=
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆
  grind [SignTest, BitIs]

end

set_option maxHeartbeats 2000000 in
/-- **The orientation bit**: `218014 := 1` iff the top offset `T` (`218013`) is positive and the
six sign tests at the host points `s + T - 1`, `s + T`, `(s + T + 1) mod N` give `BetaF`. -/
theorem betaS_exec {H : Host} (E : ScE P W H m₀ HB) (c : Config)
    (hE : HostEnv W HB H.length m₀ c) (h12 : c.nreg 218012 = (H.pts P.n).length)
    (h20 : c.nreg 218020 = 0) (h21 : c.nreg 218021 = 1)
    (hsT : c.nreg 218001 + c.nreg 218013 < (H.pts P.n).length) :
    runs P W betaS c 7000 c', FrameB Bbit c c' ∧ c'.nreg 218014 ≤ 1 ∧
      (c'.nreg 218014 = 1 ↔ 0 < c.nreg 218013 ∧
        IOrc.BetaF ((pt H P.n (c.nreg 218001 + c.nreg 218013 - 1)).eval P.sheared)
          ((pt H P.n (c.nreg 218001 + c.nreg 218013)).eval P.sheared)
          ((pt H P.n ((c.nreg 218001 + c.nreg 218013 + 1) % (H.pts P.n).length)).eval
            P.sheared)) := by
  have hw := hE.wb
  have hWn := E.nW
  have hNW := E.hN
  obtain ⟨s, hs⟩ : ∃ s, c.nreg 218001 = s := by grind
  obtain ⟨T, hT⟩ : ∃ T, c.nreg 218013 = T := by grind
  obtain ⟨N, hN⟩ : ∃ N, (H.pts P.n).length = N := by grind
  rw [hs, hT, hN] at hsT ⊢
  rw [hN] at h12 hNW
  unfold betaS
  by_cases hc : c.nreg 218020 < c.nreg 218013
  swap
  · refine spec_ifLtN_false hc ?_
    obtain ⟨c', k, e, hk⟩ : runsEq P W (block [.constN 218014 0]) c 1 c', c'.nreg 218014 = 0 := by
      exec_block
      all_goals grind
    exact ⟨c', k, e, by omega, exec_frameB (Exec.ifLtN_false hc e) wr_betaS, by grind⟩
  refine spec_ifLtN_true hc ?_
  -- the indices
  obtain ⟨c₁, k₁, e₁, hk₁, v50, v51, v52, r₁, m₁⟩ := auto nbrS_exec (P := P) c
  obtain ⟨c₂, k₂, e₂, hk₂, E₂, sA₂, r₂⟩ := auto lkTo_exec E c₁ ⟨e₁.wb_right,
      by rwd [r₁]; exact hE.h60,
      by rwd [r₁]; exact hE.h61,
      by rwd [r₁]; exact hE.h67,
      by rwd [r₁]; exact hE.h68,
      by rwd [r₁]; exact hE.h69, by rw [m₁]; exact hE.mem⟩ v51 _
    (d := 218053)
  obtain ⟨c₃, k₃, e₃, hk₃, E₃, sV₃, r₃⟩ := auto lkTo_exec E c₂ E₂ (src := 218050) (p := s + T)
    _
    _ (d := 218056)
  obtain ⟨c₄, k₄, e₄, hk₄, E₄, sB₄, r₄⟩ := auto lkTo_exec E c₃ E₃ (src := 218052)
    (p := (s + T + 1) % N)
    _
    (by rw [hN]; exact auto Nat.mod_lt) (d := 218059)
  obtain ⟨c₅, k₅, e₅, hk₅, bpp, bp0, bbx, bax, bby, bby', -⟩ := testsS_exec E.good hWn c₄
    e₄.wb_right (auto pt_lt (i := s + T - 1) E.hwf E.npos) (auto pt_lt (i := s + T) E.hwf E.npos) (pt_lt (i := (s + T + 1) % N) E.hwf E.npos
      (by rw [hN]; exact auto Nat.mod_lt)) (by
      refine symPtIn_copy (show c₃.SymPtIn 218053 (pt H P.n (s + T - 1)) by
          refine symPtIn_copy sA₂ ?_ ?_ ?_
          all_goals grind) ?_ ?_ ?_
      all_goals grind) (by
      refine symPtIn_copy sV₃ ?_ ?_ ?_
      all_goals grind) sB₄
  have w₅ := e₅.wb_right
  obtain ⟨c₆, k₆, e₆, hk₆, v12, r₆⟩ : runsEq P W (block [.constN 170012 0]) c₅ 1 c₆,
    c₆.nreg 170012 = 0 ∧ c₆ = { c₅ with nreg := upd c₅.nreg 170012 0 } := by
    exec_block
    all_goals grind
  have bit6 : ∀ {r : ℕ} {p : Prop}, BitIs c₅ r p → r ≠ 170012 → BitIs c₆ r p :=
    fun h hr => h.of_eq (by rw [r₆]; grind)
  obtain ⟨c₇, k₇, e₇, hk₇, b, hb, rfl, hbit⟩ := auto IOrc.logI_exec (P := P) c₆ e₆.wb_right v12 _
    (auto bit6) (auto bit6) (auto bit6) (auto bit6)
    (auto bit6) (auto bit6)
  have w₇ := e₇.wb_right
  obtain ⟨c₈, k₈, e₈, hk₈⟩ : ∃ c₈ k₈, Exec P W (block [.copyN 218014 170075])
      { c₆ with nreg := upd c₆.nreg 170075 b } c₈ k₈ ∧ k₈ = 1 ∧ c₈.nreg 218014 = b := by
    exec_block
    grind
  refine ⟨c₈, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈, by omega, exec_frameB (Exec.ifLtN_true hc (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈)) wr_betaS, by omega, ?_⟩
  grind [IOrc.BetaF]
