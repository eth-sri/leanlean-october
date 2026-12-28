module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvBFar2
public import Chazelle.Core.DownPhaseDrvDCall3

/-!
# Down-phase base (D9), RAM: appending an emitted chord

`emitS` appends the record `vtrip li n i d w` of the vertex chord of `i = r212070` in direction
code `d = r212086` with far walk edge `w = r212097` to the new chord list `L₂` (base `B₂`) and the
buckets of its two ends (base `BK = B₂ + 3 Kmax`), reusing the appending pieces of the
restoration rounds (`DrvD.appT`, `DrvD.scanS`, `DrvD.stB`; registers `216xxx`):

* `recS`: the record into `81008 … 81010`;
* `bktS`: for `K > 0` (`K = r212012`) the arc scans of both ends (`DrvD.ScanFound`), for `K = 0`
  the bucket `0`.

`emitS_exec`: the list grows by the record, the buckets satisfy `DrvD.BktOK` (`K > 0`) or are
`0` (`K = 0`), and the memory changes only in `[B₂, B₂ + 5 Kmax)`.
-/

namespace Chazelle.Core.DrvB

open Machine Machine.Stmt Programs SignK
open BuildRam (FrameM FrameM.mono FrameM.trans FrameB.toM)
open DrvR (ivB qE)

@[expose] public section

/-! ## The program -/

variable {li : Bool} {n i d w r K MD H A₀ B₂ Kmax : ℕ}

/-- `ivB li n i` into `212046`. -/
def ivS : Stmt :=
  .ifLtN 212001 212011 (.instr (.copyN 212046 212070))
    (block [.subN 212046 212010 212000, .subN 212046 212046 212070])

/-- The record `vtrip li n i d w` into `81008 … 81010`. -/
def recS : Stmt :=
  .instr (.copyN 81008 212070) ;; ivS ;;
    .ifLtN 212001 212086 (block [.copyN 81009 212097, .copyN 81010 212046])
      (block [.copyN 81009 212046, .copyN 81010 212097])

/-- The buckets of both ends: arc scans (`K > 0`) or `0` (`K = 0`). -/
def bktS : Stmt :=
  .ifLtN 212001 212012
    (DrvD.scanS ;; DrvD.stB ;; .instr (.copyN 216040 81010) ;;
      DrvD.scanS ;; DrvD.stB)
    (.instr (.constN 216053 0) ;; DrvD.stB ;; DrvD.stB)

/-- **Append the record and its buckets.** -/
def emitS : Stmt := recS ;; DrvD.appT ;; bktS

/-- The registers `recS` writes. -/
def Brec (r : ℕ) : Bool := decide (81008 ≤ r ∧ r ≤ 81010) || decide (r = 212046)

attribute [grind =] Brec

theorem wr_recS : wr Brec recS = true := by decide

/-- The registers `emitS` writes. -/
def Bemit (r : ℕ) : Bool := Brec r || DrvD.Bapp r

attribute [grind =] Bemit

theorem bemit_rec (r : ℕ) (h : Brec r = true) : Bemit r = true := by grind

theorem bemit_app (r : ℕ) (h : DrvD.Bapp r = true) : Bemit r = true := by grind

section exec

variable {P : Polygon} {W : ℕ}

/-- **The record.** -/
theorem recS_exec (c : Config) (hw : WordsBounded W c)
    (hn : c.nreg 212010 = n) (hi : c.nreg 212070 = i) (_hin : i < n) (hd : c.nreg 212086 = d)
    (hd1 : d ≤ 1) (hw97 : c.nreg 212097 = w) (hli : c.nreg 212011 = if li then 1 else 0)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) :
    runs P W recS c 9 c', c'.nreg 81008 = (vtrip li n i d w).1 ∧
      c'.nreg 81009 = (vtrip li n i d w).2.1 ∧ c'.nreg 81010 = (vtrip li n i d w).2.2 ∧
      FrameB Brec c c' := by
  have e₁ := Exec.copyN (P := P) hw 81008 212070
  set c₁ := { c with nreg := upd c.nreg 81008 (c.nreg 212070) } with hc₁
  have w₁ := e₁.wb_right
  obtain ⟨c₂, k₂, e₂, hk₂⟩ : runs P W ivS c₁ 4 c₂,
    c₂.nreg 212046 = ivB li n i ∧ keeps c₂ c₁ [212046] := by
    cases li with
    | true =>
      refine ⟨_, _, auto .ifLtN_true _ (Exec.copyN w₁ 212046 212070),
        by omega, ?_, by grind⟩
      grind [ivB]
    | false =>
      obtain ⟨c₂, k₂, e₂, hk₂, v⟩ : runsEq P W (block [.subN 212046 212010 212000,
          .subN 212046 212046 212070]) c₁ 2 c₂,
        (c₂.nreg 212046 = n - 1 - i ∧
          keeps c₂ c₁ [212046]) := by
        exec_block
        grind
      exact ⟨c₂, _, auto .ifLtN_false, by omega, by grind [ivB], v.2⟩
  have w₂ := e₂.wb_right
  -- the ends
  have hd' : c₂.nreg 212086 = d := by grind
  have c1' : c₂.nreg 212001 = 0 := by grind
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · obtain ⟨c₃, k₃, e₃, hk₃, v⟩ : runsEq P W (block [.copyN 81009 212046,
        .copyN 81010 212097]) c₂ 2 c₃,
    (c₃.nreg 81009 = ivB li n i ∧
        c₃.nreg 81010 = w ∧ c₃.nreg 81008 = i) := by
      exec_block
      grind
    have ex : Exec P W recS c c₃ _ := e₁ ;; e₂ ;; auto .ifLtN_false
    exact ⟨c₃, _, ex, by omega, v.2.2, v.1, v.2.1, exec_frameB ex wr_recS⟩
  · obtain ⟨c₃, k₃, e₃, hk₃, v⟩ : runsEq P W (block [.copyN 81009 212097,
        .copyN 81010 212046]) c₂ 2 c₃, (c₃.nreg 81009 = w ∧
        c₃.nreg 81010 = ivB li n i ∧ c₃.nreg 81008 = i) := by
      exec_block
      grind
    have ex : Exec P W recS c c₃ _ := e₁ ;; e₂ ;; auto .ifLtN_true
    exact ⟨c₃, _, ex, by omega, v.2.2, v.1, v.2.1, exec_frameB ex wr_recS⟩

theorem vtrip_fst (li : Bool) (n i d w : ℕ) : (vtrip li n i d w).1 = i := by
  grind [vtrip]

set_option maxHeartbeats 8000000 in
/-- **Appending an emitted chord**: the record `x = vtrip li n i d w` is appended at
`B₂ + 3 |T|`, the buckets of its ends at `BK + 2 |T|`, `BK + 2 |T| + 1` (`BK = B₂ + 3 Kmax`). -/
theorem emitS_exec (_hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c) {m₀ : ℕ → ℕ}
    {N : NF} {T : List (ℕ × (ℕ × ℕ × ℕ))}
    (hi : c.nreg 212070 = i) (hin : i < P.n) (hd : c.nreg 212086 = d) (hd1 : d ≤ 1)
    (hw97 : c.nreg 212097 = w) (hli : c.nreg 212011 = if li then 1 else 0)
    (hn : c.nreg 212010 = P.n) (hK : c.nreg 212012 = K)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0)
    (d02 : c.nreg 216002 = 1) (d03 : c.nreg 216003 = 0) (d05 : c.nreg 216005 = 2)
    (d14 : c.nreg 216014 = m₀ (H + 4)) (d16 : c.nreg 216016 = m₀ (H + 7))
    (d17 : c.nreg 216017 = N.arcs.length) (d31 : c.nreg 216031 = m₀ (H + 5) + 2 + 5 * r)
    (d001 : c.nreg 210001 = MD)
    (d20 : c.nreg 216020 = T.length) (d21 : c.nreg 216021 = B₂ + 3 * T.length)
    (d22 : c.nreg 216022 = B₂ + 3 * Kmax + 2 * T.length)
    (hlow : sameBelow A₀ c.nmem m₀) (hA₀ : A₀ ≤ B₂) (hTK : T.length < Kmax)
    (hroom : B₂ + 5 * Kmax ≤ W) (hp : m₀ (H + 5) + 2 + 5 * r < A₀)
    (hLB : m₀ (H + 7) + m₀ (m₀ (H + 5) + 5 * r + 1) ≤ W)
    (hlist : ChordListAt c.nmem B₂ (T.map Prod.snd))
    (hbk : 0 < K → DrvD.BktOK P.sheared.interiorModel P.sheared N T
      fun q => c.nmem (B₂ + 3 * Kmax + q))
    (hbk0 : K = 0 → ∀ q, q < 2 * T.length → c.nmem (B₂ + 3 * Kmax + q) = 0)
    (hnA : (N.region r).arcs.length = m₀ (m₀ (H + 5) + 5 * r))
    (hscan : 0 < K → ∀ m, (sameBelow A₀ m m₀) → (∀ a, m a ≤ W) → ∀ s, s < 2 →
      DrvD.ScanGood P W P.sheared.interiorModel N r (DrvD.endPos (vtrip li P.n i d w) s) m MD
        (m₀ (H + 4)) (m₀ (H + 7) + m₀ (m₀ (H + 5) + 5 * r + 1)))
    (hex : 0 < K → ∀ s, s < 2 → ∃ j ∈ (N.region r).arcs, DrvD.matchB N.arcs.length j
      (DrvD.tA P.sheared.interiorModel P.sheared N (DrvD.endPos (vtrip li P.n i d w) s) j)
      (DrvD.tB P.sheared.interiorModel P.sheared N (DrvD.endPos (vtrip li P.n i d w) s) j) = true) :
    runs P W emitS c (2 * (DrvD.scanK + 2) * (N.region r).arcs.length + 40) c',
      FrameM Bemit c c' ∧ WordsBounded W c' ∧
      (∀ a, (a < B₂ ∨ B₂ + 5 * Kmax ≤ a) → c'.nmem a = c.nmem a) ∧
      c'.nreg 216020 = T.length + 1 ∧ c'.nreg 216021 = B₂ + 3 * (T.length + 1) ∧
      c'.nreg 216022 = B₂ + 3 * Kmax + 2 * (T.length + 1) ∧
      ChordListAt c'.nmem B₂ ((T ++ [(r, vtrip li P.n i d w)]).map Prod.snd) ∧
      (0 < K → DrvD.BktOK P.sheared.interiorModel P.sheared N (T ++ [(r, vtrip li P.n i d w)])
        fun q => c'.nmem (B₂ + 3 * Kmax + q)) ∧
      (K = 0 → ∀ q, q < 2 * (T.length + 1) → c'.nmem (B₂ + 3 * Kmax + q) = 0) := by
  set x := vtrip li P.n i d w with hx
  set t := T.length with ht
  set BK := B₂ + 3 * Kmax with hBK
  set p := m₀ (H + 5) + 2 + 5 * r with hpd
  have hW3 : P.n + 3 ≤ W := by grind
  -- 1. the record
  obtain ⟨c₁, k₁, e₁, hk₁, r1, r2, r3, f₁⟩ := auto recS_exec (P := P) c
  have g₁ := f₁.1
  -- 2. the triple
  obtain ⟨c₂, k₂, e₂, hk₂, m₂, d21', d20', d42, d43, d41, d400, d40, f₂⟩ := auto DrvD.appT_exec (P := P)
    c₁ e₁.wb_right (d := B₂ + 3 * t) (n := t) (p := p) (LB := m₀ (H + 7))
    _ _
    _ _
    _ _ _ _
    _ _
    (by grind [vtrip_fst])
  have w₂ := e₂.wb_right
  rwd [f₁.2.2.1, show p - 2 = m₀ (H + 5) + 5 * r by omega, hlow, ← hnA] at d42
  rwd [f₁.2.2.1, show p - 1 = m₀ (H + 5) + 5 * r + 1 by omega, hlow] at d43
  rw [r1, vtrip_fst] at d41
  rw [r2] at d40
  rwd [g₁, d001] at d400
  have g₂ := f₂.1
  have m₂' : ∀ a, (a < B₂ + 3 * t ∨ B₂ + 3 * t + 3 ≤ a) → c₂.nmem a = c.nmem a := fun a ha => by
    rwd [m₂, Machine.upd_other, Machine.upd_other,
      Machine.upd_other, f₁.2.2.1]
  -- the list
  have hL₂ : ChordListAt c₂.nmem B₂ ((T ++ [(r, x)]).map Prod.snd) := by
    rw [List.map_append]
    have hlen : (T.map Prod.snd).length = t := by grind
    refine Gran.ChordListAt.snoc hlist (fun a h1 h2 => ?_) ?_ ?_ ?_
    · exact auto m₂' a
    · rwd [hlen, m₂, Machine.upd_other, Machine.upd_other,
        Machine.upd_same, r1]
    · rwd [hlen, m₂, Machine.upd_other, Machine.upd_same, r2]
    · rw [hlen, m₂, Machine.upd_same, r3]
  have hlow₂ : sameBelow A₀ c₂.nmem m₀ := by grind
  -- registers kept so far
  have K2 : agreesOn q c₂ c, Brec q = false → DrvD.BappT q = false :=
    by grind
  have c1₂ : c₂.nreg 212001 = 0 := by grind
  have hK₂ : c₂.nreg 212012 = K := by grind
  have d22₂ : c₂.nreg 216022 = BK + 2 * t := by grind
  have d02₂ : c₂.nreg 216002 = 1 := by grind
  have hlen₂ : ((T ++ [(r, x)]).map Prod.snd).length = t + 1 := by grind
  have FM₁ := (FrameB.toM f₁).mono bemit_rec
  have FM₂ := f₂.mono fun q h => bemit_app q (DrvD.bapp_of_appT q h)
  rcases Nat.eq_zero_or_pos K with hK0 | hKp
  · -- `K = 0`: the buckets `0`
    have e₃ := Exec.constN (P := P) w₂ 216053 0 (Nat.zero_le _)
    set c₃ := { c₂ with nreg := upd c₂.nreg 216053 0 } with hc₃
    obtain ⟨c₄, k₄, e₄, hk₄, m₄, d22₄, f₄⟩ := auto DrvD.stB_exec (P := P) c₃ e₃.wb_right
      (d := BK + 2 * t)
    obtain ⟨c₅, k₅, e₅, hk₅, m₅, d22₅, f₅⟩ := auto DrvD.stB_exec (P := P) c₄ e₄.wb_right
    have v53 : c₄.nreg 216053 = 0 := by grind
    have m₅' : c₅.nmem = upd (upd c₂.nmem (BK + 2 * t) 0) (BK + 2 * t + 1) 0 := by
      grind
    have G5 : keeps c₅ c₂ [216053, 216022] := fun q h1 h2 => by
      rw [auto f₅.1 q, auto f₄.1 q, (show ∀ q, q ≠ 216053 → c₃.nreg q = c₂.nreg q by grind) q h1]
    refine ⟨c₅, _, e₁ ;; e₂ ;; auto .ifLtN_false _ (e₃ ;; e₄ ;; e₅), ?_, FM₁.trans (FM₂.trans (((FrameB.toM (exec_frameB e₃ (by decide :
        wr (fun q => decide (q = 216053)) (.instr (.constN 216053 0)) = true))).mono fun q h => by
          simp only [decide_eq_true_eq] at h; subst h; decide).trans
        ((f₄.mono fun q h => by simp only [decide_eq_true_eq] at h; subst h; decide).trans
          (f₅.mono fun q h => by simp only [decide_eq_true_eq] at h; subst h; decide)))), e₅.wb_right, fun a ha => ?_, ?_, ?_, ?_,
      ?_, by omega, fun _ q hq => ?_⟩
    · omega
    · rw [m₅', auto Machine.upd_other, auto Machine.upd_other,
        auto m₂' a]
    · grind
    · grind
    · omega
    · refine Gran.ChordListAt.congr hL₂ fun a h1 h2 => ?_
      rw [hlen₂] at h2
      rw [m₅', auto Machine.upd_other, auto Machine.upd_other]
    · rw [m₅']
      rcases Nat.lt_or_ge q (2 * t) with hq' | hq'
      · grind
      · rcases (by omega : q = 2 * t ∨ q = 2 * t + 1) with rfl | rfl
        all_goals grind
  · -- `K > 0`: the arc scans
    obtain ⟨c₃, k₃, e₃, hk₃, fd₀, f₃⟩ := auto DrvD.scanS_exec (auto hscan hKp c₂.nmem hlow₂ w₂.2 0) c₂ w₂ rfl
      (by rw [d40]; rfl) (by grind [vtrip_fst, DrvD.endPos]) _
      _ _
      _ d02₂
      _ _ (auto hex hKp 0)
    have g₃ := f₃.1
    obtain ⟨c₄, k₄, e₄, hk₄, m₄, d22₄, f₄⟩ := auto DrvD.stB_exec (P := P) c₃ e₃.wb_right (by rwd [g₃, d22₂]) (by rwd [g₃, d02₂])
    have g₄ : keeps c₄ c₃ [216022] := fun q h => auto f₄.1 q
    have e₅ := Exec.copyN (P := P) e₄.wb_right 216040 81010
    set c₅ := { c₄ with nreg := upd c₄.nreg 216040 (c₄.nreg 81010) } with hc₅
    have g₅ : keeps c₅ c₄ [216040] := by grind
    -- the memory before the second scan
    have K3 : agreesOn q c₅ c₂, DrvD.Bscan q = false → q ≠ 216022 → q ≠ 216040 :=
      fun q h1 h2 h3 => by rw [g₅ q h3, g₄ q h2, g₃ q h1]
    obtain ⟨c₆, k₆, e₆, hk₆, fd₁, f₆⟩ := DrvD.scanS_exec (auto hscan hKp c₅.nmem (fun a ha => by
          rwd [show c₄.nmem = upd c₂.nmem (BK + 2 * t) (c₃.nreg 216053) by grind, Machine.upd_other, hlow₂ a ha]) e₅.wb_right.2 1) c₅ e₅.wb_right rfl
      (by rw [hc₅]; simp only [Machine.upd_same]
          rwd [g₄, g₃, g₂, r3]; rfl)
      (by rwd [K3, d41]
          simp [DrvD.endPos, vtrip_fst, hx])
      (by rwd [K3, d42])
      (by rwd [K3, d43])
      (by rwd [K3, K2, d14])
      (by rwd [K3, K2, d17])
      (by rwd [K3, d02₂])
      (by rwd [K3, K2, d03])
      (by rwd [K3, d400]) (auto hex hKp 1)
    obtain ⟨c₇, k₇, e₇, hk₇, m₇, d22₇, f₇⟩ := auto DrvD.stB_exec (P := P) c₆ e₆.wb_right (by rwd [f₆.1, g₅, d22₄])
      (by rwd [f₆.1, K3, d02₂])
    have m₇' : c₇.nmem = upd (upd c₂.nmem (BK + 2 * t) (c₃.nreg 216053)) (BK + 2 * t + 1)
        (c₆.nreg 216053) := by
      grind
    have G7 : agreesOn q c₇ c₂, DrvD.Bscan q = false → q ≠ 216022 → q ≠ 216040 :=
      fun q h1 h2 h3 => by rw [auto f₇.1 q, f₆.1 q h1, auto K3 q]
    refine ⟨c₇, _, e₁ ;; e₂ ;; auto .ifLtN_true _
          (e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇), ?_, FM₁.trans (FM₂.trans (((FrameB.toM f₃).mono fun q h => bemit_app q (DrvD.bapp_of_scan q h)).trans
        ((f₄.mono fun q h => bemit_app q (DrvD.bapp_of_22 q h)).trans
        (((FrameB.toM (exec_frameB e₅ (by decide :
          wr (fun q => decide (q = 216040)) (.instr (.copyN 216040 81010)) = true))).mono
            fun q h => bemit_app q (DrvD.bapp_of_40 q h)).trans
        (((FrameB.toM f₆).mono fun q h => bemit_app q (DrvD.bapp_of_scan q h)).trans
        (f₇.mono fun q h => bemit_app q (DrvD.bapp_of_22 q h))))))), e₇.wb_right, fun a ha => ?_, ?_, ?_, ?_,
      ?_, fun _ => ?_, by omega⟩
    · grind
    · rw [m₇', auto Machine.upd_other, auto Machine.upd_other,
        auto m₂' a]
    · rwd [G7, d20']
    · rw [G7 _ (by decide) (by norm_num) (by norm_num), d21']; ring
    · omega
    · refine Gran.ChordListAt.congr hL₂ fun a h1 h2 => ?_
      rw [m₇', auto Machine.upd_other, auto Machine.upd_other]
    · refine DrvD.BktOK.snoc (hbk hKp) (fun q hq => ?_) ?_ ?_
      · rwd [m₇', Machine.upd_other, Machine.upd_other,
          m₂']
      · rw [m₇', auto Machine.upd_other, Machine.upd_same]
        omega
      · rw [m₇', show BK + (2 * t + 1) = BK + 2 * t + 1 by ring, Machine.upd_same]
        omega
