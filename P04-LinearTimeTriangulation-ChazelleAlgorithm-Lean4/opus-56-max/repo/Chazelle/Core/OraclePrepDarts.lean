module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepPlanar

/-!
# Lemma 3.6 (WP-H), preprocessing part 20: the darts of the book

For a book `⟨N, I, O⟩` with its chords `L = I ++ O` in two arrays, the edge `e` has ends
`eU e`, `eV e` and kind `eKind e` (`0` spine, `1` inner, `2` outer); its darts `2 e` and
`2 e + 1` have the tails `eU e`, `eV e` and the keys `dKey0`, `dKey1` (`view_even`,
`view_odd`).  `edgeS`: the ends and the kind of the edge in `60030` (`edgeS_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleBook OracleBook.BookData

@[expose] public section

variable {j e W N nI CH1 CH2 k u v kd base VT E lo r d : ℕ} {P : Polygon} {c c' : Config}
  {L : List (ℕ × ℕ)}

/-- The first end of edge `e`. -/
def eU (N : ℕ) (L : List (ℕ × ℕ)) (e : ℕ) : ℕ := if e < N then e else (L.getD (e - N) (0, 0)).1

/-- The second end of edge `e`. -/
def eV (N : ℕ) (L : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  if e < N then (if e + 1 < N then e + 1 else 0) else (L.getD (e - N) (0, 0)).2

/-- The kind of edge `e`. -/
def eKind (N nI e : ℕ) : ℕ := if e < N then 0 else if e - N < nI then 1 else 2

/-- The key of the dart `2 e`. -/
def dKey0 (N k u v : ℕ) : ℕ := if k = 0 then 0 else if k = 1 then v - u else 2 * N - 2 - (v - u)

/-- The key of the dart `2 e + 1`. -/
def dKey1 (N k u v : ℕ) : ℕ :=
  if k = 0 then N - 1 else if k = 1 then N - v + u else N - 2 + (v - u)

attribute [grind =] eKind dKey0 dKey1

theorem getD_O {B : BookData} (hj : B.I.length ≤ j) :
    B.O.getD (j - B.I.length) (0, 0) = (B.I ++ B.O).getD j (0, 0) :=
  by grind

/-- **The even dart of an edge.** -/
theorem view_even (B : BookData) (_he : e < B.E) :
    View.tail B.N (B.view (2 * e)) = eU B.N (B.I ++ B.O) e ∧
      View.key B.N (B.view (2 * e)) =
        dKey0 B.N (eKind B.N B.I.length e) (eU B.N (B.I ++ B.O) e) (eV B.N (B.I ++ B.O) e) := by
  have h2 : 2 * e / 2 = e := by omega
  grind [view, eV, View.key, eU, View.tail]

/-- **The odd dart of an edge.** -/
theorem view_odd (B : BookData) (hV : B.Valid) (he : e < B.E) :
    View.tail B.N (B.view (2 * e + 1)) = eV B.N (B.I ++ B.O) e ∧
      View.key B.N (B.view (2 * e + 1)) =
        dKey1 B.N (eKind B.N B.I.length e) (eU B.N (B.I ++ B.O) e) (eV B.N (B.I ++ B.O) e) := by
  unfold view
  rw [show (2 * e + 1) / 2 = e by omega]
  by_cases a : e < B.N
  · rwd [ite_eq_left a, ite_eq_right]
    refine ⟨?_, ?_⟩
    · simp only [View.tail, eV, ite_eq_left a]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show e + 1 = B.N by omega, Nat.mod_self]
    · simp [View.key, eKind, dKey1, a]
  · rw [ite_eq_right a]
    by_cases b : e < B.N + B.I.length
    · grind [eV, View.key, eU, View.tail]
    · rwd [ite_eq_right b, ite_eq_right, show e - B.N - B.I.length = (e - B.N) - B.I.length by omega,
        getD_O]
      simp only [View.tail, View.key, eU, eV, eKind, dKey1, ite_eq_right a,
        ite_eq_right (by omega)]
      refine ⟨trivial, ?_⟩
      -- the outer chords have increasing ends
      obtain ⟨h1, -⟩ := hV.2.2.2.2.1 _ (show (B.I ++ B.O).getD (e - B.N) (0, 0) ∈ B.O by
          grind [E])
      grind

/-! ## The ends of an edge on the RAM -/

/-- The ends (`60031`, `60032`) and the kind (`60033`) of the edge in `60030`. -/
def edgeS : Stmt :=
  .ifLtN 60030 60034
    (block [.copyN 60031 60030, .addN 60032 60030 120011] ;;
      .ifLtN 60032 60034 .skip (.instr (.constN 60032 0)) ;; .instr (.constN 60033 0))
    (block [.subN 60035 60030 60034, .addN 60036 60001 60035, .loadN 60031 60036,
        .addN 60036 60002 60035, .loadN 60032 60036] ;;
      .ifLtN 60035 60008 (.instr (.constN 60033 1)) (.instr (.constN 60033 2)))

/-- The registers written by `edgeS`. -/
def BEd (r : ℕ) : Bool := decide ((60031 ≤ r ∧ r ≤ 60033) ∨ r = 60035 ∨ r = 60036)

attribute [grind =] BEd

section
variable (hw : WordsBounded W c)
include hw

theorem edgeS_exec
    (hN : c.nreg 60034 = N) (hI : c.nreg 60008 = nI) (h1 : c.nreg 60001 = CH1)
    (h2 : c.nreg 60002 = CH2) (hone : c.nreg 120011 = 1) (he : c.nreg 60030 = e)
    (heL : e < N + L.length) (hP : PairsAt c.nmem CH1 CH2 L) (hW1 : CH1 + L.length ≤ W)
    (hW2 : CH2 + L.length ≤ W) (hNW : N + 2 ≤ W) :
    runs P W edgeS c 12 c', FrameB BEd c c' ∧ c'.nreg 60031 = eU N L e ∧
      c'.nreg 60032 = eV N L e ∧ c'.nreg 60033 = eKind N nI e := by
  suffices H : ∃ c' k, Exec P W edgeS c c' k ∧ k ≤ 12 ∧ c'.nreg 60031 = eU N L e ∧
      c'.nreg 60032 = eV N L e ∧ c'.nreg 60033 = eKind N nI e by
    obtain ⟨c', k, ex, hk, a, b, d⟩ := H
    exact ⟨c', k, ex, hk, auto exec_frameB, a, b, d⟩
  unfold edgeS eU eV eKind
  by_cases hs : e < N
  · refine_spec_ifLtN_true_6
    · grind
    · refine spec_seq ?_
      by_cases h' : e + 1 < N
      · refine spec_ifLtN_true (by grind) (spec_skip ‹_› ?_)
        refine auto spec_instr (auto Exec.constN ‹_›) <;>
          config_simp <;> grind
      · refine spec_ifLtN_false (by grind)
          (spec_instr (Exec.constN ‹_› _ 0 (Nat.zero_le _)) fun _ => ?_)
        refine auto spec_instr (auto Exec.constN ‹_›) <;>
          config_simp <;> grind
  · refine spec_ifLtN_false (by omega) ?_
    obtain ⟨p1⟩ := auto hP (e - N)
    refine spec_seq ?_
    exec_block
    · grind
    · grind
    · by_cases h' : e - N < nI
      · refine auto spec_ifLtN_true _
          (auto spec_instr (auto Exec.constN ‹_›)) <;>
          config_simp <;> grind
      · refine auto spec_ifLtN_false _
          (auto spec_instr (auto Exec.constN ‹_›)) <;>
          config_simp <;> grind

/-! ## The values of the darts -/

/-- The address and the value of the dart array `k` (`0, 1`: vertices, `2, 3`: keys, `4, 5`:
opposite darts; even `k`: dart `2 e`, odd `k`: dart `2 e + 1`). -/
def dvS : ℕ → Stmt
  | 0 => block [.addN 60040 60030 60030, .addN 60040 60040 60050, .copyN 60041 60031]
  | 1 => block [.addN 60040 60030 60030, .addN 60040 60040 60050, .addN 60040 60040 120011,
      .copyN 60041 60032]
  | 2 => block [.addN 60040 60030 60030, .addN 60040 60040 60051, .subN 60042 60032 60031] ;;
      .ifLtN 60033 120011 (.instr (.constN 60041 0))
        (.ifLtN 60033 120048 (.instr (.copyN 60041 60042))
          (block [.addN 60041 60034 60034, .subN 60041 60041 120048, .subN 60041 60041 60042]))
  | 3 => block [.addN 60040 60030 60030, .addN 60040 60040 60051, .addN 60040 60040 120011,
        .subN 60042 60032 60031] ;;
      .ifLtN 60033 120011 (.instr (.subN 60041 60034 120011))
        (.ifLtN 60033 120048 (block [.subN 60041 60034 60032, .addN 60041 60041 60031])
          (block [.subN 60041 60034 120048, .addN 60041 60041 60042]))
  | 4 => block [.addN 60040 60030 60030, .addN 60040 60040 60052, .addN 60041 60030 60030,
      .addN 60041 60041 120011]
  | _ => block [.addN 60040 60030 60030, .addN 60040 60040 60052, .addN 60040 60040 120011,
      .addN 60041 60030 60030]

/-- The base register of the dart array `k`. -/
def dBase (k : ℕ) : ℕ := if k < 2 then 60050 else if k < 4 then 60051 else 60052

/-- The value of the dart array `k`. -/
def dVal (k N e u v kd : ℕ) : ℕ :=
  if k = 0 then u else if k = 1 then v else if k = 2 then dKey0 N kd u v
  else if k = 3 then dKey1 N kd u v else if k = 4 then 2 * e + 1 else 2 * e

/-- The registers written by `dvS`. -/
def BDV (r : ℕ) : Bool := decide (60040 ≤ r ∧ r ≤ 60042)

attribute [grind =] dBase dVal BDV

theorem dvS_exec (hk : k < 6)
 (hb : c.nreg (dBase k) = base) (he : c.nreg 60030 = e)
    (hu : c.nreg 60031 = u) (hv : c.nreg 60032 = v) (hkd : c.nreg 60033 = kd) (hkd2 : kd ≤ 2)
    (hN : c.nreg 60034 = N) (h1 : c.nreg 120011 = 1) (h2 : c.nreg 120048 = 2) (huN : u ≤ N)
    (hvN : v ≤ N) (hNW : 2 * N + 2 ≤ W) (hbW : base + 2 * e + 2 ≤ W) :
    runs P W (dvS k) c 12 c', FrameB BDV c c' ∧
      c'.nreg 60040 = base + 2 * e + k % 2 ∧ c'.nreg 60041 = dVal k N e u v kd := by
  suffices H : ∃ c' kk, Exec P W (dvS k) c c' kk ∧ kk ≤ 12 ∧
      c'.nreg 60040 = base + 2 * e + k % 2 ∧ c'.nreg 60041 = dVal k N e u v kd by
    obtain ⟨c', kk, ex, hkk, a, b⟩ := H
    exact ⟨c', kk, ex, hkk, exec_frameB ex (by interval_cases k <;> decide), a, b⟩
  interval_cases k <;> simp only [dBase] at hb <;> norm_num at hb <;> unfold dvS dVal
  · exec_block
    all_goals grind
  · exec_block
    all_goals grind
  · refine spec_seq ?_
    exec_block
    · omega
    · grind
    · simp only [dKey0]
      by_cases a0 : kd = 0
      · refine auto spec_ifLtN_true _
          (auto spec_instr (Exec.constN ‹_› _ _ (Nat.zero_le _)))
        all_goals grind
      · refine spec_ifLtN_false (by grind) ?_
        by_cases a1 : kd = 1
        · refine auto spec_ifLtN_true _
            (auto spec_instr (Exec.copyN ‹_› _ _))
          all_goals grind
        · refine_spec_ifLtN_false
          all_goals grind
  · refine spec_seq ?_
    exec_block
    · omega
    · grind
    · grind
    · simp only [dKey1]
      by_cases a0 : kd = 0
      · refine auto spec_ifLtN_true _
          (auto spec_instr (Exec.subN ‹_› _ _ _))
        all_goals grind
      · refine spec_ifLtN_false (by grind) ?_
        by_cases a1 : kd = 1
        · refine_spec_ifLtN_true_3
          all_goals grind
        · refine_spec_ifLtN_false
          all_goals grind
  · exec_block
    all_goals grind
  · exec_block
    all_goals grind

end

/-! ## One pass over the edges -/

/-- The environment of the passes. -/
structure DartEnv (N nI CH1 CH2 VT E lo : ℕ) (L : List (ℕ × ℕ)) (c : Config) : Prop where
  rN : c.nreg 60034 = N
  rI : c.nreg 60008 = nI
  r1 : c.nreg 60001 = CH1
  r2 : c.nreg 60002 = CH2
  one : c.nreg 120011 = 1
  two : c.nreg 120048 = 2
  rV : c.nreg 60050 = VT
  rK : c.nreg 60051 = VT + 2 * E
  rO : c.nreg 60052 = VT + 4 * E
  rE : c.nreg 60037 = E
  pairs : PairsAt c.nmem CH1 CH2 L
  hE : E = N + L.length
  hC1 : CH1 + L.length ≤ lo
  hC2 : CH2 + L.length ≤ lo
  hlo : lo ≤ VT
  ends : ∀ t, t < L.length → (L.getD t (0, 0)).1 ≤ N ∧ (L.getD t (0, 0)).2 ≤ N
  hI : nI ≤ L.length

/-- The registers the passes keep. -/
def DKeep (r : ℕ) : Bool :=
  decide (r = 60034) || decide (r = 60008) || decide (r = 60001) || decide (r = 60002) ||
    decide (r = 120011) || decide (r = 120048) || decide (60050 ≤ r ∧ r ≤ 60052) ||
    decide (r = 60037)

attribute [grind =] DKeep

theorem DartEnv.stable
    (h : DartEnv N nI CH1 CH2 VT E lo L c) (hr : agreesOn r c' c, DKeep r = true)
    (hm : sameBelow lo c'.nmem c.nmem) : DartEnv N nI CH1 CH2 VT E lo L c' where
  rN := by grind [rN]
  rI := by grind [rI]
  r1 := by grind [r1]
  r2 := by grind [r2]
  one := by grind [one]
  two := by grind [two]
  rV := by grind [rV]
  rK := by grind [rK]
  rO := by grind [rO]
  rE := by grind [rE]
  pairs := PairsAt.congr h.pairs fun t ht => ⟨hm _ (by have := h.hC1; omega),
    hm _ (by have := h.hC2; omega)⟩
  hE := h.hE
  hC1 := h.hC1
  hC2 := h.hC2
  hlo := h.hlo
  ends := h.ends
  hI := h.hI

theorem DKeep_B (h : DKeep r = true) : (BEd r || BDV r) = false ∧ r ≠ 60030 := by
  grind

/-- One pass: the dart array `k` over the edges. -/
def passS (k : ℕ) : Stmt := scatS 60030 60037 120011 60040 60041 (edgeS ;; dvS k)

/-- The base of the dart array `k`. -/
def dBaseV (VT E k : ℕ) : ℕ := if k < 2 then VT else if k < 4 then VT + 2 * E else VT + 4 * E

attribute [grind =] dBaseV

section
variable (hw : WordsBounded W c)
include hw

theorem passS_exec (hk : k < 6)
 (h : DartEnv N nI CH1 CH2 VT E lo L c)
    (hNW : 2 * N + 2 ≤ W) (hVW : VT + 6 * E + 2 ≤ W) :
    runs P W (passS k) c (E * 40 + 3) c',
      (agreesOn r c' c, BEd r = false → BDV r = false → r ≠ 60030) ∧
      (∀ r, BEd r = false → BDV r = false → c'.rreg r = c.rreg r) ∧
      c'.nmem = scat c.nmem (fun e => dBaseV VT E k + 2 * e + k % 2)
        (fun e => dVal k N e (eU N L e) (eV N L e) (eKind N nI e)) E ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧ DartEnv N nI CH1 CH2 VT E lo L c' := by
  obtain ⟨c', kk, ex, hkk, r', rr', mm, rm, o, J', -⟩ := auto scatS_exec (P := P)
    (ri := 60030) (ra := 60040) (rv := 60041)
    (body := edgeS ;; dvS k) (B := fun r => BEd r || BDV r) _ _
    _ _ _ (DartEnv N nI CH1 CH2 VT E lo L) lo
    (by grind [DartEnv.stable, DKeep_B]) (κ := 36) (fun e => dBaseV VT E k + 2 * e + k % 2)
    (fun e => dVal k N e (eU N L e) (eV N L e) (eKind N nI e))
    (fun i _ => by
      have := h.hlo; grind)
    (fun i d hi hJ hwd hri => by
      obtain ⟨d₁, k₁, e₁, hk₁, f₁, v1, v2, v3⟩ := edgeS_exec hwd hJ.rN hJ.rI hJ.r1 hJ.r2 hJ.one hri
        (by grind [DartEnv.hE]) hJ.pairs (by have := hJ.hC1; have := hJ.hlo; omega)
        (by have := hJ.hC2; have := hJ.hlo; omega) (by omega)
      have hJ₁ := auto hJ.stable (show ∀ r, DKeep r = true → d₁.nreg r = d.nreg r by grind)
      have huN : eU N L i ≤ N := by
        unfold eU; split_ifs with a
        · omega
        · exact (hJ.ends _ (by grind [DartEnv.hE])).1
      obtain ⟨d₂, k₂, e₂, hk₂⟩ := dvS_exec (e := i) e₁.wb_right hk (show d₁.nreg (dBase k) = dBaseV VT E k by
          grind [DartEnv.rK, DartEnv.rO, DartEnv.rV])
        (by grind) v1 v2 v3 (by grind) hJ₁.rN hJ₁.one hJ₁.two huN (by grind [DartEnv.ends, eV, eU]) hNW
        (by grind)
      have ex : Exec P W (edgeS ;; dvS k) d d₂ _ := e₁ ;; e₂
      grind)
    hw h h.rE h.one
  exact by grind [passS]

/-! ## The six passes -/

/-- The first `j` passes. -/
def passesS : ℕ → Stmt
  | 0 => .skip
  | j + 1 => passesS j ;; passS j

/-- The dart arrays `k < j` are written. -/
def DArr (N nI VT E : ℕ) (L : List (ℕ × ℕ)) (j : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ k, k < j → ∀ e, e < E →
    m (dBaseV VT E k + 2 * e + k % 2) = dVal k N e (eU N L e) (eV N L e) (eKind N nI e)

/-- **The passes.** -/
theorem passesS_exec
    (hj : j ≤ 6)
    (h : DartEnv N nI CH1 CH2 VT E lo L c) (hNW : 2 * N + 2 ≤ W) (hVW : VT + 6 * E + 2 ≤ W) :
    runs P W (passesS j) c (j * (E * 40 + 3)) c',
      (agreesOn r c' c, BEd r = false → BDV r = false → r ≠ 60030) ∧
      (∀ r, BEd r = false → BDV r = false → c'.rreg r = c.rreg r) ∧
      DArr N nI VT E L j c'.nmem ∧ (∀ a, (a < VT ∨ VT + 6 * E ≤ a) → c'.nmem a = c.nmem a) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧ DartEnv N nI CH1 CH2 VT E lo L c' := by
  induction j with
  | zero =>
    exact ⟨c, 0, .skip hw, by omega, by omega, by grind,
      fun k hk => by omega, by omega, rfl, rfl, h⟩
  | succ j ih =>
    obtain ⟨c₁, k₁, e₁, hk₁, r₁, rr₁, D₁, m₁, rm₁, o₁, J₁⟩ := auto ih
    obtain ⟨c₂, k₂, e₂, hk₂, r₂, rr₂, m₂, rm₂, o₂, J₂⟩ :=
      passS_exec e₁.wb_right (k := j) (by omega) J₁ hNW hVW
    refine ⟨c₂, _, e₁ ;; e₂, by grind,
      by grind,
      by grind, ?_, ?_, rm₂.trans rm₁, o₂.trans o₁, J₂⟩
    · intro k hk e he
      rw [m₂]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [auto scat_other]
        exact D₁ k hk e he
      · exact auto scat_at
    · intro a ha
      rw [m₂, auto scat_other]
      grind

end

/-- **The dart arrays**: the tails at `VT`, the keys at `VT + 2 E`, the opposite darts at
`VT + 4 E`. -/
theorem darts_of (B : BookData) (hV : B.Valid) {m : ℕ → ℕ}
    (h : DArr B.N B.I.length VT B.E (B.I ++ B.O) 6 m) (hd : d < 2 * B.E) :
    m (VT + d) = View.tail B.N (B.view d) ∧ m (VT + 2 * B.E + d) = View.key B.N (B.view d) ∧
      m (VT + 4 * B.E + d) = oppN d := by
  have he : d / 2 < B.E := by omega
  rcases Nat.mod_two_eq_zero_or_one d with h2 | h2
  · obtain ⟨a⟩ := view_even B he
    have x0 := auto h 0
    have x2 := auto h 2
    have x4 := auto h 4
    grind
  · obtain ⟨a⟩ := view_odd B hV he
    have x1 := auto h 1
    have x3 := auto h 3
    have x5 := auto h 5
    grind
