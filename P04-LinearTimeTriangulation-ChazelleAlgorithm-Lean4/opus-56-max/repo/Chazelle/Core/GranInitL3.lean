module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranInitL1

/-!
# WP-F, init part 8: the class arrays

For every region record `r < R`: `deg r`, `wt r`, the exit base `exb r = b0 + oEx + D r` and the
`D` exit slots (the exit chords of the region, then zeros) (`regLoop_exec`).
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs

@[expose] public section

variable {P : Polygon} {W D S L deg RB LB r dg w R : ℕ} {ex : List ℕ} {c₀ c : Config} {d : Dm}
  {rg : ℕ → RRec}

/-- The region data expected in memory: degree, weight, exits. -/
structure RegRec (m : ℕ → ℕ) (RB LB r dg w : ℕ) (ex : List ℕ) : Prop where
  deg : m (RB + 5 * r + 2) = dg
  wt : m (RB + 5 * r + 4) = w
  lst : ∀ t, t < dg → m (LB + m (RB + 5 * r + 3) + t) = ex.getD t 0
  len : ex.length = dg

/-- One slot (`r81 = t`, `r78` the slot base, `r79` the degree, `r80` the list base). -/
def slotBody : Stmt :=
  .instr (.addN 90082 90078 90081) ;;
    .ifLtN 90081 90079 (block [.addN 90083 90080 90081, .loadN 90084 90083,
        .storeN 90082 90084]) (block [.constN 90084 0, .storeN 90082 90084]) ;;
      .instr (.addN 90081 90081 90019)

/-- The slot loop. -/
def slotLoop : Stmt := .whileLtN 90081 90002 slotBody

/-- The slot-loop invariant. -/
structure SlotI (W D S L deg : ℕ) (ex : List ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  t_le : c.nreg 90081 ≤ D
  regs : ∀ r, r ≠ 90081 → r ≠ 90082 → r ≠ 90083 → r ≠ 90084 → c.nreg r = c₀.nreg r
  slot : ∀ u, u < c.nreg 90081 → c.nmem (S + u) = ex.getD u 0
  mem : ∀ a, (a < S ∨ S + D ≤ a) → c.nmem a = c₀.nmem a

theorem slotLoop_exec
    (hw : WordsBounded W c₀) (h81 : c₀.nreg 90081 = 0) (h02 : c₀.nreg 90002 = D)
    (h78 : c₀.nreg 90078 = S) (h79 : c₀.nreg 90079 = deg) (h80 : c₀.nreg 90080 = L)
    (h19 : c₀.nreg 90019 = 1) (hlen : ex.length = deg) (_hdeg : deg ≤ D)
    (hsrc : ∀ t, t < deg → c₀.nmem (L + t) = ex.getD t 0)
    (hdisj : ∀ t, t < deg → L + t < S ∨ S + D ≤ L + t) (hSW : S + D ≤ W) (hLW : L + deg ≤ W) :
    runs P W slotLoop c₀ (9 * D + 2) c', (∀ u, u < D → c'.nmem (S + u) = ex.getD u 0) ∧
      (∀ a, (a < S ∨ S + D ≤ a) → c'.nmem a = c₀.nmem a) ∧
      keeps c' c₀ [90081, 90082, 90083, 90084] := by
  obtain ⟨c', k, e, I', hx, hk⟩ := Exec.whileLtN_bounded (a := 90081)
    (body := slotBody) (SlotI W D S L deg ex c₀) (fun c => D - c.nreg 90081) 7 (fun _ h => h.wb)
    (fun c I ht => by
      obtain ⟨hwc, hle, hr, hs, hm⟩ := I
      rw [auto hr 90002, h02] at ht
      have c78 : c.nreg 90078 = S := by grind
      have c79 : c.nreg 90079 = deg := by
        grind
      have c80 : c.nreg 90080 = L := by grind
      have c19 : c.nreg 90019 = 1 := by
        grind
      generalize htu : c.nreg 90081 = t at ht hle hs
      have e₁ := auto Exec.addN (P := P) hwc 90082 90078 90081
      set c₁ := { c with nreg := upd c.nreg 90082 (c.nreg 90078 + c.nreg 90081) } with hc₁
      have w₁ := e₁.wb_right
      have d82 : c₁.nreg 90082 = S + t := by grind
      have d81 : c₁.nreg 90081 = t := by grind
      have d79 : c₁.nreg 90079 = deg := by grind
      have d80 : c₁.nreg 90080 = L := by grind
      have d19 : c₁.nreg 90019 = 1 := by grind
      obtain ⟨c₂, k₂, e₂, hk₂, q⟩ : runs P W (.ifLtN 90081 90079
          (block [.addN 90083 90080 90081, .loadN 90084 90083, .storeN 90082 90084])
          (block [.constN 90084 0, .storeN 90082 90084])) c₁ 4 c₂,
        (c₂.nmem = upd c.nmem (S + t) (ex.getD t 0) ∧
            keeps c₂ c₁ [90083, 90084]) := by
        by_cases hlt : t < deg
        · refine_spec_ifLtN_true
          all_goals grind
        · refine_spec_ifLtN_false_2
          all_goals grind
      obtain ⟨q2, qr⟩ := q
      have f19 : c₂.nreg 90019 = 1 := by grind
      have f81 : c₂.nreg 90081 = t := by grind
      have e₃ := auto Exec.addN (P := P) e₂.wb_right 90081 90081 90019
      refine ⟨_, _, e₁ ;; e₂ ;; e₃, ⟨e₃.wb_right, ?_, fun r a1 a2 a3 a4 => ?_,
        fun u hu => ?_, fun a ha => ?_⟩, by omega, ?_⟩
      · grind
      · config_simp
        rw [auto Machine.upd_other, qr r a3 a4, hc₁]
        simp only [upd, a2, ite_false]
        exact auto hr r
      · config_simp at hu; rw [f19, f81] at hu
        rw [q2]
        grind
      · rwd [q2, Machine.upd_other]; grind
      · config_simp; omega)
    ⟨hw, by omega, by omega, by omega, by omega⟩
  have hfull : c'.nreg 90081 = D := by
    rw [auto I'.regs 90002, h02] at hx
    have := I'.t_le; omega
  refine ⟨c', k, e, ?_, fun u hu => auto I'.slot u, I'.mem, I'.regs⟩
  omega

/-- Degree, list base, weight and exit base of region `r70` (`r71 = RB + 5 r`, `r78` its slots). -/
def regHead : Stmt := block [.addN 90074 90071 90021, .loadN 90079 90074,
  .addN 90072 90035 90070, .storeN 90072 90079, .addN 90074 90071 90020, .loadN 90080 90074,
  .addN 90074 90074 90019, .loadN 90075 90074, .addN 90072 90036 90070, .storeN 90072 90075,
  .addN 90072 90037 90070, .storeN 90072 90078, .constN 90081 0]

/-- The list base `LB + off` (or `0` for a region without exits). -/
def regL : Stmt := .ifLtN 90079 90019 (.instr (.constN 90080 0)) (.instr (.addN 90080 90080 90022))

/-- Advance to the next region. -/
def regTail : Stmt := block [.addN 90078 90078 90002, .addN 90071 90071 90076,
  .addN 90070 90070 90019]

/-- One region. -/
def regBody : Stmt := regHead ;; regL ;; slotLoop ;; regTail

/-- The region loop (`r16 = RB`, `r27` the base of the slots). -/
def regLoop : Stmt := block [.constN 90070 0, .copyN 90071 90016, .copyN 90078 90027,
  .constN 90076 5] ;; .whileLtN 90070 90012 regBody

theorem wrS_regLoop : wrS Binit regLoop = true := by decide

theorem regHead_exec (c : Config) (hw : WordsBounded W c)
 (hB : Bases c d) (h70 : c.nreg 90070 = r)
    (h71 : c.nreg 90071 = RB + 5 * r) (h78 : c.nreg 90078 = S)
    (h19 : c.nreg 90019 = 1) (h20 : c.nreg 90020 = 3) (h21 : c.nreg 90021 = 2)
    (hrec : RegRec c.nmem RB LB r dg w ex) (hr : r < d.R) (hRB : RB + 5 * r + 5 ≤ d.b0)
    (hW : d.b0 + d.oEnd ≤ W) :
    runsEq P W regHead c 13 c', c'.nreg 90079 = dg ∧
      c'.nreg 90080 = c.nmem (RB + 5 * r + 3) ∧ c'.nreg 90081 = 0 ∧
      c'.nmem = upd (upd (upd c.nmem (d.b0 + d.oDeg + r) dg) (d.b0 + d.oWt + r) w)
        (d.b0 + d.oExb + r) S ∧
      keeps c' c [90072, 90074, 90075, 90079, 90080, 90081] := by
  obtain ⟨y1⟩ := d.lay
  have v1 : upd c.nmem (d.b0 + d.oDeg + r) dg (RB + 5 * r + 3) = c.nmem (RB + 5 * r + 3) :=
    by grind
  have v2 : upd c.nmem (d.b0 + d.oDeg + r) dg (RB + 5 * r + 3 + 1) = w := by
    grind [RegRec.wt]
  exec_block
  all_goals try omega
  all_goals try (config_simp; simp only [hB.bDeg, hB.bWt, hB.bExb, h70, h71, h78, h19,
    h20, h21, hrec.deg, v1, v2]; omega)
  refine ⟨rfl, ?_, ?_, rfl, ?_, fun q a1 a2 a3 a4 a5 a6 => by
    simp [upd, a1, a2, a3, a4, a5, a6]⟩ <;> config_simp <;>
    simp only [hB.bDeg, hB.bWt, hB.bExb, h70, h71, h78, h19, h20, h21, hrec.deg, v1, v2]

/-- The region-loop invariant. -/
structure RegI (W R D RB : ℕ) (d : Dm) (rg : ℕ → RRec) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  r_le : c.nreg 90070 ≤ R
  ptr : c.nreg 90071 = RB + 5 * c.nreg 90070
  sl : c.nreg 90078 = d.b0 + d.oEx + D * c.nreg 90070
  c76 : c.nreg 90076 = 5
  regs : ∀ r, Binit r = false → c.nreg r = c₀.nreg r
  deg : ∀ x, x < c.nreg 90070 → c.nmem (d.b0 + d.oDeg + x) = (rg x).chords.length
  wt : ∀ x, x < c.nreg 90070 → c.nmem (d.b0 + d.oWt + x) = (rg x).wt
  exb : ∀ x, x < c.nreg 90070 → c.nmem (d.b0 + d.oExb + x) = d.b0 + d.oEx + D * x
  ex : ∀ x t, x < c.nreg 90070 → t < D → c.nmem (d.b0 + d.oEx + D * x + t) =
    (rg x).chords.getD t 0
  mem : ∀ a, (a < d.b0 + d.oDeg ∨ d.b0 + d.oCnt ≤ a) → c.nmem a = c₀.nmem a

set_option hygiene false

local macro "rw_q70" : tactic => `(tactic| (
    rw [q70] at hx
    rwd [qm₃, m₂, vm, qm]
    grind))

theorem regBody_exec
    (hI : RegI W R D RB d rg c₀ c) (hB : Bases c₀ d) (hR : d.R = R) (hD : d.D = D)
    (h02 : c₀.nreg 90002 = D) (h12 : c₀.nreg 90012 = R) (h22 : c₀.nreg 90022 = LB)
    (h19 : c₀.nreg 90019 = 1) (h20 : c₀.nreg 90020 = 3) (h21 : c₀.nreg 90021 = 2)
    (hrec : ∀ r, r < R → RegRec c₀.nmem RB LB r (rg r).chords.length (rg r).wt (rg r).chords)
    (hdeg : ∀ r, r < R → (rg r).chords.length ≤ D) (hRB : RB + 5 * R ≤ d.b0)
    (hL : ∀ r, r < R → 1 ≤ (rg r).chords.length →
      LB + c₀.nmem (RB + 5 * r + 3) + (rg r).chords.length ≤ d.b0)
    (hW : d.b0 + d.oEnd ≤ W) (ht : c.nreg 90070 < R) :
    ∃ c' k, Exec P W regBody c c' k ∧ RegI W R D RB d rg c₀ c' ∧ k ≤ 9 * D + 22 ∧
      c'.nreg 90070 = c.nreg 90070 + 1 := by
  obtain ⟨hw, hle, hp, hsl, h76, hr, hdg, hwt, hexb, hex, hm⟩ := hI
  obtain_y1
  rw [hR] at y1
  rw [hR, hD] at y2 y10
  generalize hrr : c.nreg 90070 = r at ht hle hp hsl hdg hwt hexb hex
  have hs := slot_le (D := D) ht (le_refl _)
  have hrc := hrec r ht
  have hLr := hL r ht
  -- the record reads are below `b0`
  have e3 : c.nmem (RB + 5 * r + 3) = c₀.nmem (RB + 5 * r + 3) := by grind
  obtain ⟨c₁, k₁, e₁, hk₁, q79, q80, q81, qm, qr⟩ := auto regHead_exec (P := P) c hw (auto hB.frame) hrr hp hsl
    _ _ _
    (show RegRec c.nmem RB LB r (rg r).chords.length (rg r).wt (rg r).chords by
      obtain ⟨a1, a2, a3, a4⟩ := hrc
      refine ⟨by grind, by grind,
        fun t ht' => ?_, a4⟩
      rw [show c.nmem (RB + 5 * r + 3) = c₀.nmem (RB + 5 * r + 3) by grind, hm _ (by left; omega)]; exact a3 t ht')
  set L' := if (rg r).chords.length = 0 then 0 else LB + c.nmem (RB + 5 * r + 3) with hL'
  have l19 : c₁.nreg 90019 = 1 := by
    grind
  have l22 : c₁.nreg 90022 = LB := by
    grind
  obtain ⟨c₁', k₁', e₁', hk₁', v80, vr, vm⟩ : runs P W regL c₁ 3 c₁',
    c₁'.nreg 90080 = L' ∧ keeps c₁' c₁ [90080] ∧ c₁'.nmem = c₁.nmem := by
    unfold regL
    by_cases h0 : (rg r).chords.length = 0
    · exact ⟨_, _, auto .ifLtN_true _ (auto Exec.constN e₁.wb_right),
        by omega, by grind, by grind, rfl⟩
    · exact ⟨_, _, auto .ifLtN_false _
        (auto Exec.addN e₁.wb_right 90080 90080 90022), by omega,
        by grind, by grind, rfl⟩
  obtain ⟨c₂, k₂, e₂, hk₂, s₂, m₂, r₂⟩ := auto slotLoop_exec (P := P)
    (S := d.b0 + d.oEx + D * r) e₁'.wb_right
    _
    _
    _
    _ v80 _ rfl (hdeg r ht)
    fun t ht' => by
      rwd [vm, hL', ite_eq_right, qm, Machine.upd_other,
        Machine.upd_other, Machine.upd_other, e3,
        hm]
      exact hrc.lst t ht'
  have w₂ := e₂.wb_right
  have g : agreesOn q c₂ c, q ≠ 90072 → q ≠ 90074 → q ≠ 90075 → q ≠ 90079 → q ≠ 90080 → q < 90081 ∨
      90084 < q := fun q a1 a2 a3 a4 a5 a6 => by
    rwd [r₂, vr q a5, qr]
  have f78 := auto g 90078
  have f71 := auto g 90071
  have f70 := auto g 90070
  have f02 := auto g 90002
  have f76 := auto g 90076
  have f19 := auto g 90019
  rw [hsl] at f78; rw [hp] at f71; rw [hrr] at f70; rwd [hr, h02] at f02
  rw [h76] at f76; rwd [hr, h19] at f19
  obtain ⟨c₃, k₃, e₃, hk₃, q⟩ : runsEq P W regTail c₂ 3 c₃,
    (c₃.nreg 90078 = d.b0 + d.oEx + D * (r + 1) ∧ c₃.nreg 90071 = RB + 5 * (r + 1) ∧
        c₃.nreg 90070 = r + 1 ∧ keeps c₃ c₂ [90078, 90071, 90070] ∧
        c₃.nmem = c₂.nmem) := by
    exec_block
    all_goals grind
  obtain ⟨q78, q71, q70, qr₃, qm₃⟩ := q
  refine ⟨c₃, _, e₁ ;; e₁' ;; e₂ ;; e₃, ⟨e₃.wb_right, by omega, by omega,
    by grind, ?_, fun q hq => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x t hx htD => ?_, fun a ha => ?_⟩, by omega, by omega⟩
  · grind
  · grind
  · rw_q70
  · rw_q70
  · rw_q70
  · rw [q70] at hx
    rw [qm₃]
    by_cases hxr : x = r
    · grind
    · have h1 : D * (x + 1) ≤ D * r := auto Nat.mul_le_mul_left
      rw [Nat.mul_succ] at h1
      rwd [m₂, vm, qm, Machine.upd_other,
        Machine.upd_other, Machine.upd_other]
      grind
  · rw [qm₃, auto m₂, vm, qm,
      auto Machine.upd_other, auto Machine.upd_other,
      auto Machine.upd_other]
    grind

theorem regLoop_exec
    (hw : WordsBounded W c₀) (hB : Bases c₀ d) (hR : d.R = R) (hD : d.D = D)
    (h02 : c₀.nreg 90002 = D) (h12 : c₀.nreg 90012 = R) (h16 : c₀.nreg 90016 = RB)
    (h22 : c₀.nreg 90022 = LB) (h27 : c₀.nreg 90027 = d.b0 + d.oEx)
    (h19 : c₀.nreg 90019 = 1) (h20 : c₀.nreg 90020 = 3) (h21 : c₀.nreg 90021 = 2)
    (hrec : ∀ r, r < R → RegRec c₀.nmem RB LB r (rg r).chords.length (rg r).wt (rg r).chords)
    (hdeg : ∀ r, r < R → (rg r).chords.length ≤ D) (hRB : RB + 5 * R ≤ d.b0)
    (hL : ∀ r, r < R → 1 ≤ (rg r).chords.length →
      LB + c₀.nmem (RB + 5 * r + 3) + (rg r).chords.length ≤ d.b0)
    (hW : d.b0 + d.oEnd ≤ W) (hW5 : 5 ≤ W) :
    runs P W regLoop c₀ ((9 * D + 24) * R + 6) c',
      (∀ x, x < R → c'.nmem (d.b0 + d.oDeg + x) = (rg x).chords.length ∧
        c'.nmem (d.b0 + d.oWt + x) = (rg x).wt ∧
        c'.nmem (d.b0 + d.oExb + x) = d.b0 + d.oEx + D * x ∧
        ∀ t, t < D → c'.nmem (d.b0 + d.oEx + D * x + t) = (rg x).chords.getD t 0) ∧
      (∀ a, (a < d.b0 + d.oDeg ∨ d.b0 + d.oCnt ≤ a) → c'.nmem a = c₀.nmem a) ∧
      FrameS Binit c₀ c' := by
  suffices hh : ∃ c' k, Exec P W regLoop c₀ c' k ∧ k ≤ (9 * D + 24) * R + 6 ∧
      (∀ x, x < R → c'.nmem (d.b0 + d.oDeg + x) = (rg x).chords.length ∧
        c'.nmem (d.b0 + d.oWt + x) = (rg x).wt ∧
        c'.nmem (d.b0 + d.oExb + x) = d.b0 + d.oEx + D * x ∧
        ∀ t, t < D → c'.nmem (d.b0 + d.oEx + D * x + t) = (rg x).chords.getD t 0) ∧
      (∀ a, (a < d.b0 + d.oDeg ∨ d.b0 + d.oCnt ≤ a) → c'.nmem a = c₀.nmem a) by
    obtain_c_9
    exact ⟨c', k, e, h1, h2, h3, exec_frameS e wrS_regLoop⟩
  obtain ⟨c₁, k₁, e₁, hk₁, q, q0⟩ : runsEq P W (block [.constN 90070 0, .copyN 90071 90016,
      .copyN 90078 90027, .constN 90076 5]) c₀ 4 c₁,
    RegI W R D RB d rg c₀ c₁ ∧
      c₁.nreg 90070 = 0 := by
    exec_block
    · omega
    · omega
    · refine ⟨rfl, ⟨by assumption, ?_, ?_, ?_, ?_, by grind, by grind, by grind,
        by grind, by grind, by grind⟩, ?_⟩
      · grind
      · grind
      · grind
      · config_simp
      all_goals grind
  obtain ⟨c', k, e, I', hx, hk⟩ := Exec.whileLtN_bounded (P := P) (a := 90070) (b := 90012)
    (body := regBody) (RegI W R D RB d rg c₀) (fun c => R - c.nreg 90070) (9 * D + 22)
    (fun _ h => h.wb)
    (fun c I ht => by
      have t : c.nreg 90070 < R := by grind [RegI.regs]
      obtain ⟨c'⟩ := auto regBody_exec (P := P)
      grind) q
  have hK' : c'.nreg 90070 = R := by
    rw [auto I'.regs 90012, h12] at hx; have := I'.r_le; omega
  refine ⟨c', _, e₁ ;; e, ?_, by grind [RegI.deg, RegI.wt, RegI.exb, RegI.ex], I'.mem⟩
  grind
