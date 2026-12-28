module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranInitL3

/-!
# WP-F, init part 9: the ring arrays

For every position `j < A` of the sequence table: `cnt j := 0`, the full ring
`nxt j = j + 1 mod A`, `prv j = j - 1 mod A`, the start edge `eg j = bB ch (edge j)` and the bit
`pz j` (`pzStmt`) (`posLoop_exec`).  The stages of one step are `posA` … `posF`.
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## Descriptors survive changes of memory above them (after `BuildRam.desc_agree`) -/

variable {m m' edge hgt : ℕ → ℕ} {B E D j Cb A Nb Pb SB AB kind e Gb Zb MD : ℕ} {M : Model}
  {d : Dm} {c₀ c : Config}

theorem hostAt_agree' {H : Host} (h : HostAt m B H)
    (hE : B + 3 * H.length + 4 ≤ E) (hm : sameBelow E m' m) : HostAt m' B H := by
  grind [HostAt]

/-- A well-formed model descriptor survives every change of memory at or above its bound. -/
theorem desc_agree' {P : Polygon}
    (hwf : ModelDescWF P E m D) (hM : ModelDescAt m D P.sheared M)
    (hm : sameBelow E m' m) : ModelDescAt m' D P.sheared M ∧ ModelDescWF P E m' D := by
  have hD := hwf.1
  have e0 := auto hm D
  rcases_hM
  · obtain ⟨hC6, hCW⟩ := hwf.2 h0
    obtain ⟨hl⟩ := hCW H C hC
    obtain ⟨hH, hP, h2⟩ := hC
    have hC' : ChainDescAt m' (D + 1) P.sheared H C :=
      ⟨by
        grind [hostAt_agree'], hP, by grind⟩
    refine ⟨auto Or.inl, hD, fun _ => ⟨hC6, fun H' C' hC'' => ?_⟩⟩
    have hHH := NFLoc.hostAt_unique hC''.1 hC'.1
    grind [ChainDescAt]
  grind [ModelDescAt, ModelDescWF]

/-! ## The stages of one position -/

/-- `cnt j := 0`, `r85 := j + 1` (`r70 = j`). -/
def posA : Stmt := block [.addN 90072 90038 90070, .constN 90073 0, .storeN 90072 90073,
  .addN 90085 90070 90019]

/-- `nxt j := j + 1 mod A`. -/
def posB : Stmt := .ifLtN 90085 90011 .skip (.instr (.constN 90085 0)) ;;
  block [.addN 90072 90039 90070, .storeN 90072 90085]

/-- `prv j := j - 1 mod A`. -/
def posC : Stmt := .ifLtN 90070 90019 (.instr (.subN 90085 90011 90019))
  (.instr (.subN 90085 90070 90019)) ;; block [.addN 90072 90040 90070, .storeN 90072 90085]

/-- The start of the arc at position `j`: `r110 = edge`, `r111 = height code`. -/
def posD : Stmt := block [.addN 90074 90017 90070, .loadN 90086 90074, .addN 90087 90086 90086,
  .addN 90087 90087 90087, .addN 90087 90087 90086, .addN 90074 90015 90087,
  .addN 90074 90074 90019, .loadN 90110 90074, .addN 90074 90074 90019, .loadN 90111 90074]

/-- `eg j := bB ch edge` (`r89 = 6`). -/
def posE : Stmt := .ifLtN 90023 90019 (.instr (.subN 90088 90110 90089))
  (.instr (.copyN 90088 90110)) ;; block [.addN 90072 90041 90070, .storeN 90072 90088]

/-- `pz j := r112`, `j := j + 1`. -/
def posF : Stmt := block [.addN 90072 90042 90070, .storeN 90072 90112, .addN 90070 90070 90019]

/-- One position. -/
def posBody : Stmt := posA ;; posB ;; posC ;; posD ;; posE ;; pzStmt ;; posF

/-- The position loop. -/
def posLoop : Stmt := block [.constN 90070 0, .constN 90089 6] ;; .whileLtN 90070 90011 posBody

/-- The registers of the position loop. -/
def Bpos (r : ℕ) : Bool := Binit r || Bpz r

attribute [grind =] Bpos

theorem wrS_posLoop : wrS Bpos posLoop = true := by decide

section stages

variable {P : Polygon} {W : ℕ}

theorem posA_exec (c : Config) (hw : WordsBounded W c) (h70 : c.nreg 90070 = j)
    (h38 : c.nreg 90038 = Cb) (h19 : c.nreg 90019 = 1) (hb : Cb + j + 1 ≤ W) :
    runsEq P W posA c 4 c', c'.nmem = upd c.nmem (Cb + j) 0 ∧
      c'.nreg 90085 = j + 1 ∧
      keeps c' c [90072, 90073, 90085] := by
  exec_block
  all_goals grind

theorem posB_exec (c : Config) (hw : WordsBounded W c) (h70 : c.nreg 90070 = j)
    (h85 : c.nreg 90085 = j + 1) (h11 : c.nreg 90011 = A) (h39 : c.nreg 90039 = Nb)
    (hb : Nb + j ≤ W) :
    runs P W posB c 5 c', c'.nmem = upd c.nmem (Nb + j) (if j + 1 < A then j + 1 else 0) ∧
      keeps c' c [90072, 90085] := by
  unfold posB
  have fin : ∀ c₁ k₁, WordsBounded W c₁ → c₁.nreg 90085 =
      (if j + 1 < A then j + 1 else 0) → c₁.nreg 90070 = j → c₁.nreg 90039 = Nb →
      c₁.nmem = c.nmem → (keeps c₁ c [90085]) → k₁ ≤ 3 →
      ∃ c' k, Exec P W (block [.addN 90072 90039 90070, .storeN 90072 90085]) c₁ c' k ∧
        k₁ + k ≤ 5 ∧ c'.nmem = upd c.nmem (Nb + j) (if j + 1 < A then j + 1 else 0) ∧
        keeps c' c [90072, 90085] := by
    intro c₁ k₁ hw₁ v85 v70 v39 vm vr hk₁
    exec_block
    all_goals grind
  by_cases hlt : j + 1 < A
  · obtain ⟨c', k, e, hk, hm, hr⟩ := auto fin c 1 hw _ h70 h39 rfl
    exact ⟨c', _, auto .ifLtN_true _ (.skip hw) ;; e, by omega, hm, hr⟩
  · have e₁ := auto Exec.constN (P := P) hw 90085 0
    obtain ⟨c', k, e, hk, hm, hr⟩ := auto fin _ 3 e₁.wb_right _
      _ _ rfl
    exact ⟨c', _, auto .ifLtN_false ;; e, by omega, hm, hr⟩

theorem posC_exec (c : Config) (hw : WordsBounded W c) (h70 : c.nreg 90070 = j)
    (h11 : c.nreg 90011 = A) (h19 : c.nreg 90019 = 1) (h40 : c.nreg 90040 = Pb)
    (hb : Pb + j ≤ W) :
    runs P W posC c 5 c', c'.nmem = upd c.nmem (Pb + j) (if 0 < j then j - 1 else A - 1) ∧
      keeps c' c [90072, 90085] := by
  unfold posC
  have fin : ∀ c₁ k₁, WordsBounded W c₁ → c₁.nreg 90085 =
      (if 0 < j then j - 1 else A - 1) → c₁.nreg 90070 = j → c₁.nreg 90040 = Pb →
      c₁.nmem = c.nmem → (keeps c₁ c [90085]) → k₁ ≤ 3 →
      ∃ c' k, Exec P W (block [.addN 90072 90040 90070, .storeN 90072 90085]) c₁ c' k ∧
        k₁ + k ≤ 5 ∧ c'.nmem = upd c.nmem (Pb + j) (if 0 < j then j - 1 else A - 1) ∧
        keeps c' c [90072, 90085] := by
    intro c₁ k₁ hw₁ v85 v70 v40 vm vr hk₁
    exec_block
    all_goals grind
  by_cases hj : j < 1
  · have e₁ := Exec.subN (P := P) hw 90085 90011 90019
    obtain ⟨c', k, e, hk, hm, hr⟩ := auto fin _ 2 e₁.wb_right
      _ _ _
      rfl
    exact ⟨c', _, auto .ifLtN_true ;; e, by omega, hm, hr⟩
  · have e₁ := Exec.subN (P := P) hw 90085 90070 90019
    obtain ⟨c', k, e, hk, hm, hr⟩ := auto fin _ 3 e₁.wb_right
      _ _ _
      rfl
    exact ⟨c', _, auto .ifLtN_false ;; e, by omega, hm, hr⟩

theorem posD_exec (c : Config) (hw : WordsBounded W c) (h70 : c.nreg 90070 = j)
    (h17 : c.nreg 90017 = SB) (h15 : c.nreg 90015 = AB) (h19 : c.nreg 90019 = 1)
    (hb1 : SB + j ≤ W) (hb2 : AB + 5 * c.nmem (SB + j) + 2 ≤ W) :
    runsEq P W posD c 10 c', c'.nreg 90110 = c.nmem (AB + 5 * c.nmem (SB + j) + 1) ∧
      c'.nreg 90111 = c.nmem (AB + 5 * c.nmem (SB + j) + 2) ∧ c'.nmem = c.nmem ∧
      keeps c' c [90074, 90086, 90087, 90110, 90111] := by
  exec_block <;> grind

theorem posE_exec (c : Config) (hw : WordsBounded W c)
    (h70 : c.nreg 90070 = j) (h23 : c.nreg 90023 = kind) (h19 : c.nreg 90019 = 1)
    (h89 : c.nreg 90089 = 6) (h110 : c.nreg 90110 = e) (h41 : c.nreg 90041 = Gb)
    (hb : Gb + j ≤ W) :
    runs P W posE c 5 c', c'.nmem = upd c.nmem (Gb + j) (bB (decide (kind = 0)) e) ∧
      keeps c' c [90072, 90088] := by
  unfold posE
  have fin : ∀ c₁ k₁, WordsBounded W c₁ → c₁.nreg 90088 =
      bB (decide (kind = 0)) e → c₁.nreg 90070 = j → c₁.nreg 90041 = Gb →
      c₁.nmem = c.nmem → (keeps c₁ c [90088]) → k₁ ≤ 3 →
      ∃ c' k, Exec P W (block [.addN 90072 90041 90070, .storeN 90072 90088]) c₁ c' k ∧
        k₁ + k ≤ 5 ∧ c'.nmem = upd c.nmem (Gb + j) (bB (decide (kind = 0)) e) ∧
        keeps c' c [90072, 90088] := by
    intro c₁ k₁ hw₁ v88 v70 v41 vm vr hk₁
    exec_block
    all_goals grind
  by_cases hk : kind < 1
  · have e₁ := Exec.subN (P := P) hw 90088 90110 90089
    obtain ⟨c', k, e', hk', hm, hr⟩ := auto fin _ 2 e₁.wb_right
      (by grind [bB]) _
      _ rfl
    exact ⟨c', _, auto .ifLtN_true ;; e', by omega, hm, hr⟩
  · have e₁ := Exec.copyN (P := P) hw 90088 90110
    obtain ⟨c', k, e', hk', hm, hr⟩ := auto fin _ 3 e₁.wb_right
      (by grind [bB]) _
      _ rfl
    exact ⟨c', _, auto .ifLtN_false ;; e', by omega, hm, hr⟩

theorem posF_exec (c : Config) (hw : WordsBounded W c) (h70 : c.nreg 90070 = j)
    (h42 : c.nreg 90042 = Zb) (h19 : c.nreg 90019 = 1) (hb : Zb + j + 1 ≤ W) :
    runsEq P W posF c 3 c', c'.nmem = upd c.nmem (Zb + j) (c.nreg 90112) ∧
      c'.nreg 90070 = j + 1 ∧ keeps c' c [90072, 90070] := by
  exec_block
  all_goals grind

end stages

/-! ## The loop -/

/-- The position-loop invariant. -/
structure PosI (W A kind : ℕ) (d : Dm) (M : Model) (Q : Polygon) (edge hgt : ℕ → ℕ)
    (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  j_le : c.nreg 90070 ≤ A
  c89 : c.nreg 90089 = 6
  regs : ∀ r, Bpos r = false → c.nreg r = c₀.nreg r
  cnt : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + d.oCnt + u) = 0
  nxt : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + d.oNxt + u) = if u + 1 < A then u + 1 else 0
  prv : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + d.oPrv + u) = if 0 < u then u - 1 else A - 1
  eg : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + d.oEg + u) = bB (decide (kind = 0)) (edge u)
  pz : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + d.oPz + u) ≤ 1 ∧
    (c.nmem (d.b0 + d.oPz + u) = 1 ↔ M.counted (edge u) ∧ M.param Q ⟨edge u, hgt u⟩ ≠ 0)
  mem : ∀ a, (a < d.b0 + d.oCnt ∨ d.b0 + d.oStk ≤ a) → c.nmem a = c₀.nmem a

/-- The facts of the environment the position loop needs. -/
structure PosEnv (P : Polygon) (W A MD SB AB : ℕ) (d : Dm) (M : Model) (edge hgt : ℕ → ℕ)
    (c₀ : Config) : Prop where
  hG : P.GoodEnv
  hW : hostWords P.n ≤ W
  hA : d.A = A
  bW : d.b0 + d.oEnd ≤ W
  bases : Bases c₀ d
  h11 : c₀.nreg 90011 = A
  h15 : c₀.nreg 90015 = AB
  h17 : c₀.nreg 90017 = SB
  h19 : c₀.nreg 90019 = 1
  h23 : c₀.nreg 90023 = c₀.nmem MD
  h50 : c₀.nreg 50000 = MD
  wf : ModelDescWF P d.b0 c₀.nmem MD
  desc : ModelDescAt c₀.nmem MD P.sheared M
  arcs : ∀ u, u < A → SB + u < d.b0 ∧ AB + 5 * c₀.nmem (SB + u) + 2 < d.b0 ∧
    c₀.nmem (AB + 5 * c₀.nmem (SB + u) + 1) = edge u ∧
    c₀.nmem (AB + 5 * c₀.nmem (SB + u) + 2) = hgt u
  edge_lt : ∀ u, u < A → edge u < M.W.n
  hgt_le : ∀ u, u < A → hgt u ≤ P.n

set_option hygiene false

local macro "rw_v70" : tactic => `(tactic| (
    rw [v70] at hu
    rw [M7]
    by_cases huj : u = j))

local macro "rwd_upd_other" : tactic => `(tactic| (
    rwd [Machine.upd_other, Machine.upd_other,
      Machine.upd_other, Machine.upd_other,
      Machine.upd_other]))

set_option maxHeartbeats 2000000 in
theorem posBody_exec {P : Polygon} {W : ℕ}
 (hE : PosEnv P W A MD SB AB d M edge hgt c₀)
    (hI : PosI W A (c₀.nmem MD) d M P.sheared edge hgt c₀ c) (ht : c.nreg 90070 < A) :
    ∃ c' k, Exec P W posBody c c' k ∧ PosI W A (c₀.nmem MD) d M P.sheared edge hgt c₀ c' ∧
      k ≤ 6050 ∧ c'.nreg 90070 = c.nreg 90070 + 1 := by
  obtain ⟨hw, hle, h89, hr, hcnt, hnxt, hprv, heg, hpz, hm⟩ := hI
  obtain_y1
  have hbW := hE.bW
  have hAd := hE.hA
  generalize hjj : c.nreg 90070 = j at ht hle hcnt hnxt hprv heg hpz
  have hB : Bases c d := auto hE.bases.frame
  have c19 : c.nreg 90019 = 1 := by grind [PosEnv.h19]
  have c11 : c.nreg 90011 = A := by grind [PosEnv.h11]
  have c23 : c.nreg 90023 = c₀.nmem MD := by grind [PosEnv.h23]
  have c50 : c.nreg 50000 = MD := by grind [PosEnv.h50]
  obtain ⟨a1, a2, a3, a4⟩ := hE.arcs j ht
  obtain ⟨c₁, k₁, e₁, hk₁, m₁, v85, r₁⟩ := auto posA_exec (P := P) c hw hjj hB.bCnt
  -- B: nxt
  obtain ⟨c₂, k₂, e₂, hk₂, m₂, r₂⟩ := auto posB_exec (P := P) (A := A) c₁ e₁.wb_right
    _ v85
    _
    (by rwd [r₁, hB.bNxt])
  -- C: prv
  have g₂ : keeps c₂ c [90072, 90073, 90085] := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, m₃, r₃⟩ := auto posC_exec (P := P) (A := A) c₂ e₂.wb_right
    (by rwd [g₂, hjj])
    _
    _
    (by rwd [g₂, hB.bPrv])
  have g₃ : keeps c₃ c [90072, 90073, 90085] := by grind
  -- D: the arc start
  have n₃ : c₃.nmem (SB + j) = c₀.nmem (SB + j) := by
    rwd [m₃, m₂, m₁, Machine.upd_other, Machine.upd_other,
      Machine.upd_other, show c.nmem (SB + j) = c₀.nmem (SB + j) by grind]
  have n₃' : sameBelow d.b0 c₃.nmem c₀.nmem := fun a ha => by
    rwd [m₃, m₂, m₁, Machine.upd_other, Machine.upd_other,
      Machine.upd_other, hm]
  obtain ⟨c₄, k₄, e₄, hk₄, v110, v111, m₄, r₄⟩ := auto posD_exec (P := P) c₃ e₃.wb_right
    (by rwd [g₃, hjj])
    (by rwd [g₃, show c.nreg 90017 = SB by grind [PosEnv.h17]])
    (by rwd [g₃, show c.nreg 90015 = AB by grind [PosEnv.h15]])
  rwd [n₃, n₃', a3] at v110
  rwd [n₃, n₃', a4] at v111
  have g₄ : agreesOn q c₄ c, q < 90110 → q ≠ 90072 → q ≠ 90073 → q ≠ 90085 → q ≠ 90074 → q ≠ 90086 →
      q ≠ 90087 := fun q b0 b1 b2 b3 b4 b5 b6 => by
    rwd [r₄, auto g₃ q]
  -- E: eg
  obtain ⟨c₅, k₅, e₅, hk₅, m₅, r₅⟩ := auto posE_exec (P := P) (kind := c₀.nmem MD) c₄ e₄.wb_right
    (by rwd [g₄, hjj])
    _
    _
    _ v110
    (by rwd [g₄, hB.bEg])
  -- the pz bit
  have hmem5 : sameBelow d.b0 c₅.nmem c₀.nmem := fun a ha => by
    rwd [m₅, Machine.upd_other, m₄, n₃' a ha]
  obtain ⟨hdesc, hwf⟩ := auto desc_agree' hE.wf hE.desc
  obtain ⟨hDW, hCW⟩ := auto NFLoc.locChainWF_of hwf _ hE.hW
  have g₅ : agreesOn q c₅ c, q < 90110 → q ≠ 90072 → q ≠ 90073 → q ≠ 90085 → q ≠ 90074 → q ≠ 90086 →
      q ≠ 90087 → q ≠ 90088 := by grind
  obtain ⟨c₆, k₆, e₆, hk₆, F₆, p1, p2⟩ := auto pz_exec hE.hG (by have := hE.hW; grind) c₅ e₅.wb_right
    _ hdesc
    (by rwd [g₅, c23, hmem5 _ (by have := hE.wf.1; omega)])
    _
    _
    _ (hE.edge_lt j ht) (hE.hgt_le j ht)
  obtain ⟨c₇, k₇, e₇, hk₇, m₇, v70, r₇⟩ := auto posF_exec (P := P) c₆ e₆.wb_right (j := j)
    _
    (by rwd [F₆.1, g₅, hB.bPz])
  rw [F₆.2.2.1] at m₇
  have M7 : c₇.nmem = upd (upd (upd (upd (upd c.nmem (d.b0 + d.oCnt + j) 0) (d.b0 + d.oNxt + j)
      (if j + 1 < A then j + 1 else 0)) (d.b0 + d.oPrv + j) (if 0 < j then j - 1 else A - 1))
      (d.b0 + d.oEg + j) (bB (decide (c₀.nmem MD = 0)) (edge j))) (d.b0 + d.oPz + j)
      (c₆.nreg 90112) := by
    grind
  refine ⟨c₇, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇,
    ⟨e₇.wb_right, by omega, ?_, fun q hq => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
      fun u hu => ?_, fun u hu => ?_, fun a ha => ?_⟩, by omega, by omega⟩
  · grind
  · simp only [Bpos, Bool.or_eq_false_iff] at hq
    have hq1 := hq.1
    simp only [Binit, decide_eq_false_iff_not] at hq1
    rwd [r₇, F₆.1 q hq.2, r₅, auto r₄ q, auto g₃ q, auto hr q]
  · rw_v70
    · subst huj
      rwd [Machine.upd_other, Machine.upd_other,
        Machine.upd_other, Machine.upd_other]
      simp
    · rwd_upd_other
      grind
  · rw_v70
    · subst huj
      rwd [Machine.upd_other, Machine.upd_other,
        Machine.upd_other]
      simp
    · rwd_upd_other
      grind
  · rw_v70
    · subst huj
      rwd [Machine.upd_other, Machine.upd_other]
      simp
    · rwd_upd_other
      grind
  · rw_v70
    · subst huj
      rwd [Machine.upd_other]
      simp
    · rwd_upd_other
      grind
  · rw_v70
    · subst huj
      simp only [Machine.upd_same]
      exact ⟨p1, p2⟩
    · rwd_upd_other
      exact auto hpz u
  · rwd [M7, Machine.upd_other, Machine.upd_other,
      Machine.upd_other, Machine.upd_other,
      Machine.upd_other]
    grind

theorem posLoop_exec {P : Polygon} {W : ℕ}
 (hw : WordsBounded W c₀) (hE : PosEnv P W A MD SB AB d M edge hgt c₀)
    (hW6 : 6 ≤ W) :
    runs P W posLoop c₀ (6052 * A + 4) c', (∀ u, u < A → c'.nmem (d.b0 + d.oCnt + u) = 0 ∧
        c'.nmem (d.b0 + d.oNxt + u) = (if u + 1 < A then u + 1 else 0) ∧
        c'.nmem (d.b0 + d.oPrv + u) = (if 0 < u then u - 1 else A - 1) ∧
        c'.nmem (d.b0 + d.oEg + u) = bB (decide (c₀.nmem MD = 0)) (edge u) ∧
        c'.nmem (d.b0 + d.oPz + u) ≤ 1 ∧
        (c'.nmem (d.b0 + d.oPz + u) = 1 ↔
          M.counted (edge u) ∧ M.param P.sheared ⟨edge u, hgt u⟩ ≠ 0)) ∧
      (∀ a, (a < d.b0 + d.oCnt ∨ d.b0 + d.oStk ≤ a) → c'.nmem a = c₀.nmem a) ∧
      FrameS Bpos c₀ c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, q, q0⟩ : runsEq P W (block [.constN 90070 0,
      .constN 90089 6]) c₀ 2 c₁,
    PosI W A (c₀.nmem MD) d M P.sheared edge hgt c₀ c₁ ∧ c₁.nreg 90070 = 0 := by
    exec_block
    · omega
    · omega
    · refine ⟨rfl, ⟨by assumption, ?_, ?_, by grind, by grind, by grind,
        by grind, by grind, by grind, by grind⟩, ?_⟩
      · grind
      · config_simp
      · grind
      all_goals grind
  obtain ⟨c', k, e, I', hx, hk⟩ := Exec.whileLtN_bounded (P := P) (a := 90070)
    (body := posBody) (PosI W A (c₀.nmem MD) d M P.sheared edge hgt c₀)
    (fun c => A - c.nreg 90070) 6050 (fun _ h => h.wb)
    (fun c I ht => by
      have t : c.nreg 90070 < A := by rw [auto I.regs 90011, hE.h11] at ht; omega
      obtain ⟨c'⟩ := auto posBody_exec
      grind) q
  have hK' : c'.nreg 90070 = A := by
    rw [auto I'.regs 90011, hE.h11] at hx; have := I'.j_le; omega
  refine ⟨c', _, e₁ ;; e, ?_, fun u hu => by grind [PosI.cnt, PosI.nxt, PosI.prv, PosI.eg, PosI.pz],
    I'.mem, exec_frameS (e₁ ;; e) wrS_posLoop⟩
  omega
