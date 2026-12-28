module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Ram10

/-!
# WP-J, part 19: one level of the merge tree

`levelS sM`: set up the pair loop (target `γ₀ + 1`, or the final granularity `Gλ` when at most two
nodes are left), merge neighbours (`pairL`), carry an odd last node (`carryS`), and write the
array of the next level (`rbS`).  `level_exec`: the next level `pairUp ns t` is held at a fresh
array, everything below the entry allocator is kept, the cost is at most `lvCost`.

Registers: `160066` the level base, `160014` its count, `160033` its granularity bound `γ₀`,
`160034` the target, `160032` the final granularity `Gλ`.
-/

namespace Chazelle.Core.L41

open Machine Machine.Stmt Programs Finset

@[expose] public section

variable {c : Config} {B j γ₀ A0 hp hX Gl : ℕ}

/-- The start of a level. -/
def lvInit : Stmt := block [.constN 160062 0, .constN 160064 0, .copyN 160065 160066,
  .subN 160067 160014 160024, .addN 160034 160033 160024]

/-- The target: the final granularity when at most two nodes are left. -/
def tgtS : Stmt := .ifLtN 160014 160083 (block [.copyN 160034 160032]) .skip

/-- The end of a level. -/
def lvFin : Stmt := block [.copyN 160066 160094, .copyN 160014 160064, .copyN 160033 160034]

/-- **One level of the merge tree.** -/
def levelS (sM : Stmt) : Stmt :=
  lvInit ;; tgtS ;; pairL sM ;; carryS ;; rbS ;; lvFin

/-- The target of a level of `j` nodes. -/
def lvTgt (Gl j γ₀ : ℕ) : ℕ := if j < 3 then Gl else γ₀ + 1

/-- The cost bound of a level. -/
def lvCost (κ F G H : ℕ → ℕ) (ns : List Shp) (γ₀ : ℕ) : ℕ :=
  (∑ q ∈ range (ns.length / 2), (pairCost κ F G H ns γ₀ q + 331)) +
    13 * ((ns.length + 1) / 2) + 40

/-- The registers of band `bL41` written by a level. -/
def LvRG (r : ℕ) : Prop :=
  PairRG r ∨ RbRG r ∨ r = 160066 ∨ r = 160014 ∨ r = 160033 ∨ r = 160034 ∨ r = 160067

attribute [grind =] lvTgt LvRG

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

theorem lvInit_exec
    (h66 : c.nreg 160066 = B) (h14 : c.nreg 160014 = j) (h33 : c.nreg 160033 = γ₀)
    (h24 : c.nreg 160024 = 1) (hW : γ₀ + 1 ≤ W) :
    runsEq P W lvInit c 5 c', WordsBounded W c' ∧
      c'.nreg 160062 = 0 ∧ c'.nreg 160064 = 0 ∧ c'.nreg 160065 = B ∧ c'.nreg 160067 = j - 1 ∧
      c'.nreg 160034 = γ₀ + 1 ∧
      keeps c' c [160062, 160064, 160065, 160067, 160034] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals grind

theorem tgtS_exec :
    runs P W tgtS c 2 c', WordsBounded W c' ∧
      c'.nreg 160034 = (if c.nreg 160014 < c.nreg 160083 then c.nreg 160032 else c.nreg 160034) ∧
      keeps c' c [160034] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  by_cases h : c.nreg 160014 < c.nreg 160083
  · obtain ⟨c', k, e, hk, hw', h34, fr, hm, hrr, hrm, ho⟩ : runsEq P W (block [.copyN 160034 160032]) c 1 c',
    WordsBounded W c' ∧
        c'.nreg 160034 = c.nreg 160032 ∧ keeps c' c [160034] ∧
        c'.nmem = c.nmem ∧ sameRest c' c := by
      exec_block
      grind
    exact ⟨c', k + 1, .ifLtN_true h e, by omega, hw', by grind, fr, hm, hrr,
      hrm, ho⟩
  · exact ⟨c, 2, .ifLtN_false h (.skip hw), le_rfl, hw, by grind, by omega, rfl,
      rfl, rfl, rfl⟩

theorem lvFin_exec :
    runsEq P W lvFin c 3 c', WordsBounded W c' ∧
      c'.nreg 160066 = c.nreg 160094 ∧ c'.nreg 160014 = c.nreg 160064 ∧
      c'.nreg 160033 = c.nreg 160034 ∧
      keeps c' c [160066, 160014, 160033] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  grind [WordsBounded]

end

set_option hygiene false

local macro "rw_auto_4" : tactic => `(tactic| (
    rw [auto fr43 _ (not_pairRG (by omega)),
      auto s3r _ (bandOK_l41 (by omega) (by omega)) (not_pairRG (by omega)),
      auto r2]; omega))

set_option maxHeartbeats 16000000 in
/-- **One level of the merge tree on the RAM.** -/
theorem level_exec (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hWn : P.n + 3 ≤ W)
    {sM : Stmt} {κ F G H : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
    (hMM : MergeMeets sM κ F G H X Ok) (hXc : X.CapLocal)
    (hOk : ∀ C : Chain, C.P = P.sheared → Ok P C.model)
 (hw : WordsBounded W c) {ns : List Shp}
    (hj : 2 ≤ ns.length)
    (hA : c.nreg ALLOC = A0) (h66 : c.nreg 160066 = B) (h14 : c.nreg 160014 = ns.length)
    (h33 : c.nreg 160033 = γ₀) (h32 : c.nreg 160032 = Gl) (h00 : c.nreg 160000 = hX)
    (h24 : c.nreg 160024 = 1) (h80 : c.nreg 160080 = 2) (h81 : c.nreg 160081 = 5)
    (h83 : c.nreg 160083 = 3) (h84 : c.nreg 160084 = 4)
    (hL : LevelAt P c.nmem A0 B hp ns) (hc : Consec ns) (hB : B + 2 * ns.length ≤ A0)
    (hγ : ∀ k, k < ns.length → (nd ns k).2.2 ≤ γ₀)
    (hγ1 : ∀ k, k < ns.length → 1 ≤ (nd ns k).2.2)
    (hXh : X.holds P c.nmem hX A0) (hcap : γ₀ + fuseLoss ≤ X.cap P c.nmem hX)
    (htg : γ₀ + fuseLoss ≤ lvTgt Gl ns.length γ₀) (hγW : γ₀ + 1 ≤ W)
    (hbud : A0 + lvCost κ F G H ns γ₀ ≤ W) :
    ∃ c' k, Exec P W (levelS sM) c c' k ∧ k ≤ lvCost κ F G H ns γ₀ ∧ WordsBounded W c' ∧
      A0 ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ A0 + k ∧
      c'.nreg 160014 = (pairUp ns (lvTgt Gl ns.length γ₀)).length ∧
      c'.nreg 160033 = lvTgt Gl ns.length γ₀ ∧
      (∃ B', c'.nreg 160066 = B' ∧
        B' + 2 * (pairUp ns (lvTgt Gl ns.length γ₀)).length ≤ c'.nreg ALLOC ∧
        LevelAt P c'.nmem (c'.nreg ALLOC) B' hp (pairUp ns (lvTgt Gl ns.length γ₀))) ∧
      sameBelow A0 c'.nmem c.nmem ∧ sameBelow A0 c'.rmem c.rmem ∧
      c'.output = c.output ∧
      (agreesOn r c' c, bandOf r ∉ mergeBands ∪ oracleBands → ¬ LvRG r → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ mergeBands ∪ oracleBands → ¬ LvRG r → c'.rreg r = c.rreg r) ∧
      X.holds P c'.nmem hX (c'.nreg ALLOC) ∧ X.cap P c'.nmem hX = X.cap P c.nmem hX := by
  have_hAl
  simp only [lvCost] at hbud ⊢
  set t := lvTgt Gl ns.length γ₀ with htdef
  have hlen' := pairUp_length ns t
  -- 1. init
  obtain ⟨c1, k1, e1, hk1, hw1, i62⟩ :=
    auto lvInit_exec (P := P)
  obtain ⟨c2, k2, e2, hk2, hw2, t34⟩ := tgtS_exec (P := P) hw1
  have t34' : c2.nreg 160034 = t := by
    grind
  have r2 : keeps c2 c [160034, 160062, 160064, 160065, 160067] := by grind
  have m2 : c2.nmem = c.nmem := by grind
  have hA2 : c2.nreg ALLOC = A0 := by
    grind
  -- 3. the pair loop
  have hbud' : A0 + ∑ q ∈ range (ns.length / 2), (pairCost κ F G H ns γ₀ q + 8) ≤ W := by
    have : ∑ q ∈ range (ns.length / 2), (pairCost κ F G H ns γ₀ q + 8) ≤
        ∑ q ∈ range (ns.length / 2), (pairCost κ F G H ns γ₀ q + 331) :=
      auto Finset.sum_le_sum
    omega
  obtain ⟨c3, k3, e3, hk3, hψ3, hst⟩ := auto pairL_exec hG hWh hWn hMM hXc hOk hw2
    (hp := hp) (hX := hX) _ hA2
    _ _
    _ _
    _ t34'
    _
    _
    _
    _
    _
    _
    _ hc hB hγ hγ1 _ _ htg
    hbud'
  have hst' := hst
  obtain ⟨-, -, -, -, s3A0, s3A1, s3m, s3rm, s3o, s3r, s3rr, s3X, s3cap, -⟩ := hst'
  -- 4. the carry
  obtain ⟨c4, k4, e4, hk4, hw4, a41, a42, a43, m43, rm43, o43, rr43, fr43, c64, ee, hcell, h63,
      hee0⟩ :=
    carryS_exec (hj := by omega) hst
      (by grind)
      (by grind)
      (by grind)
      (by grind) hB (by omega)
  -- 5. the rebuild
  set B' := c4.nreg ALLOC with hB'
  have c4_24 : c4.nreg 160024 = 1 := by
    rw_auto_4
  have c4_80 : c4.nreg 160080 = 2 := by
    rw_auto_4
  obtain ⟨c5, k5, e5, hk5, hw5, a5, a5k, b94, hent, hout, fr54, hrr54⟩ :=
    auto rbS_exec (P := P) hw4 rfl c64 c4_24 c4_80
      (fun h => h63) (fun q hq => (hcell q hq).1) fun q hq h1 => (hcell q hq).2.1 h1
  have hLv :=
    levelAt_of_cells hcell hent fun a ha => hout a (Or.inl ha)
  -- 6. the end
  obtain ⟨c6, k6, e6, hk6, hw6, f66, f14, f33, fr65, hm65⟩ :=
    lvFin_exec (P := P) hw5
  have hA6 : c6.nreg ALLOC = B' + 2 * (pairUp ns t).length := by
    rw [auto fr65]; omega
  have mem64 : sameBelow B' c6.nmem c4.nmem := fun a ha => by
    grind
  have f33' : c6.nreg 160033 = t := by
    rw [f33, auto fr54,
      auto fr43 _ (not_pairRG (by omega)),
      auto s3r _ (bandOK_l41 (by omega) (by omega)) (not_pairRG (by omega))]
    omega
  refine ⟨c6, k1 + (k2 + (k3 + (k4 + (k5 + k6)))),
    e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6, ?_, hw6, by omega, by omega,
    by rw [f14, auto fr54, c64],
    f33',
    by grind,
    fun a ha => ?_, fun a ha => ?_, by grind,
    fun r h1 h2 h3 => ?_, fun r h1 h2 => ?_, ?_, ?_⟩
  · omega
  · rwd [mem64, m43, s3m a ha, m2]
  · grind
  · grind
  · grind
  · refine X.mono _ _ _ _ _ (by omega)
      (X.local_ _ _ _ _ _ ?_ s3X)
    grind
  · rw [hXc _ _ _ _ _ (fun a ha => by grind) s3X, s3cap, m2]
