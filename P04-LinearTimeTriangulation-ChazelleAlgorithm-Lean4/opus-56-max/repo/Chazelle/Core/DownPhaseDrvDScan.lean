module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvDProg
public import Chazelle.Core.DownPhaseDrvDLoc
public import Chazelle.Core.DownPhaseDrvRLib

/-!
# Down-phase restoration rounds (D8), part 5: the arc scan on the RAM

`scanS` visits the arcs `j` of region `r` (its arc list at `lp`, arc records at `AB`), decides
`t₁ = [key s_j ≤ key x]` and `t₂ = [key x ≤ key e_j]` for the end `x` with two key decisions
(`BuildRam.halfS`), and on a match (`matchB`) sets the bucket `bktB` (`decS`).

**`scanS_exec`**: if some arc of the region matches, the bucket at the end satisfies the bucket
condition on an arc of the region (`ScanFound`); at most `scanK` steps per arc; only the
registers `Bscan` are written, no memory.
-/

namespace Chazelle.Core.DrvD

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

variable {lp t AB j xe xh A r MD : ℕ} {M : Model} {x s : WPos} {N : NF} {m : ℕ → ℕ}

/-- The first decision: the start of arc `j` is not after `x`. -/
noncomputable def tA (M : Model) (Q : Polygon) (N : NF) (x : WPos) (j : ℕ) : Bool :=
  decide (M.key Q (N.arc j).s ≤ M.key Q x)

/-- The second decision: `x` is not after the end of arc `j`. -/
noncomputable def tB (M : Model) (Q : Polygon) (N : NF) (x : WPos) (j : ℕ) : Bool :=
  decide (M.key Q x ≤ M.key Q (N.arc j).e)

attribute [grind =] tA tB

/-- **The result of a scan**: the bucket condition of `x`, on an arc of region `r`. -/
def ScanFound (M : Model) (Q : Polygon) (N : NF) (r : ℕ) (x : WPos) (b : ℕ) : Prop :=
  BktKey M Q N (M.key Q x) b ∧ arcOfB N.arcs.length b ∈ (N.region r).arcs

/-- The data of an arc scan: the end `x`, region `r` of `N` (its arc list at `lp`, the arc
records at `AB`, in the memory `m`), the model descriptor at `MD`. -/
structure ScanGood (P : Polygon) (W : ℕ) (M : Model) (N : NF) (r : ℕ) (x : WPos) (m : ℕ → ℕ)
    (MD AB lp : ℕ) : Prop where
  hG : P.GoodEnv
  hW : hostWords P.n ≤ W
  hDW : MD + 6 ≤ W
  hCW : NFLoc.LocChainWF P W m MD
  hM : ModelDescAt m MD P.sheared M
  xe : x.edge < M.W.n
  xh : 1 ≤ x.hgt
  xp : M.ProperPos P.sheared P.n x
  lpW : lp + (N.region r).arcs.length ≤ W
  ABW : AB + 5 * N.arcs.length ≤ W
  list : ∀ t, t < (N.region r).arcs.length → m (lp + t) = (N.region r).arcs.getD t 0
  arcs : ∀ j ∈ (N.region r).arcs, j < N.arcs.length ∧
    m (AB + 5 * j + 1) = (N.arc j).s.edge ∧ m (AB + 5 * j + 2) = (N.arc j).s.hgt ∧
    m (AB + 5 * j + 3) = (N.arc j).e.edge ∧ m (AB + 5 * j + 4) = (N.arc j).e.hgt ∧
    M.ProperPos P.sheared P.n (N.arc j).s ∧ M.ProperPos P.sheared P.n (N.arc j).e ∧
    1 ≤ (N.arc j).e.hgt ∧ (N.arc j).e.edge < M.W.n

/-- The step bound of one arc of the scan. -/
def scanK : ℕ := 11000

attribute [grind =] scanK

section exec

variable {P : Polygon} {W : ℕ}

section
variable (d : Config) (hw : WordsBounded W d)
include hw

/-- Loading arc `j`. -/
theorem ldArc_exec
    (h43 : d.nreg 216043 = lp) (h44 : d.nreg 216044 = t) (h14 : d.nreg 216014 = AB)
    (h02 : d.nreg 216002 = 1) (h40 : d.nreg 216040 = xe) (h41 : d.nreg 216041 = xh)
    (hj : d.nmem (lp + t) = j) (hW : AB + 5 * j + 5 ≤ W) (hW' : lp + t ≤ W) :
    runsEq P W ldArc d 17 d', d'.nreg 42100 = xe ∧ d'.nreg 42101 = xh ∧
      d'.nreg 42102 = d.nmem (AB + 5 * j + 1) ∧ d'.nreg 42103 = d.nmem (AB + 5 * j + 2) ∧
      d'.nreg 42104 = d.nmem (AB + 5 * j + 3) ∧ d'.nreg 42105 = d.nmem (AB + 5 * j + 4) ∧
      d'.nreg 216045 = j ∧ d'.nreg 216054 = j + 1 ∧ FrameB BldArc d d' := by
  obtain ⟨d', k, ex, hk, q⟩ : runsEq P W ldArc d 17 d', (d'.nreg 42100 = xe ∧ d'.nreg 42101 = xh ∧
      d'.nreg 42102 = d.nmem (AB + 5 * j + 1) ∧ d'.nreg 42103 = d.nmem (AB + 5 * j + 2) ∧
      d'.nreg 42104 = d.nmem (AB + 5 * j + 3) ∧ d'.nreg 42105 = d.nmem (AB + 5 * j + 4) ∧
      d'.nreg 216045 = j ∧ d'.nreg 216054 = j + 1) := by
    exec_block <;> config_simp <;> grind
  exact ⟨d', k, ex, hk, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1,
    q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2, exec_frameB ex wr_ldArc⟩

/-- The decision on arc `j`. -/
theorem decS_exec {t₁ t₂ : Bool}
    (h54 : d.nreg 216054 = j + 1) (h17 : d.nreg 216017 = A) (h03 : d.nreg 216003 = 0)
    (h07 : d.nreg 42107 = if t₁ then 1 else 0) (h09 : d.nreg 42109 = if t₂ then 1 else 0) :
    runs P W decS d 7 d',
      d'.nreg 216053 = (if matchB A j t₁ t₂ then bktB A j t₂ else d.nreg 216053) ∧
      FrameB (fun r => decide (r = 216053)) d d' := by
  obtain ⟨d', k, ex, hk, q⟩ : runs P W decS d 7 d',
    d'.nreg 216053 = (if matchB A j t₁ t₂ then bktB A j t₂ else d.nreg 216053) := by
    unfold decS matchB bktB
    by_cases hjA : j + 1 < A
    · refine spec_ifLtN_true (by omega) ?_
      rw [ite_eq_left hjA, ite_eq_left hjA]
      cases t₁
      · refine auto spec_ifLtN_false _ (auto spec_skip)
      · refine spec_ifLtN_true (by grind) ?_
        cases t₂
        · exact auto spec_ifLtN_false _ (auto spec_skip)
        · refine spec_ifLtN_true (by grind)
            (spec_instr (auto Exec.copyN) fun _ => ⟨by omega, ?_⟩)
          simp [h54]
    · refine spec_ifLtN_false (by omega) ?_
      rw [ite_eq_right hjA, ite_eq_right hjA]
      cases t₂
      · refine spec_ifLtN_false (by grind) ?_
        cases t₁
        · exact auto spec_ifLtN_false _ (auto spec_skip)
        · refine spec_ifLtN_true (by grind)
            (spec_instr (auto Exec.copyN) fun _ => ⟨by omega, ?_⟩)
          simp [h17]
      · refine spec_ifLtN_true (by grind)
          (spec_instr (Exec.constN hw _ _ (Nat.zero_le _)) fun _ => ⟨by omega, ?_⟩)
        simp
  exact ⟨d', k, ex, hk, q, exec_frameB ex wr_decS⟩

end

/-- The decision bit of `halfS` as a key comparison. -/
theorem keyBit (hx : M.ProperPos P.sheared P.n x)
    (hs : M.ProperPos P.sheared P.n s) (hx1 : 1 ≤ x.hgt) :
    (if keyDec P.sheared P.n x (dirCode M x.edge) s = true then 1 else 0) =
      (if decide (M.key P.sheared s ≤ M.key P.sheared x) = true then 1 else 0) := by
  have h := keyDec_iff hx hs
  unfold KeyPred at h
  grind

set_option maxHeartbeats 4000000 in
/-- **One arc of the scan.** -/
theorem scanBody_exec
    (hS : ScanGood P W M N r x m MD AB lp) (d : Config) (hw : WordsBounded W d) (hm : d.nmem = m)
 (ht : t < (N.region r).arcs.length)
    (h40 : d.nreg 216040 = x.edge) (h41 : d.nreg 216041 = x.hgt) (h43 : d.nreg 216043 = lp)
    (h44 : d.nreg 216044 = t) (h14 : d.nreg 216014 = AB) (h17 : d.nreg 216017 = N.arcs.length)
    (h02 : d.nreg 216002 = 1) (h03 : d.nreg 216003 = 0) (h4 : d.nreg 40000 = MD) :
    runs P W scanBody d scanK d', d'.nreg 216044 = t + 1 ∧
      d'.nreg 216053 = (if matchB N.arcs.length ((N.region r).arcs.getD t 0)
          (tA M P.sheared N x ((N.region r).arcs.getD t 0))
          (tB M P.sheared N x ((N.region r).arcs.getD t 0))
        then bktB N.arcs.length ((N.region r).arcs.getD t 0)
          (tB M P.sheared N x ((N.region r).arcs.getD t 0))
        else d.nreg 216053) ∧ FrameB Bscan d d' := by
  set j := (N.region r).arcs.getD t 0 with hjd
  obtain ⟨hjA, ms1, ms2, me1, me2, hps, hpe, he1, hee⟩ := auto hS.arcs j
  have hW3 : P.n + 3 ≤ W := by have := hS.hW; grind
  -- load
  obtain ⟨d₁, k₁, e₁, hk₁, a00, a01, a02, a03, a04, a05, a45, a54, f₁⟩ := ldArc_exec (P := P) d hw
    h43 h44 h14 h02 h40 h41 (by rw [hm, hS.list t ht]) (by have := hS.ABW; omega)
    (by have := hS.lpW; omega)
  rw [hm, ms1] at a02
  rw [hm, ms2] at a03
  rw [hm, me1] at a04
  rw [hm, me2] at a05
  have g₁ := f₁.1
  obtain ⟨d₂, k₂, e₂, hk₂, -, b07, f₂⟩ := auto BuildRam.halfS_exec hS.hG hW3 d₁ e₁.wb_right
    (qe := 42100) (qh := 42101) (se := 42102) (sh := 42103) (dd := 42106) (dst := 42107)
    _ _ _ (by rwd [g₁, h4]; exact hS.hDW)
    (by grind [ScanGood.hCW]) (M := M)
    (by grind [ScanGood.hM]) (by rw [a00]; exact hS.xe)
    (by rw [a01]; exact hS.xp.2.2)
  rw [a00, a01, a02, a03, keyBit hS.xp hps hS.xh] at b07
  have g₂ := f₂.1
  -- the second decision
  obtain ⟨d₃, k₃, e₃, hk₃, -, b09, f₃⟩ := auto BuildRam.halfS_exec hS.hG hW3 d₂ e₂.wb_right
    (qe := 42104) (qh := 42105) (se := 42100) (sh := 42101) (dd := 42108) (dst := 42109)
    _ _ _
    (by rwd [g₂, g₁, h4]; exact hS.hDW)
    (by grind [ScanGood.hCW]) (M := M)
    (by grind [ScanGood.hM])
    _
    (by rwd [g₂, a05]; exact hpe.2.2)
  rwd [g₂, g₂, g₂, g₂, a04, a05, a00,
    a01, keyBit hpe hS.xp he1] at b09
  have g₃ := f₃.1
  -- the decision
  obtain ⟨d₄, k₄, e₄, hk₄, v53, f₄⟩ := auto decS_exec (P := P) d₃ e₃.wb_right (A := N.arcs.length) (j := j)
    _
    _
    _ (show d₃.nreg 42107 = if tA M P.sheared N x j then 1 else 0 by
      grind) (show d₃.nreg 42109 = if tB M P.sheared N x j then 1 else 0 by
      grind)
  have w₄ := e₄.wb_right
  -- the increment
  have i44 : d₄.nreg 216044 = t := by
    grind
  have i02 : d₄.nreg 216002 = 1 := by
    grind
  obtain ⟨d₅, k₅, e₅, hk₅, v44⟩ : runsEq P W (block [.addN 216044 216044 216002]) d₄ 1 d₅,
    d₅ = { d₄ with nreg := upd d₄.nreg 216044 (t + 1) } := by
    exec_block
    · rw [i44, i02]; have := hS.lpW; omega
    · refine ⟨rfl, ?_⟩
      rw [i44, i02]
  refine ⟨d₅, k₁ + (k₂ + (k₃ + (k₄ + k₅))), e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, ?_, ?_, ?_,
    (fbMono f₁ bldArc_scan).trans ((fbMono f₂ (bhalf_scan (by norm_num) (by norm_num))).trans ((fbMono f₃ (bhalf_scan (by norm_num) (by norm_num))).trans ((fbMono f₄ b53_scan).trans (by
      rw [v44]
      grind))))⟩
  · grind
  · rw [v44]; simp
  · rw [v44]
    simp only
    rwd [Machine.upd_other, v53, g₃, g₂,
      g₁]

/-- A match gives a scan result. -/
theorem found_of_match {Q : Polygon}
    (hj : j ∈ (N.region r).arcs) (hjA : j < N.arcs.length)
    (hm : matchB N.arcs.length j (tA M Q N x j) (tB M Q N x j) = true) :
    ScanFound M Q N r x (bktB N.arcs.length j (tB M Q N x j)) :=
  ⟨auto bkt_of_match N hjA _ _ hm, by grind [bktB]⟩

/-- **The arc scan**: if some arc of the region matches, the bucket found is a scan result. -/
theorem scanS_exec
    (hS : ScanGood P W M N r x m MD AB lp) (d : Config) (hw : WordsBounded W d) (hm : d.nmem = m)
    (h40 : d.nreg 216040 = x.edge) (h41 : d.nreg 216041 = x.hgt)
    (h42 : d.nreg 216042 = (N.region r).arcs.length) (h43 : d.nreg 216043 = lp)
    (h14 : d.nreg 216014 = AB) (h17 : d.nreg 216017 = N.arcs.length)
    (h02 : d.nreg 216002 = 1) (h03 : d.nreg 216003 = 0) (h4 : d.nreg 40000 = MD)
    (hex : ∃ j ∈ (N.region r).arcs,
      matchB N.arcs.length j (tA M P.sheared N x j) (tB M P.sheared N x j) = true) :
    runs P W scanS d ((scanK + 2) * (N.region r).arcs.length + 3) d',
      ScanFound M P.sheared N r x (d'.nreg 216053) ∧ FrameB Bscan d d' := by
  have e₀ := Exec.constN (P := P) hw 216044 0 (Nat.zero_le _)
  set d₀ := { d with nreg := upd d.nreg 216044 0 } with hd₀
  set nA := (N.region r).arcs.length with hnA
  set lst : ℕ → ℕ := fun t => (N.region r).arcs.getD t 0 with hlst
  let Inv : ℕ → Config → Prop := fun t e => WordsBounded W e ∧ e.nreg 216044 = t ∧
    e.nreg 216042 = nA ∧ FrameB Bscan d e ∧
    ((∃ t', t' < t ∧ matchB N.arcs.length (lst t') (tA M P.sheared N x (lst t'))
      (tB M P.sheared N x (lst t')) = true) → ScanFound M P.sheared N r x (e.nreg 216053))
  obtain ⟨d', k, ex, ⟨w', -, -, hf', hfound⟩, hk⟩ := auto DrvR.forLoop (W := W)
    (ir := 216044) (nr := 216042) Inv scanK nA
    _
    (fun t e ht ⟨hw, h1, h2, hf, hI⟩ => by
      obtain ⟨e', k, ex, hk, h44, h53, hf'⟩ := auto scanBody_exec hS e
      refine ⟨e', k, ex, ⟨ex.wb_right, h44, by grind, hf.trans hf',
        fun ⟨t', ht', hmt⟩ => ?_⟩, hk⟩
      have hjm : lst t ∈ (N.region r).arcs := by
        grind
      rw [h53]
      by_cases hmt' : matchB N.arcs.length (lst t) (tA M P.sheared N x (lst t))
          (tB M P.sheared N x (lst t)) = true
      · rw [ite_eq_left hmt']
        exact found_of_match hjm (hS.arcs _ hjm).1 hmt'
      grind) ⟨e₀.wb_right, by rw [hd₀]; simp, by rw [hd₀]; simp [h42], by grind,
      fun ⟨t', ht', _⟩ => absurd ht' (Nat.not_lt_zero _)⟩ (Nat.zero_le _)
  refine ⟨d', 1 + k, e₀ ;; ex, ?_, ?_, hf'⟩
  · grind
  · obtain ⟨j, hj, hmj⟩ := hex
    obtain ⟨t', ht', hjt⟩ := List.mem_iff_getElem.1 hj
    refine hfound ⟨t', ht', ?_⟩
    grind
