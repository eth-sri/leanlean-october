module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildWt
public import Chazelle.Core.NFBuildCmpRam
public import Chazelle.Core.GranPzExec

/-!
# WP-C (BuildNF), RAM part 6: the weights of the arcs

* `wtF`: the closed form `arcWtNat` with the ceiling of the end key replaced by `eb + pz`, where
  `pz = 1` iff the end edge is counted and the end is strictly inside it; `arcWtNat_eq_wtF`.
* `countedIv`: the counted edges of a described model form the interval `[lo, hi)` read off the
  descriptor (`[6, 2m + 6)` for a chain, `[0, n)` for the interior).
* `lohiS_exec`: the interval on the machine (`r44020 = lo`, `r44021 = hi - lo`, and `r41023` the model
  kind, `r41019 = 1` for the parameter test).
* `pzR_exec`: the parameter test of WP-F (`Gran.pzStmt`) in band `bBuild`.
* `wtS_exec`: `wtF` on the machine, in coordinates shifted by `lo` (`wtG`, `wtF_eq_wtG`), so
  that no intermediate value exceeds the word bound.
-/

namespace Chazelle.Core.BuildRam

open Machine Machine.Stmt Programs SignK NFLoc

@[expose] public section

/-! ## The closed form with the parameter bit -/

variable {lo hi ea eb pz lt D W r e h : ℕ} {P : Polygon} {M : Model}

/-- The weight from the edges, the parameter bit `pz` of the end and the order bit `lt`. -/
def wtF (lo hi ea eb pz lt : ℕ) : ℕ :=
  if lt = 1 then min (eb + pz) hi - max ea lo else (hi - lo) - (min ea hi - max (eb + pz) lo)

attribute [grind =] wtF

/-- **The parameter bit replaces the ceiling** (off the counted interval the ceiling does not
matter). -/
theorem arcWtNat_eq_wtF {fa fb : ℝ} {counted : ℕ → Prop}
    (hc : counted eb ↔ lo ≤ eb ∧ eb < hi) (hpz : pz = 1 ↔ counted eb ∧ fb ≠ 0) (hpz1 : pz ≤ 1)
    (hlt : lt = 1 ↔ ea + fa < eb + fb) :
    arcWtNat lo hi ea fa eb fb = wtF lo hi ea eb pz lt := by
  unfold arcWtNat wtF keyCeil
  grind

/-- The counted interval of a described model. -/
def loOf (m : ℕ → ℕ) (D : ℕ) : ℕ := if m D = 0 then 6 else 0

/-- The end of the counted interval of a described model. -/
def hiOf (m : ℕ → ℕ) (D n : ℕ) : ℕ := if m D = 0 then 2 * m (D + 3) + 6 else n

/-- **The counted edges of a described model** form `[loOf, hiOf)`, within the walk. -/
theorem countedIv {m : ℕ → ℕ}
    (hM : ModelDescAt m D P.sheared M) :
    (∀ p, p < M.W.n → (M.counted p ↔ loOf m D ≤ p ∧ p < hiOf m D P.n)) ∧
      hiOf m D P.n ≤ M.W.n := by
  rcases hM with ⟨h0, H, C, hC, rfl⟩ | ⟨h1, -, rfl⟩
  · unfold loOf hiOf
    rw [ite_eq_left h0, ite_eq_left h0, show D + 3 = D + 1 + 2 by omega, hC.2.2.2.1, chainModel_n]
    grind [Chain.model]
  · unfold loOf hiOf
    rwd [ite_eq_right, ite_eq_right, interiorModel_n, show P.sheared.n = P.n from shear_n _ _]
    grind [Polygon.interiorModel]

/-! ## The counted interval on the machine -/

/-- The length of the counted interval of a described model. -/
def hdOf (m : ℕ → ℕ) (D n : ℕ) : ℕ := if m D = 0 then 2 * m (D + 3) else n

theorem hdOf_eq (m : ℕ → ℕ) (D n : ℕ) : hdOf m D n = hiOf m D n - loOf m D := by
  unfold hdOf hiOf loOf; grind

/-- The counted interval: `r44020 = lo`, `r44021 = hi - lo`; also `r41023` the model kind and
`r41019 = 1` (the parameter test reads them). -/
def lohiS : Stmt :=
  block [.loadN 41023 40000, .constN 41019 1] ;;
    .ifLtN 41023 41019
      (block [.constN 44020 6, .constN 44022 3, .addN 44022 44022 40000, .loadN 44021 44022,
        .addN 44021 44021 44021])
      (block [.constN 44020 0, .inputSize 44021])

theorem wr_lohiS : wr (fun r => decide (r = 41023 ∨ r = 41019 ∨ r = 44020 ∨ r = 44021 ∨
    r = 44022)) lohiS = true := by decide

/-- **The counted interval on the machine.** -/
theorem lohiS_exec (d : Config) (hw : WordsBounded W d)
    (hD : d.nreg 40000 = D) (hW : d.nmem D = 0 → 2 * d.nmem (D + 3) ≤ W)
    (hDW : D + 3 ≤ W) (hn : P.n ≤ W) (h6 : 6 ≤ W) :
    runs P W lohiS d 12 d', d'.nreg 44020 = loOf d.nmem D ∧ d'.nreg 44021 = hdOf d.nmem D P.n ∧
      d'.nreg 41023 = d.nmem D ∧ d'.nreg 41019 = 1 ∧
      FrameB (fun r => decide (r = 41023 ∨ r = 41019 ∨ r = 44020 ∨ r = 44021 ∨ r = 44022)) d d' := by
  suffices H : ∃ d' k, Exec P W lohiS d d' k ∧ k ≤ 12 ∧
      d'.nreg 44020 = loOf d.nmem D ∧ d'.nreg 44021 = hdOf d.nmem D P.n ∧
      d'.nreg 41023 = d.nmem D ∧ d'.nreg 41019 = 1 by
    obtain ⟨d', k, x, hk, h1, h2, h3, h4⟩ := H
    exact ⟨d', k, x, hk, h1, h2, h3, h4, exec_frameB x wr_lohiS⟩
  refine spec_seq ?_
  exec_block
  · omega
  by_cases h0 : d.nmem D = 0
  · refine_spec_ifLtN_true_3
    all_goals grind [hdOf, loOf]
  · refine_spec_ifLtN_false
    all_goals grind [hdOf, loOf]

/-! ## The parameter test in band `bBuild` -/

/-- `Gran.pzStmt` renamed into band `bBuild` (`r41110`, `r41111` in, `r41112` out). -/
def pzR : Stmt := Stmt.ren σ Gran.pzStmt

/-- The registers `pzR` writes. -/
def BpzR (r : ℕ) : Bool := Gran.Bpz (σ r)

attribute [grind =] BpzR

theorem wr_pzR : wr BpzR pzR = true := by
  rw [pzR, wr_ren σ_σ, show (fun r => BpzR (σ r)) = Gran.Bpz by grind]; exact Gran.wr_pzStmt

theorem BpzR_true (h : BpzR r = true) :
    (10000 ≤ r ∧ r < 10503) ∨ (40000 < r ∧ r < 40100) ∨ (41110 ≤ r ∧ r < 41120) := by
  grind

/-- **The parameter test**: `r41112 = 1` iff the edge `r41110` is counted and the position
`⟨r41110, r41111⟩` has a nonzero parameter. -/
theorem pzR_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
    (d : Config) (hw : WordsBounded W d) (h40 : d.nreg 40000 = D)
    (hM : ModelDescAt d.nmem D P.sheared M) (h23 : d.nreg 41023 = d.nmem D)
    (h19 : d.nreg 41019 = 1) (h110 : d.nreg 41110 = e) (h111 : d.nreg 41111 = h)
    (he : e < M.W.n) (hh : h ≤ P.n) (hDW : D + 6 ≤ W) (hCW : LocChainWF P W d.nmem D) :
    runs P W pzR d 6000 d', FrameB BpzR d d' ∧ d'.nreg 41112 ≤ 1 ∧
      (d'.nreg 41112 = 1 ↔ M.counted e ∧ M.param P.sheared ⟨e, h⟩ ≠ 0) := by
  obtain ⟨c', k, ex, hk, hfr, h1, h2⟩ := auto Gran.pz_exec hG hW (cfgRen σ d) ((wordsBounded_ren σ_σ d).2 hw)
  refine ⟨cfgRen σ c', k, exec_of_ren σ_σ ex, hk, ⟨fun r hr => ?_, fun r hr => ?_, hfr.2.2.1,
    hfr.2.2.2.1, hfr.2.2.2.2⟩, h1, h2⟩
  · have := hfr.1 (σ r) hr
    simp only [cfgRen_nreg, σ_σ] at this ⊢
    exact this
  · have := hfr.2.1 (σ r) hr
    simp only [cfgRen, σ_σ] at this ⊢
    exact this

/-! ## The weight on the machine -/

/-- The weight in coordinates shifted by `lo` (`h = hi - lo`), so that no value exceeds the
counted interval. -/
def wtG (lo h ea eb pz lt : ℕ) : ℕ :=
  if lt = 1 then min (eb - lo + pz) h - (ea - lo) else h - (min (ea - lo) h - (eb - lo + pz))

attribute [grind =] wtG

/-- The shifted form. -/
theorem wtF_eq_wtG (hlh : lo ≤ hi) (hpz : pz = 1 → lo ≤ eb)
    (hpz1 : pz ≤ 1) : wtF lo hi ea eb pz lt = wtG lo (hi - lo) ea eb pz lt := by
  grind

/-- `wtG` of `lo = r44020`, `h = r44021`, `ea = r42110`, `eb = r42113`, `pz = r41112`,
`lt = r43120` into `r43121`. -/
def wtS : Stmt :=
  block [.subN 43122 42113 44020, .addN 43122 43122 41112, .subN 43127 42110 44020] ;;
    .ifLtN 43120 43011
      (.ifLtN 43127 44021 (.instr (.copyN 43123 43127)) (.instr (.copyN 43123 44021)) ;;
        block [.subN 43125 43123 43122, .subN 43121 44021 43125])
      (.ifLtN 43122 44021 (.instr (.copyN 43123 43122)) (.instr (.copyN 43123 44021)) ;;
        .instr (.subN 43121 43123 43127))

theorem wr_wtS : wr (fun r => decide (43121 ≤ r ∧ r < 43128)) wtS = true := by decide

/-- **The weight on the machine.** -/
theorem wtS_exec (d : Config) (hw : WordsBounded W d)
    (h1 : d.nreg 43011 = 1) (hlt : d.nreg 43120 ≤ 1)
    (hs : d.nreg 42113 - d.nreg 44020 + d.nreg 41112 ≤ W) :
    runs P W wtS d 12 d',
      d'.nreg 43121 = wtG (d.nreg 44020) (d.nreg 44021) (d.nreg 42110) (d.nreg 42113)
        (d.nreg 41112) (d.nreg 43120) ∧
      FrameB (fun r => decide (43121 ≤ r ∧ r < 43128)) d d' := by
  suffices H : ∃ d' k, Exec P W wtS d d' k ∧ k ≤ 12 ∧
      d'.nreg 43121 = wtG (d.nreg 44020) (d.nreg 44021) (d.nreg 42110) (d.nreg 42113)
        (d.nreg 41112) (d.nreg 43120) by
    obtain ⟨d', k, x, hk, hv⟩ := H
    exact ⟨d', k, x, hk, hv, exec_frameB x wr_wtS⟩
  unfold wtS wtG
  refine spec_seq ?_
  exec_block
  · grind
  set t := d.nreg 42113 - d.nreg 44020 + d.nreg 41112 with ht
  set u := d.nreg 42110 - d.nreg 44020 with hu
  by_cases hl : d.nreg 43120 < 1
  · refine spec_ifLtN_true (by grind) ?_
    rwd [ite_eq_right]
    refine spec_seq ?_
    by_cases a1 : u < d.nreg 44021
    · refine spec_ifLtN_true (by grind)
        (spec_instr (Exec.copyN ‹_› _ _) fun hw₂ => ?_)
      exec_block
      grind
    · refine spec_ifLtN_false (by grind)
        (spec_instr (Exec.copyN ‹_› _ _) fun hw₂ => ?_)
      exec_block
      grind
  · refine spec_ifLtN_false (by grind) ?_
    rwd [ite_eq_left]
    refine spec_seq ?_
    by_cases a1 : t < d.nreg 44021
    · refine spec_ifLtN_true (by grind)
        (spec_instr (Exec.copyN ‹_› _ _) fun hw₂ => ?_)
      refine spec_instr (auto Exec.subN) fun _ => ⟨by omega, ?_⟩
      config_simp
      rw [min_eq_left a1.le]
    · refine spec_ifLtN_false (by grind)
        (spec_instr (Exec.copyN ‹_› _ _) fun hw₂ => ?_)
      refine spec_instr (auto Exec.subN) fun _ => ⟨by omega, ?_⟩
      config_simp
      rw [min_eq_right (not_lt.1 a1)]
