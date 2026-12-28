module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildRen
public import Chazelle.Core.NFBuildSpec
public import Chazelle.Core.SortRam

/-!
# WP-C (BuildNF), RAM part 1: the direction and key-comparison routines in band `bBuild`

The direction procedure `NFLoc.locDir` and the key decision `WalkKey.cmpPos` of double
identification, renamed into the band `bBuild` by `σ` (`NFBuildRen`):

* `dirR = locDir.ren σ`: the model descriptor at `r40000`, the walk edge in `r40002`; the
  direction code of the edge in `r10502` (`dirR_exec`);
* `cmpR = cmpPos.ren σ`: the query position in `r10500, r10501`, its direction code in `r10502`,
  the compared position in `r10011, r10012`, `r40102 = 1` on entry; the decision `keyDec` in
  `r40102` (`cmpR_exec`).
-/

namespace Chazelle.Core.BuildRam

open Machine Machine.Stmt Programs SignK WalkKey NFLoc

@[expose] public section

variable {P : Polygon} {W qe qh se sh dd dst B E D : ℕ} {M : Model} {m m' : ℕ → ℕ}

/-- The direction procedure in band `bBuild`. -/
def dirR : Stmt := Stmt.ren σ locDir

/-- The key decision in band `bBuild`. -/
def cmpR : Stmt := Stmt.ren σ cmpPos

/-- The registers `dirR` writes. -/
def BdirR (r : ℕ) : Bool := Bdir (σ r)

attribute [grind =] BdirR

/-- **The direction procedure in band `bBuild`.** -/
theorem dirR_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (d : Config)
    (hw : WordsBounded W d) (hDW : d.nreg 40000 + 6 ≤ W)
    (hCW : LocChainWF P W d.nmem (d.nreg 40000))
    (hM : ModelDescAt d.nmem (d.nreg 40000) P.sheared M) (he : d.nreg 40002 < M.W.n) :
    runs P W dirR d 5100 d', FrameB BdirR d d' ∧
      d'.nreg 10502 = dirCode M (d.nreg 40002) := by
  obtain ⟨c', k, ex, hk, hfr, hdir⟩ := locDir_ok P W (cfgRen σ d) ((wordsBounded_ren σ_σ d).2 hw)
    ⟨hG, hW, hDW, hCW, M, hM, he⟩
  refine ⟨cfgRen σ c', k, exec_of_ren σ_σ ex, hk, ⟨fun r hr => ?_, fun r hr => ?_, hfr.2.2.1,
    hfr.2.2.2.1, hfr.2.2.2.2⟩, ?_⟩
  · grind [cfgRen]
  · have := hfr.2.1 (σ r) hr
    simp only [cfgRen, σ_σ] at this ⊢
    exact this
  grind [cfgRen]

/-- The registers `cmpR` writes. -/
def BcmpR (r : ℕ) : Bool := decide (10000 ≤ r ∧ r < 10500) || decide (r = 40102)

attribute [grind =] BcmpR

theorem wr_cmpPos' : wr (fun r => BcmpR (σ r)) cmpPos = true := by decide

theorem wr_cmpR : wr BcmpR cmpR = true := by
  exact wr_cmpPos'


/-- **The key decision in band `bBuild`.** -/
theorem cmpR_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (d : Config)
    (hw : WordsBounded W d) (h1 : d.nreg 40102 = 1) (hxn : d.nreg 10501 ≤ P.n) :
    runs P W cmpR d 260 d', FrameB BcmpR d d' ∧
      d'.nreg 40102 = (if keyDec P.sheared P.n ⟨d.nreg 10500, d.nreg 10501⟩ (d.nreg 10502)
        ⟨d.nreg 10011, d.nreg 10012⟩ then 1 else 0) := by
  obtain ⟨c', k, ex, hk, hr⟩ := cmpPos_exec hG hW (cfgRen σ d) ((wordsBounded_ren σ_σ d).2 hw) h1 hxn
  have ex' := exec_of_ren σ_σ ex
  refine ⟨cfgRen σ c', k, ex', hk, exec_frameB ex' wr_cmpR, ?_⟩
  grind [cfgRen]

/-! ## Write sets -/

theorem wr_dirR : wr BdirR dirR = true := by
  rw [dirR, wr_ren σ_σ]
  simp only [BdirR, σ_σ]
  exact wr_locDir

/-! ## One half of the comparison -/

/-- Direction of the query edge `qe`, then the decision of the position `(se, sh)` against the
query `(qe, qh)`: the direction code into `dd`, the decision bit into `dst`. -/
def halfS (qe qh se sh dd dst : ℕ) : Stmt :=
  .instr (.copyN 40002 qe) ;;
    dirR ;; block [.copyN dd 10502, .copyN 10500 qe, .copyN 10501 qh, .copyN 10011 se,
      .copyN 10012 sh, .constN 40102 1] ;; cmpR ;; .instr (.copyN dst 40102)

/-- The registers `halfS` writes (outside its two outputs). -/
def Bhalf (r : ℕ) : Bool :=
  decide (10000 ≤ r ∧ r < 10503) || decide (40000 < r ∧ r < 40103)

/-- The registers `halfS` writes. -/
def BhalfS (dd dst r : ℕ) : Bool := Bhalf r || decide (r = dd) || decide (r = dst)

attribute [grind =] Bhalf BhalfS

/-- The write set of `halfS`. -/
theorem wr_halfS : wr (BhalfS dd dst) (halfS qe qh se sh dd dst) = true := by
  simp only [halfS, wr, block, wrOK, show wr (BhalfS dd dst) dirR = true from wr_mono (by grind) wr_dirR, show wr (BhalfS dd dst) cmpR = true from wr_mono (by grind) wr_cmpR, Bool.and_true, Bool.true_and]
  grind

/-- **One half of the comparison.**  The registers `qe, qh, se, sh, dd, dst` lie in
`42100 … 42199`, the outputs are distinct from each other and from the inputs. -/
theorem halfS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (d : Config)
    (hw : WordsBounded W d)
    (hr : ∀ x ∈ [qe, qh, se, sh, dd, dst], 42100 ≤ x ∧ x < 42200)
    (hdd : dd ∉ [qe, qh, se, sh, dst]) (hdst : dst ∉ [qe, qh, se, sh])
    (hDW : d.nreg 40000 + 6 ≤ W) (hCW : LocChainWF P W d.nmem (d.nreg 40000))
    (hM : ModelDescAt d.nmem (d.nreg 40000) P.sheared M) (he : d.nreg qe < M.W.n)
    (hqh : d.nreg qh ≤ P.n) :
    runs P W (halfS qe qh se sh dd dst) d 5400 d', d'.nreg dd = dirCode M (d.nreg qe) ∧
      d'.nreg dst = (if keyDec P.sheared P.n ⟨d.nreg qe, d.nreg qh⟩ (dirCode M (d.nreg qe))
        ⟨d.nreg se, d.nreg sh⟩ then 1 else 0) ∧
      FrameB (BhalfS dd dst) d d' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hdd hdst
  obtain ⟨⟨a1⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1⟩, ⟨f1⟩⟩ := hr
  obtain ⟨n1, n2, n3, n4, n5⟩ := hdd
  obtain ⟨m1, m2, m3, m4⟩ := hdst
  -- the edge
  have x₁ := Exec.copyN (P := P) hw 40002 qe
  set d₁ := { d with nreg := upd d.nreg 40002 (d.nreg qe) } with hd₁
  have r₁ : keeps d₁ d [40002] := by grind
  obtain ⟨d₂, k₂, x₂, hk₂, f₂, dir₂⟩ := auto dirR_exec hG hW d₁ x₁.wb_right
    _ _
    (M := M)
  have r₂ := f₂.1
  have nb : ∀ r, 42100 ≤ r → BdirR r = false := by grind
  have w₂ := x₂.wb_right
  have v : agreesOn r d₂ d, 42100 ≤ r → r < 42200 := by grind
  rw [show d₁.nreg 40002 = d.nreg qe by grind] at dir₂
  -- the loads
  obtain ⟨d₃, k₃, x₃, hk₃, q⟩ : runsEq P W (block [.copyN dd 10502, .copyN 10500 qe,
      .copyN 10501 qh, .copyN 10011 se, .copyN 10012 sh, .constN 40102 1]) d₂ 6 d₃,
    (d₃.nreg dd = dirCode M (d.nreg qe) ∧ d₃.nreg 10500 = d.nreg qe ∧
        d₃.nreg 10501 = d.nreg qh ∧ d₃.nreg 10011 = d.nreg se ∧ d₃.nreg 10012 = d.nreg sh ∧
        d₃.nreg 40102 = 1 ∧ d₃.nreg 10502 = dirCode M (d.nreg qe) ∧
        keeps d₃ d₂ [dd, 10500, 10501, 10011, 10012, 40102]) ∧ d₃.nmem = d₂.nmem := by
    exec_block
    · omega
    · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by grind⟩, rfl⟩ <;>
        simp (disch := omega) only [upd_same, upd_other]
      all_goals grind
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := q.1
  obtain ⟨d₄, k₄, x₄, hk₄⟩ := auto cmpR_exec hG hW d₃ x₃.wb_right
  refine ⟨_, _, x₁.seq (x₂.seq (x₃.seq (x₄.seq (Exec.copyN x₄.wb_right dst 40102)))), by omega, ?_, ?_, exec_frameB (x₁.seq (x₂.seq (x₃.seq (x₄.seq (Exec.copyN x₄.wb_right dst 40102))))) (wr_halfS)⟩
  all_goals grind

/-! ## Descriptors survive changes of memory above them -/

/-- A host layout depends only on the memory below its end. -/
theorem hostAt_agree {H : Host} (h : HostAt m B H)
    (hE : B + 3 * H.length + 4 ≤ E) (hm : sameBelow E m' m) : HostAt m' B H := by
  grind [HostAt]

/-- **A well-formed model descriptor survives every change of memory at or above its bound.** -/
theorem desc_agree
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
        grind [hostAt_agree], hP, by grind⟩
    refine ⟨auto Or.inl, hD, fun _ => ⟨hC6, fun H' C' hC'' => ?_⟩⟩
    have hHH := hostAt_unique hC''.1 hC'.1
    grind [ChainDescAt]
  grind [ModelDescAt, ModelDescWF]
