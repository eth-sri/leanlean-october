module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvGLeaf

/-!
# Down-phase driver, region procedure (D5), part 8: the leaf loop

`LInv i e`: after `i` leaves, `pos = r219221` is the end of leaf `i - 1` (`0` if `i = 0`), the
remaining leaves have gaps of at most `64` edges from `pos` on (`GapsLe`), and (for `i > 0`) the
accumulated chain `⟨H.poly Q, 0, pos⟩` has granularity `γ ≤ γ₀ + 2 i - 1`, its end `pos` being a
junction.  `lfBody_exec`: one iteration (the connector before the leaf if `pos < s`, the leaf);
`lfLoop_exec`: the loop.
-/

namespace Chazelle.Core.DrvG

open Machine Machine.Stmt Programs BuildRam DrvR

@[expose] public section

variable {sp sM : Stmt} {κP κs Rb i Lb : ℕ} {κ V : ℕ → ℕ}

/-- **The invariant of the leaf loop** (`Lb` the budget of one iteration, `Rb` of the rest). -/
structure LInv (P : Polygon) (W : ℕ) (R : RData) (V : ℕ → ℕ) (Lb Rb i : ℕ) (e : Config) :
    Prop where
  wb : WordsBounded W e
  keep : ∀ q, bandOf q = bDownDrv → (q < 218000 ∨ 220000 ≤ q) → e.nreg q = V q
  r20 : e.nreg 219220 = i
  r04 : e.nreg 219004 = (R.leaves P).length
  env : REnv R e
  r24 : e.nreg 219224 = R.T + 3 * i
  il : i ≤ (R.leaves P).length
  room : e.nreg ALLOC + ((R.leaves P).length - i) * Lb + Rb ≤ W
  st : ∃ pos γ, e.nreg 219221 = pos ∧ GapsLe 64 ((R.leaves P).drop i) pos (R.NP - 1) ∧
    ((i = 0 ∧ pos = 0 ∧ e.nreg 219222 = 0) ∨
      (0 < i ∧ 0 < pos ∧ AccOK P R e pos γ ∧ R.γ₀ ≤ γ ∧ γ + 1 ≤ R.γ₀ + 2 * i ∧
        JunOK P.sheared.n R.H pos))

/-- The budget of one iteration. -/
def lfB (pc : ℕ) : ℕ := 2 * pc + 30

attribute [grind =] lfB

theorem leaves_length_le {O : OracleIface} {P : Polygon} {W : ℕ} {R : RData}
    (hF : RFacts O P W R) : (R.leaves P).length ≤ 60 := by
  have := hostLeaves_length_le (n := P.sheared.n) (C := 2 ^ R.μ) Nat.one_le_two_pow R.H 0 hF.hruns
  have := hF.hHl
  unfold RData.leaves; omega

section exec

variable {O : OracleIface} {P : Polygon} {W : ℕ} {R : RData}

set_option hygiene false

local macro "obtain_b5" : tactic => `(tactic| (
    obtain ⟨-, -, -, -, b5⟩ := envRegs_band2 q hq))

section
variable (hsp : PcMeets O sp κP)
  (hM : L41.MergeMeets sM κ (L41.scF κs) (L41.scG κs) cutGran O.gradeCtx OkModel)
  (hF : RFacts O P W R) (e : Config)
include hsp hM hF

set_option maxHeartbeats 8000000 in
/-- **One iteration of the leaf loop.** -/
theorem lfBody_exec
    (hi : i < (R.leaves P).length)
    (hI : LInv P W R V (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ))) Rb i e) :
    ∃ e' k, Exec P W (lfBody sp sM) e e' k ∧
      LInv P W R V (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ))) Rb (i + 1) e' ∧
      k ≤ lfB (pcB κP (κ 130) κs (lemma41Nat R.μ)) ∧ Frame drvBands e e' k := by
  set pc := pcB κP (κ 130) κs (lemma41Nat R.μ) with hpc
  set x := (R.leaves P).getD i (0, 0, 0) with hx
  have hxL : x ∈ R.leaves P := by grind
  have_hQn
  have hn3 := hF.hG.1.1
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := auto leaf_facts (C := 2 ^ R.μ)
    Nat.one_le_two_pow _ hF.hwf
  have hNP := hF.hNP
  have hK60 := leaves_length_le hF
  have hroom := hI.room
  have hpcL : ((R.leaves P).length - i) * lfB pc ≥ lfB pc := by
    have : 1 ≤ (R.leaves P).length - i := by omega
    nlinarith
  obtain ⟨pos, γ, hpos, hgap, hst⟩ := hI.st
  have hdrop : (R.leaves P).drop i = x :: (R.leaves P).drop (i + 1) := by
    rw [hx, auto List.getD_eq_getElem]; exact List.drop_eq_getElem_cons hi
  rw [hdrop] at hgap
  obtain ⟨g1, g2, g3⟩ := hgap
  have E := hI.env
  have hT := E.table hF
  obtain ⟨t1, t2, t3⟩ := hT i hi
  rw [← hx] at t1 t2 t3
  have t3' : e.nmem (R.T + 3 * i + 1 + 1) = x.2.2 := t3
  have hTA := hF.hTA
  have hTW : R.T + 3 * (R.leaves P).length ≤ W := by have := E.alloc; omega
  -- load the leaf
  obtain ⟨e₁, k₁, ex₁, hk₁, v26, v27, v28, m₁, f₁⟩ : runsEq P W lfLoad e 5 e₁,
    e₁.nreg 219226 = x.1 ∧ e₁.nreg 219227 = x.2.1 ∧ e₁.nreg 219228 = x.2.2 ∧ e₁.nmem = e.nmem ∧
      FrameM (fun q => decide (219226 ≤ q ∧ q ≤ 219229)) e e₁ := by
    obtain ⟨e₁, k₁, ex₁, hk₁, v26, v27, v28, m₁⟩ : runsEq P W lfLoad e 5 e₁,
      e₁.nreg 219226 = x.1 ∧ e₁.nreg 219227 = x.2.1 ∧ e₁.nreg 219228 = x.2.2 ∧
        e₁.nmem = e.nmem := by
      have hw := hI.wb
      exec_block
      all_goals try (config_simp; (try simp only [hI.r24, E.r230]); omega)
    exact ⟨e₁, k₁, ex₁, hk₁, v26, v27, v28, m₁, auto exec_frameM⟩
  have fr₁ := auto frame_band _ f₁ m₁ k₁
  have hA₁ : e₁.nreg ALLOC = e.nreg ALLOC := by grind
  have E₁ := auto E.keep fun q hq => f₁.1 q (by
    obtain ⟨-, -, -, b4, -⟩ := envRegs_band2 q hq
    grind)
  have u₁ : agreesOn q e₁ e, (q < 219226 ∨ 219229 < q) := by grind
  have hw₁ := ex₁.wb_right
  have p₁ : e₁.nreg 219221 = pos := by grind
  -- the connector
  obtain ⟨e₃, k₃, γ₁, ex₃, hk₃, hw₃, E₃, A₃, hγ₁, hγ₁', u₃, o₃, fr₃⟩ : ∃ e₃ k₃ γ₁,
      Exec P W (conS sp sM) e₁ e₃ k₃ ∧ k₃ ≤ pc + 10 ∧ WordsBounded W e₃ ∧ REnv R e₃ ∧
      AccOK P R e₃ x.1 γ₁ ∧ R.γ₀ ≤ γ₁ ∧ γ₁ ≤ R.γ₀ + 2 * i ∧
      (agreesOn q e₃ e₁, q = 219004 ∨ q = 219220 ∨ q = 219221 ∨ q = 219224 ∨ q = 219226 ∨ q = 219227 ∨
        q = 219228) ∧
      (agreesOn q e₃ e₁, bandOf q = bDownDrv → (q < 218000 ∨ 220000 ≤ q)) ∧
      Frame drvBands e₁ e₃ k₃ := by
    by_cases hlt : pos < x.1
    · obtain ⟨e₂, k₂, ex₂, hk₂, w40, w41, w42, w43, m₂, f₂⟩ : runsEq P W (block [.copyN 219240 219221, .subN 219241 219226 219221, .constN 219242 0,
            .constN 219243 0]) e₁ 4 e₂,
      e₂.nreg 219240 = pos ∧
          e₂.nreg 219241 = x.1 - pos ∧ e₂.nreg 219242 = 0 ∧ e₂.nreg 219243 = 0 ∧
          e₂.nmem = e₁.nmem ∧ FrameM (fun q => decide (219240 ≤ q ∧ q ≤ 219243)) e₁ e₂ := by
        obtain ⟨e₂, k₂, ex₂, hk₂, w40, w41, w42, w43, m₂⟩ : runsEq P W (block [.copyN 219240 219221, .subN 219241 219226 219221, .constN 219242 0,
              .constN 219243 0]) e₁ 4 e₂,
          e₂.nreg 219240 = pos ∧
            e₂.nreg 219241 = x.1 - pos ∧ e₂.nreg 219242 = 0 ∧ e₂.nreg 219243 = 0 ∧
            e₂.nmem = e₁.nmem := by
          exec_block
          all_goals grind
        exact ⟨e₂, k₂, ex₂, hk₂, w40, w41, w42, w43, m₂, auto exec_frameM⟩
      have fr₂ := auto frame_band _ f₂ m₂ k₂
      have hA₂ : e₂.nreg ALLOC = e₁.nreg ALLOC := by grind
      have u₂ : agreesOn q e₂ e₁, (q < 219240 ∨ 219243 < q) := by grind
      have hacc : (e₂.nreg 219222 = 0 ∧ pos = 0 ∧ (if pos = 0 then R.γ₀ else γ) = R.γ₀) ∨
          (0 < pos ∧ AccOK P R e₂ pos (if pos = 0 then R.γ₀ else γ)) := by
        rcases hst with ⟨-, hp0, h22⟩ | ⟨-, hp0, A, -⟩
        · grind
        · right; refine ⟨hp0, ?_⟩
          rwd [ite_eq_right]
          exact (A.keep fr₁ fun q hq => auto u₁ q).keep fr₂ fun q hq => auto u₂ q
      have hγb : R.γ₀ ≤ (if pos = 0 then R.γ₀ else γ) ∧
          (if pos = 0 then R.γ₀ else γ) + 1 ≤ R.γ₀ + 2 * i + 1 := by
        grind
      obtain ⟨e₃, k₃, ex₃, hk₃, E₃, A₃, u₃, fr₃⟩ := auto pcS_exec hsp hM hF e₂
        ex₂.wb_right (auto E₁.keep fun q hq => f₂.1 q (by
          obtain_b5
          grind)) w40 w41 w42 w43 hacc hγb.1 _ _
        _ _ _
        _
        fun hp => by
          rcases hst with ⟨-, hp0, -⟩ | ⟨-, -, -, -, -, hj⟩
          · omega
          · exact hj
      refine ⟨e₃, k₂ + k₃ + 1, if pos = 0 then R.γ₀ else γ + 1, auto .ifLtN_true _ (ex₂ ;; ex₃), by omega, ex₃.wb_right, E₃,
        by rw [show pos + (x.1 - pos) = x.1 by omega] at A₃; split_ifs at A₃ ⊢ <;> omega,
        ?_, ?_, fun q hq => ?_, fun q hq hq' => ?_, ?_⟩
      · split_ifs <;> omega
      · grind
      · rwd [auto u₃ q (by simp only [bandOf, bDownDrv]; omega), u₂]
      · rwd [u₃, u₂]
      · have := fr₂.trans fr₃
        grind
    · rcases hst with ⟨-, hp0, -⟩ | ⟨hi0, hp0, A, h1, h2, -⟩
      · omega
      refine ⟨e₁, 0 + 2, γ, auto .ifLtN_false _ (.skip hw₁), by omega, hw₁,
        E₁, by rw [← show pos = x.1 by omega]; exact A.keep fr₁ fun q hq => auto u₁ q, h1, by omega,
        by omega, by omega, ?_⟩
      grind
  have hA₃ := fr₃.2.2.2.2.2.2
  have p26 : e₃.nreg 219226 = x.1 := by grind
  obtain ⟨e₄, k₄, ex₄, hk₄, w40, w41, w42, w43, m₄, f₄⟩ : runsEq P W (block [.copyN 219240 219226, .copyN 219241 219227, .constN 219242 1, .copyN 219243 219228]) e₃ 4 e₄,
    e₄.nreg 219240 = x.1 ∧ e₄.nreg 219241 = x.2.1 ∧ e₄.nreg 219242 = 1 ∧
      e₄.nreg 219243 = x.2.2 ∧ e₄.nmem = e₃.nmem ∧
      FrameM (fun q => decide (219240 ≤ q ∧ q ≤ 219243)) e₃ e₄ := by
    obtain ⟨e₄, k₄, ex₄, hk₄, w40, w41, w42, w43, m₄⟩ : runsEq P W (block [.copyN 219240 219226, .copyN 219241 219227, .constN 219242 1,
          .copyN 219243 219228]) e₃ 4 e₄,
      e₄.nreg 219240 = x.1 ∧
        e₄.nreg 219241 = x.2.1 ∧ e₄.nreg 219242 = 1 ∧ e₄.nreg 219243 = x.2.2 ∧
        e₄.nmem = e₃.nmem := by
      have hw := hw₃
      exec_block
      all_goals grind
    exact ⟨e₄, k₄, ex₄, hk₄, w40, w41, w42, w43, m₄, auto exec_frameM⟩
  have fr₄ := auto frame_band _ f₄ m₄ k₄
  have hA₄ := auto f₄.1 ALLOC
  have u₄ : agreesOn q e₄ e₃, (q < 219240 ∨ 219243 < q) := fun q hq => auto f₄.1 q
  have A₄ := A₃.keep fr₄ fun q hq => auto u₄ q
  obtain ⟨e₅, k₅, ex₅, hk₅, E₅, A₅, u₅, fr₅⟩ := auto pcS_exec hsp hM hF e₄
    ex₄.wb_right (auto E₃.keep fun q hq => f₄.1 q (by
      obtain_b5
      grind)) w40 w41 w42 w43 _ hγ₁ _ x2
    _ _ _ ((by omega))
    fun _ => x7
  rwd [ite_eq_right] at A₅
  have hA₅ := fr₅.2.2.2.2.2.2
  have s26 : e₅.nreg 219226 = x.1 := by
    rwd [u₅, u₄, p26]
  have s27 : e₅.nreg 219227 = x.2.1 := by
    rwd [u₅, u₄, show e₃.nreg 219227 = x.2.1 by grind]
  have s20 : e₅.nreg 219220 = i := by
    grind [LInv.r20]
  have s24 : e₅.nreg 219224 = R.T + 3 * i := by
    grind [LInv.r24]
  have s04 : e₅.nreg 219004 = (R.leaves P).length := by
    grind [LInv.r04]
  have hNPW : R.NP ≤ W := by have := ex₅.wb_right.1 219201; rw [E₅.r201] at this; omega
  -- advance
  obtain ⟨e₆, k₆, ex₆, hk₆, y21, y20, y24, m₆, f₆⟩ : runsEq P W lfAdv e₅ 3 e₆,
    e₆.nreg 219221 = x.1 + x.2.1 ∧ e₆.nreg 219220 = i + 1 ∧ e₆.nreg 219224 = R.T + 3 * (i + 1) ∧
      e₆.nmem = e₅.nmem ∧
      FrameM (fun q => decide (q = 219220 ∨ q = 219221 ∨ q = 219224)) e₅ e₆ := by
    obtain ⟨e₆, k₆, ex₆, hk₆, y21, y20, y24, m₆⟩ : runsEq P W lfAdv e₅ 3 e₆,
      e₆.nreg 219221 = x.1 + x.2.1 ∧ e₆.nreg 219220 = i + 1 ∧
        e₆.nreg 219224 = R.T + 3 * (i + 1) ∧ e₆.nmem = e₅.nmem := by
      have hw := ex₅.wb_right
      exec_block
      all_goals try (config_simp; (try simp only [s26, s27, s20, s24, E₅.r230, E₅.r231]); omega)
      refine ⟨rfl, ?_, ?_, ?_, rfl⟩ <;> config_simp <;>
        simp only [s26, s27, s20, s24, E₅.r230, E₅.r231]; ring
    exact ⟨e₆, k₆, ex₆, hk₆, y21, y20, y24, m₆, auto exec_frameM⟩
  have fr₆ := frame_band (fun q hq => by
    simp only [decide_eq_true_eq] at hq; simp only [bandOf, bDownDrv]; omega) f₆ m₆ k₆
  have hA₆ := f₆.1 ALLOC (by decide)
  have A₆ := A₅.keep fr₆ fun q hq => f₆.1 q (by simp only [decide_eq_false_iff_not]; omega)
  refine ⟨e₆, k₁ + (k₃ + ((k₄ + k₅) + k₆)), ex₁ ;; ex₃ ;; (ex₄ ;; ex₅) ;; ex₆,
    ⟨ex₆.wb_right, fun q hq hq' => ?_, y20, by rwd [f₆.1, s04], auto E₅.keep fun q hq => f₆.1 q (by
      obtain ⟨b1, b2, -, b4, -⟩ := envRegs_band2 q hq
      grind), y24, by omega,
      ?_,
      x.1 + x.2.1, γ₁ + 1, y21, g3, by grind⟩,
    by grind, ?_⟩
  · rwd [f₆.1 q (by simp only [decide_eq_false_iff_not]; omega),
      u₅, u₄, o₃ q hq hq', u₁]
    exact hI.keep q hq hq'
  · have h1 : lfB pc = 2 * pc + 30 := rfl
    have e1 : ((R.leaves P).length - i) * lfB pc =
        ((R.leaves P).length - (i + 1)) * lfB pc + lfB pc := by
      rw [show (R.leaves P).length - i = (R.leaves P).length - (i + 1) + 1 by omega, Nat.succ_mul]
    omega
  · have := (((fr₁.trans fr₃).trans fr₄).trans fr₅).trans fr₆
    grind


/-- **The leaf loop.** -/
theorem lfLoop_exec
    (hI : LInv P W R V (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ))) Rb 0 e) :
    ∃ e' k, Exec P W (lfLoop sp sM) e e' k ∧
      LInv P W R V (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ))) Rb (R.leaves P).length e' ∧
      k ≤ (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ)) + 2) * (R.leaves P).length + 2 ∧
      Frame drvBands e e' k := by
  obtain ⟨e', k, ex, hI', hk, fr⟩ := forLoopF (LInv P W R V (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ))) Rb)
    (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ))) (R.leaves P).length
    (fun j c h => ⟨h.wb, h.r20, h.r04⟩)
    (fun j c hj h => lfBody_exec hsp hM hF c hj h) hI (Nat.zero_le _)
  exact ⟨e', k, ex, hI', by omega, fr⟩

/-- **The last connector.** -/
theorem finCon_exec
    (hI : LInv P W R V Lb (pcB κP (κ 130) κs (lemma41Nat R.μ) + 2) (R.leaves P).length e) :
    ∃ e' k γ, Exec P W (finCon sp sM) e e' k ∧ k ≤ pcB κP (κ 130) κs (lemma41Nat R.μ) + 6 ∧
      WordsBounded W e' ∧ REnv R e' ∧ AccOK P R e' (R.NP - 1) γ ∧ R.γ₀ ≤ γ ∧
      γ ≤ R.γ₀ + 2 * (R.leaves P).length ∧
      (agreesOn q e' e, bandOf q = bDownDrv → (q < 218000 ∨ 220000 ≤ q)) ∧
      Frame drvBands e e' k := by
  set pc := pcB κP (κ 130) κs (lemma41Nat R.μ) with hpc
  have E := hI.env
  have hw := hI.wb
  have hNP3 := hF.hNP3
  have hroom := hI.room
  obtain ⟨pos, γ, hpos, hgap, hst⟩ := hI.st
  rw [List.drop_length] at hgap
  obtain ⟨g1⟩ := hgap
  by_cases hlt : pos < R.NP - 1
  · obtain ⟨e₂, k₂, ex₂, hk₂, w40, w41, w42, w43, m₂, f₂⟩ : runsEq P W (block [.copyN 219240 219221, .subN 219241 219223 219221, .constN 219242 0,
          .constN 219243 0]) e 4 e₂,
    e₂.nreg 219240 = pos ∧
        e₂.nreg 219241 = R.NP - 1 - pos ∧ e₂.nreg 219242 = 0 ∧ e₂.nreg 219243 = 0 ∧
        e₂.nmem = e.nmem ∧ FrameM (fun q => decide (219240 ≤ q ∧ q ≤ 219243)) e e₂ := by
      obtain ⟨e₂, k₂, ex₂, hk₂, w40, w41, w42, w43, m₂⟩ : runsEq P W (block [.copyN 219240 219221, .subN 219241 219223 219221, .constN 219242 0,
            .constN 219243 0]) e 4 e₂,
        e₂.nreg 219240 = pos ∧
          e₂.nreg 219241 = R.NP - 1 - pos ∧ e₂.nreg 219242 = 0 ∧ e₂.nreg 219243 = 0 ∧
          e₂.nmem = e.nmem := by
        exec_block
        all_goals try (config_simp; (try simp only [hpos, E.r223]); omega)
        refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp <;> simp only [hpos, E.r223]
      exact ⟨e₂, k₂, ex₂, hk₂, w40, w41, w42, w43, m₂, auto exec_frameM⟩
    have fr₂ : Frame drvBands e e₂ k₂ := by grind
    have hA₂ : e₂.nreg ALLOC = e.nreg ALLOC := by grind
    have u₂ : agreesOn q e₂ e, (q < 219240 ∨ 219243 < q) := by grind
    have hacc : (e₂.nreg 219222 = 0 ∧ pos = 0 ∧ (if pos = 0 then R.γ₀ else γ) = R.γ₀) ∨
        (0 < pos ∧ AccOK P R e₂ pos (if pos = 0 then R.γ₀ else γ)) := by
      rcases hst with ⟨-, hp0, h22⟩ | ⟨-, hp0, A, -⟩
      · grind
      · right; refine ⟨hp0, ?_⟩
        rwd [ite_eq_right]
        exact auto A.keep
    have hK60 := leaves_length_le hF
    have hγb : R.γ₀ ≤ (if pos = 0 then R.γ₀ else γ) ∧
        (if pos = 0 then R.γ₀ else γ) + 1 ≤ R.γ₀ + 2 * (R.leaves P).length + 1 := by
      grind
    obtain ⟨e₃, k₃, ex₃, hk₃, E₃, A₃, u₃⟩ := auto pcS_exec hsp hM hF e₂
      ex₂.wb_right (auto E.keep fun q hq => f₂.1 q (by
        obtain_b5
        grind)) w40 w41 w42 w43 hacc hγb.1 _ _ _ _
      _ _
      fun hp => by
        rcases hst with ⟨-, hp0, -⟩ | ⟨-, -, -, -, -, hj⟩
        · omega
        · exact hj
    refine ⟨e₃, k₂ + k₃ + 1, if pos = 0 then R.γ₀ else γ + 1, .ifLtN_true (by rw [hpos, E.r223]; omega) (ex₂ ;; ex₃), by omega, ex₃.wb_right, E₃,
      by grind,
      ?_, ?_, by grind, ?_⟩
    all_goals grind
  · rcases hst with ⟨-, hp0, -⟩ | ⟨hi0, hp0, A, h1, h2, -⟩
    · omega
    refine ⟨e, 0 + 2, γ, .ifLtN_false (by rw [hpos, E.r223]; omega) (.skip hw), by omega, hw,
      E, by grind, h1, by omega, by omega, frame_refl _ _ _⟩
