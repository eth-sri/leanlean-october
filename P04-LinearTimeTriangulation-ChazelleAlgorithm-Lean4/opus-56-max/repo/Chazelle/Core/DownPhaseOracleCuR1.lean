module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleCuM4

/-!
# WP-M (E7-B, RAM part 15): one call of the chain cutter, recorded as a slot

* `arcOneC`, `arcTwoAC`, `arcTwoBC`: the ends of the chain arcs of a sub-query in `150001 … 150004`
  (as `arcOne`, `arcTwoA`, `arcTwoB` for the shooter), with the stretch starts `g₀` (in the chain
  walk, `170145`) and `u₀` (in the interior walk, `170146`);
* `cutR cu k`: the cutter's other inputs (descriptor `170078`, `γ`, context handle) into band
  `bCut`, the chain cutter `cu`, and the record of slot `k` (`170200 + 5 k …`: flag, list address,
  number of pieces, `g₀`, `u₀`).

`cutR_exec`: the slot state advances by the valid slot of the call (`SlotSt.add`); the state of
the chain survives (`CEnv`); the frame is that of the interior oracles.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK SweepPrim

@[expose] public section

variable {r τ sh ee eh u L n u₀ g₀ ℓ off k : ℕ}

/-- Registers of bands `17`, `14`, `15` and of the kernel are in the adapter's bands. -/
theorem io_of_band' (h : (170000 ≤ r ∧ r < 180000) ∨ (10000 ≤ r ∧ r < 10500) ∨
    (140000 ≤ r ∧ r < 160000)) : bandOf r ∈ ioBands ∧ r ≠ ALLOC := by
  grind

/-! ## The programs -/

/-- The one chain arc `⟨6 + τ, sh⟩ … ⟨6 + τ + ee, eh⟩`, stretch from `6 + τ` and `u`. -/
def arcOneC : Stmt :=
  block [.constN 170133 6, .addN 150001 170133 170077, .copyN 150002 170034,
    .addN 150003 150001 170035, .copyN 150004 170036, .copyN 170145 150001, .copyN 170146 170033]

/-- The first of two chain arcs: `⟨6 + τ, sh⟩ … ⟨2 L + 6, 0⟩`, stretch from `6 + τ` and `u`. -/
def arcTwoAC : Stmt :=
  block [.constN 170133 6, .addN 150001 170133 170077, .copyN 150002 170034,
    .addN 150003 170089 170133, .constN 150004 0, .copyN 170145 150001, .copyN 170146 170033]

/-- The second of two chain arcs: `⟨6, 0⟩ … ⟨6 + (ee - (2 L - τ)), eh⟩`, stretch from `6` and
`(u + (2 L - τ)) mod n`. -/
def arcTwoBC : Stmt :=
  block [.constN 170133 6, .copyN 150001 170133, .constN 150002 0, .subN 170142 170089 170077,
      .subN 170143 170035 170142, .addN 150003 170133 170143, .copyN 150004 170036,
      .copyN 170145 170133, .addN 170146 170033 170142] ;;
    .ifLtN 170146 170010 .skip (block [.subN 170146 170146 170010])

/-- The registers an arc block of the cutter writes. -/
def BarcC (r : ℕ) : Bool :=
  decide (150000 ≤ r ∧ r < 150014) ||
    decide (r = 170133 ∨ r = 170142 ∨ r = 170143 ∨ r = 170145 ∨ r = 170146)

attribute [grind =] BarcC

theorem wr_arcOneC : wr BarcC arcOneC = true := by decide
theorem wr_arcTwoAC : wr BarcC arcTwoAC = true := by decide

theorem barcC_io (h : BarcC r = true) : bandOf r ∈ ioBands ∧ r ≠ ALLOC :=
  auto io_of_band'

/-- The cutter's inputs other than the arc ends. -/
def cuSetL : List (ℕ × ℕ) := [(150000, 170078), (150009, 170009), (150013, 170013)]

/-- **One call of the chain cutter.** -/
def cutI (cu : Stmt) : Stmt := block (copies cuSetL) ;; cu

/-- **Recording slot `k`**: flag, list address, number of pieces, stretch starts. -/
def recS (k : ℕ) : Stmt :=
  block [.constN (170200 + 5 * k) 1, .copyN (170201 + 5 * k) 150010,
    .loadN (170202 + 5 * k) 150010, .copyN (170203 + 5 * k) 170145,
    .copyN (170204 + 5 * k) 170146]

/-- **One call of the chain cutter, recorded as slot `k`.** -/
def cutR (cu : Stmt) (k : ℕ) : Stmt := cutI cu ;; recS k

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

section
variable (c : Config) (hw : WordsBounded W c) (h77 : c.nreg 170077 = τ)
include hw h77

theorem arcOneC_exec
    (h34 : c.nreg 170034 = sh) (h35 : c.nreg 170035 = ee)
    (h36 : c.nreg 170036 = eh) (h33 : c.nreg 170033 = u) (hW : 6 + τ + ee ≤ W) :
    runsEq P W arcOneC c 7 c', c'.nreg 150001 = 6 + τ ∧ c'.nreg 150002 = sh ∧
      c'.nreg 150003 = 6 + τ + ee ∧ c'.nreg 150004 = eh ∧ c'.nreg 170145 = 6 + τ ∧
      c'.nreg 170146 = u ∧ FrameB BarcC c c' := by
  suffices h : ∃ c' k, Exec P W arcOneC c c' k ∧ k = 7 ∧ c'.nreg 150001 = 6 + τ ∧
      c'.nreg 150002 = sh ∧ c'.nreg 150003 = 6 + τ + ee ∧ c'.nreg 150004 = eh ∧
      c'.nreg 170145 = 6 + τ ∧ c'.nreg 170146 = u by
    obtain ⟨c', k, e, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨c', k, e, h1, h2, h3, h4, h5, h6, h7, exec_frameB e wr_arcOneC⟩
  exec_block
  all_goals grind

theorem arcTwoAC_exec
    (h34 : c.nreg 170034 = sh) (h89 : c.nreg 170089 = 2 * L)
    (h33 : c.nreg 170033 = u) (hW : 2 * L + 6 ≤ W) (hτ : 6 + τ ≤ W) :
    runsEq P W arcTwoAC c 7 c', c'.nreg 150001 = 6 + τ ∧ c'.nreg 150002 = sh ∧
      c'.nreg 150003 = 2 * L + 6 ∧ c'.nreg 150004 = 0 ∧ c'.nreg 170145 = 6 + τ ∧
      c'.nreg 170146 = u ∧ FrameB BarcC c c' := by
  suffices h : ∃ c' k, Exec P W arcTwoAC c c' k ∧ k = 7 ∧ c'.nreg 150001 = 6 + τ ∧
      c'.nreg 150002 = sh ∧ c'.nreg 150003 = 2 * L + 6 ∧ c'.nreg 150004 = 0 ∧
      c'.nreg 170145 = 6 + τ ∧ c'.nreg 170146 = u by
    obtain ⟨c', k, e, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨c', k, e, h1, h2, h3, h4, h5, h6, h7, exec_frameB e wr_arcTwoAC⟩
  exec_block
  all_goals grind

theorem arcTwoBC_exec
    (h35 : c.nreg 170035 = ee) (h36 : c.nreg 170036 = eh)
    (h89 : c.nreg 170089 = 2 * L) (h33 : c.nreg 170033 = u) (h10 : c.nreg 170010 = n)
    (hu : u < n) (hL₁ : 2 * L - τ < n) (hW : 6 + ee ≤ W) (hnW : 2 * n ≤ W) :
    runs P W arcTwoBC c 12 c', c'.nreg 150001 = 6 ∧ c'.nreg 150002 = 0 ∧
      c'.nreg 150003 = 6 + (ee - (2 * L - τ)) ∧ c'.nreg 150004 = eh ∧ c'.nreg 170145 = 6 ∧
      c'.nreg 170146 = (u + (2 * L - τ)) % n ∧ FrameB BarcC c c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, a1, a2, a3, a4, a45, a46, a10⟩ : runsEq P W (block [.constN 170133 6, .copyN 150001 170133, .constN 150002 0, .subN 170142 170089 170077,
        .subN 170143 170035 170142, .addN 150003 170133 170143, .copyN 150004 170036,
        .copyN 170145 170133, .addN 170146 170033 170142]) c 9 c₁,
    c₁.nreg 150001 = 6 ∧ c₁.nreg 150002 = 0 ∧ c₁.nreg 150003 = 6 + (ee - (2 * L - τ)) ∧
      c₁.nreg 150004 = eh ∧ c₁.nreg 170145 = 6 ∧ c₁.nreg 170146 = u + (2 * L - τ) ∧
      c₁.nreg 170010 = n := by
    exec_block <;> config_simp <;> grind
  have w₁ := e₁.wb_right
  have hwr : wr BarcC (block [.constN 170133 6, .copyN 150001 170133, .constN 150002 0,
      .subN 170142 170089 170077, .subN 170143 170035 170142, .addN 150003 170133 170143,
      .copyN 150004 170036, .copyN 170145 170133, .addN 170146 170033 170142]) = true := by decide
  have F₁ := exec_frameB e₁ hwr
  by_cases hlt : c₁.nreg 170146 < c₁.nreg 170010
  · refine ⟨c₁, _, e₁ ;; .ifLtN_true hlt (.skip w₁), by omega, a1, a2, a3, a4, a45, ?_, ?_⟩
    · rwd [a46, Nat.mod_eq_of_lt]
    omega
  · have hwr2 : wr BarcC (block [.subN 170146 170146 170010]) = true := by decide
    obtain ⟨c₂, k₂, e₂, hk₂, b46, b⟩ : runsEq P W (block [.subN 170146 170146 170010]) c₁ 1 c₂,
      c₂.nreg 170146 = c₁.nreg 170146 - c₁.nreg 170010 ∧
        keeps c₂ c₁ [170146] := by
      exec_block
      grind
    refine ⟨c₂, _, e₁ ;; .ifLtN_false hlt e₂, by omega, by grind,
      by grind, by grind,
      by grind, by grind, ?_, F₁.trans (exec_frameB e₂ hwr2)⟩
    rw [b46, a46, a10, auto Nat.mod_eq_sub_mod, auto Nat.mod_eq_of_lt]

end

theorem cuSet_exec (c : Config) (hw : WordsBounded W c) :
    ∃ c', Exec P W (block (copies cuSetL)) c c' 3 ∧ c'.nreg 150000 = c.nreg 170078 ∧
      c'.nreg 150009 = c.nreg 170009 ∧ c'.nreg 150013 = c.nreg 170013 ∧
      keeps c' c [150000, 150009, 150013] ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  obtain ⟨c'⟩ := copies_exec (P := P) cuSetL c hw
    (by grind [cuSetL])
    (by simp [cuSetL])
  grind [cuSetL]

theorem recS_exec (k : ℕ) (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W) :
    runsEq P W (recS k) c 5 c', c'.nreg (170200 + 5 * k) = 1 ∧
      slotAt c' k = ⟨c.nreg 150010, c.nmem (c.nreg 150010), c.nreg 170145, c.nreg 170146⟩ ∧
      (agreesOn r c' c, (r < 170200 + 5 * k ∨ 170205 + 5 * k ≤ r)) ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  have e1 := Exec.constN (P := P) hw (170200 + 5 * k) 1 hW
  have e2 := Exec.copyN (P := P) e1.wb_right (170201 + 5 * k) 150010
  have e3 := Exec.loadN (P := P) e2.wb_right (170202 + 5 * k) 150010
  have e4 := Exec.copyN (P := P) e3.wb_right (170203 + 5 * k) 170145
  have e5 := Exec.copyN (P := P) e4.wb_right (170204 + 5 * k) 170146
  have e := Exec.block_cons e1 (Exec.block_cons e2 (Exec.block_cons e3 (Exec.block_cons e4
    (Exec.block_cons e5 (Exec.block_nil e5.wb_right)))))
  refine (by grind [slotAt, recS])
  all_goals grind [slotAt]

/-- **One call of the chain cutter at a chain arc of a stretch, recorded as slot `k`.** -/
theorem cutR_exec {cu : Stmt} {G H : ℕ → ℕ}
    (hcu : CutterOK cu oracleBands G H O.gradeCtx OkModel) (c : Config) (hw : WordsBounded W c)
 {h1 : 1 ≤ L} {h2 : L + 1 ≤ P.sheared.n} (hC : CEnv P W O s u L h1 h2 c)
    {sa ea : WPos} {Ap : Set Point}
    (ha1 : c.nreg 150001 = sa.edge) (ha2 : c.nreg 150002 = sa.hgt)
    (ha3 : c.nreg 150003 = ea.edge) (ha4 : c.nreg 150004 = ea.hgt)
    (harc : CArc P.sheared (ch P.sheared u L h1 h2) sa ea s.γ Ap)
 (hg : c.nreg 170145 = g₀) (hu₀ : c.nreg 170146 = u₀)
    (hSt : Stretch P.sheared (ch P.sheared u L h1 h2) u₀ g₀ ℓ)
    (hoff : u₀ = (s.e₁ + off) % P.sheared.n)
    (hsa : g₀ ≤ (ch P.sheared u L h1 h2).model.key P.sheared sa)
    (hea : (ch P.sheared u L h1 h2).model.key P.sheared ea ≤ g₀ + ℓ)
    (hlt : (ch P.sheared u L h1 h2).model.key P.sheared sa <
      (ch P.sheared u L h1 h2).model.key P.sheared ea)
 (hk : k < 4) {V0 : ℝ}
    (hT : SlotSt P (H s.γ) (G s.γ) s.e₁ V0
      (s.e₁ + off - g₀ + (ch P.sheared u L h1 h2).model.key P.sheared sa) k c)
    (hroom : c.nreg ALLOC + G s.γ + 10 ≤ W) :
    ∃ c' k', Exec P W (cutR cu k) c c' k' ∧ k' ≤ G s.γ + 8 ∧
      SlotSt P (H s.γ) (G s.γ) s.e₁ V0
        (s.e₁ + off - g₀ + (ch P.sheared u L h1 h2).model.key P.sheared ea) (k + 1) c' ∧
      CEnv P W O s u L h1 h2 c' ∧ Frame ioBands c c' k' ∧
      (agreesOn r c' c, 170000 ≤ r → r < 180000 → (r < 170200 + 5 * k ∨ 170205 + 5 * k ≤ r)) := by
  have hS := hC.env
  have_hQ_2
  set_C
  -- the inputs
  obtain ⟨c₁, e₁, i0, i9, i13, r₁, rr₁, m₁, rm₁⟩ := cuSet_exec (P := P) c hw
  have k₁ : agreesOn r c₁ c, 170000 ≤ r := fun r hr =>
    auto r₁ r
  have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC := auto r₁
  have F₁ : Frame ioBands c c₁ 3 := by
    grind
  have_S₁_2
  have D₁ : DescOK P c₁.nmem (c₁.nreg 150000) C (c₁.nreg ALLOC) := by
    rw [i0, m₁, hA₁]; exact hC.desc
  obtain ⟨hMD, hMWF, -⟩ := D₁
  obtain ⟨hctx⟩ := S₁.ctx
  obtain ⟨sP, eP, sE, eE, sI', eI, hwt, -⟩ := harc
  have b1 : c₁.nreg 150001 = sa.edge := by grind
  have b2 : c₁.nreg 150002 = sa.hgt := by grind
  have b3 : c₁.nreg 150003 = ea.edge := by grind
  have b4 : c₁.nreg 150004 = ea.hgt := by grind
  have e1 : rd c₁ bCut 1 = sa.edge := b1
  have e2 : rd c₁ bCut 2 = sa.hgt := b2
  have e3 : rd c₁ bCut 3 = ea.edge := b3
  have e4 : rd c₁ bCut 4 = ea.hgt := b4
  have hsa' : (⟨c₁.nreg 150001, c₁.nreg 150002⟩ : WPos) = sa := by rw [b1, b2]
  have hea' : (⟨c₁.nreg 150003, c₁.nreg 150004⟩ : WPos) = ea := by rw [b3, b4]
  have h9 : c₁.nreg 150009 = s.γ := by rw [i9]; exact hS.r9
  have h13 : c₁.nreg 150013 = s.h := by rw [i13]; exact hS.r13
  -- the chain cutter
  obtain ⟨c₂, k₂, e₂, hk₂, hpost, F₂⟩ := hcu P W c₁ e₁.wb_right ⟨hS.good, hS.hW,
    by show O.gradeCtx.holds P c₁.nmem (c₁.nreg 150013) (c₁.nreg ALLOC); grind,
    by show c₁.nreg 150009 ≤ O.gradeCtx.cap P c₁.nmem (c₁.nreg 150013); grind,
    hMWF, C.model, hMD, okModel_sub hS.good,
    by grind,
    by grind,
    by omega,
    by omega,
    by grind,
    by grind,
    by show _ ≤ c₁.nreg 150009; grind⟩
    (by show c₁.nreg ALLOC + G (c₁.nreg 150009) ≤ W
        grind)
  have hp := hpost C.model hMD
  simp only [e1, e2, e3, e4, show rd c₁ bCut 9 = s.γ from h9] at hp
  obtain ⟨-, hLE, hqG, hq1, h0, hl, hc, ht, hk0, hk1, hpp, hkd⟩ := hp
  have g₂ : agreesOn r c₂ c₁, 170000 ≤ r → r < 180000 := fun r h1 h2 =>
    F₂.1 r (by unfold bandOf; rw [show r / 10000 = 17 by omega]; decide)
      (by unfold ALLOC; omega)
  have hA₂ := F₂.2.2.2.2.2.1
  obtain ⟨c₃, k₃, e₃, hk₃, f3, sl3, r₃, rr₃, m₃, rm₃, o₃⟩ := auto recS_exec (P := P) k c₂ e₂.wb_right
  have g146 : c₂.nreg 170146 = u₀ := by rw [auto g₂, auto k₁]; omega
  rw [show c₂.nreg 170145 = g₀ by rw [auto g₂, auto k₁]; omega, g146] at sl3
  have hk₂' : k₂ ≤ G s.γ := by
    have := hk₂; simp only [rd, bandReg, bCut] at this; rw [← h9]; omega
  refine ⟨c₃, _, (e₁ ;; e₂) ;; e₃, by omega, (auto hT.keep (fun r h1 h2 => by rwd [g₂, k₁])
          fun a ha => by rwd [F₂.2.2.1, m₁]).add hk r₃ f3 m₃ (show SlotOK P c₂.nmem (c₂.nreg ALLOC) (H s.γ) s.e₁
      (s.e₁ + off - g₀ + C.model.key P.sheared sa)
      (s.e₁ + off - g₀ + C.model.key P.sheared ea) (slotAt c₃ k) by
        rw [sl3]
        exact ⟨C, ℓ, off, sa, ea, hSt, hoff, rfl, hq1, hLE, h0, hl, hc, ht,
          fun i hi => ⟨(hpp i hi).1, (hpp i hi).2.1, (hpp i hi).2.2.1, (hpp i hi).2.2.2, hkd i hi,
            hk0 i hi, hk1 i hi⟩, hsa, hea, hlt, rfl, rfl⟩) (by rwa [sl3]), ((auto hC.keep (fun r hr => by
          rw [k₁ r (by unfold CRegs at hr; omega)]) fun a _ => by rw [m₁]).keep
        (fun r hr => g₂ r (by unfold CRegs at hr; omega) (by unfold CRegs at hr; omega))
        F₂.2.2.1 hA₂).keep (fun r hr => r₃ r (Or.inl (by
        unfold CRegs at hr; omega))) (fun a _ => by rw [m₃]) (by rw [r₃ _ (Or.inl (by unfold ALLOC; omega))]),
    ((F₁.trans (F₂.mono oracleBands_sub_io le_rfl)).trans (frameIO_of_frameB
      (B := fun r => decide (170200 + 5 * k ≤ r ∧ r < 170205 + 5 * k))
      (fun r hr => io_of_band' (Or.inl (by simp at hr; omega)))
      ⟨fun r hr => r₃ r (by simp at hr; omega), fun r _ => by rw [rr₃], m₃, rm₃, o₃⟩ k₃)).mono (by simp) le_rfl,
    fun r h1 h2 hr => ?_⟩
  rw [r₃ r hr, g₂ r h1 h2, k₁ r h1]
