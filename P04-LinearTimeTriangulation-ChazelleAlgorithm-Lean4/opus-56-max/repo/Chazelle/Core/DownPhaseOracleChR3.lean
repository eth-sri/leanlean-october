module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleChR2
public import Chazelle.Core.ShotListG

/-!
# WP-M (E7-B, RAM part 7): the descriptor of the chain of a stretch

`chainI = topCh ; betaI ; sI ; tauI ; descI` builds, for a stretch of the interior walk (`u` in
`170033`, `L` in `170037`), the chain `C = ch Q u L` and its model descriptor:

* `170089 := 2 L`, `170076 := sideS` (`sI`), `170077 := τ = tau Q u L` (`tauI`, the tour offset
  from which the interior walk reads the chain model walk);
* `descI`: the model descriptor at the allocator `B` (`170078`): `0`, the host handle `A₀`
  (`Host.whole n`), `cs`, `L`, `T`, the orientation bit (six words, the allocator raised by `6`).

`CEnv`: the state after `chainI` (`chainI_exec`); `DescOK`: the descriptor is well formed, of the
chain model of `C`, with a regular host, and survives memory changes above the allocator.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK WalkKey SweepPrim

@[expose] public section

/-! ## The programs -/

variable {m m' : ℕ → ℕ} {B E E' A₀ u L : ℕ} {C : Chain} {h1 : 1 ≤ L}

/-- `170089 := 2 L`; `170076 := S = sideS β` (`T` if the bit is set, else `2 L - T`). -/
def sI : Stmt :=
  block [.addN 170089 170037 170037] ;;
    .ifLtN 170075 170011 (block [.subN 170076 170089 170074]) (block [.copyN 170076 170074])

/-- `170077 := τ = (J + 2 L - S) mod 2 L` (`J = 0` if `LeftInside`, else `L`). -/
def tauI : Stmt :=
  .ifLtN 170014 170011 (block [.copyN 170077 170037]) (block [.constN 170077 0]) ;;
    block [.addN 170077 170077 170089, .subN 170077 170077 170076] ;;
      .ifLtN 170077 170089 .skip (block [.subN 170077 170077 170089])

/-- The model descriptor of the chain at the allocator (`170078`). -/
def descI : Stmt :=
  block [.copyN 170078 9999, .storeN 170078 170012,
    .addN 170090 170078 170011, .storeN 170090 170015,
    .addN 170090 170090 170011, .storeN 170090 170038,
    .addN 170090 170090 170011, .storeN 170090 170037,
    .addN 170090 170090 170011, .storeN 170090 170074,
    .addN 170090 170090 170011, .storeN 170090 170075,
    .constN 170091 6, .addN 9999 9999 170091]

/-- **The chain of a stretch and its descriptor.** -/
def chainI : Stmt := topCh ;; betaI ;; sI ;; tauI ;; descI

/-! ## The descriptor -/

/-- **The descriptor at `B` is the model descriptor of the chain model of `C`**, well formed below
`E`, with a regular host. -/
def DescOK (P : Polygon) (m : ℕ → ℕ) (B : ℕ) (C : Chain) (E : ℕ) : Prop :=
  ModelDescAt m B P.sheared C.model ∧ ModelDescWF P E m B ∧ ShotListG.HReg P m B

/-- **The descriptor survives** memory changes at or above its bound. -/
theorem DescOK.keep {P : Polygon} (h : DescOK P m B C E)
    (he : sameBelow E m' m) (hE : E ≤ E') : DescOK P m' B C E' := by
  obtain ⟨hMD, hwf, hreg⟩ := h
  obtain ⟨hwf', hMD'⟩ := auto ShotListG.modelDescG_keep
  exact ⟨hMD', hwf', ShotListG.hreg_keep hwf hMD hreg he⟩

/-- **The descriptor of the chain of a stretch**, from its six words. -/
theorem descOK_of {P : Polygon} (hG : P.GoodEnv)
 {h2 : L + 1 ≤ P.sheared.n} (hu : u < P.sheared.n) (hH : HostAt m A₀ (Host.whole P.n))
    (hA : A₀ + 8 ≤ B) (hBE : B + 6 ≤ E) (m0 : m B = 0) (m1 : m (B + 1) = A₀)
    (m2 : m (B + 2) = cStart P.sheared u L) (m3 : m (B + 3) = L)
    (m4 : m (B + 4) = (ch P.sheared u L h1 h2).topIdx)
    (m5 : m (B + 5) = 1 ↔ (ch P.sheared u L h1 h2).sideBeta = true) :
    DescOK P m B (ch P.sheared u L h1 h2) E := by
  have_hQ_2
  have hpoly : (Host.whole P.n).poly P.sheared = P.sheared := by
    have := auto L41.poly_whole P.sheared; grind
  have hCD : ChainDescAt m (B + 1) P.sheared (Host.whole P.n) (ch P.sheared u L h1 h2) :=
    ⟨by grind, by rw [hpoly]; rfl, m2, m3, m4, m5⟩
  have huniq : ∀ H C, ChainDescAt m (B + 1) P.sheared H C → H = Host.whole P.n := fun H C hC =>
    auto NFLoc.hostAt_unique hC.1
  refine ⟨auto Or.inl, ⟨by omega, fun _ => ⟨by omega, fun H C hC => ?_⟩⟩,
    fun _ H C hC => ?_⟩
  · have e := huniq H C hC
    subst e
    refine ⟨by simp [Host.whole], L41.hostWF_whole (by omega), by rw [m1]; simp [Host.whole]; omega, ?_⟩
    rw [hC.2.1, hpoly, ← hC.2.2.1, m2]
    exact cStart_lt hu
  · rw [huniq H C hC, hQ]; exact L41.hostRegular_whole (by omega)

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

section
variable (c : Config) (hw : WordsBounded W c) (hS : SEnv P W O s c)
include hw hS

/-- **The tour start.** -/
theorem sI_exec
    (hL : c.nreg 170037 = C.m) (hT : c.nreg 170074 = C.topIdx) (hb1 : c.nreg 170075 ≤ 1)
    (hb : c.nreg 170075 = 1 ↔ C.sideBeta = true) (hmn : C.m + 1 ≤ P.n) :
    runs P W sI c 4 c', c'.nreg 170089 = 2 * C.m ∧
      c'.nreg 170076 = C.sideS C.sideBeta ∧ c'.nmem = c.nmem ∧
      keeps c' c [170089, 170076] := by
  have_hW
  refine spec_seq ?_
  exec_block
  · omega
  by_cases h : c.nreg 170075 < c.nreg 170011
  · have hf : C.sideBeta = false := by
      cases hc : C.sideBeta
      · rfl
      · have := hb.2 hc; rw [hS.r11] at h; omega
    refine_spec_ifLtN_true_3
    grind [Chain.sideS]
  · have ht := hb.1 (by rw [hS.r11] at h; omega)
    refine_spec_ifLtN_false
    grind [Chain.sideS]

/-- **The tour offset** of the interior walk's pass. -/
theorem tauI_exec
    {h2 : L + 1 ≤ P.sheared.n} (hL : c.nreg 170037 = L) (h89 : c.nreg 170089 = 2 * L)
    (h76 : c.nreg 170076 = (ch P.sheared u L h1 h2).sideS (ch P.sheared u L h1 h2).sideBeta) :
    runs P W tauI c 8 c', c'.nreg 170077 = tau P.sheared u L h1 h2 ∧
      c'.nmem = c.nmem ∧ keeps c' c [170077] := by
  have_hW
  have_hQ_2
  have hSle := (ch P.sheared u L h1 h2).sideS_lt (ch P.sheared u L h1 h2).sideBeta
  rw [ch_m] at hSle
  -- the start of the tour position
  obtain ⟨c₁, k₁, e₁, hk₁, a77, r₁, m₁⟩ : runs P W (.ifLtN 170014 170011 (block [.copyN 170077 170037]) (block [.constN 170077 0])) c 3 c₁,
    c₁.nreg 170077 = jStart P.sheared L ∧ keeps c₁ c [170077] ∧
      c₁.nmem = c.nmem := by
    by_cases h : c.nreg 170014 < c.nreg 170011
    · have hL' : ¬ P.sheared.LeftInside := fun h' => by
        have := hS.lb.2 h'; rw [hS.r11] at h; omega
      refine spec_ifLtN_true h ?_
      exec_block
      grind [jStart]
    · have hL' := hS.lb.1 (by rw [hS.r11] at h; have := hS.lb1; omega)
      refine spec_ifLtN_false h ?_
      exec_block
      all_goals grind [jStart]
  have hJ : jStart P.sheared L ≤ L := by grind [jStart]
  have w₁ := e₁.wb_right
  have b89 : c₁.nreg 170089 = 2 * L := by grind
  have b76 : c₁.nreg 170076 = (ch P.sheared u L h1 h2).sideS (ch P.sheared u L h1 h2).sideBeta := by
    grind
  have htau : tau P.sheared u L h1 h2 = (jStart P.sheared L + 2 * L -
      (ch P.sheared u L h1 h2).sideS (ch P.sheared u L h1 h2).sideBeta) % (2 * L) := rfl
  obtain ⟨c₂, k₂, e₂, hk₂, hτ, r₂, m₂⟩ : runs P W (block [.addN 170077 170077 170089, .subN 170077 170077 170076] ;;
        .ifLtN 170077 170089 .skip (block [.subN 170077 170077 170089])) c₁ 5 c₂,
    c₂.nreg 170077 = tau P.sheared u L h1 h2 ∧ keeps c₂ c₁ [170077] ∧
      c₂.nmem = c₁.nmem := by
    refine spec_seq ?_
    exec_block
    · omega
    by_cases h : jStart P.sheared L + 2 * L -
        (ch P.sheared u L h1 h2).sideS (ch P.sheared u L h1 h2).sideBeta < 2 * L
    · refine spec_ifLtN_true (by grind) ?_
      refine spec_skip ‹_› ⟨by omega, ?_, fun r hr => ?_, rfl⟩
      · config_simp; rw [a77, b89, b76, htau, Nat.mod_eq_of_lt h]
      · simp only [Config.nreg_mk, upd, ite_eq_right hr]
    · refine_spec_ifLtN_false
      refine ⟨by omega, ?_, fun r hr => ?_, rfl⟩
      · config_simp; rwd [a77, b89, b76, htau, Nat.mod_eq_sub_mod,
          Nat.mod_eq_of_lt (by grind [jStart])]
      · simp only [Config.nreg_mk, upd, ite_eq_right hr]
  refine ⟨c₂, _, e₁ ;; e₂, by omega, hτ, by grind, fun r hr => ?_⟩
  rw [r₂ r hr, r₁ r hr]

/-- **The descriptor.** -/
theorem descI_exec
    (hAW : c.nreg ALLOC + 6 ≤ W) :
    runsEq P W descI c 14 c', c'.nreg 170078 = c.nreg ALLOC ∧
      c'.nreg ALLOC = c.nreg ALLOC + 6 ∧
      c'.nmem (c.nreg ALLOC) = 0 ∧ c'.nmem (c.nreg ALLOC + 1) = s.A₀ ∧
      c'.nmem (c.nreg ALLOC + 2) = c.nreg 170038 ∧ c'.nmem (c.nreg ALLOC + 3) = c.nreg 170037 ∧
      c'.nmem (c.nreg ALLOC + 4) = c.nreg 170074 ∧ c'.nmem (c.nreg ALLOC + 5) = c.nreg 170075 ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      keeps c' c [170078, 170090, 170091, ALLOC] ∧
      sameRest c' c := by
  rw [show ALLOC = 9999 from rfl] at hAW ⊢
  have h11 := hS.r11
  exec_block
  all_goals first | omega | (grind; omega) | (config_simp; omega) | skip
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by grind, by grind, rfl, rfl,
    rfl⟩
  all_goals simp only [Config.nreg_mk, Config.nmem_mk, h11, hS.r12, hS.r15]
  all_goals simp (disch := omega) only [Machine.upd_apply, ite_eq_left, ite_eq_right, ↓reduceIte]

end

/-! ## The whole chain -/

/-- The registers `chainI` writes (besides the allocator). -/
def Bchain (r : ℕ) : Bool :=
  decide (170038 ≤ r ∧ r < 170042) || decide (170046 ≤ r ∧ r < 170070) ||
    decide (170074 ≤ r ∧ r < 170092) || Bk r

attribute [grind =] Bchain

theorem wr_chain4 : wr Bchain (topCh ;; betaI ;; sI ;; tauI) = true := by
  decide

/-- The registers the state of a chain consists of. -/
def CRegs (r : ℕ) : Prop :=
  (170000 ≤ r ∧ r < 170030) ∨ (170033 ≤ r ∧ r < 170039) ∨ (170074 ≤ r ∧ r < 170080) ∨
    r = 170089

attribute [grind =] CRegs

/-- **The state after `chainI`** for the stretch of `L` edges of the interior walk from `u`. -/
structure CEnv (P : Polygon) (W : ℕ) (O : OracleIface) (s : Stat) (u L : ℕ) (h1 : 1 ≤ L)
    (h2 : L + 1 ≤ P.sheared.n) (c : Config) : Prop where
  env : SEnv P W O s c
  hu : u < P.n
  r33 : c.nreg 170033 = u
  r37 : c.nreg 170037 = L
  r38 : c.nreg 170038 = cStart P.sheared u L
  r74 : c.nreg 170074 = (ch P.sheared u L h1 h2).topIdx
  r75 : c.nreg 170075 = 1 ↔ (ch P.sheared u L h1 h2).sideBeta = true
  r75' : c.nreg 170075 ≤ 1
  r76 : c.nreg 170076 = (ch P.sheared u L h1 h2).sideS (ch P.sheared u L h1 h2).sideBeta
  r77 : c.nreg 170077 = tau P.sheared u L h1 h2
  r79 : c.nreg 170079 = (cStart P.sheared u L + (ch P.sheared u L h1 h2).topIdx) % P.sheared.n
  r89 : c.nreg 170089 = 2 * L
  desc : DescOK P c.nmem (c.nreg 170078) (ch P.sheared u L h1 h2) (c.nreg ALLOC)
  dlo : s.A₀ + 8 ≤ c.nreg 170078

/-- **The state of a chain survives** steps that keep its registers, the memory below the
allocator, and do not lower the allocator. -/
theorem CEnv.keep {u L : ℕ} {h1 : 1 ≤ L} {h2 : L + 1 ≤ P.sheared.n} {c c' : Config}
    (h : CEnv P W O s u L h1 h2 c) (hr : agreesOn r c' c, CRegs r)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (ha : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    CEnv P W O s u L h1 h2 c' := by
  refine ⟨auto h.env.keep, h.hu, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind [r33]
  · grind [r37]
  · grind [r38]
  · grind [r74]
  · grind [r75]
  · grind [r75']
  · grind [r76]
  · grind [r77]
  · grind [r79]
  · grind [r89]
  · rw [auto hr]; exact h.desc.keep hm ha
  · rw [auto hr]; exact h.dlo

/-- **The chain of a stretch and its descriptor.** -/
theorem chainI_exec (c : Config) (hw : WordsBounded W c) (hS : SEnv P W O s c)
    (hu : c.nreg 170033 = u) (hL : c.nreg 170037 = L) (hun : u < P.n) (h1 : 1 ≤ L)
    (h2 : L + 1 ≤ P.sheared.n) (hcap : L ≤ 2 ^ (s.m₀ s.h - 1)) (hAW : c.nreg ALLOC + 6 ≤ W) :
    ∃ c' k, Exec P W chainI c c' k ∧ k ≤ 1204 * Nat.log 2 (2 * L) + 2500 ∧ 14 ≤ k ∧
      CEnv P W O s u L h1 h2 c' ∧ c'.nreg 170078 = c.nreg ALLOC ∧
      c'.nreg ALLOC = c.nreg ALLOC + 6 ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bchain r = false → r ≠ ALLOC) ∧
      (∀ r, Bchain r = false → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧
      c'.output = c.output := by
  have_hQ_2
  set_C
  obtain ⟨c₁, k₁, e₁, hk₁, S₁, a38, a79n, a74, a79, F₁⟩ := auto topCh_exec c
  have f₁ := F₁.1
  obtain ⟨c₂, k₂, e₂, hk₂, b75', b75, m₂, F₂⟩ := betaI_exec c₁ e₁.wb_right S₁ (C := C) rfl a74
    (by rw [← a79]; rfl)
  have f₂ := F₂.1
  have S₂ : SEnv P W O s c₂ := auto S₁.keep
  have b37 : c₂.nreg 170037 = C.m := by
    rwd [f₂, f₁]; exact hL
  obtain ⟨c₃, k₃, e₃, hk₃, d89, d76, m₃, r₃⟩ := auto sI_exec c₂ e₂.wb_right
  have S₃ := auto S₂.keep fun r r1 r2 => auto r₃ r
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := auto tauI_exec c₃ e₃.wb_right
  have S₄ : SEnv P W O s c₄ := auto S₃.keep
  have F₄ := exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄) wr_chain4
  have hA4 : c₄.nreg ALLOC = c.nreg ALLOC := auto F₄.1
  obtain ⟨c₅, k₅, e₅, hk₅, g78, gA, g0, g1, g2, g3, g4, g5, gm, gr, grr⟩ :=
    auto descI_exec c₄ e₄.wb_right
  -- register values at `c₄`
  have q33 : c₄.nreg 170033 = u := by grind
  have q75 : c₄.nreg 170075 = c₂.nreg 170075 := by
    grind
  have hm4 := F₄.2.2.1
  have S₅ := auto S₄.keep fun r r1 r2 => auto gr r
  have hal := S₄.alloc
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, by omega, ⟨S₅, hun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by omega, by omega, by grind, fun r hr hra => ?_, fun r hr => ?_,
    by grind⟩
  · grind
  · grind
  · grind
  · grind
  · rw [auto gr, q75]; omega
  · rw [auto gr, q75]; omega
  · grind
  · grind
  · grind
  · grind
  · rw [g78, gA]
    refine descOK_of S₄.good (by omega)
      (S₅.hostAt) hal (by omega) g0 g1 ?_ ?_ ?_ ?_
    · grind
    · grind
    · grind
    · rw [g5, q75]; omega
  all_goals grind
