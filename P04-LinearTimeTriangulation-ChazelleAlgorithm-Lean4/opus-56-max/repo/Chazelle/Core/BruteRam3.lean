module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.BruteRam2
public import Chazelle.Core.NFLocateHost

/-!
# WP-K on the RAM, part 3: the set-up phase

`setupS = initS ; topS ; bitS ; sS ; descS`: the constants, the top index, the orientation bit,
the tour start `S`, and the host `Host.whole n` at `A₀` with the model descriptor of the chain at
`A₀ + 4` (`DescMem`, `descMem_model`).  `setup_exec` states the result as the register context
`Ctx` and the memory facts.
-/

namespace Chazelle.Core.Brute

open Machine Machine.Stmt Programs SignK

@[expose] public section

/-! ## The orientation bit and the tour start -/

variable {P : Polygon} {W p v A₀ E a γ : ℕ} {C : Chain} {m m' : ℕ → ℕ}

theorem bitS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hW8 : 8 ≤ W)
 (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (c : Config)
    (hw : WordsBounded W c) (h0 : c.nreg 180000 = C.s) (h10 : c.nreg 180010 = P.n)
    (h11 : c.nreg 180011 = 1) (h13 : c.nreg 180013 = C.topIdx) (h28 : c.nreg 180028 = 0) :
    runs P W bitS c 1602 c', FrameB Bbit c c' ∧ c'.nreg 180014 ≤ 1 ∧
      (c'.nreg 180014 = 1 ↔ C.sideBeta = true) := by
  by_cases hT : 0 < C.topIdx
  · obtain ⟨c', k, e, hk, F, b, hb⟩ := auto bitGen_exec hG hW hW8 hC hsn hT c
    exact ⟨c', _, auto .ifLtN_true, by omega, F, b, hb⟩
  · refine ⟨_, _, auto .ifLtN_false _ (auto Exec.constN hw 180014 0), by omega,
      ⟨fun r hr => ?_, fun r _ => rfl, rfl, rfl, rfl⟩, by simp, ?_⟩
    · grind
    · rwd [sideBeta_of_top_zero]; simp

/-- The tour start: `S = T` if the bit is set, else `2m - T`. -/
def sS : Stmt := .ifLtN 180014 180011 (.instr (.subN 180015 180012 180013))
  (.instr (.copyN 180015 180013))

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem sS_exec
    (h11 : c.nreg 180011 = 1) (h12 : c.nreg 180012 = 2 * C.m) (h13 : c.nreg 180013 = C.topIdx)
    (hb : c.nreg 180014 ≤ 1) (hbit : c.nreg 180014 = 1 ↔ C.sideBeta = true) :
    runs P W sS c 3 c', c'.nreg 180015 = tS C ∧
      FrameB (fun r => decide (r = 180015)) c c' := by
  have fr : ∀ v, FrameB (fun r => decide (r = 180015)) c
      { c with nreg := upd c.nreg 180015 v } := by grind
  by_cases h : c.nreg 180014 < 1
  · refine ⟨_, _, auto .ifLtN_true _ (Exec.subN hw 180015 180012 180013),
      by omega, ?_, fr _⟩
    grind [Chain.sideS, tS]
  · refine ⟨_, _, auto .ifLtN_false _ (Exec.copyN hw 180015 180013),
      by omega, ?_, fr _⟩
    grind [Chain.sideS, tS]

/-! ## Stores -/

/-- Store the value register `v` at the pointer `p`, then advance the pointer. -/
def putS (p v : ℕ) : Stmt := block [.storeN p v, .addN p p 180011]

theorem putS_exec
    (_hp : p ≠ 180011) (h11 : c.nreg 180011 = 1) (hroom : c.nreg p + 1 ≤ W) :
    runsEq P W (putS p v) c 2 c', c'.nreg p = c.nreg p + 1 ∧
      c'.nmem = upd c.nmem (c.nreg p) (c.nreg v) ∧ keeps c' c [p] ∧
      sameRest c' c := by
  exec_block
  all_goals grind

end

/-- The host and the descriptor. -/
def descS : Stmt :=
  block [.copyN 180045 180016, .subN 180046 180010 180011] ;;
  putS 180045 180011 ;; putS 180045 180028 ;; putS 180045 180028 ;;
  putS 180045 180046 ;; .instr (.copyN 180017 180045) ;;
  putS 180045 180028 ;; putS 180045 180016 ;; putS 180045 180000 ;;
  putS 180045 180001 ;; putS 180045 180013 ;; putS 180045 180014 ;;
    block [.copyN 180018 180045, .copyN 180024 180045, .constN 180019 0]

/-- The memory words of the host and the descriptor at `A₀`. -/
def DescMem (P : Polygon) (C : Chain) (m : ℕ → ℕ) (A₀ : ℕ) : Prop :=
  m A₀ = 1 ∧ m (A₀ + 1) = 0 ∧ m (A₀ + 2) = 0 ∧ m (A₀ + 3) = P.n - 1 ∧ m (A₀ + 4) = 0 ∧
    m (A₀ + 5) = A₀ ∧ m (A₀ + 6) = C.s ∧ m (A₀ + 7) = C.m ∧ m (A₀ + 8) = C.topIdx ∧
    (m (A₀ + 9) = 1 ↔ C.sideBeta = true)

theorem descMem_agree (h : DescMem P C m A₀)
    (hm : sameBelow (A₀ + 10) m' m) : DescMem P C m' A₀ := by
  grind [DescMem]

/-- **The descriptor words describe the chain model**, and are well formed below `E`. -/
theorem descMem_model (hC : C.P = P.sheared) (hn1 : 1 ≤ P.n)
    (hsn : C.s < P.n) (h : DescMem P C m A₀) (hE : A₀ + 10 ≤ E) :
    ModelDescAt m (A₀ + 4) P.sheared C.model ∧ ModelDescWF P E m (A₀ + 4) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have_hQn
  have hH : HostAt m A₀ (Host.whole P.sheared.n) := by
    grind [HostAt, Host.whole]
  have hCD : ChainDescAt m (A₀ + 4 + 1) P.sheared (Host.whole P.sheared.n) C :=
    ⟨by grind,
      by rwd [hC, poly_whole],
      by grind⟩
  refine ⟨auto Or.inl, by omega, fun _ => ⟨by omega, fun H C' hC' => ?_⟩⟩
  have hHH : H = Host.whole P.sheared.n := by
    have := hC'.1
    rw [show m (A₀ + 4 + 1) = A₀ by omega] at this
    exact NFLoc.hostAt_unique this hH
  subst hHH
  refine ⟨by simp [Host.whole], ?_, ?_, ?_⟩
  · grind [HostWF, Host.whole]
  · grind [Host.whole]
  · have e1 : C'.s = C.s := by
      have := hC'.2.2.1; grind
    have e2 : C'.P = P.sheared := by rwd [hC'.2.1, poly_whole]
    grind

/-- The memory after the ten stores of `descS`. -/
def descMemory (m : ℕ → ℕ) (A₀ n s mm T b : ℕ) : ℕ → ℕ :=
  upd (upd (upd (upd (upd (upd (upd (upd (upd (upd m A₀ 1)
      (A₀ + 1) 0) (A₀ + 2) 0) (A₀ + 3) (n - 1)) (A₀ + 4) 0) (A₀ + 5) A₀) (A₀ + 6) s)
      (A₀ + 7) mm) (A₀ + 8) T) (A₀ + 9) b

theorem descMemory_desc (m : ℕ → ℕ) (A₀ b : ℕ)
    (hbit : b = 1 ↔ C.sideBeta = true) :
    DescMem P C (descMemory m A₀ P.n C.s C.m C.topIdx b) A₀ := by
  unfold descMemory
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp_disch_2
  omega

theorem descMemory_below (m : ℕ → ℕ) (A₀ n s mm T b : ℕ) (ha : a < A₀) :
    descMemory m A₀ n s mm T b a = m a := by
  unfold descMemory
  simp_disch

set_option maxHeartbeats 2000000 in
/-- **The host and the descriptor** at `A₀`. -/
theorem descS_exec (c : Config) (hw : WordsBounded W c)
 (h0 : c.nreg 180000 = C.s) (h1 : c.nreg 180001 = C.m) (h10 : c.nreg 180010 = P.n)
    (h11 : c.nreg 180011 = 1) (h13 : c.nreg 180013 = C.topIdx) (h16 : c.nreg 180016 = A₀)
    (h28 : c.nreg 180028 = 0) (hbit : c.nreg 180014 = 1 ↔ C.sideBeta = true)
    (hroom : A₀ + 10 ≤ W) :
    runsEq P W descS c 26 c', DescMem P C c'.nmem A₀ ∧
      sameBelow A₀ c'.nmem c.nmem ∧ c'.nreg 180017 = A₀ + 4 ∧
      c'.nreg 180018 = A₀ + 10 ∧ c'.nreg 180024 = A₀ + 10 ∧ c'.nreg 180019 = 0 ∧
      keeps c' c [180017, 180018, 180024, 180019, 180045, 180046] ∧ sameRest c' c := by
  obtain ⟨d0, k0, e0, hk0, p0, q0⟩ : runsEq P W (block [.copyN 180045 180016, .subN 180046 180010 180011]) c 2 d,
    d.nreg 180045 = A₀ ∧ d.nreg 180046 = P.n - 1 ∧
      keeps d c [180045, 180046] ∧ d.rreg = c.rreg ∧
      d.nmem = c.nmem ∧ d.rmem = c.rmem ∧ d.output = c.output := by
    exec_block
    grind
  have u1 : d0.nreg 180011 = 1 := by grind
  obtain ⟨d1, k1, e1, hk1, p1, m1, R1⟩ := putS_exec (P := P) d0 e0.wb_right
    (p := 180045) (v := 180011) (by decide) u1 (by omega)
  rw [p0, show d0.nreg 180011 = c.nreg 180011 by omega] at m1
  rw [p0] at p1
  have K1 : keeps d1 c [180045, 180046, 180017] :=
    by grind
  have Q1 : d1.nreg 180046 = P.n - 1 := by grind
  obtain ⟨d2, k2, e2, hk2, p2, m2, R2⟩ := putS_exec (P := P) d1 e1.wb_right
    (p := 180045) (v := 180028) (by decide) (by grind) (by omega)
  rw [p1, show d1.nreg 180028 = c.nreg 180028 by grind] at m2
  rw [p1] at p2
  have K2 : keeps d2 c [180045, 180046, 180017] :=
    by grind
  have Q2 : d2.nreg 180046 = P.n - 1 := by grind
  obtain ⟨d3, k3, e3, hk3, p3, m3, R3⟩ := putS_exec (P := P) d2 e2.wb_right
    (p := 180045) (v := 180028) (by decide) (by grind) (by omega)
  rw [p2, show d2.nreg 180028 = c.nreg 180028 by grind] at m3
  rw [p2] at p3
  have K3 : keeps d3 c [180045, 180046, 180017] :=
    by grind
  have Q3 : d3.nreg 180046 = P.n - 1 := by grind
  obtain ⟨d4, k4, e4, hk4, p4, m4, R4⟩ := putS_exec (P := P) d3 e3.wb_right
    (p := 180045) (v := 180046) (by decide) (by grind) (by omega)
  rw [p3, Q3] at m4
  rw [p3] at p4
  have K4 : keeps d4 c [180045, 180046, 180017] :=
    by grind
  have eD := Exec.copyN (P := P) e4.wb_right 180017 180045
  set dD := { d4 with nreg := upd d4.nreg 180017 (d4.nreg 180045) } with hdD
  have pD : dD.nreg 180045 = A₀ + 4 := by
    grind
  have qD : dD.nreg 180017 = A₀ + 4 := by
    grind
  have KD : keeps dD c [180045, 180046, 180017] := by grind
  obtain ⟨d5, k5, e5, hk5, p5, m5, R5⟩ := putS_exec (P := P) dD eD.wb_right
    (p := 180045) (v := 180028) (by decide) (by grind) (by omega)
  rw [pD, show dD.nreg 180028 = c.nreg 180028 by grind] at m5
  rw [pD] at p5
  have K5 : keeps d5 c [180045, 180046, 180017] :=
    by grind
  obtain ⟨d6, k6, e6, hk6, p6, m6, R6⟩ := putS_exec (P := P) d5 e5.wb_right
    (p := 180045) (v := 180016) (by decide) (by grind) (by grind)
  rw [p5, show d5.nreg 180016 = c.nreg 180016 by grind] at m6
  rw [p5] at p6
  have K6 : keeps d6 c [180045, 180046, 180017] :=
    by grind
  obtain ⟨d7, k7, e7, hk7, p7, m7, R7, rr7⟩ := putS_exec (P := P) d6 e6.wb_right
    (p := 180045) (v := 180000) (by decide) (by grind) (by grind)
  rw [p6, show d6.nreg 180000 = c.nreg 180000 by grind] at m7
  rw [p6] at p7
  have K7 : keeps d7 c [180045, 180046, 180017] :=
    fun r h1 h2 h3 => (R7 r h1).trans (by grind)
  obtain ⟨d8, k8, e8, hk8, p8, m8, R8, rr8⟩ := putS_exec (P := P) d7 e7.wb_right
    (p := 180045) (v := 180001) (by decide) (by grind) (by grind)
  rw [p7, show d7.nreg 180001 = c.nreg 180001 by grind] at m8
  rw [p7] at p8
  obtain ⟨d9, k9, e9, hk9, p9, m9, R9, rr9⟩ := putS_exec (P := P) d8 e8.wb_right
    (p := 180045) (v := 180013) (by decide) (by grind) (by grind)
  rw [p8, (fun r h1 h2 h3 => (R8 r h1).trans (K7 r h1 h2 h3)) _ (by decide) (by decide) (by decide)] at m9
  rw [p8] at p9
  obtain ⟨d10, k10, e10, hk10, p10, m10, R10, rr10⟩ := putS_exec (P := P) d9 e9.wb_right
    (p := 180045) (v := 180014) (by decide) (by grind) (by grind)
  rw [p9, (fun r h1 h2 h3 => (R9 r h1).trans ((fun r h1 h2 h3 => (R8 r h1).trans (K7 r h1 h2 h3)) r h1 h2 h3)) _ (by decide) (by decide) (by decide)] at m10
  rw [p9] at p10
  have K10 : keeps d10 c [180045, 180046, 180017] :=
    fun r h1 h2 h3 => (R10 r h1).trans ((fun r h1 h2 h3 => (R9 r h1).trans ((fun r h1 h2 h3 => (R8 r h1).trans (K7 r h1 h2 h3)) r h1 h2 h3)) r h1 h2 h3)
  have Q10 : d10.nreg 180046 = P.n - 1 := (R10 _ (by decide)).trans ((R9 _ (by decide)).trans ((R8 _ (by decide)).trans (by grind)))
  have q17 : d10.nreg 180017 = A₀ + 4 := by
    grind
  obtain ⟨d11, k11, e11, hk11, s18, s24, s19, R11⟩ : runsEq P W (block [.copyN 180018 180045, .copyN 180024 180045, .constN 180019 0]) d10 3 d,
    d.nreg 180018 = A₀ + 10 ∧ d.nreg 180024 = A₀ + 10 ∧ d.nreg 180019 = 0 ∧
      keeps d d10 [180018, 180024, 180019] ∧ d.rreg = d10.rreg ∧
      d.nmem = d10.nmem ∧ d.rmem = d10.rmem ∧ d.output = d10.output := by
    have w := e10.wb_right
    exec_block
    all_goals grind
  have hmem : d11.nmem = descMemory c.nmem A₀ P.n C.s C.m C.topIdx (c.nreg 180014) := by
    grind [descMemory]
  refine ⟨d11, _, e0 ;; e1 ;; e2 ;; e3 ;; e4 ;; eD ;; e5 ;; e6 ;; e7 ;; e8 ;;
        e9 ;; e10 ;; e11, by grind, ?_, fun a ha => ?_, by grind, s18, s24, s19, fun r h1 h2 h3 h4 h5 h6 => ?_, ?_, ?_, ?_⟩
  · grind [descMemory_desc]
  · rw [hmem]; grind [descMemory_below]
  all_goals grind

/-! ## The set-up phase -/

/-- The register context after the set-up (see the table in `BruteRam1`). -/
def Ctx (P : Polygon) (C : Chain) (γ A₀ : ℕ) (c : Config) : Prop :=
  c.nreg 180000 = C.s ∧ c.nreg 180001 = C.m ∧ c.nreg 180002 = γ ∧ c.nreg 180010 = P.n ∧
    c.nreg 180011 = 1 ∧ c.nreg 180012 = 2 * C.m ∧ c.nreg 180013 = C.topIdx ∧
    c.nreg 180015 = tS C ∧ c.nreg 180016 = A₀ ∧ c.nreg 180017 = A₀ + 4 ∧
    c.nreg 180018 = A₀ + 10 ∧ c.nreg 180023 = C.m + 1 ∧ c.nreg 180025 = 2 * C.m + 1 ∧
    c.nreg 180026 = 3 ∧ c.nreg 180027 = 6 ∧ c.nreg 180028 = 0

/-- The registers of the context. -/
def CtxReg (r : ℕ) : Prop :=
  (180000 ≤ r ∧ r < 180003) ∨ (180010 ≤ r ∧ r < 180014) ∨ (180015 ≤ r ∧ r < 180019) ∨
    r = 180023 ∨ (180025 ≤ r ∧ r < 180029)

attribute [grind =] CtxReg

/-- The context survives when its registers do. -/
theorem Ctx.keep {c c' : Config} (h : Ctx P C γ A₀ c)
    (hk : agreesOn r c' c, CtxReg r) : Ctx P C γ A₀ c' := by
  grind [Ctx]

/-- The set-up phase. -/
def setupS : Stmt := initS ;; topS ;; bitS ;; sS ;; descS

set_option maxHeartbeats 1000000 in
/-- **The set-up phase**. -/
theorem setup_exec (hG : P.GoodEnv) (hW : P.n + 8 ≤ W)
    (hW2 : P.n + 2 * C.m + 7 ≤ W)
    (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (c : Config) (hw : WordsBounded W c)
    (h0 : c.nreg 180000 = C.s) (h1 : c.nreg 180001 = C.m) (hroom : c.nreg ALLOC + 2 * C.m + 10 ≤ W) :
    ∃ c' k, Exec P W setupS c c' k ∧ k ≤ 260 * C.m + 1900 ∧ 10 ≤ k ∧
      Ctx P C (c.nreg 180002) (c.nreg ALLOC) c' ∧ DescMem P C c'.nmem (c.nreg ALLOC) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧ c'.nreg 180019 = 0 ∧
      c'.nreg 180024 = c.nreg ALLOC + 10 ∧ (agreesOn r c' c, Bm r = false) ∧
      (∀ r, Bm r = false → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  have_hn_4
  set A₀ := c.nreg ALLOC with hA₀
  -- constants
  obtain ⟨c₁, k₁, e₁, hk₁, i10, i11, i12, i16, i26, i27, i28, i23, i25, F₁⟩ :=
    auto initS_exec (P := P) c
  have g : agreesOn r c₁ c, (r < 180010 ∨ 180030 ≤ r) := by grind
  have j0 : c₁.nreg 180000 = C.s := by grind
  have j1 : c₁.nreg 180001 = C.m := by grind
  rw [h1] at i12 i23 i25
  replace i16 : c₁.nreg 180016 = A₀ := i16
  -- top index
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, t13, tmax⟩ := auto topS_exec hG _ c₁ e₁.wb_right
  have hT : c₂.nreg 180013 = C.topIdx := by
    refine (topIdx_eq_of_max (by rw [hC]; exact (goodShear_epsOf hG.2).2.1) t13 fun i hi => ?_).symm
    have e1 := auto vertex_eq (C := C) (k := i)
    have e2 := auto vertex_eq (C := C) (k := c₂.nreg 180013)
    grind
  have kk2 := F₂.1
  -- the bit
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, b14, t14⟩ := auto bitS_exec hG _ _ hC hsn c₂
    e₂.wb_right
  have kk3 := F₃.1
  -- the tour start
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := auto sS_exec (P := P) c₃ e₃.wb_right
    _
    _
    _ b14 t14
  have kk4 : keeps c₄ c₃ [180015] := by grind
  -- a register untouched since `c₁`
  have up : agreesOn r c₄ c₁, Btop r = false → Bbit r = false → r ≠ 180015 :=
    by grind
  -- the descriptor
  obtain ⟨c₅, k₅, e₅, hk₅, hD, hlow, q17, q18, q24, q19, R₅⟩ :=
    descS_exec (P := P) (C := C) (A₀ := A₀) c₄ e₄.wb_right
    (by grind)
    (by grind)
    (by grind)
    (by grind)
    (by grind)
    (by grind)
    (by grind)
    (by grind) (by omega)
  have m4 : c₄.nmem = c.nmem := by grind
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, by omega, by grind [Ctx], hD, by grind, q19,
    q24, by
      grind, fun r hr => ?_, ?_, ?_⟩
  all_goals grind
