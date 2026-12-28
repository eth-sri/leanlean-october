module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShLpB
public import Chazelle.Core.ShootCutCutterOK

/-!
# WP-G, part 59: the ray-shooter

`shooter query`: the inputs into the registers of the core (`shPro`), the origin of the ray
(`orig`), the piece records (`shInit`, the core with `shEmit`, `shFin`), the loop over the pieces
(`shLoop`), and the answer into `140010 … 140012` (`shEpi`).

* `shooter_cost`: the arithmetic of the step bound;
* `shooter_ok`: the ray-shooter meets `ShooterOK` for the grade-table context, with
  `F(γ) = κs ((⌈log₂ γ⌉ + 1) ⌈(cutGran γ (γ + 1)²)^{1/3}⌉ + 1)`.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK NFLoc SweepPrim

@[expose] public section

/-! ## The programs -/

variable {r κO T R q : ℕ} {c c' : Config} {o o' : Origin}

/-- The inputs of the core. -/
def shPro : Stmt := block (copies [(150000, 140000), (150001, 140001), (150002, 140002),
  (150003, 140003), (150004, 140004), (150009, 140009), (150013, 140013)])

/-- The piece records. -/
def shPh : Stmt := shInit ;; core shEmit ;; shFin

/-- The answer. -/
def shEpi : Stmt := block [.copyN 140010 140210, .copyN 140011 140215, .copyN 140012 140216]

/-- **The ray-shooter.** -/
def shooter (query : Stmt) : Stmt :=
  shPro ;; orig ;; shPh ;; shLoop query ;; shEpi

/-- The registers written by the piece records: bands `1, 5, 15`, the record registers and the
allocator. -/
def Bph (r : ℕ) : Bool :=
  decide (r / 10000 = 1) || decide (r / 10000 = 5) || decide (r / 10000 = 15) ||
    decide (140100 ≤ r ∧ r < 140110) || decide (r = 9999)

attribute [grind =] Bph

theorem wrM_shPh : BuildRam.wrM Bph shPh = true := by decide

/-- The real registers written by the piece records: bands `1, 5, 15`. -/
def BphR (r : ℕ) : Bool :=
  decide (r / 10000 = 1) || decide (r / 10000 = 5) || decide (r / 10000 = 15)

attribute [grind =] BphR

theorem wrM2_shPh : BuildRam.wrM2 Bph BphR shPh = true := by decide

theorem BphR_false (hr : bandOf r ∉ oracleBands) : BphR r = false := by
  grind

/-! ## Small facts -/

theorem originIn_unique (h : c.OriginIn r o)
    (h' : c.OriginIn r o') : o = o' := by
  cases o with
  | sym s =>
    cases o' with
    | sym s' =>
      cases s with
      | vtx i =>
        cases s' with
        | vtx i' => obtain ⟨a⟩ := h; obtain ⟨a'⟩ := h'; grind
        | onEdge e' h'' => obtain ⟨a, -⟩ := h; obtain ⟨a', -⟩ := h'; omega
      | onEdge e hh =>
        cases s' with
        | vtx i' => obtain ⟨a, -⟩ := h; obtain ⟨a', -⟩ := h'; omega
        | onEdge e' h'' =>
          obtain ⟨-, b⟩ := h; obtain ⟨-, b'⟩ := h'; grind
    | walk x =>
      obtain ⟨a', -⟩ := h'
      cases s with
      | vtx i => obtain ⟨a, -⟩ := h; omega
      | onEdge e hh => obtain ⟨a, -⟩ := h; omega
  | walk x =>
    cases o' with
    | sym s' =>
      obtain ⟨a, -⟩ := h
      cases s' with
      | vtx i => obtain ⟨a', -⟩ := h'; omega
      | onEdge e hh => obtain ⟨a', -⟩ := h'; omega
    | walk x' =>
      obtain ⟨-, b⟩ := h; obtain ⟨-, b'⟩ := h'
      obtain ⟨xe⟩ := x
      obtain ⟨xe'⟩ := x'
      grind

theorem one_le_rpowCeil (γ : ℕ) : 1 ≤ rpowCeil (cutGran γ * (γ + 1) ^ 2) (1 / 3) := by
  have h2 : 1 ≤ cutGran γ * (γ + 1) ^ 2 := by grind
  unfold rpowCeil
  apply Nat.one_le_iff_ne_zero.2
  intro h0
  rw [Nat.ceil_eq_zero] at h0
  have : 0 < ((cutGran γ * (γ + 1) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
    apply Real.rpow_pos_of_pos; exact_mod_cast h2
  linarith

/-- The constant of the ray-shooter. -/
def κs (O : OracleIface) : ℕ := 18900 * (2 * O.κ + 600503) + 3000000

/-- The step bound of the loop. -/
theorem loop_budget (hR : 1 ≤ R) (hqT : q ≤ 2100 * T) :
    9 * q * (κO * (R + 1) + 600500 + 2) ≤ 18900 * (2 * κO + 600503) * (T * R) := by
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 9 hqT) (show κO * (R + 1) + 600500 + 2 ≤ (2 * κO + 600503) * R by
      have : κO ≤ κO * R := Nat.le_mul_of_pos_right _ hR
      grind)
  grind

theorem originIn_of_eq (h : c.OriginIn r o)
    (he : agreesOn j c' c, r ≤ j → j < r + 3) : c'.OriginIn r o := by
  cases o with
  | sym s => exact symPtIn_of_eq h he
  | walk x =>
    grind [Config.OriginIn]

theorem Borg_ob (r : ℕ) (h : Borg r = true) :
    (bandOf r = 1 ∨ bandOf r = 5 ∨ bandOf r = 12 ∨ bandOf r = 14) ∧ r ≠ ALLOC := by
  grind

theorem Bph_false (hr : bandOf r ∉ oracleBands) (ha : r ≠ ALLOC) : Bph r = false := by
  grind

/-- **The ray-shooter meets `ShooterOK`.** -/
theorem shooter_ok {O : OracleIface} (hV : O.Valid) :
    ShooterOK (shooter O.query) oracleBands
      (fun γ => κs O * (Nat.clog 2 γ + 1) * rpowCeil (cutGran γ * (γ + 1) ^ 2) (1 / 3) +
        κs O) O.gradeCtx OkModel := by
  intro P W c hw hpre hcost
  obtain ⟨hG, hHW, hX, hcap, hMDWF, hG10, M, hMD, hOk, hsP, heP, hs1, he1, hin1, hin2, hwt, o,
    hoLt, hoIn, hoK, hzA⟩ := hpre
  set MD := c.nreg 140000 with hMDd
  set γ := c.nreg 140009 with hγd
  set h := c.nreg 140013 with hhd
  set A₀ := c.nreg ALLOC with hA₀
  set m₀ := c.nmem with hm₀
  set s : WPos := ⟨c.nreg 140001, c.nreg 140002⟩ with hsd
  set e : WPos := ⟨c.nreg 140003, c.nreg 140004⟩ with hed
  set R := rpowCeil (cutGran γ * (γ + 1) ^ 2) (1 / 3) with hRd
  set σ := dirOf (c.nreg 140008) with hσd
  replace_hX
  replace hG10 : m₀ MD = 0 → ∀ H C, ChainDescAt m₀ (MD + 1) P.sheared H C →
      HostRegular P.sheared.n H := hG10
  replace_hMD
  replace he1 : e.edge < M.W.n := he1
  replace hin1 : s.hgt = 0 ∨ M.InnerPt (M.pos P.sheared s) := hin1
  replace_hin2
  replace hoIn : c.OriginIn 140005 o := hoIn
  replace hzA : o.eval M P.sheared ∉ M.arcSet (M.key P.sheared s) (M.key P.sheared e) := hzA
  replace hcost : A₀ + (κs O * (Nat.clog 2 γ + 1) * R + κs O) ≤ W := hcost
  -- the chain
  obtain_H₀
  have hwfC := hwf6 h0
  obtain ⟨hlen, hHwf, hHA, hsC⟩ := hwfC.2 H C hD
  have hn3 := Chazelle.Jordan.simple_three_le hG.1
  have hAW : A₀ ≤ W := by omega
  have hnW := chainModel_n C
  rw_hnW
  have hm2 := S.hm2'
  have_hQn
  have hreg : ∀ H', HostAt m₀ (m₀ (MD + 1)) H' → HostRegular P.n H' := fun H' hH' => by
    have := NFLoc.hostAt_unique hD.1 hH'
    grind
  have hγW : 2 * γ ≤ W := by
    have hG0 := hX.holds
    have hΛ := hG0.1
    have h2 : 2 ^ (m₀ h - 1) ≤ 2 ^ topGrade P.n := auto Nat.pow_le_pow_right
    have h3 := auto Setup.pow_topGrade_le (n := P.n)
    grind
  have hlog := Nat.log_le_clog 2 γ
  have hR1 : 1 ≤ R := one_le_rpowCeil γ
  set T := Nat.clog 2 γ + 1 with hT
  have hTR : T ≤ T * R := Nat.le_mul_of_pos_right _ hR1
  have hκ : κs O = 18900 * (2 * O.κ + 600503) + 3000000 := rfl
  have hbig : 3000000 * T ≤ κs O * T * R := by
    have a : 3000000 * T ≤ κs O * T := Nat.mul_le_mul_right _ (by omega)
    have b : κs O * T ≤ κs O * T * R := Nat.le_mul_of_pos_right _ hR1
    omega
  obtain ⟨c₁, e₁, v₁, k₁, rr₁, m₁, rm₁, o₁⟩ := copies_exec (P := P)
    [(150000, 140000), (150001, 140001), (150002, 140002), (150003, 140003), (150004, 140004),
      (150009, 140009), (150013, 140013)] c hw (by first | (simp; done) | (simp; omega))
      (by simp)
  simp_mem_cons_2
  obtain ⟨v00, v01, v02, v03, v04, v09, v13⟩ := v₁
  have g₁ : agreesOn r c₁ c, r / 10000 ≠ 15 := fun r hr =>
    k₁ r (by simp; omega)
  have ex₁ : Exec P W shPro c c₁ 7 := e₁
  have fb₁ : FrameB (fun r => decide (r / 10000 = 15)) c c₁ :=
    ⟨by grind, by grind, m₁, rm₁, o₁⟩
  -- the origin
  have hoIn₁ : c₁.OriginIn 140005 o :=
    auto originIn_of_eq
  have q00 : c₁.nreg 140000 = MD := by grind
  have qA : c₁.nreg ALLOC = A₀ := by grind
  have hD₁ : ChainDescAt c₁.nmem (c₁.nreg 140000 + 1) P.sheared H C := by rwa [m₁, q00]
  have hwf₁ : ChainWF P (c₁.nreg ALLOC) c₁.nmem (c₁.nreg 140000 + 1) := by
    grind
  have hreg₁ : ∀ H', HostAt c₁.nmem (c₁.nmem (c₁.nreg 140000 + 1)) H' → HostRegular P.n H' := by
    grind
  have hroom₁ : c₁.nreg ALLOC + 15800 ≤ W := by omega
  have hMD₁ : c₁.nreg 140000 + 1 ≤ W := by omega
  obtain ⟨c₂, k₂, e₂, hk₂, E₂, Og₂, f₂, h403⟩ := auto orig_exec
    c₁ e₁.wb_right
  rwd [g₁] at E₂ Og₂
  have k₂' := f₂.1
  have mem₂ : c₂.nmem = m₀ := by grind
  have A₂ : c₂.nreg ALLOC = A₀ := by rwd [k₂', g₁]
  -- the set-up of the records
  obtain ⟨c₃, k₃, Nmax, e₃, hk₃, hI₃, hNmax, r₃, m₃, -⟩ := shInit_exec (P := P) c₂
    e₂.wb_right (m₀ := m₀) ((by grind)) (by rwd [k₂', v09]) A₂ hγW
    (by omega)
  obtain ⟨c₄, k₄, ps, e₄, hk₄, hI₄, arc, hok, hl⟩ := core_exec S
    (shEmit_ok (c₀ := c₂) (PcOK P C m₀ h γ) Nmax) (ps₀ := []) (MD := MD)
    (mode := c₃.nreg 150020) (s := s) (e := e) hD (by omega) rfl c₃ e₃.wb_right
    (by grind) (by grind)
    (by grind)
    (by grind)
    (by grind)
    (by grind)
    (by grind)
    (by grind) rfl hI₃ hsP heP hs1 he1 hin2 hwt
  rw [List.nil_append] at hI₄
  have hq : ps.length ≤ Nmax := by linarith
  -- the finish of the records
  obtain ⟨c₅, k₅, e₅, hk₅, a₅, aψ, r₅, m₅⟩ := shFin_exec (P := P) c₄ e₄.wb_right hI₄ hq
  have mem₅ : c₅.nmem = c₄.nmem := by grind
  have exph : Exec P W shPh c₂ c₅ (k₃ + (k₄ + k₅)) := by exact e₃ ;; e₄ ;; e₅
  have FM := BuildRam.exec_frameM exph wrM_shPh
  have hA₄ := hI₄.alloc
  have hmem₅ : sameBelow A₀ c₅.nmem m₀ := by grind
  have Fph : Frame oracleBands c₂ c₅ (k₃ + (k₄ + k₅)) :=
    ⟨fun r hr ha => FM.1 r (Bph_false hr ha),
      fun r hr => BuildRam.exec_frameM2 exph wrM2_shPh r (BphR_false hr), by grind,
      (by grind), FM.2.2.2, by grind⟩
  -- the loop
  set q := ps.length with hqd
  set K := O.κ * (R + 1) + 600500 with hKd
  have hlq : q ≤ 2100 * T := by omega
  have hlb : 9 * q * (K + 2) ≤ 18900 * (2 * O.κ + 600503) * (T * R) :=
    loop_budget (κO := O.κ) hR1 hlq
  have hsplit : κs O * T * R = 18900 * (2 * O.κ + 600503) * (T * R) + 3000000 * (T * R) := by
    grind
  have hQs : P.sheared.Simple := (shearInvariance P.epsOf P).1 hG.1
  have hsin : s.hgt = 0 ∨ |(C.model.pos P.sheared s).2| < C.radius := by
    rcases hin1 with h' | h'
    · omega
    · exact Or.inr (innerPt_bounds C h').1
  have hein : e.hgt = 0 ∨ |(C.model.pos P.sheared e).2| < C.radius := by
    rcases hin2 with h' | h'
    · omega
    · exact Or.inr (innerPt_bounds C h').1
  have X : LpCtx O P W C (o.eval C.model P.sheared) m₀ h γ A₀ s e ps :=
    ⟨hV, arc, hok, hsP, heP, hs1, he1, hsin, hein, hwt, hzA, hX, hQs, by
      grind⟩
  have kph : agreesOn r c₅ c₂, Bph r = false := FM.1
  have kenv : agreesOn r c₅ c₂, envR r → r ≠ ALLOC := fun r hr ha => by
    have hb : Bph r = false := by
      unfold envR at hr; unfold ALLOC at ha
      simp only [Bph, K1, ALLOC, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr ⊢; omega
    grind
  have E₅ : ShEnv P W H C (o.eval C.model P.sheared) σ c₅ := auto E₂.of_agree
  have korg : agreesOn r c₅ c₂, 140234 ≤ r → r < 140241 := fun r a b => by
    have hb : Bph r = false := by
      simp only [Bph, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    grind
  have Og₅ := Og₂.keep korg
  have h08₅ : dirOf (c₅.nreg 140008) = σ := by
    rw [kph _ (by decide), k₂' _ (by decide), auto g₁]
  obtain ⟨c₆, k₆, e₆, hk₆, hB₆, F₆, E₆⟩ := auto shLoop_exec (H := H) (σ := σ) (K := K) X le_rfl c₅
    e₅.wb_right E₅ Og₅ h08₅
    (by rw [auto r₅, hI₄.ptr, min_eq_left hq])
    (by rw [auto r₅]; exact hI₄.base)
    (by rw [mem₅]; have := hI₄.recs; rwa [List.take_of_length_le hq] at this)
  -- the answer
  obtain ⟨c₇, k₇, e₇, hk₇, u10, u11, u12, r₇, m₇⟩ : runsEq P W shEpi c₆ 3 c₇,
    c₇.nreg 140010 = c₆.nreg 140210 ∧ c₇.nreg 140011 = c₆.nreg 140215 ∧
      c₇.nreg 140012 = c₆.nreg 140216 ∧
      keeps c₇ c₆ [140010, 140011, 140012] ∧
      c₇ = { c₆ with nreg := c₇.nreg } := by
    have w₆ := e₆.wb_right
    unfold shEpi
    exec_block
    refine ⟨rfl, by config_simp, by config_simp, by config_simp, fun r h1 h2 h3 => ?_, rfl⟩
    simp only [upd]; grind
  have F₇ : Frame oracleBands c₆ c₇ k₇ := by
    refine ⟨fun r hr ha => r₇ r ?_ ?_ ?_, fun r _ => by rw [m₇], fun a _ => by rw [m₇],
      fun a _ => by rw [m₇], by grind, by rw [auto r₇],
      by rw [auto r₇]; omega⟩
    all_goals intro hr'; subst hr'; exact auto hr
  have ex : Exec P W (shooter O.query) c c₇ (7 + (k₂ + ((k₃ + (k₄ + k₅)) + (k₆ + k₇)))) := by
    unfold shooter; exact ex₁ ;; e₂ ;; exph ;; e₆ ;; e₇
  have hkt : 7 + (k₂ + ((k₃ + (k₄ + k₅)) + (k₆ + k₇))) ≤ κs O * T * R + κs O := by
    grind
  refine ⟨c₇, _, ex, hkt, ?_, ?_⟩
  · -- the answer
    intro M' o' hM' hO'
    have hM'C : M' = C.model := by
      rcases (show ModelDescAt m₀ MD P.sheared M' from hM') with ⟨-, H', C', hC', hM''⟩ | ⟨h1, -⟩
      · rw [hM'', chainDesc_unique hC' hD]
      omega
    subst hM'C
    have ho : o' = o := originIn_unique hO' hoIn
    subst ho
    have hAeq : psSet C P.sheared ps = C.model.arcSet (C.model.key P.sheared s)
        (C.model.key P.sheared e) :=
      (arcSet_pieces arc (key_range hsP hs1) (key_range heP he1)
        fun q hq => pcOK_keys (hok q hq)).symm
    rw [hAeq] at hB₆
    obtain ⟨-, hb1, hb2⟩ := hB₆
    refine ⟨fun hf => ?_, fun hf => hb1 (by rw [← u10]; exact hf)⟩
    have hf' : c₆.nreg 140210 = 1 := by rw [← u10]; exact hf
    obtain ⟨x, -, hF, hpp, hlt, hpos⟩ := hb2 hf'
    refine ⟨σ * (x - (o'.eval C.model P.sheared).1), hF, ?_, ?_, ?_⟩
    · show C.model.ProperPos P.sheared P.n ⟨c₇.nreg 140011, c₇.nreg 140012⟩
      grind
    · show c₇.nreg 140011 < C.model.W.n
      grind
    · show C.model.pos P.sheared ⟨c₇.nreg 140011, c₇.nreg 140012⟩ =
        Visibility.rayPt (o'.eval C.model P.sheared) σ
          (σ * (x - (o'.eval C.model P.sheared).1))
      rw [u11, u12, hpos]
      have hσ' : σ = 1 ∨ σ = -1 := E₂.hσ
      ext
      · simp only [Visibility.rayPt_fst]
        rcases hσ' with hs | hs <;> grind <;> ring
      · simp only [Visibility.rayPt_snd]
  · -- the frame
    have F₁ : Frame oracleBands c c₁ 7 := frame_of_frameB fb₁ (fun r hr =>
      ⟨by simp at hr; unfold bandOf; rw [hr]; decide, by grind⟩) 7
    have F₂ : Frame oracleBands c₁ c₂ k₂ := frame_of_frameB f₂ (fun r hr =>
      ⟨oracleBands_mem r (by have := (Borg_ob r hr).1; omega), (Borg_ob r hr).2⟩) k₂
    have F := F₁.trans (F₂.trans (Fph.trans (F₆.trans F₇)))
    grind
