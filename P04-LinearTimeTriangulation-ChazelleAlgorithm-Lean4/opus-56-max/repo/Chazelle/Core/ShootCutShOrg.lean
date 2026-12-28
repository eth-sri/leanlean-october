module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShOrgM

/-!
# WP-G, part 55: the origin of the ray on the RAM

`orig` sets up the shooting environment (`ShEnv`) from the inputs of the ray-shooter: the constant
`K1`, the chain descriptor address `140403`, the direction bit `140241`, and the point record of
the origin `z` (`140230 …`: abscissa, height, symbolic point).  It also decides how the kind-1
pieces are queried (`OrgOK`): with a query origin (`140237 = 1`, origin in `140238 …`, related to
`z` by `QRel`), or not at all (`140237 = 0`: no point of the chain is hit).

* a symbolic origin is its own query origin;
* a walk origin is loaded by `ptLoad`; then its symbolic point (if any) is the query origin, a
  point on the side of the box behind the ray gives the box query origin, and the other
  positions (the side ahead of the ray, the top and bottom lines, the slit) see no point of the
  chain.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK NFLoc SweepPrim

@[expose] public section

/-! ## The programs -/

variable {c c' : Config}

/-- The constant `K1`, the descriptor address and the direction bit. -/
def oInit : Stmt := block [.constN K1 1, .addN 140403 140000 K1] ;;
  ifEq 140008 K1 (.instr (.constN 140241 1)) (.instr (.constN 140241 0))

/-- A symbolic origin: its record and its query origin. -/
def oSym : Stmt := block [.constN 140230 1, .copyN 140231 140005, .copyN 140232 140006,
    .copyN 140233 140007, .constN 140234 1, .constN 140235 0, .constN 140237 1,
    .copyN 140238 140005, .copyN 140239 140006, .copyN 140240 140007] ;;
  .ifLtN 140005 K1 (.instr (.copyN 140236 140006)) (.instr (.copyN 140236 140007))

/-- No query. -/
def qk0 : Stmt := .instr (.constN 140237 0)

/-- The box query origin at the height of the origin. -/
def oBox : Stmt := block [.constN 140237 1, .constN 140238 2, .copyN 140239 140236]

/-- A walk origin on a side of the box or in the slit. -/
def oSide : Stmt := .ifLtN 140230 K1 (.ifLtN 140241 K1 qk0 oBox)
  (.ifLtN K1 140230 (.ifLtN 140241 K1 oBox qk0) qk0)

/-- The query decision for a walk origin. -/
def oFix : Stmt := .ifLtN 140234 K1 qk0 (.ifLtN K1 140234 qk0 (ifEq 140237 K1 .skip oSide))

/-- A walk origin. -/
def oWalk : Stmt := ptLoad 140006 140007 140230 ;; oFix

/-- **The origin of the ray.** -/
def orig : Stmt := oInit ;; .ifLtN K1 140005 oWalk oSym

/-- The registers written by `orig`. -/
def Borg (r : ℕ) : Bool := Bld 140230 r || r == 140401 || r == 140403 || r == 140241

attribute [grind =] Borg

theorem wr_orig : wr Borg orig = true := by decide

/-! ## The query decision -/

/-- **The query decision** for the kind-1 pieces. -/
structure OrgOK (P : Polygon) (C : Chain) (z : Point) (σ : ℝ) (c : Config) : Prop where
  qk : c.nreg 140237 ≤ 1
  q0 : c.nreg 140237 = 0 → ∀ S : Set Point, (∀ x ∈ S, InC C x) → NoHit S z σ
  q1 : c.nreg 140237 = 1 → c.nreg 140234 = 1 ∧
    ∃ o, QOriginIn c 140238 o ∧ o.Lt P.n ∧ QRel P C σ z o

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}

theorem OrgOK.keep (h : OrgOK P C z σ c)
    (hr : agreesOn r c' c, 140234 ≤ r → r < 140241) : OrgOK P C z σ c' := by
  have e37 := auto hr 140237
  refine ⟨by grind [qk], fun h0 => h.q0 (by rwa [← e37]), fun h1 => ?_⟩
  obtain ⟨a, o, ho, hl, hq⟩ := h.q1 (by rwa [← e37])
  exact ⟨by grind, o,
    auto qOriginIn_of_eq, hl, hq⟩

theorem orgOK_zero (h : c.nreg 140237 = 0)
    (hN : ∀ S, (∀ x ∈ S, InC C x) → NoHit S z σ) : OrgOK P C z σ c :=
  ⟨by omega, fun _ => hN, by omega⟩

theorem orgOK_one (h : c.nreg 140237 = 1) (h34 : c.nreg 140234 = 1)
    (hq : ∃ o, QOriginIn c 140238 o ∧ o.Lt P.n ∧ QRel P C σ z o) : OrgOK P C z σ c :=
  ⟨by omega, by omega, by grind⟩

theorem dirOf_cases (v : ℕ) : dirOf v = 1 ∨ dirOf v = -1 := by
  grind [dirOf]

/-! ## The pieces -/

theorem oInit_exec (c : Config) (hw : WordsBounded W c) (hMD : c.nreg 140000 + 1 ≤ W) :
    runs P W oInit c 10 c', c'.nreg K1 = 1 ∧
      c'.nreg 140403 = c.nreg 140000 + 1 ∧ c'.nreg 140241 ≤ 1 ∧
      (c'.nreg 140241 = 1 ↔ dirOf (c.nreg 140008) = 1) ∧
      keeps c' c [140401, 140403, 140241] ∧
      c'.nmem = c.nmem := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.constN K1 1, .addN 140403 140000 K1]) c 2 c₁,
    c₁.nreg 140401 = 1 ∧
      c₁.nreg 140403 = c.nreg 140000 + 1 ∧
      keeps c₁ c [140401, 140403] ∧ c₁.nmem = c.nmem := by
    simp only [K1]
    exec_block
    all_goals grind
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := ifEq_exec (P := P) (a := 140008) (b := K1) c₁
    (R := fun c' => (c'.nreg 140241 = if c.nreg 140008 = 1 then 1 else 0) ∧
      keeps c' c₁ [140241] ∧ c'.nmem = c₁.nmem)
    (fun h => ⟨_, _, auto Exec.constN e₁.wb_right 140241 1, le_rfl,
      by grind,
      by grind, rfl⟩)
    fun h => by
      exact ⟨_, _, Exec.constN e₁.wb_right 140241 0 (Nat.zero_le _), le_rfl,
        by grind,
        by grind, rfl⟩
  refine ⟨c₂, k₁ + k₂, by exact e₁ ;; e₂, by omega, ?_, ?_, ?_, ?_,
    by grind⟩
  all_goals grind [dirOf]

theorem oSym_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W) (h1 : c.nreg K1 = 1)
    {s : SymPt}
    (hs : c.SymPtIn 140005 s) :
    runs P W oSym c 20 c', c'.nreg 140230 = 1 ∧ c'.SymPtIn 140231 s ∧
      c'.nreg 140234 = 1 ∧ c'.nreg 140235 = 0 ∧ c'.nreg 140236 = hIdx s ∧
      c'.nreg 140237 = 1 ∧ c'.SymPtIn 140238 s ∧
      (agreesOn r c' c, (r < 140230 ∨ 140241 ≤ r)) ∧ c'.nmem = c.nmem := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ :
      runsEq P W (block [.constN 140230 1, .copyN 140231 140005, .copyN 140232 140006,
        .copyN 140233 140007, .constN 140234 1, .constN 140235 0, .constN 140237 1,
        .copyN 140238 140005, .copyN 140239 140006, .copyN 140240 140007]) c 10 c₁,
        c₁.nreg 140230 = 1 ∧ c₁.nreg 140231 = c.nreg 140005 ∧
      c₁.nreg 140232 = c.nreg 140006 ∧ c₁.nreg 140233 = c.nreg 140007 ∧
      c₁.nreg 140234 = 1 ∧ c₁.nreg 140235 = 0 ∧ c₁.nreg 140237 = 1 ∧
      c₁.nreg 140238 = c.nreg 140005 ∧ c₁.nreg 140239 = c.nreg 140006 ∧
      c₁.nreg 140240 = c.nreg 140007 ∧
      (agreesOn r c₁ c, (r < 140230 ∨ 140236 = r ∨ 140241 ≤ r)) ∧
      c₁.nmem = c.nmem := by
    exec_block
    all_goals first | omega | skip
    refine ⟨rfl, by config_simp, by config_simp, by config_simp, by config_simp, by config_simp,
      by config_simp, by config_simp, by config_simp, by config_simp, by config_simp,
      fun r hr => ?_, rfl⟩
    simp_upd
  have b1 : c₁.nreg 140401 = 1 := by grind
  have b05 : c₁.nreg 140005 = c.nreg 140005 := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, v36, r₂⟩ : runs P W (.ifLtN 140005 K1 (.instr (.copyN 140236 140006)) (.instr (.copyN 140236 140007))) c₁ 3 c₂,
    c₂.nreg 140236 = hIdx s ∧ keeps c₂ c₁ [140236] ∧
      c₂.nmem = c₁.nmem := by
    cases s with
    | vtx i =>
      obtain ⟨i0⟩ := hs
      refine ⟨_, _, auto .ifLtN_true _
        (Exec.copyN e₁.wb_right _ _), by norm_num, ?_, by grind, rfl⟩
      grind [hIdx]
    | onEdge e h =>
      obtain ⟨i0⟩ := hs
      refine ⟨_, _, auto .ifLtN_false _
        (Exec.copyN e₁.wb_right _ _), by norm_num, ?_, by grind, rfl⟩
      grind [hIdx]
  refine ⟨c₂, k₁ + k₂, by exact e₁ ;; e₂, by omega, by grind,
    auto NFLoc.symPtIn_copy,
    by grind, by grind, v36, by grind,
    auto NFLoc.symPtIn_copy,
    by grind⟩

theorem wr_oFix : wr (fun r => r == 140237 || r == 140238 || r == 140239) oFix = true := by
  decide

theorem qk0_exec (c : Config) (hw : WordsBounded W c) :
    runs P W qk0 c 1 c',
      c'.nreg 140237 = 0 := ⟨_, _, Exec.constN hw 140237 0 (Nat.zero_le _), le_rfl, by simp⟩

theorem oBox_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W) :
    runs P W oBox c 3 c', c'.nreg 140237 = 1 ∧ c'.nreg 140238 = 2 ∧
      c'.nreg 140239 = c.nreg 140236 ∧ c'.nreg 140234 = c.nreg 140234 := by
  exec_block
  all_goals grind

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, v⟩ := qk0_exec c hw))

/-- **The query decision for a walk origin**, from its point record. -/
theorem oFix_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W) (h1 : c.nreg K1 = 1)
    (hσ : σ = 1 ∨ σ = -1) (hsig : c.nreg 140241 ≤ 1 ∧ (c.nreg 140241 = 1 ↔ σ = 1))
    (hrec : PtRecB P c 140230 z C.radius)
    (hsl : c.nreg 140237 ≠ 1 → |z.1| < C.radius → |z.2| < C.radius → C.top.2 < z.2) :
    runs P W oFix c 30 c', OrgOK P C z σ c' ∧
      FrameB (fun r => r == 140237 || r == 140238 || r == 140239) c c' := by
  have hR := C.radius_pos
  obtain ⟨ax, hy, hf⟩ := hrec
  suffices H : ∃ c' k, Exec P W oFix c c' k ∧ k ≤ 30 ∧ OrgOK P C z σ c' by
    obtain ⟨c', k, ex, hk, ok⟩ := H
    exact ⟨c', k, ex, hk, ok, exec_frameB ex wr_oFix⟩
  -- no query
  have noq : (∀ S : Set Point, (∀ x ∈ S, InC C x) → NoHit S z σ) →
      ∀ {s : Stmt}, (∀ {c' k}, Exec P W qk0 c c' k → ∃ k', Exec P W s c c' k' ∧ k' ≤ k + 5) →
      runs P W s c 30 c', OrgOK P C z σ c' := fun hN s hs => by
    obtain ⟨c'⟩ := qk0_exec (P := P) c hw
    grind [orgOK_zero]
  unfold oFix
  -- the height of the origin
  rcases hy with ⟨k0⟩ | ⟨k2⟩ | ⟨k1, hyR, h35, h36, hyv⟩
  · exact noq (fun S hS =>
        noHit_ext (by grind) hS) fun ex => ⟨_, auto .ifLtN_true, by omega⟩
  · exact noq (fun S hS =>
        noHit_ext (by grind) hS) fun ex => ⟨_, auto .ifLtN_false _ (auto .ifLtN_true), by omega⟩
  have t1 : ¬ c.nreg 140234 < c.nreg K1 := by grind
  have t2 : ¬ c.nreg K1 < c.nreg 140234 := by grind
  obtain ⟨c', k, ex, hk, ok⟩ : runs P W (ifEq 140237 K1 .skip oSide) c (20 + 4) c',
    OrgOK P C z σ c' := by
    refine ifEq_exec c (fun hq => ?_) fun hq => ?_
    · -- a symbolic point
      have hq' : c.nreg 140237 = 1 := by omega
      obtain ⟨s, hs, hl, hv⟩ := hf hq'
      exact ⟨c, 0, .skip hw, by omega, orgOK_one hq' k1 ⟨.sym s, hs, hl, hv⟩⟩
    · unfold oSide
      obtain ⟨hRx, ak⟩ := ax
      rcases ak with ⟨a0⟩ | ⟨a2⟩ | ⟨a1, hx1, -⟩
      · by_cases hs1 : σ = 1
        · obtain ⟨c', k, ex, hk, v37, v38, v39, v34⟩ := oBox_exec c hw hW
          refine ⟨c', _, auto .ifLtN_true _ (auto .ifLtN_false), by omega,
            orgOK_one v37 (by omega) ⟨.box (c.nreg (140234 + 2)), ⟨v38, v39⟩, h36, ?_⟩⟩
          grind [QRel]
        · obtain_c_11
          exact ⟨c', _, auto .ifLtN_true _ (auto .ifLtN_true), by omega, orgOK_zero v fun S hS =>
              noHit_ahead_side hσ (by grind) hS⟩
      · by_cases hs1 : σ = 1
        · obtain_c_11
          exact ⟨c', _, auto .ifLtN_false _ (auto .ifLtN_true _ (auto .ifLtN_false)), by omega,
            orgOK_zero v fun S hS =>
              noHit_ahead_side hσ (by grind) hS⟩
        · obtain ⟨c', k, ex, hk, v37, v38, v39, v34⟩ := oBox_exec c hw hW
          refine ⟨c', _, auto .ifLtN_false _ (auto .ifLtN_true _ (auto .ifLtN_true)), by omega,
            orgOK_one v37 (by omega) ⟨.box (c.nreg (140234 + 2)), ⟨v38, v39⟩, h36, ?_⟩⟩
          grind [QRel]
      · -- inside the slit
        obtain_c_11
        exact ⟨c', _, auto .ifLtN_false _ (auto .ifLtN_false), by omega, orgOK_zero v fun S hS =>
            noHit_above (auto hsl) hS⟩
  exact ⟨c', _, .ifLtN_false t1 (.ifLtN_false t2 ex), by omega, ok⟩

/-! ## The origin -/

/-- **The origin of the ray**: the shooting environment and the query decision. -/
theorem orig_exec (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv) (hW : hostWords P.n ≤ W)
    (hD : ChainDescAt c.nmem (c.nreg 140000 + 1) P.sheared H C)
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 140000 + 1))
    (hreg : ∀ H', HostAt c.nmem (c.nmem (c.nreg 140000 + 1)) H' → HostRegular P.n H')
    {o : Origin} (hoIn : c.OriginIn 140005 o) (hoLt : o.Lt P.n C.model)
    (hoK : (∃ p, o = .walk ⟨p, 0⟩) ∨ (C.model.InnerPt (o.eval C.model P.sheared) ∧
      ∀ x, o = .walk x → C.model.ProperPos P.sheared P.n x))
    (hroom : c.nreg ALLOC + 15800 ≤ W) (hMD : c.nreg 140000 + 1 ≤ W) :
    runs P W orig c 16000 c',
      ShEnv P W H C (o.eval C.model P.sheared) (dirOf (c.nreg 140008)) c' ∧
      OrgOK P C (o.eval C.model P.sheared) (dirOf (c.nreg 140008)) c' ∧
      FrameB Borg c c' ∧ c'.nreg 140403 = c.nreg 140000 + 1 := by
  have hn := chainModel_n C
  set z := o.eval C.model P.sheared with hz
  set σ := dirOf (c.nreg 140008) with hσd
  obtain ⟨c₁, k₁, e₁, hk₁, b1, b403, b41, b41', r₁, m₁⟩ := oInit_exec (P := P) c hw hMD
  have k₁' : agreesOn r c₁ c, 140000 ≤ r → r < 140010 := by grind
  have bA : c₁.nreg ALLOC = c.nreg ALLOC := by grind
  have L : LdEnv P W H C c₁ := ⟨hG, hW, by rwa [m₁, b403],
    by grind, by grind⟩
  have ex₀ : ∀ {c' k}, Exec P W (.ifLtN K1 140005 oWalk oSym) c₁ c' k →
      Exec P W orig c c' (k₁ + k) := fun ex => by exact e₁ ;; ex
  cases o with
  | sym s =>
    have hs₁ : c₁.SymPtIn 140005 s := auto symPtIn_of_eq
    have hb := innerPt_bounds C (show C.model.InnerPt z by
        grind)
    obtain ⟨c₂, k₂, e₂, hk₂, a30, a31, a34, a35, a36, a37, a38, r₂, m₂⟩ :=
      auto oSym_exec (P := P) c₁ e₁.wb_right
    have ex := ex₀ (.ifLtN_false (by
        cases s with
        | vtx i => rw [hs₁.1]; omega
        | onEdge e h => rw [hs₁.1]; omega) e₂)
    have hl : s.Lt P.n := hoLt
    have hzs : z = s.eval P.sheared := rfl
    refine ⟨c₂, _, ex, by omega, ⟨hG, hW, ?_, ?_, ?_, ?_, ⟨C.radius_pos, by grind⟩, Or.inr (Or.inr ⟨a34, hb.1, a35, by rw [a36]; exact hIdx_lt hl,
      by rw [a36, hzs]; exact hIdx_snd _ s⟩), ?_, dirOf_cases _⟩,
      orgOK_one a37 a34 ⟨.sym s, a38, hl, by grind [QRel]⟩,
      exec_frameB ex wr_orig, by grind⟩
    · rw [m₂, auto (show ∀ r, 140241 ≤ r → c₂.nreg r = c₁.nreg r by grind) 140403]; exact L.hD
    all_goals grind
  | walk x =>
    obtain ⟨o5⟩ := hoIn
    have q6 : c₁.nreg 140006 = x.edge := by grind
    have q7 : c₁.nreg 140007 = x.hgt := by grind
    have hxe := hoLt.1
    have hxP : C.model.ProperPos P.sheared P.n x := by
      grind [Core.Model.ProperPos, Model.param]
    have hxy : x.hgt = 0 ∨ |(C.model.pos P.sheared x).2| < C.radius := by
      rcases hoK with ⟨p⟩ | ⟨h, -⟩
      · grind
      · exact Or.inr (innerPt_bounds C h).1
    have hzx : z = C.model.pos P.sheared x := rfl
    obtain ⟨c₂, k₂, e₂, hk₂, rec₂, f₂, fl₂⟩ := auto ptLoad_exec'
      (e := 140006) (h := 140007) (B := 140230) c₁ e₁.wb_right L _ _ _
      _ (by rw [q6, q7]; omega) (by rw [q6, q7]; omega)
    rw [q6, q7, ← hzx] at rec₂
    rw [q6, q7] at fl₂
    obtain ⟨c₃, k₃, e₃, hk₃, ok, f₃⟩ := auto oFix_exec (σ := σ) c₂
      e₂.wb_right _ _ (dirOf_cases _) _ rec₂ fun hf hx hy => by
        rw [hzx] at hx hy ⊢
        refine walk_above C hxP (by omega) hx hy fun h => hf (fl₂ h.1 ?_)
        rcases h.2 with h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
    have ex := ex₀ (auto .ifLtN_true _ (e₂ ;; e₃))
    have k3 : keeps c₃ c₂ [140237, 140238, 140239] :=
      by grind
    have g403 : c₃.nreg 140403 = c.nreg 140000 + 1 := by
      grind
    have gA : c₃.nreg ALLOC = c.nreg ALLOC := by
      grind
    obtain ⟨ax, hy, -⟩ := rec₂
    refine ⟨c₃, _, ex, by omega, ⟨hG, hW, by rwa [show c₃.nmem = c.nmem by grind, g403],
      by grind, by grind, by grind, auto AbsRecW.copy (r' := 140230) (AbsRec.weak ax), ?_, ?_, dirOf_cases _⟩,
      ok, exec_frameB ex wr_orig, g403⟩
    all_goals grind [HRecS]
