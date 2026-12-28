module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleRamA

/-!
# WP-M (E7-B, RAM part 2): index helpers, the origin, the normalized query

* `ivS d p`, `iEdgeS d p`: the vertex of `Q` at walk vertex `p`, the walk edge carrying the edge
  `p` of `Q` (`iv`, `iEdge`), from the orientation bit `170014`;
* `originI`: the origin of the query as a symbolic point of `Q` (`oSym`) in `170020 … 170022`;
  `oSym_spec`: it is in range, evaluates to the origin, and lies within the coordinate bound.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs

@[expose] public section

variable {e b A n a r v₁ v₂ K : ℕ} {o : Origin}

variable {Q : Polygon}

/-! ## The origin as a symbolic point -/

/-- **The symbolic origin**: a walk position of the interior walk as a symbolic point of `Q`. -/
noncomputable def oSym (Q : Polygon) : Origin → SymPt
  | .sym p => p
  | .walk ⟨e, 0⟩ => .vtx (iv Q e)
  | .walk ⟨e, h + 1⟩ => .onEdge (iEdge Q e) h

/-- The edge of `Q` carrying the walk edge `e` (as `ShootCut.edgeOf` names it). -/
theorem edgeOf_iv (hn : 3 ≤ Q.n) (he : e < Q.n) :
    ShootCut.edgeOf Q.n (.vtx (iv Q e)) (.vtx (iv Q ((e + 1) % Q.n))) = iEdge Q e := by
  unfold iv iEdge
  by_cases hL : Q.LeftInside
  · grind [ShootCut.edgeOf]
  · simp only [hL, ↓reduceIte, ShootCut.edgeOf]
    by_cases h1 : e + 1 < Q.n
    · rw [Nat.mod_eq_of_lt h1, ite_eq_left h1, ite_eq_right]
      · omega
      · intro hc
        rcases (show Q.n - 1 - e + 1 < Q.n ∨ Q.n - 1 - e + 1 = Q.n by omega) with h2 | h2
        · rw [Nat.mod_eq_of_lt h2] at hc; omega
        · rw [h2, Nat.mod_self] at hc; omega
    · rw [show e + 1 = Q.n by omega, Nat.mod_self]
      simp only [lt_irrefl, ↓reduceIte]
      rw [ite_eq_right]
      · omega
      · intro hc
        rw [show Q.n - 1 - e = 0 by omega, Nat.zero_add, auto Nat.mod_eq_of_lt] at hc
        omega

/-- **The symbolic origin** is in range, evaluates to the origin and lies within the coordinate
bound (so it is an inner point of every chain model of `Q`). -/
theorem oSym_spec (hD : Q.DistinctHeights) (hn : 3 ≤ Q.n)
    (hol : o.Lt Q.n Q.interiorModel)
    (hof : (∃ p, o = .walk ⟨p, 0⟩) ∨ (Q.interiorModel.InnerPt (o.eval Q.interiorModel Q) ∧
      ∀ x, o = .walk x → Q.interiorModel.ProperPos Q Q.n x)) :
    (oSym Q o).Lt Q.n ∧ (oSym Q o).eval Q = o.eval Q.interiorModel Q ∧
      |(o.eval Q.interiorModel Q).1| ≤ Q.coordBound ∧
      |(o.eval Q.interiorModel Q).2| ≤ Q.coordBound := by
  have hbd : Q.interiorModel.InnerPt (o.eval Q.interiorModel Q) →
      |(o.eval Q.interiorModel Q).1| ≤ Q.coordBound ∧
      |(o.eval Q.interiorModel Q).2| ≤ Q.coordBound := innerPt_interior_bound
  cases o with
  | sym p =>
    refine ⟨hol, rfl, ?_⟩
    grind
  | walk x =>
    obtain ⟨e, h⟩ := x
    have he : e < Q.n := by have := hol.1; rw [mi_n] at this; omega
    cases h with
    | zero =>
      rw [show Origin.eval Q.interiorModel Q (.walk ⟨e, 0⟩) = Q.vtx (iv Q e) by
          show Chazelle.Geometry.lerp _ _ 0 = _
          rw [Chazelle.Geometry.lerp_zero, mi_wa he]]
      exact ⟨iv_lt he, rfl, Jordan.abs_fst_vtx_le_coordBound Q (iv_lt he),
        Jordan.abs_snd_vtx_le_coordBound Q (iv_lt he)⟩
    | succ h =>
      rcases hof with ⟨q⟩ | ⟨hin, hpp⟩
      · grind
      have hh : h < Q.n := by have := (hpp ⟨e, h + 1⟩ rfl).2.2; grind
      have hpos := auto ShootCut.pos_eq_onEdge Q.interiorModel hD _ (h := h)
        (sp₁ := .vtx (iv Q e)) (sp₂ := .vtx (iv Q ((e + 1) % Q.n))) (mi_wa he) (mi_wb he)
        (iv_lt he) (iv_lt (auto Nat.mod_lt)) (by
          simp only [HostEdgeOK, iv]
          split_ifs
          · omega
          · right
            rcases_e
            · rw [Nat.mod_eq_of_lt h3, auto Nat.mod_eq_of_lt]; omega
            · rw [h3, Nat.mod_self, show Q.n - 1 - 0 + 1 = Q.n by omega, Nat.mod_self]; omega) (by
          rw [mi_wa he, mi_wb he]
          refine hD _ _ (iv_lt he) (iv_lt (auto Nat.mod_lt)) ?_
          unfold iv
          split_ifs
          · intro hc
            rcases_e
            · rw [Nat.mod_eq_of_lt h3] at hc; omega
            · rw [h3, Nat.mod_self] at hc; omega
          · intro hc
            rcases_e
            · rw [Nat.mod_eq_of_lt h3] at hc; omega
            · rw [h3, Nat.mod_self] at hc; omega)
      rw [edgeOf_iv hn he] at hpos
      grind [iEdge, oSym, SymPt.Lt, Origin.eval]

/-! ## Index helpers on the RAM (input `170095`, output `170096`, scratch `170092`) -/

/-- `170096 := iv 170095` (the vertex of `Q` at a walk vertex). -/
def ivF : Stmt :=
  .ifLtN 170014 170011 (.instr (.subN 170096 170019 170095)) (.instr (.copyN 170096 170095))

/-- The value `ivF` computes, from the orientation bit `b` and `n - 1`. -/
def ivV (b n1 p : ℕ) : ℕ := if b < 1 then n1 - p else p

attribute [grind =] ivV

theorem ivF_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c)
    (h11 : c.nreg 170011 = 1) :
    runs P W ivF c 3 c',
      c' = { c with nreg := upd c.nreg 170096 (ivV (c.nreg 170014) (c.nreg 170019) (c.nreg 170095)) } := by
  unfold ivF ivV
  by_cases h : c.nreg 170014 < c.nreg 170011
  · exact ⟨_, _, .ifLtN_true h (Exec.subN hw 170096 170019 170095), by grind⟩
  · exact ⟨_, _, .ifLtN_false h (Exec.copyN hw 170096 170095), by grind⟩

/-- `ivV` is `iv` for the orientation bit of `Q`. -/
theorem ivV_eq (hb : b = 1 ↔ Q.LeftInside) (hb1 : b ≤ 1) (p : ℕ) :
    ivV b (Q.n - 1) p = iv Q p := by
  grind [iv]

/-- `170096 := iEdge 170095` (the walk edge carrying an edge of `Q`). -/
def iEdgeF : Stmt :=
  .ifLtN 170014 170011
    (block [.addN 170092 170095 170011] ;;
      .ifLtN 170092 170010 (block [.subN 170096 170019 170095, .subN 170096 170096 170011])
        (block [.copyN 170096 170019]))
    (block [.copyN 170096 170095])

/-- The value `iEdgeF` computes. -/
def iEdgeV (b n p : ℕ) : ℕ := if b < 1 then (if p + 1 < n then n - 1 - p - 1 else n - 1) else p

attribute [grind =] iEdgeV

theorem iEdgeF_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c)
    (h11 : c.nreg 170011 = 1) (h10 : c.nreg 170010 = P.n) (h19 : c.nreg 170019 = P.n - 1)
    (hp : c.nreg 170095 + 1 ≤ W) :
    runs P W iEdgeF c 7 c', c'.nreg 170096 = iEdgeV (c.nreg 170014) P.n (c.nreg 170095) ∧
      keeps c' c [170096, 170092] ∧ c'.nmem = c.nmem ∧
      sameRest c' c := by
  unfold iEdgeF iEdgeV
  by_cases h : c.nreg 170014 < c.nreg 170011
  · refine spec_ifLtN_true h ?_
    refine spec_seq ?_
    exec_block
    · omega
    by_cases h2 : c.nreg 170095 + 1 < P.n
    · refine_spec_ifLtN_true_3
      grind
    · refine_spec_ifLtN_false
      grind
  · refine spec_ifLtN_false h ?_
    exec_block
    grind

/-- `iEdgeV` is `iEdge` for the orientation bit of `Q`. -/
theorem iEdgeV_eq (hb : b = 1 ↔ Q.LeftInside) (hb1 : b ≤ 1) (p : ℕ) :
    iEdgeV b Q.n p = iEdge Q p := by
  grind [iEdge]

/-! ## The static environment -/

/-- The static data of an interior query. -/
structure Stat where
  /-- The entry allocator (the host record). -/
  A₀ : ℕ
  /-- The entry memory. -/
  m₀ : ℕ → ℕ
  /-- The context handle. -/
  h : ℕ
  /-- The weight bound. -/
  γ : ℕ
  /-- The subarc ends. -/
  e₁ : ℕ
  h₁ : ℕ
  e₂ : ℕ
  h₂ : ℕ
  /-- The direction code. -/
  dir : ℕ
  /-- The symbolic origin. -/
  o : SymPt

/-- The host record `Host.whole n` at `A`: one run item `0 … n - 1`. -/
theorem hostAt_whole {m : ℕ → ℕ} (h0 : m A = 1) (h1 : m (A + 1) = 0) (h2 : m (A + 2) = 0)
    (h3 : m (A + 3) = n - 1) : HostAt m A (Host.whole n) := by
  grind [HostAt, Host.whole]

/-- **The static environment** of the adapter at `c`: the saved inputs and constants in band
`17`, the symbolic origin, the entry memory below `A₀`, the host record at `A₀`, the grade
table and the weight bound. -/
structure SEnv (P : Polygon) (W : ℕ) (O : OracleIface) (s : Stat) (c : Config) : Prop where
  good : P.GoodEnv
  hW : hostWords P.n ≤ W
  r1 : c.nreg 170001 = s.e₁
  r2 : c.nreg 170002 = s.h₁
  r3 : c.nreg 170003 = s.e₂
  r4 : c.nreg 170004 = s.h₂
  r8 : c.nreg 170008 = s.dir
  r9 : c.nreg 170009 = s.γ
  r13 : c.nreg 170013 = s.h
  r10 : c.nreg 170010 = P.n
  r11 : c.nreg 170011 = 1
  r12 : c.nreg 170012 = 0
  r18 : c.nreg 170018 = 2
  r19 : c.nreg 170019 = P.n - 1
  lb : c.nreg 170014 = 1 ↔ P.sheared.LeftInside
  lb1 : c.nreg 170014 ≤ 1
  r15 : c.nreg 170015 = s.A₀
  r16 : c.nreg 170016 = s.m₀ (s.h + 2)
  r17 : c.nreg 170017 = s.m₀ (s.h + 3)
  org : c.SymPtIn 170020 s.o
  mem : ∀ a, a < s.A₀ → c.nmem a = s.m₀ a
  host0 : c.nmem s.A₀ = 1
  host1 : c.nmem (s.A₀ + 1) = 0
  host2 : c.nmem (s.A₀ + 2) = 0
  host3 : c.nmem (s.A₀ + 3) = P.n - 1
  alloc : s.A₀ + 8 ≤ c.nreg ALLOC
  grade : Robust s.A₀ s.m₀ (fun m => GradeRaw O P m s.h s.A₀)
  cap : s.γ ≤ 2 ^ (s.m₀ s.h - 1)

namespace SEnv

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat} {c c' : Config}

section
variable (h : SEnv P W O s c)
include h

/-- **The static environment survives** every step that keeps the registers `170000 … 170029`,
the memory below the allocator, and does not lower the allocator. -/
theorem keep (hr : agreesOn r c' c, 170000 ≤ r → r < 170030)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (ha : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    SEnv P W O s c' := by
  have k := hr
  have hal := h.alloc
  refine ⟨h.good, h.hW, (k _ (by omega) (by omega)).trans h.r1, (k _ (by omega) (by omega)).trans h.r2,
    (k _ (by omega) (by omega)).trans h.r3, (k _ (by omega) (by omega)).trans h.r4,
    (k _ (by omega) (by omega)).trans h.r8, (k _ (by omega) (by omega)).trans h.r9,
    (k _ (by omega) (by omega)).trans h.r13, (k _ (by omega) (by omega)).trans h.r10,
    (k _ (by omega) (by omega)).trans h.r11, (k _ (by omega) (by omega)).trans h.r12,
    (k _ (by omega) (by omega)).trans h.r18, (k _ (by omega) (by omega)).trans h.r19,
    by grind [lb], by grind [lb1],
    (k _ (by omega) (by omega)).trans h.r15, (k _ (by omega) (by omega)).trans h.r16,
    (k _ (by omega) (by omega)).trans h.r17,
    auto NFLoc.symPtIn_copy h.org,
    fun a ha => (auto hm a).trans (h.mem a ha), (hm _ (by omega)).trans h.host0,
    (hm _ (by omega)).trans h.host1, (hm _ (by omega)).trans h.host2,
    (hm _ (by omega)).trans h.host3, by omega, h.grade, h.cap⟩

theorem n3 : 3 ≤ P.n := Chazelle.Jordan.simple_three_le h.good.1

theorem nW : P.n + 3 ≤ W := by have := h.hW; grind

theorem hostAt : HostAt c.nmem s.A₀ (Host.whole P.n) :=
  hostAt_whole h.host0 h.host1 h.host2 h.host3

end

theorem qn : P.sheared.n = P.n := shear_n _ _

section
variable (h : SEnv P W O s c) (p : ℕ)
include h

theorem ivv :
    ivV (c.nreg 170014) (c.nreg 170019) p = iv P.sheared p := by
  rw [h.r19, ← qn]; exact ivV_eq h.lb h.lb1 p

theorem iev :
    iEdgeV (c.nreg 170014) P.n p = iEdge P.sheared p := by
  rw [← qn]; exact iEdgeV_eq h.lb h.lb1 p

end

end SEnv

/-! ## The origin on the RAM -/

/-- **The symbolic origin** into `170020 … 170022`. -/
def originI : Stmt :=
  .ifLtN 170005 170018
    (block [.copyN 170020 170005, .copyN 170021 170006, .copyN 170022 170007])
    (.ifLtN 170012 170007
      (block [.constN 170020 1, .subN 170022 170007 170011, .copyN 170095 170006] ;;
        iEdgeF ;; block [.copyN 170021 170096])
      (block [.constN 170020 0, .copyN 170095 170006] ;;
        ivF ;; block [.copyN 170021 170096]))

/-- The registers `originI` writes. -/
def BorgR (r : ℕ) : Prop :=
  r = 170020 ∨ r = 170021 ∨ r = 170022 ∨ r = 170092 ∨ r = 170095 ∨ r = 170096

attribute [grind =] BorgR

theorem originI_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c)
    (hn : 3 ≤ P.n) (h11 : c.nreg 170011 = 1) (h10 : c.nreg 170010 = P.n)
    (h12 : c.nreg 170012 = 0) (h18 : c.nreg 170018 = 2) (h19 : c.nreg 170019 = P.n - 1)
    (hlb : c.nreg 170014 = 1 ↔ P.sheared.LeftInside) (hlb1 : c.nreg 170014 ≤ 1)
 (ho : c.OriginIn 170005 o) (hol : o.Lt P.n P.sheared.interiorModel)
    (hW : P.n + 3 ≤ W) :
    runs P W originI c 14 c', c'.SymPtIn 170020 (oSym P.sheared o) ∧
      (agreesOn r c' c, ¬ BorgR r) ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  have_hQ_3
  cases o with
  | sym p =>
    refine spec_ifLtN_true (by
        cases p with
        | vtx i => rw [ho.1]; omega
        | onEdge e h => rw [ho.1]; omega) ?_
    exec_block
    refine ⟨by omega, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    · refine NFLoc.symPtIn_copy ho (by config_simp) (by config_simp) (by config_simp)
    · unfold BorgR at hr; simp only [Config.nreg_mk, upd]; split_ifs <;> first | rfl | omega
  | walk x =>
    obtain ⟨e, hh⟩ := x
    obtain ⟨k2, k6, k7⟩ := ho
    have k7' : c.nreg 170007 = hh := k7
    refine spec_ifLtN_false (by omega) ?_
    have he : e < P.n := by have := hol.1; rw [mi_n, hQ] at this; omega
    cases hh with
    | zero =>
      refine spec_ifLtN_false (by omega) ?_
      refine spec_seq ?_
      exec_block
      all_goals first | omega | skip
      refine spec_seq ?_
      obtain ⟨c₁, k₁, e₁, hk₁, rfl⟩ := ivF_exec _ ‹_› (by grind)
      refine_e₁
      exec_block
      grind [oSym, Config.SymPtIn, iv]
    | succ h =>
      refine_spec_ifLtN_true_6
      all_goals first | omega | skip
      refine spec_seq ?_
      obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto iEdgeF_exec (P := P) _ ‹_›
      refine_e₁
      exec_block
      grind [oSym, Config.SymPtIn, iEdge]

/-! ## Conditional assignments -/

/-- **A conditional assignment**: both branches assign the register `r`. -/
theorem exec_ite_upd {P : Polygon} {W : ℕ} {s₁ s₂ : Stmt} (c : Config)
    (h₁ : c.nreg a < c.nreg b → ∃ k, Exec P W s₁ c { c with nreg := upd c.nreg r v₁ } k ∧ k ≤ K)
    (h₂ : ¬ c.nreg a < c.nreg b → ∃ k, Exec P W s₂ c { c with nreg := upd c.nreg r v₂ } k ∧ k ≤ K) :
    ∃ k, Exec P W (.ifLtN a b s₁ s₂) c
      { c with nreg := upd c.nreg r (if c.nreg a < c.nreg b then v₁ else v₂) } k ∧ k ≤ K + 2 := by
  by_cases_h
  · obtain ⟨k, e, hk⟩ := h₁ h
    exact ⟨k + 1, by rw [ite_eq_left h]; exact .ifLtN_true h e, by omega⟩
  · obtain ⟨k, e, hk⟩ := h₂ h
    exact ⟨k + 2, by rw [ite_eq_right h]; exact .ifLtN_false h e, by omega⟩

theorem exec_skip_upd {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c) (r : ℕ) :
    Exec P W .skip c { c with nreg := upd c.nreg r (c.nreg r) } 0 := by
  rw [upd_eq_self]; exact .skip hw

theorem exec_constN_upd {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c) (r v : ℕ)
    (hv : v ≤ W) : Exec P W (block [.constN r v]) c { c with nreg := upd c.nreg r v } 1 :=
  Exec.block_cons (Exec.constN hw r v hv) (Exec.block_nil (Exec.constN (P := P) hw r v hv).wb_right)

theorem exec_copyN_upd {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c) (r a : ℕ) :
    Exec P W (block [.copyN r a]) c { c with nreg := upd c.nreg r (c.nreg a) } 1 :=
  Exec.block_cons (Exec.copyN hw r a) (Exec.block_nil (Exec.copyN (P := P) hw r a).wb_right)

theorem exec_subN_upd {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c) (r a b : ℕ) :
    Exec P W (block [.subN r a b]) c { c with nreg := upd c.nreg r (c.nreg a - c.nreg b) } 1 :=
  Exec.block_cons (Exec.subN hw r a b) (Exec.block_nil (Exec.subN (P := P) hw r a b).wb_right)

theorem exec_addN_upd {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c) (r a b : ℕ)
    (hv : c.nreg a + c.nreg b ≤ W) :
    Exec P W (block [.addN r a b]) c { c with nreg := upd c.nreg r (c.nreg a + c.nreg b) } 1 :=
  Exec.block_cons (Exec.addN hw r a b hv) (Exec.block_nil (Exec.addN (P := P) hw r a b hv).wb_right)
