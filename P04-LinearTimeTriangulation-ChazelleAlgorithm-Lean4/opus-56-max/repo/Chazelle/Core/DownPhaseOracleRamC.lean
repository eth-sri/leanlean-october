module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleRamB

/-!
# WP-M (E7-B, RAM part 3): the normalized query

`normI` computes, from the saved subarc ends `⟨e₁, h₁⟩`, `⟨e₂, h₂⟩`:

* `170030`: the normalized end code `h₂' = nh e₂ h₂` (`normA`);
* `170031`: the offset `ee = eeOf e₁ h₁ e₂ h₂'` of the end edge (`normB`, `normC`; on one edge,
  the key order by two sign tests, `ltS`);
* `170032`: the number `L = spanL ee h₂'` of walk edges met (`normD`).

Scratch: `170092 … 170129` and the sign kernel.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

variable {e h h' n e₁ e₂ h₂ a b x y ee h₁ : ℕ}

variable {Q : Polygon}

/-! ## Mathematics -/

/-- The height vertex of a position of the interior walk (the start vertex for the code `0`). -/
noncomputable def hI (Q : Polygon) (e h : ℕ) : ℕ := if h = 0 then iv Q e else h - 1

theorem mi_hgtY (he : e < Q.n) :
    Q.interiorModel.hgtY Q ⟨e, h⟩ = (Q.vtx (hI Q e h)).2 := by
  unfold hI Model.hgtY
  cases h with
  | zero => simp only [↓reduceIte]; rw [mi_wa he]
  | succ h => simp

/-- **Parameters on one edge of the interior walk** compare like the heights of their height
vertices, in the direction of the edge. -/
theorem param_lt_iff_iw (hD : Q.DistinctHeights) (hn : 3 ≤ Q.n) (he : e < Q.n) :
    Q.interiorModel.param Q ⟨e, h⟩ < Q.interiorModel.param Q ⟨e, h'⟩ ↔
      ((Q.vtx (iv Q e)).2 < (Q.vtx (iv Q ((e + 1) % Q.n))).2 ∧
          (Q.vtx (hI Q e h)).2 < (Q.vtx (hI Q e h')).2) ∨
        (¬ (Q.vtx (iv Q e)).2 < (Q.vtx (iv Q ((e + 1) % Q.n))).2 ∧
          (Q.vtx (hI Q e h')).2 < (Q.vtx (hI Q e h)).2) := by
  have hnh : (Q.interiorModel.wa e).2 ≠ (Q.interiorModel.wb e).2 := by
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
      · rw [h3, Nat.mod_self] at hc; omega
  have hk := Model.key_lt_key_iff_of_same_edge (Q := Q)
    (x := ⟨e, h⟩) (y := ⟨e, h'⟩) rfl hnh
  unfold Model.key at hk
  simp only [add_lt_add_iff_left] at hk
  rw [hk, mi_hgtY he, mi_hgtY he, mi_wa he, mi_wb he]
  have hnh' := hnh
  rw [mi_wa he, mi_wb he] at hnh'
  grind

theorem dOf_eq (h1 : e₁ < n) (h2 : e₂ < n) :
    WalkEmbed.dOf n e₁ e₂ = if e₂ + n - e₁ < n then e₂ + n - e₁ else e₂ + n - e₁ - n := by
  unfold WalkEmbed.dOf
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

/-! ## The programs -/

/-- The normalized end code into `170030`. -/
def normA : Stmt :=
  block [.copyN 170095 170003] ;; ivF ;;
    block [.copyN 170100 170096, .copyN 170030 170004, .subN 170101 170004 170011] ;;
      .ifLtN 170012 170004
        (.ifLtN 170101 170100 .skip (.ifLtN 170100 170101 .skip (block [.constN 170030 0])))
        .skip

/-- `170102 := dOf n e₁ e₂`. -/
def normB : Stmt :=
  block [.addN 170102 170003 170010, .subN 170102 170102 170001] ;;
    .ifLtN 170102 170010 .skip (block [.subN 170102 170102 170010])

/-- The kernel slots of the key comparison on one edge. -/
def ltSlots : Stmt :=
  block [.constN 170110 0, .copyN 170111 170106, .constN 170113 0, .copyN 170114 170107,
    .constN 170116 0, .copyN 170117 170104, .constN 170119 0, .copyN 170120 170105]

/-- The preparation of the key comparison: the four height vertices into the kernel slots. -/
def ltPrep : Stmt :=
  block [.copyN 170095 170001] ;; ivF ;;
    block [.copyN 170106 170096, .addN 170095 170001 170011] ;;
      .ifLtN 170095 170010 .skip (block [.constN 170095 0]) ;;
        ivF ;;
          block [.copyN 170107 170096, .copyN 170104 170106, .subN 170105 170030 170011] ;;
            .ifLtN 170012 170002 (block [.subN 170104 170002 170011]) .skip ;;
              ltSlots

/-- The two sign tests of the key comparison. -/
def ltKer : Stmt :=
  SweepPrim.kbit 170110 170113 170110 1 170108 ;;
    .ifLtN 170012 170108 (SweepPrim.kbit 170116 170119 170116 1 170103)
      (SweepPrim.kbit 170119 170116 170119 1 170103)

/-- **The key order on the start edge** (`170103`), for a nonzero end code. -/
def ltK : Stmt := ltPrep ;; ltKer

/-- The key order on the start edge: false for the end code `0`. -/
def ltS : Stmt := .ifLtN 170030 170011 (block [.constN 170103 0]) ltK

/-- The offset of the end edge into `170031`. -/
def normC : Stmt :=
  .ifLtN 170012 170102 (block [.copyN 170031 170102])
    (ltS ;; .ifLtN 170012 170103 (block [.constN 170031 0]) (block [.copyN 170031 170010]))

/-- The number of edges met into `170032`. -/
def normD : Stmt :=
  block [.copyN 170032 170031] ;;
    .ifLtN 170012 170030 (block [.addN 170032 170032 170011]) .skip

/-- **The normalized query.** -/
def normI : Stmt := normA ;; normB ;; normC ;; normD

/-- The registers `normI` writes: `170030 … 170032`, the scratch `170090 … 170129`, the
kernel. -/
def Bnorm (r : ℕ) : Bool :=
  decide (170030 ≤ r ∧ r < 170033) || decide (170090 ≤ r ∧ r < 170130) || Bk r

attribute [grind =] Bnorm

theorem wr_normI : wr Bnorm normI = true := by
  have hk : ∀ a b d op dst, 170090 ≤ dst → dst < 170130 → wr Bnorm (SweepPrim.kbit a b d op dst) = true :=
    fun a b d op dst h1 h2 => auto SweepPrim.wr_mono (SweepPrim.wr_kbit a b d op dst)
  decide

/-! ## Execution -/

set_option hygiene false

local macro "refine_spec_skip" : tactic => `(tactic| (
    refine spec_skip ‹_› ⟨by omega, ?_, fun r a b d e f => ?_, rfl, rfl, rfl, rfl⟩))

local macro "refine_spec_seq_7" : tactic => `(tactic| (
    refine spec_seq ?_
    exec_block
    refine spec_seq ?_
    obtain ⟨c₁, k₁, e₁, hk₁, rfl⟩ := ivF_exec (P := P) _ ‹_› (by exact hS.r11)))

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

section
variable (c : Config) (hw : WordsBounded W c) (hS : SEnv P W O s c)
include hw hS

/-- **The normalized end code.** -/
theorem normA_exec :
    runs P W normA c 14 c', c'.nreg 170030 = nh P.sheared s.e₂ s.h₂ ∧
      keeps c' c [170030, 170095, 170096, 170100, 170101] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  refine_spec_seq_7
  refine_e₁
  refine spec_seq ?_
  exec_block
  have hσ : ivV (c.nreg 170014) (c.nreg 170019) (c.nreg 170003) = iv P.sheared s.e₂ := by
    rw [hS.ivv, hS.r3]
  by_cases h0 : c.nreg 170012 < c.nreg 170004
  · refine spec_ifLtN_true (by grind) ?_
    by_cases h1 : c.nreg 170004 - 1 < iv P.sheared s.e₂
    · refine spec_ifLtN_true (by config_simp; rw [hS.r11, hσ]; omega) ?_
      refine_spec_skip
      · config_simp; unfold nh; rw [hS.r4, ite_eq_right (by rw [hS.r4] at h1; omega)]
      · simp_nreg_mk
    by_cases h2 : iv P.sheared s.e₂ < c.nreg 170004 - 1
    · refine spec_ifLtN_false (by config_simp; rw [hS.r11, hσ]; omega)
        (spec_ifLtN_true (by config_simp; rw [hS.r11, hσ]; omega) ?_)
      refine_spec_skip
      · config_simp; unfold nh; rw [hS.r4, ite_eq_right (by rw [hS.r4] at h2; omega)]
      · simp_nreg_mk
    · refine spec_ifLtN_false (by config_simp; rw [hS.r11, hσ]; omega)
        (spec_ifLtN_false (by config_simp; rw [hS.r11, hσ]; omega) ?_)
      exec_block
      all_goals first | omega | skip
      refine ⟨by omega, ?_, fun r a b d e f => ?_, rfl, rfl, rfl, rfl⟩
      · config_simp; unfold nh
        rw [hS.r12, hS.r4] at h0; rw [hS.r4] at h1 h2
        grind
      · simp_nreg_mk
  · refine spec_ifLtN_false (by grind) ?_
    refine_spec_skip
    · config_simp; unfold nh; rw [hS.r12, hS.r4] at h0; rwd [hS.r4, ite_eq_right]
    · simp_nreg_mk

/-- **The offset of the end edge** (`dOf`). -/
theorem normB_exec
    (h1 : s.e₁ < P.n) (h2 : s.e₂ < P.n) :
    runs P W normB c 5 c', c'.nreg 170102 = WalkEmbed.dOf P.n s.e₁ s.e₂ ∧
      c' = { c with nreg := upd c.nreg 170102 (c'.nreg 170102) } := by
  have_hW
  refine spec_seq ?_
  exec_block
  · rw [hS.r3, hS.r10]; omega
  by_cases hc : s.e₂ + P.n - s.e₁ < P.n
  · refine spec_ifLtN_true (by config_simp; rw [hS.r3, hS.r10, hS.r1]; omega) ?_
    refine spec_skip ‹_› ⟨by omega, ?_, ?_⟩
    · config_simp; rw [hS.r3, hS.r10, hS.r1, dOf_eq h1 h2, ite_eq_left hc]
    grind
  · refine spec_ifLtN_false (by config_simp; rw [hS.r3, hS.r10, hS.r1]; omega) ?_
    exec_block
    refine ⟨by omega, ?_, ?_⟩
    · config_simp; rw [hS.r3, hS.r10, hS.r1, dOf_eq h1 h2, ite_eq_right hc]
    grind

end

end exec

/-- The registers `ltS` writes. -/
def BltS (r : ℕ) : Bool :=
  decide (r = 170092 ∨ r = 170095 ∨ r = 170096 ∨ (170103 ≤ r ∧ r < 170122)) || Bk r

attribute [grind =] BltS

theorem wr_ltS : wr BltS ltS = true := by
  have hk : ∀ a b d op dst, 170103 ≤ dst → dst < 170122 →
      wr BltS (SweepPrim.kbit a b d op dst) = true :=
    fun a b d op dst h1 h2 => auto SweepPrim.wr_mono (SweepPrim.wr_kbit a b d op dst)
  decide

section exec2

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

/-- The registers `ltPrep` writes. -/
def Bprep (r : ℕ) : Bool :=
  decide (r = 170092 ∨ r = 170095 ∨ r = 170096 ∨ (170104 ≤ r ∧ r < 170122))

attribute [grind =] Bprep

theorem wr_ltPrep : wr Bprep ltPrep = true := by decide

section
variable (c : Config) (hw : WordsBounded W c)
include hw

/-- **The preparation**: the kernel slots hold the vertices `iv e₁`, `iv (e₁ + 1)` (the ends of
the start edge) and the height vertices of the two positions. -/
theorem ltPrep_exec (hS : SEnv P W O s c)
    (he1 : s.e₁ < P.n) (h30 : c.nreg 170030 = h₂) :
    runs P W ltPrep c 40 c', c'.SymPtIn 170110 (.vtx (iv P.sheared s.e₁)) ∧
      c'.SymPtIn 170113 (.vtx (iv P.sheared ((s.e₁ + 1) % P.n))) ∧
      c'.SymPtIn 170116 (.vtx (hI P.sheared s.e₁ s.h₁)) ∧
      c'.SymPtIn 170119 (.vtx (h₂ - 1)) ∧ FrameB Bprep c c' := by
  have hW := hS.nW
  obtain ⟨c', k, ex, hk, post⟩ : runs P W ltPrep c 40 c',
    (c'.SymPtIn 170110 (.vtx (iv P.sheared s.e₁)) ∧
      c'.SymPtIn 170113 (.vtx (iv P.sheared ((s.e₁ + 1) % P.n))) ∧
      c'.SymPtIn 170116 (.vtx (hI P.sheared s.e₁ s.h₁)) ∧
      c'.SymPtIn 170119 (.vtx (h₂ - 1))) := by
    refine_spec_seq_7
    refine_e₁
    refine spec_seq ?_
    exec_block
    · config_simp; rw [hS.r1, hS.r11]; omega
    refine spec_seq ?_
    -- `(e₁ + 1) mod n` in `170095`
    obtain ⟨k₂, e₂, hk₂⟩ := exec_ite_upd (P := P) (a := 170095) (b := 170010) _
      (fun _ => ⟨0, exec_skip_upd ‹_› 170095, by omega⟩)
      fun _ => ⟨1, auto exec_constN_upd ‹_› 170095 0, le_rfl⟩
    refine ⟨_, _, e₂, ?_⟩
    refine spec_seq ?_
    obtain ⟨c₃, k₃, e₃, hk₃, rfl⟩ := ivF_exec (P := P) _ e₂.wb_right (by exact hS.r11)
    refine ⟨_, _, e₃, ?_⟩
    have w₃ := e₃.wb_right
    refine spec_seq ?_
    exec_block
    refine spec_seq ?_
    obtain ⟨k₄, e₄, hk₄⟩ := exec_ite_upd (P := P) (a := 170012) (b := 170002) _
      (fun _ => ⟨1, exec_subN_upd ‹_› 170104 170002 170011, le_rfl⟩)
      fun _ => ⟨0, exec_skip_upd ‹_› 170104, by omega⟩
    refine ⟨_, _, e₄, ?_⟩
    have w₄ := e₄.wb_right
    exec_block
    all_goals first | omega | skip
    refine ⟨by omega, ⟨by config_simp, ?_⟩, ⟨by config_simp, ?_⟩, ⟨by config_simp, ?_⟩,
      ⟨by config_simp, ?_⟩⟩
    · config_simp; rw [hS.ivv, hS.r1]
    · config_simp
      rw [hS.r1, hS.r11, hS.r10, hS.ivv]
      congr 1
      split_ifs with hc
      · rw [Nat.mod_eq_of_lt hc]
      · rw [show s.e₁ + 1 = P.n by omega, Nat.mod_self]
    · config_simp
      rw [hS.r12, hS.r2, hS.r11, hS.ivv, hS.r1]
      grind [hI]
    · config_simp; rw [h30, hS.r11]
  exact ⟨c', k, ex, hk, post.1, post.2.1, post.2.2.1, post.2.2.2, exec_frameB ex wr_ltPrep⟩

/-- **The two sign tests**: the bit `170103` is the key order of the two positions. -/
theorem ltKer_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
    (h12 : c.nreg 170012 = 0) (ha : a < P.n) (hb : b < P.n) (hx : x < P.n)
    (hy : y < P.n) (s1 : c.SymPtIn 170110 (.vtx a)) (s2 : c.SymPtIn 170113 (.vtx b))
    (s3 : c.SymPtIn 170116 (.vtx x)) (s4 : c.SymPtIn 170119 (.vtx y)) :
    runs P W ltKer c 490 c', c'.nreg 170103 ≤ 1 ∧
      (c'.nreg 170103 = 1 ↔ (P.sheared.vtx a).2 < (P.sheared.vtx b).2 ∧ (P.sheared.vtx x).2 < (P.sheared.vtx y).2 ∨
        ¬ (P.sheared.vtx a).2 < (P.sheared.vtx b).2 ∧ (P.sheared.vtx y).2 < (P.sheared.vtx x).2) := by
  unfold ltKer
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, b₁, t₁⟩ := auto SweepPrim.kbit_exec hG hW c hw (op := 1) (dst := 170108) _
    _ _ _ _ (sa := .vtx a) (sb := .vtx b)
    (sd := .vtx a) ha hb ha s1 s2 s1
  have kp : agreesOn r c₁ c, 10500 ≤ r → r ≠ 170108 := by grind
  have s3' : c₁.SymPtIn 170116 (.vtx x) := auto NFLoc.symPtIn_copy
  have s4' : c₁.SymPtIn 170119 (.vtx y) := auto NFLoc.symPtIn_copy
  simp only [SignTest, SymPt.eval] at t₁
  by_cases hup : c₁.nreg 170012 < c₁.nreg 170108
  · obtain ⟨c₂, k₂, e₂, hk₂, F₂, b₂, t₂⟩ := auto SweepPrim.kbit_exec hG hW c₁ e₁.wb_right (op := 1) (dst := 170103) _
      _ _ _ _ (sa := .vtx x) (sb := .vtx y)
      (sd := .vtx x) hx hy hx s3' s4' s3'
    simp only [SignTest, SymPt.eval] at t₂
    refine ⟨c₂, _, e₁ ;; .ifLtN_true hup e₂, by omega, b₂, ?_⟩
    grind
  · obtain ⟨c₂, k₂, e₂, hk₂, F₂, b₂, t₂⟩ := auto SweepPrim.kbit_exec hG hW c₁ e₁.wb_right (op := 1) (dst := 170103) _
      _ _ _ _ (sa := .vtx y) (sb := .vtx x)
      (sd := .vtx y) hy hx hy s4' s3' s4'
    simp only [SignTest, SymPt.eval] at t₂
    refine ⟨c₂, _, e₁ ;; .ifLtN_false hup e₂, by omega, b₂, ?_⟩
    grind

/-- **The key order on the start edge** (`170103`, for the end code in `170030`). -/
theorem ltS_exec (hS : SEnv P W O s c)
    (he1 : s.e₁ < P.n) (hh1 : s.h₁ ≤ P.n)
    (hx0 : 0 ≤ P.sheared.interiorModel.param P.sheared ⟨s.e₁, s.h₁⟩)
    (h30 : c.nreg 170030 = h₂) (h2n : h₂ ≤ P.n) :
    runs P W ltS c 840 c', c'.nreg 170103 ≤ 1 ∧
      (c'.nreg 170103 = 1 ↔ P.sheared.interiorModel.param P.sheared ⟨s.e₁, s.h₁⟩ <
        P.sheared.interiorModel.param P.sheared ⟨s.e₁, h₂⟩) ∧ FrameB BltS c c' := by
  have_hQ_3
  have hD := ShootCut.goodEnv_distinct hS.good
  have hn := hS.n3
  obtain ⟨c', k, ex, hk, b, t⟩ : runs P W ltS c 840 c', c'.nreg 170103 ≤ 1 ∧
      (c'.nreg 170103 = 1 ↔ P.sheared.interiorModel.param P.sheared ⟨s.e₁, s.h₁⟩ <
        P.sheared.interiorModel.param P.sheared ⟨s.e₁, h₂⟩) := by
    unfold ltS
    by_cases h0 : c.nreg 170030 < c.nreg 170011
    · have hz : h₂ = 0 := by rw [← h30]; rw [hS.r11] at h0; omega
      refine spec_ifLtN_true h0 ?_
      exec_block
      all_goals grind [Model.param]
    · refine spec_ifLtN_false h0 ?_
      have h21 : 1 ≤ h₂ := by rw [← h30]; rw [hS.r11] at h0; omega
      obtain ⟨c₁, k₁, e₁, hk₁, s1, s2, s3, s4, F₁⟩ := auto ltPrep_exec c
      obtain ⟨c₂, k₂, e₂, hk₂, b₂, t₂⟩ := auto ltKer_exec c₁ e₁.wb_right hS.good hS.nW (by rwd [F₁.1]; exact hS.r12)
        (by grind [iv]) (by
          have := iv_lt (p := (s.e₁ + 1) % P.n) (by rw [hQ]; exact auto Nat.mod_lt)
          omega)
        (by grind [hI, iv])
        _ s1 s2 s3 s4
      refine ⟨c₂, _, e₁ ;; e₂, by omega, b₂, ?_⟩
      grind [hI, param_lt_iff_iw]
  exact ⟨c', k, ex, hk, b, t, exec_frameB ex wr_ltS⟩

end

theorem wr_normC : wr (fun r => BltS r || decide (r = 170031)) normC = true := by
  refine Bool.and_eq_true_iff.2 ⟨by decide, Bool.and_eq_true_iff.2
    ⟨auto SweepPrim.wr_mono wr_ltS, by decide⟩⟩

section
variable (c : Config) (hw : WordsBounded W c) (hS : SEnv P W O s c)
include hw hS

/-- **The offset of the end edge** into `170031`. -/
theorem normC_exec
    (he1 : s.e₁ < P.n) (he2 : s.e₂ < P.n) (hh1 : s.h₁ ≤ P.n)
    (hx0 : 0 ≤ P.sheared.interiorModel.param P.sheared ⟨s.e₁, s.h₁⟩)
    (h30 : c.nreg 170030 = h₂) (h2n : h₂ ≤ P.n)
    (h102 : c.nreg 170102 = WalkEmbed.dOf P.n s.e₁ s.e₂) :
    runs P W normC c 850 c', c'.nreg 170031 = eeOf P.sheared s.e₁ s.h₁ s.e₂ h₂ ∧
      (agreesOn r c' c, r ≠ 170031 → BltS r = false) := by
  unfold normC eeOf
  rw [show P.sheared.n = P.n from shear_n _ _]
  by_cases hd : c.nreg 170012 < c.nreg 170102
  · refine spec_ifLtN_true hd ?_
    exec_block
    grind
  · refine spec_ifLtN_false hd ?_
    have hd0 : WalkEmbed.dOf P.n s.e₁ s.e₂ = 0 := by rw [hS.r12, h102] at hd; omega
    obtain ⟨c₁, k₁, e₁, hk₁, b₁, t₁, F₁⟩ := auto ltS_exec c
    have k12 : c₁.nreg 170012 = 0 := by
      rwd [F₁.1]; exact hS.r12
    have k10 : c₁.nreg 170010 = P.n := by
      rwd [F₁.1]; exact hS.r10
    have w₁ := e₁.wb_right
    refine_spec_seq_2
    rw [ite_eq_left hd0, show s.e₂ = s.e₁ by
        have := WalkEmbed.add_dOf he1 he2
        rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt he1] at this; omega]
    by_cases hb : c₁.nreg 170012 < c₁.nreg 170103
    · refine spec_ifLtN_true hb ?_
      exec_block
      all_goals grind
    · refine spec_ifLtN_false hb ?_
      exec_block
      grind

/-- **The number of edges met** into `170032`. -/
theorem normD_exec
    (h30 : c.nreg 170030 = h₂) (h31 : c.nreg 170031 = ee) (hee : ee + 1 ≤ W) :
    runs P W normD c 4 c', c'.nreg 170032 = spanL ee h₂ ∧
      c' = { c with nreg := upd c.nreg 170032 (c'.nreg 170032) } := by
  unfold normD spanL
  refine spec_seq ?_
  exec_block
  by_cases h : c.nreg 170012 < c.nreg 170030
  · refine_spec_ifLtN_true_3
    · config_simp; rw [h31, hS.r11]; omega
    refine ⟨by omega, ?_, ?_⟩
    · config_simp; rwd [h31, hS.r11, ite_eq_right]
    grind
  · refine spec_ifLtN_false (by grind) ?_
    refine spec_skip ‹_› ⟨by omega, ?_, ?_⟩
    · config_simp; rw [h31, ite_eq_left (by rw [hS.r12, h30] at h; omega), Nat.add_zero]
    grind

end

theorem eeOf_le {Q : Polygon} (hn : 0 < Q.n) : eeOf Q e₁ h₁ e₂ h₂ ≤ Q.n := by
  unfold eeOf
  have := WalkEmbed.dOf_lt hn e₁ e₂
  grind

/-- **The normalized query.** -/
theorem normI_exec (c : Config) (hw : WordsBounded W c) (hS : SEnv P W O s c)
    (he1 : s.e₁ < P.n) (he2 : s.e₂ < P.n) (hh1 : s.h₁ ≤ P.n) (hh2 : s.h₂ ≤ P.n)
    (hx0 : 0 ≤ P.sheared.interiorModel.param P.sheared ⟨s.e₁, s.h₁⟩) :
    runs P W normI c 900 c', c'.nreg 170030 = nh P.sheared s.e₂ s.h₂ ∧
      c'.nreg 170031 = eeOf P.sheared s.e₁ s.h₁ s.e₂ (nh P.sheared s.e₂ s.h₂) ∧
      c'.nreg 170032 = spanL (eeOf P.sheared s.e₁ s.h₁ s.e₂ (nh P.sheared s.e₂ s.h₂))
        (nh P.sheared s.e₂ s.h₂) ∧ FrameB Bnorm c c' := by
  have_hQ_3
  have_hW
  obtain ⟨c₁, k₁, e₁, hk₁, a30, ka, ma, -⟩ := normA_exec c hw hS
  have_S₁_2
  obtain ⟨c₂, k₂, e₂, hk₂, b102, hc₂⟩ := auto normB_exec c₁ e₁.wb_right
  have kb : keeps c₂ c₁ [170102] := fun r hr => by
    rw [hc₂]; grind
  have S₂ : SEnv P W O s c₂ := auto S₁.keep _
    fun a _ => by rw [hc₂]
  have h2n : nh P.sheared s.e₂ s.h₂ ≤ P.n := le_trans nh_le hh2
  obtain ⟨c₃, k₃, e₃, hk₃, c31, kc⟩ := auto normC_exec c₂ e₂.wb_right S₂ he1 he2 hh1 hx0 _ h2n b102
  have hee := eeOf_le (e₁ := s.e₁) (h₁ := s.h₁) (e₂ := s.e₂)
    (h₂ := nh P.sheared s.e₂ s.h₂) (by rw [hQ]; omega)
  obtain ⟨c₄, k₄, e₄, hk₄, d32, hc₄⟩ := auto normD_exec c₃ e₃.wb_right (auto S₂.keep _
      fun a _ => by rw [(exec_frameB e₃ (wr_normC)).2.2.1])
    (h₂ := nh P.sheared s.e₂ s.h₂)
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, ?_, ?_, d32, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄) wr_normI⟩
  · rw [hc₄]; grind
  · rw [hc₄]; grind
