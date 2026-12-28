module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutBox

/-!
# WP-G, part 27: the decision `SAME`

`decideS_exec`: `150048` is `1` iff the subarc lies inside the edge of its start (the ends are
on one walk edge and the start comes first); then the core hands the single piece `[s, e]`.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {p MD hh h₁ h₂ mode : ℕ}

/-- The registers the decision writes: `150044 … 150089` of band `bCut` and the kernel bands. -/
def Bd (r : ℕ) : Bool :=
  decide (150044 ≤ r ∧ r < 150090) || decide (10000 ≤ r ∧ r < 20000) ||
    decide (50000 ≤ r ∧ r < 60000)

attribute [grind =] Bd

theorem wr_decideS : wr Bd decideS = true := by decide

theorem FrameB.mono' {B B' : ℕ → Bool} {c c' : Config} (h : FrameB B c c')
    (hB : ∀ r, B' r = false → B r = false) : FrameB B' c c' :=
  by grind

variable {O : OracleIface} {P : Polygon} {C : Chain} {H : Host} {Hh h γ : ℕ} {m₀ : ℕ → ℕ}
  {A₀ W : ℕ}

/-- **The box edges.** -/
theorem decBox_exec {P : Polygon} {W : ℕ} (d : Config) (hw : WordsBounded W d)
    (h01 : d.nreg 150001 = p) (hp : p < 6) (h48 : d.nreg 150048 = 0) (h91 : d.nreg 150091 = 1)
    (h92 : d.nreg 150092 = 2) (h93 : d.nreg 150093 = 3) (hW : 1 ≤ W) :
    runs P W decBox d 12 d', (d'.nreg 150048 = 1 ↔ (p = 1 ∨ p = 3 ∨ p = 5)) ∧
      d'.nreg 150048 ≤ 1 ∧ keeps d' d [150048, 150075] ∧
      d'.nmem = d.nmem := by
  unfold decBox
  interval_cases p
  · refine spec_ifLtN_true (by omega) (spec_skip hw ⟨by omega, ?_, by omega,
      fun _ _ _ => rfl, rfl⟩)
    rw [h48]; simp
  · refine auto spec_ifLtN_false _ (auto spec_ifLtN_true _
      (auto spec_instr (auto Exec.constN)))
  · refine spec_ifLtN_false (by omega) (spec_ifLtN_false (by omega)
      (spec_ifLtN_true (by omega) (spec_skip hw ⟨by omega, ?_, by omega,
        fun _ _ _ => rfl, rfl⟩)))
    rw [h48]; simp
  · refine auto spec_ifLtN_false _ (auto spec_ifLtN_false _
      (auto spec_ifLtN_false _ (spec_seq (spec_instr (auto Exec.subN)
        fun w₁ => auto spec_ifLtN_true _ (auto spec_instr
          (auto Exec.constN))))))
  · refine auto spec_ifLtN_false _ (auto spec_ifLtN_false _
      (auto spec_ifLtN_false _ (spec_seq (spec_instr (auto Exec.subN)
        fun w₁ => auto spec_ifLtN_false _
          (auto spec_ifLtN_true _ (auto spec_skip))))))
    all_goals grind
  · refine auto spec_ifLtN_false _ (auto spec_ifLtN_false _
      (auto spec_ifLtN_false _ (spec_seq (spec_instr (auto Exec.subN)
        fun w₁ => auto spec_ifLtN_false _
          (auto spec_ifLtN_false _ (auto spec_instr
            (auto Exec.constN)))))))

section
variable (S : SEnv O P C H Hh h γ m₀ A₀ W) (hD : ChainDescAt m₀ (MD + 1) P.sheared H C)
  (hMD : MD + 6 ≤ A₀) (hHh : m₀ (MD + 1) = Hh) (d : Config) (hw : WordsBounded W d)
  (hm : sameBelow A₀ d.nmem m₀)
include S hD hMD hHh hw hm

/-- **The start at a vertex**: is the parameter of the end `⟨p, hh⟩` positive? -/
theorem decVtx_exec
    (R : ChainRegs C (H.pts P.n).length Hh d) (h00 : d.nreg 150000 = MD)
    (h27 : d.nreg 150027 = P.n) (h48 : d.nreg 150048 = 0) (h90 : d.nreg 150090 = 0)
    (h92 : d.nreg 150092 = 2) (h01 : d.nreg 150001 = p) (h04 : d.nreg 150004 = hh)
    (hp : p < 2 * C.m + 7) (hh1 : 1 ≤ hh) (hhn : hh ≤ P.n)
    (hx : C.model.ProperPos P.sheared P.n ⟨p, hh⟩)
    (hin : C.model.InnerPt (C.model.pos P.sheared ⟨p, hh⟩)) :
    runs P W decVtx d (100 * H.length + 2050) d',
      (d'.nreg 150048 = 1 ↔ 0 < C.model.param P.sheared ⟨p, hh⟩) ∧ d'.nreg 150048 ≤ 1 := by
  have_hWn
  obtain ⟨j, rfl⟩ : ∃ j, hh = j + 1 := ⟨hh - 1, by omega⟩
  unfold decVtx
  by_cases hp6 : p < 6
  · obtain ⟨d', k, ex, hk, h1, h2, -⟩ := auto decBox_exec (P := P) d hw h01 hp6 h48 R.h91 h92 R.h93
    refine ⟨d', _, .ifLtN_true (by rw [h01, R.h96]; omega) ex, by omega, ?_, h2⟩
    rw [h1]
    constructor
    · intro hb; exact auto box_param_pos C P.sheared
    · intro hpos
      by_contra hb
      have hb' : p = 0 ∨ p = 2 ∨ p = 4 := by omega
      rw [param_succ, ite_eq_left (box_horizontal C hb')] at hpos
      grind
  · obtain ⟨d₁, k₁, e₁, hk₁, o49, o76, r₁, m₁⟩ : runsEq P W (block [.copyN 150049 150001, .subN 150076 150004 150091]) d 2 d₁,
    d₁.nreg 150049 = p ∧ d₁.nreg 150076 = j ∧
        keeps d₁ d [150049, 150076] ∧ d₁.nmem = d.nmem := by
      exec_block
      refine ⟨rfl, by grind, by config_simp; rw [h04, R.h91]; omega,
        fun x h1 h2 => ?_, rfl⟩
      simp_upd
    obtain ⟨d₂, k₂, e₂, hk₂, fr₂, i₂, l₂⟩ := auto posP_exec S hD hMD hHh d₁ e₁.wb_right
      _ (R.of_frame fun r hr => r₁ r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega))
    refine ⟨_, _, .ifLtN_false
      (show ¬ d.nreg 150001 < d.nreg 150096 by rw [h01, R.h96]; omega)
      (e₁ ;; e₂ ;; Exec.copyN (P := P) e₂.wb_right 150048 150089), by omega, ?_, ?_⟩
    · exact i₂.trans (auto param_pos_iff).symm
    grind

/-- **Both ends on one edge**, the end not at its start vertex: are they in key order? -/
theorem decSame_exec
    (R : ChainRegs C (H.pts P.n).length Hh d) (h00 : d.nreg 150000 = MD)
    (h27 : d.nreg 150027 = P.n) (h48 : d.nreg 150048 = 0) (h90 : d.nreg 150090 = 0)
    (h92 : d.nreg 150092 = 2) (h01 : d.nreg 150001 = p)
    (h02 : d.nreg 150002 = h₁) (h04 : d.nreg 150004 = h₂)
    (hp : p < 2 * C.m + 7) (hh₂ : 1 ≤ h₂) (hh₁n : h₁ ≤ P.n) (hh₂n : h₂ ≤ P.n)
    (he : C.model.ProperPos P.sheared P.n ⟨p, h₂⟩)
    (hin : C.model.InnerPt (C.model.pos P.sheared ⟨p, h₂⟩)) :
    runs P W decSame d (100 * H.length + 2100) d', (d'.nreg 150048 = 1 ↔
        C.model.key P.sheared ⟨p, h₁⟩ < C.model.key P.sheared ⟨p, h₂⟩) ∧
      d'.nreg 150048 ≤ 1 := by
  unfold decSame
  by_cases h0 : d.nreg 150002 < d.nreg 150091
  · have hz : h₁ = 0 := by rw [h02, R.h91] at h0; omega
    subst hz
    obtain ⟨d', k, ex, hk, h1, h2⟩ := auto decVtx_exec S hD hMD hHh d
    refine ⟨d', _, .ifLtN_true h0 ex, by omega, ?_, h2⟩
    grind [Model.key, Model.param]
  · have hh₁ : 1 ≤ h₁ := by rw [h02, R.h91] at h0; omega
    have e₁ := Exec.copyN (P := P) hw 150049 150001
    set d₁ := ({ d with nreg := upd d.nreg 150049 (d.nreg 150001) }) with hd₁
    obtain ⟨d₂, k₂, e₂, hk₂, fr₂, i₂, l₂⟩ := auto keyLess_exec S hD hMD hHh d₁ e₁.wb_right
      _ _ (by rwd [show ∀ x, x ≠ 150049 → d₁.nreg x = d.nreg x by grind, R.h91])
    refine ⟨_, _, .ifLtN_false h0 (e₁ ;; e₂ ;; Exec.copyN (P := P) e₂.wb_right 150048 150089), by omega, ?_, ?_⟩
    · exact i₂.trans (key_lt_iff _ _ hh₁ hh₂).symm
    grind

/-- **The decision `SAME`.** -/
theorem decideS_exec {s e : WPos}
    (R : CoreRegs P C H Hh MD h γ mode s e m₀ d)
    (hs : C.model.ProperPos P.sheared P.n s) (he : C.model.ProperPos P.sheared P.n e)
    (hs1 : s.edge < 2 * C.m + 7)
    (hin : e.hgt = 0 ∨ C.model.InnerPt (C.model.pos P.sheared e)) :
    runs P W decideS d (100 * H.length + 2110) d', FrameB Bd d d' ∧
      (d'.nreg 150048 = 1 ↔ (s.edge = e.edge ∧
        C.model.key P.sheared s < C.model.key P.sheared e)) ∧
      d'.nreg 150048 ≤ 1 := by
  suffices main : ∃ d' k, Exec P W decideS d d' k ∧ k ≤ 100 * H.length + 2110 ∧
      (d'.nreg 150048 = 1 ↔ (s.edge = e.edge ∧
        C.model.key P.sheared s < C.model.key P.sheared e)) ∧
      d'.nreg 150048 ≤ 1 by
    obtain ⟨d', k, ex, hk, h1, h2⟩ := main
    exact ⟨d', k, ex, hk, exec_frameB ex wr_decideS, h1, h2⟩
  have e₀ := auto Exec.constN (P := P) hw 150048 0
  set d₀ := ({ d with nreg := upd d.nreg 150048 0 }) with hd₀
  have g₀ : keeps d₀ d [150048] := by grind
  have w₀ := e₀.wb_right
  have z₀ : d₀.nreg 150048 = 0 := by grind
  have r01 : d₀.nreg 150001 = s.edge := by rwd [g₀, R.h01]
  have r03 : d₀.nreg 150003 = e.edge := by rwd [g₀, R.h03]
  have r04 : d₀.nreg 150004 = e.hgt := by rwd [g₀, R.h04]
  have r90 : d₀.nreg 150090 = 0 := by rwd [g₀, R.h90]
  have hks := key_bounds hs
  have zero : ∀ d' k, Exec P W decideS d d' k → k ≤ 100 * H.length + 2110 →
      d'.nreg 150048 = 0 → ¬ (s.edge = e.edge ∧
        C.model.key P.sheared s < C.model.key P.sheared e) →
      runs P W decideS d (100 * H.length + 2110) d', (d'.nreg 150048 = 1 ↔ (s.edge = e.edge ∧
          C.model.key P.sheared s < C.model.key P.sheared e)) ∧
        d'.nreg 150048 ≤ 1 :=
    by grind
  by_cases hlt : d₀.nreg 150001 < d₀.nreg 150003
  · refine zero d₀ _ (by exact e₀ ;; .ifLtN_true hlt (.skip w₀)) (by omega)
      z₀ ?_
    omega
  by_cases hgt : d₀.nreg 150003 < d₀.nreg 150001
  · refine zero d₀ _ (by exact e₀ ;; .ifLtN_false hlt (.ifLtN_true hgt
      (.skip w₀))) (by omega) z₀ ?_
    omega
  by_cases h4 : d₀.nreg 150090 < d₀.nreg 150004
  · have hin' : C.model.InnerPt (C.model.pos P.sheared e) := by
      grind
    have he' : e = ⟨s.edge, e.hgt⟩ := by rw [show s.edge = e.edge by omega]
    obtain ⟨d', k, ex, hk, h1, h2⟩ := auto decSame_exec S hD hMD hHh d₀ w₀ ((by omega))
      (R.chain.of_frame fun r hr => g₀ r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega))
      (by rwd [g₀, R.h00]) (by rwd [g₀, R.h27]) z₀ r90
      (by rwd [g₀, R.h92]) r01 (by rwd [g₀, R.h02]) r04 hs1 _ hs.2.2 he.2.2
    refine ⟨d', _, by exact e₀ ;; .ifLtN_false hlt (.ifLtN_false hgt
      (.ifLtN_true h4 ex)), by omega, ?_, h2⟩
    rw [h1, ← show s = ⟨s.edge, s.hgt⟩ from rfl, ← he']
    grind
  · refine zero d₀ _ (by exact e₀ ;; .ifLtN_false hlt (.ifLtN_false hgt
      (.ifLtN_false h4 (.skip w₀)))) (by omega) z₀ ?_
    rintro ⟨-, h⟩
    have : C.model.key P.sheared e = e.edge := by
      rw [show e = ⟨e.edge, 0⟩ by rw [← show e.hgt = 0 by omega]]; exact key_hgt0 _ _ _
    grind
