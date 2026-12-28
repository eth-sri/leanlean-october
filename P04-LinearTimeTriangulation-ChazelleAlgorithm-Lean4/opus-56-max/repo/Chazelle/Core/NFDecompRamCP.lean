module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFDecompRamP2

/-!
# Tree decomposition (WP-C), part 17: the chord pass on the RAM

* `tv`: the truncated field view (`0` from `R` on), so that memories agreeing on the fields give
  equal states; `rsOf`: the round state held in memory;
* `codeS_exec`: the code of a component;
* `cpS_exec`: the chord pass writes the fields `rem`, `pend`, `dpar`, `dlo`, `dhi` of `next`.
-/

namespace Chazelle.Core.DecR

open Machine Machine.Stmt Programs Chazelle.Core.Dec

@[expose] public section

variable {m m' : ℕ → ℕ} {f d xr x e : ℕ} {c : Config}

/-- The truncated field view. -/
def tv (m : ℕ → ℕ) (A R f : ℕ) : ℕ → ℕ := fun j => if j < R then fv m A R f j else 0

theorem tv_lt {A R j : ℕ} (hj : j < R) : tv m A R f j = fv m A R f j := by
  grind [tv]

/-- The round state held in memory (root and finished count from registers). -/
def rsOf (m : ℕ → ℕ) (A R root fin : ℕ) : RS :=
  ⟨tv m A R 11, tv m A R 12, tv m A R 13, tv m A R 14, tv m A R 15, tv m A R 16, tv m A R 17,
    tv m A R 18, tv m A R 0, root, fin⟩

section cpram

variable {P : Polygon} {W : ℕ}
variable {A R K CB RB LB : ℕ}

/-- **The code of a component** with top `x` (in register `xr`). -/
theorem codeS_exec (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c)
    (hAW : A + 12 + 20 * R ≤ W) (hd : d ≠ 60030 ∧ d ≠ 60051 ∧ d ≠ 60052 ∧ d ≠ 60011)
    (hxr : xr ≠ 60030 ∧ xr ≠ 60051 ∧ xr ≠ 60052 ∧ xr ≠ d)
    (h : c.nreg xr = x) (hx : x < R) (hb : fv c.nmem A R 9 x < R)
    (hp : fv c.nmem A R 9 x ≠ x → fv c.nmem A R 4 (fv c.nmem A R 9 x) < R) :
    runs P W (codeS d xr) c 12 c', c'.nmem = c.nmem ∧
      Same [60030, 60051, 60052, d] c c' ∧ c'.nreg d = code (tv c.nmem A R 9) (tv c.nmem A R 4) x := by
  have b9 := auto hR.b 9; have b4 := auto hR.b 4
  unfold codeS
  obtain ⟨c1, k1, e1, rfl, m1, s1, r51⟩ := auto ldF_rel (P := P) hw 60051 9 xr
  rw [show fb 9 = 60109 from rfl, b9, h] at r51
  have r51' : c1.nreg 60051 = fv c.nmem A R 9 x := r51
  have hxr1 : c1.nreg xr = x := by rw [auto s1.1, h]
  have hR1 := auto hR.of_same
  refine spec_seq ⟨c1, 2, e1, ?_⟩
  unfold code
  rw [tv_lt hx]
  by_cases hbx : fv c.nmem A R 9 x = x
  · refine ifEqN_eq (by omega) ?_
    rw [ite_eq_left hbx]
    have hw1 := e1.wb_right
    clear hw
    exec_block
    · omega
    · config_simp; rw [Machine.upd_other _ _ _ (Ne.symm hd.2.2.2), hxr1, hR1.one]; omega
    · refine ⟨by omega, by omega, ?_, ?_⟩
      · grind [Same]
      · config_simp; rw [Machine.upd_other _ _ _ (Ne.symm hd.2.2.2), hxr1, hR1.one]; ring
  · refine ifEqN_ne (by omega) ?_
    rw [ite_eq_right hbx]
    obtain ⟨c2, k2, e2, rfl, m2, s2, r52⟩ := ldF_rel (P := P) e1.wb_right 60052 4 60051
      (by rw [show fb 4 = 60104 from rfl, auto hR1.b 4, r51']; omega)
    rw [show fb 4 = 60104 from rfl, auto hR1.b 4, r51', m1] at r52
    refine_spec_seq_4
    refine spec_instr (Exec.addN e2.wb_right _ _ _ (by grind [fv])) fun _ => ?_
    grind [fv, Same, tv]

/-- The facts on the fields the chord pass relies on. -/
structure CPFacts (m : ℕ → ℕ) (A R K : ℕ) : Prop where
  hKR : K < R
  chOf : ∀ e, e < K → fv m A R 6 e < R ∧ fv m A R 6 e ≠ 0 ∧ fv m A R 3 (fv m A R 6 e) < R
  topR : ∀ u, u < R → fv m A R 8 u < R
  topTop : ∀ u, u < R → fv m A R 8 (fv m A R 8 u) = fv m A R 8 u
  best : ∀ x, x < R → fv m A R 8 x = x →
    fv m A R 9 x < R ∧ (fv m A R 9 x ≠ x → fv m A R 4 (fv m A R 9 x) < R)
  cpar : ∀ t, t < R → fv m A R 8 t = t → fv m A R 13 t = 1 → fv m A R 15 t ≠ 2 →
    fv m A R 14 t < R

set_option hygiene false

local macro "obtain_c1" : tactic => `(tactic| (
    obtain ⟨c1, k1, e1, rfl, m1, s1, r53⟩ := ldF_rel (P := P) hw 60053 6 60020
      (by rw [show fb 6 = 60106 from rfl, auto hR.b 6, h20]; omega)
    rw [show fb 6 = 60106 from rfl, auto hR.b 6, h20] at r53
    change c1.nreg 60053 = ch at r53
    have hR1 := auto hR.of_same))

local macro "rw_m10" : tactic => `(tactic| (
    rw [m10, m9, m8]
    simp only [show fb 17 = 60117 from rfl, show fb 18 = 60118 from rfl,
      show fb 12 = 60112 from rfl, hR7.b 17 (by norm_num), hR8.b 18 (by norm_num),
      hR9.b 12 (by norm_num), s9.1 60020 (by simp), s8.1 60020 (by simp), r20]))

section
variable (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c) (hAW : A + 12 + 20 * R ≤ W)
  (hF : CPFacts c.nmem A R K) (h20 : c.nreg 60020 = e) (he : e < K)
include hw hR hAW hF h20 he

/-- **Filling the slots** of chord `e` (in `60020`) cut in the previous round. -/
theorem fillS_exec
    (hpt : fv c.nmem A R 8 (fv c.nmem A R 6 e) = fv c.nmem A R 6 e) :
    runs P W fillS c 50 c',
      Same [60030, 60053, 60054, 60055, 60056, 60057, 60058, 60059, 60060, 60051, 60052] c c' ∧
      (∀ a, (a < A + 12 ∨ A + 12 + 19 * R ≤ a) → c'.nmem a = c.nmem a) ∧
      ∀ f u, f < 19 → u < R → fv c'.nmem A R f u =
        if u = e ∧ f = 12 then 0
        else if u = e ∧ f = 18 then code (tv c.nmem A R 9) (tv c.nmem A R 4)
          (hiTop (tv c.nmem A R 3) (tv c.nmem A R 5) (tv c.nmem A R 6) (tv c.nmem A R 8) e)
        else if u = e ∧ f = 17 then code (tv c.nmem A R 9) (tv c.nmem A R 4)
          (loTop (tv c.nmem A R 3) (tv c.nmem A R 5) (tv c.nmem A R 6) (tv c.nmem A R 8) e)
        else fv c.nmem A R f u := by
  have hKR := hF.hKR
  have heR : e < R := by omega
  obtain ⟨hc1, hc2, hc3⟩ := hF.chOf e he
  set ch := fv c.nmem A R 6 e with hchdef
  set pc := fv c.nmem A R 3 ch with hpcdef
  set tp := fv c.nmem A R 8 pc with htpdef
  have htpR : tp < R := hF.topR pc hc3
  have htpTop : fv c.nmem A R 8 tp = tp := hF.topTop pc hc3
  unfold fillS
  obtain_c1
  obtain ⟨c2, k2, e2, rfl, m2, s2, r54⟩ := ldF_rel (P := P) e1.wb_right 60054 3 60053
    (by rw [show fb 3 = 60103 from rfl, auto hR1.b 3, r53]; omega)
  rw [show fb 3 = 60103 from rfl, auto hR1.b 3, r53, m1] at r54
  change c2.nreg 60054 = pc at r54
  have hR2 := auto hR1.of_same
  obtain ⟨c3, k3, e3, rfl, m3, s3, r55⟩ := ldF_rel (P := P) e2.wb_right 60055 8 60054
    (by rw [show fb 8 = 60108 from rfl, auto hR2.b 8, r54]; omega)
  rw [show fb 8 = 60108 from rfl, auto hR2.b 8, r54, m2, m1] at r55
  change c3.nreg 60055 = tp at r55
  have hR3 := auto hR2.of_same
  obtain ⟨c4, k4, e4, rfl, m4, s4, r56⟩ := ldF_rel (P := P) e3.wb_right 60056 5 60053
    (by rw [show fb 5 = 60105 from rfl, auto hR3.b 5, s3.1 _ (by simp), s2.1 _ (by simp), r53]
        omega)
  rw [show fb 5 = 60105 from rfl, auto hR3.b 5, s3.1 _ (by simp), s2.1 _ (by simp), r53,
    m3, m2, m1] at r56
  have hR4 := auto hR3.of_same
  have s14 : Same [60030, 60053, 60054, 60055, 60056] c c4 :=
    (((s1.mono (by simp)).trans (s2.mono (by simp))).trans (s3.mono (by simp))).trans (s4.mono (by simp))
  refine spec_seq ⟨c1, 2, e1, spec_seq ⟨c2, 2, e2, spec_seq ⟨c3, 2, e3, spec_seq ⟨c4, 2, e4, ?_⟩⟩⟩⟩
  -- the low and high tops
  set lo := loTop (tv c.nmem A R 3) (tv c.nmem A R 5) (tv c.nmem A R 6) (tv c.nmem A R 8) e with hlodef
  set hi := hiTop (tv c.nmem A R 3) (tv c.nmem A R 5) (tv c.nmem A R 6) (tv c.nmem A R 8) e with hhidef
  have hlo : lo = if fv c.nmem A R 5 ch = 1 then ch else tp := by
    grind [tv, loTop]
  have hhi : hi = if fv c.nmem A R 5 ch = 1 then tp else ch := by
    grind [hiTop, tv_lt]
  obtain ⟨c5, k5, e5, hk5, hc5⟩ : runs P W (ifEqN 60056 60011
      (block [.copyN 60057 60053, .copyN 60058 60055])
      (block [.copyN 60057 60055, .copyN 60058 60053])) c4 6 c5,
    c5 = { c4 with nreg := upd (upd c4.nreg 60057 lo) 60058 hi } := by
    have r53' : c4.nreg 60053 = ch := by rwd [s4.1, s3.1, s2.1, r53]
    have r55' : c4.nreg 60055 = tp := by rwd [s4.1, r55]
    have hw4 := e4.wb_right
    clear hw
    by_cases hd : fv c.nmem A R 5 ch = 1
    · refine ifEqN_eq (by rwa [r56, hR4.one]) ?_
      exec_block
      grind
    · refine ifEqN_ne (by rwa [r56, hR4.one]) ?_
      exec_block
      grind
  subst hc5
  have hw5 := e5.wb_right
  set c5 := { c4 with nreg := upd (upd c4.nreg 60057 lo) 60058 hi } with hc5def
  have s45 : Same [60057, 60058] c4 c5 := by rw [hc5def]; same_tac
  have hR5 := auto hR4.of_same
  have hloR : lo < R ∧ fv c.nmem A R 8 lo = lo := by
    grind
  have hhiR : hi < R ∧ fv c.nmem A R 8 hi = hi := by
    grind
  obtain ⟨blo1⟩ := hF.best lo hloR.1 hloR.2
  obtain ⟨bhi1⟩ := hF.best hi hhiR.1 hhiR.2
  obtain ⟨c6, k6, e6, hk6, m6, s6, r59⟩ := auto codeS_exec (P := P) hw5 hR5 hAW (d := 60059) (xr := 60057) _ _ _
    hloR.1
  rw [hc5def] at r59; simp only [show c4.nmem = c.nmem by grind] at r59
  have hR6 := auto hR5.of_same
  obtain ⟨c7, k7, e7, hk7, m7, s7, r60⟩ := auto codeS_exec (P := P) e6.wb_right hR6 hAW (d := 60060)
    (xr := 60058) _ _
    (by rwd [s6.1, hc5def]; config_simp)
    hhiR.1
  have hR7 := auto hR6.of_same
  have s17 : Same [60030, 60053, 60054, 60055, 60056, 60057, 60058, 60059, 60060, 60051, 60052] c c7 :=
    (((s14.mono (by simp)).trans (s45.mono (by simp))).trans (s6.mono (by simp))).trans (s7.mono (by simp))
  have r20 : c7.nreg 60020 = e := by rwd [s17.1, h20]
  refine spec_seq ⟨c5, k5, e5, spec_seq ⟨c6, k6, e6, spec_seq ⟨c7, k7, e7, ?_⟩⟩⟩
  obtain ⟨c8, k8, e8, rfl, m8, s8⟩ := auto stF_rel (P := P) e7.wb_right 17 60020 60059 _
    (by rw [show fb 17 = 60117 from rfl, auto hR7.b 17, r20]; omega)
  have hR8 := auto hR7.of_same
  obtain ⟨c9, k9, e9, rfl, m9, s9⟩ := auto stF_rel (P := P) e8.wb_right 18 60020 60060 _
    (by rw [show fb 18 = 60118 from rfl, auto hR8.b 18, s8.1 _ (by simp), r20]; omega)
  have hR9 := auto hR8.of_same
  obtain ⟨c10, k10, e10, rfl, m10, s10⟩ := auto stF_rel (P := P) e9.wb_right 12 60020 60010 _
    (by rw [show fb 12 = 60112 from rfl, auto hR9.b 12, s9.1 _ (by simp), s8.1 _ (by simp), r20]
        omega)
  refine spec_seq ⟨_, 2, e8, spec_seq ⟨_, 2, e9, ⟨_, 2, e10, ?_⟩⟩⟩
  refine ⟨by omega, s17.trans (((s8.trans s9).trans s10).mono (by simp)), fun a ha => ?_,
    fun f u hf hu => ?_⟩
  · rw_m10
    grind
  · rw_m10
    rw [fv_store heR hu, fv_store heR hu, fv_store heR hu, show c7.nmem = c.nmem by grind, s8.1 60060 (by simp),
      s9.1 60010 (by simp), s8.1 60010 (by simp), s17.1 60010 (by simp), hR.zero, show c7.nreg 60059 = code (tv c.nmem A R 9) (tv c.nmem A R 4) lo by
        rwd [s7.1, r59]]
    grind

/-- **Cutting the chord** `e` if it is the chosen chord of its component. -/
theorem chkS_exec :
    runs P W chkS c 40 c', Same [60030, 60053, 60055, 60064, 60065, 60061, 60062, 60063] c c' ∧
      (∀ a, (a < A + 12 ∨ A + 12 + 19 * R ≤ a) → c'.nmem a = c.nmem a) ∧
      ∀ f u, f < 19 → u < R → fv c'.nmem A R f u =
        if fv c.nmem A R 13 (fv c.nmem A R 8 (fv c.nmem A R 6 e)) = 1 ∧
          fv c.nmem A R 9 (fv c.nmem A R 8 (fv c.nmem A R 6 e)) = fv c.nmem A R 6 e ∧ u = e ∧
          (f = 11 ∨ f = 12 ∨ f = 16) then
          (if f = 16 then
            (if fv c.nmem A R 15 (fv c.nmem A R 8 (fv c.nmem A R 6 e)) = 2 then 2 * e
              else 2 * fv c.nmem A R 14 (fv c.nmem A R 8 (fv c.nmem A R 6 e)))
           else 1)
        else fv c.nmem A R f u := by
  have hKR := hF.hKR
  have heR : e < R := by omega
  obtain ⟨hc1, hc2⟩ := hF.chOf e he
  set ch := fv c.nmem A R 6 e with hchdef
  set t := fv c.nmem A R 8 ch with htdef
  have htR : t < R := hF.topR ch hc1
  have htt : fv c.nmem A R 8 t = t := hF.topTop ch hc1
  unfold chkS
  obtain_c1
  obtain ⟨c2, k2, e2, rfl, m2, s2, r55⟩ := ldF_rel (P := P) e1.wb_right 60055 8 60053
    (by rw [show fb 8 = 60108 from rfl, auto hR1.b 8, r53]; omega)
  rw [show fb 8 = 60108 from rfl, auto hR1.b 8, r53, m1] at r55
  change c2.nreg 60055 = t at r55
  have hR2 := auto hR1.of_same
  obtain ⟨c3, k3, e3, rfl, m3, s3, r64⟩ := ldF_rel (P := P) e2.wb_right 60064 13 60055
    (by rw [show fb 13 = 60113 from rfl, auto hR2.b 13, r55]; omega)
  rw [show fb 13 = 60113 from rfl, auto hR2.b 13, r55, m2, m1] at r64
  have hR3 := auto hR2.of_same
  have s13 : Same [60030, 60053, 60055, 60064] c c3 :=
    ((s1.mono (by simp)).trans (s2.mono (by simp))).trans (s3.mono (by simp))
  refine_spec_seq_6
  by_cases hact : fv c.nmem A R 13 t = 1
  · refine ifEqN_eq (by rwa [r64, hR3.one]) ?_
    obtain ⟨c4, k4, e4, rfl, m4, s4, r65⟩ := ldF_rel (P := P) e3.wb_right 60065 9 60055
      (by rw [show fb 9 = 60109 from rfl, auto hR3.b 9, s3.1 _ (by simp), r55]; omega)
    rw [show fb 9 = 60109 from rfl, auto hR3.b 9, s3.1 _ (by simp), r55, show c3.nmem = c.nmem by grind] at r65
    have hR4 := auto hR3.of_same
    have s14 : Same [60030, 60053, 60055, 60064, 60065] c c4 :=
      (s13.mono (by simp)).trans (s4.mono (by simp))
    refine spec_seq ⟨c4, 2, e4, ?_⟩
    have r53' : c4.nreg 60053 = ch := by
      rwd [s4.1, s3.1, s2.1, r53]
    by_cases hbest : fv c.nmem A R 9 t = ch
    · refine ifEqN_eq (by rwa [r65, r53']) ?_
      -- cut the chord
      have r20 : c4.nreg 60020 = e := by rwd [s14.1, h20]
      unfold doS
      obtain ⟨c5, k5, e5, rfl, m5, s5⟩ := auto stF_rel (P := P) e4.wb_right 11 60020 60011 _
        (by rw [show fb 11 = 60111 from rfl, auto hR4.b 11, r20]; omega)
      have hR5 := auto hR4.of_same
      obtain ⟨c6, k6, e6, rfl, m6, s6⟩ := auto stF_rel (P := P) e5.wb_right 12 60020 60011 _
        (by rw [show fb 12 = 60112 from rfl, auto hR5.b 12, s5.1 _ (by simp), r20]; omega)
      have hR6 := auto hR5.of_same
      have r55'' : c6.nreg 60055 = t := by rwd [s6.1, s5.1, show c4.nreg 60055 = t by rwd [s4.1, s3.1, r55]]
      have r20'' : c6.nreg 60020 = e := by rwd [s6.1, s5.1, r20]
      -- the memory after the two stores
      set m2' := upd (upd c.nmem (A + 12 + 11 * R + e) 1) (A + 12 + 12 * R + e) 1 with hm2'
      have m6' : c6.nmem = m2' := by
        rw [m6, m5, show fb 12 = 60112 from rfl, auto hR5.b 12, show fb 11 = 60111 from rfl,
          auto hR4.b 11, s5.1 _ (by simp), r20, s5.1 60011 (by simp), hR4.one, show c4.nmem = c.nmem by grind]
      obtain ⟨c7, k7, e7, rfl, m7, s7, r61⟩ := ldF_rel (P := P) e6.wb_right 60061 15 60055
        (by rw [show fb 15 = 60115 from rfl, auto hR6.b 15, r55'']; omega)
      rw [show fb 15 = 60115 from rfl, auto hR6.b 15, r55'', m6'] at r61
      change c7.nreg 60061 = fv m2' A R 15 t at r61
      rw [show fv m2' A R 15 t = fv c.nmem A R 15 t by
          grind [fv]] at r61
      have hR7 := auto hR6.of_same
      set y := if fv c.nmem A R 15 t = 2 then 2 * e else 2 * fv c.nmem A R 14 t with hydef
      obtain ⟨c8, k8, e8, hk8, m8, s8, r62⟩ : runs P W (ifEqN 60061 60012
          (.instr (.addN 60062 60020 60020))
          (ldF 60063 14 60055 ;; .instr (.addN 60062 60063 60063))) c7 7 c8,
        c8.nmem = c7.nmem ∧ Same [60030, 60062, 60063] c7 c8 ∧ c8.nreg 60062 = y := by
        have r20' : c7.nreg 60020 = e := by rwd [s7.1, r20'']
        by_cases hs2 : fv c.nmem A R 15 t = 2
        · refine ifEqN_eq (by rw [r61, hR7.two]; omega) ?_
          refine spec_instr (auto Exec.addN e7.wb_right) fun _ => ?_
          grind [Same]
        · refine ifEqN_ne (by rw [r61, hR7.two]; omega) ?_
          have hcR := auto hF.cpar t
          obtain ⟨c8, k8, e8, rfl, m8, s8, r63⟩ := ldF_rel e7.wb_right 60063 14 60055
            (by rw [show fb 14 = 60114 from rfl, auto hR7.b 14, s7.1 _ (by simp), r55'']; omega)
          rw [show fb 14 = 60114 from rfl, auto hR7.b 14, s7.1 _ (by simp), r55'', m7, m6'] at r63
          change c8.nreg 60063 = fv m2' A R 14 t at r63
          rw [show fv m2' A R 14 t = fv c.nmem A R 14 t by
              grind [fv]] at r63
          refine spec_seq ⟨c8, 2, e8, ?_⟩
          refine spec_instr (auto Exec.addN e8.wb_right) fun _ => ?_
          grind [Same]
      obtain ⟨c9, k9, e9, rfl, m9, s9⟩ := auto stF_rel (P := P) e8.wb_right 16 60020 60062 _
        (by rw [show fb 16 = 60116 from rfl, s8.1 60116 (by simp), s8.1 60020 (by simp),
          auto hR7.b 16, s7.1 _ (by simp), r20'']; omega)
      refine spec_seq ⟨_, 2, e5, spec_seq ⟨_, 2, e6, spec_seq ⟨c7, 2, e7, spec_seq ⟨c8, k8, e8,
        ⟨_, 2, e9, ?_⟩⟩⟩⟩⟩
      have m9' : c9.nmem = upd m2' (A + 12 + 16 * R + e) y := by
        rw [m9, m8, m7, m6', show fb 16 = 60116 from rfl, s8.1 60116 (by simp), s8.1 60020 (by simp),
          auto hR7.b 16, s7.1 60020 (by simp), r20'', r62]
      refine ⟨by omega, (((((s14.mono (by simp)).trans (s5.mono (by simp))).trans (s6.mono (by simp))).trans
            (s7.mono (by simp))).trans (s8.mono (by simp))).trans (s9.mono (by simp)), fun a ha => ?_, fun f u hf hu => ?_⟩
      · rwd [m9', hm2', fv_store_out, fv_store_out,
          fv_store_out]
      · rw [m9', hm2', fv_store heR hu, fv_store heR hu, fv_store heR hu]
        grind
    · refine ifEqN_ne (by rwa [r65, r53']) (spec_skip e4.wb_right ?_)
      grind [Same]
  · refine ifEqN_ne (by rwa [r64, hR3.one]) (spec_skip e3.wb_right ?_)
    grind [Same]

end

/-- The round `next` computed from the state held in memory. -/
def nxt (m : ℕ → ℕ) (A R K : ℕ) : RS :=
  next R K (tv m A R 3) (tv m A R 4) (tv m A R 5) (tv m A R 6) (tv m A R 8) (tv m A R 9)
    (rsOf m A R 0 0)

/-- The fields written by the chord pass, with their new values at `e`. -/
def cpv (m : ℕ → ℕ) (A R K f e : ℕ) : ℕ :=
  if f = 11 then (nxt m A R K).rem e else if f = 12 then (nxt m A R K).pend e
  else if f = 16 then (nxt m A R K).dpar e else if f = 17 then (nxt m A R K).dlo e
  else (nxt m A R K).dhi e

/-- The fields of the chord pass. -/
def CPF (f : ℕ) : Prop := f = 11 ∨ f = 12 ∨ f = 16 ∨ f = 17 ∨ f = 18

attribute [grind =] CPF

instance (f : ℕ) : Decidable (CPF f) := inferInstanceAs (Decidable (_ ∨ _))

/-- **One step of the chord pass.** -/
theorem cpBody_exec (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c)
    (hAW : A + 12 + 20 * R ≤ W) (hF : CPFacts c.nmem A R K) (h20 : c.nreg 60020 = e)
    (he : e < K)
    (hpt : fv c.nmem A R 12 e = 1 → fv c.nmem A R 8 (fv c.nmem A R 6 e) = fv c.nmem A R 6 e) :
    runs P W cpBody c 62 c', DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      c'.nreg 60020 = e + 1 ∧
      ∀ f u, f < 19 → u < R → fv c'.nmem A R f u =
        if u = e ∧ CPF f then cpv c.nmem A R K f e else fv c.nmem A R f u := by
  have hKR := hF.hKR
  have heR : e < R := by omega
  obtain ⟨hc1, hc2⟩ := hF.chOf e he
  have hN : ∀ f, CPF f → cpv c.nmem A R K f e =
      (if fv c.nmem A R 12 e = 1 then
        (if f = 12 then 0
         else if f = 17 then code (tv c.nmem A R 9) (tv c.nmem A R 4)
           (loTop (tv c.nmem A R 3) (tv c.nmem A R 5) (tv c.nmem A R 6) (tv c.nmem A R 8) e)
         else if f = 18 then code (tv c.nmem A R 9) (tv c.nmem A R 4)
           (hiTop (tv c.nmem A R 3) (tv c.nmem A R 5) (tv c.nmem A R 6) (tv c.nmem A R 8) e)
         else fv c.nmem A R f e)
      else if fv c.nmem A R 11 e ≠ 1 ∧
          fv c.nmem A R 13 (fv c.nmem A R 8 (fv c.nmem A R 6 e)) = 1 ∧
          fv c.nmem A R 9 (fv c.nmem A R 8 (fv c.nmem A R 6 e)) = fv c.nmem A R 6 e ∧
          (f = 11 ∨ f = 12 ∨ f = 16) then
        (if f = 16 then
          (if fv c.nmem A R 15 (fv c.nmem A R 8 (fv c.nmem A R 6 e)) = 2 then 2 * e
            else 2 * fv c.nmem A R 14 (fv c.nmem A R 8 (fv c.nmem A R 6 e)))
         else 1)
      else fv c.nmem A R f e) := by
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      simp only [cpv, nxt, next, nPend, rsOf, Chosen, ite_eq_left he, tv_lt (m := c.nmem) (A := A) (f := 6) heR, tv_lt (m := c.nmem) (A := A) (f := 8) hc1, tv_lt heR, tv_lt (hF.topR _ hc1)] <;> norm_num
  unfold cpBody
  obtain ⟨c1, k1, e1, rfl, m1, s1, r66⟩ := ldF_rel (P := P) hw 60066 12 60020
    (by rw [show fb 12 = 60112 from rfl, auto hR.b 12, h20]; omega)
  rw [show fb 12 = 60112 from rfl, auto hR.b 12, h20] at r66
  change c1.nreg 60066 = fv c.nmem A R 12 e at r66
  have hR1 := auto hR.of_same
  have hF1 : CPFacts c1.nmem A R K := by grind
  have r20 : c1.nreg 60020 = e := by rwd [s1.1, h20]
  -- the middle, with its effect
  have hmid : runs P W (ifEqN 60066 60011 fillS
        (ldF 60067 11 60020 ;; ifEqN 60067 60011 .skip chkS)) c1 56 c2,
    Same [60030, 60053, 60054, 60055, 60056, 60057, 60058, 60059, 60060, 60051, 60052, 60067,
        60064, 60065, 60061, 60062, 60063] c1 c2 ∧
      (∀ a, (a < A + 12 ∨ A + 12 + 19 * R ≤ a) → c2.nmem a = c.nmem a) ∧
      ∀ f u, f < 19 → u < R → fv c2.nmem A R f u =
        if u = e ∧ CPF f then cpv c.nmem A R K f e else fv c.nmem A R f u := by
    by_cases hp : fv c.nmem A R 12 e = 1
    · refine ifEqN_eq (by rw [r66, hR1.one]; omega) ?_
      obtain ⟨c2, k2, e2, hk2, s2, hm2, hv2⟩ := fillS_exec e1.wb_right hR1 hAW hF1 r20 he
        (by grind)
      refine ⟨c2, k2, e2, by omega, s2.mono (by simp), by grind,
        fun f u hf hu => ?_⟩
      rw [hv2 f u hf hu, m1]
      grind
    · refine ifEqN_ne (by rw [r66, hR1.one]; omega) ?_
      obtain ⟨c2, k2, e2, rfl, m2, s2, r67⟩ := ldF_rel e1.wb_right 60067 11 60020
        (by rw [show fb 11 = 60111 from rfl, auto hR1.b 11, r20]; omega)
      rw [show fb 11 = 60111 from rfl, auto hR1.b 11, r20, m1] at r67
      change c2.nreg 60067 = fv c.nmem A R 11 e at r67
      have hR2 := auto hR1.of_same
      have m12 : c2.nmem = c.nmem := by grind
      refine_spec_seq_4
      by_cases hr : fv c.nmem A R 11 e = 1
      · refine ifEqN_eq (by rw [r67, hR2.one]; omega) (spec_skip e2.wb_right ?_)
        intro k' hk'
        refine ⟨by omega, s2.mono (by simp), by grind, fun f u hf hu => ?_⟩
        rw [m12]
        by_cases hue : u = e
        · subst hue
          by_cases hcf : CPF f
          · rw [ite_eq_left ⟨rfl, hcf⟩, hN f hcf, ite_eq_right hp,
              ite_eq_right fun hh => hh.1 hr]
          · rw [ite_eq_right fun hh => hcf hh.2]
        · rw [ite_eq_right fun hh => hue hh.1]
      · refine ifEqN_ne (by rw [r67, hR2.one]; omega) ?_
        have hF2 : CPFacts c2.nmem A R K := by grind
        obtain ⟨c3, k3, e3, hk3, s3, hm3, hv3⟩ := chkS_exec e2.wb_right hR2 hAW hF2
          (by rwd [s2.1, r20]) he
        refine ⟨c3, k3, e3, fun k' hk' => fun k'' hk'' => ⟨by omega,
          (s2.mono (by simp)).trans (s3.mono (by simp)), by grind,
          fun f u hf hu => ?_⟩⟩
        rw [hv3 f u hf hu, m12]
        grind
  obtain_c2
  obtain ⟨c3, k3, e3, rfl, m3, s3, r20'⟩ := incr_exec (P := P) e2.wb_right (hR1.of_same s2 (by simp [Prot])).one
    (by rw [s2.1 _ (by simp), r20]; omega)
  refine ⟨c3, 2 + (k2 + 1), e1 ;; e2 ;; e3, by omega, ?_, by
    rwd [r20', s2.1, r20], by grind⟩
  exact auto DFr.of_same (((s1.mono (l' := [60066, 60030, 60053, 60054, 60055, 60056, 60057, 60058,
    60059, 60060, 60051, 60052, 60067, 60064, 60065, 60061, 60062, 60063, 60020]) (by simp)).trans
    (s2.mono (by simp))).trans (s3.mono (by simp))) (by simp [Prot])

theorem tv_congr {A R : ℕ} (h : ∀ u, u < R → fv m A R f u = fv m' A R f u) :
    tv m A R f = tv m' A R f := by
  grind [tv]

/-- The new values at `e` depend only on the static fields and the entries at `e`. -/
theorem cpv_congr (heR : e < R)
    (hs : ∀ f, f < 19 → ¬ CPF f → ∀ u, u < R → fv m A R f u = fv m' A R f u)
    (he : ∀ f, CPF f → fv m A R f e = fv m' A R f e) (f : ℕ) :
    cpv m A R K f e = cpv m' A R K f e := by
  have t : ∀ f, f < 19 → ¬ CPF f → tv m A R f = tv m' A R f := fun f hf hc => tv_congr (hs f hf hc)
  simp only [cpv, nxt, next, nPend, rsOf, Chosen, t 3 (by norm_num) (by unfold CPF; omega), t 4 (by norm_num) (by unfold CPF; omega), t 5 (by norm_num) (by unfold CPF; omega), t 6 (by norm_num) (by unfold CPF; omega), t 8 (by norm_num) (by unfold CPF; omega), t 9 (by norm_num) (by unfold CPF; omega), t 13 (by norm_num) (by unfold CPF; omega), t 14 (by norm_num) (by unfold CPF; omega), t 15 (by norm_num) (by unfold CPF; omega), t 0 (by norm_num) (by unfold CPF; omega),
    tv_lt heR, he 11 (by unfold CPF; omega), he 12 (by unfold CPF; omega), he 16 (by unfold CPF; omega), he 17 (by unfold CPF; omega), (he 18 (by unfold CPF; omega))]

/-- **The chord pass.** -/
theorem cpS_exec (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c)
    (hAW : A + 12 + 20 * R ≤ W) (hF : CPFacts c.nmem A R K)
    (hpt : ∀ e, e < K → fv c.nmem A R 12 e = 1 →
      fv c.nmem A R 8 (fv c.nmem A R 6 e) = fv c.nmem A R 6 e) :
    runs P W cpS c (64 * K + 3) c', WordsBounded W c' ∧
      DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      ∀ f u, f < 19 → u < R → fv c'.nmem A R f u =
        if u < K ∧ CPF f then cpv c.nmem A R K f u else fv c.nmem A R f u := by
  have hKR := hF.hKR
  refine_spec_seq
  obtain ⟨c', k, e, ⟨hw', hf', hj'⟩, htest, hk⟩ := auto Exec.whileLtN_potential (W := W)
    (a := 60020)
    (fun d => WordsBounded W d ∧ DFr (A + 12) (A + 12 + 19 * R) c d ∧ d.nreg 60020 ≤ K ∧
      ∀ f u, f < 19 → u < R → fv d.nmem A R f u =
        if u < d.nreg 60020 ∧ CPF f then cpv c.nmem A R K f u else fv c.nmem A R f u)
    (fun d => 64 * (K - d.nreg 60020)) _
    (fun d ⟨hwd, hfd, hjd, hvd⟩ htest => by
      have hRd := hR.frame hfd
      rw [hRd.rK] at htest
      obtain ⟨e, hedef⟩ : ∃ e, d.nreg 60020 = e := by grind
      rw [hedef] at htest hjd hvd
      have hs := (show ∀ d : Config, (∀ f u, f < 19 → u < R → fv d.nmem A R f u =
      if u < d.nreg 60020 ∧ CPF f then cpv c.nmem A R K f u else fv c.nmem A R f u) →
      ∀ f, f < 19 → ¬ CPF f → ∀ u, u < R → fv d.nmem A R f u = fv c.nmem A R f u by grind) d (by rwa [hedef])
      have h8 := hs 8 (by norm_num) (by unfold CPF; omega)
      obtain ⟨d', k', e', hk', hf'', h20', hv''⟩ := cpBody_exec (P := P) hwd hRd hAW (by
          refine_hKR
          · grind [CPFacts.chOf]
          · rw [h8 _ hu]; exact hF.topR u hu
          · grind [CPFacts.topTop, CPFacts.topR]
          · grind [CPFacts.best]
          · rw [h8 _ ht] at htt; rw [(hs 13 (by norm_num) (by unfold CPF; omega)) _ ht] at ha; rw [(hs 15 (by norm_num) (by unfold CPF; omega)) _ ht] at hs2
            rw [(hs 14 (by norm_num) (by unfold CPF; omega)) _ ht]; exact auto hF.cpar t) hedef htest
        (by grind [CPFacts.chOf])
      refine ⟨d', k', e', ⟨e'.wb_right, hfd.trans hf'', by omega, fun f u hf hu => ?_⟩,
        by omega⟩
      rw [hv'' f u hf hu, h20', cpv_congr (by omega) hs (by grind)]
      grind)
    ⟨hw1, auto DFr.nreg, by simp only [hc1]; config_simp; omega, fun f u hf hu => by
      simp only [hc1]; config_simp; rw [ite_eq_right fun hh => by omega]⟩
  rw [(hR.frame hf').rK] at htest
  grind
