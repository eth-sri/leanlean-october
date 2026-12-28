module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFDecompRamCP

/-!
# Tree decomposition (WP-C), part 18: the root step and the region pass on the RAM

* `rootS_exec`: in the first round (root active with the root slot) the root code is set;
* `rpS_exec`: the region pass writes, at every region, the fields `size` (`1`), `act`, `cpar`,
  `side`, `lpar` given by `rpv`, and counts the finished singletons.
-/

namespace Chazelle.Core.DecR

open Machine Machine.Stmt Programs Chazelle.Core.Dec

@[expose] public section

variable {c : Config} {f r v vr d x xr b : ℕ} {m m' : ℕ → ℕ}

/-- The new value of field `f` of region `r` in the region pass, read from the memory after the
chord pass. -/
def rpv (m : ℕ → ℕ) (A R f r : ℕ) : ℕ :=
  if f = 7 then 1
  else if fv m A R 8 r = r then
    (if fv m A R 13 r = 1 then
      (if fv m A R 9 r = r then
        (if f = 13 then 0
         else if f = 0 then (if fv m A R 15 r = 2 then 2 * r + 1 else 2 * fv m A R 14 r)
         else fv m A R f r)
       else
        (if f = 14 then fv m A R 4 (fv m A R 9 r)
         else if f = 15 then (if fv m A R 5 (fv m A R 9 r) = 1 then 1 else 0)
         else fv m A R f r))
     else fv m A R f r)
  else if fv m A R 12 (fv m A R 4 r) = 1 then
    (if f = 13 then 1 else if f = 14 then fv m A R 4 r
     else if f = 15 then (if fv m A R 5 r = 1 then 0 else 1) else fv m A R f r)
  else fv m A R f r

/-- The fields of the region pass. -/
def RPF (f : ℕ) : Prop := f = 0 ∨ f = 7 ∨ f = 13 ∨ f = 14 ∨ f = 15

attribute [grind =] RPF

instance (f : ℕ) : Decidable (RPF f) := inferInstanceAs (Decidable (_ ∨ _))

/-- Region `r` finishes as a singleton in this round. -/
def SingAt (m : ℕ → ℕ) (A R r : ℕ) : Prop :=
  fv m A R 8 r = r ∧ fv m A R 13 r = 1 ∧ fv m A R 9 r = r

instance (m : ℕ → ℕ) (A R r : ℕ) : Decidable (SingAt m A R r) :=
  inferInstanceAs (Decidable (_ ∧ _))

section rpram

variable {P : Polygon} {W : ℕ}
variable {A R K CB RB LB : ℕ}

section
variable (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c) (hAW : A + 12 + 20 * R ≤ W)
include hw hR hAW

/-- A store helper: `field f [e] := v` through `stF` with the index in `60020`. -/
theorem stF_at
    (hf : f < 19) (h20 : c.nreg 60020 = r) (hr : r < R)
    (hvr : c.nreg vr = v) (hv : vr ≠ 60030) :
    runsEq P W (stF f 60020 vr) c 2 c',
      c'.nmem = upd c.nmem (A + 12 + f * R + r) v ∧ Same [60030] c c' := by
  obtain ⟨c', k, e, hk, m, s⟩ := stF_rel (P := P) hw f 60020 vr hv
    (by rwd [show fb f = 60100 + f from rfl, hR.b, h20]
        have : f * R ≤ 18 * R := auto Nat.mul_le_mul_right
        omega)
  refine ⟨c', k, e, hk, ?_, s⟩
  rwd [m, show fb f = 60100 + f from rfl, hR.b, h20, hvr]

/-- A load helper: `d := field f [x]`. -/
theorem ldF_at
    (hf : f < 19) (hxr : c.nreg xr = x) (hx : x < R) :
    runsEq P W (ldF d f xr) c 2 c', c'.nmem = c.nmem ∧ Same [60030, d] c c' ∧
      c'.nreg d = fv c.nmem A R f x := by
  obtain ⟨c', k, e, hk, m, s, r⟩ := ldF_rel (P := P) hw d f xr
    (by rwd [show fb f = 60100 + f from rfl, hR.b, hxr]
        have : f * R ≤ 18 * R := auto Nat.mul_le_mul_right
        omega)
  refine ⟨c', k, e, hk, m, s, ?_⟩
  rwd [r, show fb f = 60100 + f from rfl, hR.b, hxr]; rfl

/-- **The root step.** -/
theorem rootS_exec
    (hF : CPFacts c.nmem A R K) (h0 : fv c.nmem A R 8 0 = 0) :
    runs P W rootS c 30 c', c'.nmem = c.nmem ∧
      Same [60030, 60068, 60069, 60070, 60051, 60052, 60024] c c' ∧
      c'.nreg 60024 = (if fv c.nmem A R 13 0 = 1 then (if fv c.nmem A R 15 0 = 2 then
        code (tv c.nmem A R 9) (tv c.nmem A R 4) 0 else c.nreg 60024) else c.nreg 60024) := by
  have hR0 : 0 < R := by have := hF.hKR; omega
  unfold rootS
  obtain ⟨c1, k1, e1, rfl, m1, s1, r68⟩ := ldF_rel (P := P) hw 60068 13 60010
    (by rw [show fb 13 = 60113 from rfl, auto hR.b 13, hR.zero]; omega)
  rw [show fb 13 = 60113 from rfl, auto hR.b 13, hR.zero] at r68
  change c1.nreg 60068 = fv c.nmem A R 13 0 at r68
  have hR1 := auto hR.of_same
  refine spec_seq ⟨c1, 2, e1, ?_⟩
  by_cases ha : fv c.nmem A R 13 0 = 1
  · refine ifEqN_eq (by rw [r68, hR1.one]; omega) ?_
    obtain ⟨c2, k2, e2, rfl, m2, s2, r69⟩ := ldF_rel (P := P) e1.wb_right 60069 15 60010
      (by rw [show fb 15 = 60115 from rfl, auto hR1.b 15, hR1.zero]; omega)
    rw [show fb 15 = 60115 from rfl, auto hR1.b 15, hR1.zero, m1] at r69
    change c2.nreg 60069 = fv c.nmem A R 15 0 at r69
    have hR2 := auto hR1.of_same
    refine_spec_seq_4
    by_cases hs : fv c.nmem A R 15 0 = 2
    · refine ifEqN_eq (by rw [r69, hR2.two]; omega) ?_
      obtain ⟨b1⟩ := hF.best 0 hR0 h0
      obtain ⟨c3, k3, e3, hk3⟩ := auto codeS_exec (P := P) e2.wb_right hR2 hAW
        (d := 60070) _ _ hR2.zero
      refine spec_seq ⟨c3, k3, e3, ?_⟩
      refine spec_instr (Exec.copyN e3.wb_right _ _) fun _ => ?_
      grind [Same]
    · refine ifEqN_ne (by rw [r69, hR2.two]; omega) (spec_skip e2.wb_right ?_)
      grind [Same]
  · refine ifEqN_ne (by rw [r68, hR1.one]; omega) (spec_skip e1.wb_right ?_)
    intro k' hk'
    refine ⟨by omega, m1, s1.mono (by simp), ?_⟩
    rwd [ite_eq_right ha, s1.1]

end

set_option hygiene false

local macro "have_hR1" : tactic => `(tactic| (
    have hR1 := auto hR.of_same
    have r20 : c1.nreg 60020 = r := by rwd [s1.1, h20]))

local macro "have_hR2" : tactic => `(tactic| (
    have hR2 := auto hR1.of_same
    have r20' : c2.nreg 60020 = r := by rwd [s2.1, r20]))

section
variable (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c) (hAW : A + 12 + 20 * R ≤ W)
  (h20 : c.nreg 60020 = r) (hr : r < R)
include hw hR hAW h20 hr

/-- A finishing singleton. -/
theorem singS_exec
    (hcp : fv c.nmem A R 15 r ≠ 2 → fv c.nmem A R 14 r < R) (hfin : c.nreg 60023 + 1 ≤ W) :
    runs P W singS c 16 c',
      c'.nmem = upd (upd c.nmem (A + 12 + 13 * R + r) 0) (A + 12 + 0 * R + r)
        (if fv c.nmem A R 15 r = 2 then 2 * r + 1 else 2 * fv c.nmem A R 14 r) ∧
      Same [60030, 60071, 60072, 60073, 60023] c c' ∧ c'.nreg 60023 = c.nreg 60023 + 1 := by
  unfold singS
  obtain ⟨c1, k1, e1, rfl, m1, s1⟩ := auto stF_at (P := P) hw hR hAW (f := 13) _ h20 hr
    hR.zero
  have_hR1
  obtain ⟨c2, k2, e2, rfl, m2, s2, r71⟩ := auto ldF_at (P := P) e1.wb_right hR1 hAW (d := 60071)
    (f := 15)
  rwd [m1, fv_store hr hr, ite_eq_right] at r71
  have_hR2
  set y := if fv c.nmem A R 15 r = 2 then 2 * r + 1 else 2 * fv c.nmem A R 14 r with hy
  obtain ⟨c3, k3, e3, hk3, m3, s3, r72⟩ : runs P W (ifEqN 60071 60012
      (block [.addN 60072 60020 60020, .addN 60072 60072 60011])
      (ldF 60073 14 60020 ;; .instr (.addN 60072 60073 60073))) c2 7 c3,
    c3.nmem = c2.nmem ∧ Same [60030, 60072, 60073] c2 c3 ∧ c3.nreg 60072 = y := by
    have hw2 := e2.wb_right
    by_cases hs : fv c.nmem A R 15 r = 2
    · refine ifEqN_eq (by rw [r71, hR2.two]; omega) ?_
      clear hw
      exec_block
      · omega
      · config_simp; rw [r20', hR2.one]; omega
      · refine ⟨by omega, rfl, by same_tac, ?_⟩
        config_simp; rw [r20', hR2.one, hy, ite_eq_left hs]; ring
    · refine ifEqN_ne (by rw [r71, hR2.two]; omega) ?_
      obtain ⟨c3, k3, e3, rfl, m3, s3, r73⟩ := ldF_at hw2 hR2 hAW
        (f := 14) (by norm_num) r20' hr
      rwd [m2, m1, fv_store hr hr, ite_eq_right] at r73
      have hc := hcp hs
      refine spec_seq ⟨c3, 2, e3, spec_instr (auto Exec.addN e3.wb_right) fun _ => ?_⟩
      grind [Same]
  obtain ⟨c4, k4, e4, rfl, m4, s4⟩ := auto stF_at (P := P) e3.wb_right (auto hR2.of_same) hAW (f := 0) _
    (by rwd [s3.1, r20'])
  have s14 : Same [60030, 60071, 60072, 60073, 60023] c c4 :=
    (((s1.mono (by simp)).trans (s2.mono (by simp))).trans (s3.mono (by simp))).trans (s4.mono (by simp))
  refine spec_seq ⟨c1, 2, e1, spec_seq ⟨c2, 2, e2, spec_seq ⟨c3, k3, e3, spec_seq ⟨c4, 2, e4,
    spec_instr (Exec.addN e4.wb_right _ _ _ (by
      rw [s14.1 60011 (by simp), hR.one]
      have : c4.nreg 60023 = c.nreg 60023 := by
        rwd [s4.1, s3.1, s2.1, s1.1]
      omega)) fun _ => ?_⟩⟩⟩⟩
  refine ⟨by omega, by grind, s14.trans (Same.upd1 (by simp)), ?_⟩
  config_simp
  rw [s14.1 60011 (by simp), hR.one, s4.1 _ (by simp), s3.1 _ (by simp), s2.1 _ (by simp),
    s1.1 _ (by simp)]

/-- A cut component records its new slot. -/
theorem cutS_exec
    (h75 : c.nreg 60075 = b) (hb : b < R) :
    runs P W cutS c 13 c',
      c'.nmem = upd (upd c.nmem (A + 12 + 14 * R + r) (fv c.nmem A R 4 b)) (A + 12 + 15 * R + r)
        (if fv c.nmem A R 5 b = 1 then 1 else 0) ∧
      Same [60030, 60074, 60076] c c' := by
  unfold cutS
  obtain ⟨c1, k1, e1, rfl, m1, s1, r74⟩ := auto ldF_at (P := P) hw hR hAW (d := 60074) (f := 4)
  have hR1 := auto hR.of_same
  obtain ⟨c2, k2, e2, rfl, m2, s2⟩ := auto stF_at (P := P) e1.wb_right hR1 hAW (f := 14) _
    (by rwd [s1.1, h20])
  have hR2 := auto hR1.of_same
  obtain ⟨c3, k3, e3, rfl, m3, s3, r76⟩ := auto ldF_at (P := P) e2.wb_right hR2 hAW (d := 60076) (f := 5)
    _ (by rwd [s2.1, s1.1, h75])
  rwd [m2, m1, fv_store hr hb, ite_eq_right] at r76
  have hR3 := auto hR2.of_same
  have r20 : c3.nreg 60020 = r := by rwd [s3.1, s2.1, s1.1, h20]
  refine_spec_seq_6
  by_cases hd : fv c.nmem A R 5 b = 1
  · refine ifEqN_eq (by rw [r76, hR3.one]; omega) ?_
    obtain ⟨c4, k4, e4, rfl, m4⟩ := auto stF_at (P := P) e3.wb_right hR3 hAW (f := 15) _
      r20 hr hR3.one
    grind [Same]
  · refine ifEqN_ne (by rw [r76, hR3.one]; omega) ?_
    obtain ⟨c4, k4, e4, rfl, m4⟩ := auto stF_at (P := P) e3.wb_right hR3 hAW (f := 15) _
      r20 hr hR3.zero
    grind [Same]

/-- A region that becomes a top when its parent chord was just cut. -/
theorem ntR_exec
    (hp : fv c.nmem A R 4 r < R) :
    runs P W ntR c 22 c', c'.nmem = (if fv c.nmem A R 12 (fv c.nmem A R 4 r) = 1 then
        upd (upd (upd c.nmem (A + 12 + 13 * R + r) 1) (A + 12 + 14 * R + r) (fv c.nmem A R 4 r))
          (A + 12 + 15 * R + r) (if fv c.nmem A R 5 r = 1 then 0 else 1)
        else c.nmem) ∧
      Same [60030, 60078, 60079, 60080] c c' := by
  unfold ntR
  obtain ⟨c1, k1, e1, rfl, m1, s1, r78⟩ := auto ldF_at (P := P) hw hR hAW (d := 60078) (f := 4)
  have hR1 := auto hR.of_same
  obtain ⟨c2, k2, e2, rfl, m2, s2, r79⟩ := auto ldF_at (P := P) e1.wb_right hR1 hAW (d := 60079) (f := 12)
  rw [m1] at r79
  have hR2 := auto hR1.of_same
  have r20 : c2.nreg 60020 = r := by rwd [s2.1, s1.1, h20]
  have s12 : Same [60030, 60078, 60079, 60080] c c2 := (s1.mono (by simp)).trans (s2.mono (by simp))
  refine spec_seq ⟨c1, 2, e1, spec_seq ⟨c2, 2, e2, ?_⟩⟩
  by_cases hpd : fv c.nmem A R 12 (fv c.nmem A R 4 r) = 1
  · refine ifEqN_eq (by rw [r79, hR2.one]; omega) ?_
    obtain ⟨c3, k3, e3, rfl, m3, s3⟩ := auto stF_at (P := P) e2.wb_right hR2 hAW (f := 13) _
      r20 hr hR2.one
    have hR3 := auto hR2.of_same
    obtain ⟨c4, k4, e4, rfl, m4, s4⟩ := auto stF_at (P := P) e3.wb_right hR3 hAW (f := 14) _
      (by rwd [s3.1, r20]) hr (by rwd [s3.1, s2.1, r78])
    have hR4 := auto hR3.of_same
    obtain ⟨c5, k5, e5, rfl, m5, s5, r80⟩ := auto ldF_at (P := P) e4.wb_right hR4 hAW (d := 60080) (f := 5)
      _ (by rwd [s4.1, s3.1, r20])
    rwd [m4, m3, m2, m1, fv_store hr hr, fv_store hr hr, ite_eq_right,
      ite_eq_right] at r80
    have hR5 := auto hR4.of_same
    have r20' : c5.nreg 60020 = r := by
      rwd [s5.1, s4.1, s3.1, r20]
    refine spec_seq ⟨_, 2, e3, spec_seq ⟨_, 2, e4, spec_seq ⟨c5, 2, e5, ?_⟩⟩⟩
    by_cases hd : fv c.nmem A R 5 r = 1
    · refine ifEqN_eq (by rw [r80, hR5.one]; omega) ?_
      obtain ⟨c6, k6, e6, rfl, m6⟩ := auto stF_at (P := P) e5.wb_right hR5 hAW (f := 15) _
        r20' hr hR5.zero
      grind [Same]
    · refine ifEqN_ne (by rw [r80, hR5.one]; omega) ?_
      obtain ⟨c6, k6, e6, rfl, m6⟩ := auto stF_at (P := P) e5.wb_right hR5 hAW (f := 15) _
        r20' hr hR5.one
      grind [Same]
  · refine ifEqN_ne (by rw [r79, hR2.one]; omega) (spec_skip e2.wb_right ?_)
    grind

/-- The top branch of the region pass. -/
theorem topR_exec
    (ht : fv c.nmem A R 8 r = r)
    (hb : fv c.nmem A R 13 r = 1 → fv c.nmem A R 9 r < R)
    (hcp : fv c.nmem A R 13 r = 1 → fv c.nmem A R 9 r = r → fv c.nmem A R 15 r ≠ 2 →
      fv c.nmem A R 14 r < R)
    (hfin : c.nreg 60023 + 1 ≤ W) :
    runs P W topR c 28 c',
      Same [60030, 60077, 60075, 60071, 60072, 60073, 60023, 60074, 60076] c c' ∧
      (∀ a, (a < A + 12 ∨ A + 12 + 19 * R ≤ a) → c'.nmem a = c.nmem a) ∧
      (∀ f u, f < 19 → u < R → fv c'.nmem A R f u =
        if u = r ∧ RPF f ∧ f ≠ 7 then rpv c.nmem A R f r else fv c.nmem A R f u) ∧
      c'.nreg 60023 = c.nreg 60023 + (if SingAt c.nmem A R r then 1 else 0) := by
  unfold topR
  obtain ⟨c1, k1, e1, rfl, m1, s1, r77⟩ := auto ldF_at (P := P) hw hR hAW (d := 60077) (f := 13)
  have_hR1
  refine spec_seq ⟨c1, 2, e1, ?_⟩
  by_cases ha : fv c.nmem A R 13 r = 1
  · refine ifEqN_eq (by rw [r77, hR1.one]; omega) ?_
    obtain ⟨c2, k2, e2, rfl, m2, s2, r75⟩ := auto ldF_at (P := P) e1.wb_right hR1 hAW (d := 60075)
      (f := 9)
    rw [m1] at r75
    have_hR2
    have m12 : c2.nmem = c.nmem := by grind
    refine_spec_seq_4
    by_cases hs : fv c.nmem A R 9 r = r
    · refine ifEqN_eq (by omega) ?_
      obtain ⟨c3, k3, e3, hk3, m3, s3, r23⟩ := auto singS_exec (P := P) e2.wb_right hR2 hAW r20' hr
        _
        (by rw [s2.1 60023 (by simp), s1.1 60023 (by simp)]; omega)
      refine ⟨c3, k3, e3, by omega, ((s1.mono (by simp)).trans (s2.mono (by simp))).trans (s3.mono (by simp)), fun a hA => ?_,
        fun f u hf hu => ?_, ?_⟩
      · rwd [m3, m12, fv_store_out, fv_store_out]
      · rw [m3, m12, fv_store hr hu, fv_store hr hu]
        grind [rpv]
      · rwd [r23, ite_eq_left ⟨ht, ha, hs⟩, s2.1, s1.1]
    · refine ifEqN_ne (by omega) ?_
      obtain ⟨c3, k3, e3, hk3, m3, s3⟩ := auto cutS_exec (P := P) e2.wb_right hR2 hAW r20' hr
        _ (hb ha)
      refine ⟨c3, k3, e3, fun k' hk' => ⟨by omega, ((s1.mono (by simp)).trans (s2.mono (by simp))).trans (s3.mono (by simp)), fun a hA => ?_,
        fun f u hf hu => ?_, ?_⟩⟩
      · rwd [m3, m12, fv_store_out, fv_store_out]
      · rw [m3, m12, fv_store hr hu, fv_store hr hu]
        grind [rpv]
      · rwd [ite_eq_right fun h => hs h.2.2, Nat.add_zero, s3.1, s2.1,
          s1.1]
  · refine ifEqN_ne (by rw [r77, hR1.one]; omega) (spec_skip e1.wb_right ?_)
    intro k' hk'
    refine ⟨by omega, s1.mono (by simp), fun a _ => by rw [m1], fun f u hf hu => ?_, ?_⟩
    · grind [rpv]
    · rwd [ite_eq_right fun h => ha h.2.1, Nat.add_zero, s1.1]

/-- The non-top branch of the region pass. -/
theorem ntR_exec'
    (ht : fv c.nmem A R 8 r ≠ r) (hp : fv c.nmem A R 4 r < R) :
    runs P W ntR c 28 c', Same [60030, 60078, 60079, 60080] c c' ∧
      (∀ a, (a < A + 12 ∨ A + 12 + 19 * R ≤ a) → c'.nmem a = c.nmem a) ∧
      (∀ f u, f < 19 → u < R → fv c'.nmem A R f u =
        if u = r ∧ RPF f ∧ f ≠ 7 then rpv c.nmem A R f r else fv c.nmem A R f u) := by
  obtain ⟨c', k, e, hk, hm, s⟩ := auto ntR_exec (P := P)
  refine ⟨c', k, e, by omega, s, fun a hA => ?_, fun f u hf hu => ?_⟩
  · rw [hm]
    grind
  · rw [hm]
    by_cases hpd : fv c.nmem A R 12 (fv c.nmem A R 4 r) = 1
    · rw [ite_eq_left hpd, fv_store hr hu, fv_store hr hu, fv_store hr hu]
      grind [rpv]
    grind [rpv]

end

/-- The field-`7` store does not change the other region-pass values. -/
theorem rpv_store7 (hr : r < R) (hf : f ≠ 7) (_hf' : f < 19)
    (hb : fv m A R 8 r = r → fv m A R 13 r = 1 → fv m A R 9 r < R)
    (hp : fv m A R 8 r ≠ r → fv m A R 4 r < R) :
    rpv (upd m (A + 12 + 7 * R + r) v) A R f r = rpv m A R f r := by
  have e : ∀ g j, g ≠ 7 → j < R → fv (upd m (A + 12 + 7 * R + r) v) A R g j = fv m A R g j :=
    fun g j hg hj => by rwd [fv_store hr hj, ite_eq_right]
  grind [rpv]

/-- **One step of the region pass.** -/
theorem rpBody_exec (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c)
    (hAW : A + 12 + 20 * R ≤ W) (h20 : c.nreg 60020 = r) (hr : r < R)
    (hb : fv c.nmem A R 8 r = r → fv c.nmem A R 13 r = 1 → fv c.nmem A R 9 r < R)
    (hcp : fv c.nmem A R 8 r = r → fv c.nmem A R 13 r = 1 → fv c.nmem A R 9 r = r →
      fv c.nmem A R 15 r ≠ 2 → fv c.nmem A R 14 r < R)
    (hp : fv c.nmem A R 8 r ≠ r → fv c.nmem A R 4 r < R)
    (hfin : c.nreg 60023 + 1 ≤ W) :
    runs P W rpBody c 40 c', DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      c'.nreg 60020 = r + 1 ∧
      c'.nreg 60023 = c.nreg 60023 + (if SingAt c.nmem A R r then 1 else 0) ∧
      ∀ f u, f < 19 → u < R → fv c'.nmem A R f u =
        if u = r ∧ RPF f then rpv c.nmem A R f r else fv c.nmem A R f u := by
  unfold rpBody
  obtain ⟨c1, k1, e1, rfl, m1, s1⟩ := auto stF_at (P := P) hw hR hAW (f := 7) _ h20 hr
    hR.one
  have_hR1
  have e1v : ∀ g j, j < R → fv c1.nmem A R g j = if g = 7 ∧ j = r then 1 else fv c.nmem A R g j :=
    fun g j hj => by rw [m1, fv_store hr hj]
  obtain ⟨c2, k2, e2, rfl, m2, s2, r81⟩ := auto ldF_at (P := P) e1.wb_right hR1 hAW (d := 60081) (f := 8)
  rwd [show ∀ g j, g ≠ 7 → j < R → fv c1.nmem A R g j = fv c.nmem A R g j by grind] at r81
  have_hR2
  have s12 : Same [60030, 60081] c c2 := auto (s1.mono (by simp)).trans
  -- the middle
  have hmid : runs P W (ifEqN 60081 60020 topR ntR) c2 32 c3,
    Same [60030, 60077, 60075, 60071, 60072, 60073, 60023, 60074, 60076, 60078, 60079, 60080]
        c2 c3 ∧
      (∀ a, (a < A + 12 ∨ A + 12 + 19 * R ≤ a) → c3.nmem a = c2.nmem a) ∧
      (∀ f u, f < 19 → u < R → fv c3.nmem A R f u =
        if u = r ∧ RPF f ∧ f ≠ 7 then rpv c2.nmem A R f r else fv c2.nmem A R f u) ∧
      c3.nreg 60023 = c2.nreg 60023 + (if SingAt c.nmem A R r then 1 else 0) := by
    by_cases ht : fv c.nmem A R 8 r = r
    · refine ifEqN_eq (by omega) ?_
      obtain ⟨c3, k3, e3, hk3, s3, ho, hv, h23⟩ := topR_exec e2.wb_right hR2 hAW r20' hr
        (by grind)
        (by grind)
        (by grind)
        (by rw [s2.1 60023 (by simp), s1.1 60023 (by simp)]; omega)
      refine ⟨c3, k3, e3, by omega, s3.mono (by simp), ho, hv, ?_⟩
      grind [SingAt]
    · refine ifEqN_ne (by omega) ?_
      have hs : ¬ SingAt c.nmem A R r := fun h => ht h.1
      obtain ⟨c3⟩ := auto ntR_exec' (P := P) e2.wb_right
      grind [Same]
  obtain ⟨c3, k3, e3, hk3, s3, ho3, hv3, h23⟩ := hmid
  obtain ⟨c4, k4, e4, rfl, m4, s4, r20''⟩ := incr_exec (P := P) e3.wb_right (hR2.of_same s3 (by simp [Prot])).one
    (by rw [s3.1 60020 (by simp), r20']; omega)
  refine ⟨c4, 2 + (2 + (k3 + 1)), e1 ;; e2 ;; e3 ;; e4, by omega, ?_, by
    rwd [r20'', s3.1, r20'], by
    rwd [s4.1, h23, s2.1, s1.1], ?_⟩
  · refine DFr.of_same ((s12.mono (l' := [60030, 60081, 60077, 60075, 60071, 60072, 60073, 60023,
      60074, 60076, 60078, 60079, 60080, 60020]) (by simp)).trans ((s3.mono (by simp)).trans
      (s4.mono (by simp)))) (by simp [Prot]) fun a hA => ?_
    rwd [m4, ho3 a hA, m2, m1, fv_store_out]
  grind [rpv, rpv_store7]

/-- The region-pass values at `r` depend only on the static fields and the entries at `r`. -/
theorem rpv_congr (hr : r < R)
    (hs : ∀ f, f < 19 → ¬ RPF f → ∀ u, u < R → fv m A R f u = fv m' A R f u)
    (he : ∀ f, RPF f → fv m A R f r = fv m' A R f r)
    (hb : fv m A R 8 r = r → fv m A R 13 r = 1 → fv m A R 9 r < R)
    (hp : fv m A R 8 r ≠ r → fv m A R 4 r < R) (f : ℕ) (hf : f < 19) :
    rpv m A R f r = rpv m' A R f r := by
  grind [rpv]

/-- Counting a filter over `range (j + 1)`. -/
theorem card_filter_succ (p : ℕ → Prop) [DecidablePred p] (j : ℕ) :
    ((Finset.range (j + 1)).filter p).card =
      ((Finset.range j).filter p).card + if p j then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  grind

/-- **The region pass.** -/
theorem rpS_exec (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c)
    (hAW : A + 12 + 20 * R ≤ W)
    (hb : ∀ r, r < R → fv c.nmem A R 8 r = r → fv c.nmem A R 13 r = 1 → fv c.nmem A R 9 r < R)
    (hcp : ∀ r, r < R → fv c.nmem A R 8 r = r → fv c.nmem A R 13 r = 1 →
      fv c.nmem A R 9 r = r → fv c.nmem A R 15 r ≠ 2 → fv c.nmem A R 14 r < R)
    (hp : ∀ r, r < R → fv c.nmem A R 8 r ≠ r → fv c.nmem A R 4 r < R)
    (hfin : c.nreg 60023 + R ≤ W) :
    runs P W rpS c (42 * R + 3) c', WordsBounded W c' ∧
      DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      c'.nreg 60023 = c.nreg 60023 + ((Finset.range R).filter fun r => SingAt c.nmem A R r).card ∧
      ∀ f u, f < 19 → u < R → fv c'.nmem A R f u =
        if RPF f then rpv c.nmem A R f u else fv c.nmem A R f u := by
  refine_spec_seq
  have hf1 : DFr (A + 12) (A + 12 + 19 * R) c c1 :=
    auto DFr.nreg
  obtain ⟨c', k, e, ⟨hw', hf', hj', h23', hv'⟩, htest, hk⟩ :=
    Exec.whileLtN_potential (W := W)
    (a := 60020)
    (fun d => WordsBounded W d ∧ DFr (A + 12) (A + 12 + 19 * R) c d ∧ d.nreg 60020 ≤ R ∧
      d.nreg 60023 = c.nreg 60023 +
        ((Finset.range (d.nreg 60020)).filter fun r => SingAt c.nmem A R r).card ∧
      ∀ f u, f < 19 → u < R → fv d.nmem A R f u =
        if u < d.nreg 60020 ∧ RPF f then rpv c.nmem A R f u else fv c.nmem A R f u)
    (fun d => 42 * (R - d.nreg 60020)) (by grind)
    (fun d ⟨hwd, hfd, hjd, h23d, hvd⟩ htest => by
      have hRd := hR.frame hfd
      rw [hRd.rR] at htest
      obtain_j_2
      rw [hjdef] at htest hjd hvd h23d
      have hs := (show ∀ d : Config, (∀ f u, f < 19 → u < R → fv d.nmem A R f u =
      if u < d.nreg 60020 ∧ RPF f then rpv c.nmem A R f u else fv c.nmem A R f u) →
      ∀ f, f < 19 → ¬ RPF f → ∀ u, u < R → fv d.nmem A R f u = fv c.nmem A R f u by grind) d (by rwa [hjdef])
      have heC : ∀ f, RPF f → fv d.nmem A R f j = fv c.nmem A R f j := fun f hc => by
        grind
      have e8 := auto hs 8 _ (by unfold RPF; omega) j
      have e9 := auto hs 9 _ (by unfold RPF; omega) j
      have e4 := auto hs 4 _ (by unfold RPF; omega) j
      have e13 := heC 13 (by unfold RPF; omega)
      have e14 := heC 14 (by unfold RPF; omega)
      have e15 := heC 15 (by unfold RPF; omega)
      have hcnt : ((Finset.range j).filter fun r => SingAt c.nmem A R r).card ≤ j := by
        grind
      obtain ⟨d', k', e', hk', hf'', h20', h23'', hv''⟩ := auto rpBody_exec (P := P)
      refine ⟨d', k', e', ⟨e'.wb_right, hfd.trans hf'', by omega, ?_, fun f u hf hu => ?_⟩,
        by omega⟩
      · rw [h23'', h20', h23d, card_filter_succ (fun r => SingAt c.nmem A R r) j]; simp only [show SingAt d.nmem A R j ↔ SingAt c.nmem A R j by
                                           grind [SingAt]]; omega
      · rw [hv'' f u hf hu, h20', auto rpv_congr htest hs heC _
          _ f]
        by_cases hue : u = j
        · subst hue
          grind
        · rwd [ite_eq_right, hvd f u hf hu]
          simp only [show (u < j ↔ u < j + 1) by omega])
    ⟨hw1, hf1, by grind, by
      grind, fun f u hf hu => by
      simp only [hc1]; grind⟩
  rw_frame
  refine ⟨c', k, e, by omega, hw', hf', by grind, fun f u hf hu => ?_⟩
  rw [hv' f u hf hu, hjR]
  by_cases hc : RPF f
  all_goals grind
