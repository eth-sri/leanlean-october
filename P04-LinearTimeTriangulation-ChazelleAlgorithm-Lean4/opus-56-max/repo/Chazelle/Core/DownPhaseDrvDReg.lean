module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvDCall3

/-!
# Down-phase restoration rounds (D8), part 10: the region loop

`regS sF` visits the regions `r < R` of the current normal form; a region with more than `4`
exit chords gets a sound chord and the buckets of its ends (`call_step`).

**`reg_exec`**: after the loop, the new chords are paired with exactly the high regions
(`Restore.NewOK`), their triples are at `B₀`, the buckets at `BK` (`BktOK`), in at most
`(Bf + 2) R + 2` steps within the relative frame.
-/

namespace Chazelle.Core.DrvD

open Machine Machine.Stmt Programs BuildRam

@[expose] public section

variable {E : REnv} {c₀ c : Config} {newL : List (ℕ × (ℕ × ℕ × ℕ))}

/-- The degree word of region `r`. -/
theorem RegI.deg_word
    (hE : RGood E c₀) (hI : RegI E c₀ newL c) (hr : c.nreg 216030 < E.R) :
    c.nmem (c.nreg 216031) = Restore.degOf E.N (c.nreg 216030) := by
  have hrN : c.nreg 216030 < E.N.nRegions := by rw [E.nRegions_N]; omega
  have hareas := (Gran.nf_areas hE.hNW).2.2.1 _ hrN
  rwd [hI.ptr, hI.low]
  have := ((hE.hNW.nfAt).2.2.2.2.2.2.2.1 _ hrN).2.1
  grind [Restore.degOf]

/-- The invariant survives a change of the scratch register `216032`. -/
theorem RegI.load
    (hI : RegI E c₀ newL c) (v : ℕ) (hv : v ≤ E.W) :
    RegI E c₀ newL { c with nreg := upd c.nreg 216032 v } := by
  refine ⟨Machine.WordsBounded.upd_nreg hI.wb hv c.pc, ?_, ?_, ?_, hI.hgood, hI.hbk, ?_, ?_, ?_,
    hI.list, hI.low, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp only
  · exact hI.r_le
  · exact hI.ptr
  · exact hI.hfst
  · exact hI.cnt
  · exact hI.dst
  · exact hI.dstB
  · rw [auto (show ∀ q, q ≠ 216032 → (upd c.nreg 216032 v) q = c.nreg q by grind) q]; exact hI.regs q hq
  · exact hI.rctx
  · exact hI.alloc
  · exact hI.room

section
variable (hE : RGood E c₀)
include hE

/-- **One step of the region loop.** -/
theorem regBody_step
    (hI : RegI E c₀ newL c)
    (hr : c.nreg 216030 < E.R) :
    ∃ c' k newL', Exec E.P E.W (regBody E.sF) c c' k ∧ RegI E c₀ newL' c' ∧
      Restore.RF DrvR.drvBands E.B₀ c c' k ∧ k ≤ E.Bf ∧ c'.nreg 216030 = c.nreg 216030 + 1 := by
  have hdw := hI.deg_word hE hr
  obtain ⟨r, hrd⟩ : ∃ r, c.nreg 216030 = r := by grind
  rw [hrd] at hr hdw
  -- load the degree
  have e₁ := Exec.loadN (P := E.P) hI.wb 216032 216031
  set c₁ := { c with nreg := upd c.nreg 216032 (c.nmem (c.nreg 216031)) } with hc₁
  have hI₁ : RegI E c₀ newL c₁ := hI.load _ (hI.wb.2 _)
  have r1 : c₁.nreg 216030 = r := by grind
  have d1 : c₁.nreg 216032 = Restore.degOf E.N r := by grind
  have c04 :=
    (hI₁.regs _ (by grind)).trans hE.r04
  have RF₁ : Restore.RF DrvR.drvBands E.B₀ c c₁ 1 :=
    auto rf_of_frameB (inDrv_eq (q := 216032) (by norm_num) (by norm_num) (by grind))
  -- the conditional call
  obtain ⟨c₂, k₂, newL', e₂, hk₂, RF₂, hI₂', h30, h31⟩ :
      ∃ c₂ k₂ newL',
      Exec E.P E.W (.ifLtN 216004 216032 (callS E.sF) .skip) c₁ c₂ k₂ ∧ k₂ + 8 ≤ E.Bf ∧
      Restore.RF DrvR.drvBands E.B₀ c₁ c₂ k₂ ∧
      (newL'.map Prod.fst = Restore.highList E.N 4 (r + 1) ∧
        (∀ p ∈ newL', Restore.FoundOK E.M E.Q E.N E.reg p.1 p.2) ∧
        BktOK E.M E.Q E.N newL' (fun q => c₂.nmem (E.BK + q)) ∧
        c₂.nreg 216020 = newL'.length ∧ c₂.nreg 216021 = E.B₀ + 3 * newL'.length ∧
        c₂.nreg 216022 = E.BK + 2 * newL'.length ∧
        ChordListAt c₂.nmem E.B₀ (newL'.map Prod.snd) ∧
        sameBelow E.B₀ c₂.nmem c₁.nmem ∧ (agreesOn q c₂ c₁, FixR q) ∧
        c₂.nreg 230001 = c₁.nreg 230001 ∧ WordsBounded E.W c₂) ∧
      c₂.nreg 216030 = r ∧ c₂.nreg 216031 = c₁.nreg 216031 := by
    by_cases hhigh : 4 < Restore.degOf E.N r
    · obtain ⟨c₂, k₂, t, e₂, hk₂, RF₂, w₂, hfound, hbk, h20, h21, h22, hlist, hlow, hreg, h30,
        h31, hctx⟩ := auto call_step
      rw [r1] at hfound hbk hlist h30
      refine ⟨c₂, k₂ + 1, newL ++ [(r, t)],
        auto .ifLtN_true, by omega,
        auto RF₂.mono, ⟨?_, ?_, hbk, ?_, ?_, ?_, hlist, hlow, hreg, hctx, w₂⟩,
        h30, h31⟩
      · rw [List.map_append, hI.hfst, hrd, Restore.highList_succ, ite_eq_left hhigh]; rfl
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hI.hgood p hp
        grind
      all_goals grind
    · refine ⟨c₁, 2, newL, auto .ifLtN_false _ (.skip e₁.wb_right),
        by unfold REnv.Bf; omega, Restore.RF.refl _ _,
        ⟨by rw [hI.hfst, hrd, Restore.highList_succ, ite_eq_right hhigh, List.append_nil], hI.hgood,
          hI₁.hbk, hI₁.cnt, hI₁.dst, hI₁.dstB, hI₁.list, by omega, by omega, rfl,
          e₁.wb_right⟩, r1, rfl⟩
  obtain ⟨hfst₂, hgood₂, hbk₂, h20, h21, h22, hlist₂, hlow₂, hreg₂, hctx₂, w₂⟩ := hI₂'
  -- the tail
  have c06 :=
    ((hreg₂ _ (by grind)).trans
      (auto hI₁.regs)).trans hE.r06
  have c02 :=
    ((hreg₂ _ (by grind)).trans
      (auto hI₁.regs)).trans hE.r02
  have hp1 : c₂.nreg 216031 = c₀.nmem (E.H + 5) + 2 + 5 * r := by rw [h31, hI₁.ptr, r1]
  have hareas := (Gran.nf_areas hE.hNW).2.2.1 r (by rw [E.nRegions_N]; omega)
  have hB₀W : E.B₀ + 5 ≤ E.W := by
    have h1 := hE.alloc; have h2 := hE.wb.1 ALLOC
    grind [REnv.BK]
  obtain ⟨c₃, k₃, e₃, hk₃, t31, t30, R₃⟩ : runsEq E.P E.W (block [.addN 216031 216031 216006, .addN 216030 216030 216002]) c₂ 2 c₃,
    c₃.nreg 216031 = c₂.nreg 216031 + 5 ∧ c₃.nreg 216030 = r + 1 ∧
      c₃ = { c₂ with nreg := upd (upd c₂.nreg 216031 (c₂.nreg 216031 + 5)) 216030 (r + 1) } := by
    exec_block
    all_goals grind
  have g3 : keeps c₃ c₂ [216031, 216030] := fun q h1 h2 => by
    rw [R₃]; grind
  have m3 : c₃.nmem = c₂.nmem := by grind
  have RF₃ : Restore.RF DrvR.drvBands E.B₀ c₂ c₃ k₃ :=
    rf_of_frameB (B := fun r => decide (r = 216031) || decide (r = 216030))
      (fun q hq => by
        grind)
      ⟨by grind, fun q _ => by rw [R₃], by grind⟩
  have RFall := RF₁.trans (RF₂.trans RF₃)
  refine ⟨c₃, 1 + (k₂ + k₃), newL', e₁ ;; e₂ ;; e₃, ⟨e₃.wb_right, ?_, ?_, ?_, hgood₂,
    by grind, by grind,
    by grind, by grind,
    by grind, fun a ha => by rw [m3, hlow₂ a ha]; exact hI.low a ha,
    fun q hq => ?_, by rwd [g3, hctx₂]; exact hI₁.rctx,
    le_trans hI.alloc RFall.2.2.2.2.2.1, ?_⟩, RFall, by grind⟩
  · omega
  · omega
  · grind
  · unfold FixR at hq
    rwd [g3, hreg₂ q hq, hI₁.regs q hq]
  · have h1 := hI.room
    have h2 := RFall.2.2.2.2.2.2
    rw [t30]
    rw [hrd] at h1
    have_h3

/-- The invariant at the start of the loop. -/
theorem RGood.regI : RegI E c₀ [] c₀ :=
  ⟨hE.wb, by rw [hE.r30]; omega, by rw [hE.r30, hE.r31], by rw [hE.r30]; rfl,
    by grind, ⟨by grind, by grind⟩,
    by rw [hE.r20]; rfl, by rw [hE.r21]; simp, by rw [hE.r22]; simp,
    fun i hi => by grind, by omega, by omega, hE.rctx, le_rfl,
    by simp⟩

/-- **The region loop.** -/
theorem reg_exec :
    ∃ c' k newL, Exec E.P E.W (regS E.sF) c₀ c' k ∧ RegI E c₀ newL c' ∧
      c'.nreg 216030 = E.R ∧ Restore.RF DrvR.drvBands E.B₀ c₀ c' k ∧
      k ≤ (E.Bf + 2) * E.R + 2 := by
  obtain ⟨c', k, e, ⟨newL, I'⟩, hx, RFl, hk⟩ := Restore.whileLtN_frame (P := E.P)
    (a := 216030) (body := regBody E.sF) (B := DrvR.drvBands) (A₀ := E.B₀)
    (fun c => ∃ newL, RegI E c₀ newL c) (fun c => E.R - c.nreg 216030) E.Bf
    (fun c ⟨_, h⟩ => h.wb)
    (fun c ⟨newL, I⟩ ht => by
      have t : c.nreg 216030 < E.R := by
        rw [auto I.regs 216013, hE.r13] at ht
        omega
      obtain ⟨c'⟩ := auto regBody_step
      grind) ⟨[], hE.regI⟩
  refine ⟨c', k, newL, e, I', by
      rw [auto I'.regs 216013, hE.r13] at hx
      have := I'.r_le; omega, RFl, ?_⟩
  rw [hE.r30] at hk
  omega
