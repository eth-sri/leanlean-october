module

public import Chazelle.Core.DownPhaseDrvHProg

/-!
# Down-phase driver, host RAM (D3a), part 4: emitting points and runs

* `Kst n li d`: the constant registers (`1`, `n`, `0`, `3`, `2`, the bit `li`);
* `Buf n T xs d`: the items `xs` written at `T`, the write pointer, the item and point counts;
* `emitS_exec`: `emitS` appends `ptE li n e h`;
* `runS_exec`: `runS` appends `runItems li n s e` and computes the edge of the end point of the
  arc (`ptI … true`).
-/

namespace Chazelle.Core.DrvH

open Machine Programs BuildRam DrvR

@[expose] public section

variable {li : Bool} {n e h T v ee eh iv se δ rc a : ℕ} {xs : List HostItem} {d d' : Config}
  {B : ℕ → Bool}

/-- The constant registers. -/
structure Kst (n : ℕ) (li : Bool) (d : Config) : Prop where
  one : d.nreg 215020 = 1
  nn : d.nreg 215021 = n
  zero : d.nreg 215022 = 0
  three : d.nreg 215023 = 3
  two : d.nreg 215024 = 2
  li : d.nreg 215002 = if li then 1 else 0


section exec

variable {P : Polygon} {W : ℕ}

theorem qES_exec (d : Config) (hw : WordsBounded W d) (hK : Kst n li d)
    (h64 : d.nreg 215064 = e) (hW : e + 1 ≤ W) :
    runs P W qES d 6 d', d'.nreg 215066 = qE li n e ∧ d'.nmem = d.nmem ∧
      FrameM (fun q => decide (q = 215066) || decide (q = 215069)) d d' := by
  obtain ⟨d', k, ex, hk, h66, hm⟩ : runs P W qES d 6 d',
    d'.nreg 215066 = qE li n e ∧ d'.nmem = d.nmem := by
    cases li with
    | true =>
      refine spec_ifLtN_true (by grind [Kst.zero, Kst.li]) ?_
      exec_block
      grind [qE]
    | false =>
      refine spec_ifLtN_false (by grind [Kst.li]) ?_
      refine spec_seq ?_
      exec_block
      · grind [Kst.one]
      by_cases hlt : e + 1 < n
      · refine spec_ifLtN_true (by grind [Kst.one, Kst.nn]) ?_
        exec_block
        grind [Kst.two, Kst.nn, qE]
      · refine spec_ifLtN_false (by grind [Kst.one, Kst.nn]) ?_
        exec_block
        grind [Kst.one, Kst.nn, qE]
  exact ⟨d', k, ex, hk, h66, hm, exec_frameM ex (by decide)⟩


/-- The buffer: items `xs` at `T`, the write pointer after them, the item and point counts. -/
def Buf (n T : ℕ) (xs : List HostItem) (d : Config) : Prop :=
  ItemsAt d.nmem T xs ∧ d.nreg 215040 = T + 3 * xs.length ∧ d.nreg 215011 = xs.length ∧
    d.nreg 215012 = ptsLen n xs

theorem emitS_exec (d : Config) (hw : WordsBounded W d)
 (hK : Kst n li d) (h64 : d.nreg 215064 = e) (h65 : d.nreg 215065 = h)
    (hB : Buf n T xs d) (hW1 : T + 3 * xs.length + 3 ≤ W) (hW2 : ptsLen n xs + 1 ≤ W)
    (hW3 : e + 1 ≤ W) :
    runs P W emitS d 15 d', Buf n T (xs ++ [ptE li n e h]) d' ∧
      sameBelow (T + 3 * xs.length) d'.nmem d.nmem ∧ FrameM Bem d d' := by
  obtain ⟨hI, h40⟩ := hB
  obtain ⟨d₁, k₁, e₁, hk₁, q66, qm, qf⟩ := qES_exec (P := P) d hw hK h64 hW3
  have r20 : d₁.nreg 215020 = 1 := by grind [Kst.one]
  have r24 : d₁.nreg 215024 = 2 := by grind [Kst.two]
  have r23 : d₁.nreg 215023 = 3 := by grind [Kst.three]
  have hw₁ := e₁.wb_right
  obtain ⟨d', k₂, e₂, hk₂, hm', p40, p11, p12⟩ : runsEq P W wrPt d₁ 9 d',
    d'.nmem = wr3 d₁.nmem (T + 3 * xs.length) 2 (qE li n e) (h - 1) ∧
      d'.nreg 215040 = T + 3 * xs.length + 3 ∧ d'.nreg 215011 = xs.length + 1 ∧
      d'.nreg 215012 = ptsLen n xs + 1 := by
    exec_block
    all_goals grind [wr3]
  refine ⟨d', k₁ + k₂, e₁ ;; e₂, by omega, ⟨?_, ?_, ?_, ?_⟩, fun a ha => ?_, ?_⟩
  · rw [hm', qm]
    exact hI.snoc (ptE li n e h)
  · grind
  · grind
  · rw [p12, ptsLen_append, ptE, ptsLen_pt]
  · rw [hm', wr3_lt ha, qm]
  · exact (qf.mono (by grind)).trans
      (exec_frameM e₂ (by decide))

theorem mod_prev (he : e < n) : (e + n - 1) % n = if e < 1 then n - 1 else e - 1 := by
  split_ifs with h
  · rw [show e = 0 by omega, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show e + n - 1 = (e - 1) + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

theorem mod_once (hv : v < 2 * n) : v % n = if v < n then v else v - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rwd [Nat.mod_eq_sub_mod]; exact Nat.mod_eq_of_lt (by omega)

set_option hygiene false

local macro "exact_d_2" : tactic => `(tactic| (
    exact ⟨d', k, ex, hk, h1, hm, exec_frameM ex (by decide)⟩))

theorem ivS_exec (d : Config) (hw : WordsBounded W d) (hK : Kst n li d)
    (h50 : d.nreg 215050 = ee) :
    runs P W ivS d 4 d', d'.nreg 215070 = ivB li n ee ∧ d'.nmem = d.nmem ∧
      FrameM (fun q => decide (q = 215070)) d d' := by
  obtain ⟨d', k, ex, hk, h1, hm⟩ : runs P W ivS d 4 d',
    d'.nreg 215070 = ivB li n ee ∧ d'.nmem = d.nmem := by
    cases li with
    | true =>
      refine spec_ifLtN_true (by grind [Kst.zero, Kst.li]) ?_
      exec_block
      grind [ivB]
    | false =>
      refine spec_ifLtN_false (by grind [Kst.li]) ?_
      exec_block
      grind [Kst.one, Kst.nn, ivB]
  exact_d_2

theorem atS_exec (d : Config) (hw : WordsBounded W d)
    (hK : Kst n li d) (h50 : d.nreg 215050 = ee) (h51 : d.nreg 215051 = eh)
    (h70 : d.nreg 215070 = iv) :
    runs P W atS d 10 d', d'.nreg 215071 = (if eh - 1 = iv then 0 else 1) ∧
      d'.nreg 215072 = (if eh - 1 = iv then (if ee < 1 then n - 1 else ee - 1) else ee) ∧
      d'.nmem = d.nmem ∧
      FrameM (fun q => decide (q = 215063) || decide (q = 215071) || decide (q = 215072) ||
        decide (q = 215076)) d d' := by
  have b51 := hw.1 215051
  have b70 := hw.1 215070
  obtain ⟨d', k, ex, hk, h1, h2, hm⟩ : runs P W atS d 10 d',
    d'.nreg 215071 = (if eh - 1 = iv then 0 else 1) ∧
      d'.nreg 215072 = (if eh - 1 = iv then (if ee < 1 then n - 1 else ee - 1) else ee) ∧
      d'.nmem = d.nmem := by
    refine spec_seq ?_
    exec_block
    · grind
    by_cases hv : eh - 1 = iv
    · refine spec_ifLtN_true (by grind [Kst.one]) ?_
      refine spec_seq ?_
      exec_block
      · omega
      by_cases h0 : ee < 1
      · refine spec_ifLtN_true (by grind [Kst.one]) ?_
        exec_block
        grind [Kst.one, Kst.nn]
      · refine spec_ifLtN_false (by grind [Kst.one]) ?_
        exec_block
        grind [Kst.one]
    · refine spec_ifLtN_false (by grind [Kst.one]) ?_
      exec_block
      all_goals grind
  exact ⟨d', k, ex, hk, h1, h2, hm, exec_frameM ex (by decide)⟩


theorem rcS_exec (d : Config) (hw : WordsBounded W d)
    (hK : Kst n li d) (h50 : d.nreg 215050 = ee) (h71 : d.nreg 215071 = δ)
    (h48 : d.nreg 215048 = se) (hee : ee < n) (hse : se < n) (hδ : δ ≤ 1) (hW : 2 * n + 1 ≤ W) :
    runs P W rcS d 7 d', d'.nreg 215073 = (ee + δ + n - 1 - se) % n ∧
      d'.nmem = d.nmem ∧ FrameM (fun q => decide (q = 215073)) d d' := by
  obtain ⟨d', k, ex, hk, h1, hm⟩ : runs P W rcS d 7 d',
    d'.nreg 215073 = (ee + δ + n - 1 - se) % n ∧ d'.nmem = d.nmem := by
    have hm := mod_once (v := ee + δ + n - 1 - se) (n := n) (by omega)
    refine spec_seq ?_
    exec_block
    · omega
    · grind [Kst.nn]
    by_cases hv : ee + δ + n - 1 - se < n
    · refine spec_ifLtN_true (by grind [Kst.one, Kst.nn]) ?_
      refine spec_skip ‹_› ⟨by omega, ?_, rfl⟩
      grind [Kst.one, Kst.nn]
    · refine spec_ifLtN_false (by grind [Kst.one]) ?_
      exec_block
      grind [Kst.one]
  exact_d_2

theorem rsS_exec (d : Config) (hw : WordsBounded W d)
    (hK : Kst n li d) (h48 : d.nreg 215048 = se) (h73 : d.nreg 215073 = rc) (hse : se < n)
    (hrc : rc < n) (hW : 2 * n + 1 ≤ W) :
    runs P W rsS d 9 d', d'.nreg 215074 = (if li then (se + 1) % n else n - 1 - (se + rc) % n) ∧
      d'.nmem = d.nmem ∧ FrameM (fun q => decide (q = 215074) || decide (q = 215076)) d d' := by
  obtain ⟨d', k, ex, hk, h1, hm⟩ : runs P W rsS d 9 d',
    d'.nreg 215074 = (if li then (se + 1) % n else n - 1 - (se + rc) % n) ∧ d'.nmem = d.nmem := by
    cases li with
    | true =>
      refine spec_ifLtN_true (by grind [Kst.zero, Kst.li]) ?_
      refine spec_seq ?_
      exec_block
      · grind [Kst.one]
      by_cases hv : se + 1 < n
      · refine spec_ifLtN_true (by grind [Kst.one, Kst.nn]) ?_
        refine spec_skip ‹_› ⟨by omega, ?_, rfl⟩
        config_simp; simp only [h48, hK.one, ↓reduceIte, Nat.mod_eq_of_lt hv]
      · refine spec_ifLtN_false (by grind [Kst.one, Kst.nn]) ?_
        exec_block
        · omega
        refine ⟨by omega, ?_, rfl⟩
        config_simp; simp only [↓reduceIte, show se + 1 = n by omega, Nat.mod_self]
    | false =>
      have hm := mod_once (v := se + rc) (n := n) (by omega)
      refine spec_ifLtN_false (by grind [Kst.li]) ?_
      refine spec_seq ?_
      exec_block
      · omega
      refine spec_seq ?_
      by_cases hv : se + rc < n
      · refine spec_ifLtN_true (by grind [Kst.nn]) ?_
        refine spec_skip ‹_› ?_
        exec_block
        grind [Kst.one, Kst.nn]
      · refine spec_ifLtN_false (by grind [Kst.nn]) ?_
        exec_block
        grind [Kst.one, Kst.nn]
  exact_d_2


theorem Kst.frame (h : Kst n li d)
    (hf : FrameM B d d')
    (hB : B 215002 = false ∧ B 215020 = false ∧ B 215021 = false ∧ B 215022 = false ∧
      B 215023 = false ∧ B 215024 = false) : Kst n li d' :=
  ⟨(hf.1 _ hB.2.1).trans h.one, (hf.1 _ hB.2.2.1).trans h.nn, (hf.1 _ hB.2.2.2.1).trans h.zero,
    (hf.1 _ hB.2.2.2.2.1).trans h.three, (hf.1 _ hB.2.2.2.2.2).trans h.two,
    (hf.1 _ hB.1).trans h.li⟩

theorem Buf.frame (h : Buf n T xs d)
 (hf : FrameM B d d')
    (hB : B 215040 = false ∧ B 215011 = false ∧ B 215012 = false) (hm : d'.nmem = d.nmem) :
    Buf n T xs d' :=
  ⟨hm ▸ h.1, (hf.1 _ hB.1).trans h.2.1, (hf.1 _ hB.2.1).trans h.2.2.1,
    (hf.1 _ hB.2.2).trans h.2.2.2⟩

theorem wrRun_exec (d : Config) (hw : WordsBounded W d)
 (hK : Kst n li d) (h73 : d.nreg 215073 = rc) (h74 : d.nreg 215074 = a)
    (hrc : 1 ≤ rc) (hB : Buf n T xs d) (hW1 : T + 3 * xs.length + 3 ≤ W)
    (hW2 : ptsLen n xs + rc ≤ W) :
    runsEq P W wrRun d 9 d', Buf n T (xs ++ [.run a (rc - 1)]) d' ∧
      sameBelow (T + 3 * xs.length) d'.nmem d.nmem ∧
      FrameM (fun q => decide (q = 215011) || decide (q = 215012) || decide (q = 215040) ||
        decide (q = 215069) || decide (q = 215075)) d d' := by
  obtain ⟨hI, h40⟩ := hB
  obtain ⟨d', k, ex, hk, hm', p40, p11, p12⟩ : runsEq P W wrRun d 9 d',
    d'.nmem = wr3 d.nmem (T + 3 * xs.length) 0 a (rc - 1) ∧
      d'.nreg 215040 = T + 3 * xs.length + 3 ∧ d'.nreg 215011 = xs.length + 1 ∧
      d'.nreg 215012 = ptsLen n xs + rc := by
    exec_block
    all_goals grind [Kst.one, Kst.zero, wr3, Kst.three]
  refine ⟨d', k, ex, hk, ⟨?_, ?_, ?_, ?_⟩, fun x hx => ?_, exec_frameM ex (by decide)⟩
  · rw [hm']; exact hI.snoc (.run a (rc - 1))
  · grind
  · grind
  · rw [p12, ptsLen_append, ptsLen_run]; omega
  · rw [hm', wr3_lt hx]

theorem runItems_of_ne {s e : WPos} (h : runCnt li n s e ≠ 0) :
    runItems li n s e = [.run (if li then (s.edge + 1) % n
      else n - 1 - (s.edge + runCnt li n s e) % n) (runCnt li n s e - 1)] := by
  grind [runItems]

theorem runCnt_eq (li : Bool) (n : ℕ) (s e : WPos) :
    runCnt li n s e = (e.edge + (if e.hgt - 1 = ivB li n e.edge then 0 else 1) + n - 1 - s.edge) % n := by
  grind [runCnt]

theorem runS_exec (d : Config) (hw : WordsBounded W d) {s e : WPos}
 (hK : Kst n li d) (h48 : d.nreg 215048 = s.edge)
    (h50 : d.nreg 215050 = e.edge) (h51 : d.nreg 215051 = e.hgt) (hs : s.edge < n)
    (he : e.edge < n) (hB : Buf n T xs d) (hW1 : T + 3 * xs.length + 3 ≤ W)
    (hW2 : ptsLen n xs + n ≤ W) (hW3 : 2 * n + 1 ≤ W) :
    runs P W runS d 45 d', Buf n T (xs ++ runItems li n s e) d' ∧
      d'.nreg 215072 = (if atVtx li n e then (e.edge + n - 1) % n else e.edge) ∧
      sameBelow (T + 3 * xs.length) d'.nmem d.nmem ∧ FrameM Brun d d' := by
  have hn : 0 < n := by omega
  obtain ⟨d₁, k₁, e₁, hk₁, v70, m₁, f₁⟩ := ivS_exec (P := P) d hw hK h50
  have K₁ := hK.frame f₁ (by decide)
  obtain ⟨d₂, k₂, e₂, hk₂, v71, v72, m₂, f₂⟩ := atS_exec (P := P) d₁ e₁.wb_right K₁
    (by rwd [f₁.1, h50]) (by rwd [f₁.1, h51]) v70
  have K₂ := K₁.frame f₂ (by decide)
  obtain ⟨d₃, k₃, e₃, hk₃, v73, m₃, f₃⟩ := rcS_exec (P := P) d₂ e₂.wb_right K₂
    (by grind) v71
    (by grind) he hs (by grind) hW3
  have K₃ := K₂.frame f₃ (by decide)
  have B₃ := ((hB.frame f₁ (by decide) m₁).frame f₂ (by decide) m₂).frame f₃ (by decide) m₃
  rw [← runCnt_eq] at v73
  have hrc := runCnt_lt li hn s e
  have v72' : d₃.nreg 215072 = (if atVtx li n e then (e.edge + n - 1) % n else e.edge) := by
    grind [mod_prev]
  have f₁₃ : FrameM Brun d d₃ := ((f₁.mono (by grind)).trans (f₂.mono
    (by grind))).trans
    (by grind)
  by_cases h0 : runCnt li n s e = 0
  · have hr : runItems li n s e = [] := by grind [runItems]
    refine ⟨d₃, k₁ + (k₂ + (k₃ + (0 + 1))), e₁ ;; e₂ ;; e₃ ;;
      .ifLtN_true (by grind [Kst.one]) (.skip e₃.wb_right), by omega,
      by grind, v72', by grind, f₁₃⟩
  · obtain ⟨d₄, k₄, e₄, hk₄, v74, m₄, f₄⟩ := rsS_exec (P := P) d₃ e₃.wb_right K₃
      (by grind) v73 hs hrc hW3
    obtain ⟨d₅, k₅, e₅, hk₅, B₅, m₅, f₅⟩ := wrRun_exec (P := P) d₄ e₄.wb_right (K₃.frame f₄ (by decide))
      (by rwd [f₄.1, v73]) v74 (by omega) (B₃.frame f₄ (by decide) m₄) hW1 (by omega)
    refine ⟨d₅, k₁ + (k₂ + (k₃ + ((k₄ + k₅) + 2))), e₁ ;; e₂ ;; e₃ ;;
      .ifLtN_false (by grind [Kst.one]) (e₄ ;; e₅), by omega, ?_, ?_,
      fun a ha => ?_, ?_⟩
    · grind [runItems_of_ne]
    · grind
    · rw [m₅ a ha, m₄, show d₃.nmem = d.nmem by grind]
    · exact (f₁₃.trans (f₄.mono (by grind))).trans
        (f₅.mono (by grind))
