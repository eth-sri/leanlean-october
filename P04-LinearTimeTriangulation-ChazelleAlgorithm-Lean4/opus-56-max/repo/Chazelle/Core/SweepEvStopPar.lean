module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopTasks2
public import Chazelle.Core.SweepEvKey2Sel

/-!
# The sweep (WP-D), stage 2: the parent scan (task P of `SweepEvStopTasks2`)

`parScan`: for every chord `i < K₂` of `N₂` (normal form at `sw 4`), read its end in the direction
of the code `oB` (`lpos` for `oB = 1`, `rpos` for `oB = 0`, i.e. `endPos N₂ i (1 - oB)`) and compare
its key with the key of the position `(pE2, pH2)` of the walk of `C₂` (`callOff` on the descriptor
`sw 21` with base `K0 = 0`: equal keys iff both strict bits are `0`); on equality set
`oPar := i + 1`.  Scratch registers `sw 4068 … 4075` (`ParR`).

**`parTask : ParTask`** (cost `11040 (K₂ + 1)`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam Sweep

@[expose] public section

/-! ## Registers and program -/

def prI : ℕ := sw 4068
def prK : ℕ := sw 4069
def prB : ℕ := sw 4070
def prX : ℕ := sw 4071
def prE : ℕ := sw 4072
def prH : ℕ := sw 4073
/-- The comparison bits `prO`, `prO + 1`. -/
def prO : ℕ := sw 4074

attribute [grind =] prI prK prB prX prE prH prO

/-- `oPar = 0`, `i = 0`, `K₂`, the base of the chord records. -/
def prInitL : List Instr :=
  [.constN oPar 0, .constN prI 0, .loadN prK (sw 4), .addN prB (sw 4) K3, .loadN prB prB]

/-- The address of the record of chord `i`. -/
def prAdrL : List Instr :=
  [.addN prX prB prI, .addN prX prX prI, .addN prX prX prI, .addN prX prX prI, .addN prX prX prI]

/-- The end: height code `h + 1`, edge at `+ 2 - oB`. -/
def prEndL : List Instr :=
  [.loadN prH prX, .addN prH prH K1, .addN prX prX K2, .subN prX prX oB, .loadN prE prX]

/-- One chord. -/
def prBody : Stmt :=
  block prAdrL ;; block prEndL ;; callOff (sw 21) prE prH pE2 pH2 K0 prO ;;
    .ifLtN K0 prO .skip (.ifLtN K0 (prO + 1) .skip (block [.addN oPar prI K1])) ;;
      block [.addN prI prI K1]

/-- **The parent scan.** -/
def parScan : Stmt := block prInitL ;; .whileLtN prI prK prBody

/-- The invariant of the scan. -/
def PrInv (P : Polygon) (J : Merge.Junction) (N : NF) (c d : Config) : Prop :=
  EFr ParR c d ∧ d.nreg prK = N.nChords ∧ d.nreg prB = c.nmem (c.nreg (sw 4) + 3) ∧
  d.nreg prI ≤ N.nChords ∧ d.nreg oPar ≤ d.nreg prI ∧
  (0 < d.nreg oPar → J.right.model.key P.sheared (endPos N (d.nreg oPar - 1)
      (1 - c.nreg oB)) = J.right.model.key P.sheared ⟨c.nreg pE2, c.nreg pH2⟩) ∧
  (d.nreg oPar = 0 → ∀ i, i < d.nreg prI → J.right.model.key P.sheared
      (endPos N i (1 - c.nreg oB)) ≠ J.right.model.key P.sheared ⟨c.nreg pE2, c.nreg pH2⟩)

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c d : Config} {J : Merge.Junction} {N₁ N₂ : NF}

/-! ## Blocks -/

section
variable (hI : IInv W c₀ d)
include hI

theorem prAdr_irs (hW : d.nreg prB + 5 * d.nreg prI ≤ W) :
    IRS P W c₀ (block prAdrL) d 5 (fun d' => d'.nreg prX = d.nreg prB + 5 * d.nreg prI ∧
      keeps d' d [prX] ∧ d'.nmem = d.nmem) := by
  refine (IRS.block prAdrL hI ?_).mono le_rfl ?_
  · simp [prAdrL, okB, okI, regI, upd, prX, prB, prI, sw, IScr]
    grind
  · rintro d' rfl
    simp [prAdrL, regB, regI, upd, prX, prB, prI, sw]
    grind

theorem prEnd_irs (hK1 : d.nreg K1 = 1) (hK2 : d.nreg K2 = 2)
    (hW : d.nreg prX + 2 ≤ W) (hh : d.nmem (d.nreg prX) + 1 ≤ W) :
    IRS P W c₀ (block prEndL) d 5 (fun d' => d'.nreg prH = d.nmem (d.nreg prX) + 1 ∧
      d'.nreg prE = d.nmem (d.nreg prX + 2 - d.nreg oB) ∧
      keeps d' d [prX, prH, prE] ∧ d'.nmem = d.nmem) := by
  simp only [prX, K1, K2, sw, Nat.reduceAdd] at hK1 hK2 hW hh
  refine (IRS.block prEndL hI ?_).mono le_rfl ?_
  · simp [prEndL, okB, okI, regI, upd, prX, prH, prE, oB, K1, K2, sw, IScr, hK1, hK2]
    omega
  · rintro d' rfl
    simp [prEndL, regB, regI, upd, prX, prH, prE, oB, K1, K2, sw, hK1, hK2]
    grind

end

/-! ## One chord -/

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
  (hpe : c.nreg pE2 < J.right.model.W.n)
  (hpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg pE2, c.nreg pH2⟩)
  (hp6 : c.nreg pH2 = 0 → 6 ≤ c.nreg pE2) (hoB : c.nreg oB ≤ 1)
include E hI hpe hpp hp6 hoB

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
theorem prBody_irs
    (hId : IInv W c₀ d) (hv : PrInv P J N₂ c d) (hlt : d.nreg prI < d.nreg prK)
    (hroom : d.nreg ALLOC + 11030 ≤ W) :
    IRS P W c₀ prBody d 11030 (fun d' => PrInv P J N₂ c d' ∧
      N₂.nChords - d'.nreg prI < N₂.nChords - d.nreg prI) := by
  obtain ⟨fr, hK, hB, hIK, hPI, hpos, hneg⟩ := hv
  set i := d.nreg prI with hi
  rw [hK] at hlt
  have kp : agreesOn r d c, ¬ ParR r → 240000 ≤ r ∧ r < 250000 :=
    fun r h1 h2 => fr.kkeep h1 h2
  have eB : d.nreg oB = c.nreg oB := by grind
  have hNW := E.nw₂' hI
  obtain ⟨-, hb2, -⟩ := Restore.nf_bounds hNW
  obtain ⟨r0, r1, r2, -⟩ := hNW.holds.2.2.2.2.2.1 i hlt
  have hb2i := hb2 i hlt
  have hAW := hI.hw.1 ALLOC
  have hhn := (regOf_spec E.hNF₂).2.2.2.2.2.1 i hlt
  have_hQn
  have hPn : P.n ≤ W := by have := E.hWh; grind
  have hmem := fr.2.2
  set Xa := c.nmem (c.nreg (sw 4) + 3) + 5 * i with hXa
  -- 1. the address
  refine IRS.seq (K₂ := 11025) (auto prAdr_irs) ?_
  rintro d₁ hI₁ hA₁ hA₁' ⟨a1, a2, a3⟩
  rw [hB] at a1
  have hK₁ := E.hK.fix hI₁
  have m1 : sameBelow (c.nreg ALLOC) d₁.nmem c.nmem := by grind
  -- 2. the end
  refine IRS.seq (K₂ := 11020) (auto prEnd_irs hI₁ hK₁.2.1 hK₁.2.2.2.2.2.1) ?_
  rintro d₂ hI₂ hA₂ hA₂' ⟨b1, b2, b3, b4⟩
  have eB₁ : d₁.nreg oB = c.nreg oB := by grind
  rwd [a1, m1, r0] at b1
  rw [a1, eB₁] at b2
  have hs : (⟨d₂.nreg prE, d₂.nreg prH⟩ : WPos) = endPos N₂ i (1 - c.nreg oB) := by
    rw [b1, b2]
    unfold endPos
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hoB with h0 | h1
    · grind [CRec.rpos]
    · rwd [h1, ite_eq_left, show Xa + 2 - 1 = Xa + 1 by omega, m1, r1]; rfl
  have hA := E.hNF₂.2.2.1 i hlt
  have hpE : J.right.model.ProperPos P.sheared P.n ⟨d₂.nreg prE, d₂.nreg prH⟩ := by
    rw [hs]; unfold endPos; split_ifs
    · exact ⟨hA.1.2.1, hA.1.2.2.1, by grind [CRec.lpos]⟩
    · exact ⟨hA.2.2.1, hA.2.2.2.1, by grind [CRec.rpos]⟩
  have hH0 : d₂.nreg prH ≠ 0 := by omega
  have k2 : keeps d₂ d [prX, prH, prE] := by grind
  have eE2₂ : d₂.nreg pE2 = c.nreg pE2 := auto (k2 _ (by grind)
    (by grind) (by grind)).trans
  have eH2₂ : d₂.nreg pH2 = c.nreg pH2 := auto (k2 _ (by grind)
    (by grind) (by grind)).trans
  have hK₂ := E.hK.fix hI₂
  have hn0 : 0 < J.right.model.W.n := by omega
  -- 3. the comparison
  refine IRS.seq (K₂ := 12) (auto callOff_irs hI₂ (E.ctx2' hI₂)
    _
    _ (by
      have : (⟨d₂.nreg prE, d₂.nreg prH⟩ : WPos).edge = (endPos N₂ i (1 - c.nreg oB)).edge := by
        grind
      simp only at this
      rw [this]; unfold endPos; split_ifs
      · exact hA.1.1
      · exact hA.2.1) _
    (by rw [hK₂.1]; omega)) ?_
  rintro d₃ hI₃ hA₃ hA₃' ⟨o1, o2, k₃, ha₃, hm₃⟩
  rw [show ((d₂.nreg K0 : ℕ) : ℝ) = 0 by rw [hK₂.1]; simp, Restore.off_zero (Restore.key_nonneg hpE), Restore.off_zero (Restore.key_nonneg
    (by rw [eE2₂, eH2₂]; omega)), hs, eE2₂, eH2₂] at o1 o2
  set kE' := J.right.model.key P.sheared (endPos N₂ i (1 - c.nreg oB)) with hkE'
  set kP := J.right.model.key P.sheared ⟨c.nreg pE2, c.nreg pH2⟩ with hkP
  have k3 : agreesOn q d₃ d, (q = oPar ∨ q = prI ∨ q = prK ∨ q = prB ∨ q = K0 ∨ q = K1) := by
    intro q hq
    have hq' : q = 244064 ∨ q = 244068 ∨ q = 244069 ∨ q = 244070 ∨ q = 240610 ∨ q = 240611 := by
      grind
    rw [k₃ q (not_oracle_sw (by omega) (by omega)) (by unfold prO sw; omega)
      (by unfold prO sw; omega) (by unfold ALLOC; omega)]
    exact k2 q (by unfold prX sw; omega) (by unfold prH sw; omega) (by unfold prE sw; omega)
  have frd3 : EFr ParR d d₃ := by
    refine ⟨fun r hb hr hra => ?_, by omega, fun a ha => ?_⟩
    · have h1 : r ≠ prX := by grind
      have h2 : r ≠ prH := by grind
      have h3 : r ≠ prE := by grind
      grind
    · rw [hm₃ a (lt_of_lt_of_le ha (hA₁.trans hA₂)), b4, a3]
  have hK₃ := E.hK.fix hI₃
  have eI3 : d₃.nreg prI = i := by grind
  have eP3 : d₃.nreg oPar = d.nreg oPar := by grind
  have hiW : i + 1 ≤ W := by
    omega
  -- the final increment
  have incr : ∀ d₄ : Config, IInv W c₀ d₄ → EFr ParR d d₄ → d₄.nreg prI = i →
      d₄.nreg K1 = 1 → d₄.nreg prK = N₂.nChords → d₄.nreg prB = c.nmem (c.nreg (sw 4) + 3) →
      d₄.nreg oPar ≤ i + 1 →
      (0 < d₄.nreg oPar → J.right.model.key P.sheared (endPos N₂ (d₄.nreg oPar - 1)
        (1 - c.nreg oB)) = kP) →
      (d₄.nreg oPar = 0 → ∀ i', i' < i + 1 → J.right.model.key P.sheared
        (endPos N₂ i' (1 - c.nreg oB)) ≠ kP) →
      IRS P W c₀ (block [.addN prI prI K1]) d₄ 1 (fun d' => PrInv P J N₂ c d' ∧
        N₂.nChords - d'.nreg prI < N₂.nChords - i) := by
    intro d₄ hI₄ fr4 eI eK1 eK eB4 hP1 hP2 hP3
    refine (IRS.block _ hI₄ (by
      simp only [okB, okI]
      grind)).mono le_rfl ?_
    rintro d' hd'
    have w1 : d'.nreg prI = i + 1 := by rw [hd']; simp [regB, regI, eI, eK1]
    have w2 : keeps d' d₄ [prI] := fun r hr => by
      rw_hd
    have eP : d'.nreg oPar = d₄.nreg oPar := auto w2
    refine ⟨⟨fr.trans (fr4.trans ⟨by grind,
        by rwd [w2], fun a _ => by rw [hd']⟩), by grind,
      by grind, by omega, by omega,
      by grind, by grind⟩,
      by omega⟩
  have k01 := hK₃.1
  by_cases h1 : d₃.nreg K0 < d₃.nreg prO
  · -- the end is before the position
    have h1' := h1
    rw [k01] at h1'
    have hlt' := o1.2.1 (by have := o1.1; omega)
    refine (IRS.seq (K₁ := 0 + 2) (K₂ := 1) (IRS.ifT h1 (IRS.skip hI₃ rfl)) ?_).mono (by norm_num)
      fun _ h => h
    rintro d₄ hI₄ - - rfl
    exact auto incr d₃ hI₃ frd3 eI3 hK₃.2.1
  · have h1' := h1
    rw [k01] at h1'
    have hnlt : ¬ kE' < kP := fun h => by have := o1.2.2 h; omega
    by_cases h2 : d₃.nreg K0 < d₃.nreg (prO + 1)
    · have h2' := h2
      rw [k01] at h2'
      have hgt := o2.2.1 (by have := o2.1; omega)
      refine (IRS.seq (K₁ := 0 + 2 + 2) (K₂ := 1) (IRS.ifF h1
        (IRS.ifT h2 (IRS.skip hI₃ rfl))) ?_).mono (by norm_num) fun _ h => h
      rintro d₄ hI₄ - - rfl
      exact auto incr d₃ hI₃ frd3 eI3 hK₃.2.1
    · have h2' := h2
      rw [k01] at h2'
      have hngt : ¬ kP < kE' := fun h => by have := o2.2.2 h; omega
      have heq : kE' = kP := by grind
      refine (IRS.seq (K₁ := 1 + 2 + 2) (K₂ := 1) (IRS.ifF h1
        (IRS.ifF h2 (IRS.block [.addN oPar prI K1] hI₃ (by
          exact ⟨⟨auto iscr_sw', by rw [eI3, hK₃.2.1]; omega⟩, trivial⟩)))) ?_).mono (by norm_num)
        fun _ h => h
      rintro d₄ hI₄ - - hd₄
      have w1 : d₄.nreg oPar = i + 1 := by rw [hd₄]; simp [regB, regI, eI3, hK₃.2.1]
      have w2 : keeps d₄ d₃ [oPar] := fun r hr => by
        rw [hd₄]; simp [regB, regI, upd, hr]
      exact auto incr d₄ hI₄ (frd3.trans ⟨fun r _ hr _ => auto w2 r,
          by rw [w2 ALLOC (by unfold ALLOC oPar sw; omega)], fun a _ => by rw [hd₄]⟩) (by rw [w2 _ (by unfold prI oPar sw; omega), eI3])
        (by rw [w2 _ (by unfold K1 oPar sw; omega), hK₃.2.1])
        _
        (by rw [w2 _ (by unfold prB oPar sw; omega), k3 _ (by simp)]; omega)
        _ fun _ => by rw [w1, Nat.add_sub_cancel]; omega

/-! ## The scan -/

theorem parScan_irs
    (hroom : c.nreg ALLOC + 11040 * (N₂.nChords + 1) ≤ W) :
    IRS P W c₀ parScan c (11040 * (N₂.nChords + 1)) (ParOut P J N₂ c) := by
  have hNW := E.nw₂' hI
  obtain ⟨hb0, -⟩ := Restore.nf_bounds hNW
  have hAW := hI.hw.1 ALLOC
  unfold parScan
  have k3 := (E.hK.fix hI).2.2.2.2.2.2
  refine (IRS.seq (K₁ := 5) (K₂ := 11032 * N₂.nChords + 2) (IRS.block prInitL hI (by
    simp only [sw, K3, Nat.reduceAdd] at k3 hb0 hAW
    simp [prInitL, okB, okI, regI, upd, oPar, prI, prK, prB, K3, sw, IScr, k3]
    omega)) ?_).mono (by omega) fun _ h => h
  rintro d hId hA hA' hd
  have v0 : d.nreg oPar = 0 := by rw [hd]; simp [prInitL, regB, regI, upd, oPar, prI, prK, prB, sw]
  have vI : d.nreg prI = 0 := by rw [hd]; simp [prInitL, regB, regI, upd, oPar, prI, prK, prB, sw]
  have vK : d.nreg prK = N₂.nChords := by
    rw [hd]; exact hNW.holds.1
  refine (auto IRS.while (PrInv P J N₂ c) (fun d => N₂.nChords - d.nreg prI) 11030
    (fun d hv h => by have := hv.2.1; omega)
    (fun d hId hv hlt hroom => auto prBody_irs) hId ⟨by
        rw [hd]
        refine ⟨fun r _ hr _ => regB_other _ _ _ fun i hi h => hr ?_, ?_, by grind⟩
        · simp only [prInitL, List.mem_cons, List.not_mem_nil, or_false] at hi
          grind [dstI]
        · exact (regB_other _ _ _ (by grind [dstI, prInitL])).ge, vK, by
        rw [hd]; simp [prInitL, regB, regI, upd, oPar, prI, prK, prB, K3, sw]
        grind, by grind⟩).mono (by omega) ?_
  grind [PrInv, EFr, ParOut]

end

/-- **Task P: the parent scan.** -/
theorem parTask : ParTask :=
  ⟨parScan, 11040, by grind [parScan_irs]⟩
