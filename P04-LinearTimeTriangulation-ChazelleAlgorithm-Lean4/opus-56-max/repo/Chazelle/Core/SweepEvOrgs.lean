module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvTasks3
public import Chazelle.Core.GranSize
public import Chazelle.Core.RestoreTRead

/-!
# The sweep (WP-D), stage 3: the origin enumeration (task E), part 1

The per-origin statement `od` is abstract (`OdOK`: it maps `Inv O` to
`Inv (insert (2 oK + oS) O)`, keeps the registers `LR` other than `oK`, `oS` and `ER`, and the
auxiliary array), and `Inv` is stable under changes of the registers `LR` (`InvStab`).

* `odPair od`: both ends `oS = 0, 1` of the chord `uK` (`odPair_irs`);
* `regDo od`: both ends of every chord of the region `uR` of `N₂` (`regDo_irs`).

All loop registers are in `sw 2460 … 2479` (`LR`): `uK … uT`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo WalkEmbed SweepRam

@[expose] public section

/-! ## Registers -/

variable {r Kod k : ℕ} {Inv : Set ℕ → Config → Prop} {l : List Instr} {O : Set ℕ} {od : Stmt}

/-- The chord, the region, an address, the stop index, the list length, the list offset, the
list area, the list index. -/
def uK : ℕ := sw 2460
def uR : ℕ := sw 2461
def uA : ℕ := sw 2462
def uI : ℕ := sw 2463
def uLen : ℕ := sw 2464
def uOff : ℕ := sw 2465
def uR7 : ℕ := sw 2466
def uT : ℕ := sw 2467
def uY : ℕ := sw 2468

attribute [grind =] uK uR uA uI uLen uOff uR7 uT uY

/-! ## The abstract per-origin statement -/

/-- The contract of the per-origin statement (as in `OrgsTask`). -/
def OdOK (P : Polygon) (W : ℕ) (c₀ : Config) (N₂ : NF) (od : Stmt) (Kod : ℕ)
    (Inv : Set ℕ → Config → Prop) : Prop :=
  ∀ (O : Set ℕ) (c : Config), IInv W c₀ c → Inv O c → c.nreg oK < N₂.nChords →
    c.nreg oS ≤ 1 → c.nreg ALLOC + Kod ≤ W →
    IRS P W c₀ od c Kod fun c' => Inv (insert (2 * c.nreg oK + c.nreg oS) O) c' ∧
      (agreesOn r c' c, (LR r ∧ r ≠ oK ∧ r ≠ oS) ∨ ER r) ∧
      (∀ x, c.nreg aB ≤ x → x < c.nreg aB + 5 * c.nreg sC → c'.nmem x = c.nmem x)

/-- The stability of the invariant under changes of the loop registers (as in `OrgsTask`). -/
def InvStab (Inv : Set ℕ → Config → Prop) : Prop :=
  ∀ (O : Set ℕ) (c c' : Config), Inv O c → (agreesOn r c' c, ¬ LR r) →
    c'.nmem = c.nmem → c'.rmem = c.rmem → c'.rreg = c.rreg → c'.output = c.output → Inv O c'

/-- The auxiliary array of `c` is unchanged in `c'`. -/
def AuxKeep (c c' : Config) : Prop :=
  ∀ x, c.nreg aB ≤ x → x < c.nreg aB + 5 * c.nreg sC → c'.nmem x = c.nmem x

/-- The two endpoint queries of chord `k`. -/
def pairS (k : ℕ) : Set ℕ := {j | ∃ s, s ≤ 1 ∧ j = 2 * k + s}

theorem er_not_lr (h : ER r) : ¬ LR r := by
  grind

/-- A block writing only loop registers keeps the invariant. -/
theorem inv_blk (hst : InvStab Inv)
    (hl : ∀ i ∈ l, LR (dstI i)) {c : Config} (h : Inv O c) :
    Inv O { c with nreg := regB c.nmem l c.nreg } :=
  hst O c _ h (fun _r hr => auto regB_other) rfl rfl rfl rfl

/-- A block writing only loop registers keeps the read registers. -/
theorem er_blk (hl : ∀ i ∈ l, LR (dstI i)) {m f : ℕ → ℕ} (hr : ER r) :
    regB m l f r = f r :=
  auto regB_other

theorem auxKeep_trans {c c₁ c₂ : Config} (h₁ : AuxKeep c c₁) (hr : agreesOn r c₁ c, ER r)
    (h₂ : AuxKeep c₁ c₂) : AuxKeep c c₂ := fun x hx1 hx2 => by
  rw [auto h₂ x, h₁ x hx1 hx2]

/-! ## Both ends of one chord -/

def uPre0 : List Instr := [.copyN oK uK, .copyN oS K0]
def uPre1 : List Instr := [.copyN oK uK, .copyN oS K1]

/-- **Both ends of the chord `uK`.** -/
def odPair (od : Stmt) : Stmt := block uPre0 ;; od ;; block uPre1 ;; od

theorem uPre0_lr : ∀ i ∈ uPre0, LR (dstI i) := by
  simp [uPre0, dstI, LR]

theorem uPre1_lr : ∀ i ∈ uPre1, LR (dstI i) := by
  simp [uPre1, dstI, LR]

theorem pair_union (O : Set ℕ) (k : ℕ) :
    insert (2 * k + 1) (insert (2 * k + 0) O) = O ∪ pairS k := by
  ext j
  simp only [mem_insert_iff, mem_union, pairS, mem_ofPred_eq]
  constructor
  · rintro (h | h | h)
    · exact Or.inr ⟨1, le_rfl, h⟩
    · exact Or.inr ⟨0, by omega, h⟩
    grind
  grind

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

/-- **Both ends of one chord.** -/
theorem odPair_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂)
 (hod : OdOK P W c₀ N₂ od Kod Inv) (hst : InvStab Inv)
    (hI : IInv W c₀ c) (hinv : Inv O c) (hk : c.nreg uK = k)
    (hkn : k < N₂.nChords) (hroom : c.nreg ALLOC + (2 * Kod + 4) ≤ W) :
    IRS P W c₀ (odPair od) c (2 * Kod + 4) (fun c' => Inv (O ∪ pairS k) c' ∧
      (agreesOn r c' c, ER r ∨ (LR r ∧ r ≠ oK ∧ r ≠ oS)) ∧ AuxKeep c c') := by
  have_k0
  refine IRS.mono (K := 2 + (Kod + (2 + Kod))) (IRS.seq (IRS.block uPre0 hI ?_) ?_) (by omega)
    fun _ h => h
  · simp [uPre0, okB, okI, IScr, oK, oS, sw]
  rintro c₁ hI₁ hA1 hA1' hc1
  have r1 : c₁.nreg = regB c.nmem uPre0 c.nreg := by grind
  have_m1
  have v1k : c₁.nreg oK = k := by
    rw [r1]; simp [uPre0, regB, regI, upd, oK, oS, uK, sw] at hk ⊢; omega
  have v1s : c₁.nreg oS = 0 := by
    rw [r1]; simp [uPre0, regB, regI, upd, oK, oS, K0, sw] at k0 ⊢; omega
  have o1 : keeps c₁ c [oK, oS] := fun r h1 h2 => by
    rw [r1]
    exact regB_other _ _ _ (by grind [uPre0, dstI])
  have eA1 : c₁.nreg ALLOC = c.nreg ALLOC := auto o1
  refine IRS.seq (auto hod O _ hI₁ (by rw [hc1]; exact inv_blk hst uPre0_lr hinv)) ?_
  rw [v1k, v1s]
  rintro c₂ hI₂ hA2 hA2' ⟨inv2, keep2⟩
  have hk2 : c₂.nreg uK = k := by
    grind
  refine IRS.seq (IRS.block uPre1 hI₂ ?_) ?_
  · simp [uPre1, okB, okI, IScr, oK, oS, sw]
  rintro c₃ hI₃ hA3 hA3' hc3
  have r3 : c₃.nreg = regB c₂.nmem uPre1 c₂.nreg := by grind
  have m3 : c₃.nmem = c₂.nmem := by grind
  have v3k : c₃.nreg oK = k := by
    rw [r3]; simp [uPre1, regB, regI, upd, oK, oS, uK, sw] at hk2 ⊢; omega
  have v3s : c₃.nreg oS = 1 := by
    have := (E.hK.fix hI₂).2.1
    rw [r3]; simp [uPre1, regB, regI, upd, oK, oS, K1, sw] at this ⊢; omega
  have o3 : keeps c₃ c₂ [oK, oS] := fun r h1 h2 => by
    rw [r3]
    exact regB_other _ _ _ fun i hi he => by
      simp only [uPre1, List.mem_cons, List.not_mem_nil, or_false] at hi
      grind [dstI]
  have eA3 : c₃.nreg ALLOC = c₂.nreg ALLOC := auto o3
  refine (auto hod _ _ hI₃ (by rw [hc3]; exact inv_blk hst uPre1_lr inv2)).mono le_rfl ?_
  grind [pair_union, AuxKeep]

/-! ## The chords of one region -/

/-- The head of a region: its chord count `uLen`, list offset `uOff`, list area `uR7`; `uT = 0`. -/
def regHead : List Instr :=
  [.addN uA (sw 4) K5, .loadN uA uA, .addN uA uA uR, .addN uA uA uR, .addN uA uA uR,
    .addN uA uA uR, .addN uA uA uR, .addN uY uA K2, .loadN uLen uY, .addN uY uA K3,
    .loadN uOff uY, .addN uY (sw 4) K6, .addN uY uY K1, .loadN uR7 uY, .constN uT 0]

/-- Read the chord at place `uT` of the list. -/
def regBody0 : List Instr := [.addN uA uR7 uOff, .addN uA uA uT, .loadN uK uA]

def uInc : List Instr := [.addN uT uT K1]

/-- One chord of the region. -/
def regBody (od : Stmt) : Stmt := block regBody0 ;; odPair od ;; block uInc

/-- **Both ends of every chord of the region `uR`** of `N₂`. -/
def regDo (od : Stmt) : Stmt := block regHead ;; .whileLtN uT uLen (regBody od)

/-- The cost of a region. -/
def regK (Kod D : ℕ) : ℕ := (2 * Kod + 10) * D + 17

attribute [grind =] regK

theorem regHead_lr : ∀ i ∈ regHead, LR (dstI i) := by
  simp [regHead, dstI, LR, uA, uY, uLen, uOff, uR7, uT, oK, oS, sw]

theorem regBody0_lr : ∀ i ∈ regBody0, LR (dstI i) := by
  simp [regBody0, dstI, LR, uA, uK, oK, oS, sw]

theorem uInc_lr : ∀ i ∈ uInc, LR (dstI i) := by
  simp [uInc, dstI, LR, uT, oK, oS, sw]

section
variable (m f : ℕ → ℕ) (k5 : f K5 = 5) (k2 : f K2 = 2) (k3 : f K3 = 3) (k6 : f K6 = 6)
  (k1 : f K1 = 1)
include k5 k2 k3 k6 k1

theorem regHead_val :
    regB m regHead f uLen = m (m (f (sw 4) + 5) + 5 * f uR + 2) ∧
    regB m regHead f uOff = m (m (f (sw 4) + 5) + 5 * f uR + 3) ∧
    regB m regHead f uR7 = m (f (sw 4) + 7) ∧ regB m regHead f uT = 0 := by
  simp only [K5, K2, K3, K6, K1, sw] at k5 k2 k3 k6 k1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [regHead, regB, regI, upd, uA, uY, uLen, uOff, uR7, uT, uR, K5, K2, K3, K6, K1, sw,
      k5, k2, k3, k6, k1] <;> ring_nf

theorem regHead_ok
    (hb1 : f (sw 4) + 7 ≤ W)
    (hb2 : m (f (sw 4) + 5) + 5 * f uR + 3 ≤ W) : okB W m regHead f := by
  simp only [K5, K2, K3, K6, K1, sw, uR, Nat.reduceAdd] at k5 k2 k3 k6 k1 hb1 hb2
  simp [regHead, okB, okI, regI, upd, uA, uY, uLen, uOff, uR7, uT, uR, K5, K2, K3, K6, K1, sw,
    k5, k2, k3, k6, k1, IScr]
  omega

end

section
variable (m f : ℕ → ℕ)

theorem regBody0_val :
    regB m regBody0 f uK = m (f uR7 + f uOff + f uT) := by
  simp [regBody0, regB, regI, upd, uA, uK, uR7, uOff, uT, sw]

theorem regBody0_ok (hb : f uR7 + f uOff + f uT ≤ W) : okB W m regBody0 f := by
  simp [regBody0, okB, okI, regI, upd, uA, uK, uR7, uOff, uT, sw, IScr]
  grind

end

/-- The chords of a region as positions of its list. -/
theorem regO_eq (N : NF) (r : ℕ) : regO N r =
    {j | ∃ t, t < (N.region r).chords.length ∧ j ∈ pairS ((N.region r).chords.getD t 0)} := by
  ext j
  simp only [regO, pairS, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hk
    exact ⟨t, ht, s, hs, by grind⟩
  · rintro ⟨t, ht, s, hs, rfl⟩
    exact ⟨_, by grind, s, hs, rfl⟩

theorem pre_succ (l : List ℕ) (t : ℕ) :
    {j | ∃ t', t' < t + 1 ∧ j ∈ pairS (l.getD t' 0)} =
      {j | ∃ t', t' < t ∧ j ∈ pairS (l.getD t' 0)} ∪ pairS (l.getD t 0) := by
  grind

set_option maxHeartbeats 4000000 in
/-- **Both ends of every chord of a region.** -/
theorem regDo_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂)
 (hod : OdOK P W c₀ N₂ od Kod Inv) (hst : InvStab Inv)
    (hI : IInv W c₀ c) (hinv : Inv O c) (hr : c.nreg uR = r)
    (hrn : r < N₂.nRegions) (hroom : c.nreg ALLOC + regK Kod (c₀.nreg (sw 6)) ≤ W) :
    IRS P W c₀ (regDo od) c (regK Kod (c₀.nreg (sw 6))) (fun c' => Inv (O ∪ regO N₂ r) c' ∧
      (agreesOn q c' c, ER q) ∧ AuxKeep c c') := by
  have hK := E.hK.fix hI
  obtain_k0
  set D := c₀.nreg (sw 6) with hD
  set B := c₀.nreg (sw 4) with hBd
  have hB : c.nreg (sw 4) = B := auto hI.hin
  have hNA : NFAt c₀.nmem B N₂ := E.hNW₂.holds
  obtain ⟨b1, -, -, b4, -, b6⟩ := Restore.nf_bounds E.hNW₂
  obtain ⟨-, -, -, reg, hRC, -, -, hRO, -⟩ := E.hNF₂
  have hlenD : (N₂.region r).chords.length ≤ D := Gran.chords_le E.hNF₂ hRC hRO E.hdeg₂ hrn
  set R5 := c₀.nmem (B + 5) with hR5
  set R7 := c₀.nmem (B + 7) with hR7
  set off := c₀.nmem (R5 + 5 * r + 3) with hoff
  set len := (N₂.region r).chords.length with hlen
  have hreg := hNA.2.2.2.2.2.2.2.1 r hrn
  have hlen0 : c₀.nmem (R5 + 5 * r + 2) = len := hreg.2.1
  have hb4 := b4 r hrn
  have hb6 : ∀ t, t < len → R7 + off + t < c₀.nreg ALLOC := b6 r hrn
  have_hA0
  have hm5 : c.nmem (B + 5) = R5 := auto hI.hm
  -- the head
  obtain ⟨vLen, vOff, vR7, vT⟩ := auto regHead_val c.nmem c.nreg
  rwd [hB, hm5, hr, hI.hm] at vLen vOff
  rwd [hB, hI.hm] at vR7
  rw [hlen0] at vLen
  refine IRS.mono (K := regHead.length + ((2 * Kod + 8 + 2) * len + 2))
    (IRS.seq (IRS.block regHead hI (by grind [regHead_ok])) ?_) ?_ (fun _ h => h)
  rotate_left
  · have : (2 * Kod + 8 + 2) * len ≤ (2 * Kod + 10) * D := Nat.mul_le_mul_left _ hlenD
    simp only [regHead, List.length_cons, List.length_nil, regK]; omega
  rintro c₁ hI₁ hA1 hA1' hc1
  have r1 : c₁.nreg = regB c.nmem regHead c.nreg := by grind
  have_m1
  have inv1 : Inv O c₁ := by rw [hc1]; exact inv_blk hst regHead_lr hinv
  have eA1 : c₁.nreg ALLOC = c.nreg ALLOC := by
    rw [r1]; exact regB_other _ _ _ (by grind [regHead_lr])
  -- the loop
  let S : ℕ → Set ℕ := fun t => {j | ∃ t', t' < t ∧ j ∈ pairS ((N₂.region r).chords.getD t' 0)}
  let I : Config → Prop := fun c' => Inv (O ∪ S (c'.nreg uT)) c' ∧ c'.nreg uT ≤ len ∧
    c'.nreg uLen = len ∧ c'.nreg uOff = off ∧ c'.nreg uR7 = R7 ∧
    (agreesOn q c' c, ER q) ∧ AuxKeep c c'
  have hI1 : I c₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun q h => by rw [r1]; exact er_blk regHead_lr h, fun x _ _ => by grind⟩
    · rw [r1, vT, show S 0 = ∅ by
          grind, Set.union_empty]; omega
    · rw [r1, vT]; omega
    · rw [r1, vLen]
    · rw [r1, vOff]
    · rw [r1, vR7]
  have hw := IRS.while (P := P) (a := uT) (b := uLen) (body := regBody od) I
    (fun c' => len - c'.nreg uT) (2 * Kod + 8)
    (by omega) ?_ hI₁ hI1 (by
      have : (2 * Kod + 8 + 2) * len ≤ (2 * Kod + 10) * D := Nat.mul_le_mul_left _ hlenD
      rw [eA1, r1, vT, Nat.sub_zero]; grind)
  · refine (hw.mono (by rw [r1, vT, Nat.sub_zero]) ?_)
    rintro c' ⟨⟨hinv', hle, hlen', -, -, he', hax'⟩, hnlt⟩
    rw [hlen'] at hnlt
    refine ⟨?_, he', hax'⟩
    rw [regO_eq]
    rw [show c'.nreg uT = len by omega] at hinv'
    omega
  -- the body
  intro c₂ hI₂ hc2 hlt hroom2
  obtain ⟨inv2, hle2, hlen2, hoff2, hR72, he2, hax2⟩ := hc2
  rw [hlen2] at hlt
  set t := c₂.nreg uT with ht
  have hbt := hb6 t hlt
  unfold regBody
  refine IRS.mono (K := regBody0.length + (2 * Kod + 4 + uInc.length)) ?_
    (by simp [regBody0, uInc]; omega) fun _ h => h
  refine IRS.seq
    (IRS.block regBody0 hI₂ (auto regBody0_ok)) ?_
  rintro c₃ hI₃ hA3 hA3' hc3
  have r3 : c₃.nreg = regB c₂.nmem regBody0 c₂.nreg := by grind
  have m3 : c₃.nmem = c₂.nmem := by grind
  have inv3 : Inv (O ∪ S t) c₃ := by rw [hc3]; exact inv_blk hst regBody0_lr inv2
  have o3 : agreesOn q c₃ c₂, ¬ LR q := fun q hq => by
    rw [r3]; exact regB_other _ _ _ fun i hi he => hq (he ▸ regBody0_lr i hi)
  have keepL3 : keeps c₃ c₂ [uA, uK] := fun q h1 h2 => by
    rw [r3]; exact regB_other _ _ _ fun i hi he => by
      simp only [regBody0, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      all_goals grind [dstI]
  have vK : c₃.nreg uK = (N₂.region r).chords.getD t 0 := by
    rw [r3, regBody0_val, hR72, hoff2, hI₂.hm _ hbt, (show ∀ t, t < len → c₀.nmem (R7 + off + t) = (N₂.region r).chords.getD t 0 by grind) t hlt]
  have hkn : (N₂.region r).chords.getD t 0 < N₂.nChords := (((hRO r hrn).1 _).1 (by grind)).1
  have nA : ALLOC ≠ uA ∧ ALLOC ≠ uK := by unfold ALLOC uA uK sw; omega
  have eA3 := keepL3 _ nA.1 nA.2
  have hl1 : uInc.length = 1 := rfl
  rw [show regBody0.length = 3 from rfl] at hA3'
  refine IRS.seq
    (auto odPair_irs) ?_
  rintro c₄ hI₄ hA4 hA4' ⟨inv4, keep4, aux4⟩
  have lr4 : agreesOn q c₄ c₂, q = uT ∨ q = uLen ∨ q = uOff ∨ q = uR7 := by
    intro q hq
    have hq' : LR q ∧ q ≠ oK ∧ q ≠ oS := by
      rcases hq with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
        simp [LR, uT, uLen, uOff, uR7, oK, oS, sw]
    rw [keep4 q (Or.inr hq'), keepL3 q (by rcases hq with rfl | rfl | rfl | rfl <;>
      grind) (by rcases hq with rfl | rfl | rfl | rfl <;>
      grind)]
  have k14 := (E.hK.fix hI₄).2.1
  have hT4 : c₄.nreg uT = t := by grind
  refine (IRS.block uInc hI₄ ?_).mono le_rfl ?_
  · simp only [uInc, okB, okI]
    grind
  rintro c' hc'
  have r' : c'.nreg = regB c₄.nmem uInc c₄.nreg := by grind
  have vT' : c'.nreg uT = t + 1 := by
    rw [r']; simp [uInc, regB, regI, upd_same]; omega
  have o' : keeps c' c₄ [uT] := fun q hq => by
    rw [r']; simp only [uInc, regB, regI]; grind
  refine ⟨⟨?_, by omega, ?_, ?_, ?_, fun q h => by
      grind [er_not_lr], ?_⟩, by omega⟩
  · rw [vT', show S (t + 1) = S t ∪ pairS ((N₂.region r).chords.getD t 0) from pre_succ _ t, ← Set.union_assoc, hc']; exact inv_blk hst uInc_lr inv4
  · grind
  · grind
  · grind
  · have := auxKeep_trans (fun x h1 h2 => by rw [m3]; exact hax2 x h1 h2) (fun q h => (o3 q (er_not_lr h)).trans (he2 q h)) aux4
    intro x h1 h2; rw [show c'.nmem = c₄.nmem by grind]; exact this x h1 h2
