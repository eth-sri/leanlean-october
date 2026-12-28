module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoBruteMath

/-!
# The sweep RAM (WP-D), answers: the arcs of the brute-force shot

`bLoop` copies the arcs of the normal form `N₁` (handle `sw 3`) to fresh memory at the allocator,
each end normalised (`normS` with the chain descriptor of `C₁` at `sw 20`): record `k` holds
`nArc (chainModel C₁) Q N₁ k`.  The base is left in `bBase`, the number of arcs in `bN`.

Registers: `bX … bT` (`sw 4001 … 4005`), the gather registers `gS … gE1`, `gO`, `gO + 1`
(`sw 1016 … 1021`, `put4`), the oracle bands (`normS`).
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam

@[expose] public section

variable {q j i B E : ℕ} {N : NF} {cS : Config} {C : Chain}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## Registers and code -/

def bX : ℕ := sw 4001
def bN : ℕ := sw 4002
def bA4 : ℕ := sw 4003
def bBase : ℕ := sw 4004
def bT : ℕ := sw 4005

/-- The registers the loop writes outside the oracle bands (besides the allocator). -/
def BSet (r : ℕ) : Prop := (sw 4001 ≤ r ∧ r ≤ sw 4005) ∨ (sw 1016 ≤ r ∧ r ≤ sw 1021)

/-- The head: the number of arcs, the base of the arc records, the output base, the counter. -/
def bHead : List Instr :=
  [.addN bX (sw 3) K1, .loadN bN bX, .addN bX (sw 3) K4, .loadN bA4 bX, .copyN bBase ALLOC,
    .constN bT 0]

/-- Read the ends of arc `bT`. -/
def bRead : List Instr :=
  [.addN bX bT bT, .addN bX bX bX, .addN bX bX bT, .addN bX bA4 bX, .addN bX bX K1, .loadN gS bX,
    .addN bX bX K1, .loadN gS1 bX, .addN bX bX K1, .loadN gE bX, .addN bX bX K1, .loadN gE1 bX]

/-- One arc: read, normalise both ends, store, advance. -/
def bArc : Stmt :=
  block bRead ;; normS (sw 20) gS gS1 gO ;; normS (sw 20) gE gE1 gO ;;
    put4 ;; block [.addN bT bT K1]

/-- **The loop** over the arcs. -/
def bLoop : Stmt := block bHead ;; .whileLtN bT bN bArc

/-- The cost of one arc. -/
def bArcK : ℕ := 22051

/-- The cost of the loop over `A` arcs. -/
def bLoopK (A : ℕ) : ℕ := 6 + ((bArcK + 2) * A + 2)

attribute [grind =] bX bN bA4 bBase bT BSet bArcK bLoopK

/-! ## The blocks -/

section
variable (m f : ℕ → ℕ)

theorem bRead_val (hk1 : f K1 = 1) :
    regB m bRead f gS = m (f bA4 + 5 * f bT + 1) ∧
    regB m bRead f gS1 = m (f bA4 + 5 * f bT + 2) ∧
    regB m bRead f gE = m (f bA4 + 5 * f bT + 3) ∧
    regB m bRead f gE1 = m (f bA4 + 5 * f bT + 4) := by
  simp only [bRead, regB, regI, upd, bX, bT, bA4, gS, gS1, gE, gE1, K1, sw]
  grind

theorem bRead_other (h : ¬ BSet q) : regB m bRead f q = f q :=
  regB_other m bRead f fun i hi => by
    simp only [bRead, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dstI] <;> intro he <;> subst he <;> apply h <;>
      simp [BSet, bX, gS, gS1, gE, gE1, sw]

theorem bRead_other' (h1 : q ≠ bX) (h2 : q ≠ gS) (h3 : q ≠ gS1)
    (h4 : q ≠ gE) (h5 : q ≠ gE1) : regB m bRead f q = f q :=
  regB_other m bRead f fun i hi => by
    simp only [bRead, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dstI] <;> intro h <;> subst h <;> simp_all

theorem bRead_ok (hk1 : f K1 = 1) (hb : f bA4 + 5 * f bT + 4 ≤ W) :
    okB W m bRead f := by
  simp only [bRead, okB, okI, regI, upd, bX, bT, bA4, gS, gS1, gE, gE1, K1, sw]
  grind

theorem bHead_val (hk1 : f K1 = 1) (hk4 : f K4 = 4) :
    regB m bHead f bN = m (f (sw 3) + 1) ∧ regB m bHead f bA4 = m (f (sw 3) + 4) ∧
    regB m bHead f bBase = f ALLOC ∧ regB m bHead f bT = 0 := by
  simp only [bHead, regB, regI, upd, bX, bN, bA4, bBase, bT, K1, K4, ALLOC, sw]
  grind

theorem bHead_other (h : ¬ BSet q) : regB m bHead f q = f q :=
  regB_other m bHead f (by grind [bHead, dstI])

theorem bHead_ok (hk1 : f K1 = 1) (hk4 : f K4 = 4) (hb : f (sw 3) + 4 ≤ W) :
    okB W m bHead f := by
  simp only [bHead, okB, okI, regI, upd, bX, bN, bA4, bBase, bT, K1, K4, ALLOC, sw]
  grind

end

/-! ## The invariant -/

/-- **The state of the loop** after `i` arcs (relative to the entry `cS`). -/
def BW (M : Model) (Q : Polygon) (N : NF) (cS c : Config) (i : ℕ) : Prop :=
  c.nreg bBase = cS.nreg ALLOC ∧ c.nreg bT = i ∧ i ≤ N.arcs.length ∧
    c.nreg bN = N.arcs.length ∧ c.nreg bA4 = cS.nmem (cS.nreg (sw 3) + 4) ∧
    c.nreg ALLOC = cS.nreg ALLOC + 4 * i ∧
    (∀ k, k < i → ShotList.arcAt c.nmem (cS.nreg ALLOC) k = nArc M Q N k) ∧
    sameBelow (cS.nreg ALLOC) c.nmem cS.nmem ∧
    (agreesOn r c cS, bandOf r ∉ oracleBands → ¬ BSet r → r ≠ ALLOC)

theorem bset_sw20 : ¬ BSet (sw 20) := by grind

theorem nob_sw (h : j < 10000) : bandOf (sw j) ∉ oracleBands :=
  not_oracle_sw (by grind) (by grind)

/-- The chain context survives the loop. -/
theorem BW.ctx {M : Model} {Q : Polygon}
    (h : BW M Q N cS c i) (hctx : ChainCtx P W cS (sw 20) C) : ChainCtx P W c (sw 20) C :=
  hctx.transport (auto h.2.2.2.2.2.2.2.2 _ (nob_sw (by norm_num))) h.2.2.2.2.2.2.2.1 (by rw [h.2.2.2.2.2.1]; omega)

section
variable (hI : IInv W c₀ c) (hK : Consts c₀)
include hI hK

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **One arc of the loop.** -/
theorem bArc_irs
    (hctx : ChainCtx P W cS (sw 20) C)
    (hP : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
    (hNW : NFWithin cS.nmem B E N) (hB : cS.nreg (sw 3) = B) (hE : E ≤ cS.nreg ALLOC)
    (hin : BW C.model P.sheared N cS c i) (hi : i < N.arcs.length)
    (hroom : c.nreg ALLOC + bArcK ≤ W) :
    IRS P W c₀ bArc c bArcK (fun c' => BW C.model P.sheared N cS c' (i + 1)) := by
  have hK₀ := hK.fix hI
  have hctxc := hin.ctx hctx
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := hin
  have hNWc : NFWithin c.nmem B E N := hNW.transport (by grind)
  obtain ⟨b1, -, b3, -⟩ := Restore.nf_bounds hNWc
  have vA4 : c.nreg bA4 = c.nmem (B + 4) := by grind
  have harec := hNWc.holds.2.2.2.2.2.2.1 i hi
  have hab := b3 i hi
  obtain ⟨⟨hps, hse, hsy⟩, ⟨hpe, hee, hey⟩⟩ := auto arc_end_facts
  have hAW := hI.hw.1 ALLOC
  -- the read block
  refine IRS.mono (K := bRead.length + (11015 + (11015 + (8 + 1)))) (IRS.seq
    (IRS.block bRead hI (auto bRead_ok _ _ hK₀.2.1)) ?_) (by simp [bRead, bArcK]) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  set c₁ := { c with nreg := regB c.nmem bRead c.nreg } with hc₁
  obtain ⟨r1s, r1s1, r1e, r1e1⟩ := bRead_val c.nmem c.nreg hK₀.2.1
  rw [vA4, w2] at r1s r1s1 r1e r1e1
  have v1s : c₁.nreg gS = (N.arc i).s.edge := by grind
  have v1s1 : c₁.nreg gS1 = (N.arc i).s.hgt := by grind
  have k1 : agreesOn q c₁ c, ¬ BSet q := fun q hq => auto bRead_other
  have_hA1
  have hctx₁ :=
    auto hctxc.transport (k1 _ bset_sw20) _ hA1.ge
  -- normalise the start
  refine IRS.seq (auto normS_exact (auto normS_irs hI₁
    (hK.fix hI₁) hctx₁ _
    ⟨by grind, by grind, by grind,
      by grind, by grind, by grind,
      by grind⟩
    _ (by rw [v1s, v1s1]; omega) (by
      rw [v1s, v1s1]; omega))) ?_
  rintro c₂ hI₂ - - ⟨⟨n2s, n2s1, k2, -⟩, hA2, hm2⟩
  have_nb
  have hctx₂ := auto hctx₁.transport
    (auto k2 (sw 20))
    _ hA2.ge
  have v2e : c₂.nreg gE = (N.arc i).e.edge := by
    rwd [k2, show c₁.nreg gE = (N.arc i).e.edge by grind]
  have v2e1 : c₂.nreg gE1 = (N.arc i).e.hgt := by
    rwd [k2, show c₁.nreg gE1 = (N.arc i).e.hgt by grind]
  -- normalise the end
  refine IRS.seq (auto normS_exact (auto normS_irs hI₂
    (hK.fix hI₂) hctx₂ _
    ⟨by grind, by grind, by grind,
      by grind, by grind, by grind,
      by grind⟩
    _ (by rw [v2e, v2e1]; omega) (by
      rw [v2e, v2e1]; omega))) ?_
  rintro c₃ hI₃ - - ⟨⟨n3e, n3e1, k3, -⟩, hA3⟩
  have ns : (⟨c₃.nreg gS, c₃.nreg gS1⟩ : WPos) =
      C.model.normOf P.sheared (N.arc i).s := by
    rwd [k3, k3, n2s1, n2s, v1s, v1s1]
    unfold nhgt
    have := (Restore.normOf_facts hps).2.1
    rcases hn : C.model.normOf P.sheared (N.arc i).s with ⟨e'⟩
    grind
  have ne' : (⟨c₃.nreg gE, c₃.nreg gE1⟩ : WPos) =
      C.model.normOf P.sheared (N.arc i).e := by
    rw [n3e1, n3e, v2e, v2e1]
    unfold nhgt
    have := (Restore.normOf_facts hpe).2.1
    rcases hn : C.model.normOf P.sheared (N.arc i).e with ⟨e'⟩
    grind
  refine IRS.seq (auto put4_irs hI₃ (hK.fix hI₃)) ?_
  rintro c₄ hI₄ - - ⟨hA4, k4, hm4, -⟩
  -- the frame from `c` to `c₄`
  have k14 : agreesOn q c₄ c, bandOf q ∉ oracleBands → q ≠ bX → q ≠ gS → q ≠ gS1 → q ≠ gE → q ≠ gE1 →
      q ≠ gO → q ≠ gO + 1 → q ≠ ALLOC := by
    grind [bRead_other']
  have hA4' : c₄.nreg ALLOC = c.nreg ALLOC + 4 := by omega
  have k4T : c₄.nreg bT = i := by
    rwd [k14, w2]
  have hK1₄ := (hK.fix hI₄).2.1
  refine (IRS.block _ hI₄ (by
      have e1 : c₄.nreg 240611 = 1 := hK1₄
      have e3 : c₄.nreg 244005 = i := k4T
      simp only [okB, okI, bT, K1, sw]
      grind)).mono (by simp) ?_
  rintro c₅ rfl
  have r5 : ∀ q, q ≠ bT → regB c₄.nmem [.addN bT bT K1] c₄.nreg q = c₄.nreg q := fun q h1 =>
    regB_other _ _ _ fun i hi => by
      grind [dstI]
  have v5T : regB c₄.nmem [.addN bT bT K1] c₄.nreg bT = i + 1 := by
    simp only [regB, regI, upd, bT, K1, sw]
    grind
  have kk : ∀ q, bandOf q ∉ oracleBands → q ≠ bT → q ≠ bX → q ≠ gS → q ≠ gS1 → q ≠ gE →
      q ≠ gE1 → q ≠ gO → q ≠ gO + 1 → q ≠ ALLOC →
      regB c₄.nmem [.addN bT bT K1] c₄.nreg q = c.nreg q :=
    by grind
  have kreg : ∀ q, (q = bBase ∨ q = bN ∨ q = bA4) →
      regB c₄.nmem [.addN bT bT K1] c₄.nreg q = c.nreg q := by
    intro q hq
    rcases hq with rfl | rfl | rfl <;>
      exact auto kk _ (nb _ (by norm_num))
  have hA5 : regB c₄.nmem [.addN bT bT K1] c₄.nreg ALLOC = c.nreg ALLOC + 4 := by
    grind
  have hmem5 : c₄.nmem = mem4 c.nmem (cS.nreg ALLOC + 4 * i) (c₃.nreg gS) (c₃.nreg gS1)
      (c₃.nreg gE) (c₃.nreg gE1) := by rw [hm4, show c₃.nmem = c.nmem by grind, show c₃.nreg ALLOC = c.nreg ALLOC by omega, w6]
  refine ⟨?_, v5T, hi, ?_, ?_, ?_, fun k hk => ?_, fun a' ha' => ?_, fun q hq hb hqa => ?_⟩
  · show regB _ _ _ bBase = _; rw [kreg _ (Or.inl rfl), w1]
  · show regB _ _ _ bN = _; rw [kreg _ (Or.inr (Or.inl rfl)), w4]
  · show regB _ _ _ bA4 = _; rw [kreg _ (Or.inr (Or.inr rfl)), w5]
  · show regB _ _ _ ALLOC = _; rw [hA5, w6]; ring
  · rw [hmem5]
    unfold mem4
    rcases Nat.lt_or_ge k i with hl | hg
    · rw [Restore.arcAt_upd4 hl, w7 k hl]
    · have hk' : k = i := by omega
      subst hk'
      rw [Restore.arcAt_upd4_new]
      unfold nArc
      rw [← ns, ← ne']
  · rw [hmem5]
    unfold mem4
    simp only [upd]
    rwd [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right, w8 a' ha']
  · show regB _ _ _ q = _
    rw [(show ∀ q, bandOf q ∉ oracleBands → ¬ BSet q → q ≠ ALLOC →
      regB c₄.nmem [.addN bT bT K1] c₄.nreg q = c.nreg q by
        intro q hq hb hqa
        have ne : ∀ g, BSet g → q ≠ g := by grind
        grind) q hq hb hqa, auto w9 q]

set_option maxRecDepth 20000 in
/-- **The loop**: the normalised arcs of `N` at the allocator on entry, base in `bBase`, count
in `bN`. -/
theorem bLoop_irs
    (hctx : ChainCtx P W c (sw 20) C)
    (hP : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
    (hNW : NFWithin c.nmem B E N) (hB : c.nreg (sw 3) = B) (hE : E ≤ c.nreg ALLOC)
    (hroom : c.nreg ALLOC + bLoopK N.arcs.length ≤ W) :
    IRS P W c₀ bLoop c (bLoopK N.arcs.length)
      (fun c' => BW C.model P.sheared N c c' N.arcs.length) := by
  have hK₀ := hK.fix hI
  obtain ⟨b1, -⟩ := Restore.nf_bounds hNW
  refine (IRS.seq (IRS.block bHead hI (auto bHead_ok _ _ hK₀.2.1 hK₀.2.2.2.1)) ?_).mono (K := bHead.length + ((bArcK + 2) *
    N.arcs.length + 2)) (by simp [bHead, bLoopK]) fun _ h => h
  rintro c₁ hI₁ - - rfl
  obtain ⟨vN, vA4, vB, vT⟩ := bHead_val c.nmem c.nreg hK₀.2.1 hK₀.2.2.2.1
  set A := N.arcs.length with hAd
  have hBW1 : BW C.model P.sheared N c { c with nreg := regB c.nmem bHead c.nreg } 0 := by
    refine ⟨vB, vT, Nat.zero_le _, ?_, vA4, ?_, by omega, by grind,
      fun q _ hq _ => auto bHead_other⟩
    · show regB _ _ _ bN = _; rw [vN, hB]; exact hNW.holds.2.1
    grind [bHead_other]
  refine (IRS.while (fun c' => ∃ i, BW C.model P.sheared N c c' i)
    (fun c' => A - c'.nreg bT) bArcK ?_ ?_ hI₁ (by grind) ?_).mono ?_ ?_
  all_goals grind [bArc_irs, BW, IRS]
