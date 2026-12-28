module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLH
public import Chazelle.Core.RestoreTArcs
public import Chazelle.Core.RestoreTRead

/-!
# The sweep RAM (WP-D), answers: gathering the arcs of a list of regions

The shot wrapper reads the arcs to shoot at from a contiguous array of four-word records.
`gather` copies there, at the allocator on entry, the arcs of the regions listed in memory
(`gL`, `gC` entries) of the normal form at `gNF`, each end normalised (`normS`): the record `k`
holds the normalised ends of the `k`-th arc of `regArcs N rs` (the arc lists of the regions,
concatenated).  The allocator ends `4` words per arc higher.

Also: `IRS.whileP` (a loop with a potential), `put4` (four stores at the allocator).
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam SweepPrim

@[expose] public section

variable {a b B K dsc pe ph o i q n d E : ℕ} {body s : Stmt} {Q : Config → Prop} {C : Chain}
  {N : NF} {l l' rs pre : List ℕ} {cS : Config}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## A loop with a potential -/

/-- **A loop with a potential** `Φ`: an iteration of cost at most `K` lowers the potential by at
least `K + 2`. -/
theorem IRS.whileP (I : Config → Prop) (Φ : Config → ℕ)
    (hbody : ∀ c, IInv W c₀ c → I c → c.nreg a < c.nreg b → c.nreg ALLOC + Φ c ≤ W →
      ∃ K, IRS P W c₀ body c K fun c' => I c' ∧ Φ c' + K + 2 ≤ Φ c)
    (hI : IInv W c₀ c) (hc : I c) (hroom : c.nreg ALLOC + Φ c ≤ W) :
    IRS P W c₀ (.whileLtN a b body) c (Φ c + 2) (fun c' => I c' ∧ ¬ c'.nreg a < c'.nreg b) := by
  induction hn : Φ c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases_ht
    · obtain ⟨K, c₁, k₁, e₁, hk₁, hI₁, hfr₁, hc₁, hΦ₁⟩ := auto hbody c
      have hA₁ := hfr₁.2.2.2.2
      obtain ⟨c', k₂, e₂, hk₂, hI', hfr₂, hq⟩ := auto ih (Φ c₁) _ hI₁ hc₁ _ rfl
      exact ⟨c', k₁ + 2 + k₂, auto .whileLtN_true, by omega, hI',
        auto (hfr₁.trans hfr₂).mono, hq⟩
    · exact ⟨c, 2, .whileLtN_false ht hI.hw, by omega, hI, IFr.refl c 2, hc, ht⟩

/-! ## Registers of the gather -/

/-- Inputs: the normal form handle, the address and length of the region list, the chain
descriptor register (a register number, read by `normS`). -/
def gNF : ℕ := sw 1000
def gL : ℕ := sw 1001
def gC : ℕ := sw 1002
/-- Outputs: the base of the arc array and the number of arcs. -/
def gBase : ℕ := sw 1004
def gK : ℕ := sw 1005
/-- Working registers. -/
def gI : ℕ := sw 1006
def gR : ℕ := sw 1007
def gT : ℕ := sw 1008
def gN : ℕ := sw 1009
def gLs : ℕ := sw 1010
def gA4 : ℕ := sw 1011
def gR5 : ℕ := sw 1012
def gL7 : ℕ := sw 1013
def gA : ℕ := sw 1014
def gX : ℕ := sw 1015
def gS : ℕ := sw 1016
def gS1 : ℕ := sw 1017
def gE : ℕ := sw 1018
def gE1 : ℕ := sw 1019
def gO : ℕ := sw 1020

/-- The registers the gather writes (outside the oracle bands). -/
def GSet (r : ℕ) : Prop := sw 1004 ≤ r ∧ r ≤ sw 1021

attribute [grind =] gNF gL gC gBase gK gI gR gT gN gLs gA4 gR5 gL7 gA gX gS gS1 gE gE1 gO GSet

/-! ## Four stores at the allocator -/

/-- Store `gS, gS1, gE, gE1` at the allocator, raising it by four. -/
def put4 : Stmt :=
  block [.storeN ALLOC gS, .addN ALLOC ALLOC K1, .storeN ALLOC gS1, .addN ALLOC ALLOC K1,
    .storeN ALLOC gE, .addN ALLOC ALLOC K1, .storeN ALLOC gE1, .addN ALLOC ALLOC K1]

/-- The memory after `put4`. -/
def mem4 (m : ℕ → ℕ) (A v0 v1 v2 v3 : ℕ) : ℕ → ℕ :=
  upd (upd (upd (upd m A v0) (A + 1) v1) (A + 2) v2) (A + 3) v3

theorem put4_irs (hI : IInv W c₀ c) (hK : Consts c) (hroom : c.nreg ALLOC + 4 ≤ W) :
    IRS P W c₀ put4 c 8 (fun c' => c'.nreg ALLOC = c.nreg ALLOC + 4 ∧
      keeps c' c [ALLOC] ∧
      c'.nmem = mem4 c.nmem (c.nreg ALLOC) (c.nreg gS) (c.nreg gS1) (c.nreg gE) (c.nreg gE1) ∧
      sameRest c' c) := by
  have_k1_2
  have hw := hI.hw
  have ex : runsEq P W (block [.storeN 9999 241016, .addN 9999 9999 240611,
      .storeN 9999 241017, .addN 9999 9999 240611, .storeN 9999 241018, .addN 9999 9999 240611,
      .storeN 9999 241019, .addN 9999 9999 240611]) c 8 c',
    c'.nreg 9999 = c.nreg 9999 + 4 ∧
      keeps c' c [9999] ∧
      c'.nmem = mem4 c.nmem (c.nreg 9999) (c.nreg 241016) (c.nreg 241017) (c.nreg 241018)
        (c.nreg 241019) ∧
      sameRest c' c := by
    exec_block
    all_goals grind [mem4]
  obtain_c
  unfold mem4
  grind

/-! ## Exact frames from write sets -/

/-- **A write set gives an exact frame**: registers outside `B`, the memories and the output are
kept. -/
theorem IRS.addFrameB {B : ℕ → Bool}
    (hs : SignK.wr B s = true) (h : IRS P W c₀ s c K Q) :
    IRS P W c₀ s c K (fun c' => Q c' ∧ SignK.FrameB B c c') := by
  obtain ⟨c', k, ex, hk, hI', hfr, hq⟩ := h
  exact ⟨c', k, ex, hk, hI', hfr, hq, SignK.exec_frameB ex hs⟩

/-- The registers `normS` may write. -/
def BnS (ph o : ℕ) (r : ℕ) : Bool :=
  Bprim r || decide (50200 ≤ r ∧ r < 50210) || decide (r = ph) || decide (r = o) ||
    decide (r = o + 1)

attribute [grind =] BnS

theorem normS_wr (dsc pe ph o : ℕ) : SignK.wr (BnS ph o) (normS dsc pe ph o) = true := by
  simp [normS, normBox, callOff, callP, cps, block, SignK.wr, SignK.wrOK, BnS, show SignK.wr (BnS ph o) offCmp = true from wr_mono wr_offCmp (by grind)]

/-- `normS` keeps the allocator and the memory. -/
theorem normS_exact
    (h : IRS P W c₀ (normS dsc pe ph o) c K Q) (ho : 240000 ≤ ph ∧ 240000 ≤ o) :
    IRS P W c₀ (normS dsc pe ph o) c K (fun c' => Q c' ∧ c'.nreg ALLOC = c.nreg ALLOC ∧
      c'.nmem = c.nmem) := by
  refine (IRS.addFrameB (normS_wr dsc pe ph o) h).mono le_rfl ?_
  grind

/-! ## The arcs of a list of regions -/

/-- The arcs of a list of regions, in order. -/
def regArcs (N : NF) (rs : List ℕ) : List ℕ := rs.flatMap fun r => (N.region r).arcs

/-- The normalised ends of an arc. -/
noncomputable def nArc (M : Model) (Q : Polygon) (N : NF) (a : ℕ) : WPos × WPos :=
  (M.normOf Q (N.arc a).s, M.normOf Q (N.arc a).e)

theorem regArcs_take_succ (N : NF) (rs : List ℕ) (hi : i < rs.length) :
    regArcs N (rs.take (i + 1)) = regArcs N (rs.take i) ++ (N.region (rs.getD i 0)).arcs := by
  unfold regArcs
  rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem hi]
  grind

/-- **The ends of an arc** of a valid normal form of a chain model: proper positions on walk
edges, inside the height band of the box unless on a horizontal box edge. -/
theorem arc_end_facts (hP : C.P.Simple)
    (hNF : C.model.IsNF P.sheared N) (ha : a < N.arcs.length) :
    (C.model.ProperPos P.sheared P.n (N.arc a).s ∧ (N.arc a).s.edge < C.model.W.n ∧
      ((N.arc a).s.edge < 6 → (N.arc a).s.edge ≠ 0 → (N.arc a).s.edge ≠ 2 →
        (N.arc a).s.edge ≠ 4 → |(C.model.pos P.sheared (N.arc a).s).2| < C.radius)) ∧
    (C.model.ProperPos P.sheared P.n (N.arc a).e ∧ (N.arc a).e.edge < C.model.W.n ∧
      ((N.arc a).e.edge < 6 → (N.arc a).e.edge ≠ 0 → (N.arc a).e.edge ≠ 2 →
        (N.arc a).e.edge ≠ 4 → |(C.model.pos P.sheared (N.arc a).e).2| < C.radius)) := by
  have_hQn
  have hNF' := hNF
  obtain ⟨hFam, -, -, reg, -, -, hArcs, -, -, -, hpp⟩ := hNF'
  obtain ⟨-, harc⟩ := hArcs.1 a ha
  obtain ⟨hs0, hsn, he0, hen, hcase, -⟩ := harc
  have hedge : ∀ x : WPos, C.model.ProperPos P.sheared P.n x →
      C.model.key P.sheared x < C.model.W.n → x.edge < C.model.W.n := by
    intro x hx hk
    have hkey : C.model.key P.sheared x = x.edge + C.model.param P.sheared x := rfl
    have : ((x.edge : ℕ) : ℝ) < C.model.W.n := by linarith [hx.1]
    exact_mod_cast this
  have hzero : ∀ x : WPos, C.model.ProperPos P.sheared P.n x →
      C.model.key P.sheared x = 0 → x.edge = 0 := by
    intro x hx hk
    have hkey : C.model.key P.sheared x = x.edge + C.model.param P.sheared x := rfl
    have : ((x.edge : ℕ) : ℝ) ≤ 0 := by linarith [hx.1]
    have : x.edge ≤ 0 := by exact_mod_cast this
    omega
  rcases (N.F C.model P.sheared).eq_empty_or_nonempty with hF | hF
  · grind [Model.IsCut]
  · have hab := auto Restore.arc_abs_lt
    grind

/-! ## The machine -/

/-- Read the arc at place `gT` of the current region and its ends. -/
def gRead : List Instr :=
  [.addN gX gLs gT, .loadN gA gX, .addN gX gA gA, .addN gX gX gX, .addN gX gX gA,
    .addN gX gA4 gX, .addN gX gX K1, .loadN gS gX, .addN gX gX K1, .loadN gS1 gX,
    .addN gX gX K1, .loadN gE gX, .addN gX gX K1, .loadN gE1 gX]

/-- One arc: read, normalise both ends, store, advance. -/
def gArc (dsc : ℕ) : Stmt :=
  block gRead ;; normS dsc gS gS1 gO ;; normS dsc gE gE1 gO ;;
    put4 ;; block [.addN gK gK K1, .addN gT gT K1]

/-- The cost of one arc. -/
def arcK : ℕ := 22060

/-- The head of a region: its arc count and arc list. -/
def gRegHead : List Instr :=
  [.addN gX gL gI, .loadN gR gX, .addN gX gR gR, .addN gX gX gX, .addN gX gX gR,
    .addN gX gR5 gX, .loadN gN gX, .addN gX gX K1, .loadN gLs gX]

/-- One region. -/
def gReg (dsc : ℕ) : Stmt :=
  block gRegHead ;; .ifLtN K0 gN (.instr (.addN gLs gLs gL7)) .skip ;;
    .instr (.constN gT 0) ;; .whileLtN gT gN (gArc dsc) ;; block [.addN gI gI K1]

/-- The cost of a region with `na` arcs. -/
def regK (na : ℕ) : ℕ := 20 + (arcK + 2) * na

attribute [grind =] arcK regK

/-- The head of the gather. -/
def gHead : List Instr :=
  [.copyN gBase ALLOC, .constN gK 0, .constN gI 0, .addN gX gNF K4, .loadN gA4 gX,
    .addN gX gNF K5, .loadN gR5 gX, .addN gX gX K2, .loadN gL7 gX]

/-- **The gather.** -/
def gather (dsc : ℕ) : Stmt := block gHead ;; .whileLtN gI gC (gReg dsc)

/-! ## Invariants -/

/-- The state of the gather after the records of `pre` (relative to the entry `cS`). -/
def GW (M : Model) (Q : Polygon) (N : NF) (cS c : Config) (pre : List ℕ) : Prop :=
  c.nreg gBase = cS.nreg ALLOC ∧ c.nreg gK = pre.length ∧
    c.nreg ALLOC = cS.nreg ALLOC + 4 * pre.length ∧
    (∀ k, k < pre.length →
      ShotList.arcAt c.nmem (cS.nreg ALLOC) k = nArc M Q N (pre.getD k 0)) ∧
    sameBelow (cS.nreg ALLOC) c.nmem cS.nmem ∧
    (agreesOn r c cS, bandOf r ∉ oracleBands → ¬ GSet r → r ≠ ALLOC) ∧
    c.nreg gA4 = cS.nmem (cS.nreg gNF + 4) ∧ c.nreg gR5 = cS.nmem (cS.nreg gNF + 5) ∧
    c.nreg gL7 = cS.nmem (cS.nreg gNF + 7)

/-- The state inside region `i` of the list. -/
def GIn (M : Model) (Q : Polygon) (N : NF) (cS : Config) (rs : List ℕ) (i : ℕ) (c : Config) :
    Prop :=
  GW M Q N cS c (regArcs N (rs.take i) ++ (N.region (rs.getD i 0)).arcs.take (c.nreg gT)) ∧
    c.nreg gI = i ∧ c.nreg gR = rs.getD i 0 ∧
    c.nreg gN = (N.region (rs.getD i 0)).arcs.length ∧
    (0 < (N.region (rs.getD i 0)).arcs.length → c.nreg gLs = cS.nmem (cS.nreg gNF + 7) +
      cS.nmem (cS.nmem (cS.nreg gNF + 5) + 5 * rs.getD i 0 + 1)) ∧
    c.nreg gT ≤ (N.region (rs.getD i 0)).arcs.length

/-! ## The register effect of the blocks -/

section
variable (m f : ℕ → ℕ)

theorem gRead_val (hk1 : f K1 = 1) :
    regB m gRead f gS = m (f gA4 + 5 * m (f gLs + f gT) + 1) ∧
    regB m gRead f gS1 = m (f gA4 + 5 * m (f gLs + f gT) + 2) ∧
    regB m gRead f gE = m (f gA4 + 5 * m (f gLs + f gT) + 3) ∧
    regB m gRead f gE1 = m (f gA4 + 5 * m (f gLs + f gT) + 4) := by
  simp only [gRead, regB, regI, upd, gX, gLs, gT, gA, gA4, gS, gS1, gE, gE1, K1, sw]
  grind

theorem gRead_other (h1 : q ≠ gX) (h2 : q ≠ gA) (h3 : q ≠ gS)
    (h4 : q ≠ gS1) (h5 : q ≠ gE) (h6 : q ≠ gE1) : regB m gRead f q = f q :=
  regB_other m gRead f fun i hi => by
    simp only [gRead, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> simp only [dstI] <;> intro h <;> subst h <;> simp_all

theorem gRead_ok (hk1 : f K1 = 1) (hb : f gLs + f gT ≤ W)
    (hb2 : f gA4 + 5 * m (f gLs + f gT) + 4 ≤ W) : okB W m gRead f := by
  simp only [gRead, okB, okI, regI, upd, gX, gLs, gT, gA, gA4, gS, gS1, gE, gE1, K1, sw]
  grind

end

theorem getD_append_left (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  grind

theorem getD_append_last : (l ++ [a]).getD l.length d = a := by
  grind

/-! ## One arc -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **One arc of the gather.** -/
theorem gArc_irs
    (hI : IInv W c₀ c) (hK : Consts c₀) (hctx : ChainCtx P W c dsc C)
    (hd : 240000 ≤ dsc ∧ dsc < 250000 ∧ ¬ GSet dsc)
    (hP : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
    (hNW : NFWithin cS.nmem B E N) (hBS : cS.nreg gNF = B) (hE : E ≤ cS.nreg ALLOC)
    (hri : rs.getD i 0 < N.nRegions)
    (hin : GIn C.model P.sheared N cS rs i c) (ht : c.nreg gT < c.nreg gN)
    (hroom : c.nreg ALLOC + arcK ≤ W) :
    IRS P W c₀ (gArc dsc) c arcK (fun c' => GIn C.model P.sheared N cS rs i c' ∧
      c'.nreg gT = c.nreg gT + 1 ∧ ChainCtx P W c' dsc C) := by
  have hK₀ := hK.fix hI
  obtain ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩, hgI, hgR, hgN, hgLs⟩ := hin
  set r := rs.getD i 0 with hr
  set t := c.nreg gT with htd
  set pre := regArcs N (rs.take i) ++ (N.region r).arcs.take t with hpre
  set a := (N.region r).arcs.getD t 0 with had
  have ha : a < N.arcs.length := by
    obtain ⟨-, -, -, reg, -, -, hArcs, -⟩ := hNF
    exact (auto (hArcs.2.2.2 r hri a).1).1
  -- the memory of the normal form
  have hNWc : NFWithin c.nmem B E N := hNW.transport (by grind)
  obtain ⟨b1, -, b3, b4, b5, -⟩ := Restore.nf_bounds hNWc
  have m4 : cS.nmem (B + 4) = c.nmem (B + 4) := by grind
  have m5 : cS.nmem (B + 5) = c.nmem (B + 5) := by grind
  have m7 : cS.nmem (B + 7) = c.nmem (B + 7) := by grind
  have hreg := (hNWc.holds.2.2.2.2.2.2.2.1 r hri)
  have mr1 : cS.nmem (c.nmem (B + 5) + 5 * r + 1) = c.nmem (c.nmem (B + 5) + 5 * r + 1) :=
    by grind
  have vLs : c.nreg gLs = c.nmem (B + 7) + c.nmem (c.nmem (B + 5) + 5 * r + 1) := by
    grind
  have vA4 : c.nreg gA4 = c.nmem (B + 4) := by grind
  have hblt := auto b5 r hri t
  have hat : c.nmem (c.nreg gLs + c.nreg gT) = a := by
    grind
  have harec := hNWc.holds.2.2.2.2.2.2.1 a ha
  have hab := b3 a ha
  obtain ⟨⟨hps, hse, hsy⟩, ⟨hpe, hee, hey⟩⟩ := auto arc_end_facts
  -- the read block
  refine IRS.mono (K := gRead.length + (11015 + (11015 + (8 + 2)))) (IRS.seq (IRS.block gRead hI (auto gRead_ok _ _ hK₀.2.1))
    ?_) (by simp [gRead, arcK]) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  set c₁ := { c with nreg := regB c.nmem gRead c.nreg } with hc₁
  obtain ⟨r1s, r1s1, r1e, r1e1⟩ := gRead_val c.nmem c.nreg hK₀.2.1
  rw [hat, vA4] at r1s r1s1 r1e r1e1
  have v1s : c₁.nreg gS = (N.arc a).s.edge := by grind
  have v1s1 : c₁.nreg gS1 = (N.arc a).s.hgt := by grind
  have k1' : keeps c₁ c [gX, gA, gS, gS1, gE, gE1] := fun q h1 h2 h3 h4 h5 h6 => auto gRead_other
  have k1 : agreesOn q c₁ c, ¬ GSet q := fun q hq =>
    gRead_other _ _ (fun h => auto hq)
      (fun h => auto hq) (fun h => auto hq)
      (fun h => auto hq) (fun h => auto hq)
      fun h => auto hq
  have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := k1 _ (by unfold GSet ALLOC sw; omega)
  have hctx₁ := auto hctx.transport (k1 _ hd.2.2) _ hA1.ge
  -- normalise the start
  have_hy1
  refine IRS.seq (normS_exact (normS_irs (dsc := dsc) (pe := gS) (ph := gS1) (o := gO) hI₁
    (hK.fix hI₁) hctx₁ (by grind)
    ⟨by grind, by grind, by grind,
      by grind, by grind, by grind,
      by grind⟩
    (by omega) (by rw [v1s, v1s1]; omega) hy1
    (by grind)) ⟨by grind, by grind⟩) ?_
  rintro c₂ hI₂ - - ⟨⟨n2s, n2s1, k2, -⟩, hA2, hm2⟩
  have v2e : c₂.nreg gE = (N.arc a).e.edge := by
    rw [auto k2 _ (not_oracle_sw (by unfold gE sw; norm_num) (by unfold gE sw; norm_num))
      (by unfold gE gS1 sw; norm_num) (by unfold gE gO sw; norm_num) (by unfold gE gO sw; norm_num), show c₁.nreg gE = (N.arc a).e.edge by grind]
  have v2e1 : c₂.nreg gE1 = (N.arc a).e.hgt := by
    rw [k2 _ (not_oracle_sw (by unfold gE1 sw; norm_num) (by unfold gE1 sw; norm_num))
      (by unfold gE1 gS1 sw; norm_num) (by unfold gE1 gO sw; norm_num)
      (by unfold gE1 gO sw; norm_num) (by unfold gE1 ALLOC sw; norm_num), show c₁.nreg gE1 = (N.arc a).e.hgt by grind]
  -- normalise the end
  refine IRS.seq (normS_exact (auto normS_irs hI₂
    (hK.fix hI₂) (auto hctx₁.transport
      (auto k2 _ (not_oracle_sw hd.1 hd.2.1) (fun h => hd.2.2 (by subst h; unfold GSet gS1 sw; omega))
        (fun h => hd.2.2 (by subst h; unfold GSet gO sw; omega))
        fun h => hd.2.2 (by subst h; unfold GSet gO sw; omega))
      _ hA2.ge) ⟨hd.1, hd.2.1, by unfold gE sw; norm_num, by unfold gE sw; norm_num,
      by unfold gE1 sw; norm_num, by unfold gE1 sw; norm_num⟩
    ⟨by unfold gO sw; norm_num, by unfold gO sw; norm_num, by unfold gO gE sw; norm_num,
      by unfold gO gE1 sw; norm_num, by unfold gO gE sw; norm_num, by unfold gO gE1 sw; norm_num,
      by unfold gE gE1 sw; norm_num⟩
    _ (by rw [v2e, v2e1]; omega) (by
      rw [v2e, v2e1]; omega)) ⟨by unfold gE1 sw; norm_num, by unfold gO sw; norm_num⟩) ?_
  rintro c₃ hI₃ - - ⟨⟨n3e, n3e1, k3, -⟩, hA3⟩
  have ns : (⟨c₃.nreg gS, c₃.nreg gS1⟩ : WPos) = C.model.normOf P.sheared (N.arc a).s := by
    rw [k3 _ (not_oracle_sw (by unfold gS sw; norm_num)
        (by unfold gS sw; norm_num)) (by unfold gS gE1 sw; norm_num) (by unfold gS gO sw; norm_num)
        (by unfold gS gO sw; norm_num) (by unfold gS ALLOC sw; norm_num), k3 _ (not_oracle_sw (by unfold gS1 sw; norm_num)
        (by unfold gS1 sw; norm_num)) (by unfold gS1 gE1 sw; norm_num) (by unfold gS1 gO sw; norm_num)
        (by unfold gS1 gO sw; norm_num) (by unfold gS1 ALLOC sw; norm_num), n2s1, n2s, v1s, v1s1]
    unfold nhgt
    have := (Restore.normOf_facts hps).2.1
    rcases hn : C.model.normOf P.sheared (N.arc a).s with ⟨e'⟩
    grind
  have ne' : (⟨c₃.nreg gE, c₃.nreg gE1⟩ : WPos) = C.model.normOf P.sheared (N.arc a).e := by
    rw [n3e1, n3e, v2e, v2e1]
    unfold nhgt
    have := (Restore.normOf_facts hpe).2.1
    rcases hn : C.model.normOf P.sheared (N.arc a).e with ⟨e'⟩
    grind
  refine IRS.seq (auto put4_irs hI₃ (hK.fix hI₃)) ?_
  rintro c₄ hI₄ - - ⟨hA4, k4, hm4, -⟩
  -- advance
  have k4K : c₄.nreg gK = c.nreg gK := by
    rwd [k4,
      auto k3 _ (not_oracle_sw (by unfold gK sw; norm_num) (by unfold gK sw; norm_num))
        (by unfold gK gE1 sw; norm_num) (by unfold gK gO sw; norm_num) (by unfold gK gO sw; norm_num),
      auto k2 _ (not_oracle_sw (by unfold gK sw; norm_num) (by unfold gK sw; norm_num))
        (by unfold gK gS1 sw; norm_num) (by unfold gK gO sw; norm_num) (by unfold gK gO sw; norm_num),
      k1' _ (by unfold gK gX sw; norm_num) (by unfold gK gA sw; norm_num)
        (by unfold gK gS sw; norm_num) (by unfold gK gS1 sw; norm_num)
        (by unfold gK gE sw; norm_num) (by unfold gK gE1 sw; norm_num)]
  -- the frame from `c` to `c₄`
  have k14 : agreesOn q c₄ c, bandOf q ∉ oracleBands → q ≠ gX → q ≠ gA → q ≠ gS → q ≠ gS1 → q ≠ gE →
      q ≠ gE1 → q ≠ gO → q ≠ gO + 1 → q ≠ ALLOC := by
    grind
  have k4T : c₄.nreg gT = t := auto k14 _ (not_oracle_sw (by unfold gT sw; norm_num)
    (by unfold gT sw; norm_num)) (by unfold gT gX sw; norm_num) (by unfold gT gA sw; norm_num)
    (by unfold gT gS sw; norm_num) (by unfold gT gS1 sw; norm_num) (by unfold gT gE sw; norm_num)
    (by unfold gT gE1 sw; norm_num) (by unfold gT gO sw; norm_num) (by unfold gT gO sw; norm_num)
  have hK1₄ := (hK.fix hI₄).2.1
  refine (IRS.block _ hI₄ (by
      simp only [okB, okI, regI, upd, gK, gT, K1, sw]
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ite_false, show c₄.nreg 240611 = 1 from hK1₄, show c₄.nreg 241005 = pre.length by rwa [← w2], show c₄.nreg 241008 = t from k4T]
      exact ⟨⟨auto iscr_sw, by
          omega⟩, ⟨auto iscr_sw, by
          omega⟩,
        trivial⟩)).mono (by simp) ?_
  rintro c₅ rfl
  have r5 : ∀ q, q ≠ gK → q ≠ gT → regB c₄.nmem [.addN gK gK K1, .addN gT gT K1] c₄.nreg q =
      c₄.nreg q := fun q h1 h2 => regB_other _ _ _ fun i hi => by
        simp_mem_cons_3
        rcases hi with rfl | rfl <;> simp only [dstI] <;> omega <;> omega <;> simp_all
  have v5K : regB c₄.nmem [.addN gK gK K1, .addN gT gT K1] c₄.nreg gK = pre.length + 1 := by
    have e1 : c₄.nreg 240611 = 1 := hK1₄
    have e2 : c₄.nreg 241005 = pre.length := by rwa [← w2]
    simp only [regB, regI, upd, gK, gT, K1, sw]
    grind
  have k15 : ∀ q, bandOf q ∉ oracleBands → ¬ GSet q → q ≠ ALLOC →
      regB c₄.nmem [.addN gK gK K1, .addN gT gT K1] c₄.nreg q = c.nreg q := by
    intro q hq hg hqa
    have ne : ∀ g, GSet g → q ≠ g := by grind
    rw [r5 q (ne _ (by unfold GSet gK sw; omega)) (ne _ (by unfold GSet gT sw; omega)),
      k14 q hq (ne _ (by unfold GSet gX sw; omega)) (ne _ (by unfold GSet gA sw; omega))
        (ne _ (by unfold GSet gS sw; omega)) (ne _ (by unfold GSet gS1 sw; omega))
        (ne _ (by unfold GSet gE sw; omega)) (ne _ (by unfold GSet gE1 sw; omega))
        (ne _ (by unfold GSet gO sw; omega)) (ne _ (by unfold GSet gO sw; omega)) hqa]
  have kk : ∀ g, bandOf g ∉ oracleBands → g ≠ gK → g ≠ gT → g ≠ gX → g ≠ gA → g ≠ gS →
      g ≠ gS1 → g ≠ gE → g ≠ gE1 → g ≠ gO → g ≠ gO + 1 → g ≠ ALLOC →
      regB c₄.nmem [.addN gK gK K1, .addN gT gT K1] c₄.nreg g = c.nreg g :=
    fun g hg h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      (r5 g h1 h2).trans (auto k14 g)
  have nob : ∀ j, 1000 ≤ j → j ≤ 1021 → bandOf (sw j) ∉ oracleBands := fun j h1 h2 =>
    not_oracle_sw (by unfold sw; omega) (by unfold sw; omega)
  have hA5 : regB c₄.nmem [.addN gK gK K1, .addN gT gT K1] c₄.nreg ALLOC = c.nreg ALLOC + 4 := by
    rwd [r5, show c₄.nreg ALLOC = c.nreg ALLOC + 4 by omega]
  have hmem5 : c₄.nmem = mem4 c.nmem (cS.nreg ALLOC + 4 * pre.length) (c₃.nreg gS) (c₃.nreg gS1)
      (c₃.nreg gE) (c₃.nreg gE1) := by grind
  unfold GIn GW
  rw [show ({ c₄ with nreg := regB c₄.nmem [.addN gK gK K1, .addN gT gT K1] c₄.nreg } :
      Config).nreg gT = t + 1 from by
        have e1 : c₄.nreg 240611 = 1 := hK1₄
        have e3 : c₄.nreg 241008 = t := k4T
        simp only [regB, regI, upd, gK, gT, K1, sw]
        grind, (show regArcs N (rs.take i) ++ (N.region r).arcs.take (t + 1) = pre ++ [a] by
        rw [hpre, List.take_add_one, auto List.getElem?_eq_getElem, List.append_assoc]
        simp only [Option.toList_some]
        rw [had, List.getD_eq_getElem?_getD, auto List.getElem?_eq_getElem, Option.getD_some])]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show regB _ _ _ gBase = _
    rw [auto kk gBase (nob 1004 (by norm_num) (by norm_num)) (by unfold gBase gK sw; norm_num)
      _ (by unfold gBase gX sw; norm_num)
      (by unfold gBase gA sw; norm_num) (by unfold gBase gS sw; norm_num)
      (by unfold gBase gS1 sw; norm_num) (by unfold gBase gE sw; norm_num)
      (by unfold gBase gE1 sw; norm_num) (by unfold gBase gO sw; norm_num)
      (by unfold gBase gO sw; norm_num) (by unfold gBase ALLOC sw; norm_num), w1]
  · show regB _ _ _ gK = _
    rw [v5K]
    simp
  · show regB _ _ _ ALLOC = _
    rw [hA5, w3]
    simp; ring
  · intro k hk
    rw [hmem5]
    unfold mem4
    simp only [List.length_append, List.length_cons, List.length_nil] at hk
    rcases Nat.lt_or_ge k pre.length with hl | hg
    · rw [Restore.arcAt_upd4 hl, w4 k hl, getD_append_left hl]
    · have hk' : k = pre.length := by omega
      subst hk'
      rw [Restore.arcAt_upd4_new, getD_append_last]
      unfold nArc
      grind
  · intro a' ha'
    rw [hmem5]
    unfold mem4
    simp only [upd]
    rwd [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right, w5 a' ha']
  · intro q hq hg hqa
    show regB _ _ _ q = _
    rw [auto k15 q, auto w6 q]
  · show regB _ _ _ gA4 = _
    rw [auto kk gA4 (nob 1011 (by norm_num) (by norm_num)) (by unfold gA4 gK sw; norm_num)
      (by unfold gA4 gT sw; norm_num) (by unfold gA4 gX sw; norm_num)
      (by unfold gA4 gA sw; norm_num) (by unfold gA4 gS sw; norm_num)
      (by unfold gA4 gS1 sw; norm_num) (by unfold gA4 gE sw; norm_num)
      (by unfold gA4 gE1 sw; norm_num) (by unfold gA4 gO sw; norm_num)
      (by unfold gA4 gO sw; norm_num), w7]
  · show regB _ _ _ gR5 = _
    rw [kk gR5 (nob 1012 (by norm_num) (by norm_num)) (by unfold gR5 gK sw; norm_num)
      (by unfold gR5 gT sw; norm_num) (by unfold gR5 gX sw; norm_num)
      (by unfold gR5 gA sw; norm_num) (by unfold gR5 gS sw; norm_num)
      (by unfold gR5 gS1 sw; norm_num) (by unfold gR5 gE sw; norm_num)
      (by unfold gR5 gE1 sw; norm_num) (by unfold gR5 gO sw; norm_num)
      (by unfold gR5 gO sw; norm_num) (by unfold gR5 ALLOC sw; norm_num), w8]
  · show regB _ _ _ gL7 = _
    rw [auto kk gL7 (nob 1013 (by norm_num) (by norm_num)) (by unfold gL7 gK sw; norm_num)
      (by unfold gL7 gT sw; norm_num) (by unfold gL7 gX sw; norm_num)
      (by unfold gL7 gA sw; norm_num) (by unfold gL7 gS sw; norm_num)
      (by unfold gL7 gS1 sw; norm_num) (by unfold gL7 gE sw; norm_num)
      (by unfold gL7 gE1 sw; norm_num) (by unfold gL7 gO sw; norm_num)
      (by unfold gL7 gO sw; norm_num), w9]
  · show regB _ _ _ gI = _
    rw [kk gI (nob 1006 (by norm_num) (by norm_num)) (by unfold gI gK sw; norm_num)
      (by unfold gI gT sw; norm_num) (by unfold gI gX sw; norm_num)
      (by unfold gI gA sw; norm_num) (by unfold gI gS sw; norm_num)
      (by unfold gI gS1 sw; norm_num) (by unfold gI gE sw; norm_num)
      (by unfold gI gE1 sw; norm_num) (by unfold gI gO sw; norm_num)
      (by unfold gI gO sw; norm_num) (by unfold gI ALLOC sw; norm_num), hgI]
  · show regB _ _ _ gR = _
    rw [kk gR (nob 1007 (by norm_num) (by norm_num)) (by unfold gR gK sw; norm_num)
      (by unfold gR gT sw; norm_num) (by unfold gR gX sw; norm_num)
      (by unfold gR gA sw; norm_num) (by unfold gR gS sw; norm_num)
      (by unfold gR gS1 sw; norm_num) (by unfold gR gE sw; norm_num)
      (by unfold gR gE1 sw; norm_num) (by unfold gR gO sw; norm_num)
      (by unfold gR gO sw; norm_num) (by unfold gR ALLOC sw; norm_num), hgR]
  · show regB _ _ _ gN = _
    rw [auto kk gN (nob 1009 (by norm_num) (by norm_num)) (by unfold gN gK sw; norm_num)
      _ (by unfold gN gX sw; norm_num)
      (by unfold gN gA sw; norm_num) (by unfold gN gS sw; norm_num)
      (by unfold gN gS1 sw; norm_num) (by unfold gN gE sw; norm_num)
      (by unfold gN gE1 sw; norm_num) (by unfold gN gO sw; norm_num)
      (by unfold gN gO sw; norm_num) (by unfold gN ALLOC sw; norm_num), hgN]
  · intro hpos
    show regB _ _ _ gLs = _
    rw [auto kk gLs (nob 1010 (by norm_num) (by norm_num)) (by unfold gLs gK sw; norm_num)
      (by unfold gLs gT sw; norm_num) (by unfold gLs gX sw; norm_num)
      (by unfold gLs gA sw; norm_num) (by unfold gLs gS sw; norm_num)
      (by unfold gLs gS1 sw; norm_num) (by unfold gLs gE sw; norm_num)
      (by unfold gLs gE1 sw; norm_num) (by unfold gLs gO sw; norm_num)
      (by unfold gLs gO sw; norm_num)]
    grind
  · grind
  · rfl
  · refine hctx.transport (auto k15 _ (not_oracle_sw hd.1 hd.2.1) hd.2.2)
      (fun a' ha' => ?_) (by grind)
    rw [hm4, show c₃.nmem = c.nmem by grind, show c₃.nreg ALLOC = c.nreg ALLOC by omega]
    unfold mem4
    simp_upd_3

/-- The working registers of the gather (not the outputs and not the bases). -/
def GFree (q : ℕ) : Prop :=
  q = gI ∨ q = gR ∨ q = gT ∨ q = gN ∨ q = gLs ∨ q = gA ∨ q = gX ∨ q = gS ∨ q = gS1 ∨ q = gE ∨
    q = gE1 ∨ q = gO ∨ q = gO + 1

attribute [grind =] GFree

theorem gfree_gset (h : GFree q) : GSet q := by
  unfold GSet
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [gI, gR, gT, gN, gLs, gA, gX, gS, gS1, gE, gE1, gO, sw]

/-- The written state survives a step that keeps the memory and the registers outside the
working registers. -/
theorem GW.step {M : Model} {Q : Polygon} {c c' : Config}
    (h : GW M Q N cS c pre) (hm : c'.nmem = c.nmem) (hr : agreesOn q c' c, ¬ GFree q) :
    GW M Q N cS c' pre := by
  obtain ⟨w1⟩ := h
  have nf : ∀ q, (q = gBase ∨ q = gK ∨ q = ALLOC ∨ q = gA4 ∨ q = gR5 ∨ q = gL7) → ¬ GFree q := by
    intro q hq hf
    unfold GFree at hf
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [gI, gR, gT, gN, gLs, gA, gX, gS, gS1, gE, gE1, gO, gBase, gK, ALLOC, gA4, gR5, gL7,
        sw] at hf
  grind [GW, gfree_gset]

/-! ## One region -/

section
variable (m f : ℕ → ℕ)

theorem gRegHead_val (hk1 : f K1 = 1) :
    regB m gRegHead f gR = m (f gL + f gI) ∧
    regB m gRegHead f gN = m (f gR5 + 5 * m (f gL + f gI)) ∧
    regB m gRegHead f gLs = m (f gR5 + 5 * m (f gL + f gI) + 1) := by
  simp only [gRegHead, regB, regI, upd, gX, gL, gI, gR, gR5, gN, gLs, K1, sw]
  grind

theorem gRegHead_other (h1 : q ≠ gX) (h2 : q ≠ gR) (h3 : q ≠ gN)
    (h4 : q ≠ gLs) : regB m gRegHead f q = f q :=
  regB_other m gRegHead f fun i hi => by
    simp only [gRegHead, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]

theorem gRegHead_ok (hk1 : f K1 = 1) (hb : f gL + f gI ≤ W)
    (hb2 : f gR5 + 5 * m (f gL + f gI) + 1 ≤ W) : okB W m gRegHead f := by
  simp only [gRegHead, okB, okI, regI, upd, gX, gL, gI, gR, gR5, gN, gLs, K1, sw]
  grind

end

theorem getD_mem_of_lt (h : i < l.length) : l.getD i 0 ∈ l := by
  grind

set_option maxRecDepth 20000 in
/-- **One region of the gather.** -/
theorem gReg_irs
    (hI : IInv W c₀ c) (hK : Consts c₀) (hd : 240000 ≤ dsc ∧ dsc < 250000 ∧ ¬ GSet dsc)
    (hP : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
    (hNW : NFWithin cS.nmem B E N) (hBS : cS.nreg gNF = B) (hE : E ≤ cS.nreg ALLOC)
    (hrs : ∀ r ∈ rs, r < N.nRegions)
    (hL : ∀ j, j < rs.length → cS.nmem (cS.nreg gL + j) = rs.getD j 0)
    (hLA : cS.nreg gL + rs.length ≤ cS.nreg ALLOC)
    (hgo : GW C.model P.sheared N cS c (regArcs N (rs.take (c.nreg gI))))
    (hctx : ChainCtx P W c dsc C) (hi : c.nreg gI < rs.length)
    (hroom : c.nreg ALLOC + regK ((N.region (rs.getD (c.nreg gI) 0)).arcs.length) ≤ W) :
    IRS P W c₀ (gReg dsc) c (regK ((N.region (rs.getD (c.nreg gI) 0)).arcs.length))
      (fun c' => GW C.model P.sheared N cS c' (regArcs N (rs.take (c'.nreg gI))) ∧
        c'.nreg gI = c.nreg gI + 1 ∧ ChainCtx P W c' dsc C) := by
  have hK₀ := hK.fix hI
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := hgo
  set i := c.nreg gI with hid
  set r := rs.getD i 0 with hrd
  have hr := hrs r (getD_mem_of_lt hi)
  set na := (N.region r).arcs.length with hna
  have hNWc : NFWithin c.nmem B E N := hNW.transport fun a' ha' => auto w5 a'
  obtain ⟨b1, -, -, b4, b5, -⟩ := Restore.nf_bounds hNWc
  have hgL := w6 gL (not_oracle_sw (by unfold gL sw; norm_num)
    (by unfold gL sw; norm_num)) (fun h => by unfold GSet gL sw at h; omega)
    (by unfold gL ALLOC sw; omega)
  have hmL : c.nmem (c.nreg gL + i) = r := by
    rwd [hgL, w5, hL i hi]
  have m5 : cS.nmem (B + 5) = c.nmem (B + 5) := (w5 _ (by omega)).symm
  have vR5 : c.nreg gR5 = c.nmem (B + 5) := by rw [w8, hBS, m5]
  have hb4 := b4 r hr
  refine IRS.mono (K := gRegHead.length + (3 + (1 + ((arcK + 2) * na + 2 + 1))))
    (IRS.seq (IRS.block gRegHead hI (auto gRegHead_ok _ _ hK₀.2.1 _
      (by rw [hmL, vR5]; omega))) ?_) (by simp [gRegHead, regK]; omega) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  obtain ⟨v1R, v1N, v1Ls⟩ := gRegHead_val c.nmem c.nreg hK₀.2.1
  rw [hmL] at v1R
  rw [hmL, vR5] at v1N v1Ls
  rw [(hNWc.holds.2.2.2.2.2.2.2.1 r hr).1] at v1N
  have k1 : ∀ q, q ≠ gX → q ≠ gR → q ≠ gN → q ≠ gLs →
      regB c.nmem gRegHead c.nreg q = c.nreg q := fun q h1 h2 h3 h4 =>
    auto gRegHead_other
  set c₁ := { c with nreg := regB c.nmem gRegHead c.nreg } with hc₁
  have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := k1 ALLOC (by unfold gX ALLOC sw; omega)
    (by unfold gR ALLOC sw; omega) (by unfold gN ALLOC sw; omega) (by unfold gLs ALLOC sw; omega)
  -- the list start
  refine IRS.seq (show IRS P W c₀ (.ifLtN K0 gN (.instr (.addN gLs gLs gL7)) .skip) c₁ 3
      (fun c' => c'.nmem = c₁.nmem ∧ keeps c' c₁ [gLs] ∧
        (0 < na → c'.nreg gLs = c.nmem (B + 7) + c.nmem (c.nmem (B + 5) + 5 * r + 1))) by
      by_cases hp : 0 < na
      · have hL7 : c₁.nreg gL7 = c.nmem (B + 7) := by
          rw [show c₁.nreg gL7 = c.nreg gL7 from k1 gL7 (by unfold gL7 gX sw; omega)
            (by unfold gL7 gR sw; omega) (by unfold gL7 gN sw; omega) (by unfold gL7 gLs sw; omega),
            w9, hBS, (w5 _ (by omega)).symm]
        have hb := b5 r hr 0 hp
        refine (IRS.ifT (by rwa [(hK.fix hI₁).1, show c₁.nreg gN = na from v1N]) (IRS.reg hI₁ (iscr_sw (by unfold gLs sw; norm_num)
          (by unfold gLs sw; norm_num)) (Exec.addN hI₁.hw gLs gLs gL7 ?_))).mono (by omega) ?_
        · show regB c.nmem gRegHead c.nreg gLs + c₁.nreg gL7 ≤ W
          rw [v1Ls, hL7]; omega
        · rintro c' rfl
          refine ⟨rfl, fun q hq => by simp only; rw [auto upd_other],
            fun _ => ?_⟩
          show regB c.nmem gRegHead c.nreg gLs + c₁.nreg gL7 = _
          rw [v1Ls, hL7]; ring
      · exact auto (IRS.ifF (by rw [(hK.fix hI₁).1, show c₁.nreg gN = na from v1N]; omega) (IRS.skip (K := 1) hI₁ ⟨rfl, fun _ _ => rfl, fun h => absurd h hp⟩)).mono
          _ fun _ h => h) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨hm2, k2, v2Ls⟩
  have hfr : ∀ g, GFree g → dsc ≠ g := fun g hg h => hd.2.2 (by rw [h]; exact gfree_gset hg)
  -- the arc place
  refine IRS.seq (IRS.reg hI₂ (iscr_sw (by unfold gT sw; norm_num) (by unfold gT sw; norm_num))
    (Exec.constN hI₂.hw gT 0 (Nat.zero_le _))) ?_
  rintro c₃ hI₃ hA₃ hA₃' rfl
  have k3 : ∀ q, q ≠ gT → q ≠ gLs → q ≠ gX → q ≠ gR → q ≠ gN →
      (upd c₂.nreg gT 0) q = c.nreg q := by
    intro q h1 h2 h3 h4 h5
    rw [auto upd_other, k2 q h2]
    exact auto k1 q
  have v3I : (upd c₂.nreg gT 0) gI = i := k3 _ (by unfold gI gT sw; norm_num)
    (by unfold gI gLs sw; norm_num) (by unfold gI gX sw; norm_num) (by unfold gI gR sw; norm_num)
    (by unfold gI gN sw; norm_num)
  refine IRS.seq (IRS.while (fun c' => GIn C.model P.sheared N cS rs i c' ∧
      ChainCtx P W c' dsc C) (fun c' => na - c'.nreg gT) arcK
    (fun c' ⟨hg, _⟩ hlt => by
      obtain ⟨-, -, -, hgN', -⟩ := hg
      rw [hgN', ← hrd] at hlt; omega)
    (fun c' hI' ⟨hg, hc'⟩ hlt hr' => (auto gArc_irs hI' hK hc' hd hP hNF hNW hBS hE (hrd ▸ hr)).mono le_rfl fun c'' ⟨hg', ht', hc''⟩ => ⟨⟨hg', hc''⟩, by
        obtain ⟨-, -, -, hgN', -⟩ := hg
        rw [hgN', ← hrd] at hlt; omega⟩)
    hI₃ ⟨by
      refine ⟨by simp only [upd_same]; exact (by
                                           rw [List.take_zero, List.append_nil]
                                           refine GW.step ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ hm2 fun q hq => ?_
                                           simp only [GFree, not_or] at hq
                                           exact k3 q hq.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.2.1 hq.2.1 hq.2.2.2.1), v3I, (show (upd c₂.nreg gT 0) gR = r by
          rwa [upd_other _ _ _ (by unfold gR gT sw; norm_num), k2 _ (by unfold gR gLs sw; norm_num)]), (show (upd c₂.nreg gT 0) gN = na by
          rwa [upd_other _ _ _ (by unfold gN gT sw; norm_num), k2 _ (by unfold gN gLs sw; norm_num)]),
        fun hp => ?_, by simp only [upd_same]; omega⟩
      simp only
      rw [upd_other _ _ _ (by unfold gLs gT sw; norm_num), v2Ls hp, hBS, (w5 _ (by omega)).symm, m5,
        ← auto w5 (c.nmem (B + 5) + 5 * r + 1)], hctx.transport (k3 _ (hfr gT (by simp [GFree])) (hfr gLs (by simp [GFree]))
        (hfr gX (by simp [GFree])) (hfr gR (by simp [GFree])) (hfr gN (by simp [GFree])))
        (fun _ _ => by rw [hm2])
        (by simp only
            rw [k3 ALLOC (by unfold gT ALLOC sw; omega) (by unfold gLs ALLOC sw; omega)
              (by unfold gX ALLOC sw; omega) (by unfold gR ALLOC sw; omega)
              (by unfold gN ALLOC sw; omega)])⟩ (by
      show (upd c₂.nreg gT 0) ALLOC + (arcK + 2) * (na - (upd c₂.nreg gT 0) gT) ≤ W
      rw [upd_same, Nat.sub_zero, upd_other _ _ _ (by unfold gT ALLOC sw; omega),
        k2 _ (by unfold gLs ALLOC sw; omega), hA1]
      unfold regK at hroom; omega)) ?_
  rintro c₄ hI₄ hA₄ hA₄' ⟨⟨hIn4, hctx₄⟩, hnlt⟩
  obtain ⟨hGW4, hgI4, hgR4, hgN4, -, hgT4⟩ := hIn4
  rw [show c₄.nreg gT = (N.region (rs.getD i 0)).arcs.length by
      omega, List.take_length, ← regArcs_take_succ N rs hi] at hGW4
  -- advance the region index
  have hok6 : okB W c₄.nmem [.addN gI gI K1] c₄.nreg :=
    ⟨⟨iscr_sw (by unfold gI sw; norm_num) (by unfold gI sw; norm_num), by
      rw [hgI4, (hK.fix hI₄).2.1]; omega⟩, trivial⟩
  refine (IRS.block _ hI₄ hok6).mono (by simp) ?_
  rintro c₅ rfl
  simp only [regB, regI, upd_same]
  rw [hgI4, (hK.fix hI₄).2.1]
  refine ⟨GW.step hGW4 rfl fun q hq => upd_other _ _ _ fun h => hq (by simp [h, GFree]), rfl,
    hctx₄.transport (upd_other _ _ _ (hfr gI (by simp [GFree]))) (fun _ _ => rfl)
      (by show c₄.nreg ALLOC ≤ upd c₄.nreg gI (i + 1) ALLOC
          rw [upd_other _ _ _ (by unfold gI ALLOC sw; omega)])⟩

/-! ## The gather -/

/-- The cost of the gather of a list of regions. -/
def gatherK (N : NF) (rs : List ℕ) : ℕ :=
  11 + (rs.map fun r => regK (N.region r).arcs.length + 2).sum

/-- The potential of the region loop. -/
def gPot (N : NF) (rs : List ℕ) (i : ℕ) : ℕ :=
  ((rs.drop i).map fun r => regK (N.region r).arcs.length + 2).sum

theorem gPot_succ (N : NF) (rs : List ℕ) (hi : i < rs.length) :
    gPot N rs i = regK (N.region (rs.getD i 0)).arcs.length + 2 + gPot N rs (i + 1) := by
  unfold gPot
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

section
variable (m f : ℕ → ℕ)

theorem gHead_val :
    regB m gHead f gBase = f ALLOC ∧ regB m gHead f gK = 0 ∧ regB m gHead f gI = 0 ∧
    regB m gHead f gA4 = m (f gNF + f K4) ∧ regB m gHead f gR5 = m (f gNF + f K5) ∧
    regB m gHead f gL7 = m (f gNF + f K5 + f K2) := by
  simp only [gHead, regB, regI, upd, gX, gNF, gBase, gK, gI, gA4, gR5, gL7, K4, K5, K2, ALLOC, sw]
  grind

theorem gHead_other (h : ¬ GSet q) : regB m gHead f q = f q :=
  regB_other m gHead f fun i hi => by
    simp only [gHead, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]

end

set_option maxRecDepth 20000 in
/-- **The gather**: the normalised arcs of the listed regions, in order, at the allocator. -/
theorem gather_irs
    (hI : IInv W c₀ c) (hK : Consts c₀) (hctx : ChainCtx P W c dsc C)
    (hd : 240000 ≤ dsc ∧ dsc < 250000 ∧ ¬ GSet dsc)
    (hP : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
    (hNW : NFWithin c.nmem B E N) (hB : c.nreg gNF = B) (hE : E ≤ c.nreg ALLOC)
    (hrs : ∀ r ∈ rs, r < N.nRegions)
    (hL : ∀ j, j < rs.length → c.nmem (c.nreg gL + j) = rs.getD j 0)
    (hLA : c.nreg gL + rs.length ≤ c.nreg ALLOC) (hC : c.nreg gC = rs.length)
    (hroom : c.nreg ALLOC + gatherK N rs ≤ W) :
    IRS P W c₀ (gather dsc) c (gatherK N rs)
      (fun c' => GW C.model P.sheared N c c' (regArcs N rs) ∧ ChainCtx P W c' dsc C) := by
  have hK₀ := hK.fix hI
  obtain ⟨k0⟩ := hK₀
  obtain ⟨b1, -⟩ := Restore.nf_bounds hNW
  refine IRS.mono (K := gHead.length + (gPot N rs 0 + 2)) (IRS.seq (IRS.block gHead hI (by
      simp only [gHead, okB, okI, regI, upd, gX, gNF, gBase, gK, gI, gA4, gR5, gL7, K4, K5, K2,
        ALLOC, sw]
      grind)) ?_)
    (by simp [gHead, gatherK, gPot]; omega) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  obtain ⟨vB, vK, vI, vA4⟩ := gHead_val c.nmem c.nreg
  set c₁ := { c with nreg := regB c.nmem gHead c.nreg } with hc₁
  have ko : agreesOn q c₁ c, ¬ GSet q := fun q hq => auto gHead_other
  have_hA1
  have hGW1 : GW C.model P.sheared N c c₁ (regArcs N (rs.take (c₁.nreg gI))) := by
    refine ⟨vB, vK, by grind [regArcs], fun k hk => by grind [regArcs],
      by grind, by grind, ?_, ?_, ?_⟩
    all_goals grind
  have hctx₁ := auto hctx.transport (ko _ hd.2.2) _ hA1.ge
  have hgC : ∀ c', GW C.model P.sheared N c c' (regArcs N (rs.take (c'.nreg gI))) →
      c'.nreg gC = rs.length := fun c' hg => by
    rw [auto hg.2.2.2.2.2.1 gC (not_oracle_sw (by grind) (by grind)), hC]
  refine (IRS.whileP (fun c' => GW C.model P.sheared N c c' (regArcs N (rs.take (c'.nreg gI))) ∧
      c'.nreg gI ≤ rs.length ∧ ChainCtx P W c' dsc C) (fun c' => gPot N rs (c'.nreg gI))
    (fun c' hI' ⟨hg, hle, hc'⟩ hlt hr' => ?_) hI₁ (by grind)
    (by rw [hA1, show c₁.nreg gI = 0 from vI]; unfold gatherK at hroom; grind [gPot])).mono le_rfl ?_
  · rw [hgC c' hg] at hlt
    refine ⟨regK (N.region (rs.getD (c'.nreg gI) 0)).arcs.length,
      (gReg_irs hI' hK hd hP hNF hNW hB hE hrs hL hLA hg hc' hlt (by rw [gPot_succ N rs hlt] at hr'; omega)).mono le_rfl ?_⟩
    grind [gPot_succ]
  grind
