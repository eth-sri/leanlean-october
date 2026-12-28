module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoRun
public import Chazelle.Core.SweepPrimArr
public import Chazelle.Core.SweepPrimAbs
public import Chazelle.Core.SweepPrimOff

/-!
# The sweep RAM (WP-D), answers: calls of the primitives

Each primitive of `SweepPrim` (`arrivalPos`, `absKey`, `absCmp`, `offCmp`) reads its inputs from
`50200 …` and writes its outputs from `50210` on.  The wrappers here copy the inputs from
registers of the answer stage, run the primitive, and copy the outputs to scratch registers of
the answer stage (band `bSweep`, from `sw 700` on); their run-step lemmas (`IRS`) state the
primitive's postcondition on the destination registers and that every other register outside
the oracle bands is unchanged.

* `cps`, `regB_cps`: blocks of register copies.
* `ChainCtx`: the facts a primitive needs about the chain descriptor at a register.
* `callArr_irs`, `callAbs_irs`, `callAbsCmp_irs`, `callOff_irs`.
-/

namespace Chazelle.Core

namespace SweepIo

open Machine Machine.Stmt Programs SweepRam SweepPrim
open Chazelle.Chain (sideLeft)

@[expose] public section

/-! ## Blocks of copies -/

variable {r dsc dsc' K : ℕ} {C : Chain}

/-- A block of register copies `d := s`. -/
def cps (l : List (ℕ × ℕ)) : List Instr := l.map fun p => .copyN p.1 p.2

theorem cps_length (l : List (ℕ × ℕ)) : (cps l).length = l.length := by simp [cps]

/-- **The effect of a block of copies** with distinct targets, no source being a target. -/
theorem regB_cps (m : ℕ → ℕ) : ∀ (l : List (ℕ × ℕ)) (f : ℕ → ℕ),
    (l.map Prod.fst).Nodup → (∀ p ∈ l, ∀ q ∈ l, p.2 ≠ q.1) →
    (∀ p ∈ l, regB m (cps l) f p.1 = f p.2) ∧
      ∀ r, r ∉ l.map Prod.fst → regB m (cps l) f r = f r
  | [], f, _, _ => ⟨by grind, fun r _ => rfl⟩
  | (d, s) :: l, f, hnd, hsrc => by
    obtain ⟨ih1⟩ := auto regB_cps m l (upd f d (f s)) (List.nodup_cons.1 hnd).2
    rw [show cps ((d, s) :: l) = .copyN d s :: cps l from rfl]
    simp_regB

/-- The side conditions of a block of copies into scratch registers. -/
theorem okB_cps (W : ℕ) (m : ℕ → ℕ) : ∀ (l : List (ℕ × ℕ)) (f : ℕ → ℕ),
    (∀ p ∈ l, IScr p.1) → okB W m (cps l) f
  | [], _, _ => trivial
  | (d, s) :: l, _f, h => ⟨h (d, s) List.mem_cons_self,
      auto okB_cps W m l⟩

theorem iscr_sw (h1 : 240700 ≤ r) (h2 : r < 250000) : IScr r := by grind

theorem not_oracle_sw (h1 : 240000 ≤ r) (h2 : r < 250000) : bandOf r ∉ oracleBands := by
  rw [band_sw h1 h2]; decide

/-! ## The chain of a descriptor register -/

/-- The facts a primitive needs about the chain descriptor at the address held in register
`dsc`. -/
def ChainCtx (P : Polygon) (W : ℕ) (c : Config) (dsc : ℕ) (C : Chain) : Prop :=
  P.GoodEnv ∧ hostWords P.n ≤ W ∧ ChainWF P (c.nreg ALLOC) c.nmem (c.nreg dsc) ∧
    (∃ H, ChainDescAt c.nmem (c.nreg dsc) P.sheared H C ∧ HostRegular P.n H) ∧ C.P.Simple ∧
    2 * C.m + 7 ≤ W

/-- The chain context transported along a step that keeps the descriptor register, the memory
below the allocator, and does not lower the allocator. -/
theorem ChainCtx.transport {P : Polygon} {W : ℕ} {c c' : Config}
    (h : ChainCtx P W c dsc C) (hr : c'.nreg dsc' = c.nreg dsc)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    ChainCtx P W c' dsc' C := by
  obtain ⟨hG, hW, hwf, ⟨H, hC, hreg⟩, hP⟩ := h
  obtain ⟨hC'⟩ := auto chainDesc_keep
  grind [ChainCtx]

/-- The primitive's precondition from the chain context, at `50200`. -/
theorem primPre_of {P : Polygon} {W : ℕ} {c : Config}
    {Inp : Polygon → ℕ → Chain → Config → Prop} (h : ChainCtx P W c 50200 C) (hin : Inp P W C c) :
    PrimPre Inp P W c := by
  grind [ChainCtx, PrimPre]

/-- The host of a chain context is regular, at any host pointer. -/
theorem ChainCtx.hostReg {P : Polygon} {W : ℕ} {c : Config}
    (h : ChainCtx P W c dsc C) :
    ∀ H', HostAt c.nmem (c.nmem (c.nreg dsc)) H' → HostRegular P.n H' := by
  obtain ⟨-, -, -, ⟨H, hC, hreg⟩, -⟩ := h
  intro H' hH'
  rw [← NFLoc.hostAt_unique hC.1 hH']
  omega

/-! ## A generic call -/

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **Copy in, run a primitive, copy out.** -/
def callP (ins : List (ℕ × ℕ)) (s : Stmt) (outs : List (ℕ × ℕ)) : Stmt :=
  block (cps ins) ;; s ;; block (cps outs)

/-- **The run step of a primitive call**: the inputs are copied to oracle registers, the
primitive meets its contract from there, and the outputs are copied to scratch registers outside
the oracle bands. -/
theorem callP_irs {ins outs : List (ℕ × ℕ)} {s : Stmt} {B' : Finset ℕ}
    {Pre : Polygon → ℕ → Config → Prop} {Post : Polygon → Config → Config → Prop}
    (hs : Meets s B' Pre Post fun _ _ => K) (hB : B' ⊆ oracleBands) (hI : IInv W c₀ c)
    (hin1 : (ins.map Prod.fst).Nodup) (hin2 : ∀ p ∈ ins, ∀ q ∈ ins, p.2 ≠ q.1)
    (hin3 : ∀ p ∈ ins, bandOf p.1 ∈ oracleBands)
    (hout1 : (outs.map Prod.fst).Nodup) (hout2 : ∀ p ∈ outs, ∀ q ∈ outs, p.2 ≠ q.1)
    (hout3 : ∀ p ∈ outs, 240700 ≤ p.1 ∧ p.1 < 250000)
    (hpre : ∀ c₁ : Config, c₁.nmem = c.nmem → c₁.nreg ALLOC = c.nreg ALLOC →
      (∀ p ∈ ins, c₁.nreg p.1 = c.nreg p.2) →
      (agreesOn r c₁ c, r ∉ ins.map Prod.fst) → Pre P W c₁)
    (hroom : c.nreg ALLOC + (ins.length + K + outs.length) ≤ W) :
    IRS P W c₀ (callP ins s outs) c (ins.length + K + outs.length)
      (fun c' => ∃ c₁ c₂, c₁.nmem = c.nmem ∧ (∀ p ∈ ins, c₁.nreg p.1 = c.nreg p.2) ∧
        (agreesOn r c₁ c, r ∉ ins.map Prod.fst) ∧ Post P c₁ c₂ ∧
        (∀ p ∈ outs, c'.nreg p.1 = c₂.nreg p.2) ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → r ∉ outs.map Prod.fst → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  refine (IRS.seq (K₂ := K + outs.length)
    (IRS.block (cps ins) hI (auto okB_cps W _ ins)) ?_).mono
    (by grind [cps_length]) fun _ h => h
  intro c₁ hI₁ hA₁ hA₁' hc₁
  subst hc₁
  obtain ⟨e1, e2⟩ := regB_cps c.nmem ins c.nreg hin1 hin2
  have hA1 :=
    e2 ALLOC fun h => by
      obtain ⟨p, hp, hpa⟩ := List.mem_map.1 h
      have := hin3 p hp
      rw [hpa] at this
      exact auto absurd
  set c₁ := { c with nreg := regB c.nmem (cps ins) c.nreg } with hc₁def
  refine IRS.seq (auto IRS.callO hs hB hI₁ (auto hpre c₁ rfl)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨hpost, -, hm₂⟩
  refine (IRS.block (cps outs) hI₂ (auto okB_cps W _ outs)).mono (by rw [cps_length])
    ?_
  intro c' hc'
  subst hc'
  obtain ⟨f1, f2⟩ := regB_cps c₂.nmem outs c₂.nreg hout1 hout2
  refine ⟨c₁, c₂, rfl, e1, e2, hpost, f1, fun r hr ho hra => ?_, ?_, ?_⟩
  all_goals grind

end

end SweepIo

end Chazelle.Core

namespace Chazelle.Core

namespace SweepIo

open Machine Machine.Stmt Programs SweepRam SweepPrim WalkEmbed
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem primBands_oracle : primBands ⊆ oracleBands := by decide

theorem band5_oracle {r : ℕ} (h1 : 50000 ≤ r) (h2 : r < 60000) : bandOf r ∈ oracleBands := by
  grind

/-! ## `arrivalPos` -/

/-- **The result of an arrival-position call** at registers `f, p, hc`: flag `1` and a proper
arrival position, or flag `0` and no arrival position. -/
def ArrAt (P : Polygon) (C : Chain) (e h ρ f p hc : ℕ) : Prop :=
  f ≤ 1 ∧
    (f = 1 → p < C.model.W.n ∧ C.model.ProperPos P.sheared P.n ⟨p, hc⟩ ∧
      Sweep.Arrival C.model.W (C.model.pos P.sheared ⟨e, h⟩) (-dirOf ρ) p
        (C.model.param P.sheared ⟨p, hc⟩)) ∧
    (f ≠ 1 → ∀ p t, ¬ Sweep.Arrival C.model.W (C.model.pos P.sheared ⟨e, h⟩)
      (-dirOf ρ) p t)

/-- `arrivalPos` on the descriptor `dsc`, the position `(re, rh)`, the reversed direction code
`rd`, with the outputs in `o, o + 1, o + 2`. -/
def callArr (dsc re rh rd o : ℕ) : Stmt :=
  callP [(50200, dsc), (50201, re), (50202, rh), (50203, rd)] arrivalPos
    [(o, 50210), (o + 1, 50211), (o + 2, 50212)]

set_option hygiene false

local macro "have_hres" : tactic => `(tactic| (
    have hres := hpost H C (by rwa [hm, g0])))

set_option maxRecDepth 20000 in
theorem callArr_irs {dsc re rh rd o : ℕ} {C : Chain} (hI : IInv W c₀ c)
    (hctx : ChainCtx P W c dsc C)
    (hr : 240000 ≤ dsc ∧ dsc < 250000 ∧ 240000 ≤ re ∧ re < 250000 ∧ 240000 ≤ rh ∧ rh < 250000 ∧
      240000 ≤ rd ∧ rd < 250000) (ho : 240700 ≤ o ∧ o + 2 < 250000)
    (he : c.nreg re < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n ⟨c.nreg re, c.nreg rh⟩)
    (hy : |(C.model.pos P.sheared ⟨c.nreg re, c.nreg rh⟩).2| < C.radius)
    (hroom : c.nreg ALLOC + 35007 ≤ W) :
    IRS P W c₀ (callArr dsc re rh rd o) c 35007
      (fun c' => ArrAt P C (c.nreg re) (c.nreg rh) (c.nreg rd) (c'.nreg o) (c'.nreg (o + 1))
          (c'.nreg (o + 2)) ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ o → r ≠ o + 1 → r ≠ o + 2 → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  refine (auto callP_irs
      (ins := [(50200, dsc), (50201, re), (50202, rh), (50203, rd)])
      (outs := [(o, 50210), (o + 1, 50211), (o + 2, 50212)]) arrivalPos_meets primBands_oracle hI
      _
      _
      _
      _
      _
      _
      fun c₁ hm hA e1 e2 => by
        simp_mem_cons
        refine primPre_of (auto hctx.transport) ?_
        refine ⟨⟨?_, ?_, ?_⟩, hctx.2.2.2.2.1, hctx.2.2.2.2.2⟩
        all_goals grind).mono (by simp) ?_
  rintro_c
  obtain ⟨g0, g1, g2, g3⟩ := e1
  obtain ⟨k0⟩ := f1
  obtain_H_2
  have_hres
  unfold ArrOut ArrRes at hres
  rw [g1, g2, g3] at hres
  obtain ⟨r1⟩ := hres
  refine ⟨⟨by omega, fun hf => ?_, fun hf => ?_⟩, fun r hr h0 h1 h2 hra => hk r hr
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; omega)
    hra, hA, hm'⟩
  all_goals grind

/-! ## `absKey` and `absCmp` -/

/-- An abscissa record survives a copy of its four words. -/
theorem absRec_transport {c c' : Config} {r r' : ℕ} {x R : ℝ} (h : AbsRec P c r x R)
    (h0 : c'.nreg r' = c.nreg r) (h1 : c'.nreg (r' + 1) = c.nreg (r + 1))
    (h2 : c'.nreg (r' + 2) = c.nreg (r + 2)) (h3 : c'.nreg (r' + 3) = c.nreg (r + 3)) :
    AbsRec P c' r' x R := by
  obtain ⟨hR, h⟩ := h
  refine ⟨hR, ?_⟩
  rcases h with ⟨k, hx⟩ | ⟨k, hx⟩ | ⟨k, hx, s, hs, hl, he⟩
  · grind
  · grind
  · refine Or.inr (Or.inr ⟨by omega, hx, s, ?_, hl, he⟩)
    cases s with
    | vtx i => grind [Config.SymPtIn]
    | onEdge e k => grind [Config.SymPtIn]

/-- `absKey` on the descriptor `dsc` and the position `(re, rh)`, outputs at `o … o + 3`. -/
def callAbs (dsc re rh o : ℕ) : Stmt :=
  callP [(50200, dsc), (50201, re), (50202, rh)] absKey
    [(o, 50210), (o + 1, 50211), (o + 2, 50212), (o + 3, 50213)]

set_option maxRecDepth 20000 in
theorem callAbs_irs {dsc re rh o : ℕ} {C : Chain} (hI : IInv W c₀ c)
    (hctx : ChainCtx P W c dsc C)
    (hr : 240000 ≤ dsc ∧ dsc < 250000 ∧ 240000 ≤ re ∧ re < 250000 ∧ 240000 ≤ rh ∧ rh < 250000)
    (ho : 240700 ≤ o ∧ o + 3 < 250000)
    (he : c.nreg re < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n ⟨c.nreg re, c.nreg rh⟩)
    (hy : |(C.model.pos P.sheared ⟨c.nreg re, c.nreg rh⟩).2| < C.radius)
    (hroom : c.nreg ALLOC + 16707 ≤ W) :
    IRS P W c₀ (callAbs dsc re rh o) c 16707
      (fun c' => AbsRec P c' o (C.model.pos P.sheared ⟨c.nreg re, c.nreg rh⟩).1 C.radius ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → (r < o ∨ o + 3 < r) → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  refine (auto callP_irs
      (ins := [(50200, dsc), (50201, re), (50202, rh)])
      (outs := [(o, 50210), (o + 1, 50211), (o + 2, 50212), (o + 3, 50213)]) absKey_meets
      primBands_oracle hI
      _
      _
      _
      _
      _
      _
      fun c₁ hm hA e1 e2 => by
        simp_mem_cons
        refine primPre_of (auto hctx.transport) ⟨⟨?_, ?_, ?_⟩, ?_⟩
        all_goals grind [ChainCtx.hostReg]).mono (by simp) ?_
  rintro_c
  obtain ⟨g0, g1, g2⟩ := e1
  obtain ⟨k0, k1, k2, k3⟩ := f1
  obtain_H_2
  have_hres
  unfold AbsKeyOut at hres
  rw [g1, g2] at hres
  refine ⟨auto absRec_transport, fun r hr h0 hra => hk r hr
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; omega)
    hra, hA, hm'⟩

/-- `absCmp` of the records at `a … a + 3` and `b … b + 3`, output bit at `o`. -/
def callAbsCmp (a b o : ℕ) : Stmt :=
  callP [(50201, a), (50202, a + 1), (50203, a + 2), (50204, a + 3), (50205, b),
    (50206, b + 1), (50207, b + 2), (50208, b + 3)] absCmp [(o, 50210)]

set_option maxRecDepth 20000 in
theorem callAbsCmp_irs {a b o : ℕ} (hI : IInv W c₀ c) (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
    (hr : 240000 ≤ a ∧ a + 3 < 250000 ∧ 240000 ≤ b ∧ b + 3 < 250000)
    (ho : 240700 ≤ o ∧ o < 250000) {x₁ x₂ R : ℝ} (h₁ : AbsRec P c a x₁ R)
    (h₂ : AbsRec P c b x₂ R) (hroom : c.nreg ALLOC + 269 ≤ W) :
    IRS P W c₀ (callAbsCmp a b o) c 269
      (fun c' => BitIs c' o (x₁ < x₂) ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ o → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hb : ∀ r, 50201 ≤ r → r ≤ 50208 → bandOf r ∈ oracleBands := by grind
  refine (auto callP_irs
      (ins := [(50201, a), (50202, a + 1), (50203, a + 2), (50204, a + 3), (50205, b),
        (50206, b + 1), (50207, b + 2), (50208, b + 3)])
      (outs := [(o, 50210)]) absCmp_meets primBands_oracle hI
      (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          grind)
      (by simp)
      _
      _
      fun c₁ hm hA e1 e2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e1
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := e1
        exact ⟨hG, hW, x₁, x₂, R, auto absRec_transport,
          auto absRec_transport⟩).mono (by simp) ?_
  rintro_c
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := e1
  refine ⟨BitIs.of_eq (hpost x₁ x₂ R (auto absRec_transport) (auto absRec_transport)) f1, by grind, hA, hm'⟩

/-! ## `offCmp` -/

/-- `offCmp` on the descriptor `dsc`, the positions `(ex, hx)`, `(ey, hy)` and the base `g`,
output bits at `o`, `o + 1`. -/
def callOff (dsc ex hx ey hy g o : ℕ) : Stmt :=
  callP [(50200, dsc), (50201, ex), (50202, hx), (50203, ey), (50204, hy), (50205, g)] offCmp
    [(o, 50210), (o + 1, 50211)]

set_option maxRecDepth 20000 in
theorem callOff_irs {dsc ex hx ey hy g o : ℕ} {C : Chain} (hI : IInv W c₀ c)
    (hctx : ChainCtx P W c dsc C)
    (hr : 240000 ≤ dsc ∧ dsc < 250000 ∧ 240000 ≤ ex ∧ ex < 250000 ∧ 240000 ≤ hx ∧ hx < 250000 ∧
      240000 ≤ ey ∧ ey < 250000 ∧ 240000 ≤ hy ∧ hy < 250000 ∧ 240000 ≤ g ∧ g < 250000)
    (ho : 240700 ≤ o ∧ o + 1 < 250000)
    (hex : c.nreg ex < C.model.W.n) (hey : c.nreg ey < C.model.W.n)
    (hg : c.nreg g < C.model.W.n)
    (hpx : C.model.ProperPos P.sheared P.n ⟨c.nreg ex, c.nreg hx⟩)
    (hpy : C.model.ProperPos P.sheared P.n ⟨c.nreg ey, c.nreg hy⟩)
    (h6x : c.nreg hx = 0 → 6 ≤ c.nreg ex) (h6y : c.nreg hy = 0 → 6 ≤ c.nreg ey)
    (hroom : c.nreg ALLOC + 11008 ≤ W) :
    IRS P W c₀ (callOff dsc ex hx ey hy g o) c 11008
      (fun c' =>
        BitIs c' o (off C.model.W.n (c.nreg g)
            (C.model.key P.sheared ⟨c.nreg ex, c.nreg hx⟩) <
          off C.model.W.n (c.nreg g) (C.model.key P.sheared ⟨c.nreg ey, c.nreg hy⟩)) ∧
        BitIs c' (o + 1) (off C.model.W.n (c.nreg g)
            (C.model.key P.sheared ⟨c.nreg ey, c.nreg hy⟩) <
          off C.model.W.n (c.nreg g) (C.model.key P.sheared ⟨c.nreg ex, c.nreg hx⟩)) ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ o → r ≠ o + 1 → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hb : ∀ r, 50200 ≤ r → r ≤ 50205 → bandOf r ∈ oracleBands := by grind
  refine (auto callP_irs
      (ins := [(50200, dsc), (50201, ex), (50202, hx), (50203, ey), (50204, hy), (50205, g)])
      (outs := [(o, 50210), (o + 1, 50211)]) offCmp_meets primBands_oracle hI
      (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          grind)
      _
      _
      _
      fun c₁ hm hA e1 e2 => by
        simp_mem_cons
        refine primPre_of (auto hctx.transport) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hctx.2.2.2.2.2⟩ <;> grind).mono (by simp) ?_
  rintro_c
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := e1
  obtain ⟨k0, k1⟩ := f1
  obtain_H_2
  have_hres
  unfold OffOut at hres
  simp only [g1, g2, g3, g4, g5] at hres
  refine ⟨BitIs.of_eq hres.1 k0, BitIs.of_eq hres.2 k1, fun r hr h0 h1 hra => hk r hr
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; omega)
    hra, hA, hm'⟩
