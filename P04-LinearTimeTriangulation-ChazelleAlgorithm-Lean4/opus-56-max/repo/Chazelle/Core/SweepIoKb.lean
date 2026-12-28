module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoSym

/-!
# The sweep RAM (WP-D), answers: symbolic points and sign tests from the run-step framework

* `callSym dsc re rh o`: the symbolic point of a tour or top position (`symKey_meets`) into
  `o + 1 … o + 3` (flag `o`).
* `callKb a b op o`: the sign-kernel bit `SignTest op (eval a) (eval b) (eval a)` of the symbolic
  points in `a … a + 2` and `b … b + 2` into `o` (`kbit`, with a `Meets` contract `kbit_meets`).
-/

namespace Chazelle.Core.SweepIo

open Machine Programs SweepPrim SignK
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {r r' dsc re rh o op a b : ℕ} {s sa sb : SymPt}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## The symbolic point of a position -/

/-- `absKey` on the descriptor `dsc` and the position `(re, rh)`, outputs into `o … o + 3`. -/
def callSym (dsc re rh o : ℕ) : Stmt :=
  callP [(50200, dsc), (50201, re), (50202, rh)] absKey
    [(o, 50210), (o + 1, 50211), (o + 2, 50212), (o + 3, 50213)]

theorem symPtIn_copy {c c' : Config} (h : c.SymPtIn r s)
    (h0 : c'.nreg r' = c.nreg r) (h1 : c'.nreg (r' + 1) = c.nreg (r + 1))
    (h2 : c'.nreg (r' + 2) = c.nreg (r + 2)) : c'.SymPtIn r' s := by
  cases s with
  | vtx i => grind [Config.SymPtIn]
  | onEdge e hh => grind [Config.SymPtIn]

set_option maxRecDepth 20000 in
/-- **The symbolic point of a tour or top position.** -/
theorem callSym_irs {C : Chain} (hI : IInv W c₀ c)
    (hctx : ChainCtx P W c dsc C)
    (hr : 240000 ≤ dsc ∧ dsc < 250000 ∧ 240000 ≤ re ∧ re < 250000 ∧ 240000 ≤ rh ∧ rh < 250000)
    (ho : 240700 ≤ o ∧ o + 3 < 250000)
    (he : c.nreg re < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n ⟨c.nreg re, c.nreg rh⟩)
    (hy : |(C.model.pos P.sheared ⟨c.nreg re, c.nreg rh⟩).2| < C.radius)
    (hcls : (6 ≤ c.nreg re ∧ c.nreg re < 2 * C.m + 6) ∨
      (c.nreg re = 2 * C.m + 6 ∧ C.model.param P.sheared ⟨c.nreg re, c.nreg rh⟩ = 0))
    (hroom : c.nreg ALLOC + 16707 ≤ W) :
    IRS P W c₀ (callSym dsc re rh o) c 16707
      (fun c' => ∃ sp, c'.SymPtIn (o + 1) sp ∧ sp.Lt P.n ∧
          sp.eval P.sheared = C.model.pos P.sheared ⟨c.nreg re, c.nreg rh⟩ ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → (r < o ∨ o + 3 < r) → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  refine (callP_irs symKey_meets
      primBands_oracle hI
      (by grind)
      (by grind)
      (by grind)
      (by grind)
      (by grind)
      (by grind)
      (fun c₁ hm hA e1 e2 => by
        simp_mem_cons
        refine primPre_of (auto hctx.transport) ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
        · omega
        · grind
        · grind
        · rw [hm, g0]; exact hctx.hostReg
        grind)
      (by omega)).mono (by simp) ?_
  rintro_c
  obtain ⟨g0, g1, g2⟩ := e1
  obtain ⟨k0⟩ := f1
  obtain_H_2
  obtain ⟨-, sp, hsp, hlt, hev⟩ := hpost H C (by rwa [hm, g0])
  rw [g1, g2] at hev
  refine ⟨sp, by grind [symPtIn_copy], hlt, hev, fun r hr h0 hra => hk r hr
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; omega)
    hra, hA, hm'⟩

/-! ## One sign test -/

/-- The precondition of a kernel bit at the slots `10500`, `10503`, `10506`. -/
def KbPre (P : Polygon) (W : ℕ) (c : Config) : Prop :=
  P.GoodEnv ∧ P.n + 3 ≤ W ∧ ∃ sa sb sd, c.SymPtIn 10500 sa ∧ c.SymPtIn 10503 sb ∧
    c.SymPtIn 10506 sd ∧ sa.Lt P.n ∧ sb.Lt P.n ∧ sd.Lt P.n

/-- The postcondition of a kernel bit. -/
def KbPost (op : ℕ) (_P : Polygon) (c c' : Config) : Prop :=
  c'.nreg 10520 ≤ 1 ∧ ∀ sa sb sd, c.SymPtIn 10500 sa → c.SymPtIn 10503 sb →
    c.SymPtIn 10506 sd → (c'.nreg 10520 = 1 ↔ SignTest op (sa.eval (Polygon.sheared _P)) (sb.eval (Polygon.sheared _P))
      (sd.eval (Polygon.sheared _P)))

section
variable (hop : op ≤ 3)
include hop

/-- **Contract of one kernel bit** (at most `241` steps). -/
theorem kbit_meets :
    Meets (kbit 10500 10503 10506 op 10520) {bSign} KbPre (KbPost op) (fun _ _ => 241) := by
  intro P W c hw ⟨hG, hW, sa, sb, sd, ha, hb, hd, la, lb, ld⟩ _
  obtain ⟨c', k, ex, hk, hfr, hle, hiff⟩ := auto kbit_exec (dst := 10520) hG hW c hw _ _
    _ _ hop la lb ld ha hb hd
  refine ⟨c', k, ex, hk, ⟨hle, fun sa' sb' sd' ha' hb' hd' => ?_⟩, NFLoc.frame_of_frameB hfr
    (fun r hr => ?_) k⟩
  · rw [symPtIn_unique ha' ha, symPtIn_unique hb' hb, symPtIn_unique hd' hd]; omega
  · simp only [Bkb, WalkKey.Bk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    refine ⟨?_, ?_⟩
    · rw [show bandOf r = 1 by unfold bandOf; rcases hr with h | h <;> omega]; decide
    · unfold ALLOC; rcases hr with h | h <;> omega

/-- The sign test `op` of the symbolic points at `a` and `b` into `o`. -/
def callKb (a b op o : ℕ) : Stmt :=
  callP [(10500, a), (10501, a + 1), (10502, a + 2), (10503, b), (10504, b + 1), (10505, b + 2),
    (10506, a), (10507, a + 1), (10508, a + 2)] (kbit 10500 10503 10506 op 10520) [(o, 10520)]

set_option maxRecDepth 20000 in
/-- **One sign test.** -/
theorem callKb_irs (hI : IInv W c₀ c) (hG : P.GoodEnv)
    (hW : P.n + 3 ≤ W) (ha : 240000 ≤ a ∧ a + 2 < 250000) (hb : 240000 ≤ b ∧ b + 2 < 250000)
    (ho : 240700 ≤ o ∧ o < 250000) (hsa : c.SymPtIn a sa)
    (hsb : c.SymPtIn b sb) (hla : sa.Lt P.n) (hlb : sb.Lt P.n)
    (hroom : c.nreg ALLOC + 251 ≤ W) :
    IRS P W c₀ (callKb a b op o) c 251 (fun c' =>
      c'.nreg o ≤ 1 ∧
      (c'.nreg o = 1 ↔ SignTest op (sa.eval P.sheared) (sb.eval P.sheared) (sa.eval P.sheared)) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ o → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  refine (callP_irs (kbit_meets hop) (by decide) hI
      (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          grind)
      (by simp)
      (by grind)
      (by grind)
      (fun c₁ hm hA e1 e2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e1
        grind [symPtIn_copy, KbPre])
      (by omega)).mono (by simp) ?_
  rintro_c
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := e1
  obtain ⟨hle, hiff⟩ := hpost
  refine ⟨by omega, by rw [f1]; exact hiff sa sb sa (auto symPtIn_copy) (auto symPtIn_copy)
                                    (auto symPtIn_copy), by grind, hA, hm'⟩
