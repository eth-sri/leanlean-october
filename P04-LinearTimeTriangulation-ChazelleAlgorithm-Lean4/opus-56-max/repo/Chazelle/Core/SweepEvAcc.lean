module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvMapR

/-!
# The sweep (WP-D), stage 3: the far-end test and the walk edge of a candidate (RAM)

* `farChk`: the abscissae of the hit (arrival position `(eA + 1, eA + 2)` of `M₁`) and of the far
  end `(oFE, oFC)` of the chord (in `M₂`), compared in the direction `oD`: the bit `cFr`.
* `mapE`: the walk edge `mEdge d` of `M` from `ψ d` (`cPs`): `cME`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepPrim SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {J : Merge.Junction}

def cAW : ℕ := sw 2264
def cAF : ℕ := sw 2268
def cFr : ℕ := sw 2272

attribute [grind =] cAW cAF cFr

/-- **The far-end test.** -/
def farChk : Stmt :=
  callAbs CD₁ (eA + 1) (eA + 2) cAW ;; callAbs (sw 21) oFE oFC cAF ;;
    .ifLtN K0 oD (callAbsCmp cAW cAF cFr) (callAbsCmp cAF cAW cFr)

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

section
variable (hI : IInv W c₀ c)
include hI

set_option maxRecDepth 100000 in
/-- **The far-end test**: `cFr = 1` iff the hit is before the far end in the direction `oD`. -/
theorem farChk_irs (hK₀ : Consts c₀)
    (hctx1 : ChainCtx P W c CD₁ J.left) (hctx2 : ChainCtx P W c (sw 21) J.right)
    (he1 : c.nreg (eA + 1) < J.left.model.W.n)
    (hpp1 : J.left.model.ProperPos P.sheared P.n ⟨c.nreg (eA + 1), c.nreg (eA + 2)⟩)
    (hy1 : |(J.left.model.pos P.sheared ⟨c.nreg (eA + 1), c.nreg (eA + 2)⟩).2| <
      J.left.radius)
    (he2 : c.nreg oFE < J.right.model.W.n)
    (hpp2 : J.right.model.ProperPos P.sheared P.n ⟨c.nreg oFE, c.nreg oFC⟩)
    (hy2 : |(J.right.model.pos P.sheared ⟨c.nreg oFE, c.nreg oFC⟩).2| < J.right.radius)
    (hD : c.nreg oD ≤ 1) (hroom : c.nreg ALLOC + 34000 ≤ W) :
    IRS P W c₀ farChk c 34000 (fun c' =>
      BitIs c' cFr (if c.nreg oD = 1 then
          (J.left.model.pos P.sheared ⟨c.nreg (eA + 1), c.nreg (eA + 2)⟩).1 <
            (J.right.model.pos P.sheared ⟨c.nreg oFE, c.nreg oFC⟩).1
        else (J.right.model.pos P.sheared ⟨c.nreg oFE, c.nreg oFC⟩).1 <
            (J.left.model.pos P.sheared ⟨c.nreg (eA + 1), c.nreg (eA + 2)⟩).1) ∧
      EFr (fun r => cAW ≤ r ∧ r ≤ cFr) c c') := by
  have hPW : P.n + 3 ≤ W := by have := hctx1.2.1; grind
  set x₁ := (J.left.model.pos P.sheared ⟨c.nreg (eA + 1), c.nreg (eA + 2)⟩).1 with hx₁
  set x₂ := (J.right.model.pos P.sheared ⟨c.nreg oFE, c.nreg oFC⟩).1 with hx₂
  refine IRS.seq (K₂ := 17293) (auto callAbs_irs) ?_ |>.mono
    (by norm_num) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨hr₁, k₁, ha₁, hm₁⟩
  have kk₁ : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → (r < cAW ∨ cAW + 3 < r) :=
    fun r h1 h2 h3 => auto k₁ r (not_oracle_sw h1 h2)
  have eFE : c₁.nreg oFE = c.nreg oFE := by grind
  refine IRS.seq (K₂ := 586) (auto callAbs_irs hI₁ (auto hctx2.transport)) ?_ |>.mono
    (by norm_num) fun _ h => h
  rintro c₂ hI₂ hA₂ hA₂' ⟨hr₂, k₂, ha₂⟩
  rw [eFE, show c₁.nreg oFC = c.nreg oFC by grind] at hr₂
  have kk₂ : agreesOn r c₂ c₁, 240000 ≤ r → r < 250000 → (r < cAF ∨ cAF + 3 < r) :=
    fun r h1 h2 h3 => auto k₂ r (not_oracle_sw h1 h2)
  have hr₁' : AbsRec P c₂ cAW x₁ J.left.radius :=
    auto ShotList.absRec_copy hr₁ ((by grind))
  rw [show J.right.radius = J.left.radius from rfl] at hr₂
  have eD : c₂.nreg oD = c.nreg oD := by
    grind
  have k02 := (hK₀.fix hI₂).1
  have fr3 : ∀ c', (agreesOn r c' c₂, bandOf r ∉ oracleBands → r ≠ cFr → r ≠ ALLOC) →
      c₂.nreg ALLOC ≤ c'.nreg ALLOC → (sameBelow (c₂.nreg ALLOC) c'.nmem c₂.nmem) →
      EFr (fun r => cAW ≤ r ∧ r ≤ cFr) c c' := fun c' k₃ ha₃ hm₃ =>
    (show EFr (fun r => cAW ≤ r ∧ r ≤ cFr) c c₂ by
      grind [EFr]).trans ⟨by grind, ha₃, hm₃⟩
  by_cases hd : c₂.nreg K0 < c₂.nreg oD
  · rw [k02, eD] at hd
    have hd1 : c.nreg oD = 1 ∨ 1 < c.nreg oD := by omega
    refine IRS.mono (auto IRS.ifT _ (auto callAbsCmp_irs hI₂ hctx1.1)) (by norm_num) ?_
    rintro c' ⟨hb, k₃, ha₃, hm₃⟩
    refine ⟨by grind, auto fr3 c'⟩
  · rw [k02, eD] at hd
    have h0 : c.nreg oD ≠ 1 := by omega
    refine IRS.mono (auto IRS.ifF _ (auto callAbsCmp_irs hI₂ hctx1.1)) (by norm_num) ?_
    rintro c' ⟨hb, k₃, ha₃, hm₃⟩
    refine ⟨by grind, auto fr3 c'⟩

/-! ## The walk edge -/

set_option maxRecDepth 100000 in
/-- **The walk edge of `M`**: `cME := (cGL + cPs) mod n` (`cGL, cPs < n`). -/
theorem mapE_irs (hM₀ : MapK J c₀)
    (hps : c.nreg cPs < J.whole.model.W.n) (hW : 2 * J.whole.model.W.n ≤ W) :
    IRS P W c₀ mapE c 4 (fun c' =>
      c'.nreg cME = ((gW J + Lst J) % J.whole.model.W.n + c.nreg cPs) %
        J.whole.model.W.n ∧
      keeps c' c [cME] ∧ c'.nmem = c.nmem) := by
  have hM := hM₀.fix hI
  have hgl : (gW J + Lst J) % J.whole.model.W.n < J.whole.model.W.n :=
    auto Nat.mod_lt
  refine IRS.seq (K₁ := 1) (K₂ := 3) (IRS.block [.addN cME cGL cPs] hI
    ⟨⟨by grind, by rw [hM.gl]; omega⟩, trivial⟩) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₁ hI₁ - - rfl
  obtain ⟨c₂, k₂, hk₂, ex₂, v₂, o₂⟩ := condSub_exec (P := P) hI₁.hw cME cME cNW
  refine (auto irs_of_out).mono le_rfl ?_
  rintro c' rfl
  obtain ⟨or₂, -, om₂, -⟩ := o₂
  simp only [regB, regI, upd_same] at v₂
  rw [show upd c.nreg cME (c.nreg cGL + c.nreg cPs) cNW = J.whole.model.W.n by
      rwd [upd_other, hM.nw], hM.gl] at v₂
  refine ⟨?_, fun r hr => ?_, om₂⟩
  · rw [v₂]
    by_cases h : (gW J + Lst J) % J.whole.model.W.n + c.nreg cPs < J.whole.model.W.n
    · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
    · rw [ite_eq_right h]
      generalize hX : (gW J + Lst J) % J.whole.model.W.n + c.nreg cPs = X at h ⊢
      rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
  · rw [auto or₂ r]
    simp_regB

end

/-! ## The table write -/

def cTB : ℕ := sw 661
def cTA : ℕ := sw 2273

attribute [grind =] cTB cTA

/-- The address of the table record of the end `oS` of chord `oK`. -/
def tabAddrL : List Instr :=
  [.copyN cTA cTB, .addN cTA cTA oK, .addN cTA cTA oK, .addN cTA cTA oK, .addN cTA cTA oK,
    .addN cTA cTA oK, .addN cTA cTA oK, .addN cTA cTA oS, .addN cTA cTA oS, .addN cTA cTA oS]

/-- **The table write**: `(1, cME, eA + 2)` at `cTB + 3 (2 oK + oS)`. -/
def tabW : Stmt :=
  block tabAddrL ;; .instr (.storeN cTA K1) ;; block [.addN cTA cTA K1] ;;
    .instr (.storeN cTA cME) ;; block [.addN cTA cTA K1] ;; .instr (.storeN cTA (eA + 2))

theorem tabAddrL_val (m f : ℕ → ℕ) :
    regB m tabAddrL f cTA = f cTB + 3 * (2 * f oK + f oS) ∧
      ∀ q, q ≠ cTA → regB m tabAddrL f q = f q := by
  refine ⟨?_, fun q hq => regB_other _ _ _ fun i hi => by
    simp only [tabAddrL, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]⟩
  simp only [tabAddrL, regB, regI, upd_same, upd_other _ _ _ (show oK ≠ cTA by grind), upd_other _ _ _ (show oS ≠ cTA by grind)]
  ring

set_option maxRecDepth 100000 in
/-- **The table write.** -/
theorem tabW_irs (hI : IInv W c₀ c) (hK₀ : Consts c₀) (hT : c₀.nreg ALLOC ≤ c.nreg cTB)
    (hW : c.nreg cTB + 3 * (2 * c.nreg oK + c.nreg oS) + 2 ≤ W) :
    IRS P W c₀ tabW c 16 (fun c' =>
      c'.nmem = upd (upd (upd c.nmem (c.nreg cTB + 3 * (2 * c.nreg oK + c.nreg oS)) 1)
        (c.nreg cTB + 3 * (2 * c.nreg oK + c.nreg oS) + 1) (c.nreg cME))
        (c.nreg cTB + 3 * (2 * c.nreg oK + c.nreg oS) + 2) (c.nreg (eA + 2)) ∧
      keeps c' c [cTA]) := by
  have k1 := (hK₀.fix hI).2.1
  set A := c.nreg cTB + 3 * (2 * c.nreg oK + c.nreg oS) with hA
  obtain ⟨va⟩ := tabAddrL_val c.nmem c.nreg
  have nK1 : K1 ≠ cTA := by grind
  refine IRS.seq (K₂ := 6) (IRS.block tabAddrL hI (by
      simp only [tabAddrL, okB, okI, regI, upd_same, upd_other _ _ _ (show oK ≠ cTA by grind), upd_other _ _ _ (show oS ≠ cTA by grind)]
      grind)) ?_
  rintro c₁ hI₁ - - hc1
  have a1 : c₁.nreg cTA = A := by rw [hc1]; omega
  have o1 : keeps c₁ c [cTA] := fun q hq => by rw [hc1]; grind
  refine IRS.seq (K₂ := 5) (auto IRS.store) ?_
  rintro c₂ hI₂ - - hc2
  have r2 : c₂.nreg = c₁.nreg := by grind
  refine IRS.seq (K₂ := 4) (IRS.block [.addN cTA cTA K1] hI₂
    ⟨⟨by grind, by grind⟩, trivial⟩) ?_
  rintro c₃ hI₃ - - hc3
  have a3 : c₃.nreg cTA = A + 1 := by
    rw [hc3]; simp only [regB, regI, upd_same]; grind
  have o3 : keeps c₃ c [cTA] := fun q hq => by
    rw [hc3]; simp only [regB, regI]; grind
  refine IRS.seq (K₂ := 3) (auto IRS.store) ?_
  rintro c₄ hI₄ - - hc4
  have r4 : c₄.nreg = c₃.nreg := by grind
  refine IRS.seq (K₂ := 2) (IRS.block [.addN cTA cTA K1] hI₄
    ⟨⟨by grind, by grind⟩, trivial⟩) ?_
  rintro c₅ hI₅ - - hc5
  have a5 : c₅.nreg cTA = A + 2 := by
    rw [hc5]; simp only [regB, regI, upd_same]; grind
  have o5 : keeps c₅ c [cTA] := fun q hq => by
    rw [hc5]; simp only [regB, regI]; grind
  refine (IRS.store hI₅ (by omega)).mono (by norm_num) ?_
  rintro c' hc'
  rw [hc']
  grind
