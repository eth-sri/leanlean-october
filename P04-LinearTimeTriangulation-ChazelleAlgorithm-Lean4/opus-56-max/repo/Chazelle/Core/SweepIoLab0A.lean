module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLab0G

/-!
# The sweep RAM (WP-D), answers: the label candidates of a side-0 query, the binary search

`LSBody lsearch κ`: the body of `S0C.LSearchSpec` for a program `lsearch` and a constant `κ`.
`search_irs`: the target position is the arrival position `(zP, zPh)` of the query point, the
result `t = lsI` is the number of log keys before the key of the target (stated in the memory of
the base configuration).
-/

namespace Chazelle.Core.SweepIo

namespace Lab0

open Machine Machine.Stmt Programs SweepRam Sweep

@[expose] public section

variable {AL G j κL : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **The body of the contract of the binary search.** -/
def LSBody (lsearch : Stmt) (κ : ℕ) : Prop :=
  ∀ (P : Polygon) (W : ℕ) (J : Merge.Junction) (c₀ c : Config),
    IInv W c₀ c → Consts c₀ → ChainCtx P W c (sw 2) J.whole →
    (∀ j, j < c.nreg TLR → c.nmem (c.nreg TBR + j) = 2 ^ j) →
    c.nreg TBR + c.nreg TLR ≤ c.nreg ALLOC →
    c.nreg (sw 301) < 2 ^ c.nreg TLR →
    c.nreg (sw 300) + 7 * c.nreg (sw 301) ≤ c.nreg ALLOC →
    c.nreg (sw 40) < J.whole.model.W.n →
    (∀ j, j < c.nreg (sw 301) → P.PosW J (c.nmem (c.nreg (sw 300) + 7 * j))
      (c.nmem (c.nreg (sw 300) + 7 * j + 1))) →
    P.PosW J (c.nreg S0C.lsxE) (c.nreg S0C.lsxH) →
    (∀ i j, i ≤ j → j < c.nreg (sw 301) →
      S0C.lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40)) ⟨c.nreg S0C.lsxE, c.nreg S0C.lsxH⟩ j →
      S0C.lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40)) ⟨c.nreg S0C.lsxE, c.nreg S0C.lsxH⟩ i) →
    c.nreg ALLOC + κ * (c.nreg TLR + 1) ≤ W →
    IRS P W c₀ lsearch c (κ * (c.nreg TLR + 1)) fun c' =>
      c'.nreg S0C.lsI ≤ c.nreg (sw 301) ∧
      (∀ j, j < c'.nreg S0C.lsI →
        S0C.lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40))
          ⟨c.nreg S0C.lsxE, c.nreg S0C.lsxH⟩ j) ∧
      (∀ j, c'.nreg S0C.lsI ≤ j → j < c.nreg (sw 301) →
        ¬ S0C.lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40))
          ⟨c.nreg S0C.lsxE, c.nreg S0C.lsxH⟩ j) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ S0C.LSet r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem

theorem lsBody_of (h : S0C.LSearchSpec) : ∃ ls κ, LSBody ls κ := h

section Env

variable {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction} {H : Host}
  {N₁ N₂ : NF} {E : ℕ}

/-- The chain descriptor of `C` at `sw 2`. -/
theorem ctxW (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hI : IInv W c₀ c) :
    ChainCtx P W c (sw 2) J.whole := by
  obtain_hJ
  have h0 : ChainCtx P W c₀ (sw 2) J.whole :=
    ⟨hA.hG, hA.hWh, hJWF.2.2.1, ⟨H, hJ.2.2, hA.hostReg⟩, hA.hP, hA.hWm⟩
  exact h0.transport (auto hI.hin) hI.hm hI.hA

/-- The predicate of the search reads only the two words of the record. -/
theorem lsPr_congr {m m' : ℕ → ℕ} {x : WPos}
    (h0 : m' (AL + 7 * j) = m (AL + 7 * j)) (h1 : m' (AL + 7 * j + 1) = m (AL + 7 * j + 1)) :
    S0C.lsPr P J m' AL G x j ↔ S0C.lsPr P J m AL G x j := by
  grind [S0C.lsPr]

/-- The block setting the target of the search. -/
def lsIn : List Instr := [.copyN S0C.lsxE zP, .copyN S0C.lsxH zPh]

/-- **The binary search at the arrival position of the query point.** -/
theorem search_irs {ls : Stmt} (hls : LSBody ls κL)
    (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hI : IInv W c₀ c) {z : Point} (hz : z ∈ J.left.set)
    {σ : ℝ} (hzP : c.nreg zP < J.whole.model.W.n)
    (hpp : J.whole.model.ProperPos P.sheared P.n ⟨c.nreg zP, c.nreg zPh⟩)
    (harr : Arrival J.whole.model.W z σ (c.nreg zP)
      (J.whole.model.param P.sheared ⟨c.nreg zP, c.nreg zPh⟩))
    (hroom : c.nreg ALLOC + (2 + κL * (c₀.nreg TLR + 1)) ≤ W) :
    IRS P W c₀ (block lsIn ;; ls) c (2 + κL * (c₀.nreg TLR + 1)) (fun c' =>
      c'.nreg S0C.lsI ≤ rd c₀ bSweep 301 ∧
      (∀ j, j < c'.nreg S0C.lsI → S0C.lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40))
        ⟨c.nreg zP, c.nreg zPh⟩ j) ∧
      (∀ j, c'.nreg S0C.lsI ≤ j → j < rd c₀ bSweep 301 →
        ¬ S0C.lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) ⟨c.nreg zP, c.nreg zPh⟩ j) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ (sw 4000 ≤ r ∧ r ≤ sw 4021) → r ≠ ALLOC) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have_s
  refine IRS.seq
    (IRS.block lsIn hI ⟨auto s 4020, auto s 4021,
      trivial⟩) ?_
  rintro c₁ hI₁ hA₁ hA₁' rfl
  set c₁ := { c with nreg := regB c.nmem lsIn c.nreg } with hc₁
  have v1 : c₁.nreg S0C.lsxE = c.nreg zP := by
    simp only [hc₁, lsIn, regB, regI, upd, S0C.lsxE, S0C.lsxH, zP, zPh, sw]
    grind
  have v2 : c₁.nreg S0C.lsxH = c.nreg zPh := by
    simp only [hc₁, lsIn, regB, regI, upd, S0C.lsxE, S0C.lsxH, zP, zPh, sw]
    grind
  have vo : keeps c₁ c [S0C.lsxE, S0C.lsxH] := fun q h1 h2 =>
    regB_other _ _ _ (by grind [lsIn, dstI])
  have hfix : agreesOn q c₁ c₀, IFix q := hI₁.hin
  have eTB : c₁.nreg TBR = c₀.nreg TBR := by grind
  have eTL : c₁.nreg TLR = c₀.nreg TLR := by grind
  have e300 : c₁.nreg (sw 300) = rd c₀ bSweep 300 := auto hfix
  have e301 : c₁.nreg (sw 301) = rd c₀ bSweep 301 := auto hfix
  have hlog := hA.hlog
  have hm : sameBelow (c₀.nreg ALLOC) c₁.nmem c₀.nmem := hI₁.hm
  have hlsP : ∀ j, j < rd c₀ bSweep 301 →
      (S0C.lsPr P J c₁.nmem (c₁.nreg (sw 300)) (c₁.nreg (sw 40))
        ⟨c₁.nreg S0C.lsxE, c₁.nreg S0C.lsxH⟩ j ↔
      S0C.lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) ⟨c.nreg zP, c.nreg zPh⟩ j) := by
    grind [S0C.lsPr]
  have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := auto vo
  have h := auto hls P W J c₀ c₁ hI₁ hA.hK (ctxW hA hI₁)
    (fun j hj => by
      rw [eTL] at hj
      rw [eTB, hm _ (by have := hA.hTW; omega)]
      exact hA.htab j hj)
    (by rw [eTB, eTL]; have := hA.hTW; have := hI₁.hA; omega)
    (by rw [e301, eTL]; have := hA.hbigE; omega)
    (by rw [e300, e301]; have := hI₁.hA; omega) (by
      rw [show c₁.nreg (sw 40) = c₀.nreg (sw 40) by grind, S0C.aenv_gW hA]; exact_mod_cast S0C.gW_lt J) (by
      intro j hj
      rw [e301] at hj
      rwd [e300, hm, hm]
      exact S0C.log_posW hA hj) (by exact ⟨hzP, hpp, S0C.query_h6 hz harr⟩) (by
      intro i j hij hj h
      rw [e301] at hj
      rwd [hlsP]
      rw [hlsP j hj] at h
      exact auto S0C.log_mono)
  rw [eTL] at h
  refine h.mono le_rfl ?_
  rintro c' ⟨r1, r2, r3, r4, r5⟩
  rw [e301] at r1
  refine ⟨r1, by grind,
    by grind,
    fun r h1 h2 h3 => ?_, by grind⟩
  rw [auto r4 r]
  exact auto vo r
