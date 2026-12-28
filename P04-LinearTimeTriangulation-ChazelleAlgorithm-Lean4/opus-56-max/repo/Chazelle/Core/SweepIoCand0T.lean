module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoCand0S

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `0`, the shared vertex and the main
class

* `sharedS sh`: the arrival position of the shared vertex in the model of `C₂` (`callArr` on
  `sw 21` at `(cstR 1, qH)`), then the local hit there (`shared_irs`);
* `mainS lab0 candC sh`: the symbolic point of the query point (`callSym` into `sO`), the label
  candidates (`Lab0Spec`), the stop and table candidates (`S0CandSpec`); complete by
  `Side0MathSpec` (`main_irs`).
* `Lab0Body`, `S0Body`: the bodies of the contracts `Lab0Spec`, `S0CandSpec`.
-/

namespace Chazelle.Core.SweepIo

open Machine Programs SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## The bodies of the part contracts -/

/-- The body of `Lab0Spec` for the program `lab0` and the cost constant `κ`. -/
def Lab0Body (lab0 : Stmt → Stmt) (κ : ℕ → ℕ) : Prop :=
  Lab0On lab0 κ

theorem lab0Spec_iff : Lab0Spec ↔ ∃ lab0 κ, Lab0Body lab0 κ := Iff.rfl

/-- The per-query body of `S0CandSpec`. -/
def S0Body (candC : Stmt) (Aux : Polygon → Merge.Junction → NF → Config → Prop) (κ : ℕ → ℕ) :
    Prop :=
  ∀ (P : Polygon) (W : ℕ) (X : MemCtx) (Ok : Polygon → Model → Prop) (J : Merge.Junction)
      (H : Host) (N₁ N₂ : NF) (E : ℕ) (c₀ c : Config) (L : Set ℝ) (z : Point),
      AEnv P W X Ok J H N₁ N₂ E c₀ → Aux P J N₂ c₀ → IInv W c₀ c →
      z ∈ J.left.set → z ≠ J.shared → z.2 ≤ J.right.top.2 →
      J.whole.FreeAt z (dirOf (c.nreg qD)) →
      c.nreg zP < J.whole.model.W.n →
      J.whole.model.ProperPos P.sheared P.n ⟨c.nreg zP, c.nreg zPh⟩ →
      Arrival J.whole.model.W z (-dirOf (c.nreg qD)) (c.nreg zP)
        (J.whole.model.param P.sheared ⟨c.nreg zP, c.nreg zPh⟩) →
      c.nreg bL = 1 → c.nreg bR = 1 →
      AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z (dirOf (c.nreg qD)) L c →
      c.nreg ALLOC + κ (c₀.nreg (sw 6)) * (c₀.nreg TLR + 1) ≤ W →
      IRS P W c₀ candC c (κ (c₀.nreg (sw 6)) * (c₀.nreg TLR + 1))
        fun c' =>
          (∃ L', AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z
              (dirOf (c.nreg qD)) L' c' ∧ L ⊆ L' ∧
            (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ J.whole.OnCB (rayPt z (dirOf (c.nreg qD)) τ))) ∧
            (∀ (rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)), rs.length = rd c₀ bSweep 201 →
              StopRecsAt c₀.nmem (rd c₀ bSweep 200) rs →
              ∀ r ∈ rs, r.1 = c.nreg zP →
                J.whole.model.param P.sheared ⟨r.1, r.2.1⟩ =
                  J.whole.model.param P.sheared ⟨c.nreg zP, c.nreg zPh⟩ →
                dirOf r.2.2.2.2 = -dirOf (c.nreg qD) →
                ∀ τ, 0 < τ → stopOrig J P.sheared N₂ r.2.2.1 r.2.2.2.1 r.2.2.2.2 =
                  rayPt z (dirOf (c.nreg qD)) τ → τ ∈ L') ∧
            (∀ j, j < 2 * N₂.nChords →
              tabOf J P.sheared c₀.nmem (rd c₀ bSweep 302) j =
                some (c.nreg zP, J.whole.model.param P.sheared ⟨c.nreg zP, c.nreg zPh⟩) →
              endDir j = -dirOf (c.nreg qD) → J.endOrigin P.sheared N₂ j ∈ J.right.set →
              J.endOrigin P.sheared N₂ j ≠ J.shared → J.endOrigin P.sheared N₂ j ≠ J.right.top →
              ∀ τ, 0 < τ → J.endOrigin P.sheared N₂ j = rayPt z (dirOf (c.nreg qD)) τ →
                τ ∈ L')) ∧
          PartFr c c'

theorem s0CandSpec_iff : S0CandSpec ↔ ∃ initC candC Aux κ, InitSpec initC Aux κ ∧
    (∀ P W J N₂ c₀ c,
      Aux P J N₂ c₀ → IInv W c₀ c → Aux P J N₂ c) ∧ S0Body candC Aux κ := Iff.rfl

/-! ## The pipeline registers -/

/-- The pipeline registers of a later configuration. -/
theorem pipe8 {c c' : Config} (h : CandFr c c') :
    c'.nreg qE = c.nreg qE ∧ c'.nreg qH = c.nreg qH ∧ c'.nreg qD = c.nreg qD ∧
    c'.nreg zE = c.nreg zE ∧ c'.nreg zP = c.nreg zP ∧ c'.nreg zPh = c.nreg zPh ∧
    c'.nreg bL = c.nreg bL ∧ c'.nreg bR = c.nreg bR :=
  ⟨auto h.pipe,
    auto h.pipe,
    auto h.pipe,
    auto h.pipe,
    auto h.pipe,
    auto h.pipe,
    auto h.pipe,
    auto h.pipe⟩

/-! ## The shared vertex -/

/-- The outputs of the arrival position of the shared vertex (`aO`, `aO + 1`, `aO + 2`). -/
def aO : ℕ := sw 4820

attribute [grind =] aO

/-- **The shared vertex**: its arrival position in the model of `C₂`, then the local hit there. -/
def sharedS (sh : Stmt) : Stmt :=
  callArr (sw 21) (sw 41) qH qD aO ;;
    .ifLtN aO K1 .skip (lhs (sw 31) (sw 4) (sw 34) (aO + 1) 1 sh)

section Steps

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {H : Host} {N₁ N₂ : NF} {E : ℕ} {z : Point}

set_option maxHeartbeats 4000000 in
/-- **The shared vertex** completes the candidates. -/
theorem shared_irs (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands) (hXl : X.CapLocal)
    (hA : AEnv P W X Ok J H N₁ N₂ E c₀) {c' : Config} (hI : IInv W c₀ c') (hQ : QState P J 0 z c)
    (hfr : CandFr c c') {L : Set ℝ} (hst : AccSt P J z c L c')
    (hl : J.left.hitParam z (dirOf (c.nreg qD)) ∈ L) (hzs : z = J.shared)
    (hroom : c'.nreg ALLOC + (35007 + (Klh c₀ F + 2)) ≤ W) :
    IRS P W c₀ (sharedS sh) c' (35007 + (Klh c₀ F + 2)) (fun c'' =>
      CandOut P J z c c'' ∧ CandFr c c'') := by
  have q := q0_of hQ
  obtain ⟨-, eH, eD, -⟩ := pipe8 hfr
  have hz2 : z.2 ≤ J.right.top.2 := by
    rw [hzs, ← J.right_vertex_zero]; exact J.right.vertex_snd_le_top (Nat.zero_le _)
  have hbR := (hQ.hbR.2).2 hz2
  have hS := sideD₂ hA
  have e41 : c'.nreg (sw 41) = cstR J 1 := by
    rw [auto hI.hin]
    obtain_h40
    grind
  obtain ⟨hlt, hpar0, hpos0⟩ := shared_pos₂ hA.hP P.sheared
    (by rw [q.hzh, hzs])
  have hqh : c.nreg qH - 1 + 1 = c.nreg qH := by have := q.hh1; omega
  rw [hqh] at hpar0 hpos0
  have hyS := absy_lt J.right J.shared_mem_right
  refine IRS.seq
    (auto callArr_irs hI (hS.hctx.transport (auto hI.hin) (hI.hm) hI.hA)
      _ _ _
      (by rw [e41, eH]; exact ⟨by grind, by grind, q.hhn⟩)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨harr, fr2, hA2, hm2⟩
  rw [e41, eH, eD] at harr
  unfold ArrAt at harr
  rw [hpos0] at harr
  have hfr₂ := hfr.trans (candFr_of_set (S := fun r => r = aO ∨ r = aO + 1 ∨
      r = aO + 2) (fun r hr => Or.inr (by rcases hr with rfl | rfl | rfl <;> grind <;> omega))
    (by grind) hA2 hm2)
  obtain ⟨-, eH2, eD2, -⟩ := pipe8 hfr₂
  have hk1 := (hA.hK.fix hI₂).2.1
  refine IRS.ite (fun hf => ?_) fun hf => ?_
  · -- no arrival position: impossible, the direction is free for `C₂`
    exfalso
    rw [hk1] at hf
    have hne : c₂.nreg aO ≠ 1 := by omega
    obtain ⟨p⟩ := arrival_of_freeC J.right hA.hP q.hσ (Or.inl (hzs ▸ J.shared_mem_right))
      (freeAt_right_of_whole hz2 q.hfree)
    grind
  · obtain ⟨hp, hpp, hA'⟩ := auto harr.2.1
    rw [← hzs] at hA'
    obtain ⟨hgeo, hposA, hparA⟩ := lhGeo_arr hA' (by have := q.hhn; omega)
      q.hzh hz2 rfl
    rw [hqh] at hgeo hposA hparA
    have hcls := auto posClass_of hp
      (by rw [hparA]; exact hpp.1) (by rw [hparA]; exact hpp.2.1)
    refine (lhs_irs hsh hBs hXl hA hS (by grind) (by grind) hI₂ (R₀ := J.whole.radius)
      hp (by rw [eH2]; exact ⟨by rw [hparA]; exact hpp.1, by rw [hparA]; exact hpp.2.1, q.hhn⟩)
      (by grind) q.hy (by
        have hzr := hzs ▸ J.shared_mem_right
        grind [PosClass]) (by
        rw [eD2]
        exact hst.1.transport fun j hj => by
          rw [auto fr2 _ (not_oracle_sw (by grind) (by grind))]) (by norm_num)
      (by grind [Merge.Junction.ModB]) rfl
      (by grind)).mono le_rfl ?_
    rintro c'' ⟨⟨L', a', s', g', geo'⟩, fr, hA', hm'⟩
    rw [eD2] at a' g' geo'
    rw [eH2] at geo'
    refine ⟨⟨L', a', fun τ hτ => ?_, whole_mem_of_both q.hz1 hz2 q.hσ (s' hl) (geo' hgeo)⟩,
      hfr₂.trans (auto candFr_of_lh)⟩
    rcases g' τ hτ with h | ⟨h1, h2⟩
    · exact hst.2 τ h
    · exact ⟨h1, onCB_right h2⟩
