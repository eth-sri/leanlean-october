module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopM2C2

/-!
# The sweep (WP-D), stage 2: the candidate of `C₂` of a stop origin (task M2, part 3)

The two branches (`m2cS_irs`: shared and top codes; `m2cW_irs`: wall codes) and
**`m2Task : M2Task`** (`κ D = κGen D + 40000`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam Sweep SweepStop
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {P : Polygon} {W : ℕ} {c₀ c : Config}
variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

theorem m2c_regs {r : ℕ} (h : r = m2F ∨ r = m2F + 1 ∨ r = m2F + 2 ∨ r = r2F) : M2R r := by
  grind

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
  (hM : MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) c)
  (hD : OrgD P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB))
  (hpos : OrgPos P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB) (c.nreg oPE) (c.nreg oPH))
include E hI hM hD hpos

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **Shared and top codes.** -/
theorem m2cS_irs
    (hk : c.nreg oKd ≠ 1)
    (hroom : c.nreg ALLOC + m2cK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) ≤ W) :
    IRS P W c₀ (m2cS sh) c (m2cK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)))
      (fun c' => M2Out P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB) c' ∧ EFr M2R c c') := by
  set a := J.stOrig P.sheared N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB) with ha
  obtain ⟨-, ha2, hay, haR, -⟩ := stOrig_facts E.hP E.hNF₂ hD.ok
  have hb := hD.ok.2.1
  obtain ⟨hpe, hpp, -, hpt, -⟩ := hpos
  have hay' : |a.2| < J.right.radius := hay
  have noArr : J.right.FreeAt a (dirOf (c.nreg oB)) → ∃ p t,
      Arrival J.right.model.W a (-dirOf (c.nreg oB)) p t :=
    (arrival_of_freeC J.right E.hP (SweepStop.dirOf_cases' (c.nreg oB)) (Or.inl (haR hk)))
  unfold m2cS m2cK
  unfold m2cK at hroom
  -- 1. the arrival position
  refine IRS.seq (callArr_irs hI (E.ctx2' hI)
    (by grind)
    (by grind) hpe hpp (by grind) (by omega)) ?_
  rintro c₁ hI₁ - hA₁' ⟨hArr, k1, hA1, hm1⟩
  have k1' : agreesOn r c₁ c, bandOf r ∉ oracleBands → ¬ M2R r → r ≠ ALLOC :=
    by grind [m2c_regs]
  have kq : agreesOn q c₁ c, (sw 4000 ≤ q ∧ q < sw 4024) ∨ (sw 0 ≤ q ∧ q < sw 700) :=
    fun q hq => auto k1' q (not_oracle_sw (by grind) (by grind))
      (by unfold M2R; unfold sw at hq ⊢; omega)
  have eB : c₁.nreg oB = c.nreg oB := by grind
  have hK1 := (E.hK.fix hI₁).2.1
  have hM₁ :=
    MCtx.transport hM (fun r hr => by
      grind) hm1 hA1
  obtain ⟨hf1, hf2, hf3⟩ := hArr
  rw [hpt] at hf2 hf3
  by_cases hfl : c₁.nreg m2F < c₁.nreg K1
  · -- no arrival: the empty result
    rw [hK1] at hfl
    have hne : c₁.nreg m2F ≠ 1 := by omega
    have hnf : ¬ J.right.FreeAt a (dirOf (c.nreg oB)) := fun hf => by
      obtain ⟨p, t, hpt'⟩ := noArr hf
      grind
    refine (IRS.ifT (by omega) (auto IRS.reg hI₁
      _
      (Exec.constN hI₁.hw r2F 0 (Nat.zero_le _)))).mono (by omega) ?_
    rintro c₂ rfl
    refine ⟨⟨⟨?_, fun h => ?_, by grind⟩, by grind⟩,
      EFr.trans ⟨k1', hA1, hm1⟩ ⟨fun r h1 h2 h3 => ?_, le_of_eq ?_, by grind⟩⟩
    · grind
    · grind
    · grind [m2c_regs]
    · show c₁.nreg ALLOC = upd c₁.nreg r2F 0 ALLOC
      rwd [upd_other]
  · -- the local hit from the arrival
    rw [hK1] at hfl
    obtain ⟨hpe2, hpp2, harr⟩ := auto hf2
    set x : WPos := ⟨c₁.nreg pE2, c₁.nreg pH2⟩ with hx
    have hxa : J.right.model.pos P.sheared x = a := harr.2.2.2.1
    have hsl : sideLeft J.right.model.W (c₁.nreg pE2)
        (J.right.model.param P.sheared x)
        (rayPt (J.right.model.pos P.sheared x) (dirOf (c₁.nreg oB)) 1) := by
      have := harr.2.2.2.2
      grind
    refine (IRS.ifF (by omega) (auto m2c_lh_irs E hI₁ hM₁ (e := pE2) (h := pH2)
      ⟨by grind, by grind⟩ _ _
      hpe2 hpp2
      (auto posClass_of hpe2 hpp2.1 hpp2.2.1)
      _ _
      (Gd := J.right.FreeAt a (dirOf (c.nreg oB))))).mono le_rfl ?_
    rintro c₂ ⟨hres, hfr⟩
    rw [hxa, eB] at hres
    have k2 : agreesOn q c₂ c₁, q = pE2 ∨ q = pH2 := by
      intro q hq
      refine hfr.1 q (not_oracle_sw (by rcases hq with rfl | rfl <;> grind)
        (by rcases hq with rfl | rfl <;> grind)) ?_
        (by rcases hq with rfl | rfl <;> grind)
      rintro (h | h)
      · rcases hq with rfl | rfl <;> rcases h with h | h | h <;>
          grind
      · rcases hq with rfl | rfl <;> rcases h with (h | h) | h <;>
          grind
    refine ⟨⟨hres, by grind⟩,
      EFr.trans ⟨k1', hA1, hm1⟩ (hfr.mono fun r hr => m2c_M2R_lh' hr)⟩

set_option maxRecDepth 20000 in
/-- **Wall codes.** -/
theorem m2cW_irs
    (hk : c.nreg oKd = 1)
    (hroom : c.nreg ALLOC +
      (3 + (lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 7)) ≤ W) :
    IRS P W c₀ (m2cW sh) c
      (3 + (lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 7))
      (fun c' => M2Out P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB) c' ∧ EFr M2R c c') := by
  set a := J.stOrig P.sheared N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB) with ha
  obtain ⟨-, ha2, hay, -, hax⟩ := stOrig_facts E.hP E.hNF₂ hD.ok
  obtain ⟨hpe, hpp, hcl, hpt, -, hend⟩ := hpos
  have hay' : |a.2| < J.right.radius := hay
  have hsl := m2c_wall_left E.hNF₂ ((hD.ok.2.2.1 hk).1) hD.ok.2.1
  rw [← hend hk] at hsl
  refine (auto m2c_lh_irs E hI hM _
    _ hD.ok.2.1 hpe hpp hcl _
    (Or.inr (by rw [hpt]; exact hax hk)) (Gd := J.right.FreeAt a (dirOf (c.nreg oB)))).mono le_rfl ?_
  rintro c' ⟨hres, hfr⟩
  rw [hpt] at hres
  exact ⟨⟨hres, by omega⟩, auto hfr.mono⟩

end

set_option maxRecDepth 20000 in
/-- **Task M2: the candidate of `C₂`.** -/
theorem m2Task : M2Task := by
  refine ⟨m2c, fun D => κGen D + 40000, ?_⟩
  intro sh Bs F X Ok P W c₀ c J N₁ N₂ E hI hM hD hpos hroom
  have hK := m2cK_le (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))
  have hK1 := (E.hK.fix hI).2.1
  have hr : c.nreg ALLOC + (m2cK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 4) ≤ W :=
    le_trans (Nat.add_le_add_left hK _) hroom
  unfold m2c
  by_cases h0 : c.nreg oKd < c.nreg K1
  · refine (IRS.ifT h0 (m2cS_irs E hI hM hD hpos (by omega) (by omega))).mono ?_
      (by grind)
    grind
  · refine (IRS.ifF h0 (by
        by_cases h2 : c.nreg K1 < c.nreg oKd
        · exact IRS.ifT h2
            (m2cS_irs E hI hM hD hpos (by omega) (by omega))
        · have hle : 3 + (lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 7) ≤
              m2cK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) := by
            grind
          exact (IRS.ifF h2
            (auto (m2cW_irs E hI hM hD hpos (by omega) (by omega)).mono)))).mono ?_ (by grind)
    omega
