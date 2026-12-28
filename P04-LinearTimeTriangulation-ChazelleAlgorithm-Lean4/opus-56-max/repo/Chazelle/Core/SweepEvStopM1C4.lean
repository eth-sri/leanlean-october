module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopM1C3

/-!
# The sweep (WP-D), stage 2: the candidate of `C₁` of a stop origin, the top code
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo WalkEmbed SweepRam SweepStop
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {κB K : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}
variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

theorem efr_regs {S Z : ℕ → Prop} {c c' : Config} (hS : ∀ r, S r → Z r)
    (h : agreesOn r c' c, bandOf r ∉ oracleBands → ¬ S r → r ≠ ALLOC)
    (ha : c.nreg ALLOC ≤ c'.nreg ALLOC) (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) :
    EFr Z c c' :=
  ⟨by grind, ha, hm⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The top code.** -/
theorem m1cK2_irs {br : Stmt → Stmt} (hBr : StbBody br κB)
    (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hD : OrgD P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB))
    (hk : c.nreg oKd = 2)
    (hK : 16970 + κB * (N₁.nChords + 1) * (F (c₀.nreg (sw 5)) + 1) ≤ K)
    (hroom : c.nreg ALLOC + K ≤ W) :
    IRS P W c₀ (m1cK2 br sh) c K (M1Post P J N₂ c) := by
  have hb := hD.ok.2.1
  have hK0 := E.hK.fix hI
  have hm2 := J.right.one_le
  obtain ⟨KB, hKBd⟩ : ∃ KB, KB = κB * (N₁.nChords + 1) * (F (c₀.nreg (sw 5)) + 1) :=
    by grind
  rw [← hKBd] at hK
  unfold m1cK2 M1Post
  rw [hk, stOrig_two]
  refine (IRS.seq (K₂ := 251 + (KB + 12))
    (auto SweepIo.callSym_irs hI
      (E.ctx2' hI) _ _
      (by rw [hK0.2.2.1, cm_n]; omega)
      (by rw [hK0.2.2.1, hK0.1]; grind [Core.Model.ProperPos, Model.param])
      (by rw [hK0.2.2.1, hK0.1, SweepStop.right_top_pos _]; exact absy_lt J.right J.right.top_mem_set)
      (Or.inl ⟨by rw [hK0.2.2.1], by rw [hK0.2.2.1]; omega⟩)) ?_).mono
    (by omega) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨sp, hsp, hlt, hev, hfr1, hal1, hm1⟩
  rw [hK0.2.2.1, hK0.1, SweepStop.right_top_pos _] at hev
  have fr1 : EFr M1R c c₁ := auto efr_regs (S := fun r => m1s ≤ r ∧ r ≤ m1s + 3)
  obtain ⟨t1, ht1, ht1l, ht1e⟩ := (E.hO.fix hI₁).t1
  refine IRS.seq
    (auto callKb_irs _ hI₁ E.hG (by have := E.hWh; grind)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨hf2, hiff2, hfr2, hal2, hm2'⟩
  rw [ht1e, hev] at hiff2
  have fr2 : EFr M1R c₁ c₂ := auto efr_regs (S := fun r => r = m1o)
  have hK2 := E.hK.fix hI₂
  have eB : c₂.nreg oB = c.nreg oB := (fun r h1 h2 h3 h4 h5 =>
      (hfr2 r (not_oracle_sw h1 h2) h3 h5).trans (hfr1 r (not_oracle_sw h1 h2) h4 h5)) _ (by grind) (by grind)
    (by grind) (by grind) (by grind)
  refine (IRS.ite (K := KB + 10) (fun h1 => ?_) fun h1 => ?_).mono
    (by omega) fun _ h => h
  · -- above the top of `C₁`: no result
    rw [hK2.1] at h1
    have hab : J.left.top.2 < J.right.top.2 := (auto hiff2.1)
    refine (m1c_noRes (C := J.left) (a := J.right.top) (σ := dirOf (c.nreg oB)) hI₂ (show ¬ (J.left.FreeAt J.right.top (dirOf (c.nreg oB)) ∧
        J.right.top.2 ≤ J.left.top.2) by grind)).mono
      (by omega) ?_
    rintro c' ⟨hres, hk', hm'⟩
    exact ⟨hres, auto m1c_efr (auto m1c_efr fr1 fr2 fun r h => h) (efr_noRes hk' hm')⟩
  · rw [hK2.1] at h1
    have hle : J.right.top.2 ≤ J.left.top.2 := by
      grind [SignTest]
    -- the direction
    refine (IRS.seq (K₁ := 1) (K₂ := KB + 7)
      ((IRS.block [Instr.copyN brOD oB] hI₂ ⟨auto iscr_sw, trivial⟩).mono (by simp) fun _ h => h) ?_).mono
      (by omega) fun _ h => h
    rintro c₃ hI₃ hA₃ hA₃' hc3
    have v3 : c₃.nreg brOD = c.nreg oB := by
      rw [hc3]; simp only [regB, regI, upd_same]; omega
    have vo3 : keeps c₃ c₂ [brOD] :=
      fun q hq => by rw [hc3]; simp only [regB, regI]; grind
    have_hm3
    have hA3eq : c₃.nreg ALLOC = c₂.nreg ALLOC := by grind
    have fr3 : EFr M1R c₂ c₃ :=
      auto efr_regs (S := fun r => r = brOD)
    -- the symbolic point is still at `brOS`
    have kS : ∀ i, i < 3 → c₃.nreg (brOS + i) = c₁.nreg (brOS + i) := fun i hi => by
      rw [auto vo3]
      exact auto hfr2 _ (not_oracle_sw (by grind) (by grind))
    have hab := Cand1.abs_lt_whole J.right.top_mem_set
    have hbr := auto hBr sh Bs F X Ok P W c₀ c₃ J N₁ N₂ E hI₃ sp (symPtIn_copy hsp (auto kS 0) (auto kS 1) (auto kS 2)) hlt
      (by rw [hev]; exact top_not_left E.hP ((hk ▸ hD.ok).2.2.2 rfl))
    rw [← hKBd] at hbr
    refine IRS.seq hbr ?_
    rintro c₄ hI₄ hA₄ hA₄' ⟨g1, gs, gf, gm, ga, gr⟩
    rw [show dirOf (c₃.nreg brOD) = dirOf (c.nreg oB) by grind, hev] at gs gf
    have fr4 : EFr M1R c₃ c₄ :=
      auto efr_regs _
        gr ga gm
    obtain ⟨cv, co⟩ := m1cCp_val c₄.nmem c₄.nreg
    refine (IRS.block m1cCp hI₄ (m1cCp_ok _ _)).mono (by simp [m1cCp]) ?_
    rintro c' rfl
    have fr5 : EFr M1R c₄ { c₄ with nreg := regB c₄.nmem m1cCp c₄.nreg } :=
      auto efr_regs (S := fun r => r1F ≤ r ∧ r ≤ r1F + 6)
    have c0 : ({ c₄ with nreg := regB c₄.nmem m1cCp c₄.nreg }).nreg r1F =
        c₄.nreg brF := by have := auto cv 0; omega
    refine ⟨⟨by omega, fun h1 => ?_, by grind⟩,
      auto m1c_efr (auto m1c_efr (auto m1c_efr fr1 fr2 fun r h => h) (auto m1c_efr fr3 fr4
        fun r h => h) fun r h => h)⟩
    rw [c0] at h1
    obtain ⟨τ, a1, a2, a3, a4, a5, a6, a7⟩ := gs h1
    have c1 : ({ c₄ with nreg := regB c₄.nmem m1cCp c₄.nreg }).nreg (r1F + 1) =
        c₄.nreg (brF + 1) := auto cv 1
    have c2 : ({ c₄ with nreg := regB c₄.nmem m1cCp c₄.nreg }).nreg (r1F + 2) =
        c₄.nreg (brF + 2) := auto cv 2
    refine ⟨τ, a1, a2, by omega, by grind, by grind,
      absRec_transport a6 (auto cv 3) (auto cv 4) (auto cv 5)
        (auto cv 6), by grind⟩
