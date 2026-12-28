module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopM1C2

/-!
# The sweep (WP-D), stage 2: the candidate of `C₁` of a stop origin, the wall and shared codes
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam SweepStop
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {K : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- The post of the candidate of `C₁`. -/
def M1Post (P : Polygon) (J : Merge.Junction) (N : NF) (c c' : Config) : Prop :=
  ResOK P J.left (J.stOrig P.sheared N (c.nreg oKd) (c.nreg oKk) (c.nreg oB)) (dirOf (c.nreg oB))
    (J.left.FreeAt (J.stOrig P.sheared N (c.nreg oKd) (c.nreg oKk) (c.nreg oB)) (dirOf (c.nreg oB)) ∧
      (J.stOrig P.sheared N (c.nreg oKd) (c.nreg oKk) (c.nreg oB)).2 ≤ J.left.top.2) r1F c' ∧
    EFr M1R c c'

theorem m1c_efr {X Y Z : ℕ → Prop} {c₁ c₂ : Config} (h₁ : EFr X c c₁) (h₂ : EFr Y c₁ c₂)
    (hX : ∀ r, X r → Z r) (hY : ∀ r, Y r → Z r) : EFr Z c c₂ :=
  ⟨fun r a b d => (auto h₂.1 r).trans (auto h₁.1 r),
    h₁.2.1.trans h₂.2.1, fun a ha => (h₂.2.2 a (by have := h₁.2.1; omega)).trans (h₁.2.2 a ha)⟩

/-- The local-hit registers, the save registers `r1F …` lie in `M1R`. -/
theorem lhsw_m1r (r : ℕ) (h : LHSW r1F r) : M1R r := by
  grind

/-- The local-hit inputs lie in `M1R`. -/
theorem lin_m1r (r : ℕ) (h : r = lE ∨ r = lH ∨ r = lD) : M1R r := by
  grind

theorem efr_lin (c : Config) (l : List Instr)
    (h : ∀ q, q ≠ lE → q ≠ lH → q ≠ lD → regB c.nmem l c.nreg q = c.nreg q) :
    EFr (fun r => r = lE ∨ r = lH ∨ r = lD) c { c with nreg := regB c.nmem l c.nreg } := by
  grind [EFr]

theorem dr_m1 : DR MD₁ ∧ DR CD₁ ∧ DR (sw 3) ∧ DR (sw 33) := by
  grind

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
include E hI

/-- The walk length of `C₁` at `sw 33`. -/
theorem m1c_n33 :
    c.nreg (sw 33) = 2 * J.left.m + 7 := by
  obtain ⟨H₀, -, hst⟩ := E.hst
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h33, -⟩ := hst
  rw [auto hI.hin]; omega

set_option maxRecDepth 20000 in
/-- **The wall code.** -/
theorem m1cK1_irs
    (hD : OrgD P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB))
    (hpos : OrgPos P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB) (c.nreg oPE) (c.nreg oPH))
    (hk : c.nreg oKd = 1)
    (hK : lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 10 ≤ K)
    (hroom : c.nreg ALLOC + K ≤ W) :
    IRS P W c₀ (m1cK1 sh) c K (M1Post P J N₂ c) := by
  obtain ⟨hbx, hlt, hpp, hz, hy⟩ := m1c_wall E.hP E.hNF₂ (hk ▸ hD.ok) (hk ▸ hpos)
  have hb := (hk ▸ hD.ok).2.1
  obtain ⟨v1, v2, v3, vo⟩ := m1cL1_val c.nmem c.nreg
  obtain ⟨d1, d2, d3, d4⟩ := dr_m1
  unfold m1cK1 M1Post
  rw [hk]
  refine (IRS.seq (K₁ := 3) (K₂ := lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 7)
    ((IRS.block m1cL1 hI (m1cL_ok _ _).2).mono (by simp [m1cL1]) fun _ h => h) ?_).mono
    (by omega) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  have eA : regB c.nmem m1cL1 c.nreg ALLOC = c.nreg ALLOC :=
    by grind
  refine (lhSave_irs
    (Gd := J.left.FreeAt (J.stOrig P.sheared N₂ 1 (c.nreg oKk) (c.nreg oB)) (dirOf (c.nreg oB)) ∧
      (J.stOrig P.sheared N₂ 1 (c.nreg oKk) (c.nreg oB)).2 ≤ J.left.top.2)
    E.hsh E.hBs E.hXl d1 d2 d3 d4 (by grind) hI₁ E.hK E.hG E.hWh (mctx1 E hI₁)
    E.hP E.hNF₁ E.hX E.hcap E.hOk₁ E.hsg₁ E.hdeg₁ (by
      have := m1c_n33 E hI₁; omega) v1 v2 (by grind)
    hlt hpp (Or.inl hbx) (by grind) (by grind) ?_
    (by omega)).mono le_rfl ?_
  · grind
  · rintro c' ⟨hres, hfr⟩
    rw [show ({ c with nreg := regB c.nmem m1cL1 c.nreg } : Config).nreg lD = c.nreg oB from v3, hz] at hres
    exact ⟨hres, auto m1c_efr (efr_lin c m1cL1 vo)⟩

end

theorem efr_noRes {c c' : Config} (h : keeps c' c [r1F])
    (hm : c'.nmem = c.nmem) : EFr M1R c c' :=
  ⟨by grind,
    by grind, by grind⟩

set_option maxRecDepth 20000 in
/-- **The shared code.** -/
theorem m1cK0_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hD : OrgD P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB))
    (hk : c.nreg oKd = 0)
    (hK : lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 35020 ≤ K)
    (hroom : c.nreg ALLOC + K ≤ W) :
    IRS P W c₀ (m1cK0 sh) c K (M1Post P J N₂ c) := by
  have hb := hD.ok.2.1
  obtain ⟨H₀, -, hst⟩ := E.hst
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h45, -⟩ := hst
  have e46 : c.nreg (sw 46) = cstL J 1 := by
    rw [auto hI.hin]; grind
  obtain ⟨sl, spp, spos⟩ := Cand1.shared_posL E.hP P.sheared P.n
  have_k0
  have hshL := J.shared_mem_left
  have hsy := absy_lt J.left hshL
  have hst1 := J.left.snd_le_top_of_mem_set hshL
  obtain ⟨d1, d2, d3, d4⟩ := dr_m1
  obtain ⟨R, hRd⟩ : ∃ R, R = lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) := by grind
  rw [← hRd] at hK
  unfold m1cK0 M1Post
  rw [hk, stOrig_zero]
  refine (IRS.seq
    (K₂ := R + 12)
    (auto callArr_irs hI (E.ctx1' hI)) ?_).mono (by omega) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨⟨hf1, harr, hnarr⟩, hfr1, hal1, hm1⟩
  rw [e46, k0, spos] at harr hnarr
  have m1o_m1r : ∀ r, (r = m1o ∨ r = m1o + 1 ∨ r = m1o + 2) → M1R r := by
    intro r h; unfold m1o at h; unfold M1R; unfold sw at h ⊢; omega
  have eB : c₁.nreg oB = c.nreg oB := auto hfr1 _ (not_oracle_sw (by grind)
    (by grind))
  refine (IRS.ite (K := R + 10) (fun h1 => ?_) fun h1 => ?_).mono
    (by omega) fun _ h => h
  · obtain ⟨hpn, hppA, hA⟩ := auto harr
    obtain ⟨v1, v2, v3, vo⟩ := m1cL0_val c₁.nmem c₁.nreg
    refine (IRS.seq (K₁ := 3)
      (K₂ := R + 7)
      ((IRS.block m1cL0 hI₁ (m1cL_ok _ _).1).mono (by simp [m1cL0]) fun _ h => h) ?_).mono
      (by omega) fun _ h => h
    rintro c₂ hI₂ - - rfl
    have eA : regB c₁.nmem m1cL0 c₁.nreg ALLOC = c₁.nreg ALLOC :=
      auto vo
    have hpt : J.left.model.pos P.sheared ⟨c₁.nreg (m1o + 1), c₁.nreg (m1o + 2)⟩ =
        J.shared := hA.2.2.2.1
    have hsec := hA.2.2.2.2
    refine (lhSave_irs (x := ⟨c₁.nreg (m1o + 1), c₁.nreg (m1o + 2)⟩)
      (Gd := J.left.FreeAt J.shared (dirOf (c.nreg oB)) ∧ J.shared.2 ≤ J.left.top.2)
      E.hsh E.hBs E.hXl d1 d2 d3 d4 (by grind) hI₂ E.hK E.hG E.hWh (mctx1 E hI₂)
      E.hP E.hNF₁ E.hX E.hcap E.hOk₁ E.hsg₁ E.hdeg₁ (by
        have := m1c_n33 E hI₂; omega) v1 v2
      (by grind)
      hpn hppA (auto posClass_of hpn hppA.1 hppA.2.1) (by grind) (by grind) ?_
      (by grind)).mono (by omega) ?_
    · grind
    · rintro c' ⟨hres, hfr⟩
      rw [show ({ c₁ with nreg := regB c₁.nmem m1cL0 c₁.nreg } : Config).nreg lD =
          c.nreg oB by grind, hpt] at hres
      exact ⟨hres, auto m1c_efr ⟨by grind, hal1, hm1⟩ (m1c_efr (efr_lin c₁ m1cL0 vo) hfr lin_m1r lhsw_m1r) m1o_m1r⟩
  · rw [(E.hK.fix hI₁).1] at h1
    refine (m1c_noRes (C := J.left) (a := J.shared) (σ := dirOf (c.nreg oB)) hI₁ (show ¬ (J.left.FreeAt J.shared (dirOf (c.nreg oB)) ∧ J.shared.2 ≤ J.left.top.2) by
        intro g
        obtain ⟨p, t, hA⟩ := (freeAt_iff_arr J.left E.hP (SweepStop.dirOf_cases' (c.nreg oB)) (Or.inl hshL)).1 g.1
        exact auto hnarr _ p t)).mono
      (by omega) ?_
    rintro c' ⟨hres, hk', hm'⟩
    exact ⟨hres, auto m1c_efr ⟨by grind, hal1, hm1⟩ (efr_noRes hk' hm') m1o_m1r⟩
