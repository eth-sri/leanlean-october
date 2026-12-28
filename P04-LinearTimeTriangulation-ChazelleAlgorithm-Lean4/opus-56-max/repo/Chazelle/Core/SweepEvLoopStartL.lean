module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvLoopStartF

/-!
# The sweep (WP-D), stage 3: the start of the event loop (task L0, RAM part 4)

* `stLab`: when no stop at the start key is anchored (`aF = 0`), the label list is `[V]` for the
  region faced before the end of the right stretch (`vEnd`);
* `stGap`: the gap regions (`GapLab`, case `rδ > 0`);
* `stLog`: the first log record at `lB`, `lC := 1`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo WalkEmbed SweepRam Sweep

@[expose] public section

/-! ## The end of the right stretch -/

theorem dq_end (J : Merge.Junction) :
    dq J.rL1 J.rδ (J.rL1 + J.rL2 - 1) + 1 = J.rL1 + J.rL2 + J.rδ := by
  grind [Merge.Junction.right, Merge.Junction.rL1, Merge.Junction.rL2, Merge.Junction.rδ]

theorem vEnd_eq (J : Merge.Junction) :
    vEnd J = (6 + J.right.tpos 0 + J.rL1 + J.rL2 + J.rδ) % J.right.model.W.n := by
  unfold vEnd
  rw [dq_end]
  grind

/-- The position of the end of the right stretch. -/
def vEndL : List Instr := [.addN zT (sw 41) (sw 42), .addN zT zT (sw 43), .addN zT zT (sw 44)]

def gap1L : List Instr := [.addN zT (sw 41) (sw 42)]

def gap2L : List Instr := [.addN zT (sw 41) (sw 42), .addN zT zT (sw 44)]

/-- **The label `V` at the start** (no anchored stop). -/
def stLab : Stmt :=
  .ifLtN aF K1 (fpos vEndL 0 ;; block [.copyN kL fR, .constN kN 1]) .skip

/-- **The gap regions.** -/
def stGap : Stmt :=
  .ifLtN K0 (sw 44) (fpos gap1L 1 ;; block [.copyN gR fR] ;;
    fpos gap2L 0 ;; block [.copyN (gR + 1) fR, .constN gN 2]) (block [.constN gN 0])

section Prog

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂)
include E

/-- The bounds of the right correspondence. -/
theorem corr_bounds :
    6 + J.right.tpos 0 < J.right.model.W.n ∧
      J.rL1 + J.rδ + J.rL2 ≤ J.right.model.W.n ∧
      2 * J.right.model.W.n ≤ W := by
  have hC := corr_right0 J E.hP E.hNF₂.1.2.1 E.hNF₂.1.1
  refine ⟨hC.hg', hC.hL₂, ?_⟩
  have h1 := E.hWn
  have e1 : J.right.model.W.n = 2 * J.right.m + 7 := cm_n _
  have e2 : J.whole.model.W.n = 2 * J.whole.m + 7 := cm_n _
  grind [Merge.Junction.right, Merge.Junction.whole]

set_option maxRecDepth 20000 in
theorem stLab_irs (hI : IInv W c₀ c)
    (haF : c.nreg aF ≤ 1) (hroom : c.nreg ALLOC + (fposK 3 (c₀.nreg TLR) + 4) ≤ W) :
    IRS P W c₀ stLab c (fposK 3 (c₀.nreg TLR) + 4) (fun c' =>
      (c.nreg aF = 1 → agreesOn q c' c, LblR kN kL q) ∧
      (c.nreg aF ≠ 1 → c'.nreg kN = 1 ∧ c'.nreg kL < N₂.nRegions ∧
        BeforeFaces J.right.model (vEnd J) 0
          (regOf J.right.model P.sheared N₂ (c'.nreg kL))) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ FPR r → ¬ LblR kN kL r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hK₀ := E.hK.fix hI
  obtain ⟨g1, g2, g3, g4, g34⟩ := cst_regs E hI
  obtain ⟨hg'⟩ := corr_bounds E
  refine_ite
  · have h0 : c.nreg aF = 0 := by rw [hK₀.2.1] at h; omega
    refine IRS.seq (auto fpos_irs E hI (by
        simp only [vEndL, okB, okI, regI, upd, zT, sw]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false]
        exact ⟨by grind, by grind, by grind, trivial⟩) (show regB c.nmem vEndL c.nreg zT = 6 + J.right.tpos 0 + J.rL1 + J.rL2 + J.rδ by
        simp only [vEndL, regB, regI, upd, zT, sw]
        grind) (fun q hq =>
        regB_other _ _ _ (by grind [vEndL, dstI])) _
      (le_refl _ |>.trans (by norm_num)) (by simp [vEndL]; omega)) ?_
    rintro c₁ hI₁ hA₁ - ⟨r1, hb1, -, k1, A1, m1⟩
    have hb1' := hb1 rfl
    rw [← vEnd_eq] at hb1'
    refine (IRS.block [.copyN kL fR, .constN kN 1] hI₁ ⟨iscr_sw (by grind)
      (by grind), ⟨by grind,
        by omega⟩, trivial⟩).mono (by simp) ?_
    rintro c' rfl
    have vL : regB c₁.nmem [.copyN kL fR, .constN kN 1] c₁.nreg kL = c₁.nreg fR := by
      simp [regB, regI, upd, kL, kN, fR, sw]
    have vN : regB c₁.nmem [.copyN kL fR, .constN kN 1] c₁.nreg kN = 1 := by
      simp [regB, regI, upd, kN]
    have vo : ∀ q, q ≠ kL → q ≠ kN → regB c₁.nmem [.copyN kL fR, .constN kN 1] c₁.nreg q =
        c₁.nreg q := fun q h1 h2 => by simp [regB, regI, upd_other _ _ _ h1, upd_other _ _ _ h2]
    refine ⟨by omega, by grind,
      fun r hr hfp hlb hra => ?_, ?_, by omega⟩
    · grind
    · show c.nreg ALLOC ≤ regB _ _ _ ALLOC
      rw [auto vo ALLOC]; omega
  · exact IRS.skip hI ⟨by omega, absurd (by rw [hK₀.2.1] at h; omega),
      by omega, le_rfl, by omega⟩

/-- The registers of the gap regions. -/
def GapR (r : ℕ) : Prop := r = gN ∨ r = gR ∨ r = gR + 1

attribute [grind =] GapR

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem stGap_irs (hI : IInv W c₀ c)
    (hroom : c.nreg ALLOC + (fposK 1 (c₀.nreg TLR) + fposK 2 (c₀.nreg TLR) + 5) ≤ W) :
    IRS P W c₀ stGap c (fposK 1 (c₀.nreg TLR) + fposK 2 (c₀.nreg TLR) + 5) (fun c' =>
      c'.nreg gN ≤ 2 ∧ (∀ i, i < c'.nreg gN → c'.nreg (gR + i) < N₂.nRegions) ∧
      (∀ V, J.GapLab (N₂.F J.right.model P.sheared) V →
        ∃ i, i < c'.nreg gN ∧ regOf J.right.model P.sheared N₂ (c'.nreg (gR + i)) = V) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ FPR r → ¬ GapR r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  obtain ⟨g1, g2, g3, g4, g34⟩ := cst_regs E hI
  obtain ⟨hg'⟩ := corr_bounds E
  obtain ⟨hRC, -⟩ := regOf_spec E.hNF₂
  refine_ite
  · have hδ : 0 < J.rδ := by omega
    -- the first gap region
    have hok1 : okB W c.nmem gap1L c.nreg := by
      simp only [gap1L, okB, okI]
      grind
    have hv1 : regB c.nmem gap1L c.nreg zT = 6 + J.right.tpos 0 + J.rL1 := by
      simp only [gap1L, regB, regI, upd_same]; omega
    have hl1 : ∀ q, q ≠ zT → regB c.nmem gap1L c.nreg q = c.nreg q := fun q hq =>
      regB_other _ _ _ (by grind [gap1L, dstI])
    refine IRS.seq (K₁ := fposK 1 (c₀.nreg TLR)) (K₂ := 1 + (fposK 2 (c₀.nreg TLR) + 2))
      (auto fpos_irs E hI (side := 1) hok1 hv1 hl1 _ le_rfl (by
        show c.nreg ALLOC + fposK 1 (c₀.nreg TLR) ≤ W; omega)) ?_ |>.mono
      (by omega) fun _ h => h
    rintro c₁ hI₁ hA₁ hA₁' ⟨r1, -, ha1, k1⟩
    refine IRS.seq (IRS.block [.copyN gR fR] hI₁
      ⟨iscr_sw (by grind) (by grind), trivial⟩) ?_
    rintro c₂ hI₂ hA₂ - rfl
    have vR2 : regB c₁.nmem [.copyN gR fR] c₁.nreg gR = c₁.nreg fR := by simp [regB, regI]
    have vo2 : ∀ q, q ≠ gR → regB c₁.nmem [.copyN gR fR] c₁.nreg q = c₁.nreg q := fun q h =>
      by simp [regB, regI, upd_other _ _ _ h]
    set c₂ := { c₁ with nreg := regB c₁.nmem [.copyN gR fR] c₁.nreg } with hc₂
    have kk2 : agreesOn q c₂ c, q ≠ gR → bandOf q ∉ oracleBands → ¬ FPR q → q ≠ ALLOC := by grind
    have cst : ∀ k, (k = 41 ∨ k = 42 ∨ k = 44) → c₂.nreg (sw k) = c.nreg (sw k) := by
      rintro k (rfl | rfl | rfl) <;>
        exact auto kk2 _ _ (not_oracle_sw (by grind) (by grind))
          (by simp [FPR, FR, zT, fE, fA, fR, sw])
    -- the second gap region
    have hA2' : c₂.nreg ALLOC = c₁.nreg ALLOC := by grind
    refine IRS.seq
      (auto fpos_irs E hI₂ (by
        simp only [gap2L, okB, okI, regI, upd, zT, sw]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false]
        exact ⟨by grind, by grind, trivial⟩) (show regB c₂.nmem gap2L c₂.nreg zT = 6 + J.right.tpos 0 + J.rL1 + J.rδ by
        simp only [gap2L, regB, regI, upd, zT, sw]
        grind) (fun q hq =>
        regB_other _ _ _ fun i hi => by
          simp only [gap2L, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> grind [dstI]) _ _ (by
        show c₂.nreg ALLOC + fposK 2 (c₀.nreg TLR) ≤ W; omega)) ?_
    rintro c₃ hI₃ hA₃ - ⟨r3, hb3, -, k3, A3⟩
    refine (IRS.block [.copyN (gR + 1) fR, .constN gN 2] hI₃
      ⟨iscr_sw (by grind) (by grind),
        ⟨by grind, by omega⟩, trivial⟩).mono (by simp) ?_
    rintro c' rfl
    have vR3 : regB c₃.nmem [.copyN (gR + 1) fR, .constN gN 2] c₃.nreg (gR + 1) = c₃.nreg fR := by
      simp [regB, regI, upd, gR, gN, sw]
    have vN3 : regB c₃.nmem [.copyN (gR + 1) fR, .constN gN 2] c₃.nreg gN = 2 := by
      simp [regB, regI, upd, gN]
    have vo3 : ∀ q, q ≠ gR + 1 → q ≠ gN →
        regB c₃.nmem [.copyN (gR + 1) fR, .constN gN 2] c₃.nreg q = c₃.nreg q := fun q h1 h2 => by
      simp [regB, regI, upd_other _ _ _ h1, upd_other _ _ _ h2]
    have gR3 : c₃.nreg gR = c₁.nreg fR := by
      rw [auto k3 gR (not_oracle_sw (by grind) (by grind))
        (by simp [FPR, FR, zT, fE, fA, fR, gR, sw])]
      omega
    have eR0 : regB c₃.nmem [.copyN (gR + 1) fR, .constN gN 2] c₃.nreg (gR + 0) = c₁.nreg fR := by
      grind
    refine ⟨by grind, fun i hi => ?_,
      fun V hV => ?_, fun r hr hfp hgr hra => ?_, ?_, fun a ha => ?_⟩
    · have hi' : i < 2 := by grind
      interval_cases i
      all_goals grind
    · obtain ⟨-, hVr, hfac⟩ := hV
      rcases hfac with hfac | hfac
      · exact ⟨0, by grind,
          by show regOf _ _ _ (regB _ _ _ (gR + 0)) = V; rw [eR0]
             exact after_unique one_pos (hRC.1 _ r1) hVr (ha1 rfl) hfac⟩
      · exact ⟨1, by grind,
          by show regOf _ _ _ (regB _ _ _ (gR + 1)) = V; exact before_unique le_rfl (hRC.1 _ r3) hVr (hb3 rfl) hfac⟩
    all_goals grind
  · -- no gap
    have hδ : J.rδ = 0 := by rw [(E.hK.fix hI).1, g4] at h; omega
    refine (IRS.block [.constN gN 0] hI (by grind [okB, okI])).mono (by grind) ?_
    rintro c' rfl
    have v0 : regB c.nmem [.constN gN 0] c.nreg gN = 0 := by simp [regB, regI]
    have vo : ∀ q, q ≠ gN → regB c.nmem [.constN gN 0] c.nreg q = c.nreg q := fun q h => by
      simp [regB, regI, upd_other _ _ _ h]
    refine ⟨by show regB _ _ _ gN ≤ 2; rw [v0]; norm_num, fun i hi => by grind, fun V hV => auto absurd hV.1,
      fun r hr hfp hgr hra => ?_, ?_, fun _ _ => rfl⟩
    all_goals grind
