module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShotListMain

/-!
# Shooting at a list of arcs with holes: the register frame

`ShotList.shotList_execR`: the wrapper `shotList sh R` meets its contract with the register
frame `FrameR oracleBands (R … R + 299)` (the proof of `shotList_meets`, which establishes it
before weakening to the band frame), so that a caller keeps its other registers of the band of
`R`.
-/

namespace Chazelle.Core.ShotList

open Machine Programs
open Chazelle.Chain (sideInArc)
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {R W : ℕ}

/-- **The wrapper with its register frame**: besides the oracle bands, only the block
`R … R + 299` changes (`shotList_meets` with `FrameR`). -/
theorem shotList_execR {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh' : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) (hR : RegsOK R) {P : Polygon} (c : Config)
    (hw : WordsBounded W c) (pre : ShotPre X Ok R P W c)
    (hroom : c.nreg ALLOC + shotCost (F (c.nreg (R + 7))) (c.nreg (R + 2)) ≤ W) :
    ∃ c' k, Exec P W (shotList sh R) c c' k ∧ k ≤ shotCost (F (c.nreg (R + 7))) (c.nreg (R + 2)) ∧
      ShotPost R P c c' ∧ FrameR oracleBands (fun r => R ≤ r ∧ r < R + 300) c c' k := by
  obtain ⟨hG, hHW, hX, hcap, hmwf, h0, hAB, hH3, H, C, hC, hreg, hOk, hm, harcs, hholes, o, ho,
    hol, hof, hoy, havoid⟩ := pre
  have hR' := hR; unfold RegsOK at hR'
  set M := C.model with hM
  set Q := P.sheared
  set D := c.nreg R
  set AB := c.nreg (R + 1)
  set K := c.nreg (R + 2)
  set Fg := F (c.nreg (R + 7))
  set hl := holeList c R with hhl
  set_z_2
  set Bi := levCost Fg 3 + 20 with hBi
  have hlc : levCost Fg 3 = 15 * (Fg + 30000) := by grind
  have hLB : levCost (F (c.nreg (R + 7))) 3 + 20 = Bi := rfl
  have hW8 : 8 ≤ W := by grind
  have hD6 := hmwf.1
  have hroom' : c.nreg ALLOC + shotCost Fg K ≤ W := hroom
  unfold shotCost at hroom'
  -- initialisation
  obtain ⟨c₁, k₁, e₁, hk₁, i30, i31, i32, i33, i34, i20, i28, i36, i37, i35, f₁⟩ :=
    auto shInit_exec (P := P) (R := R) c
  have k1 : agreesOn r c₁ c, (r < R + 20 ∨ R + 40 ≤ r) := fun r hr =>
    auto f₁.1 r
  have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := auto k1
  have hM1 : c₁.nmem = c.nmem := f₁.2.2.1
  -- the holes of the recursion
  have_holes_ok
  -- the invariant
  let I : Config → Prop := fun cc =>
    WordsBounded W cc ∧ (∀ i, i < 20 → cc.nreg (R + i) = c.nreg (R + i)) ∧
    cc.nreg (R + 30) = 0 ∧ cc.nreg (R + 31) = 1 ∧ cc.nreg (R + 32) = 2 ∧ cc.nreg (R + 33) = 3 ∧
    cc.nreg (R + 37) = 4 ∧ cc.nreg (R + 28) ≤ K ∧ cc.nreg (R + 36) = AB + 4 * cc.nreg (R + 28) ∧
    sameBelow (c.nreg ALLOC) cc.nmem c.nmem ∧ c.nreg ALLOC ≤ cc.nreg ALLOC ∧
    cc.nreg ALLOC + (K - cc.nreg (R + 28)) * Bi ≤ W ∧ ShotCtx P W X Ok R cc H C ∧
    cc.OriginIn (R + 3) o ∧ BestOK P C R cc (sofJ M Q hl c.nmem AB (cc.nreg (R + 28))) z σ
  let Wr : ℕ → Prop := fun r => R + 16 ≤ r ∧ r < R + 300
  have I₁ : I c₁ := by
    refine_wb_right
    · rw [hA1, i28]
      have : (K - 0) * Bi ≤ (K + 1) * (16 * Fg + 500000) := by
        rw [hBi, hlc, Nat.sub_zero]
        grind
      omega
    · refine ⟨hG, hHW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hOk, hm, i30, i31, ?_⟩
      · grind
      · grind
      all_goals grind
    · exact auto originIn_copy
    · rw [i28, sofJ_zero]
      refine ⟨by omega, by omega, fun _ => fun t _ h => ?_⟩
      grind
  -- one iteration
  have body : ∀ cc, I cc → cc.nreg (R + 28) < cc.nreg (R + 2) →
      ∃ c' k, Exec P W (loadArc R ;; levF sh R 3 0 ;; stepArc R) cc c' k ∧ I c' ∧
        k ≤ Bi ∧ K - c'.nreg (R + 28) < K - cc.nreg (R + 28) ∧
        FrameR oracleBands Wr cc c' k := by
    intro_cc
    rw [show cc.nreg (R + 2) = K from auto hin 2] at hlt
    obtain ⟨c₂, k₂, e₂, hk₂, pc₂, f₂⟩ := auto loadArc_exec (P := P) (R := R) cc
    have k2 : agreesOn r c₂ cc, ¬ (R + 38 ≤ r ∧ r < R + 44) := fun r hr =>
      auto f₂.1 r
    have harc : c₂.pieceR (rL R 0) = arcAt c.nmem AB j := by
      rw [show rL R 0 = R + 40 by unfold rL; omega, pc₂, hptr, arcAt_ptr]
      simp only [arcAt, Prod.mk.injEq, WPos.mk.injEq]
      refine ⟨⟨auto hmem, auto hmem⟩, auto hmem, auto hmem⟩
    have F02 : FrameR oracleBands Wr cc c₂ k₂ := FrameR.of_frameB f₂ ((by grind))
      (by simp only [decide_eq_false_iff_not]; unfold ALLOC; omega) _
    have g6 : c₂.nreg (R + 6) = c.nreg (R + 6) := by grind
    have g7 : c₂.nreg (R + 7) = c.nreg (R + 7) := by rw [auto k2, auto hin 7]
    have hk : ∀ ℓ, ℓ ≤ 3 → c₂.nreg (R + 30 + ℓ) = ℓ := by
      intro ℓ hℓ
      interval_cases ℓ
      · rw [auto k2]; omega
      · rw [auto k2]; omega
      · rw [auto k2]; omega
      · rw [auto k2]; omega
    have hlv : levLeaves M Q c₂ R 3 0 (c₂.pieceR (rL R 0)) =
        leaves (M.key Q) hl (arcAt c.nmem AB j) := by
      rw [levLeaves_eq M Q c₂ R hk 3 0 (by omega), holesFrom_eq c₂ R hk, show holeList c₂ R = hl by
          simp only [hhl, holeList]
          rw [auto k2, auto hin 9]
          refine List.map_congr_left fun i hi => ?_
          simp only [List.mem_range] at hi
          simp only [holeAt, Prod.mk.injEq, WPos.mk.injEq, and_true]
          refine ⟨?_, ?_⟩
          · rw [auto k2, show R + 10 + 2 * i = R + (10 + 2 * i) by omega, auto hin]
          · rw [auto k2, show R + 11 + 2 * i = R + (11 + 2 * i) by omega, auto hin], harc]
    obtain ⟨hpok, hwt⟩ := harcs j hlt
    have hA2 : c₂.nreg ALLOC = cc.nreg ALLOC := k2 _ (by unfold ALLOC; omega)
    have hKj : Bi ≤ (K - j) * Bi := auto Nat.le_mul_of_pos_left
    obtain ⟨c₃, k₃, e₃, hk₃, b₃, fr₃⟩ := auto lev_exec (shooterOKE_of hsh') hBs hXl hR (H := H) (C := C) hol hof hoy
      3 0 c₂ (sofJ M Q hl c.nmem AB j) _ e₂.wb_right (auto ShotCtx.frame hXl hctx _ fun i hi => auto k2) (originIn_copy hoc (auto k2) (auto k2)
        (auto k2)) _
      (fun j' _ hj' hj'' => by
        rw [auto hk j', auto k2, auto hin 9] at hj''
        have := auto hholes j'
        rw [auto k2, auto k2,
          show R + 10 + 2 * j' = R + (10 + 2 * j') by omega, auto hin,
          show R + 11 + 2 * j' = R + (11 + 2 * j') by omega, auto hin]
        grind)
      (fun p hp => by
        rw [hlv] at hp
        rw [g7]
        exact ⟨le_trans (leaf_wt M Q holes_ok hp) hwt,
          leaf_avoid M Q holes_ok hp fun p' t h1 h2 h3 h4 h5 => havoid p' t h1 h2 h3 h4 j hlt h5⟩)
      (by
        rw [g6]
        exact hbest.congr (auto k2 (R + 20)) (auto k2 (R + 21))
          (auto k2 (R + 22)) (auto k2 (R + 24)) (auto k2 (R + 24 + 1))
          (auto k2 (R + 24 + 2)) (auto k2 (R + 24 + 3))) (by rw [g7, hA2]; omega)
    rw [hlv, g6] at b₃
    rw [g7] at hk₃
    have k3 : ∀ i, i < 300 → ¬ WrLev R 0 (R + i) → c₃.nreg (R + i) = c₂.nreg (R + i) :=
      fun i hi hw' => auto frameR_keep
    have_nw
    -- advance
    have d28 : c₃.nreg (R + 28) = j := by rw [auto k3 28 _ (nw 28 (by omega)), auto k2]
    have d36 : c₃.nreg (R + 36) = AB + 4 * j := by
      rw [auto k3 36 _ (nw 36 (by omega)), auto k2, hptr]
    have hAc : AB + 4 * K ≤ W := by omega
    obtain ⟨c₄, k₄, e₄, hk₄, s28, s36, f₄⟩ := auto stepArc_exec (P := P) (R := R) c₃ e₃.wb_right (by rw [auto k3 31 _ (nw 31 (by omega)), auto k2, c31]) (by rw [auto k3 37 _ (nw 37 (by omega)), auto k2, c37])
    have k4 : agreesOn r c₄ c₃, r ≠ R + 28 → r ≠ R + 36 := fun r h1 h2 =>
      auto f₄.1 r
    have F34 : FrameR oracleBands Wr c₃ c₄ k₄ := FrameR.of_frameB f₄ (fun r hr => by
      simp only [Bool.or_eq_true, beq_iff_eq] at hr; omega) (by simp; unfold ALLOC; omega) _
    have F24 : FrameR oracleBands Wr c₂ c₄ (k₃ + k₄) :=
      (fr₃.mono le_rfl (fun r hr => by unfold WrLev rL at hr; omega) le_rfl).trans F34
    have F04 := F02.trans F24
    have reg4 : ∀ i, (i < 20 ∨ (29 ≤ i ∧ i < 36) ∨ i = 37) → c₄.nreg (R + i) = cc.nreg (R + i) :=
      fun i hi => by
        rw [auto k4, auto k3 i _ (nw i (by omega)), auto k2]
    refine ⟨c₄, _, e₂ ;; e₃ ;; e₄, ⟨e₄.wb_right, fun i hi => by rw [auto reg4 i, hin i hi],
      by rw [auto reg4 30, c30], by rw [auto reg4 31, c31],
      by rw [auto reg4 32, c32], by rw [auto reg4 33, c33],
      by rw [auto reg4 37, c37], by omega,
      by omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by omega, by omega, F04⟩
    · rw [auto F04.2.2.1 a, hmem a ha]
    · have := F04.2.2.2.2.2.1; omega
    · have := F04.2.2.2.2.2.2; rw [s28, d28]
      have hsub : (K - (j + 1)) * Bi + Bi = (K - j) * Bi := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · exact ShotCtx.frame hXl hctx F04 fun i hi => auto reg4 i
    · exact originIn_copy hoc (auto reg4 3) (auto reg4 4) (auto reg4 5)
    · rw [s28, d28, sofJ_succ]
      exact b₃.congr (auto k4 (R + 20)) (auto k4 (R + 21))
        (auto k4 (R + 22)) (auto k4 (R + 24))
        (auto k4 (R + 24 + 1)) (auto k4 (R + 24 + 2))
        (auto k4 (R + 24 + 3))
  -- the loop
  obtain ⟨c', kL, eL, hIc, hnt, hkL, frL⟩ := auto whileLtN_rel (P := P) (W := W) (a := R + 28)
    (b := R + 2) (body := loadArc R ;; levF sh R 3 0 ;; stepArc R) I
    (FrameR oracleBands Wr) (fun cc => K - cc.nreg (R + 28)) Bi _
    (FrameR.refl _ _) (fun _ _ _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ _ _ h hk => auto h.mono) body _ c₁ rfl
  obtain ⟨-, hin, -, -, -, -, -, hjK, -, -, -, -, hctx, -, hbest⟩ := hIc
  have hK2 : c'.nreg (R + 2) = K := auto hin 2
  rw [show c'.nreg (R + 28) = K by omega] at hbest
  rw [i28, Nat.sub_zero] at hkL
  -- the frame
  refine ⟨c', k₁ + kL, e₁ ;; eL, by
      unfold shotCost
      have h1 : (Bi + 2) * K ≤ (16 * Fg + 500000) * K :=
        auto Nat.mul_le_mul_right
      rw [Nat.add_one_mul, Nat.mul_comm K]
      omega, ?_, (FrameR.of_frameB f₁ (fun r hr => by
          grind)
          (by simp only [Bmid, decide_eq_false_iff_not]; unfold ALLOC; omega) k₁).trans (auto frL.mono)⟩
  -- the postcondition
  intro M' o' hMD ho'
  have hM' : M' = M := NFLoc.modelDesc_unique hMD (Or.inl ⟨h0, H, C, hC, rfl⟩)
  have ho'' : o' = o := originIn_unique ho' ho
  subst hM' ho''
  refine ⟨hbest.1, sofJ M Q hl c.nmem AB K, ?_, ?_, fun h => ?_, hbest.2.2⟩
  · rintro x ⟨p, t, hp, ht0, ht1, ⟨j, hj, hc⟩, hno, rfl⟩
    simp only [sofJ, Set.mem_iUnion, Finset.mem_range]
    exact ⟨j, hj, auto mem_pcSet_leaves M Q⟩
  · intro_x_2
  · obtain ⟨t, a1, a2, a3, a4, -⟩ := hbest.2.1 h
    exact ⟨t, a1, a2, a3, a4⟩
