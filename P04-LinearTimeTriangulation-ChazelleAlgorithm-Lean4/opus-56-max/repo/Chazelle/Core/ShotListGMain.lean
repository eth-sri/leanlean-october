module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShotListGLev

/-!
# The model-generic shot list, part 5: the wrapper and its contract

`shotListG kc xc sh R` is the sweep's wrapper `ShotList.shotList sh R` with the generic cutting
block and leaf: the same registers, the same initialisation (`shInit`: `R + 34` holds the address
after the model descriptor), the same loop over the arcs.  `shotListG_exec`: for any model `M`
with a key comparison `kc` (`KeyG`) and an abscissa comparison `xc` (`XG`) under a stable
environment `E`, the wrapper establishes the sweep's postcondition `ShotPost` from `ShotPreG`
(the sweep's `ShotPre` with the chain requirements replaced by `ModelDescAt … M`, `E`, and the
admissible height `Y` of the origin), within `shotCostG` steps and the frame of the caller's band
and the oracle bands.
-/

namespace Chazelle.Core.ShotListG

open Machine Programs ShotList
open Chazelle.Chain (sideInArc)
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {Bs Bo : Finset ℕ} {R W K : ℕ}

/-- **The wrapper**: shoot at every arc, cut by the holes, and keep the first hit. -/
def shotListG (kc xc : ℕ → ℕ → ℕ → ℕ → Stmt) (sh : Stmt) (R : ℕ) : Stmt :=
  shInit R ;; .whileLtN (R + 28) (R + 2)
    (loadArc R ;; levFG kc xc sh R 3 0 ;; stepArc R)

/-- **The precondition of the wrapper** for the model `M`, the environment `E` and the
admissible heights `Y`. -/
def ShotPreG (X : MemCtx) (Ok : Polygon → Model → Prop) (R : ℕ) (P : Polygon) (W : ℕ)
    (M : Model) (E : Config → Prop) (Y : ℝ → Prop) (c : Config) : Prop :=
  P.GoodEnv ∧ hostWords P.n ≤ W ∧
    X.holds P c.nmem (c.nreg (R + 8)) (c.nreg ALLOC) ∧
    c.nreg (R + 7) ≤ X.cap P c.nmem (c.nreg (R + 8)) ∧
    ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg R) ∧ ModelDescAt c.nmem (c.nreg R) P.sheared M ∧
    HReg P c.nmem (c.nreg R) ∧ E c ∧ Ok P M ∧
    c.nreg (R + 1) + 4 * c.nreg (R + 2) ≤ c.nreg ALLOC ∧ c.nreg (R + 9) ≤ 3 ∧
    (∀ j < c.nreg (R + 2), PieceOK M P.sheared P.n (arcAt c.nmem (c.nreg (R + 1)) j) ∧
      M.arcWt (M.key P.sheared (arcAt c.nmem (c.nreg (R + 1)) j).1)
        (M.key P.sheared (arcAt c.nmem (c.nreg (R + 1)) j).2) ≤ c.nreg (R + 7)) ∧
    (∀ j < c.nreg (R + 9), c.nreg (R + 10 + 2 * j) < M.W.n ∧ c.nreg (R + 11 + 2 * j) < M.W.n ∧
      c.nreg (R + 10 + 2 * j) ≠ c.nreg (R + 11 + 2 * j)) ∧
    ∃ o, c.OriginIn (R + 3) o ∧ o.Lt P.n M ∧
      ((∃ q, o = .walk ⟨q, 0⟩) ∨ (M.InnerPt (o.eval M P.sheared) ∧
        ∀ x, o = .walk x → M.ProperPos P.sheared P.n x)) ∧
      Y (o.eval M P.sheared).2 ∧
      Avoid M P.sheared c.nmem (c.nreg (R + 1)) (c.nreg (R + 2)) (holeList c R) (o.eval M P.sheared)

/-- The cost of the wrapper: `A + 1` rounds of `16` nodes. -/
def shotCostG (Fg K A : ℕ) : ℕ := (A + 1) * (16 * nodeG Fg K)

attribute [grind =] shotCostG

/-- **The contract of the model-generic wrapper**, with the register frame: besides the oracle
bands, only the block `R … R + 299` changes. -/
theorem shotListG_execR {sh : Stmt} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh' : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ Bo)
    (hXl : X.CapLocal) (hR : RegsOK R) {P : Polygon} {M : Model}
    (hRB : bandOf R ∉ Bo) (hBo : oracleBands ⊆ Bo) {E : Config → Prop} (hS : Stable Bo W R E) {Y : ℝ → Prop} {kc xc : ℕ → ℕ → ℕ → ℕ → Stmt}
    {Bk Bx : ℕ → Bool} (hk : KeyG P W M R E kc Bk K) (hBk : OpW Bk)
    (hx : XG P W M R E Y xc Bx K) (hBx : OpW Bx) (c : Config) (hw : WordsBounded W c)
    (pre : ShotPreG X Ok R P W M E Y c)
    (hroom : c.nreg ALLOC + shotCostG (F (c.nreg (R + 7))) K (c.nreg (R + 2)) ≤ W) :
    ∃ c' k, Exec P W (shotListG kc xc sh R) c c' k ∧
      k ≤ shotCostG (F (c.nreg (R + 7))) K (c.nreg (R + 2)) ∧ ShotPost R P c c' ∧
      FrameR Bo (fun r => R ≤ r ∧ r < R + 300) c c' k := by
  obtain ⟨hG, hHW, hX, hcap, hmwf, hMD, hreg, hE, hOk, hAB, hH3, harcs, hholes, o, ho,
    hol, hof, hoy, havoid⟩ := pre
  have hR' := hR; unfold RegsOK at hR'
  set Q := P.sheared
  set D := c.nreg R
  set AB := c.nreg (R + 1)
  set A := c.nreg (R + 2)
  set Fg := F (c.nreg (R + 7))
  set G := nodeG Fg K with hG'
  set hl := holeList c R with hhl
  set_z_2
  set Bi := levCostG G 3 + 20 with hBi
  have hlc : levCostG G 3 = 15 * G := by grind
  have hG1 : 1000 ≤ G := by grind
  have hD6 := hmwf.1
  have hroom' : c.nreg ALLOC + (A + 1) * (16 * G) ≤ W := hroom
  obtain ⟨c₁, k₁, e₁, hk₁, i30, i31, i32, i33, i34, i20, i28, i36, i37, i35, f₁⟩ :=
    auto shInit_exec (P := P) (R := R) c
  have k1 : agreesOn r c₁ c, (r < R + 20 ∨ R + 40 ≤ r) := fun r hr =>
    auto f₁.1 r
  have_hA1
  have hM1 : c₁.nmem = c.nmem := f₁.2.2.1
  have F01 : FrameR Bo (fun r => R + 9 ≤ r ∧ r < R + 300) c c₁ k₁ :=
    auto FrameR.of_frameB f₁ ((by grind))
      _ k₁
  -- the holes of the recursion
  have_holes_ok
  -- the invariant
  let I : Config → Prop := fun cc =>
    WordsBounded W cc ∧ (∀ i, i < 20 → cc.nreg (R + i) = c.nreg (R + i)) ∧
    cc.nreg (R + 30) = 0 ∧ cc.nreg (R + 31) = 1 ∧ cc.nreg (R + 32) = 2 ∧ cc.nreg (R + 33) = 3 ∧
    cc.nreg (R + 37) = 4 ∧ cc.nreg (R + 28) ≤ A ∧ cc.nreg (R + 36) = AB + 4 * cc.nreg (R + 28) ∧
    sameBelow (c.nreg ALLOC) cc.nmem c.nmem ∧ c.nreg ALLOC ≤ cc.nreg ALLOC ∧
    cc.nreg ALLOC + (A - cc.nreg (R + 28)) * Bi ≤ W ∧ ShotCtxG P W X Ok R M E cc ∧
    cc.OriginIn (R + 3) o ∧ BestG P M R cc (sofJ M Q hl c.nmem AB (cc.nreg (R + 28))) z σ
  let Wr : ℕ → Prop := fun r => R + 16 ≤ r ∧ r < R + 300
  have I₁ : I c₁ := by
    refine_wb_right
    · rw [hA1, i28]
      have : (A - 0) * Bi ≤ (A + 1) * (16 * G) := by
        rw [hBi, hlc, Nat.sub_zero]
        exact auto Nat.mul_le_mul
      omega
    · refine ⟨⟨hS c c₁ k₁ hE e₁.wb_right F01, hG, hHW, ?_, ?_, i30, i31, ?_⟩, ?_, ?_, hOk, ?_, ?_⟩
      · grind
      all_goals grind
    · exact auto originIn_copy
    · rw [i28, sofJ_zero]
      refine ⟨by omega, by omega, fun _ => fun t _ h => ?_⟩
      grind
  -- one iteration
  have body : ∀ cc, I cc → cc.nreg (R + 28) < cc.nreg (R + 2) →
      ∃ c' k, Exec P W (loadArc R ;; levFG kc xc sh R 3 0 ;; stepArc R) cc c' k ∧
        I c' ∧ k ≤ Bi ∧ A - c'.nreg (R + 28) < A - cc.nreg (R + 28) ∧
        FrameR Bo Wr cc c' k := by
    intro_cc
    rw [show cc.nreg (R + 2) = A from auto hin 2] at hlt
    -- load the arc
    obtain ⟨c₂, k₂, e₂, hk₂, pc₂, f₂⟩ := auto loadArc_exec (P := P) (R := R) cc
    have k2 : agreesOn r c₂ cc, ¬ (R + 38 ≤ r ∧ r < R + 44) := fun r hr =>
      auto f₂.1 r
    have harc : c₂.pieceR (rL R 0) = arcAt c.nmem AB j := by
      rw [show rL R 0 = R + 40 by grind, pc₂, hptr, arcAt_ptr]
      simp only [arcAt, Prod.mk.injEq, WPos.mk.injEq]
      refine ⟨⟨auto hmem, auto hmem⟩, auto hmem, auto hmem⟩
    have F02 : FrameR Bo Wr cc c₂ k₂ := auto FrameR.of_frameB f₂ ((by grind))
    have g6 : c₂.nreg (R + 6) = c.nreg (R + 6) := by grind
    have g7 : c₂.nreg (R + 7) = c.nreg (R + 7) := by grind
    have hkl : ∀ ℓ, ℓ ≤ 3 → c₂.nreg (R + 30 + ℓ) = ℓ := by
      intro ℓ hℓ
      interval_cases ℓ
      all_goals grind
    have hlv : levLeaves M Q c₂ R 3 0 (c₂.pieceR (rL R 0)) =
        leaves (M.key Q) hl (arcAt c.nmem AB j) := by
      rw [levLeaves_eq M Q c₂ R hkl 3 0 (by omega), holesFrom_eq c₂ R hkl, show holeList c₂ R = hl by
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
    have hKj : Bi ≤ (A - j) * Bi := auto Nat.le_mul_of_pos_left
    obtain ⟨c₃, k₃, e₃, hk₃, b₃, fr₃⟩ := levG_exec (shooterOKE_of hsh') hBs hXl hR hRB hBo hS hk hBk hx hBx hol hof hoy
      3 0 c₂ (sofJ M Q hl c.nmem AB j) (by omega) e₂.wb_right (auto ShotCtxG.frame hXl hS hctx e₂.wb_right F02
        _ fun i hi => auto k2) (originIn_copy hoc (auto k2) (auto k2)
        (auto k2))
      (by grind)
      (fun j' _ hj' hj'' => by
        rw [auto hkl j', auto k2, auto hin 9] at hj''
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
          (auto k2 (R + 22))) (by grind)
    rw [hlv, g6] at b₃
    rw [g7] at hk₃
    replace hk₃ : k₃ ≤ levCostG G 3 := hk₃
    have k3 : ∀ i, i < 300 → ¬ WrLev R 0 (R + i) → c₃.nreg (R + i) = c₂.nreg (R + i) :=
      fun i hi hw' => fr₃.1 _ (band_RB hR hRB hi) (by unfold ALLOC; omega) hw'
    have_nw
    -- advance
    have d28 : c₃.nreg (R + 28) = j := by rw [auto k3 28 _ (nw 28 (by omega)), auto k2]
    have d36 : c₃.nreg (R + 36) = AB + 4 * j := by
      rw [auto k3 36 _ (nw 36 (by omega)), auto k2, hptr]
    obtain ⟨c₄, k₄, e₄, hk₄, s28, s36, f₄⟩ := auto stepArc_exec (P := P) (R := R) c₃ e₃.wb_right (by rw [auto k3 31 _ (nw 31 (by omega)), auto k2, c31]) (by rw [auto k3 37 _ (nw 37 (by omega)), auto k2, c37])
    have k4 : agreesOn r c₄ c₃, r ≠ R + 28 → r ≠ R + 36 := fun r h1 h2 =>
      auto f₄.1 r
    have F34 : FrameR Bo Wr c₃ c₄ k₄ := FrameR.of_frameB f₄ (fun r hr => by
      simp only [Bool.or_eq_true, beq_iff_eq] at hr; omega) (by simp; unfold ALLOC; omega) _
    have F24 : FrameR Bo Wr c₂ c₄ (k₃ + k₄) :=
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
      have hsub : (A - (j + 1)) * Bi + Bi = (A - j) * Bi := by
        rw [← Nat.succ_mul]; grind
      omega
    · exact auto ShotCtxG.frame hXl hS hctx e₄.wb_right F04 _
        fun i hi => auto reg4 i
    · exact originIn_copy hoc (auto reg4 3) (auto reg4 4) (auto reg4 5)
    · rw [s28, d28, sofJ_succ]
      exact b₃.congr (auto k4 (R + 20)) (auto k4 (R + 21))
        (auto k4 (R + 22))
  -- the loop
  obtain ⟨c', kL, eL, hIc, hnt, hkL, frL⟩ := auto whileLtN_rel (P := P) (W := W) (a := R + 28)
    (b := R + 2) (body := loadArc R ;; levFG kc xc sh R 3 0 ;; stepArc R) I
    (FrameR Bo Wr) (fun cc => A - cc.nreg (R + 28)) Bi _
    (FrameR.refl _ _) (fun _ _ _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ _ _ h hk => auto h.mono) body _ c₁ rfl
  obtain ⟨-, hin, -, -, -, -, -, hjK, -, -, -, -, -, -, hbest⟩ := hIc
  have hK2 : c'.nreg (R + 2) = A := auto hin 2
  rw [show c'.nreg (R + 28) = A by omega] at hbest
  rw [i28, Nat.sub_zero] at hkL
  -- the frame
  refine ⟨c', k₁ + kL, e₁ ;; eL, by
      unfold shotCostG
      have h1 : (Bi + 2) * A ≤ (16 * G) * A := auto Nat.mul_le_mul_right
      grind, ?_, (F01.mono le_rfl (by omega) le_rfl).trans (auto frL.mono)⟩
  -- the postcondition
  intro M' o' hMD' ho'
  rw [NFLoc.modelDesc_unique hMD' hMD, originIn_unique ho' ho]
  refine ⟨hbest.1, sofJ M Q hl c.nmem AB A, ?_, ?_, fun h => ?_, hbest.2.2⟩
  · rintro x ⟨p, t, hp, ht0, ht1, ⟨j, hj, hc⟩, hno, rfl⟩
    simp only [sofJ, Set.mem_iUnion, Finset.mem_range]
    exact ⟨j, hj, auto mem_pcSet_leaves M Q⟩
  · intro_x_2
  · exact hbest.2.1 h
