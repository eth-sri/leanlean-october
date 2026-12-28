module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleShG

/-!
# WP-M (E7-B): the interior shooter

`shI sh`: on a chain descriptor (kind `0`) the chain shooter `sh` itself; on the descriptor of the
interior model (kind `1`) the set-up `frontI` and the query `queryI sh` (one or two sub-queries
through chains of `Q`, each one or two calls of `sh`).

**`interiorShooter_of`**: from a shooter for the chain models (`OkModel`, bands `oracleBands`,
cost `F`), `shI sh` is a shooter for `OkI` (chain models and the interior model of `Qof P`), with
bands `ioBands = insert bUp oracleBands` and cost `FI F γ = 4 F γ + 3000 (⌈log₂ γ⌉ + 1) + 20000`.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {m F : ℕ → ℕ} {B r : ℕ}

/-- **The models served by the interior oracles**: the chain models of `OkModel` and the interior
model of `Q`. -/
def OkI (P : Polygon) (M : Model) : Prop := OkModel P M ∨ M = P.sheared.interiorModel

/-- **The interior shooter.** -/
def shI (sh : Stmt) : Stmt :=
  block [.loadN 170099 140000, .constN 170098 1] ;;
    .ifLtN 170099 170098 sh (frontI ;; queryI sh)

/-- The cost of the interior shooter. -/
def FI (F : ℕ → ℕ) (γ : ℕ) : ℕ := 4 * F γ + 3000 * (Nat.clog 2 γ + 1) + 20000

theorem chainModel_ne_interior'' (C : Chain) (Q : Polygon) : C.model ≠ Q.interiorModel := by
  intro_h

/-- An `OkI` model with a chain descriptor is an `OkModel`. -/
theorem okModel_of_okI {P : Polygon} {M : Model}
    (hMD : ModelDescAt m B P.sheared M) (h0 : m B = 0) (hOk : OkI P M) : OkModel P M := by
  grind [chainModel_ne_interior'', OkI, ModelDescAt]

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface}

theorem load_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W) :
    runsEq P W (block [.loadN 170099 140000, .constN 170098 1]) c 2 c',
      c'.nreg 170099 = c.nmem (c.nreg 140000) ∧ c'.nreg 170098 = 1 ∧
      FrameB (fun r => decide (r = 170098 ∨ r = 170099)) c c' := by
  suffices h : ∃ c' k, Exec P W (block [.loadN 170099 140000, .constN 170098 1]) c c' k ∧ k = 2 ∧
      c'.nreg 170099 = c.nmem (c.nreg 140000) ∧ c'.nreg 170098 = 1 by
    obtain ⟨c', k, e, h1, h2, h3⟩ := h
    exact ⟨c', k, e, h1, h2, h3, auto exec_frameB⟩
  exec_block
  all_goals grind

theorem load_io (h : decide (r = 170098 ∨ r = 170099) = true) :
    bandOf r ∈ ioBands ∧ r ≠ ALLOC :=
  auto io_of_band

/-- **The interior shooter.** -/
theorem interiorShooter_of {sh : Stmt}
    (hsh : ShooterOK sh oracleBands F O.gradeCtx OkModel) :
    ShooterOK (shI sh) ioBands (FI F) O.gradeCtx OkI := by
  intro P W c hw hpre hcost
  obtain ⟨hG, hHW, hX, hcap, hMDWF, hreg, M, hMD, hOk, hsP, heP, hs1, he1, hin1, hin2, hwt, o,
    hol, ho, hof, hoA⟩ := hpre
  unfold hostWords at hHW
  beta_reduce at hcost
  have_hQ_2
  obtain ⟨c₁, k₁, e₁, hk₁, a99, a98, F₁⟩ := auto load_exec (P := P) c
  have f₁ : keeps c₁ c [170098, 170099] := by grind
  have Fr₁ := frameIO_of_frameB (fun r h => load_io h) F₁ k₁
  have rk : ∀ i, i < 20 → rd c₁ bShoot i = rd c bShoot i := fun i hi =>
    auto f₁
  have hm₁ := F₁.2.2.1
  have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC := auto f₁
  have r0 := auto rk 0
  have r1 := auto rk 1
  have r2 := auto rk 2
  have r3 := auto rk 3
  have r4 := auto rk 4
  have r8 := auto rk 8
  have r9 := auto rk 9
  have r13 := auto rk 13
  have ho₁ := ShotList.originIn_copy ho
    (auto f₁) (auto f₁) (auto f₁)
  by_cases hk : c.nmem (c.nreg 140000) = 0
  · -- a chain descriptor: the chain shooter itself
    have hOk' := auto okModel_of_okI
    obtain ⟨c₂, k₂, e₂, hk₂, hpost, F₂⟩ := auto hsh P W c₁ e₁.wb_right _ (by grind [FI])
    refine ⟨c₂, _, e₁ ;; auto .ifLtN_true, ?_, fun M' o' hM' ho' => ?_,
      auto (Fr₁.trans (F₂.mono oracleBands_sub_io le_rfl)).mono (by simp)⟩
    · beta_reduce at hk₂ ⊢
      grind [FI]
    · have hp := auto hpost M' o' _ (ShotList.originIn_copy ho'
        (auto f₁) (auto f₁)
        (auto f₁))
      simp only [r1, r2, r3, r4, r8] at hp
      exact hp
  · -- the interior model
    obtain ⟨hk1, hbit, hMI⟩ : c.nmem (rd c bShoot 0) = 1 ∧
        (c.nmem (rd c bShoot 0 + 1) = 1 ↔ P.sheared.LeftInside) ∧
        M = P.sheared.interiorModel := by
      rcases hMD with ⟨h0, -⟩ | h
      · exact absurd h0 hk
      omega
    subst hMI
    have hD : P.sheared.DistinctHeights := (goodShear_epsOf hG.2).2.1
    have hmn : P.sheared.interiorModel.W.n = P.sheared.n := mi_n
    obtain ⟨hoL, hoE, hb1, hb2⟩ := oSym_spec hD (by rw [hQ]; exact Chazelle.Jordan.simple_three_le hG.1) (show o.Lt P.sheared.n P.sheared.interiorModel by grind) (by rw [hQ]; omega)
    -- the set-up
    obtain ⟨c₂, k₂, e₂, hk₂, S₂, h70, hA₂, F₂⟩ := frontI_exec c₁ e₁.wb_right hG hHW
      (by show O.gradeCtx.holds P c₁.nmem (rd c₁ bShoot 13) (c₁.nreg ALLOC)
          grind)
      (by show rd c₁ bShoot 9 ≤ O.gradeCtx.cap P c₁.nmem (rd c₁ bShoot 13)
          grind)
      (by show rd c₁ bShoot 0 + 6 ≤ c₁.nreg ALLOC
          rw [hA₁, r0]; exact hMDWF.1)
      (by show c₁.nmem (rd c₁ bShoot 0 + 1) = 1 ↔ _
          grind) ho₁ hol (by grind [FI])
    have se1 : (statOf P c₁ o).e₁ = rd c bShoot 1 := r1
    have sh1 : (statOf P c₁ o).h₁ = rd c bShoot 2 := r2
    have se2 : (statOf P c₁ o).e₂ = rd c bShoot 3 := r3
    have sh2 : (statOf P c₁ o).h₂ = rd c bShoot 4 := r4
    have sγ : (statOf P c₁ o).γ = rd c bShoot 9 := r9
    have sdir : (statOf P c₁ o).dir = rd c bShoot 8 := r8
    have so : (statOf P c₁ o).o = oSym P.sheared o := rfl
    obtain ⟨c₃, k₃, e₃, hk₃, hhit, hno, F₃⟩ := auto queryI_exec hsh c₂ e₂.wb_right S₂ h70 (by
        exact ⟨by rw [hQ]; exact Chazelle.Jordan.simple_three_le hG.1, hD, by omega, by omega,
          by grind, by grind⟩)
      _ _
      _ _
      _ (by
        rw [hA₂, hA₁, sγ]
        unfold FI at hcost
        grind)
    refine ⟨c₃, _, e₁ ;; auto .ifLtN_false _ (e₂ ;; e₃), ?_, fun M' o' hM' ho' => ?_,
      auto ((Fr₁.trans F₂).trans F₃).mono (by simp)⟩
    · grind [FI]
    · have hM'I : M' = P.sheared.interiorModel := by
        grind [ModelDescAt]
      subst hM'I
      have hoo := ShotList.originIn_unique ho' ho
      subst hoo
      rw [so, hoE, se1, sh1, se2, sh2, sdir] at hhit hno
      exact ⟨hhit, hno⟩
