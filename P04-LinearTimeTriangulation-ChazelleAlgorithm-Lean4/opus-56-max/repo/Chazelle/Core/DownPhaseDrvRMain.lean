module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRProg
public import Chazelle.Core.Output

/-!
# Down-phase driver (RAM side), D1 part 4: the down phase from its three components

**`downPhaseH_of_parts`**: for a memory context with a local capacity, the transition
(`TransSpec`), one level (`LevelSpec`) and the base case (`BaseSpec`), with a bounded count
function `cnt`, give `DownPhaseSpecH X`.  The program is `downS sT sL sB n₀`
(`DownPhaseDrvRProg`):

```
transition ; λ := p ; g := guard ; while 15 < g do (level ; λ := ⌈λ/5⌉ + 11 ; g := guard) ;
base ; coreReg 3 := handle
```

The level loop is verified with the potential `pot f λ` (`DownPhaseDrvRCost`), `f` the budget of
one level and its bookkeeping, which is at most `potConst · 2^p ≤ 2 potConst · n`
(`pot_lvlBudget_le`).
-/

namespace Chazelle.Core.DrvR

open Machine Programs

@[expose] public section

/-! ## A loop rule with a potential and a frame -/

variable {P : Polygon} {W a b S n E lam n₀ κL Bb κ C : ℕ} {body sL : Stmt} {c : Config}
  {m cnt : ℕ → ℕ} {X : MemCtx}

/-- **`whileLtN` with a potential, keeping a frame.** -/
theorem whileLtN_potential_frame {B : Finset ℕ}
    (I : Config → Prop) (Φ : Config → ℕ) (hI : ∀ c, I c → WordsBounded W c)
    (hbody : ∀ c, I c → c.nreg a < c.nreg b →
      ∃ c' k, Exec P W body c c' k ∧ I c' ∧ Frame B c c' k ∧ Φ c' + k + 2 ≤ Φ c)
 (hc : I c) :
    ∃ c' k, Exec P W (.whileLtN a b body) c c' k ∧ I c' ∧ ¬ c'.nreg a < c'.nreg b ∧
      Frame B c c' k ∧ k ≤ Φ c + 2 := by
  induction hn : Φ c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases_ht
    · obtain ⟨c₁, k₁, hb, hI₁, hF₁, hΦ⟩ := hbody c hc ht
      obtain ⟨c', k₂, hl, hI', ht', hF₂, hk₂⟩ := auto ih (Φ c₁) _ hI₁ rfl
      refine ⟨c', k₁ + 2 + k₂, auto .whileLtN_true, hI', ht',
        auto (hF₁.trans hF₂).mono (by simp), by omega⟩
    · exact ⟨c, 2, .whileLtN_false ht (hI c hc), hc, ht,
        by grind⟩

/-! ## The loop invariant -/

/-- **The invariant of the level loop**: the word bound, the environment, the level `λ ≤ p` in
register `0` of `bDownDrv` with `Inv(λ)`, the guard `g` and the constant `15`, and room for the
remaining budget `pot f λ` plus `Bb` (the base and the final copy). -/
def LoopI (X : MemCtx) (cnt : ℕ → ℕ) (n₀ : ℕ) (f : ℕ → ℕ) (Bb : ℕ) (P : Polygon) (W : ℕ)
    (c : Config) : Prop :=
  WordsBounded W c ∧ EnvD X P W c ∧ rd c bDownDrv 0 ≤ topGrade P.n ∧
    InvAt cnt P c (rd c bDownDrv 0) ∧
    c.nreg 210007 = (if n₀ ≤ P.n then c.nreg 210000 else 0) ∧ c.nreg 210008 = 15 ∧
    c.nreg ALLOC + pot f (rd c bDownDrv 0) + Bb ≤ W

theorem topGrade_le (n : ℕ) : topGrade n ≤ n := by
  exact Nat.clog_le_of_le_pow ((Nat.sub_le n 1).trans (Nat.lt_two_pow_self).le)

/-- The setup record gives `λ ↦ ⌈λ/5⌉ + 11` for `λ ≤ p`. -/
theorem setup_next (h : SetupAt m S n E) (hl : lam ≤ topGrade n) :
    m (S + topGrade n + 4 + lam) = Cost.ceilBeta lam := (auto h.2.2.1 lam).2

/-- `EnvD` in terms of the raw registers of `coreReg 0`. -/
theorem EnvD.setup (h : EnvD X P W c) :
    SetupAt c.nmem (c.nreg 230000) P.n (c.nreg ALLOC) := h.2.2.2.1.holds

/-- **One iteration of the level loop.** -/
theorem levelBody_step (hX : X.CapLocal)
    (hL : LevelOn X cnt n₀ sL κL)
 (hn₀ : n₀ + 15 ≤ W)
    (hI : LoopI X cnt n₀ (lvlBudget (κL + 20) cnt (topGrade P.n)) Bb P W c)
    (ht : c.nreg 210008 < c.nreg 210007) :
    ∃ c' k, Exec P W (levelBody sL n₀) c c' k ∧
      LoopI X cnt n₀ (lvlBudget (κL + 20) cnt (topGrade P.n)) Bb P W c' ∧
      Frame drvBands c c' k ∧
      pot (lvlBudget (κL + 20) cnt (topGrade P.n)) (rd c' bDownDrv 0) + k + 2 ≤
        pot (lvlBudget (κL + 20) cnt (topGrade P.n)) (rd c bDownDrv 0) := by
  obtain ⟨hw, hE, hlp, hInv, hg⟩ := hI
  have hn₀n : n₀ ≤ P.n := by
    grind
  have h16 : 16 ≤ rd c bDownDrv 0 := by
    grind [rd]
  have hpot := pot_of_le (f := lvlBudget (κL + 20) cnt (topGrade P.n)) h16
  -- the level
  have hK := InvAt.len_le hInv
  have hcost : κL * ((rd c bDownDrv 3 + 1) * (lemma41Nat (nextLvl (rd c bDownDrv 0)) + 1)) + 20 ≤
      lvlBudget (κL + 20) cnt (topGrade P.n) (rd c bDownDrv 0) := by
    unfold lvlBudget kBound
    have h1 : (rd c bDownDrv 3 + 1) * (lemma41Nat (nextLvl (rd c bDownDrv 0)) + 1) ≤
        (cnt (rd c bDownDrv 0) * (2 ^ topGrade P.n + 2 ^ Cost.ceilBeta (rd c bDownDrv 0)) /
            2 ^ Cost.ceilBeta (rd c bDownDrv 0) + 1) *
          (lemma41Nat (nextLvl (rd c bDownDrv 0)) + 1) := auto Nat.mul_le_mul_right
    nlinarith
  obtain ⟨c₁, k₁, e₁, hk₁, ⟨h0₁, hInv₁⟩, hF₁⟩ := auto hL P W c
  have hE₁ := auto hE.frame
  have hnext := setup_next hE₁.setup hlp
  have hSA := hE₁.setup.2.2.2
  have hS₁W : c₁.nreg 230000 + topGrade P.n + 4 + rd c bDownDrv 0 ≤ W := by grind
  have hlt := Cost.ceilBeta_add_eleven_lt h16
  have hnW := hE.2.1
  obtain ⟨c₂, k₂, e₂, hk₂, hl₂, hr₂, hr₂', hm₂, hrr₂, hrm₂, ho₂⟩ :=
    auto lamNext_exec (P := P) c₁ e₁.wb_right rfl hE₁.setup.2.1
  rw [hnext] at hl₂
  obtain ⟨c₃, k₃, e₃, hk₃, hg₃, h15₃, hr₃, hr₃', hl₃, hm₃, hrr₃, hrm₃, ho₃⟩ :=
    auto guardS_exec (P := P) n₀ c₂ e₂.wb_right
  have hF₂ : Frame {bDownDrv} c₁ c₂ k₂ := auto frame_drv
  have hF₃ : Frame {bDownDrv} c₂ c₃ k₃ := auto frame_drv
  have hF : Frame drvBands c c₃ (k₁ + k₂ + k₃) := auto ((hF₁.trans hF₂).trans hF₃).mono
  have hlam₃ : rd c₃ bDownDrv 0 = nextLvl (rd c bDownDrv 0) := by
    rw [rd_drv, Nat.add_zero, hl₃, hl₂]; rfl
  have hA2 : c₂.nreg ALLOC = c₁.nreg ALLOC := by grind
  have hA3 : c₃.nreg ALLOC = c₂.nreg ALLOC := by grind
  have hInv₃ : InvAt cnt P c₃ (nextLvl (rd c bDownDrv 0)) :=
    auto hInv₁.transport (by
      intro i h1 h5
      rwd [rd_drv, rd_drv, hr₃', hr₂'])
  refine ⟨c₃, k₁ + (k₂ + k₃), Exec.seq e₁ (Exec.seq e₂ e₃),
    ⟨e₃.wb_right, auto hE₁.frame hX (hF₂.trans hF₃), ?_, ?_, ?_, h15₃, ?_⟩, by grind, ?_⟩
  all_goals grind

/-- `2^p ≤ 2 n + 2` for `p = topGrade n`. -/
theorem two_pow_topGrade_le (n : ℕ) : 2 ^ topGrade n ≤ 2 * n + 2 := by
  unfold topGrade
  rcases Nat.lt_or_ge (n - 1) 2 with h | h
  · rw [Nat.clog_of_right_le_one (by omega), pow_zero]; omega
  · have h1 := auto Nat.pow_pred_clog_lt_self (b := 2) _ (show 1 < n - 1 by omega)
    obtain ⟨q, hq⟩ : ∃ q, Nat.clog 2 (n - 1) = q + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (auto Nat.clog_pos)).symm⟩
    rw [hq] at h1 ⊢
    rw [pow_succ]
    simp only [Nat.pred_succ] at h1
    omega

/-- The word bound of the host procedures from the budget. -/
theorem hostWords_le (hκ : 272 ≤ κ) : hostWords n ≤ κ * (n + 1) := by
  unfold hostWords
  have := Nat.mul_le_mul_right (n + 1) hκ
  omega

/-- **The down phase from its components** (D1): the transition, one level and the base case,
with a bounded count function, give `DownPhaseSpecH X` for a context with a local capacity. -/
theorem downPhaseH_of_parts (hX : X.CapLocal)
    (hc : ∀ l, cnt l ≤ C) (hT : TransSpec X cnt) (hL : LevelSpec X cnt n₀)
    (hB : BaseSpec X cnt n₀) : DownPhaseSpecH X := by
  obtain ⟨sT, κT, hT⟩ := hT
  obtain ⟨sL, κL, hL⟩ := hL
  obtain ⟨sB, κB, hB⟩ := hB
  refine ⟨downS sT sL sB n₀, κT + κB + 2 * potConst C (κL + 20) + n₀ + 300, ?_⟩
  intro P W c hw hpre hroom
  obtain ⟨hG, hn3, hSet, hXh, hcap, hTop⟩ := hpre
  replace hroom : c.nreg ALLOC + (κT + κB + 2 * potConst C (κL + 20) + n₀ + 300) * (P.n + 1) ≤ W :=
    hroom
  obtain ⟨κ, hκ⟩ : ∃ κ, κT + κB + 2 * potConst C (κL + 20) + n₀ + 300 = κ := by grind
  rw [hκ] at hroom
  obtain ⟨f, hf⟩ : ∃ f, lvlBudget (κL + 20) cnt (topGrade P.n) = f := by grind
  have hn1 : n₀ + 300 ≤ κ * (P.n + 1) := by
    grind
  have hE : EnvD X P W c := ⟨hG, hn3, by
      have := hostWords_le (n := P.n) (show 272 ≤ κ by omega); omega, hSet, hXh, hcap⟩
  have hpot : pot f (topGrade P.n) ≤ potConst C (κL + 20) * (2 * P.n + 2) := hf ▸
    (pot_lvlBudget_le hc (κL + 20) (topGrade P.n) _ le_rfl).trans
      (Nat.mul_le_mul_left _ (two_pow_topGrade_le P.n))
  have hbud : κT * (P.n + 1) + κB * (P.n + 1) + 1 + pot f (topGrade P.n) + 13 ≤ κ * (P.n + 1) := by
    nlinarith
  -- the transition
  obtain ⟨c₁, k₁, e₁, hk₁, hInv₁, hF₁⟩ := auto hT P W c
  replace hk₁ : k₁ ≤ κT * (P.n + 1) := hk₁
  have hE₁ := auto hE.frame
  have hA₁ := hF₁.2.2.2.2.2.2
  -- `λ := p` and the guard
  have hSA := hE₁.setup.2.2.2
  obtain ⟨c₂, k₂, e₂, hk₂, hl₂, hr₂, hr₂', hm₂, hrr₂, hrm₂, ho₂⟩ :=
    auto lamP_exec (P := P) c₁ e₁.wb_right rfl
  have hw₂ := e₂.wb_right
  rw [hE₁.setup.2.1] at hl₂
  obtain ⟨c₃, k₃, e₃, hk₃, hg₃, h15₃, hr₃, hr₃', hl₃, hm₃, hrr₃, hrm₃, ho₃⟩ :=
    auto guardS_exec (P := P) n₀ c₂
  have hw₃ := e₃.wb_right
  have hF₂ : Frame {bDownDrv} c₁ c₂ k₂ := auto frame_drv
  have hF₃ : Frame {bDownDrv} c₂ c₃ k₃ := auto frame_drv
  have hA2 : c₂.nreg ALLOC = c₁.nreg ALLOC := by grind
  have hA3 : c₃.nreg ALLOC = c₂.nreg ALLOC := by grind
  have hl3 : rd c₃ bDownDrv 0 = topGrade P.n := by rw [rd_drv, Nat.add_zero, hl₃, hl₂]
  have hInv₃ : InvAt cnt P c₃ (topGrade P.n) :=
    auto hInv₁.transport fun i h1 h5 => by
      rwd [rd_drv, rd_drv, hr₃', hr₂']
  have hE₃ := auto hE₁.frame hX (hF₂.trans hF₃)
  obtain ⟨c₄, k₄, e₄, hI₄, hx₄, hF₄, hk₄⟩ := whileLtN_potential_frame
    (LoopI X cnt n₀ f (κB * (P.n + 1) + 1) P W) (fun c => pot f (rd c bDownDrv 0))
    (fun c h => h.1)
    (fun c h ht => hf ▸ auto levelBody_step hX hL _ (hf ▸ h)) (show LoopI X cnt n₀ f (κB * (P.n + 1) + 1) P W c₃ by
      grind [LoopI])
  obtain ⟨hw₄, hE₄, hlp₄, hInv₄, hg₄, h15₄⟩ := hI₄
  -- the base
  have hbase : 16 > rd c₄ bDownDrv 0 ∨ P.n < n₀ := by
    by_cases h : n₀ ≤ P.n
    · rw [ite_eq_left h] at hg₄; left; show c₄.nreg 210000 < 16; omega
    omega
  obtain ⟨c₅, k₅, e₅, hk₅, ⟨N, hN, hNF, hFull⟩, hF₅⟩ := auto hB P W c₄
  refine ⟨_, k₁ + ((k₂ + k₃) + (k₄ + (k₅ + 1))),
    Exec.seq e₁ (Exec.seq (Exec.seq e₂ e₃) (Exec.seq e₄ (Exec.seq e₅ (Exec.copyN e₅.wb_right 230003 210006)))), ?_, ?_, ?_⟩
  · show _ ≤ (κT + κB + 2 * potConst C (κL + 20) + n₀ + 300) * (P.n + 1)
    rw [hκ]; grind
  · refine ⟨N, ?_, hNF, hFull, fun k hk => ?_⟩
    · show Robust _ _ fun m => NFAt m ((upd c₅.nreg 230003 (c₅.nreg 210006)) 230003) N
      rw [Machine.upd_same]
      show Robust ((upd c₅.nreg 230003 (c₅.nreg 210006)) ALLOC) c₅.nmem _
      exact hN
    · have := hNF.2.2.2.choose_spec.2.2.2.2.2.1 k hk
      rwa_n
  · have hF₆ : Frame {bCore} c₅ { c₅ with nreg := upd c₅.nreg 230003 (c₅.nreg 210006) } 1 :=
      auto frame_core _ rfl rfl rfl rfl
    have h23 : (drvBands ∪ (({bDownDrv} : Finset ℕ) ∪ {bDownDrv} ∪ (drvBands ∪ (drvBands ∪ {bCore}))))
        ⊆ phaseBands := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with hx | ((hx | hx) | hx | hx | hx)
      all_goals grind
    exact (hF₁.trans ((hF₂.trans hF₃).trans (hF₄.trans (hF₅.trans hF₆)))).mono h23 le_rfl
