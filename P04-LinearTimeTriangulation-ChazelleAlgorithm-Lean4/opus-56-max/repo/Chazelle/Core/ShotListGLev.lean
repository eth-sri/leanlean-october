module

public import Chazelle.Programs.Steps
public import Chazelle.Core.ShotListGLeaf

/-!
# The model-generic shot list, part 4: the cutting recursion

`levFG kc xc sh R f ℓ` is the sweep's recursion `ShotList.levF` with the generic cutting block
(`cutBG`) and leaf (`leafG`).  `levG_exec` proves by induction on `f` that the running minimum
extends to the pieces `levLeaves` of the arc of level `ℓ` (the same pieces as the sweep's).
-/

namespace Chazelle.Core.ShotListG

open Machine Machine.Stmt Programs SweepPrim ShotList

@[expose] public section

/-- **The cutting recursion**: `f` levels from level `ℓ`. -/
def levFG (kc xc : ℕ → ℕ → ℕ → ℕ → Stmt) (sh : Stmt) (R : ℕ) : ℕ → ℕ → Stmt
  | 0, _ => leafG xc sh R
  | f + 1, ℓ => cutBG kc R ℓ ;; .ifLtN (R + 30) (rL R ℓ + 8)
      (levFG kc xc sh R f (ℓ + 1) ;; .ifLtN (R + 31) (rL R ℓ + 8)
        (block (copies (copy2List R ℓ)) ;; levFG kc xc sh R f (ℓ + 1)) .skip) .skip

/-- The cost of one node of the recursion: a shot and two abscissa comparisons, or a cut. -/
def nodeG (Fg K : ℕ) : ℕ := Fg + 2 * K + 1000

/-- The cost of `f` levels. -/
def levCostG (G f : ℕ) : ℕ := (2 ^ (f + 1) - 1) * G

attribute [grind =] nodeG levCostG

theorem levCostG_succ (G f : ℕ) : levCostG G (f + 1) = 2 * levCostG G f + G := by
  unfold levCostG
  have : 1 ≤ 2 ^ (f + 1) := Nat.one_le_two_pow
  rw [pow_succ]
  zify [this, show 1 ≤ 2 ^ (f + 1) * 2 by omega]
  ring

theorem levCostG_zero (G : ℕ) : levCostG G 0 = G := by grind

/-- **The cutting recursion**: from level `ℓ` (`f + ℓ = 3`), the running minimum extends to the
pieces `levLeaves` of the arc of level `ℓ`. -/
theorem levG_exec {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} {Bo : Finset ℕ} (hsh : ShooterOKE sh Bs F X Ok) (hBs : Bs ⊆ Bo)
    (hXl : X.CapLocal) {P : Polygon} {W : ℕ} {M : Model} {R : ℕ} (hR : RegsOK R)
    (hRB : bandOf R ∉ Bo) {E : Config → Prop} (hBo : oracleBands ⊆ Bo) (hS : Stable Bo W R E) {Y : ℝ → Prop} {kc xc : ℕ → ℕ → ℕ → ℕ → Stmt}
    {Bk Bx : ℕ → Bool} {K : ℕ} (hk : KeyG P W M R E kc Bk K) (hBk : OpW Bk)
    (hx : XG P W M R E Y xc Bx K) (hBx : OpW Bx)
    {o : Origin} (hol : o.Lt P.n M)
    (hof : (∃ q, o = .walk ⟨q, 0⟩) ∨ (M.InnerPt (o.eval M P.sheared) ∧
      ∀ x, o = .walk x → M.ProperPos P.sheared P.n x))
    (hoy : Y (o.eval M P.sheared).2) :
    ∀ (f ℓ : ℕ) (c : Config) (S : Set Point), f + ℓ = 3 → WordsBounded W c →
      ShotCtxG P W X Ok R M E c → c.OriginIn (R + 3) o →
      PieceOK M P.sheared P.n (c.pieceR (rL R ℓ)) →
      (∀ j, ℓ ≤ j → j < 3 → c.nreg (R + 30 + j) < c.nreg (R + 9) →
        c.nreg (R + 10 + 2 * j) < M.W.n ∧ c.nreg (R + 11 + 2 * j) < M.W.n) →
      (∀ p ∈ levLeaves M P.sheared c R f ℓ (c.pieceR (rL R ℓ)),
        M.arcWt (M.key P.sheared p.1) (M.key P.sheared p.2) ≤ c.nreg (R + 7) ∧
        o.eval M P.sheared ∉ M.arcSet (M.key P.sheared p.1) (M.key P.sheared p.2)) →
      BestG P M R c S (o.eval M P.sheared) (dirOf (c.nreg (R + 6))) →
      c.nreg ALLOC + levCostG (nodeG (F (c.nreg (R + 7))) K) f ≤ W →
      ∃ c' k, Exec P W (levFG kc xc sh R f ℓ) c c' k ∧
        k ≤ levCostG (nodeG (F (c.nreg (R + 7))) K) f ∧
        BestG P M R c' (S ∪ pcSet M P.sheared (levLeaves M P.sheared c R f ℓ (c.pieceR (rL R ℓ))))
          (o.eval M P.sheared) (dirOf (c.nreg (R + 6))) ∧
        FrameR Bo (WrLev R ℓ) c c' k
  | 0, ℓ, c, S, hf, hw, hctx, ho, hpc, _, hleaf, hbest, hroom => by
    have hℓ : ℓ = 3 := by omega
    subst hℓ
    rw [show rL R 3 = R + 70 by grind] at hpc hleaf ⊢
    obtain_n1
    rw [levCostG_zero] at hroom ⊢
    unfold nodeG at hroom ⊢
    obtain ⟨c', k, ex, hk, hb, fr⟩ := leafG_exec hsh hBs hXl hR hRB hBo hS hx hBx c hw hctx n1.1 n2.1
      e1 e2 i1 i2 hwt ho hol hof hon hoy hbest (by omega)
    refine ⟨c', k, ex, by omega, ?_, fr.mono le_rfl (fun r hr => ?_) le_rfl⟩
    · simp only [levLeaves, pcSet_single]; omega
    grind
  | f + 1, ℓ, c, S, hf, hw, hctx, ho, hpc, hholes, hleaf, hbest, hroom => by
    have hℓ : ℓ ≤ 2 := by omega
    have hR' := hR; unfold RegsOK at hR'
    set Q := P.sheared
    have hlc := levCostG_succ (nodeG (F (c.nreg (R + 7))) K) f
    have hKG : K + 900 ≤ nodeG (F (c.nreg (R + 7))) K := by grind
    set G := nodeG (F (c.nreg (R + 7))) K with hG
    set q := c.pieceR (rL R ℓ) with hq
    have hLd : rL R ℓ = R + 40 + 10 * ℓ := rfl
    obtain ⟨na, nb, ea, eb, ia, ib⟩ := hpc
    -- the cut
    obtain ⟨c₁, k₁, e₁, hk₁, pc₁, f₁⟩ := cutBG_exec hR hℓ hBo hS hk hBk c hw (by omega) hctx.1 (by omega) na nb ea eb
    set_ps_2
    have k1 : agreesOn r c₁ c, R ≤ r → r < rL R ℓ + 4 := fun r h1 h2 => f₁.1 r (by
      have hbk := opW_R hBk hR h1 (by omega)
      cases hb : BcutG R ℓ Bk r
      · rfl
      · exfalso
        simp only [BcutG, BoffG, Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with ((h' | h' | h') | h') | h'
        · have := bouts_range h'; omega
        all_goals grind)
    have wc := wrG_cut (R := R) hℓ hBk
    have hA1 := f₁.1 _ (wc.alloc hR)
    have F01 : FrameR Bo (WrLev R ℓ) c c₁ k₁ := FrameR.of_frameB f₁ (fun r hr => by
      simp only [BcutG, BoffG, Bool.or_eq_true, beq_iff_eq] at hr
      rcases hr with ((hr | hr | hr) | hr) | hr
      · have := bouts_range hr; grind
      · grind
      · exact Or.inr (hBo (hBk r hr).1)
      all_goals grind)
      (wc.alloc hR) _
    have toS : ∀ r, WrLev R ℓ r → R + 9 ≤ r ∧ r < R + 300 := fun r hr => by
      unfold WrLev rL at hr; omega
    have ctx₁ := ShotCtxG.frame hXl hS hctx e₁.wb_right F01 toS
      fun i hi => k1 _ (by omega) (by omega)
    have ho₁ : c₁.OriginIn (R + 3) o := originIn_copy ho (by grind)
      (by grind) (by grind)
    have best₁' : BestG P M R c₁ S (o.eval M Q) (dirOf (c.nreg (R + 6))) :=
      hbest.congr (by grind)
        (by grind) (by grind)
    have_hleaves
    -- the pieces are good
    have hgood : ∀ p ∈ ps, PieceOK M Q P.n p := by
      intro p hp
      by_cases hpres : c.nreg (R + 30 + ℓ) < c.nreg (R + 9)
      · obtain ⟨hx, hy⟩ := hholes ℓ le_rfl (by omega) hpres
        exact pieceOK_levPieces ⟨na, nb, ea, eb, ia, ib⟩ hx hy hp
      · simp only [hps, levPieces, ite_no _ _ hpres, List.mem_singleton] at hp
        grind [PieceOK]
    obtain ⟨hcnt, hlen, hp0, hp1⟩ := pc₁
    have z₁ := ctx₁.1.2.2.2.2.2.1
    have call : ∀ cc S' p, p ∈ ps → WordsBounded W cc →
        ShotCtxG P W X Ok R M E cc → cc.OriginIn (R + 3) o →
        (∀ i, (9 ≤ i ∧ i ≤ 15) ∨ (30 ≤ i ∧ i ≤ 33) ∨ i = 6 ∨ i = 7 →
          cc.nreg (R + i) = c.nreg (R + i)) →
        cc.pieceR (rL R (ℓ + 1)) = p →
        BestG P M R cc S' (o.eval M Q) (dirOf (c.nreg (R + 6))) →
        cc.nreg ALLOC + levCostG G f ≤ W →
        ∃ c' k, Exec P W (levFG kc xc sh R f (ℓ + 1)) cc c' k ∧ k ≤ levCostG G f ∧
          BestG P M R c' (S' ∪ pcSet M Q (levLeaves M Q c R f (ℓ + 1) p)) (o.eval M Q)
            (dirOf (c.nreg (R + 6))) ∧ FrameR Bo (WrLev R (ℓ + 1)) cc c' k := by
      intro cc S' p hp hwc hcc hoc hreg' hpc' hbc hrc
      have hl := (fun c' h' =>
          levLeaves_congr M Q h' f (ℓ + 1) (by omega)) cc fun i hi => hreg' i (by omega)
      obtain ⟨c', k, ex, hk', hb, fr⟩ := levG_exec hsh hBs hXl hR hRB hBo hS hk hBk hx hBx hol hof hoy
        f (ℓ + 1) cc S' (by omega) hwc hcc hoc (by grind)
        (fun j hj1 hj2 hj3 => by
          have e30 := hreg' (30 + j) (by omega)
          have e9 := hreg' 9 (by omega)
          have ex1 := hreg' (10 + 2 * j) (by omega)
          have ex2 := hreg' (11 + 2 * j) (by omega)
          grind)
        (fun p' hp' => by
          rw [hpc', hl] at hp'
          grind)
        (by grind) (by grind)
      rwd [hreg'] at hk'
      grind
    have hcnt' : c₁.nreg (rL R ℓ + 8) = ps.length := hcnt
    have hlen' : ps.length ≤ 2 := hlen
    have hp0' : ∀ p, ps[0]? = some p → c₁.pieceR (rL R (ℓ + 1)) = p := fun p hp => by
      grind [Config.pieceR]
    have hp1' : ∀ p, ps[1]? = some p → c₁.pieceR (rL R ℓ + 4) = p := hp1
    have regs1 : ∀ i, (9 ≤ i ∧ i ≤ 15) ∨ (30 ≤ i ∧ i ≤ 33) ∨ i = 6 ∨ i = 7 →
        c₁.nreg (R + i) = c.nreg (R + i) := fun i hi =>
      k1 _ (by omega) (by omega)
    rw [hleaves]
    cases hcase : ps with
    | nil =>
      rw [hcase] at hcnt'
      refine ⟨c₁, _, e₁ ;; .ifLtN_false (by grind) (.skip e₁.wb_right), by omega, ?_, F01.mono le_rfl
        (by grind) (by omega)⟩
      simp only [List.flatMap_nil, pcSet_nil, Set.union_empty]
      omega
    | cons p₀ t =>
      have g0 : c₁.nreg (R + 30) < c₁.nreg (rL R ℓ + 8) := by
        grind
      obtain ⟨c₂, k₂, e₂, hk₂, b₂, fr₂⟩ := call c₁ S p₀ (by rw [hcase]; exact List.mem_cons_self) e₁.wb_right ctx₁ ho₁ regs1
        (hp0' p₀ (by rw [hcase]; rfl)) best₁' (by omega)
      have kp2 : ∀ i, i < 300 → ¬ WrLev R (ℓ + 1) (R + i) → c₂.nreg (R + i) = c₁.nreg (R + i) :=
        fun i hi hw' => fr₂.1 _ (band_RB hR hRB hi) (by unfold ALLOC; omega) hw'
      have o₂ : c₂.nreg (R + 31) = 1 := by
        rw [kp2 31 (by omega) (by unfold WrLev rL; omega), ctx₁.1.2.2.2.2.2.2.1]
      have cn₂ : c₂.nreg (rL R ℓ + 8) = c₁.nreg (rL R ℓ + 8) := by
        have := kp2 (40 + 10 * ℓ + 8) (by omega) (by grind)
        grind
      have w₂ := e₂.wb_right
      cases ht : t with
      | nil =>
        rw [hcase, ht] at hcnt'
        refine ⟨c₂, _, e₁ ;; .ifLtN_true g0 (e₂ ;; .ifLtN_false (by rw [o₂, cn₂, hcnt']; simp) (.skip w₂)),
          by omega, ?_, (F01.trans (fr₂.mono le_rfl (by grind) le_rfl)).mono le_rfl (by grind)
            (by omega)⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        omega
      | cons p₁ t' =>
        have ht' : t' = [] := by
          have := hlen'; rw [hcase, ht] at this; simp only [List.length_cons] at this
          exact List.length_eq_zero_iff.1 (by omega)
        subst ht'
        rw [hcase, ht] at hcnt'
        obtain_c₃
        obtain ⟨v0, v1, v2, v3⟩ := v₃
        have_k3
        have F13 : FrameR Bo (WrLev R ℓ) c₁ c₃ (k₂ + 4) :=
          (fr₂.mono le_rfl (by grind) le_rfl).trans (FrameR.of_frameB f₃ (fun r hr => by
            simp [copy2List] at hr; left; right; omega)
            (by simp [copy2List, ALLOC]; omega) _)
        have kk : ∀ i, i < 10 → c₃.nreg (R + i) = c₁.nreg (R + i) := fun i hi => by
          rwd [k3]; exact kp2 i (by omega) (by unfold WrLev rL; omega)
        have hA3 : c₃.nreg ALLOC ≤ c.nreg ALLOC + (k₂ + 4) := by
          have := F13.2.2.2.2.2.2; omega
        obtain ⟨c₄, k₄, e₄, hk₄, b₄, fr₄⟩ := call c₃ _ p₁ (by rw [hcase, ht]; simp) e₃.wb_right (ShotCtxG.frame hXl hS ctx₁ e₃.wb_right F13 toS
            fun i hi => by
              rwd [k3, kp2 i (by omega) (by unfold WrLev rL; omega)]) (by
            refine originIn_copy ho₁ (kk 3 (by omega)) ?_ ?_
            all_goals grind) (fun i hi => by
            rwd [k3, kp2 i (by omega) (by unfold WrLev rL; omega),
              regs1 i hi]) (by
            rw_hp1
            have_s4
            grind)
          (b₂.congr
            (k3 _ (by omega)) (k3 _ (by omega)) (k3 _ (by omega))) (by omega)
        refine ⟨c₄, _, e₁ ;; .ifLtN_true g0 (e₂ ;; .ifLtN_true (by rw [o₂, cn₂, hcnt']; simp) (e₃ ;; e₄)),
          by simp only [copy2List, List.length_cons, List.length_nil]; omega, ?_,
          ((F01.trans F13).trans (fr₄.mono le_rfl (by grind) le_rfl)).mono le_rfl (by grind)
            (by simp only [copy2List, List.length_cons, List.length_nil]; omega)⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pcSet_append]
        grind
